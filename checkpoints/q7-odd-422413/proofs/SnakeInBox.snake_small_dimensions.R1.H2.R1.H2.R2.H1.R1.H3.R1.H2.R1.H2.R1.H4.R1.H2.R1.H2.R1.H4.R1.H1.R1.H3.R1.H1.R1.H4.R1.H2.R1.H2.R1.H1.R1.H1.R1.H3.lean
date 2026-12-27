import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001438) (lf 90119) (lf 90119)) (lf 6862972516324592599178) (lf 12322848423588720623630) (lf 8121131113)) (node (node (lf 9961593089371192508422) (lf 12483076154) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133602945163411) (lf 712777) (lf 3522847)) (node (node (lf 101715094446217) (lf 133056611369066) (lf 101715094446217) (lf 101715094446217)) (lf 32439015923739) (lf 57731273482279) (lf 3277139)) (node (lf 88521223381137) (lf 630857) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 132505178579089) (lf 14020102025498287898684)) (node (node (lf 1812127763) (lf 133053792796736) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 14765605018) (lf 3211569)) (node (lf 10537361555) (lf 33539064504349) (lf 66527500754985) (lf 3514795)) (node (lf 10773348927599370633250) (lf 98531217821732469624815622) (lf 13577380161132188991568) (lf 128652524994576))) (node (node (node (lf 900812294652502150) (lf 16912769148) (lf 900812294652502150) (lf 900812294652502150)) (lf 11215908654132547092496) (lf 133605092909203) (lf 1056889)) (node (node (lf 7748434236364146507923) (lf 15435874382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 139103053652125) (lf 3391803)) (node (lf 121508719730829) (lf 139100906021037) (lf 9150666052578913616040) (lf 3309933)) (node (lf 127005875314855) (lf 15638077641) (lf 1666395641519685682) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 16443416725) (lf 3514795)) (node (node (lf 47832446984211) (lf 15704342629) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184567) (lf 106994141370980030466244642) (lf 3260741)) (node (lf 18144022470681) (lf 1499311) (lf 129207784521898) (lf 3277173)) (node (lf 15637749927) (lf 6241787981) (lf 112434676557187076642734132) (lf 10469810204)))) (node (node (node (node (lf 1204359) (lf 15704342558) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 5436465229) (lf 136905641238713)) (node (node (lf 82209907429036952849072140) (lf 131953878499386) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8929043885775664726162) (lf 8120885273) (lf 3260709)) (node (node (lf 828746454143238280) (lf 136355548954736) (lf 828746454143238280) (lf 828746454143238280)) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3424599)) (node (lf 105563922071704) (lf 1876169) (lf 130307900154029) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 11879702699) (lf 1728595) (lf 139104127525053)) (node (node (lf 5570256915) (lf 14362001475) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 8389369941) (lf 3309875)) (node (lf 12550627475) (lf 68723570860061) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 1482921) (lf 127008023044231) (lf 132507057856721) (lf 138548129792016))) (node (node (node (lf 2885804043) (lf 1425475) (lf 2885804043) (lf 2885804043)) (lf 97318524493969) (lf 696403) (lf 1056833)) (node (node (lf 99516339658901) (lf 16643981390) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558569) (lf 778271) (lf 3277117)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 59930564976683) (lf 3408241)) (node (lf 127005875298439) (lf 58829174317131) (lf 134156727894226) (lf 136349643374616))) (node (node (node (lf 9887797121271134789642) (lf 12214640694) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 63225878454323) (lf 5839052823) (lf 3244303)) (node (node (lf 47832446984199) (lf 16241279077) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184565) (lf 1089999767986790562) (lf 3293511)) (node (lf 35736342749209) (lf 35738222010401) (lf 62129722712109) (lf 3375481)) (node (lf 15637749897) (lf 14027432139) (lf 139104664576213) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 16912449566) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 5436465169) (lf 136905574121656)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094107701) (lf 598041) (lf 3211559)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 12550758555) (lf 127558852821158) (lf 3178845)) (node (lf 352291) (lf 125358554317000) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 11745452175) (lf 12470512450370236071954) (lf 139104060407996)) (node (node (lf 12013707411) (lf 15704342595) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828630) (lf 8389369885) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 136904835915977) (lf 3211625)) (node (lf 1876149) (lf 598087) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 5033517067) (lf 1876142) (lf 5033517067) (lf 5033517067)) (lf 106114751766673) (lf 958549) (lf 3227907)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 761937) (lf 3440961)) (node (lf 18144022454287) (lf 139100905906333) (lf 1630362445917274154) (lf 3539313)) (node (lf 3288670247) (lf 13758980235) (lf 2007157) (lf 10940022812))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 63225878437907) (lf 14430126278) (lf 3277083)) (node (node (lf 118209782161559) (lf 16912449637) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184537) (lf 893029) (lf 3342667)) (node (lf 4362346527) (lf 11806492703664571351072) (lf 68727060930637) (lf 3219847)) (node (lf 10994520700901422022666) (lf 15906513101) (lf 139104933028021) (lf 286750)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 7583965257) (lf 68727329366109)) (node (node (lf 7674638256168252850312) (lf 15369502784) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622771) (lf 14832722075) (lf 3195179)) (node (lf 32437673615371) (lf 35738222026805) (lf 66528037642343) (lf 3318163)) (node (lf 1400995) (lf 43435608825863) (lf 1974385) (lf 9664315408))) (node (node (node (lf 110511187435657) (lf 16241680498) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 16309199059) (lf 8658067569)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 16980353229) (lf 3522871)) (node (lf 103914386186389) (lf 139101174472891) (lf 132506789159081) (lf 3441003)) (node (lf 56628540137479) (lf 860233) (lf 1990771) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 16241770610) (lf 13624254603) (lf 13624254603)) (lf 132504104607913) (lf 16443416787) (lf 3326211)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023577) (lf 12987084340327048937504) (lf 3547567)) (node (lf 10551960966121102983182) (lf 1581239) (lf 129207851638955) (lf 3473779)) (node (lf 7046832169) (lf 1679437) (lf 68727329415221) (lf 105563585773596))) (node (node (node (lf 17043571204103) (lf 105565599039546) (lf 17043571204103) (lf 17043571204103)) (lf 102816485367955) (lf 14430027926) (lf 3408159)) (node (node (lf 963870385950048390) (lf 133056342933606) (lf 963870385950048390) (lf 963870385950048390)) (lf 1531963) (lf 1941733) (lf 3490127)) (node (lf 2214830097) (lf 581699) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 9150688575524852891828) (lf 12482723870))))) (node (node (node (node (node (lf 286739) (lf 827422) (lf 286739) (lf 286739)) (lf 1417261) (lf 12322848423588720590862) (lf 8121131065)) (node (node (lf 96216999387275) (lf 15369453626) (lf 96216999387275) (lf 96216999387275)) (lf 133603213598867) (lf 991319) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 136355146301546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3293523)) (node (lf 106113677893785) (lf 11953940565911115726914) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 10134560903) (lf 639011) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 132505178546321) (lf 139104664527069)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 120960373571738) (lf 3244337)) (node (lf 102814874558603) (lf 68723570860085) (lf 66528037642281) (lf 3162467)) (node (lf 1417379) (lf 127008023060679) (lf 13577380161132188991536) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 12215238710) (lf 1138699) (lf 1138699)) (lf 11216124826914660876304) (lf 16309182611) (lf 8658034753)) (node (node (lf 46732801122323) (lf 15704342606) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 1135028616360984732) (lf 3440955)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1925227) (lf 3342701)) (node (lf 127004935774343) (lf 14027399305) (lf 1666395090623021106) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 1098999269653364884) (lf 3547567)) (node (node (lf 30238650327047) (lf 15705350250) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 133606435250403) (lf 3293509)) (node (lf 18144022470673) (lf 105565600006318) (lf 1941613) (lf 3309941)) (node (lf 12416589993) (lf 7315529805) (lf 139104933028083) (lf 15369207836)))) (node (node (node (node (lf 1335431) (lf 16107044894) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 62127843434573) (lf 16712106216)) (node (node (lf 97316511015053) (lf 133053390143546) (lf 97316511015053) (lf 97316511015053)) (lf 1482805) (lf 991317) (lf 3309861)) (node (node (lf 828750302635278472) (lf 138554572243056) (lf 828750302635278472) (lf 828750302635278472)) (lf 103916399583387) (lf 128108608643271) (lf 3490135)) (node (lf 105563922071696) (lf 1745101) (lf 139104396091597) (lf 9663922192))) (node (node (node (lf 13355835527) (lf 1876003) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 63227757764691) (lf 139104597410012)) (node (node (lf 5570453523) (lf 827459) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 6241820701) (lf 3326259)) (node (lf 12550627467) (lf 35738221977629) (lf 136905372803303) (lf 3457383)) (node (lf 1876137) (lf 117661167575174) (lf 132507057856689) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 1425486) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 6241820755) (lf 3162371)) (node (node (lf 117108525703317) (lf 16912449614) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 6376054863) (lf 3350935)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 58830516477995) (lf 3457393)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 134156727894194) (lf 138548666662936))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 32439284424723) (lf 47834326425623) (lf 3457297)) (node (node (lf 84023517438318590189256710) (lf 16242221170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280857) (lf 1876069) (lf 3162443)) (node (lf 2214846489) (lf 35738221944865) (lf 68726792478797) (lf 3424633)) (node (lf 1400875) (lf 14832738507) (lf 139104664576181) (lf 133051376877596)))) (node (node (node (node (lf 89070240874630) (lf 1425443) (lf 89070240874630) (lf 89070240874630)) (lf 7315365933) (lf 62127843434513) (lf 16712007864)) (node (node (lf 7674566190327676371080) (lf 12885540928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 991257) (lf 3309863)) (node (lf 17044376608779) (lf 102816351084699) (lf 127558852591782) (lf 3244381)) (node (lf 417827) (lf 1630279) (lf 8855504637150434525356) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 14430150867) (lf 1139544861982818492)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 136904835915945) (lf 3309929)) (node (lf 1026919682631073954) (lf 7047028807) (lf 132506990543024) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 15436464230) (lf 9597722763) (lf 9597722763)) (lf 132504104607917) (lf 7852499029) (lf 3260675)) (node (node (lf 17044108140563) (lf 128657222615126) (lf 17044108140563) (lf 17044108140563)) (lf 35737953542169) (lf 761889) (lf 3473729)) (node (lf 18144022421519) (lf 7084401006900703232156) (lf 1630361895557480490) (lf 3359091)) (node (lf 3825541159) (lf 129206375243915) (lf 68727597867123) (lf 11678220316))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3293467)) (node (node (lf 118209782145171) (lf 16913309820) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 958565) (lf 3359055)) (node (lf 35736342732825) (lf 11806492703664571285536) (lf 68727060930605) (lf 3375485)) (node (lf 10994736873683535806474) (lf 14027432077) (lf 136905641074869) (lf 1335326)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 5436416017) (lf 14020102025498824900700)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 14765670602) (lf 3244331)) (node (lf 10404098780955983101962) (lf 35738222026797) (lf 62129454243913) (lf 3375457)) (node (lf 1466531) (lf 56629748359175) (lf 62129722695729) (lf 117657408552976))) (node (node (node (lf 110512261177481) (lf 16643981347) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 14295916691) (lf 1056893)) (node (node (lf 12013756563) (lf 14362001486) (lf 12013756563) (lf 12013756563)) (lf 12416639143) (lf 14832738461) (lf 3211577)) (node (lf 103914386186381) (lf 103916399665309) (lf 136904835670185) (lf 3457387)) (node (lf 10846928731713944436742) (lf 14027399367) (lf 64329148555315) (lf 10201186328))) (node (node (node (lf 10403045515) (lf 16644423800) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 14295916693) (lf 3350935)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 94300641405253634983526424) (lf 1859683) (lf 3178821)) (node (lf 10551960966121102950414) (lf 1581231) (lf 129758144512202) (lf 3506547)) (node (lf 7046897705) (lf 5436448843) (lf 68727597867061) (lf 10469531676))) (node (node (node (lf 43432789811215) (lf 12482797626) (lf 43432789811215) (lf 43432789811215)) (lf 133603213615283) (lf 118211594469526) (lf 3440927)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 2007269) (lf 3539279)) (node (lf 4362346525) (lf 614467) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 129205167055019) (lf 44535523139599) (lf 9298262528114529304756) (lf 12885426206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1875998) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 12322848423038629232654) (lf 8121032761)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 712729) (lf 3195173)) (node (node (lf 720660063086346376) (lf 138554169589866) (lf 720660063086346376) (lf 720660063086346376)) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3342675)) (node (lf 106113677893777) (lf 1679561) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 13355786375) (lf 1335374) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 131955422757064) (lf 139104664527037)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 14094516378) (lf 3162419)) (node (lf 10537361547) (lf 33539064438813) (lf 108807456308923179341512744) (lf 3309923)) (node (lf 1482915) (lf 118210990497927) (lf 13577380161132188794928) (lf 133050571571216))) (node (node (node (lf 1006739467) (lf 12483674170) (lf 1006739467) (lf 1006739467)) (lf 97318524526737) (lf 1089988771796639890) (lf 1056881)) (node (node (lf 86321931657363) (lf 16107044942) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 778327) (lf 3506491)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 59930565173323) (lf 3285391)) (node (lf 127005875364007) (lf 1044949476249747592) (lf 134706483716307) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 12214452278) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 1761367) (lf 3383707)) (node (node (lf 47830836371463) (lf 16107044965) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297241) (lf 1053968771944571042) (lf 3342661)) (node (lf 35736342749213) (lf 1581121) (lf 68727060930667) (lf 3342709)) (node (lf 15637815465) (lf 5436448781) (lf 136905641320661) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 16241279006) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 5436465225) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 136351925076026) (lf 114908697059465) (lf 114908697059465)) (lf 4094074931) (lf 696345) (lf 3326245)) (node (node (lf 828750302635262088) (lf 136355683172466) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824107) (lf 128108608643239) (lf 3539287)) (node (lf 105563922038928) (lf 1876173) (lf 139104396091565) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 63227757748243) (lf 139104597409980)) (node (node (lf 10134659219) (lf 1876035) (lf 10134659219) (lf 10134659219)) (lf 31339772796951) (lf 8389369933) (lf 3391797)) (node (lf 837755303000948874) (lf 68723839311925) (lf 132506789404873) (lf 3539303)) (node (lf 1482925) (lf 126457260597382) (lf 132507057660081) (lf 10200793112))) (node (node (node (lf 2885902347) (lf 14362722390) (lf 2885902347) (lf 2885902347)) (lf 106114751783057) (lf 7852433491) (lf 3187075)) (node (node (lf 954862087250813074) (lf 14362124374) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 6376054815) (lf 3375425)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1630362445917470794) (lf 3482023)) (node (lf 8486285992611741450374) (lf 12175328511995280900106) (lf 134156727763122) (lf 10469228572))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 12617996332616565440534) (lf 3162391)) (node (node (lf 118207768879251) (lf 16643981413) (lf 118207768879251) (lf 118207768879251)) (lf 106115288604825) (lf 827491) (lf 3195211)) (node (lf 35736342749201) (lf 35737953509409) (lf 68726792478765) (lf 3449251)) (node (lf 58827831877675) (lf 15906480331) (lf 134706483601589) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 1425571) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 7583965261) (lf 136905574121656)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 12691900401952093700120) (lf 3326247)) (node (lf 32437673631771) (lf 846779546229620890) (lf 127008761233574) (lf 3293533)) (node (lf 811043) (lf 47834058006599) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 133605092925651) (lf 25636634718)) (node (node (lf 10403111059) (lf 16241279043) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 16980353237) (lf 3473719)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 136905372803273) (lf 3342697)) (node (lf 1368103) (lf 663625) (lf 132506722107568) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 15704899690) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 7852433429) (lf 3285391)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023605) (lf 6241787937) (lf 3506497)) (node (lf 17044242358287) (lf 9298023808194401697964) (lf 130307900334283) (lf 3391859)) (node (lf 7046766631) (lf 15772246155) (lf 66528306159669) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031319405306755432466) (lf 14430126230) (lf 3490077)) (node (node (lf 118209782145159) (lf 128658296356966) (lf 118209782145159) (lf 118209782145159)) (lf 7084382990303170461848) (lf 1876195) (lf 3440975)) (node (lf 2214830105) (lf 11806492703664302850080) (lf 62129722466349) (lf 3391869)) (node (lf 129204361732267) (lf 15906611405) (lf 139104664330421) (lf 1425438)))) (node (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 7583965201) (lf 14020102025498824900668)) (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 120960373571738) (lf 3309867)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 62129454243881) (lf 3408225)) (node (lf 1859747) (lf 56630687948871) (lf 62129722499121) (lf 9664503824))) (node (node (node (lf 110512261243017) (lf 16644333688) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 16309215443) (lf 8658067521)) (node (node (lf 14161240211) (lf 827470) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 16980353181) (lf 3277113)) (node (lf 103914386137229) (lf 139100906021045) (lf 8855486620552901755048) (lf 3178861)) (node (lf 10847144904496058220550) (lf 15638012103) (lf 1666395641519816786) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 16912859260) (lf 11476787339) (lf 11476787339)) (lf 132504104607889) (lf 16443482325) (lf 3449251)) (node (node (lf 30238650327059) (lf 15435874405) (lf 30238650327059) (lf 30238650327059)) (lf 94300641436780481642561560) (lf 63229100089443) (lf 3195205)) (node (lf 10551960965571011592206) (lf 1532087) (lf 129758144512170) (lf 3539315)) (node (lf 11879653543) (lf 6241755211) (lf 66528305913909) (lf 10469621788))) (node (node (node (lf 43432789794827) (lf 12482887738) (lf 43432789794827) (lf 43432789794827)) (lf 133602810945683) (lf 712789) (lf 3473695)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 33539064487963) (lf 1892455) (lf 3260753)) (node (lf 4362346521) (lf 680003) (lf 110016824881924623227781164) (lf 3383707)) (node (lf 129204361715851) (lf 12322848423588720623686) (lf 9298276040562678857908) (lf 548894))))) (node (node (node (node (node (lf 1138823) (lf 15435874334) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 1712209) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 8929061901273753084066) (lf 8120885321) (lf 3227941)) (node (node (lf 828750302635278484) (lf 133057014022256) (lf 828750302635278484) (lf 828750302635278484)) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3408215)) (node (lf 106113677861009) (lf 1745097) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 114912656949392) (lf 139104664395965)) (node (node (lf 3422773267) (lf 639043) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 1810525) (lf 3277107)) (node (lf 12550643867) (lf 68723570860077) (lf 108807751456828358694338600) (lf 3342691)) (node (lf 1417385) (lf 127007083520135) (lf 13577380161131920359472) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 12886327360) (lf 1812062219) (lf 1812062219)) (lf 132503030849709) (lf 1744981) (lf 8657969217)) (node (node (lf 117108257235091) (lf 16241279054) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 778319) (lf 3522875)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 59930565173291) (lf 3375473)) (node (lf 127005338427527) (lf 1663051) (lf 134706483585203) (lf 133051108442136))) (node (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439150206995) (lf 5839151175) (lf 3178765)) (node (node (lf 47832447049751) (lf 16108003440) (lf 47832447049751) (lf 47832447049751)) (lf 106115288703129) (lf 1089997568963535010) (lf 3211591)) (node (lf 2214846493) (lf 35738222010417) (lf 62129722712141) (lf 3252619)) (node (lf 15637881001) (lf 7315628109) (lf 136905641320629) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 16643981342) (lf 1335435) (lf 1335435)) (lf 3288702989) (lf 7583965263) (lf 16712106168)) (node (node (lf 97316510998665) (lf 138550948364346) (lf 97316510998665) (lf 97316510998665)) (lf 7852171315) (lf 991305) (lf 3162407)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 12550824091) (lf 127558852821190) (lf 3211609)) (node (lf 319523) (lf 1876181) (lf 132507057627309) (lf 11678122000))) (node (node (node (lf 13355901063) (lf 15704342563) (lf 13355901063) (lf 13355901063)) (lf 11745452199) (lf 12470386349580669698066) (lf 139104597278908)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828646) (lf 6241755165) (lf 3359031)) (node (lf 1286173) (lf 35738221912093) (lf 132506789404841) (lf 3178857)) (node (lf 1876141) (lf 1646665) (lf 132506990739664) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 1425509) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 761941) (lf 3195139)) (node (node (lf 954862087519248530) (lf 15369683030) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136297) (lf 6375989279) (lf 3408193)) (node (lf 18144022454295) (lf 139100905971869) (lf 1630362445917470762) (lf 3506545)) (node (lf 1384489) (lf 15772262603) (lf 133605831098546) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 118211661586583) (lf 3244315)) (node (node (lf 118207768879239) (lf 16644874360) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184553) (lf 860261) (lf 3244363)) (node (lf 2214846481) (lf 11806492703664571351088) (lf 59930564993069) (lf 3187075)) (node (lf 58827831861259) (lf 14832771277) (lf 139104933028053) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 5436448785) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 12885729344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93091568025198314593337364) (lf 14832787659) (lf 3162411)) (node (lf 32437673615379) (lf 1548349) (lf 1908841) (lf 3342685)) (node (lf 1368227) (lf 56630151028807) (lf 9298240007367613317292) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 16241279011) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 118211795902611) (lf 8658067577)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 12416639155) (lf 14832803997) (lf 3506487)) (node (lf 86322065875085) (lf 106115557187741) (lf 136905372803241) (lf 3391851)) (node (lf 56628540153895) (lf 7047094345) (lf 1085497268139327664) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 16107552880) (lf 11476770955) (lf 11476770955)) (lf 106114751733905) (lf 14832804051) (lf 3293443)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 663585) (lf 3522881)) (node (lf 10551960966121102983190) (lf 1581243) (lf 130307900137643) (lf 3424627)) (node (lf 3825606697) (lf 128656552321162) (lf 68727329415253) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 118211594469526) (lf 3359007)) (node (node (lf 819738705199775878) (lf 131956831289446) (lf 819738705199775878) (lf 819738705199775878)) (lf 9150449853405433594024) (lf 1908965) (lf 3457359)) (node (lf 35736342732817) (lf 869298094524989600) (lf 68726792233005) (lf 3416479)) (node (lf 102815948431499) (lf 15906480269) (lf 9298276040563618513076) (lf 12214255646)))) (node (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 101553901283135817486237712) (lf 14020102025498824769596)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 14765670554) (lf 3326251)) (node (lf 102814874558611) (lf 68723839311931) (lf 66527500755017) (lf 3490145)) (node (lf 434221) (lf 56630151012359) (lf 62129454063665) (lf 126453501706256))) (node (node (node (lf 900812294115631238) (lf 16912449571) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 14430134419) (lf 8658034801)) (node (node (lf 14161436819) (lf 1876046) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 139103053717661) (lf 3359035)) (node (lf 121508719730837) (lf 103916399599773) (lf 9150634525732254580904) (lf 3244397)) (node (lf 127005338443943) (lf 13490512009) (lf 1666395641519816754) (lf 10201374744))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 7084346957107568115856) (lf 14832803989) (lf 3482023)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 1318945) (lf 1532079) (lf 129758144315562) (lf 3178869)) (node (lf 12416524455) (lf 7315497035) (lf 112434528969722038816768052) (lf 117658213859356))) (node (node (node (lf 43432789794823) (lf 117660227125306) (lf 43432789794823) (lf 43432789794823)) (lf 133603213631667) (lf 8120885333) (lf 3490079)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 33539064422427) (lf 57731273482311) (lf 3162451)) (node (lf 4362346513) (lf 811075) (lf 139104396091627) (lf 3408255)) (node (lf 129205167022219) (lf 100948774286038799349235726) (lf 2039929) (lf 639006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c489c4c707f9 0x63c0ca8504922b 0x19de3be8676922f 0x246e0ab89198d9a) (w 0x1f1248ec77d0d99 0x1b5a48fc9090926 0x1db43b546d78cc6 0x181c490c6d10ed7)) (q (w 0x2496271850e9247 0x18d2493c6770e35 0x1dea494c6650ef6 0x24ae31a871b0efa) (w 0x1caa35fc77d0d7d 0x24be284892d8cbe 0x1d1a498c1e10a81 0x1a02499c77b0efa))) (q (q (w 0x1d9c39f49358cc6 0x15ee1c1857b0dbe 0x1e1a3c2c7850c69 0x1a0634086350cc6) (w 0x11e249bc31d0fd1 0x120c446493981de 0x18142d3493b90fe 0x1b343a38375127b)) (q (w 0x66c1418012927f 0x1a963b786a49283 0xdba4a1c2cd055d 0xc8c30e436f863e) (w 0x11e22edc6370bb6 0xa6414249458776 0x85c10d862c928f 0x252e35f86cc9293)))) (q (q (q (w 0x5c418f83710606 0x15fc2d7494d8c76 0x25460e28510929f 0x156a4a9c5e30b99) (w 0xcdc44749558afe 0xd0c43c4337914a 0x1c7219bc337069a 0x182a38ec7750eee)) (q (w 0xd6c3fa49578a6a 0x1996332877292b3 0x1b544adc7210e3d 0x1d3437b495d89b2) (w 0x257e32487fa8def 0x1aca37cc7210df1 0x249c26c465d8cba 0x1dd43bb86ce8d67))) (q (q (w 0x484092801292c3 0x1b063bb86c092c7 0x192443c49658cf2 0x49c40e896292cf) (w 0x25ae420801292d3 0x4a410c8210025 0x196c372481d903a 0x18d24b6c68d0706)) (q (w 0x10f423847818f02 0x25c6262884c92df 0x131c3ff84cd1175 0x1abe3be86ae92e7) (w 0x13ec31549758d9a 0x1db4384497789f2 0x19ea4bcc67b0e13 0x2d407c497b8cba))))) (q (q (q (q (w 0x206640c801292fb 0x225443382cd11b1 0x260625c839092ff 0x260e433848310e9) (w 0x4324c2c7770ee9 0x198433f498785e2 0x1aec3b886848cff 0x1c7c26c49898342)) (q (w 0x195435346618cc2 0x6ca32ac68904ea 0xe0a414c8cf1052 0x13ec316498b8db6) (w 0x21040d9498d89f2 0x196c346484191e6 0x2e424f465b8342 0x263e2f1860e8d1b))) (q (q (w 0x264627a84fb0b95 0x172a4c9c0bb0025 0x138c2ae49958bc6 0x266626284d8932f) (w 0x1c6c379c77d0de5 0x26762f1860a9337 0x16ca4cfc6f70cf9 0x190445149a18b16)) (q (w 0x4fc06749a38c92 0x1bd24d2c2a508be 0x133c3fa46f58eda 0xc743f749a79096) (w 0x24743bd49a9863e 0x222a48ec63506e6 0xb6a4d5c7eb063a 0x4a4d6c8ed1312)))) (q (q (q (w 0x209400949af902a 0x26c626e8808904b 0x13ec2e449b3901a 0x10dc23a49b589ea) (w 0x7360cb81cc936f 0x16cc2d883c10a7d 0x1a06340815a9373 0x26ee27b84fb0c19)) (q (w 0x216a4dec65f0e95 0x157a4dfc84d0906 0x12924e0c217044a 0x1db43ab49c38852) (w 0x242361c6c3138b 0x1d4a02bc05700ba 0x131c3ff49c78efa 0x78c12f49c98992))) (q (q (w 0x27364b083709397 0x1ac24e7c4330721 0x1d4a4e8c7550eee 0x79c1e246658cca) (w 0x274e27c85948ea7 0x192a4eac94b0609 0x1434189d78ede 0x174c40749d98342)) (q (w 0x1d563bb875493b7 0x277648182cd1139 0x124edc9db1021 0x1d22325c64d0c96) (w 0x174c2e0464d930a 0xb2c16687c893bf 0x210c166884693c3 0x198e33186c693c7)))))) (q (q (q (q (q (w 0x139e0ce84f509cd 0xc14363c6bf0ee5 0x184031856093cb 0x27964f2861e93cf) (w 0x16c42d983c1084d 0x27ae166837493d3 0x1b4a4f6c57f0ab9 0x1744315465f8cbe)) (q (w 0x197e32f874a93df 0x1fea3a5c57f0c55 0x9b42e149f1859a 0x260625a898093e7) (w 0x1a0a4fac0ed08e5 0x27de0d086ff0ede 0x27be2de856313dd 0x127a4fcc5d10c5d))) (q (q (w 0x1d3439d49fb8252 0x18c4153862a8e77 0x27fe136830493fb 0x111239bc7770e6d) (w 0x95c0484a0188b2 0x1d5c3b687389407 0xc0a39cc5bd0a9a 0x14b42d747578cc6)) (q (w 0x281e11a85b4940b 0x1bfa504c45d0c61 0x282e36d86ff8ede 0x1baa506c5170a05) (w 0x174c46546eb8ede 0x28462b28620941f 0x1292509c2d11145 0x1db43944a15887a)))) (q (q (q (w 0x285e19487d88edb 0x16bc2d981e50a7d 0x286603183d68a7f 0x17ea50dc4570721) (w 0x287630586130546 0x287e44d84dd1139 0x182a4f7c9ef0a99 0x288e28b8a218ba2)) (q (w 0xb0c512c5170c25 0xbd614c82f4944f 0x182c30781e70a79 0x144eb86da9453) (w 0x9ac4ec46db8706 0xa9c2fe49d784c6 0x13ec50e4a2b8c4e 0x25b40d04a2d8c16))) (q (q (w 0x28be18b863092db 0xe42272c4f509c9 0x229201dc1ab0076 0x1d3a518c63b0c92) (w 0x10f423a474f8e42 0x12e41e784a09467 0x28de22e85c8946b 0x183a51cc439093e)) (q (w 0x6820f3c60b03ce 0xfac24f46558caa 0x3640ab4a3b894a 0x25940ac4a3d899a) (w 0x28fe18f816d060a 0x29061e083bb0a25 0x126a521c4e30b91 0x56a50cc49f1432))))) (q (q (q (q (w 0x1652522c2b112f6 0x191c31a459587ea 0x154c18085c2948f 0x11be23784629493) (w 0x1532525c2590b61 0x14ac2da4a4d8aca 0x16bc1108594949f 0x4540ab45958b6a)) (q (w 0x294e2c2855a94a3 0x168238fc74f0e3d 0x158228dc51b0832 0x25ec158474f87aa) (w 0x215c2bf885c94ab 0x168252bc6450c76 0x39c3fa4a59881e 0x19e035806694b7))) (q (q (w 0x1f4a52ec52f0a21 0x5ac3d84a5f82ce 0x298e3bf863494c3 0x1dfa532c3430fa5) (w 0x299e31a87750eee 0x1b941c14a698c36 0x49c52f81568dcb 0x1dcc30e4a5f821e)) (q (w 0x2972536c77d14d7 0x29760d985970386 0x182a4b0c9610c41 0x1c843854a6f8b52) (w 0x29c60ff89408e17 0x211c3bd831f14d9 0x198c3c34a6d8c6a 0x29d631a830914e7)))) (q (q (q (w 0x188253bc3ad08e1 0x211419483050d8e 0x98405d80130256 0x20544b187d3021e) (w 0x12d422e885d0b9a 0x158c252849b094e 0xf544c9849e8d8f 0x20542e485cf08ba)) (q (w 0x1ae2363c6c70aaa 0xac43c386b98db2 0xbc23a46d98c6a 0xb0c303402f88e2) (w 0x1c187812c92c7 0x296c15849938012 0x11744c985cc94b7 0x1b1c252849b096e))) (q (q (w 0xa141ac8a6c9327 0x25c440a830f108a 0x17b42f4802f10ba 0x17242e78a390ba2) (w 0x242b189930aaa 0xc4c10046c78d8e 0x25c631d885c8627 0x1682363ca570d8d)) (q (w 0xbbc425840f144a 0x29da4c9ca47108e 0x21445144a25805e 0xc4e0308312948f) (w 0x295e1fa83ed0935 0x1b1e42886c70722 0x1ddc3bf87491325 0x179c30d81b30eea))))))) (q (q (q (q (q (q (w 0x191442888150ba2 0x1dd642b8563148e 0x1dd23bfc2e50f61 0x80409387d30962) (w 0x20542e2856100c2 0x16241fa84a1098a 0x16042c2885d07da 0x213442884390722)) (q (w 0x55a3bac6c7087a 0x1dd4514499381ce 0x1b1c21c83910b02 0x1b1c21e89bf10a2) (w 0x24ce49986348eeb 0x184a523c5190a05 0x29b6299851103be 0x179c1c885890365))) (q (q (w 0x7042884a7788b2 0x1dfc4214a798a66 0x158418984a08eff 0xe441f683f50b12) (w 0xe0a189c4e30872 0x70c00945898dbe 0x128429980610a22 0xfb41fa8a770ac2)) (q (w 0x110c18983910b96 0x1b1c42888150872 0x186a189c77509c6 0xeaa326c5a10c9a) (w 0x143c36fc5110062 0x143c49885148eeb 0x29de28b85a09263 0xc4c363843d137d)))) (q (q (q (w 0x1b1e295860a8627 0x1fd253dc5e30c55 0x4c0768a6194c2 0xf1c2af4a7d902a) (w 0x2a060b387f494ff 0x1dec3be871b1332 0x1f4c425840f0c6a 0xf3c24d84a70976)) (q (w 0x215c4288391098a 0x215c3228a25109a 0x1dee4c08a7a898b 0x140a3bec5d10c3d) (w 0x1b8c1c1499989b6 0x173c14e85fc8dc7 0x8442bd4a838b92 0x14240ea8528950b))) (q (q (w 0x3b43d84a878a06 0x1fd2544c49308ea 0x8542d94a8b82e2 0xc4403083ef0402) (w 0x157c40a8a3b0936 0x282c1c14a8d879e 0xe4454684c49417 0x211a262c31310a2)) (q (w 0x9743c74a8d86e6 0x2a3e0b8816f108e 0x296a548c12b0949 0x210c395874d0d6a) (w 0x145c16182b70a06 0xe74130860b0c1e 0x214c512884d1096 0x1cae53986348d6b))))) (q (q (q (q (w 0x172426d86b50b99 0xac2262c4c50bca 0x28944df46b581ce 0x12d431544c5898a) (w 0x1cae395830494b7 0x16c237ac6f50e51 0x126a394c2350a2e 0xe7448a4a7387de)) (q (w 0x4c01789be9527 0x173c40a8a390176 0x265c03285c90bca 0x131418984e30ab6) (w 0x2a561e78390902b 0x138c2ad8851102a 0x16ba262c313098a 0x1ec0ac48158a56))) (q (q (w 0x13960ce84e4952f 0x17e20e5c1970395 0x13ec2fd45f989f6 0x13a60ce84e88bf7) (w 0x802144c19b0511 0x13ec2fb42018332 0xa1e0cd82868bef 0x17f2142c19b0509)) (q (w 0x13e42c945fd89f6 0x14f627b853c8b27 0x165a2a0c4f70a81 0x66c4a3459789f2) (w 0x28ae22e8a2a928f 0x14920f9c19103e5 0xde41d0452589de 0xf361bd83cc8743)))) (q (q (q (w 0x14a2293c4ef0a4d 0x13cc2f0452989de 0x177e27985de8bc3 0x9ca13ac19304e9) (w 0x63c0dd42738326 0x15f6278857c8377 0x10c22bcc4f10af1 0xdf4217443186fa)) (q (w 0x7c60c881f0885f 0x137a0dec18f0379 0x65427044df832a 0x26de07689b689c3) (w 0x297a4d6c83b1359 0x190c49f4a5f8992 0x29760058a5c927f 0x1232bc6570009))) (q (q (w 0x193c00246598cb2 0x194632880048c9f 0x682002c6530009 0x1a140d046538d06) (w 0x1a1634381a08d07 0x682343c6890341 0x1ab414b41a18d16 0x1a2636e8382852f)) (q (w 0x18d21c1c6e10705 0x1e0c31a468b8f0e 0xa5e3bb82968c6b 0x19d2335c74d0cd5) (w 0x1dbc39146758e42 0x19b63b7866c8d5b 0x1a5a347c76f0d1d 0x1dc434c46978ede)))))) (q (q (q (q (q (w 0x1b763b886ec8d33 0x1a0a327c7710c9d 0x1dc434446838ee2 0x19463b386508d13) (w 0x1622342c7670d09 0x1d1437e45898ece 0x163a280048dc3 0xe0a343c7450d0d)) (q (w 0x1c6433943838e8a 0x1ba638c86e88ce7 0x1c52376c7190e05 0x1c6432b46fd8e32) (w 0x1b8e38c86e28caf 0x1a7a34ac6cb0d29 0x1b2c355469f8d96 0x196636586588d57))) (q (q (w 0x4a0cbc1970025 0x67400941a5834a 0x6660cc8012833b 0x4a0cdc19b0025) (w 0x1fcc00941a38346 0x1c0e41c80128d97 0x4a38ac8350025 0x20f400947198fa2)) (q (w 0x4e41880128e43 0x6ca005c00b0365 0x440d9400f801e 0x6ce1bf84de8023) (w 0x6ca26fc37f09c1 0x13b426f41b389da 0x138627a84e889bf 0xdba274c4fb1455)))) (q (q (q (w 0x13344c9436f8c7a 0x1d1627c8a5c8e47 0x66a3a6c2b9128d 0xdc23b3c00f0016) (w 0xfd42d9476f863a 0x1dde1da896c8ee3 0x1e0e28f852112d9 0x16923c3c9290d99)) (q (w 0xbfc2a847d19266 0x20c622b8a368fe7 0x20d62e584590b9d 0x20e6202899f02b1) (w 0x16bc2da822113a5 0x293439d8634907b 0x164a4c9c85510ae 0x196a4cfc62f044a))) (q (q (w 0x17943634a2b8662 0xc7c32f8372946f 0x29363c383748cbf 0x26ba52ec6590e09) (w 0x2a6600780110016 0x165254dc1ed12d9 0x15943e84a9d8a56 0x43c214849e953f)) (q (w 0x1e1433f81569543 0x2a9636b83709547 0x214417482ef1531 0x1e1e3c38370954f) (w 0x1fd2554c4590c5d 0x86c2cb4aab82ae 0x11e2557c561155b 0x17442de4ab181a2))))) (q (q (q (q (w 0x1cca55ac4db1567 0x1b8c3a04ab78dc6 0x2aee1098ab98af2 0x2af634187310a49) (w 0x11d401780b5135d 0x2d403189ae957f 0x11d4017849b093e 0x26ba561c4331583)) (q (w 0x25b24fac9f501de 0x1682562c5730ae2 0x15942d049339266 0x161c14f8a98958f) (w 0x79c307862b0c5e 0x18aa564c8510bde 0x2b2e2f7899f933e 0xf1c566c10f0941))) (q (q (w 0x1dfe391877e959f 0x126a568c5ef0c55 0x2b562148ad3878e 0x1c2437c846d07fa) (w 0x80256bc7810f0a 0x14ac3ba4ad98616 0x2b76214847495b7 0xb0c56fc5d10c1d)) (q (w 0xaf615e847495c3 0x18c2326c5d10c99 0xa9c2fc4ae3854e 0x2a62572c62b0c62) (w 0x6c1d04a9990a2 0x2ba603f86da95cf 0x12fe25f84c10721 0x136c2e144c18c62)))) (q (q (q (w 0x2bb612a8a9895d7 0x10041fe86e715cd 0x2bbe24784d10d12 0xdc2578c17d0f61) (w 0x75c3034af382fa 0x6ca57ac5230b4e 0xa442df86070a32 0x1c9457a81a1051a)) (q (w 0x187c2b985710dc6 0x26f4247848b0c36 0x18d44e2876b130a 0x103c2e9878114c6) (w 0x2bde2b2861a8ae7 0x258a57cc1d10341 0x211c2d883770a2e 0x15e24b1c171151e))) (q (q (w 0x2bee30d861f0426 0x143a2bcc73f0af1 0x2bf61d1873f8a5a 0x278c303872906e9) (w 0x211c18f884506ba 0x278e07881ca8e53 0x2bf257fc3a30a1d 0xeec2d74b0189c6)) (q (w 0xf042d84b03877a 0xdd44234b058b66 0xff2583c23504ba 0x24e2573c40115ce) (w 0x2a2c4234b098752 0x2c2e271855a9517 0x2c362f484350b91 0x144a587c0f108f1)))))))) (q (q (q (q (q (q (q (w 0x162c50c4b118746 0xf741fe4b138afe 0x5c32c4b1587c2 0x2c5e20183fd0096) (w 0xa2c19782d70341 0x211c54c837306ea 0x213c11a825d04b6 0xf54250432f9026)) (q (w 0x10e42624b19824a 0xcba58dc8510722 0x16c2197c78f04aa 0x1c4c2594b1d843a) (w 0x2ac21747138b12 0x2afa58fc5bf0b7a 0x2c8624d849f07aa 0x2c8e2c083cf0ab5))) (q (q (w 0x2c962bf8ac315c9 0x128421f8125135d 0x12c1e64b278936 0x2982025c40307fa) (w 0x24e2530ca7d01de 0xf541c889af0746 0x2c9a53ec851079e 0x214c57783c71612)) (q (w 0x122c2328849109e 0x2ca625384930f62 0x2c8449c843f135d 0x3bc5934b2b87aa) (w 0x12c1c984791656 0x134459484dd10aa 0x212442785890dde 0x124c3d8848f0916)))) (q (q (q (w 0x12c43e984ad094e 0x1e144e286f9163e 0x174c4c586ff0f02 0x1194424884f095a) (w 0xe42594c48b091e 0x2b94270858b15fa 0xe82596c851164a 0x1bbc1e6804b0002)) (q (w 0x1a242c48aef0dce 0x6268848b091e 0x1f4c1c98939164d 0x29f400084af162a) (w 0x213c2a18b21087e 0x124c3d884651092 0x625388531586 0x29d2555c0d11555))) (q (q (w 0x2c5c13885c30a96 0x4ac3fa88451546 0x11e41c983a9135e 0x10a421f810f1556) (w 0x2bbc1e3849b0942 0x204c424884f0dca 0x122c2478465094e 0x1a2c49a84d109a6)) (q (w 0x1e1437c8781138a 0x9a40f8454b90a6 0x8142e086990342 0x148c37386e90092) (w 0x2b9c2a884290c02 0x28642d085a50802 0x152c1ec83e707ba 0x2cb442b800110aa))))) (q (q (q (q (w 0x204c42788531586 0x2714268848f08ca 0x1be453187370f02 0x217431a89bd0f0a) (w 0x26fc2dc885b1652 0xf9c5424001894e 0x1464291c5a10b4e 0xf5456c849e8a97)) (q (w 0x156c2ae8459042e 0x15fc3a58ae50c62 0x213c2a1854b10ae 0x2174253885b1092) (w 0x11e234cc4fd09ce 0x2aac28186e98726 0x12842de810f0c02 0x153450c83c70852))) (q (q (w 0x2b0c57285630b16 0x215426e85b910b6 0xf9c1ee854c950b 0x1a2c49a8a8495b3) (w 0x1cdc3c089c50eda 0x15a457c4a8594c6 0x2a1442b85a10b4e 0x2c7c2ea86010a0a)) (q (w 0x2b64371898b0dfe 0x434c885509ba 0x1db44e28737137a 0x21743c08a630c6a) (w 0x212442785b91652 0x26fc23284a71026 0x1344269848b091e 0x10f4560400190b6)))) (q (q (q (w 0x15a400088588ad3 0x1f4a000c4a7137e 0x2a1625e86999502 0x2c6a560c65b0e69) (w 0x2c4c3154aef879e 0x285409284c295f3 0x13141d184709653 0x2cc61ae8844965f)) (q (w 0x2114194826d13c9 0x43c092812b0fa6 0x3c41ea8843094a 0x2a2423a802f135e) (w 0x27962e984930f62 0x6cc57d8665163d 0x262c39287410dfe 0x5bc3c746658dc6))) (q (q (w 0xf1426c87f50846 0x72c3ad803d12b6 0x11e428985bd01e2 0xe8c29684db1272) (w 0xf64204839115fa 0x279421484330cca 0x212442788510a86 0x1ec42458483091e)) (q (w 0x13f42e985990926 0x12dc08887d2807b 0x28ec03f83910c96 0x43c2028043093e) (w 0x2aac1c989af0fea 0x2a2423a8471005e 0x1996409884910a2 0x174c2d9825d0e51)))))) (q (q (q (q (q (w 0x1e043b5868b0dae 0x101c26b84110f1e 0x1bfc58f854515ce 0x15ac344898b0dce) (w 0x1be430d861f0ac6 0x298c3c289c5130a 0x13f401e88550f02 0x120c2478849109e)) (q (w 0xf642c85d30916 0x273c4d783a51655 0x21444f2843f092e 0xf541e784930f62) (w 0x174c30d85630ab6 0x15ac5058b1e8e53 0x186c394885509ba 0x1e0453189c5130a))) (q (q (w 0x174c01e885309ce 0x123c424884f10b2 0x2ca201ec48b0906 0x13141ea8385070e) (w 0xfec3324729887a 0x11d406884d902b6 0x57c4b143fb8fea 0x15ac18b898b07f6)) (q (w 0x213c30d861f0ac6 0x1fd4245848f1092 0x1e043b5868b126a 0x256c37c8a63130a) (w 0xfee23883a30f0a 0x180c2e682610db1 0x20c454146658ba2 0x215433283fb09ca)))) (q (q (q (w 0x3c44d788430e52 0x2a2423a802f01a2 0x185c01e843d0ad2 0x1ec44df800110a2) (w 0x278a01ec85b0926 0x24e423c851303ba 0x26041d1852d160a 0x7762bf8851164a)) (q (w 0x18c418582170401 0x27d4239430b893e 0x214418589811606 0x10cc24b8ae48617) (w 0x156c2ae83d50616 0x7762bf81dd09ce 0x2bf44c08ac31659 0x2ac52e430b90a2))) (q (q (w 0x6e42de85bf163e 0x140c28480430c02 0x3c41c989af1086 0x2a2423a8471005e) (w 0x122c24188131092 0x15321fdc4930f62 0x1b9432983c90ade 0x6dc02186590c96)) (q (w 0x3bc42189af04de 0xe4c1cf847901e2 0x18042ea85030a0a 0x10a421f85bd0b86) (w 0x204c424884f07f6 0x124c3d8848b091e 0xc2c1fdc85309ba 0x298c3b689c50e6e))))) (q (q (q (q (w 0x77442a84e10f02 0x124c3d889bf10b2 0x77601e885d10b6 0x1b5c2db8657065d) (w 0x188c088807b00fe 0x172455186810d16 0x253c02184e502ce 0x26bc3fa83a30fa6)) (q (w 0x12f406883bb077a 0x11d4238802f1302 0x77421e85691512 0x2124428803d10ba) (w 0xf642d89bf1026 0x11c459083a31301 0x145c57f41dd90a2 0x158c2c285a10722))) (q (q (w 0x2a14572430b8ab6 0x16f430085a10ac6 0x10cc53e830b09b6 0x21440ee8429087e) (w 0x216442d84930f62 0x298437441dd937e 0x156c1e383d5122a 0x139c28c85a10ac6)) (q (w 0x15cc42e81dd10a6 0x204c424884f0a86 0x1e044e2885b137e 0x136431a89bd0df2) (w 0x103c000878512b6 0x77642c803d10ae 0x2b4a197c5d315ed 0xe4c1d189151302)))) (q (q (q (w 0x1ac0a4447388e2 0x1e3c0958339097a 0x5bc42288470fa6 0x1fd4136817102ce) (w 0x57c0788a611086 0xf1c59386988673 0xea41d189151302 0x17022b7c8510726)) (q (w 0xce442186d90c06 0x15bc23c80d101e2 0x26fc42884730852 0x1e044e284930f62) (w 0x1e144ad84d90df2 0x2154197885d081e 0x298c4c2885903ba 0x216c000803d10ae))) (q (q (w 0x21640ee885507f6 0x27143b6885b137e 0x77653187370f02 0x1f4c197c1251429) (w 0x1fd448a8167078e 0x11d42388a610726 0x256c26c81dd087a 0x215c20787850df2)) (q (w 0x64df8001007a 0xc4c10d83850b2d 0xf62718b0b0ac2 0x77628a83bd0a21) (w 0x11c2189c3a908f1 0x1acc0ab43399606 0xce62bf833887f7 0x26ba2b7c6cd06e9))))))) (q (q (q (q (q (q (w 0x11122b9c0ef01da 0x2472332c4a1017a 0x180c30f4699863e 0x1d6e49288528dd3) (w 0x102e20585710b41 0x17024b1c0d115b9 0xf5c25049bf8852 0x2864222800d017a)) (q (w 0x12ec25b839093c7 0x15841fa8aac93cb 0x174430649f58ab6 0x1a6c0f94a0b8586) (w 0x8d45464a7d8d0a 0x2a6429a8b051496 0xc5c1e782170722 0x156c2ae85ef0be2))) (q (q (w 0x21442bf874b0c62 0x12c375898a950b 0x12041ce83dd0dd7 0x2a26227840f1526) (w 0x85c5408a650401 0x18c42ad855d07aa 0x19843c24a658afe 0x12b455b85268cc3)) (q (w 0x13640ec83b90952 0x26f44ad85a10b4a 0x1882540c6350f0a 0x12c419484d90e3a) (w 0x2a3601881ca8e3b 0x128421483c713dd 0x2a3428749ef893e 0x2a7442b4a8d8a22)))) (q (q (q (w 0x2aae4288407081e 0x2ab642382f10f61 0x16da55bc3a308f1 0x184c31182c3160e) (w 0x215c3c785350c16 0x1364203840f0822 0x1e144ad8001094e 0x2872569c68b0dae)) (q (w 0x2b7629586c708b2 0x29b430982bb1519 0x2bb421342bb8a22 0x15542d885af03c6) (w 0xe1c1c585f30936 0x1b1c50e861315ba 0x2b76428852b0576 0x2b9e2c084210b5d))) (q (q (w 0x210a56ecadd0001 0x26bc2e181c904de 0x192c0d9809d085a 0x21341ca898b0d5a) (w 0x1f42238ac30a2a 0x10041c883930036 0xf1c1e783d5122a 0x168420585630ab6)) (q (w 0x214415d85170a62 0x150c4098849109e 0x21120e4c40f09fa 0x37c2e18a5f04e2) (w 0x111c4c5864b085a 0xe441ca801b00fa 0xf3c42689150802 0x126c24f8471078e))))) (q (q (q (q (w 0x204c424884f10a2 0x5c45564395881e 0x186430784d902d6 0xe5421485bd0ba2) (w 0x14c428585a10816 0x1e044e280010a2e 0x19fc31a89bd0dee 0x136c207878512b6)) (q (w 0xf1c2338914872b 0x116442685bd0936 0x28743058ac30ba2 0x21440e484db072a) (w 0x271442e88590002 0x18d44de86f70f02 0x11b20e4cadd10ae 0x2bea1cac42d01be))) (q (q (w 0x1d044c584a90bae 0x1fc1ca86570c96 0x1014206840900fa 0x2afc426839d07fa) (w 0x126c24f83c707aa 0x150c4098849109e 0x240e682c094bf 0x17ec5008537053a)) (q (w 0xb94307861308b2 0x34407387b11086 0x21341ce846d090a 0xe420e6c42910a6) (w 0x2b0c50e82c18a6a 0x21644288a5f039a 0x2c8c2cc885310ba 0x2a2426c4a5f89ce)))) (q (q (q (w 0xe7456b840302a6 0x256c31a86f70a86 0x192a0a9c40f0f0a 0x210c4c585c104de) (w 0x136407a848d0c32 0x10a421f8a61135e 0x2cac23884790f62 0xe4c1cf839700fa)) (q (w 0xf1c1ea89150802 0x168420585630ab6 0x21445618a1d0a2e 0x21644098849109e) (w 0x54c426840f10ba 0x214c2738a5f10ae 0x1bdc4de895b0392 0x1e1438489c5130a))) (q (q (w 0x213c3c08a630c6a 0x7263fa80011092 0x2bfa137c0610401 0x10fc23846198a62) (w 0xf541c889af0746 0x2ba252fc851079e 0xe54202847d00fa 0x2ab6204840d073a)) (q (w 0x14ac363845d1439 0x2b5e0008851157f 0x160c137c31104dd 0xf1c2ad8561094a) (w 0x213c42681cd155a 0x214c42c88131092 0x14d450e41cd89ce 0x286c5124311870e)))))) (q (q (q (q (q (w 0x2c8c42881cd0622 0x1e04384800109ce 0x73656b86350dee 0xbc41bb813f0219) (w 0x1ec442389e50072 0x5c454787d30f1e 0x57c0b3816f02d6 0x129c42881cd09b2)) (q (w 0x4fe3c2895b0002 0x183a0e6c115060d 0xbc408680c90bf6 0x211c25b89e50072) (w 0x5c43e9878f0f62 0x57c0b3816f02d6 0x103c3c2895b09b2 0x4428813f10ae))) (q (q (w 0x4fe3fa81c9094e 0x184c10e81e31531 0x14ac31885b10be2 0x182a0e4c57f0e96) (w 0x119c29882bb156a 0xf1c1e783fd0722 0x1996332849a9437 0x2164428884d1436)) (q (w 0x14c401685129437 0x297c1c883130752 0x2a6252fc851079e 0x79c4e08ab5853e) (w 0x16f42e8862f0c1e 0x10a452f830b09b6 0x21644288a1b08e6 0x72442b840f1592)))) (q (q (q (w 0x161c4e086308393 0x1bdc4de81c88617 0x43c08635138a 0x27062c283908393) (w 0x182a50dca651509 0x148c28b84ff1566 0x10a453084d9091a 0x2cac23884790f62)) (q (w 0xf541fe8393072e 0x150c424884f078e 0x9bc2b04523881e 0x213429184a10616) (w 0x185c424884f02a6 0x26f437b8781138a 0x215c3c2895b0c6a 0x434586d71436))) (q (q (w 0x9be178861282a7 0x72442984e702a5 0x54e09f87f510b2 0x12f43e9816715a5) (w 0x4fc0a981c99302 0xaf209fc7f510a2 0x184c2888a8d0866 0xc445368a1d0eea)) (q (w 0x145c13741538a56 0x5c42d087b1108e 0x24a4540874702d6 0x13f42ff8849109e) (w 0x148e18f8370857b 0x54c42b840f0579 0x286e000885d10a2 0x10fc52fc121093d))))) (q (q (q (q (w 0x26be59383d1135e 0x54c42b85651435 0x286e000885d10a2 0xdca4d7c9af0fa5) (w 0x138450d4a65863e 0x116450c4a1b90aa 0x2874305838b1503 0x1f43254a8590a2)) (q (w 0x2b263408aa3014e 0x29840b38007135d 0xf642eb898b1592 0xe4406885bd0b86) (w 0x11c456184790852 0xe741cf8397109a 0x2a1428b85030726 0x212442788510622))) (q (q (w 0x137442e80011026 0x214c3c089c50eda 0x26be42a88591436 0x7c42ec82690b7d) (w 0x204c427869f0cb6 0x12a42eb861a8d3f 0x81428e869f0dca 0x146c2a785a10b4a)) (q (w 0x103c2b283cb0792 0x212442788571326 0x24a43b9874709ba 0x298c39b8781138a) (w 0x214c4d7869f90aa 0x1fd442c885d1436 0x14ac15d4993827e 0x1be455683fc935f)))) (q (q (q (w 0x1dfa50dc39d0e16 0xf1c251810f147a 0x17442de84291436 0x140c28b86130c16) (w 0x204c424884f073a 0x288c281477f8cfe 0x11e421483930b7a 0x43c55180d108ea)) (q (w 0x43bf884d13de 0x1e044e2876d0f0a 0x1dfe26e8a630e6e 0x211c1a682f106ed) (w 0x5c454787d30f62 0x1dfc0af816702d6 0x27be00089af10a6 0x2454422846914a1))) (q (q (w 0x199454c83c70682 0x18c438985ef0be2 0x16842b185670c56 0x212442785170a66) (w 0x1204227840f0c2e 0x28bc1b84a3d909a 0x2a6442389e30b22 0xa8c17882f30bde)) (q (w 0x28f4309860b0586 0x1ec400088550fea 0x1d1c366884d090a 0x13643c286f90cfe) (w 0x264c4f78857081e 0x1c6c42c87f509c2 0x28be09f88551252 0xd043e981cd1089))))))))) (q (q (q (q (q (q (q (q (w 0x16f454c854706a2 0x18c42e885f1062e 0x14cc2d085630c56 0x11cc21482bb0a2e) (w 0x24a43a38851145e 0x1e044e287850df2 0x215c2078a630d82 0x2154270899313de)) (q (w 0x442c87f5027e 0x184c2b18a76839b 0x211c1a682f10c62 0x5ac0b887d30f62) (w 0x40e682bb82ce 0x215c20789290e8e 0x2154270899313de 0x73642c87f5027e))) (q (q (w 0x73442982bb0efd 0x1d1c4f78857081e 0x13843fa88591252 0x264c000813f10aa) (w 0x17c416f860c839b 0x215c2b282bc8577 0x44288aab02a6 0x54e42e885509c2)) (q (w 0x11f43718733150d 0xe7450d83c90902 0x13744098849109e 0x11e40688ac8857b) (w 0x140c4c58393073e 0x175c28b83d9081a 0x170c50e839109b2 0x10a422b81670b7a)))) (q (q (q (w 0xc444f28a250fa6 0x1db44e282bd109a 0x1e143c085990e36 0x214c26e869f1252) (w 0x2124427885102a6 0x216400085ff1026 0x72442e84a710aa 0x1fd4428813f039a)) (q (w 0x54e1e78a52827f 0x7262f8833d0c5d 0x7361c383c11439 0x1f403f86590de1) (w 0xe741ca84030096 0x194c34b81f0857b 0x1e044e285bc83e3 0xe7e28b850e85bf))) (q (q (w 0x29fa239c2a70bf5 0xd443184697842a 0x184a3bfc5870d3f 0x78c309499385c6) (w 0x27be2bf85370b62 0x211a50dc5f11531 0x197c2d34a2f95e2 0x14f40d485fa8cbf)) (q (w 0xd3c1a88a988a7b 0x294e4e28780947b 0x11c253bc4070b65 0x2a162628a7f877a) (w 0x10442d982550f1d 0x273430f4a87880e 0x273418f8b30939b 0xb9442387b102fa))))) (q (q (q (q (w 0x2a32170c2c305c2 0x10f45424a8f94da 0x14c4577803c950b 0x2ab622185ce807b) (w 0x1362561c2250c5d 0x5ec423471f8e3e 0x28f454c87d30696 0x35c0ab4a3d853e)) (q (w 0x17242b2864c95a7 0x2aac295850b10ae 0x215428b83bd144a 0x193623884a710ba) (w 0x2a74555c3ef0721 0x12143d84a9d8746 0x29fc4c04ad785ca 0x29fe4288569087a))) (q (q (w 0x210a563c40f158d 0x28ba15cc2b90db2 0x28be54c8aa705d6 0x16dc3c781e315d9) (w 0x193256ec4070822 0x193621e8569150a 0x12340dc8ac91315 0xac415984090fea)) (q (w 0x214c42184d90f62 0xb845308573075e 0x213c39484c5165e 0x197442e88131092) (w 0x11d406885690f02 0xb0c30585d1087a 0x24a438d864d0c26 0xae2170c001027e)))) (q (q (q (w 0x2a7427285cf04c2 0xb8442a856510ae 0x17442f282c30c36 0x344326860b0c26) (w 0x15a421e847108ea 0x4fc42e800110a2 0x2c8a15cc9290ee6 0x214c58d839d1332)) (q (w 0xb8628b852b0a6a 0x12c1ce803d10a5 0x11f424085890dde 0xb8442b840f0816) (w 0x4424884f0a86 0x24a43a3813f10ba 0x1e043b687850df2 0x102e28b82b9109a))) (q (q (w 0x2c5c19684d706e1 0x210c0db80e10cb6 0x1ec417882e5108e 0x12141ec82030dca) (w 0xe4454c848108fa 0x10a421c829908da 0x183c2e485cb0586 0x204c424884f10a2)) (q (w 0xe7409f885d0002 0x151454383fc85cb 0x179c30d8a990ac6 0x140c28382e50ba2) (w 0x14d442984e5073a 0x2b1c42b852b0a6e 0x428b840b10aa 0x1d1c366885d027e)))))) (q (q (q (q (q (w 0x1c2c37c89290ee6 0x21343c0876d0f0a 0xe743ad440b8572 0x15c437544c58726) (w 0x120430585d10c36 0x2124427840f08fa 0x24a43b9885d0002 0x13142a187850df2)) (q (w 0x4fc15c884d0816 0xff434b8a2e8ae7 0x16c420381e309b2 0x174430d85630b5e) (w 0x15cc42b860b0c26 0x4fc42e8001098a 0x1be449487730e36 0x102c15c884d0f0a))) (q (q (w 0x1594510861a898b 0x24a43b9885d0002 0x131626288550816 0x12143d882f11515) (w 0x186c2b18add09b2 0x182c30985d10bce 0x213420584c510ae 0x24a438d87730572)) (q (w 0xae642e8001027e 0x215401e8a8910a5 0x21244278599158e 0x1be4494874710ba) (w 0x129c2b4884d0f0a 0x145c09f80010572 0x1e3c03d87f4807b 0x100c1e383f90842)))) (q (q (q (w 0x12c43e9807107fa 0x179c54c858f10ba 0x141c17285e50722 0xb842728517073a) (w 0x14ac42987810eda 0x129c2b4884d0a6e 0x1e1437c870b0572 0x14d409f89290d9a)) (q (w 0x2144000803d10ae 0x9d201ec2b909a2 0x74415782b301c2 0xdc418f832d0cb6) (w 0x2a64423820306ea 0x1ec435582f305e2 0x120424284d30dca 0x21244278ad71086))) (q (q (w 0x24a436685b91026 0x182c2f387810cba 0x213401e86130586 0x12a425684a70ad2) (w 0x4fc00082b910ba 0x1c60368090807b 0xc5c51e895d06e1 0x5ec38f42b98586)) (q (w 0x12f42b187d30b42 0x211c15c862f0c5a 0x213424287b105e2 0x183c0f3840f14fe) (w 0x4fc2f1860b0a2e 0x18b215cc001007a 0x28bc51e82e18b1a 0x18b45438ab485cb))))) (q (q (q (q (w 0x162c53d43f98afe 0x10e44c0840b8722 0xfe427285c9098b 0x14d4172892b09b2) (w 0x214415c88570a56 0x178c307860b03ce 0xae6000813f007a 0x29ec31782251569)) (q (w 0x79c30782b9094e 0x409f803d0bc6 0xf627186188003 0x1a8209fc21b0401) (w 0xb9612182b98d06 0xfe61c385ef1451 0x17822b4c4590721 0xa3e2de85c3051e))) (q (q (w 0xe422b9c5ef0721 0x2b441c8464d9596 0xb0c30846979302 0x1c7e4f284a08d43) (w 0x187a063c0c70181 0xd1c54c47298ba6 0x8f432d475b8696 0x6dc28248138472)) (q (w 0x39c0ad484f8a42 0x1b8c3b185de90a7 0x21562f285c88ec7 0x16d2495c4390b91) (w 0xa6c142495d83c6 0x28860f785529333 0x2b92517c44314bd 0x184a51ec38b0b16)))) (q (q (q (w 0x29862998a5f85e6 0x212a53fc3450285 0x17c430740018002 0x18bc2c58572950b) (w 0x14d429b875b0c62 0x17c430a457390a2 0x163412c8aa71532 0x286a543c5af0b6a)) (q (w 0x1d6c2d9862d04a6 0x1634553860e9437 0x14dc2b98a1b0c46 0x292c3ad4a1b950e) (w 0x11741c84a4b8c62 0x15cc3ad83ef0c5a 0x21441e085a90a6e 0x9b406b8a448ae7))) (q (q (w 0x1ec42f1884310b2 0x1ec0b188450586 0x184c137860b06b2 0xc1a3adc95906ae) (w 0x286c42e47b18cc6 0x18ec423885b10ae 0x432486410c8a 0x21764b88000908b)) (q (w 0x184a4acc2ef0c25 0x15cc525858d154e 0x15cc3ad884a92e3 0x108c3c784bd0fa6) (w 0x192442389711302 0x215c422885110ba 0x216a2b9c0010c8a 0x600085730c82))))))) (q (q (q (q (q (q (w 0x65a2b9c4e31261 0x21da3adc02d0172 0x1fda3c7c7d50962 0xb6443a47d382e2) (w 0x2116271856085b3 0x2992428c3290c41 0x46432c485792c2 0xcb41b8485b822e)) (q (w 0xa4c30f485d85aa 0x15f2498c32d06e2 0x10844d0496187c6 0x44007881892e3) (w 0x144a4d0c00b10d6 0xa6c3174a1b8456 0x128405e849a9497 0x2a260df8510950f))) (q (q (w 0x268253bc56314ed 0x19243c249a190d6 0x524057814c9517 0x8741108630815f) (w 0x2a9e2078864953b 0x2abe58584e3155d 0x2ab640c89411559 0x2ad613d85e70b95)) (q (w 0x1f32564c21d0b65 0xca43e64acb82f2 0x2b5e4c0849e95a3 0x28a256ec26d0b7d) (w 0xaca29eca1d0a7a 0x174416185bd13a2 0x26e250ec60b0c26 0x109a574c1a7048e)))) (q (q (q (w 0x2dc0cd4aed87d2 0x128422b8aaa95df 0xa741424aab894a 0x1872578c5cf0b92) (w 0x10f42e74af78ada 0x172414e85ce95f7 0xa142e74aff887a 0x1272583c43d15fe)) (q (w 0x7840e54b1b87ae 0xdca0e5c50f0a2a 0x156a590c31d02ee 0x1f7a09fc561027e) (w 0xe42592c31d097a 0x13742de4b278746 0x1b0e36185c09653 0x1702595c9bb11dd))) (q (q (w 0x9b41574b2d8eaa 0xdfc27689d8965f 0x2cce1de84789663 0x1452239c62708e5) (w 0x2b5a014c0290056 0x1442313c3910872 0xc8c1814b358a56 0x28343054b3784c6)) (q (w 0x2ce629a85ae941b 0x1d9c2c383410c59 0x182c4a3829909ee 0x172405f860f03ce) (w 0x158259dc5e30b96 0x259ec55d07da 0x5bc3ca49a7934e 0x4543ee4b3f8ff6))))) (q (q (q (q (w 0x1fa25a0c87d0ffe 0x2d0e444880b022a 0x29125a2c5830ab9 0xd7c4d34b4781ce) (w 0x172405f89471693 0x16825a5c60f0b96 0x10f42e44b4d8c72 0x2d462078400969f)) (q (w 0x1a2a52cc64514b1 0x1c0a3abc31f0eae 0x2d4e475800f0016 0x220c007800b1039) (w 0x2d5e402800e96ab 0x1b2a5acc8050015 0x2d525abcb5916ae 0x445ab4b558022))) (q (q (w 0x444104b57900a 0x2d6644c800b001e 0x16d45adc3f113a5 0x7741d54b5d8b62) (w 0x2d86271851496bf 0x2d8e44d839d1129 0x17e25b2c4e30a21 0x2b0c31545f99412)) (q (w 0x7d42c3855c9413 0x17de2fc85f69587 0x11d22fcc57f0b61 0x28ec1eb4b678882) (w 0x283c4634b69894a 0x2dae2f1862c941f 0x1d25b6c4dd10d9 0x2dbe048809907e6)))) (q (q (q (w 0x18b431783f50b25 0x11d401780f68b27 0x2dce10d8b5696e3 0x2d125bac9810c61) (w 0xf843bb4b7783ea 0x168410681d70522 0x18e42d1861d0c36 0x2de609284a08eef)) (q (w 0x2dee1c3838b084d 0x2d5a5bec40f09b1 0x4125bfc25504b6 0x2b8c3a54b818072) (w 0x14ac2d84ae38afe 0x2b262c68ac89707 0x94c3fd86490cc1 0x12f43e68179160a))) (q (q (w 0x101c2c68631094e 0x5e6211878b1392 0x16340bc821d1609 0xb2c08687ac82f3) (w 0xd8400387f7007e 0x128454380cf025a 0xdc416181a7035a 0xe2c1f7868b0dae)) (q (w 0x109c0c58aed0c92 0xd0418b87f51392 0xd443e6878b02ee 0x5e45ba834b0ff6) (w 0x4b2067c8050b1a 0x126c56b818b80c6 0x124c40087ad136e 0x116440788050906)))))) (q (q (q (q (q (w 0xe4434b84b50c56 0xd041a880cf0842 0x1634402817916ea 0x17c419e862c819f) (w 0x16d429a898082f3 0x182a0e4c1c9100a 0x7242d5833d8be2 0x5e62f8817914de)) (q (w 0x20020e4ca530b7d 0x121416f842908e2 0x201c1c889b30776 0x16c42da85110b16) (w 0x1fec3d689c90c92 0xbcc0f1880d09c2 0x178c2f781df05de 0x27bc0f386130ba2))) (q (q (w 0x20140bc8b570a6e 0x9b44d981c882f3 0xb8c28887f7100e 0x27bc30984e103be) (w 0x178c40685d10a6e 0x1fea0bcc1790ff2 0x14dc0bc864912b2 0x18ba0bcc1e71392)) (q (w 0x201414f81c99302 0x18b2171c5350be2 0xb8c30745ab8afe 0x5e45ab85f1067a) (w 0xb8e211839082f3 0x24ca19ec6f50a05 0x18ba37ac6390aca 0x3409f4933869e)))) (q (q (q (w 0x4fe0e081bf050a 0x173c2f38a7116ae 0x14420e0c4e30b92 0x4fc28849598a66) (w 0x86c5388b570a5e 0x138c5858561155e 0x294e23a83aa827f 0x2d5c10081bf03ba)) (q (w 0x294a5c2c06509c6 0x69c0fa8a8d077a 0x9f414080b7170a 0x2e162718009017e) (w 0x2e1e0d383610401 0xc0c0a5c14b15a1 0x298c53a86c1021e 0x2e1c5ab8219042e))) (q (q (w 0x17a414288110c6e 0x10e42e485ed08c2 0x25cc1e783911062 0x2e1436583a9074e) (w 0x203c27188050ff2 0xc34130806503d6 0xea422086ca8433 0xe9c22186ca861b)) (q (w 0x8642e78835152a 0x866271880500ca 0x110622183d50d95 0x161c5ab81bf0fe9) (w 0x17242e78a83053a 0xe1c1d381dd0882 0x138c10c855d100a 0x2405b8a5295a3))))) (q (q (q (q (w 0x69c5a2854094a7 0x1b2c1d487450eea 0x17242f685e914a6 0x20d42ae83d50872) (w 0x86459e8ad10722 0x4fa10cc4e3100a 0x10d458685c90bda 0x4fe271838b106a)) (q (w 0xc3409f89c11505 0x2c2c27188050752 0x17a43a2413f8432 0xe2c21c85c90bda) (w 0x11fc24385888e8b 0x1d1c379804b0dde 0x2543c584130b42 0x202c2a0863f03ca))) (q (q (w 0xf6459183f707e2 0xa401287450722 0x25cc3ba83ab0a2e 0x200c3fe88051002) (w 0x203c3ff83930a86 0x1584585821b0ac6 0x4fa014c4e30432 0x15840148a1500c2)) (q (w 0x1fd2014c4e30432 0x8642b0813f83fa 0x188c25141e589c6 0x17242e78a830176) (w 0xe9c0f286cb0886 0x8645858029070e 0x2d5a014c4e3100a 0x158410d81e594da)))) (q (q (q (w 0x138c1d384411616 0x2dca10cc0290bce 0x1dd459e8b0b0a66 0xc3410c8391152a) (w 0x179c2f284e3100a 0xc40e042198052 0x86c5ab85330a22 0x70601484e31616)) (q (w 0x2a3401882810d95 0xf3c0e0430d8a22 0x17944028391167a 0x70627180290bce) (w 0x186c30e84a70295 0x158c11382250ee6 0x202c2ae86391252 0x69c1868b7703ea))) (q (q (w 0x2c43fc81e509c6 0x25cc36589410176 0x70429883a3074e 0x17442f382190b9e) (w 0x52e408802909c6 0x7062e582771695 0xadc30741e589c6 0x17242e580bf050a)) (q (w 0x9fc5a5421989c6 0x52c2e581e50432 0x265a0a5c02909c6 0x29e45ab85871292) (w 0x178c59d85cb04ee 0x7e43a741e589c6 0x138c01481e50296 0xa413b8a7916ae)))))))) (q (q (q (q (q (q (q (w 0xd7c547421989c6 0x29c459e83910a62 0x20142f285e7050a 0x52c006800709c6) (w 0x2d2c10c802903ca 0x86601484e30432 0x52c00384410ac1 0x8642e7802903ca)) (q (w 0x7940a5813f09c6 0x14b41c840298052 0xe14557413f8b02 0x52e2f5813f0a82) (w 0x9dc2e588350bce 0x7e458581cb16ae 0x2014003806503fa 0x2494271851503c2))) (q (q (w 0x71c36541cb8052 0x17242e58201017e 0x8020f2c5e7156a 0x2fc13d86cb038e) (w 0x52a0fcc5c90b96 0x2d5c0f281f90bda 0x784402821b0aae 0xa449284e30a2a)) (q (w 0x71c220414b8396 0x17ac54182198fea 0x6b40f281f90bda 0xa42718515100a) (w 0x52e0a58b0b0396 0x16ca0e5c4a70c61 0x7d43fa40cf819e 0x14540f0814b16ae)))) (q (q (q (w 0x52e014892509c6 0x2d5c2f582190b91 0x249428a81e10b0e 0x52c2ae85610052) (w 0xd7c14241e589c6 0x172c3fa81ad038a 0x7842a083870bfa 0x6b401489250a2a)) (q (w 0x15740f28b3d0b2e 0x24aa0f2c4e30296 0x79429883910bca 0x2cf40148925100a) (w 0x24aa0f2c4e30296 0x2d1409f8b570bda 0x14540f0880503ca 0x52c2ae8029124a))) (q (q (w 0x9f441a41e589c6 0x20145a2813f16ae 0xa4492851503c2 0x794271814b0aba) (w 0xe1c2f2857283f3 0x2a0c29883908433 0x17245ab85870432 0x78440280bf04fa)) (q (w 0x157401489250a2a 0x794271814b167a 0x161c2fe41e583f2 0x17ac2cb421996ae) (w 0xe442988219035a 0x7e40f285cb106a 0x7840a5855d167a 0x138c01489250a2a))))) (q (q (q (q (w 0x184c4074029900a 0x12fc1a886328297 0x19241658a4c83c3 0x24bc31a41e582fa) (w 0x124c3d641f989ba 0x11c41de8a248433 0x9ee014880c84ef 0x9f6323823f0fa1)) (q (w 0x184a13fc16115a5 0x1e2a15bc471077a 0x24ca186c17102fe 0x161431843a78bd6) (w 0x104e1ad88428757 0x11062c083cf0abd 0x1f5223fcaa710e1 0x3240864487822a))) (q (q (w 0x155e2fa83908a83 0x11ca2b9c2eb0a81 0xd64209447388ba 0x16261868b3e8827) (w 0x29922f4c5e914b5 0x443b345ed8c7a 0x18ce31b87288beb 0x2a5a323c6391421)) (q (w 0xe2418846ef899e 0xe5626683948623 0x214a394c63710b9 0x13245454745899a) (w 0x1f460ca8b308ecf 0x4fa3fac64516f9 0x1924579413f89f2 0x21764da8a8290a7)))) (q (q (q (w 0x1d8a1fcc38f07f1 0x1914563476389e6 0x7860d781e09257 0x2732497c63f15e9) (w 0x18e432f49418c7a 0x25262788ac48cbf 0x1e0a498c63d1261 0x133c15e478389de)) (q (w 0x146e322851a857b 0x1fd24e0c4c716a1 0x6bc57447f5898e 0x1c7631d871c939b) (w 0x1d5a34cc63d0d31 0x18fc2a547578c7a 0x284618e891c8a97 0x20632886690101))) (q (q (w 0x2d52334c1670fdd 0x17f42e54a539106 0x240964835906a 0x138c36f4a5b800e) (w 0x137428246df924a 0x13dc27c85b094cb 0x29e61ce87fe94e3 0x2442541c40f0ffd)) (q (w 0x802545c8fd0a32 0x8062ae855b00ca 0x165a547cac10a4d 0x1c8254ac55d167a) (w 0x23bc005800f0022 0x2a9e5af8514952f 0x33a557c4bd0c5d 0x17dc17040cf8b1a)))))) (q (q (q (q (q (w 0x174c4794ab58b1a 0x672479c8ef11d6 0x13d4005800f0022 0x2b1600881969583) (w 0x7c2563c4590bf5 0x1ec4324ad1840e 0x1b2634386c895a7 0x902574c5190c0d)) (q (w 0x10f401742418572 0x44c08886588573 0x35606a86588223 0x2a42089c1270941) (w 0x1df43074a9187aa 0x2bce40986e48efb 0x184a57ac5ef0c1d 0x17c2504b0d8782))) (q (q (w 0x18dc53386329663 0x2034014880894cf 0x2cfe13682b08053 0x2d1603080651429) (w 0x43c21486c30611 0x4a361c4a10936 0x238c008800f0016 0x4400581988027)) (q (w 0x3c005882496a3 0x16c25aac8bf0022 0x2dd2312c60d0c4a 0x2d7e2f783910b16) (w 0x18b42c58af50721 0x2cac309853516be 0x14ac5464af58bfe 0x2a661ad8a98951b)))) (q (q (q (w 0x2d7e57a83470696 0x29c42d7825d084d 0xe241c684f709f2 0x96429b8624871b) (w 0x2a6212ccaf516be 0x96417782e90b1a 0xbbc1748a988c4b 0x35c3de42e984b2)) (q (w 0x18242d842ef81ce 0xd2c12982590c5a 0x1982129c62505d2 0x15403942598c82) (w 0x219a02ac14d028e 0x1ce17787b301b2 0x25ba06cc01116a5 0xeec4b742e9877a))) (q (q (w 0x25bc285827685df 0x28ec17483911062 0x20e2174c43d093e 0x18e431a43bd899e) (w 0x189607382b2899f 0xdc23dec11504fd 0x7ca41cc2cb02d2 0x2a661818305009a)) (q (w 0x6821fbc3f70b2d 0x2bd627981d30526 0x2d4e51885f11345 0x2abe46d8aaf0fbd) (w 0x20044b981150e55 0xf0c046803e96bf 0x13ec27b860a807f 0xf0e1668a4c811b))))) (q (q (q (q (w 0x293617582f316a9 0x24a25b9c39d0805 0x5c44004b7d9392 0x2e1e25486e2970b) (w 0x2a92515c32d1455 0x2e264e4868b170a 0x1d8a5c5c8130ec9 0xdc425684a90526)) (q (w 0x2e362b286470c3a 0x2e3e25684a90dc9 0x29a420a84510ec5 0xcb44098b8f0cc2) (w 0x1d1c3b9851b171a 0x2e362b289290d9a 0x2e2e1498b8b0bbd 0xdc25c3c4ad170d))) (q (q (w 0x740de4b9192fe 0xb3c163865a9727 0x9d60518274972b 0x6f2491c5d11245) (w 0x15ea5cbc6530d1e 0x1cec2a7457b87ce 0x122c24789489733 0x27de4fb842e9737)) (q (w 0x18325cec1190c95 0x25fc3c34b9f8a56 0xc7c31e87869743 0x25fa5d1c1710992) (w 0x2e8c5d2c2c30c1e 0x640ad4ba7912a 0xc1c42d80e30566 0x2e3c33b86af0d7e)))) (q (q (q (w 0xdc44a0848f0d9a 0x233445488d912fe 0xc7c31e8867104e 0x2ea644a81710992) (w 0x138c4acc1bf12b1 0x46403f89d89757 0x1874183815b0422 0x1dcc331826b055a)) (q (w 0x1a2c3ab86990cfe 0x22a445d87671252 0xc7c31e8827119a 0x2eb616281710992) (w 0x20a40e781eb1746 0x2e9c2e88ba90bce 0x7d40f5889510ce 0x1a142bc41cf91a6))) (q (q (w 0x235c136875683eb 0x225443384c9039e 0x2e820e7c80103d6 0x5c4264831f0c7a) (w 0x86c5ae4579912a 0x2e642674b5d9706 0x1b1c46a4ba18aca 0x7ac26485791742)) (q (w 0x1ec63d8868a974f 0x139426d8ba71001 0x21fc0e785cb0a86 0xdc41648bac839f) (w 0xc7c31e89290d9a 0x20a25d3c1710992 0x219a5d4c24b048e 0x17440f58895174e))))))) (q (q (q (q (q (w 0x73e0e7887f1002 0x2eb626481710f0d 0x2e2631e831f1711 0x7ac5d7c9c90ead) (w 0x219c0e788d704da 0x20020e7c87f112a 0xfa42d945798af2 0xe442c182470abe)) (q (w 0x179429b85351052 0xb0c30786130bce 0x140a467c8cf1712 0x2e3c26f8bb18762) (w 0x1a6430f88130e4e 0x18d40b88773125a 0x233445489c91252 0x145c18f863d104e))) (q (q (w 0xb1430786130ba2 0x233c46a8b890586 0x16e4469880111a2 0x1dcc4b98928919f) (w 0x158c5a585d10c3a 0x15e4467899709c6 0x225418f863d10ce 0x2e8c44a457991a6)) (q (w 0x1a6c54c48cf9002 0x198c34c82050d0a 0x2724345875702e2 0xc7c31e8827119a) (w 0x233c16482c50d37 0x235c1368801112a 0x2ec22bcc57910ce 0x23545c785b10a2e)))) (q (q (q (w 0x2e3432d85630a8e 0x7b430e861f046a 0x2e9c3b9892d0d32 0x2724494863502e2) (w 0x18f441388cd1152 0x172c2e888d1063e 0x2e2416682c9058a 0x150c44a886709ca)) (q (w 0x2e0a4b9c8010b72 0x179c30e85631752 0x2a6631e86c70ba2 0x15944958a230c39) (w 0x22ec31e8a9911aa 0x18f449487470ee6 0x25fc511c9c9063e 0x15e444a89731712))) (q (q (w 0x175c380842e92e7 0x45c2df85c30d0e 0x1d5c395875503da 0x2a6618f863d14c6) (w 0x1b64366814f06e1 0x1a025c4c9290e56 0x1f4407182b50032 0x1ae40f781ed022e)) (q (w 0x1d5c3958a9902e2 0x209c46689c90d16 0x2a66136831f0c7a 0x235c46782c9058a) (w 0x219c0e7857912e6 0xd6c400887f112a 0x15e65c381a0839f 0x1a024b9c0e30c95))))) (q (q (q (w 0x194c32580e300f2 0x2eb411d8237058a 0x2e8e18f863d0d32 0x90a5d3c1eb0465) (w 0x288c35188d1171a 0x46434d86851746 0xb3416482c5022e 0x2eb4395820512fe)) (q (w 0x233445486990eae 0xc7c31e8867104e 0x90e26485b9112a 0x90a342c03913c9) (w 0x21fc40081cf04c2 0x90e400889502e2 0xb241628a990d35 0x200412188d7119e))) (q (q (w 0x22540e7826110ce 0xed436d41cf90fe 0x11422a809f002e 0x55c26c861f07ca) (w 0x1dcc099813102b2 0x1afc33a867f12b6 0x45425883050d8a 0x27e31d84c90652)) (q (w 0x17e2098c35b039d 0x2c1425f41cf8a5e 0x2bca121c58d0c62 0x2c144c043e5882a) (w 0x178c5c844558c52 0x2724345862f0dae 0x34dc8950c92 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053941280395296874),(20,127001244287006),(23,14430126215),(29,954875282531164297),(30,9187573052624927908041),(31,941344690694856838),(37,827043686533885356516693344326),(42,544755279439118145865691332752),(43,6494024117452704669832),(51,61057026490673648194666635),(56,53199119357155448965939336),(57,963870386016215063),(64,193138594659002634868287946758),(70,2040037),(79,2535548808413768843689140559274013),(87,8117414157133615882380),(99,64383048328715367900954771),(103,1139543208688459806),(106,1012654900665982928595003260938),(108,8929251051358054056050),(136,123615100178952994481725446),(137,120959836577949),(152,7896044233145682206806),(159,8892398125847945208020),(165,127555697836062),(169,139103993348301),(188,1139547611097038878),(197,914332989407846546),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(208,14905419600110310195234),(209,95117554827398),(210,99515601338502),(217,194620672491619),(221,1324087979945549830),(222,1324114368224616454),(224,1121530463943147701),(228,1139544861445783740),(229,139104060145757),(230,9298280542513038762185),(231,9335137998015349260457),(238,127008761258150),(240,9335151509361906786461),(242,423374102792110105),(243,16712106153),(248,247605539200120032794440384522),(249,1342130966025822218),(250,2271899778577775211286597128749090),(252,38689869460746878073749542),(256,8707921672960638042284),(268,10201538590),(288,247607352588871973286095110160),(289,76473450448192904250106013),(297,139104932995265),(300,544987238133006368),(311,136904768495769),(313,11289668611578937106450),(314,11289920815357093109783),(315,128108541436114),(317,129208119345182),(318,4169450601100530425873),(319,86441664338046867269173273),(322,837769598330101906),(323,1089973376620331187),(324,1089971177462849682),(327,921139219441970303187357958226),(331,126034796609696959604080660),(347,1121514518809747640),(348,16309215367),(349,1139547610493149365),(350,3813882065300745560857892824355396323750723615),(352,9187564044325960188108),(364,9150404751430072582169),(367,4722888963654916227154),(368,1139544862318100653),(369,8892357580805304320145),(370,277328793864097631546246447120),(372,1094502817858248858),(375,133605092892873),(378,7084382990303103352984),(389,1139539913106604205),(390,9664208929),(392,1135044011537342665),(393,127008022642823),(407,1094492920508293259),(411,851266649557827642),(412,9335137998014275797193),(414,1508763056686776390),(439,11806479192865622130736),(449,14794739153262386675778),(454,16175112385),(458,12618090908207934595091),(463,127008761233513),(464,12027736550504451858438),(467,1139544311152943261),(469,1139539913106628796),(478,23879015370781403396653070),(481,38690090763108074094198816),(486,1486246156249423882),(498,18777373889420711876228171802628988962),(507,1135039063398908045),(508,1139547611030405333),(509,316941063208379509286795165718),(517,626472924476876542457211945160),(521,1581110),(535,1522263958689046546),(536,1522279351851835410),(544,132506923409578),(554,9335137994166387581104),(567,73752592532275843088703636),(569,134706416558269),(575,131953609809974),(579,6715317436811363737627),(607,1139536064882999453),(608,9335115476166841434269),(610,76473745663681218561597640),(615,233104854622302),(623,194621209395299),(624,16242262243),(626,15705358563),(627,16242229475),(628,136355885326525),(653,1657386792527913033),(657,96718788498638895130804256),(658,13282160193960348811304),(659,13282196222757367775272),(660,13282196226605859799080),(670,623997044361407791260415721672),(671,74962293209726508034818248),(672,6789217058629136621704),(677,4103505916690493054526937070523963172245274690),(683,9335156008563756302517),(692,1103507267192979656),(695,15200693613226860347424),(697,9187293788211378331784),(700,2535548816574497813501294384840738),(701,2515288693821595332952751874785324),(702,13429788193594314162220),(708,12886081569),(713,9335151511563211866284),(714,76171219020335037466517712),(715,1135039063399170220),(725,1139544862318485692),(749,14020088512500382261301),(751,13724918087124272185396),(752,13724936103172250435636),(756,139104530301141),(758,11806479192865622065184),(762,1026919683100868776),(763,9150688575525389566132),(764,1139543212648366256),(765,1135041812513849524),(766,1135043461982617780),(780,1121523315976626377),(786,11437373169657520111647),(787,9335147001364501561498),(793,14020088512500852293692),(794,28455207006),(803,14020088508102268911676),(805,14351864145614343323654),(806,626472924366164552817562976456),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,2312442300355490579888528234397714),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3449143),(815,309519165813032273038830600224),(816,576512435524599840),(817,3547451),(818,1089992070465749194),(820,1134992876326101023),(821,3481873),(822,3186967),(825,3318043),(826,3514653),(827,3383583),(831,3514655),(832,4722789838828884639758),(833,14499591230488700059682),(834,8412710679451136041097),(835,14794739135668052885538),(836,14499591248083033849922),(837,28992077918),(838,120956615057555),(839,3186983),(842,3350823),(843,9335174027361922941128),(844,4612109392530448449568),(845,42041764536989953737809122175633293344),(847,1139540462862180509),(848,136905574121529),(850,3186995),(853,3350835),(854,3187043),(855,3383607),(857,10589007610744807227424),(858,11437373169657520209951),(860,3547447),(863,3383611),(864,3416379),(865,66498373085891165921099818),(867,136905574195431),(868,11695686131284848214050),(869,80273610948638),(875,3547457),(876,4722789852024635015190),(877,2028448957264014187361744988487686),(878,3219787),(879,8966176093294126874824),(880,3285329),(881,14942313105852063088706),(882,15052993570294320398402),(884,114852675792889121291599929),(885,454634856505791655805331191643960242651202),(886,3318099),(887,10551893412126692425745),(889,3383631),(890,4612194984016132948048),(891,3481935),(892,3514703),(894,3318109),(895,3187027),(897,1089951383434608754),(900,3449175),(901,3514711),(905,307039356319737415769300418588),(906,1080944184179867760),(908,702641815480746012),(910,37782916783059432370339869),(911,1026931779137937562),(912,1116972981198831736),(913,10551929453568162258970),(916,11806479223652350337056),(917,4722789854223926706202),(923,3416427),(924,35063092006408789468790858),(925,3481963),(927,1085494518957547718),(930,10551929453568162258958),(933,1139544862318485724),(934,837771247530205330),(935,129207784259723),(937,7674750867052342616200),(938,3416435),(941,116009685147786),(945,297140974714950986839901093940),(947,28723126303),(949,3449209),(950,3449191),(951,96718788228419618752167965),(952,1085489020191482032),(954,1044962122311319752),(955,4237642504136466491770432380115202040134049826),(957,9335174031210750705864),(958,114857140170671187523502140),(959,1139539913106366621),(960,28186771550),(961,2454431560583041301546289728946210),(962,28723642462),(963,4722789856972772933664),(967,1135007172125237302),(984,4722789854223926640666),(990,86441664356074460052430873),(1000,29922832695026112912244742),(1001,100059920646177),(1017,109411771653769707727052827),(1018,1585329197416046624),(1033,123616834470152191827386402),(1034,1121528814205984976),(1036,819735405792378934),(1038,837749804301860922),(1040,864771402066083904),(1042,80273610948686),(1044,963869287847886934),(1048,133605831188693),(1050,9298276039463032750258),(1052,96718788228420168440864793),(1054,9298244509318241714380),(1056,1135006073687965820),(1058,1094503917571096746),(1063,13208413748962376736809),(1064,114852675792881974466011165),(1065,1441187618913452057),(1066,1121529913046376658),(1067,2596457946921626782605488307961888),(1069,123615100291544634567647238),(1070,9298276039463033012434),(1145,1135043461781430389),(1161,1504246261309063238),(1162,1504264403250921542),(1163,196819561537571),(1164,2629919),(1165,11843233051280771596310),(1166,4722789856972772868128),(1167,136355549216880),(1168,3088705),(1169,11843913147607103111224),(1170,1094503917638443206),(1171,2892063),(1172,27717009502),(1173,13577366650333239771215),(1174,3481959),(1175,113652604392412726822567977),(1176,114859759342597481028821024),(1177,1139544860908757149),(1178,3547423),(1179,8855139778499468304443),(1180,118210788794503),(1181,136353804664890),(1182,111225898316026436406157360),(1183,124523824041323385426673696),(1184,37783211921949166198521888),(1185,11437526296992653131814),(1186,118211527385238),(1187,837771247731761298),(1188,2535581007851665260734022372622370),(1189,2629947),(1190,37781330205429911647502367),(1191,1139543212648366288),(1192,1044962122311065775),(1193,1139547611231568050),(1194,1139543212648317130),(1195,136905574195401),(1196,1121523315976298665),(1197,3514721),(1198,1085495067505270953),(1199,12885958686),(1200,13429788193594314203180),(1201,14429085719),(1202,2580767),(1203,105565599572026),(1204,86322065752122),(1205,1134987379708313724),(1206,2028448957264014187371642338213922),(1207,16309215430),(1208,1139543210634641553),(1209,963137299869344482792256454666),(1210,2629943),(1211,16980418780),(1212,2810143),(1213,2547999),(1214,963870386218524806),(1215,9150548936445525671993),(1216,139103523545288),(1217,136353804632118),(1218,3416445),(1219,9187347831406638301320),(1220,11548112178695171801122),(1221,14315123807345938333762),(1222,16980418748),(1223,139104933011640),(1224,16309330098),(1225,136904768413865),(1226,1139547611231699122),(1227,1094504467595583658),(1228,851282596369686674),(1229,2892111),(1230,139104933011688),(1231,9335151511563212128460),(1232,819754099772031030),(1233,16644571265),(1234,121508719665298),(1235,174),(1236,1134992872366907451),(1237,8929061886975671803965),(1238,614054529363309102598229131288),(1239,1121528813870399662),(1240,1053905541636317214),(1241,1089999759597133854),(1242,16309330130),(1243,118211795427475),(1244,74962293209726508034556072),(1245,16711983288),(1246,3481969),(1247,1666447868389384242),(1248,1504264403250921486),(1249,13557252179),(1250,3449203),(1251,3383667),(1252,95),(1253,7084382987553988771984),(1254,9150670557827942441133),(1255,1026938926702100680),(1256,3039543),(1257,1135037413930401964),(1258,1445688469694595098),(1259,16616688732438838669006218255830958086),(1260,2028404384168011861222355525255174),(1261,1135043453391888414),(1262,9150639008432972570679),(1263,13651153631026661179442),(1264,1116976274834137143),(1265,8929278094948869767372),(1266,125359158263965),(1267,129207784136843),(1268,1085497266260017296),(1269,96718788480624496352821280),(1270,1139543212648317098),(1271,1139547611097555113),(1272,864757652734271518),(1273,13651108582383788974135),(1274,9298240006267967611082),(1275,2028453911442428733436828796076050),(1276,139102986403957),(1277,120960373448851),(1278,139104060407989),(1279,11585073225236054728730),(1280,1103514963975757970),(1281,58336906516558436010918024),(1282,1085497268072218825),(1283,132506722107441),(1284,139104597278893),(1285,136904767873081),(1286,13208990287230585815110),(1287,1135040155125456974),(1288,38689094508320405579890717),(1289,9150449786876590481433),(1290,133605092835482),(1291,7084252354570109820987),(1292,128657626120396),(1293,1044962120431968431),(1294,616564261504849560192244039702),(1295,8634112159971199967296),(1296,13355924648406880313355),(1298,126458267320520),(1299,16710967353),(1300,9187577558973267345608),(1301,123617277192009961460531234),(1302,1135044011537268948),(1303,133605428011155),(1304,16913006721),(1305,16309215382),(1306,139103993176218),(1307,1121529914053157077),(1308,133605831123098),(1309,14094540954),(1310,9335169527061703000269),(1311,2535533952831065964220534805897230),(1312,127007620407462),(1313,1099011915513651410),(1314,232749654376493142173167042574),(1315,13208413754460270772294),(1316,7505387856700126030729720984199195),(1317,1139544860908757171),(1318,1121498023584800846),(1319,1121528813870252208),(1320,86441664356061815668711446),(1321,837768498281513018),(1322,1292563883072307222),(1323,15906521293),(1324,1657386792527921231),(1325,102265051635847),(1326,12507189738243388162054),(1327,136904768299161),(1328,136904701190297),(1329,27918336094),(1330,13208386729564038815782),(1331,4612231017210527318076),(1332,4722929496601989464156),(1333,15200693646216236204092),(1334,136904701657257),(1335,1121530463809020113),(1336,16175112368),(1337,115462748348618),(1338,4722789853673566847002),(1339,132502963200081),(1340,56630687883294),(1341,1139547611231781084),(1342,262473513392650549699564290058),(1343,58337349238422802915295372),(1344,1103510566331916492),(1345,7583965214),(1346,139104932528309),(1347,14765605011),(1348,1044962122311000233),(1349,9298276032309361516649),(1350,75264524642109965081100456),(1351,2434149150677748454006948261855266),(1352,129206710657163),(1353,12322934004626561294410),(1354,9298240006267967209642),(1355,1116991675178483832),(1357,145657470096019569166547312004427082432546),(1358,139102986313901),(1359,38690238422652149052342320),(1360,14764630043),(1361,4722789838828884672534),(1362,15975456864322930016288),(1363,1040455773099180166),(1364,1139531666299707580),(1365,1026935627563204762),(1366,73450582312183234219262006),(1367,9002974981652933689372),(1368,14430027799),(1369,1666466560019808338),(1370,76473708765689468830515373),(1371,127008023060630),(1372,2271899778577775247328590166507564),(1373,2271899778577775247328590166507581),(1374,2271889873848535090615370251567138),(1375,76171514204273961842016477),(1376,124806650757288),(1377,1139539913509036205),(1378,68915413320611904489603206),(1379,1135041812513841332),(1380,1139543210836074669),(1381,85764121804817),(1382,14765604891),(1383,14764564507),(1384,247606446115881701447854997514),(1385,819684821075894287),(1386,14764630091),(1387,1139536064144801946),(1388,1630361895557636173),(1389,9187564043226314358984),(1390,13651113095330338922551),(1391,16711614581),(1392,16711065657),(1393,1139543212648267957),(1394,9335169527061367455956),(1395,1085496718383489169),(1396,113643749955257346237980728),(1397,1666456664415027250),(1398,114912589840528),(1399,98416425255046),(1400,8966135548799832473746),(1402,14905496164052754554914),(1403,114852675792886373519163437),(1404,1139544862318362834),(1405,133605831139506),(1406,1085494518957662409),(1407,133605831139509),(1408,8966203116541158547657),(1409,132506990485703),(1410,132506990485680),(1411,8966135551548611543186),(1412,127008022667399),(1413,1094504467595583690),(1414,136903225057464),(1415,118210789040281),(1416,1044962121573015718),(1417,1139543212782485714),(1418,12322848430735546228806),(1419,67963555842068352477073370509482319890),(1420,129207381500043),(1421,8634067133876504051850),(1422,1085497268139172013),(1423,111838108835827811588161620),(1424,96718788228419618215272465),(1425,132506923581645),(1426,76472712515323478541836347),(1427,8523422700980582056135),(1428,13651113095330943262802),(1429,15369437304),(1430,1878064824006098994),(1431,11437499272096421175334),(1432,120956614992011),(1433,128107534688406),(1434,1121528813870399654),(1435,11585118260682304167978),(1436,1121528814205796553),(1437,9335174031210683580598),(1438,129207784546474),(1439,11437499272096421175318),(1440,102265051004955),(1441,1080966175620202523),(1442,133605092581515),(1443,232759023588511171590498803726),(1444,187),(1445,1121530463943147702),(1446,13577366650333306880080),(1447,134156727894231),(1448,8412526040113959207050),(1449,134703060787329),(1450,98967590600782),(1451,98967590600734),(1452,864790096045736000),(1453,1135037413930442924),(1454,623997044324487282614945054891),(1455,64682254103208087754522653),(1456,1094503917571063974),(1457,8486466149785069477952),(1458,1094503917638443174),(1459,133605092409491),(1460,128656954572938),(1461,1139547611231781052),(1462,8486321992267675230262),(1463,435806883542358030672054009992),(1464,968389380820631698),(1465,100949106390486919353589774),(1466,1139540463399272636),(1467,1085496717980590253),(1468,120959836332171),(1469,14295900304),(1470,3383424),(1471,1085466478122246174),(1472,7416311777694326096017),(1473,1121528814205984944),(1474,117653516066849),(1475,14942425704639981224002),(1476,2596381181642057909526666466967583),(1477,19940793260981850140194676532354359330),(1479,15053106169082238533698),(1481,1324114368224616471),(1482,123617129618052973334986786),(1483,252569993078367505851036745734),(1484,1914089222441812010),(1485,309521583996843500562431672354),(1486,963137300016918435382201303046),(1487,1121530463808970936),(1488,4612194984015730294826),(1490,9002974983855849259065),(1491,792729752825872427),(1493,9187573052624927580329),(1494,576496490458316831),(1495,562985691509047338),(1496,1612345848116297801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8e161898f12fd 0x1d5e55182fd0db1 0x1e1a467c077174d 0xc5c468c9c90c92) (w 0x181a511c6a3112a 0x24a4329876903b2 0xc6c08c864b0786 0x1d5c07180dd0632)) (q (w 0x1f445d4a998c86 0x5640ec86530c96 0x1a2c3b489350c0e 0x233445483c31252) (w 0x38c54c8643104e 0x22a44e4875701ba 0xc6c3218827119a 0x23644bf869b0632))) (q (q (w 0x219c31785d10bc6 0x288c25e8801112a 0x1a6e09888db10fe 0x1d5e4e486491239) (w 0x19244e486a30f0d 0x1f7c44a831d112a 0x1a6c43f813111b6 0x8d43ab88948d37)) (q (w 0x178622685e08d47 0x9f248ec68f0ca5 0x92446a879b083a 0x158c11088290496) (w 0x236455785f10c62 0x236c4e486490786 0xc5c11a812f10ce 0x170213ec6a3112a)))) (q (q (q (w 0x2e945c446a39542 0x219c46b826d112a 0x1a8a3cdc8950c92 0x1924531872b0eaa) (w 0x200444a879b0ba2 0x21fc43388d704da 0xb2459746a39392 0x12411987d1036a)) (q (w 0x37407181eb00ee 0x43c5518a7502b2 0x16fc2e08429093e 0x1a2c3aa867f0d72) (w 0x235c1368a630f0a 0xc6431785d10c92 0x9f435183170636 0x236c433887f1392))) (q (q (w 0x1a6c40088950262 0x235c1368b5e84fb 0x192444a831d10ce 0x1a6c44a827d0fbe) (w 0x454182427d90fe 0x9b434d88d68d47 0x26fa34dc86710fe 0x4544ea479b8ba2)) (q (w 0x38c022864a9053 0x454528815901ba 0x19fc099820f0ca6 0xb1418286c50cea) (w 0x22a41b983710592 0x22544338827119a 0x20a43248115094e 0x200444a84bd0fbe))))) (q (q (q (q (w 0x9f444a8b251392 0x4c446d887f0d36 0x11644a880102e2 0x18ba098c5d10e95) (w 0x1afc4ff41338bc6 0x188c305420f8d9a 0x19d629a8b0504fb 0x2ba2022c35b0089)) (q (w 0x114426463f8c7e 0x14241d98528808b 0x45c5ce43b38a0a 0x25ca34dc6530a53) (w 0x137c28247df81ba 0x20a6376842e904f 0x17862df85e10b85 0x196c35687650366))) (q (q (w 0x138c59d48678ca6 0x23665208a04919b 0x6840d985d50b7d 0x11344fb49298e4a) (w 0x25fe05f828492e7 0x20024dfc57f0b65 0x19245d6480180e6 0x1a24387849493ab)) (q (w 0x16d42c782c093ef 0x108417142c18b66 0xff2160c2c105c7 0x1b941e68397081a) (w 0xd8442643978de2 0x272434c43fd808a 0xa8c14f862c8b1f 0x288e59186968d33)))) (q (q (q (w 0x2812520c0390211 0xf7c2be4a058846 0x14b421185b49533 0x2ba62108696955f) (w 0xdcc579cb7d0d99 0x130650284c0964b 0x1f5259dc7350765 0x1ec3a24b5f859a)) (q (w 0x2e3603d88c89713 0x476328866f0239 0x19464d0853710e1 0x19be1bc837d08d9) (w 0xb245c8c23b06e9 0x39c52a8722973b 0xcd6364833494ab 0x472364c2c50ca5))) (q (q (w 0x184a5d1c07d00fe 0x2e0a5d2c3910a76 0x1eca5d4c225043a 0x1eda16cc9e105b2) (w 0x1eb24f0c9e11426 0x36e232807301b6 0x183a509c00f16a1 0x17d25a8c5f105d6)) (q (w 0x23aa5d6c25504b6 0x23ac06c49b5936a 0x1e9c166879081b3 0x2ed61ea855e9767) (w 0x1b9239ec64b0e79 0x2252255c4af0956 0x1aec16d44af8c92 0x1fdc1668786976f)))))) (q (q (q (q (q (w 0x14ac3094787901e 0x187c1f18aba9773 0xbac5604abb8c36 0x2ef603681489777) (w 0x26a5dfc0370121 0x3e40834bc1880e 0x2f165158b8e9787 0x2ef25e3c02701f1)) (q (w 0x32c0a24bbd86a2 0x3240814bc9896e 0x49409088249797 0x2f362538ae2904b) (w 0x2daa297c52f0b69 0xef25e7c58706a2 0x1d8a5e8c37906f6 0x1ac0494bd3876e))) (q (q (w 0x2f5e136872a97ab 0x21c25ecc0370205 0x179c3074bdb8fea 0x117c0824bdd85d6) (w 0x2f861ce850897bf 0x23125f1c0490cad 0x1fb25f2c8c30aca 0xb344644b5f96be)) (q (w 0xb3454b4be790ca 0x14cc3064be99342 0xd3c529460d85e6 0x2a408d4beb86a2) (w 0x4438a4bed8b86 0x1f725f7c00f0016 0x5ec5084bf182f6 0x22cc4b64a118c92)))) (q (q (q (w 0x5125f9c83311ca 0x2052111c3550446 0xe7c52c4bf595da 0xbcc560439f8726) (w 0x2e961fc8ba497ef 0x128a4c4c98905b9 0x10ac36d44a38852 0x2fe60b387d88857)) (q (w 0x2ad25fdc2151425 0x5bc3c44bfd8696 0x19a44084bff82ce 0x2ffc565878a8cd3) (w 0x2ffe0b38a509597 0x30060b8816b0f6d 0x5f60b8817d0f59 0x1eaa601c34f16b1))) (q (q (w 0x1f32602c16b02ce 0x5d660287ad02ea 0x22325f7c8e717dd 0x86c5854c058926) (w 0x124c4884b0b908a 0x30143da4c078f96 0x6141288376980b 0x30261a280d8830b)) (q (w 0x2ff22fac5f51329 0x15fc1004bfd835a 0x6161a481848403 0x2b12605c3ed0b65) (w 0x202a562c00f0016 0x15945344a839506 0xf3c4fa8664981b 0x121446a4c0f8716))))) (q (q (q (q (w 0x121443f4c118f8a 0x8401f487f8f6a 0xfe11383f68043 0x2bd2113c4f705d1) (w 0xaa406d42e9831e 0xfde1a18bea81b7 0x2ffa265c4cb16e5 0x94c5fe4af58992)) (q (w 0x26e653889b896e7 0x2a3a0e6c3890399 0x6b455a438989de 0x7c60c881f0951f) (w 0x2ae255ac19115a1 0x13345a34ab989e2 0x7d627881f4899b 0xfea2bdc4f10af5))) (q (q (w 0x59c04f43fb8992 0x13260c989d6813f 0x90a160c1af0581 0x190c1e14243835e) (w 0x275e31c8a9e8787 0x90a160c2550581 0x2c8c607424386a2 0xe5e2638396953f)) (q (w 0x284a263c4110995 0x29e4403421b8436 0x2b4637b84ca94f3 0x2a525a3c34506ed) (w 0x120c46d4beb844a 0x2ff61c98ab091b7 0x126a3bbc9490eed 0xca43514bff887a)))) (q (q (q (w 0x242424188d4981f 0x305612b83769827 0x132a60bc1991529 0x5f43fd4c19881e) (w 0x1ca4409417d9802 0x2d8e5b188929803 0x252260dc1711015 0x224a60ec82f1162)) (q (w 0x11d41fe4c1f881e 0x2fe43fd4c218906 0x308e01b800e97f3 0x1d3a612c1811779) (w 0x6040a1474f83fa 0x61b08000984f 0x30a60bd81710f99 0x5c43654bf997f2))) (q (q (w 0x224c0b887fe9857 0x30be25e849e985b 0x30c644d8171100d 0x2f8a615cc2b1041) (w 0x28ca5f1c1a1002e 0x5c44074c3381e6 0x64c0ca85c2986b 0x2e4616b8b90986f)) (q (w 0x8044f68217151d 0x66c4f688349873 0x20d60ce8199034a 0x8024e6c5831399) (w 0x292a100c9ed042e 0xec1e2429d853a 0xb5c172403b8a72 0x1560c68054878b))))))) (q (q (q (q (q (q (w 0x173a0c6c29f06a5 0x226205dc0bb017a 0x10aa05ec80502e2 0xf4424d442b885a) (w 0xe2c1f686649133 0x13dc27c85ae87db 0x226644c8a189497 0x30ee50c83d50935)) (q (w 0x2c6e00680b51635 0x200261ec10f13fd 0x159460e40db81b6 0x6740d18c169003) (w 0x26410f80748347 0x2c9c4b74c178126 0x79c17a85ca964f 0xeec23842f58c1e))) (q (q (w 0x21c432f885e983b 0x2784430465f90ee 0xac0138478987f 0x18dc31c89088057) (w 0x5b40b287889883 0x310e03d87a88f13 0x1e62622c1711139 0x20220bfc89302fe)) (q (w 0x5843fd4799988a 0x1eaa0b0c7d90f6e 0x35c48d47ab82d2 0x1b1a48dc9c91072) (w 0x26143744c458bce 0x1ba64e48a6313aa 0x272420886b30ddd 0x1df6161877c8d67)))) (q (q (q (w 0x264a3b8c3ef0ee1 0x180437a49938a6e 0x311e4e4840f181a 0x28a23a6c0b70e99) (w 0x142c2e44a29811a 0x5943d54c498c16 0x312e15585088f57 0x2aba49cc3a51271)) (q (w 0x3b40824c4d849e 0x15fc5824c4f818a 0x314e0d4835298a3 0x227a62ac0831855) (w 0x1502322c6450c92 0x224a4a3c285128e 0x24dc44f4bf197e2 0x1eb40b987cc926f))) (q (q (w 0x294a0b0c1610f56 0x14520b9c25504b6 0x28923d5c3a9038e 0x3fc0a14c5788ae) (w 0x1f340bb878a98b3 0x316e0bd87e882ef 0x26345bac57f16e9 0x17d656085f498bb)) (q (w 0x5da62fc5370b5d 0x283c46441778f12 0x1dc0da82328f13 0xdd40ad82b3046a) (w 0x272436b89350d72 0x55e4e48156941f 0x5620adc9c902b5 0x27240ae41599392))))) (q (q (q (q (w 0x13664e484d882bb 0x1002236c9c908d9 0x272420144019392 0xffe4e483fe8807) (w 0x1a02202c9c90809 0x272452246819392 0x28fe4e48a3e948b 0x1b62528c9c914a1)) (q (w 0x272434546d99392 0x1e064e487808d17 0x1e12531c9c914c5 0x272431a47859392) (w 0x12e4e4804a8c6b 0x29d258bc9c9162d 0x27245514a759392 0x2c564e48b149547))) (q (q (w 0x1baa38ec9c90e39 0x272437a46eb9392 0x7e64e481f88deb 0x79216fc9c905bd) (w 0x272433041e59392 0x9fe4e4827e8cc3 0x299a534c9c914d1 0x27243954a679392)) (q (w 0x1ef64e487bc8e57 0x9621e1c9c90785 0x272426742599392 0x2e864e48ba0899f) (w 0x1e1a4ebc9c913ad 0x27243d847879392 0x19be4e4866e8f63 0x2f5a508c9c91421)))) (q (q (q (w 0x27246064bd79392 0x64e48000981b 0x1fda205c9770815 0x102a039c07301b6) (w 0x101206dc5e312ae 0x11b219ec39d067a 0x1ec0ad497992f2 0x31861ad89a69393)) (q (w 0x13625fecbfd0805 0xa8c5634927924e 0x512631c6c71772 0x12443724c6580d6) (w 0x24640ac4491891a 0x15a2590c1151642 0x15a6309860f0a6a 0x319e1c885f301b1))) (q (q (w 0x562634c3e90849 0x5c44064c6b822a 0x31be12787a498db 0x112e22580a90db5) (w 0x16d22a8cacf0aa1 0x17bc36346db8a6a 0x266e4cd84d898e3 0x88640a8221149d)) (q (w 0xe22639c5831705 0x280c06c4c7583b6 0x280e1a483450276 0x2440c2825701b1) (w 0x3fe07e80ff0192 0x43463bc2e701b1 0x2441288c7984ae 0x1b463c4c7b81fe)))))) (q (q (q (q (q (w 0x31da63cc7eb026e 0x31e41bb8c7785da 0x8c5018c7b00da 0x2d40928703004e) (w 0x1fac3d287c71142 0x8e011810c9407 0x504011868d0e05 0x31dc0358377027a)) (q (w 0x150406c402380da 0x31dc0118257011e 0x2efa011c7eb00da 0xd241a280d904ae) (w 0x1fac01180ff0286 0x269459887028047 0xdc013810d015a 0x31dc1bb834501b2))) (q (q (w 0x3640648a7e81ff 0x22e07f808b04ae 0x1b41a48c590309 0x1fac50180230116) (w 0x5bc0b387c70f4a 0x22840af880d02d6 0x120c46b402398da 0x26c1f78391128a)) (q (w 0xbc422f8101121a 0xd240c281490286 0x22e475825100da 0x32406c80370215) (w 0x302207fc08b18ee 0x3fc0818143006e 0x36207fc08b18ee 0x31dc064813d182a)))) (q (q (q (w 0x23c5a380d88283 0x3fc0a08103006e 0x1e943f5808b18ee 0x57c406816f02ce) (w 0x22e0118c6d1142 0x4dc1bb808f0205 0x21442c408f8276 0x314048805b0e06)) (q (w 0x1a14082405b8202 0x61402d88eb029a 0x16e128806d0692 0xd1409c8bd901b1) (w 0x1a140a640ff98ee 0x95c06c80c90206 0x31dc04780ff06ee 0x59c3d287eb00b6))) (q (q (w 0x22840af88eb02de 0x2034045802318da 0x1f1c0b5880c8047 0x24d434540238046) (w 0xfc42af405b82ba 0x23e4c28a628117 0x2ba207fc1c50a29 0x45452a41018846)) (q (w 0xa7c317413784da 0x7162f8860f0283 0x15f22a0c179101d 0x24d40ac46858e7a) (w 0x19245ac46fb8df6 0x6c40d581af0e07 0x1f1e324889a8e7b 0x2182501c6491139))))) (q (q (q (q (w 0x2b243814a7f8c92 0x2ba6518863113fa 0x2282598c26d1111 0x5644af4b478c92) (w 0x19244494bbf8b12 0x7bc0f6868497b3 0x178c31189e28d0b 0x3056214849a9813)) (q (w 0x16f43ae8935177d 0x10a408785d109ba 0x126c555862b1406 0xfc4576873d1646) (w 0x2dec2058b47084e 0x102e4d18a310c8a 0x2aae109820b060d 0xad25bdc2d9187d))) (q (q (w 0x9dc3054bbf84da 0x2d4c34c8614987f 0x137439c4c599462 0x2bf430587c70ba2) (w 0x280c2b18387088a 0x268c4ce84e1168e 0x162c1eb800d078e 0x18c2222ca310afe)) (q (w 0x1ce651884b9163a 0x43c37dc6fb0801 0x2c7624d8ad7078e 0x15a2636c6490f29) (w 0xe4438184590282 0x14d429b858d1626 0x25c439e85b50b66 0x269c03d8c6d049e)))) (q (q (q (w 0x28c432289a312be 0xb8c2f78a6e8283 0x31b439e81410202 0x19144d1895f00f6) (w 0xb8c36d41419462 0x93c0a084b51302 0x257c03d89a718da 0x268c3228a310e7a)) (q (w 0x14d413e8b388283 0x1cf425c84b50722 0x9f651889a30c8a 0x92c1238c590e05) (w 0x16b64d186450b5a 0x268c32285350b61 0x29bc2d689a694df 0x14d413e860b0c46))) (q (q (w 0x12e425a873d0722 0x9f651889a30c8a 0x278c3818a9d18a1 0xe1c29a80db0576) (w 0x264c13e8a31070a 0xe4206dc6451346 0x1c0c2f7858d0e72 0x9f44bb82bb0c16)) (q (w 0x19144d189931462 0x139c080840a8b5b 0x16b429585a90f8e 0x191406d8b1d098a) (w 0x9f44bb81411346 0x16a6203895f1462 0x126c36385e31401 0x132c1e387c7150e)))))))) (q (q (q (q (q (q (q (w 0x1d1433e86f70802 0x191420385a914fe 0x9f451881411346 0x3022265c46512be) (w 0x14ac40a894f0b16 0x10122d4c6c718e2 0x1c2437b846d15aa 0x1d14073867b0cfa)) (q (w 0xf1c08783bc8c47 0x288a1dec49b15ae 0x43c0ac467b8afe 0xf1c39684a1126a) (w 0x280c26e833d0a06 0x13145a384e70cf6 0x36c2d68517077a 0x1f1c1ce862314fe))) (q (q (w 0x191423284cb0b52 0x9f44bb81411346 0x2ba206dc95f1462 0x1c0c10e89710816) (w 0x139c2c5863113fa 0x1f1c21984c50722 0x5042d6852b04ee 0x19144c9827d12ee)) (q (w 0x29ba19eca311346 0x1c0c2c68631043a 0x264c19e85350576 0x9f451889a30c8a) (w 0x101219ec0db095e 0x11e42508393078e 0x56c0ac80d1021e 0x1d743ac89350dee)))) (q (q (q (w 0x28240f38702877b 0x2554501440b9462 0xd7c4d787c709ba 0x170426d826d12ce) (w 0x268c3228a310b7a 0x183c14f840a898b 0x280a205ca310c5e 0x1c0c3e389ef09ba)) (q (w 0x28c41af8341135e 0x132e26d89a30c8a 0x29142d4c9630b81 0x10a44fd8b708b5b) (w 0x132c38185bd05e6 0x16b413689670682 0xef419e8a7f0586 0x17c42e8814112be))) (q (q (w 0x12bc20585e3168e 0x268c518827d01b6 0x10a45948a028997 0x9dc3e384e70cf6) (w 0x19143098bb90a6a 0x5044af83bd12ee 0x102c2f18b470ba2 0x28c413e80db095e)) (q (w 0x111426245ad9346 0x162c58983910852 0x16b430484cb0c62 0x17442f785e3168e) (w 0xcf453f83bd0816 0x268c32280db095e 0x28c413e89770282 0x163434f40db92be))))) (q (q (q (q (w 0xcf629b8a5e8283 0xcf43818b531265 0x36c5fc814102fa 0x9f451889a30c8a) (w 0x29b44f784e081b7 0x2f6213ec537133a 0x91c42540db81b6 0x9f45aa858d1706)) (q (w 0x15ba13ec6c70be2 0x2594183433d96fa 0x69421d8462877b 0xd8442542a5854a) (w 0x16fc4e287808817 0x11ac23b88ba8877 0x140c36c839301a2 0x182c30785170586))) (q (q (w 0x174421487810eda 0x230413685bf0b86 0x102c4328781138a 0xcf2222c0db04fa) (w 0x19841618407140e 0x260429a8bf10c2a 0x224c45f80db094e 0x2fc4203866088d7)) (q (w 0x212a257c4bd1672 0x231c222887d06be 0xb841a08284888b 0x172c5a88a4d017e) (w 0x263c2f182f50b92 0x137422242e18816 0x150c27282e1118e 0x11aa170c27d1182)))) (q (q (q (w 0xb84461874b097a 0xfac257839085eb 0x102e45f80db094e 0xb8c11a817f1649) (w 0x2d5429b8c5f0bf2 0x102c3188317042e 0x156c17a85f10bde 0x36c44988bf13da)) (q (w 0x5fe17088c30afe 0xdc456081e117e1 0xb0c34c8535062e 0x263c4ce85e316d6) (w 0x15fc0bf84e713de 0x2df436682e11186 0x5fe06d827d1126 0x246a0f0c4a709b1))) (q (q (w 0xeec287416982d2 0x26f431a427d8eea 0xbd65f3889285c3 0x18d419e89bd1279) (w 0x1116385846c8817 0x1a2a235cb2d14c5 0xcc04c44af954a 0xd6402244c5810a)) (q (w 0x132e5c2889506ae 0x15be03784210135 0x18d22d6c50b0c15 0x2df453545cb8e76) (w 0x1952304c5650c72 0xabc159828d0146 0x8e436b86b906e2 0x185619e868b047a)))))) (q (q (q (q (q (w 0x164e0d685f10b25 0xeca311c1d91579 0xb3425746458556 0x171c187849e8cab) (w 0x1141af884c861f 0x23e0478620808b 0x12400b81ed13b1 0x19fc5518159060e)) (q (w 0x171e53186c10f0a 0x2704023801b0cad 0x12043724699922a 0x12c4330469f88fa) (w 0xc7c047463b8c76 0x1c0e2e98a68811f 0x1c2620b841b1315 0x1cb624d818b093d))) (q (q (w 0x1c5239cc1650edd 0x298a079c0f301ea 0x172c2a940f581b6 0x223416688788aa7) (w 0x203401187448b97 0xf9c0fa473d90e6 0x16fc3aa80f48eb3 0x69c2c689b88eeb)) (q (w 0x212e1368a748f8f 0x1e12426c965181d 0x25d429148958c72 0x153445848bb967e) (w 0x10c248dc37b06fe 0x177a49ec46d0892 0xc7c047861d08a6 0x243a4aacb7d0ee6)))) (q (q (q (w 0x222c4d5831f097a 0xd9406d8023164a 0x158c20785a492bf 0x243c3a383170c62) (w 0x231c2c78b7d164a 0xd9406d888b0046 0xb1435a495f92be 0x1fc29484c90ca6)) (q (w 0x22d439e872300fa 0x2034011883711d2 0x1a640d0473d90e6 0x20dc47488b5058a) (w 0x194c3ef86d88d33 0x1a641b8831905fa 0x46408b84a1078e 0x20dc47488b5021e))) (q (q (w 0x2df4366880d0046 0xd9406d87850df2 0xc1418c81a08d33 0x38c03e84c90cae) (w 0x24d4551815901ba 0xd9406d868b0cc6 0x1a6425387f492c7 0x2df438d88c712c6)) (q (w 0x8c41b88e9116a 0x21cc1b280db101a 0x8f411c885906c2 0x56234cc88b12be) (w 0xb14164831b0d36 0xcf4592893501c6 0xd9406d868b0d02 0xb345dc890c8d37))))) (q (q (q (q (w 0xc64329495f8586 0x259e0aa87df060a 0x2a8c36c85290d91 0x1a2c33184c912ce) (w 0x319a364c36501b6 0x139c29b8b77167a 0xc445dc86130c1e 0x23ac16182cd121a)) (q (w 0x148a4b3c36110e6 0x8c487896715e6 0x259e118836501b6 0xdc448689230e95) (w 0xc5c4af8b83096a 0xfa45ba84e70722 0x26fc4f6855f0a2e 0x259c2bf8c510bf2))) (q (q (w 0x8c475822d0462 0xd84439836501b6 0x17e43778c6e845b 0x181c56b8517021e) (w 0x26043a585d108b2 0x19dc406802311d6 0x2434368876b0d9a 0xd9406d895f18e2)) (q (w 0x27b4273836110e6 0xfac40a8ae49247 0x23ac491839107d2 0x27b4273857f0abe) (w 0x31442968a1a87d7 0xdd2491c57f1606 0x8c2fc823512be 0x27aa4afc36501b6)))) (q (q (q (w 0x14ac119890d046a 0x248c1f5895f0a1a 0x36c01189ed09ce 0xfae1b0887306ca) (w 0x23ac5c184e70cf5 0x1d2a33dcc510afe 0x1dac30385d11302 0x243416683710da2)) (q (w 0x145c5ba83170cf6 0xfac1148c510bf2 0xd9406d802311d6 0x8b41b08873118e) (w 0x187c1088758845b 0x243430785d10c3a 0xb0c0eb82c5059a 0x1b343b985ed0a46))) (q (q (w 0xd9406d8023106e 0x8b44878b7d063e 0xd9406d836110e6 0x8b64d38543120e) (w 0x1cf446b84331431 0x1a2c35c8935118e 0xfae1c5836501b6 0x8141088551060d)) (q (w 0x1cdc3458663041a 0x2aa423a455194c6 0x344487831711ae 0xacc29183710c4a) (w 0x15441f581d103ae 0x1b34480880d0046 0x36c34586b916fa 0x1b221f5c87306ca))))))) (q (q (q (q (q (q (w 0xc6c164807d00fe 0x1b341b983750d36 0x18961b280db16fa 0x19ee08a84b70fd5) (w 0x258c0cf820d0b8d 0x24d40ab80dd0c4a 0x67e1b280db0d16 0x1c8c068847511ad)) (q (w 0xfac22b867b02ae 0xd9406d868b126a 0x203446388730c4a 0x22d447488370046) (w 0x148c4b8890e87d7 0x258c37781d70f4a 0x1a2c49a8b7d0d9a 0x189411a836501b6))) (q (q (w 0x23a441b8023101a 0xfa46054457916a 0x115c08784a10cf7 0xd9406d87710aa2) (w 0x8c4068625046a 0x115e45a88e9106e 0xb0c16685691219 0xf243f9469b91d6)) (q (w 0x122c2908783033e 0x298c39b87690c0e 0xc5c31785d10632 0x36c5be86cd06e2) (w 0x33402a419f86ca 0x16d406c842305e6 0x243429a85690be2 0x26ac121862f033e)))) (q (q (q (w 0x148c1b8890f062e 0x2bf421f88f90d36 0x13842a88a1913c6 0x2c142b18b7d0d9a) (w 0x115c47583eb0722 0x21cc3128235120e 0x8c406885906c2 0x36c45a88e9106e)) (q (w 0x1a64116890106ca 0x1ce202ac88b118e 0x12f448687eb059a 0x129c047890f0cea) (w 0xe44582856300aa 0x189411a845707d6 0x1b3442c836110e6 0x231c116890116fa))) (q (q (w 0xd9406d8699120e 0x23ac41b88e9116a 0x8e445880d0046 0x8e0118c611141) (w 0x1a32029c05300e9 0x6045c04055816a 0x36608f8142819b 0x1d120cfc1870135)) (q (w 0x10ea116c0e712f2 0x103c4eb43c989ba 0x22e1f4808a87d7 0x31921e9c3d30abd) (w 0x57c5fc85890246 0xf061e08c688877 0x203440389b30ee9 0x7ee0fd855c88af))))) (q (q (q (q (w 0xb022a8c7f510f9 0x21345284675946e 0x228c24487b68d1b 0x36c33b86cd06e2) (w 0x226c1e488a08913 0x28f21e4c0db113a 0x17bc0e446998972 0x93c2da41c9870e)) (q (w 0xe1c2198ad68d37 0x1cf629b85b48da3 0x86a3b8c4091185 0x30bc5fc421b89f2) (w 0x95c17683768eeb 0x1fec0b187948f4b 0x17220bbc1770fb2 0x94c0bf45c98bc6))) (q (q (w 0x61e0c387a482ff 0x722129c63d0a45 0xfd41f641c9871e 0xfd63218b9087db) (w 0x16521c7c38f0da1 0x292c29f45239496 0x16560a98a9e8a7f 0x1aca321c0b91635)) (q (w 0xe1c62b46b382de 0x1e960c88a7c8da3 0x188a0b2c1651641 0x18f445d462389de) (w 0x18e631c8c0c8fd7 0xa9201dc3870075 0xdf422542a5854e 0x10ae1be842a854f)))) (q (q (q (w 0x1a12225c08d0a79 0x1924374453d8322 0x19063208c468c93 0x1a161b280db06e5) (w 0x1ba60ad86770d9a 0x23a31bc6370e05 0x108c01d408f8c7a 0xbb4173800a8077)) (q (w 0x293c33a8b5a8847 0x27c43fb463d9706 0x1c0e2e284708ceb 0x20423f9c32715ed) (w 0x159438e480d9886 0x1d363a685cc8e3b 0x51a41bc5e51891 0x104433042238446))) (q (q (w 0x5245fc484d82de 0x30d4451487382be 0x228633a880e9117 0x24222e5c5cb10bd) (w 0x22d6438889f059a 0x896099822514f5 0x94a45dc2c51025 0x8fc59248c7859a)) (q (w 0x30607680c091af 0x26a43eb8333111d 0x215e18f885691d3 0x86e2ad821b0ac1) (w 0xc2418f826d121d 0x12f41a94307860e 0x23ae07383fc8613 0xcba47ccc1f113d)))))) (q (q (q (q (q (w 0x103c444432f87aa 0x1cf6125873c9203 0x173a0e0c5e70381 0x127c57780b5033a) (w 0x10f401783d508ea 0xdec37545e797fe 0x2942483c91307ba 0x844329490d81ce)) (q (w 0xdc40eb86211262 0xee45c7437386e6 0x13410287a4921f 0xff2491c3050606) (w 0x2d5a498c4830572 0x3624afc2450492 0xcc03840d9818a 0x27ac4814071810a))) (q (q (w 0x2d324b1c89d10de 0xa8408249678aca 0x14c04c42a18216 0x25d62f181e680a7) (w 0x25e63ee831d1125 0x19fc43286ef0f21 0x264e551878501ce 0x73a4d1c9750be9)) (q (w 0x120425549a98496 0xc424d7c4d91357 0xf8c2a643118b72 0x74c28243db87b6) (w 0xfc452741db83b6 0xa7c2fa49b39706 0x4cc4c78975011a 0x2ee27180ba853f)))) (q (q (q (w 0x1f2445189e110a5 0x221c26e88848f93 0x25d65b6886e90a7 0x104403d8ad10cf9) (w 0x124c45149d99392 0x3bc41049e18f6e 0x1be420249eb81da 0xa7e112829e93df)) (q (w 0x10f42138aed14e5 0xb842d349f185de 0x19842ce808e85c3 0x1fd43ee49fb8b1e) (w 0xb5c30287769403 0x2fac2ae477785aa 0x266427485cc9407 0xeec3818afc89d3))) (q (q (w 0xe4401e883d0722 0x26cc51b86c7133a 0x2cd201ec52b14e2 0x183a381cac51582) (w 0x10d42f284750e9a 0x14dc4ae8612907b 0xe1c21a8a248a6f 0x257660e8a24886b)) (q (w 0x266638d86f31225 0x18422d6c5ad08e1 0x10f4396474d8e9a 0xd141a48010940f) (w 0xe4441b84709437 0x25563b28954906f 0x153c5d788130b76 0x133c39d8565166e))))) (q (q (q (q (w 0xc7c304868b0cc6 0x255640989549447 0x94c395814f0561 0x1ae436b82c504c6) (w 0x1b920a7c31f0d16 0x23c1f088130832 0x2f4c2d14a31829e 0x153c5d78a230b76)) (q (w 0x133c39d89bd166e 0x1824229868b0cc6 0x159404783e1063e 0x288c1db8a9a9447) (w 0x275c2d182c907c2 0x1b5c26789bd06de 0xc7c30484530d16 0x1b921b7c565011e))) (q (q (w 0x114c47688b70772 0x1594047831f0c12 0x13741c443b7911a 0x1cec1db838115b2) (w 0x2554409808f099e 0x22342cc8c410aca 0x23b411e883b0472 0x1bd4518880e876f)) (q (w 0x22dc41d836f076e 0x114c2cc8c4111da 0x1594047831f0c12 0x203a1dbc88d1206) (w 0x166462083b7029e 0x1e4294414f911a 0x153a03cc15b02ae 0x8a1dbc191032a)))) (q (q (q (w 0x12f4089402386be 0xd042c686308227 0x129c4cd8400899f 0x1296252849f078e) (w 0xf1c38d81e10935 0x43c0ac86fb0cee 0x8c42c41e1894a 0x2a8c17e82b08047)) (q (w 0x129634586b901ae 0x1d2a37dc40f0c75 0x31445ba445588aa 0x103c23484028e77) (w 0x884295827c90b3 0x182414984ae9337 0x2d724dec8131456 0x28ac32a4a238a56))) (q (q (w 0x122c14a896c8cab 0xdc4303820d076a 0x2df436687810ed6 0x68424586e28ed7) (w 0xfd411b841b082e 0xfd65be86cd0e52 0x2a8c25782fd0db1 0x24f217ec36501b6)) (q (w 0xd8442343658e0a 0xf1c524441786b2 0x30bc25e84290942 0x12be1948a668837) (w 0x163a423c5d30c11 0x94a49ec23f02da 0x27223bec31f0efa 0x8a4b6c07b17fa))))))))) (q (q (q (q (q (q (q (q (w 0x20f41c84a3196c2 0x12ec25b8b26907b 0x28f657d8022946f 0x9b44258aa108d5) (w 0x292e56987909493 0xeca526cb8d0f4d 0x173c01143b38e5e 0x132626483028b9f)) (q (w 0xc8619082690609 0x2e92397c9530045 0x318406d49539376 0x26ee5b3802281b7) (w 0x227c49b8c5b1649 0x1c0a52fc0db1112 0x26aa534c221188a 0xb824d5c07f0222))) (q (q (w 0x8440fa42e181b6 0x9b4162892283eb 0x249c4e44a6b83ae 0x19a493c0db0822) (w 0x59c38e40678106 0x265e4cb80228e3b 0x8a10cc219101d 0x17ac011443d887a)) (q (w 0x17362e680228bd7 0x17ea271c4e30045 0x16e427045fb8b72 0x17162e2802289c3) (w 0xa221bac0db06e9 0x178c01142898b72 0x181e06d86068bc7 0x8a21cc4390045)))) (q (q (q (w 0x36c2d244438886 0x168606d85a08b4b 0x188230dc0db0c35 0x36c2d1462181b6) (w 0x187606d861c8b47 0x187a26cc0db09b1 0x16e4143461f81b6 0x17962f28022850f)) (q (w 0x8a141c2830045 0x36c1b842818502 0x169e06d85a686e3 0x8a340c0db0d01) (w 0x16e42734a15942a 0x28b62dc8a2c89cf 0x8a51cca390045 0x36c36c485d90ba))) (q (q (w 0x29be2dc8ae48db3 0x8a539cb010045 0x36c5be4925924a 0x1a2e06d868a94f7) (w 0x298a3c0c0db0f01 0x36c3c24a6381b6 0x18d606d86348f0b 0x8a53ac0db14e9)) (q (w 0x17a401148319062 0x29f606d8aa28bd3 0x8a53fc5b9157d 0x16e44f1496f92de) (w 0x19962dc866493c7 0x8a0e6c5b90399 0x2c1c0114a2f945e 0x2a7657f80229537))))) (q (q (q (q (w 0x112a54fcb4b0045 0x189c011444b8b72 0x2a8655680228c4f 0x17da239c5b908e5) (w 0x36c0fc45f78b72 0xb7e06d82de83f3 0x8a4cac9950045 0xae401146df8dbe)) (q (w 0x2a8e5a780228573 0xfea330c0db0cc1 0x16e447943fb81b6 0x2a3e2dc8a8e91e7) (w 0x8a552caf10045 0x1dec0114aa9968a 0x1cae06d872a8ef7 0x8a41cc0db1071))) (q (q (w 0xbbc0114227844e 0x28ce519802285df 0x8a099c1330045 0x2334011498f931e) (w 0x21164228022919b 0x1e1a556cbab0045 0x36c55d478781b6 0x1ec606d87b09577)) (q (w 0x8a55ec0db1739 0x36c5eb4abf9616 0x290e5218022958b 0x2142568c5b916e5) (w 0x16e42ca485181b6 0x2b4e2dc8c388b2b 0x1a621f6c5b907d9 0x20d401146998b72)))) (q (q (q (w 0x2b566198022906b 0x1aca0b4c0db02d1 0x2ffc01146b381b6 0x283e06d8a0e95cb) (w 0x8a574cbcf0045 0x2c9c0114af1988a 0x1e262dc878895e7 0xcf257bc5b918c5)) (q (w 0x1724011433d81b6 0x26764ce80228b93 0x1ce2563c5b9158d 0x36c0b2473981b6) (w 0x212e06d884a82cb 0x18522e3c0db0b8d 0x36c3b7461581b6 0x2bee5b280228edf))) (q (q (w 0x154a205c0db0815 0xc3c011455381b6 0x16e06d805a861f 0xf2231ec63d0045) (w 0x16e422b43c98b72 0x11ae06d846a88af 0x1fca4c8c9910045 0x215401147f381b6)) (q (w 0x896112802290ab 0x8a4c9c0db1325 0x268c01145f58bea 0x179e2f380229347) (w 0x8a1d3c3a70045 0x36c46b41c18382 0x215e06d885691af 0x8a183c5b9060d)))))) (q (q (q (q (q (w 0x36c4d745b99262 0xcbe19780229263 0x258a1b9c0db06e5 0x281c011496381b6) (w 0x2ee05d8022935f 0x27ea274c4e90045 0x36c42649fb81b6 0x20de41b8022909b)) (q (w 0x8a1b7c0db06dd 0xa7c011474d8e9a 0x27c64f88022853f 0x255201ec03d0045) (w 0x10d4011495581b6 0x129606d84a4886b 0x26f20f0c0db03c1 0x36c32a49bd81b6))) (q (q (w 0x1dae06d876a8cab 0x1df21fac0db07e9 0x20f4011477d81b6 0x281e51b8022907b) (w 0x8a06dc0db1491 0x2f740114a3794d2 0x29265d987948047 0x2da2534c9371111)) (q (w 0xb2c4684aff887a 0x924122800e9603 0x224c2088660848b 0x1b343578b3e8493) (w 0x18bc2c58556960f 0x2e622abc1b10c62 0x2992585c63509ba 0x10641f24b1b8a32)))) (q (q (q (w 0x218413683c887cb 0x2c8613686d8963b 0x2c963f381671011 0x144a593c07f02b9) (w 0x12ba0e1c3a90386 0xf3c33244af8962 0x29ec38d4b298716 0xf3c25c8664965b)) (q (w 0xd40484b378716 0x104e2098860806b 0x10f41f485e71431 0x1f4c2094b3995ca) (w 0xd5610e83548827 0x234236dc24f0db5 0x217c2098877063e 0x19dc379896c8fa7))) (q (q (w 0x1b3c4c2861c968b 0x2d2e53d86cc968f 0x16345828247134d 0x16da5a6c1af1302) (w 0x8743e345b7880e 0x43c39180ce8f8f 0xd2c0a081770942 0xb8c5768ae5008a)) (q (w 0x2c140d782a91592 0x17a45a68631043a 0xd2e34589350b1a 0x16fa576c10f1589) (w 0x214c53288d10556 0x1db44428879110e 0x128a5a7c781138a 0x9b456285c1021e))))) (q (q (q (q (w 0x128c0bb8b4e8947 0x50456482c107d2 0x2b443c089c50ba2 0x27b429a86970a2e) (w 0xc5c5d4821709ce 0xd2c267858d0c62 0x2d3450481af0bde 0x2d34318821d0b62)) (q (w 0x1f1c54741778b1a 0x29ba1f4c34b02ee 0x6bc4c08a091502 0x8742c68b050d32) (w 0x128e1a58177151e 0x1d140848b7b0911 0x8452d897d008a 0x2b5c23880cf00ee))) (q (q (w 0x6b417b8bf90466 0xc5c56881a70552 0x142c56483510682 0x16c410b855d0a1a) (w 0x1a641c8845908c2 0xfa42c68455160a 0x2a3c10e81af0946 0xd8a010c34b02ee)) (q (w 0x840bb8a8f0682 0x861a58ad10552 0x2342067cb030e7d 0x224c3ee887d063a) (w 0x1cd432285e08213 0xb24343865b0ec2 0x24841b84177858a 0x18820d3c2cd0c0e)))) (q (q (q (w 0x2e4c15742178aee 0x59c3f142af8562 0xe40cf42f7900a 0x67e12e82e30722) (w 0xd060068075096a 0x5d21a5c25d12e1 0x2b2c1a582f70682 0x2fe41ac84130042)) (q (w 0xcc0864341897a 0xbb400743e98846 0xd1c611446185ce 0x1b2c2308377021a) (w 0x14a244c45f07d2 0xb8c1c8819f0072 0xbdc1a081750912 0x57c565834b04ba))) (q (q (w 0x2fe41ac84130042 0x3c0f4810c80a7 0x18a44d283470b62 0x1c620f4c46106ee) (w 0x9c5b7434782ce 0xd1c019819f17be 0x14c0ba81e900ea 0x9741a584130042)) (q (w 0x2fe456582f706b2 0x9e25e834102be 0x2fe2029c4bd02e9 0x2dc519407598c2) (w 0x2520baca9b147a 0x10444388791175a 0x136204ac86b081e 0x16420980951332))))))) (q (q (q (q (q (q (w 0xe4c1df886500be 0xbbc15c896f1032 0x28ec1c884a7078e 0x10f451c849f142a) (w 0x5d451e8283153a 0x2a8a04ac86b09ca 0x67e0ba8a3d061e 0x2bcc40c8a910129)) (q (w 0xa0c21e8a3b0572 0x2564358175147a 0x5d409582b91541 0x4ac41880948257) (w 0x2d45194095833e 0x127c03182b91032 0x210a095c43d15ca 0x253c5ed419f86be))) (q (q (w 0x261438d885110ee 0x29442b186790cee 0x217c3fb87d50abe 0x2064548832f1552) (w 0x129c2098499016a 0x28cc06882b90256 0x138c4ae827710ca 0x12420f4c43d012a)) (q (w 0x102403f807d0cb2 0x19f437b8913080a 0x1fd42468aba84bb 0xa0e38d877309b2) (w 0x1f5425e887714f6 0x210c1af885f14a2 0x218c40b886904ba 0xe4c09584a70826)))) (q (q (q (w 0xebc432854301a2 0xf1c4b784e3075a 0x1fdc07687b3013a 0x17342e88095033a) (w 0x7a450a83d515de 0x7a621e82b91466 0x1de449a8a510fed 0x34425384130c3e)) (q (w 0x27943ea83291466 0x13941d1898110ee 0x4ac435896f012a 0x98404f87f684bb) (w 0x217c12e85d10b9a 0x10f4431881710d2 0x260443b89e50faa 0x25bc04a84e50746))) (q (q (w 0x67c0f4812b10d6 0x1be458a86ea812b 0x11f424087850cc2 0x114209886310d2) (w 0x4ae2a1840f012a 0x266c5dc81df1341 0xe420cfcaf1166a 0x2c8c2bf85e9019e)) (q (w 0x67c4c140cf89c6 0x260a0cfc09509c6 0x136c50641df812a 0x77c42a85e503d3) (w 0x9763c0876d0872 0x101c2108a4b0805 0x136c28185170b5e 0x94a17bcb230b02))))) (q (q (q (q (w 0x9bc30988610586 0xe440ef85350826 0x1b5c3b6825d05ee 0x1e1434587810df2) (w 0x21b4039886b10ee 0x2540958871033e 0x178c4ab407390be 0x77c0cfc57f0ef6)) (q (w 0x21ac095887100e6 0x254234804480e7 0x93c4d9407380e6 0x48409288188257) (w 0x97614d828683bf 0x1a2a137c9c50f01 0xa8c38142f78d72 0x92c1238bb90d8e))) (q (q (w 0xd0624287b2861f 0x2b6a1a3c2cd06e1 0x285c452434b8622 0x261453143ad91d2) (w 0x2012210c647077f 0x181a230cac5022a 0x129c4bb44858a42 0x12361618b2a8913)) (q (w 0x6c44c8897f1369 0x2d6405e858e8947 0x6c40d781ab1082 0x2d244418a71046a) (w 0x26341848976896b 0x18ac184898c899f 0x6bc27d81b105f2 0x16da17cc4b509f2)))) (q (q (q (w 0x13dc3ab8661046a 0x25dc253831709f2 0x26341a187e302f6 0x2d6425a82f91106) (w 0xbe60d781b10356 0xc260d781b1099d 0x123225ac3e50cc1 0x21ac05e8253068e)) (q (w 0xc24420831f0002 0x220c53d86cd16b2 0xc260d881ab035e 0x24ac11e89bd121d) (w 0x20ac27583eb0fea 0x6c40d58b59115a 0x239c53d8747035e 0x22fa246c8bf05f2))) (q (q (w 0x2d5c3b3895b0fea 0x6bc0d881ab16b2 0x122405e82f911ce 0xbe4246884085f3) (w 0x238c5ab876712b6 0x2d6427c84f503f6 0xc240d781b10356 0x128a05ec9a7017a)) (q (w 0x220c1ac886b08c2 0xd343f1831706ae 0x2f20fdc0bd131a 0x252452c42f986ae) (w 0x22b441582c70c0a 0x6bc420848b10d6 0x1da449781ab0362 0x7ec4798a7b0e8e)))))) (q (q (q (q (q (w 0x2f41ac82f90946 0x123c47388bf081e 0x14420d5c08d11de 0x18fc59788df036a) (w 0x1a2c3b486b90356 0x23447788f314f6 0x239c17c88830946 0xd6443584f709ea)) (q (w 0x2f41c681fb017a 0x1640318144811b 0x2f6222878480c7 0x24420d5c18118c9) (w 0x120c45141af91b6 0xeb447488788363 0x5160c1814483f7 0x18e0af806317f1))) (q (q (w 0x173214ec29d0509 0x3f406485fd128e 0xb1e0a4814308be 0xbe630385d3035d) (w 0x2602184c08d0721 0x2344e7434d811a 0x46046801086af 0x2a007c08d001d)) (q (w 0x23453f400b811a 0xe460468696871b 0x27921d6c08d0c99 0x23425f4445811a) (w 0x1186046862688bf 0x1302244c08d15ad 0x234509448d811a 0x12fe046871e8947)))) (q (q (q (w 0x402260c08d15e5 0x2341714101811a 0x133e046856885c7 0x108a275c08d17f5) (w 0x2342fa4423811a 0x13de04689a289eb 0x20da27cc08d0e75 0x23438144fb811a)) (q (w 0x15a60468a1a8a43 0x20f222ac08d08a9 0x2345034577811a 0x16be0468a368b1b) (w 0xfa2122c08d0489 0x23406743e9811a 0x67e046819e819f 0x148a046c08d061d))) (q (q (w 0x2974218430f87de 0xe7405e84490152 0x1a0453e804700fe 0x1d5c2298b8a8153) (w 0x10c6304842111a2 0x246a229c4a7053d 0x1be439b891314ee 0xdec1bc878514c6)) (q (w 0x1ec4f745238a86 0xdec1bc87fd0f0a 0x269c291824f0f2e 0x4840a34523914e) (w 0xd7c43d45b7888a 0x19bc386893514a2 0x4545e845f581ce 0x1ec0b1835f10f6))))) (q (q (q (q (w 0x17442e98a4282c7 0x4fc45c81a70866 0x16cc4df88b70a2e 0x148c4588a4f0b6a) (w 0x34425383fa827f 0x10cc4db84750e5a 0x1ee409f840705c6 0xd6c448831d02d2)) (q (w 0x21ec08a824f02ce 0x58c3cb87db06be 0x59c2fa88a90fb6 0x138c0ba413f8fb6) (w 0xd6c448416386be 0x94c53585ec82d3 0xd6c44885f5863e 0x170c3ae86d70cc6))) (q (q (w 0x22ac1bf816304da 0xd7c43d82a906fa 0x2e0a2fec5231162 0x13e2310c57f011a) (w 0xdd41a38235062e 0x4c40d34627859a 0x314428b831708be 0x4c62bf85b109f2)) (q (w 0x4c411489f3132d 0x22dc31386cd138e 0x15fc1ad88910c42 0xd7c43d85fd1172) (w 0x148c458837d06fe 0x5c40b4413f827e 0xdf41bf89f282d3 0x293c45b45fd90f6)))) (q (q (q (w 0x22e444882e3118e 0x138c067835b1472 0x43c1af887b0bfa 0x1d543cb8723049e) (w 0x1c1c03d86d7126a 0x39c337822d0e1a 0xde40b4813f1152 0x229c29188b106fa)) (q (w 0x11742f3413f9092 0x29cc5918aa30612 0x4fc3fe416989c6 0x101c34d8796827f) (w 0x229c202891300f6 0xdec1bc86350dee 0x18d2116c5170ffa 0x8b4281835b925a))) (q (q (w 0x4fc457837f06f2 0x12f403a413f9092 0xde437c891480eb 0x229c09f88b306f6) (w 0x10e442a413f8f0a 0xd7e18e86a2845b 0x4fc43183611091 0xf3c1ab849e827f)) (q (w 0x4fc06980d486f3 0x150c50f855281a7 0xdee17185b281ab 0xdf60ab891906e1) (w 0x5b611f816d0679 0xe4c1bfc42908ed 0xdd2202c5030b86 0x144a23bc1591232)))))))) (q (q (q (q (q (q (q (w 0xc4c3ad83570a5a 0x1362291c02f0752 0x1b4424f45fd8812 0x2a1c09646218866) (w 0x62460b46298942 0x18fe49c83088313 0x11d2063c437018d 0xef40ab443786ae)) (q (w 0x4fc1b584b4877b 0x19160b58810896b 0x11ee1d4843d08f5 0x21c448488c71111) (w 0x2ec2326c90b113e 0x2f84416451f8a3e 0x203a337c18f032a 0x24d4345467d8906))) (q (q (w 0xac44bd81568d2f 0x1a6e5998b1082af 0x11ec01683a91461 0xea6126889e805b) (w 0x202a0e1c5330385 0x23420b3c7e902ce 0x31aa23dc89f14d2 0x9a410281d717c6)) (q (w 0x1ec423d8a5f0cfe 0x20cc3c28a7d0e56 0x1fa4444880b11ca 0x4fc44f8c5b14d2) (w 0x11ec156872a8a67 0x21c4534888914fa 0x43c63089a706c2 0x4840b3880b0252)))) (q (q (q (w 0x3ce07984748253 0x202a351cc1b113d 0xa0c485470382d6 0x1c0c48f872f14f6) (w 0xebc4628b690a86 0x17342e8845d0612 0x28cc07680b70f8a 0x129c51d88e5001a)) (q (w 0x4fc2218129093e 0x1c22141cc11016f 0x2fba383c13f00f2 0x15cc08681e3043e) (w 0x60401c80990126 0x111406287070f46 0x101c23e80771686 0x19843408a7d0cfe))) (q (q (w 0x129c47288330f0a 0x202c073880b1112 0x4a424f80b711aa 0x87e43882830886) (w 0x1e8c44f8039130d 0x1f14062816f02e2 0x202c0b38703088a 0x4a424f821f02be)) (q (w 0x9344d3421f8886 0x304a141c377049b 0xefc30f40b7816e 0x227c2e6831f0ba2) (w 0x242c22183590502 0x2de10f80b686ef 0x304a10fc3771111 0x127c253821f0e5e))))) (q (q (q (q (w 0x2dc140812915aa 0x1aca05bcb490886 0x202c5a1849f094e 0x15e210fc7a3118a) (w 0x120449382370476 0x39c03d831f0dd2 0x60c405890b113e 0x41c0af821f185e)) (q (w 0x4a447288330f46 0x4fc43888c51112 0x60434687e880f7 0x59c346418382be) (w 0x40c01c85b70fd2 0x2bbc05882610306 0x40e4058009001a 0x40c4858a410911))) (q (q (w 0x4a403d880b01ce 0x240068aef0162 0x9744388889017e 0x2dc14382990516) (w 0x11d203dc8d50002 0x2fc004800d15de 0xba40dc86568013 0x4fc07386b5056a)) (q (w 0x2fe5a185328163 0x3042081c0ed08e9 0x265a4800900f6 0x10241ce8b150cc1) (w 0x1964349869f037a 0x1a0408c807f0cae 0x4fc3c286f914fa 0x5c4630889e80f7)))) (q (q (q (w 0x197415a81d300f6 0x20cc04e87810db2 0x222413688c511ca 0x235407380b71692) (w 0x25941af41679016 0x4438418395ea 0x34079416782ce 0x127a079c167087e)) (q (w 0xb4448482b7088a 0x1ef436c87e90586 0x19fc40587c501ae 0x87e438826d0f0a) (w 0x3040628c61017d 0x4a404e80f3043e 0x2405b8b491112 0x1dba004c167087e))) (q (q (w 0x4fc002409d960e 0x2de09f8656800b 0x152a079c13f0cb1 0x4fc3894129827e) (w 0x87e09f838282cf 0x262a12ec13f0dc5 0x4fc3724281827e 0xade09f8688850f)) (q (w 0x193a1bbc13f0c95 0x4fc58b4383827e 0x152e09f87628a67 0x1baa15ec13f0579) (w 0x4fc42d4573827e 0x16de09f87828af3 0x2ae2088c13f0221 0x4fc5c345cd827e)))))) (q (q (q (q (q (w 0x193e09f8b8e8c97 0xe5a04fc13f013d 0x4fc3ef4397827e 0x14a609f85288caf) (w 0x12aa2bdc13f0af5 0x4fc08e44ab827e 0x196609f8ba2823b 0x14f2248c13f0921)) (q (w 0x4fc2e3453d827e 0x1a2609f86c88b8f 0x27da312c13f0c49 0x4fc34f468d827e) (w 0x20609f80808d3f 0x24c21f2c13f07c9 0x4fc1b746b3827e 0x1b2609f877686df))) (q (q (w 0x1e2371c13f1735 0x4fc3b54079827e 0xfd609f83f48dcb 0x1322375c13f1789) (w 0x4fc4d544c9827e 0x2a609f80a88e07 0x130a09fc2750565 0x4543d842758da2)) (q (w 0x21e456288608da3 0x1f5438e88768e0f 0x240a384c86f10be 0x21bc44e8887118e) (w 0x11f40b3470d920a 0x1bdc3308b150902 0x10f424f46f78c6a 0x21042118bca8e27)))) (q (q (q (w 0x1bc048825704a2 0x5c43d488a50066 0x20440af866902de 0xdc2b480ae84a3) (w 0x57c128809112d6 0x5ac3e58171114a 0x20440b787a900de 0x30f419b42518cd2)) (q (w 0x3140578145062e 0x1bc042896b0976 0x1a2c331835910ee 0xfbc12840af914a) (w 0x1ea4037815f012e 0x25e334881102de 0x57c04b80af134d 0x1ea40b587cb0cd2))) (q (q (w 0x28cc408817102de 0x22940b787a9049a 0x25aa04bc81102e2 0x32c0598309074a) (w 0x944db896a815f 0x2bc06681050612 0x57c334847908ea 0x9632287cb012e)) (q (w 0x2044012816f0f51 0x25e1ad8a64804b 0x194a057cb150d3d 0x1d5c19e833105ae) (w 0x2ce53d86cd0e52 0x5161ce83950cb1 0xa5a126c3cb1441 0xb542ee80c304ce))))) (q (q (q (q (w 0xe0c15b86830632 0x202a061c1bb0d22 0x222418c86530cae 0xc120ddc83311ca) (w 0x29f2128c303009a 0x1a12133c72b055a 0x324613420f841e 0x27140bb4297848a)) (q (w 0xcf426e831b125a 0x163c3ab86350f02 0x20cc47288ff0786 0xcde1bb8652860b) (w 0x2a921adc24f0751 0x21462a43a989c6 0x21e40b887f887df 0x20440b888a48847))) (q (q (w 0x1b41a8814c8ad3 0x1776179810c829b 0x86a31ac06b1855 0x120c445421b9582) (w 0x2fe406585dd0c8b 0x57c0be8589006e 0x18d404846698996 0x313c08283ef01de)) (q (w 0x5f401b80cb0cd2 0x57c2c4824b17f2 0xc2429c85b487df 0xdc2b783ef05c6) (w 0x92c2c4817d17f2 0x103c0f043ef82be 0xe744f787848a73 0x7f60fe8bb48c6b)))) (q (q (q (w 0x52a334cb3110e1 0xb8449f82c30a2e 0x31d20a5ca7b067a 0x1a141ba82910772) (w 0x35c0ab47198d9a 0x2ee415186c68e3b 0x9b4168871c8547 0x27fc4a5834685a3)) (q (w 0x188e31186068e3b 0x155e1a7845f0aad 0x198238fc813050d 0x1be4204840107ba) (w 0x96c29743dd8f0a 0x169410987188803 0x93c4d3472f8b4e 0xc6c0e882e48e6b))) (q (q (w 0xd1c1e189430632 0x3bc01982a08e77 0x3140a680108543 0x3b41a6872c829b) (w 0x10f44b78a330746 0x1d761d183088e7f 0x1d1a3b1c3d1097d 0xfcc048476b94f6)) (q (w 0xe943a940998132 0x1bc03683090016 0xfcc015809287e7 0xa84082810b0196) (w 0x2fe42c480ef0066 0xfce630815f02fa 0x5f23a9cc610b11 0x1d4e63087530066))))))) (q (q (q (q (q (q (w 0x944eb808b0f31 0xfc420380070c62 0x2c10e84eb046a 0x264150810b03c6) (w 0x1a8c01589390612 0x3bc08280cb05c6 0xfcc5fc817d0ea6 0x12ec0af8c610b12)) (q (w 0x41406589390612 0x5f43a9815f01de 0x211a003cc6117f2 0x4943cc8149062e) (w 0x2fe40af806b1632 0x48424e402b8b12 0x2de4615408b887e 0x31845fc80070116))) (q (q (w 0xc0c18b82968133 0x269c03381eb00ae 0x57c136868b0cc6 0x1c615806b0846) (w 0x16240be803917f2 0x20c4d3406798c2 0x104c07889450126 0xe4035815f00ce)) (q (w 0x28542c4817d088a 0x1c61581250132 0x1112033cc6117f2 0x19c07680c5019a) (w 0x16245fc817d0132 0x1dd4012406798c2 0x34076843f0242 0x966308bf902fa)))) (q (q (q (w 0x244041c245134d 0x32406583090072 0x1ac031805f07a2 0x942b48c2b097a) (w 0x2fe40be800702be 0x960338c610b12 0x6ac0a480c906a9 0x125c238406380d6)) (q (w 0x24c04883bb00c6 0xf445e483090072 0x5f40af806b00be 0x185c630858917f2) (w 0x111401c8c4e80c7 0x51c14d82228133 0x31421f80c10132 0x1c0af80631856))) (q (q (w 0x31842c48bf902fa 0x48461540638c2e 0x19c0128063024a 0x960038c6117f2) (w 0x6aa031c14f1221 0x34459040678196 0x30632d82868133 0x26a078c0ed1375)) (q (w 0x1ac06480fd0106 0x26c0f1810a8107 0x17c5ea409b806e 0x1114615803905de) (w 0x10f43898a150206 0x5f4003815f024e 0x94630858917f2 0x32419d814280bf))))) (q (q (q (q (w 0xd74144831481fb 0x30ac09181f7024f 0x6b4036833f01b2 0x5f4012800702be) (w 0x17c630858917f2 0x9407e812681b3 0x96c2b7412782be 0x51e1df861c8287)) (q (w 0x211c3cc83d30ac6 0x79c445414f8ba6 0x50c351805f029e 0x364007817d006e) (w 0x31840af8bf90b12 0x17c2b4838b0bf6 0x32c21d414398c2 0xd0c0be84730bf6))) (q (q (w 0x299c445414f97f2 0x57c21d85dd094e 0x6ae2c4817d006e 0xc241dd80830135) (w 0x50c2b481ab0196 0x3c09383170686 0x162402f800d01b2 0x5f45fc812301fa)) (q (w 0x20e630815f004a 0x3184351802b00bd 0xbcc29d86108057 0x20c01d802b1116) (w 0x6ac06589a50612 0xd0c2b48143029e 0x17c2c48127062e 0x48c07e800f001a)))) (q (q (q (w 0x94630817d17f2 0x15a2015c0d902be 0x2fe401289d70226 0x96c351840718c2) (w 0x15c3cc8093046a 0xac0ff806500ba 0x48c07e800f006e 0x2fe40be802502be)) (q (w 0xae06c8c610b12 0x3f400880370209 0x30ac08f80ed018a 0x94003815f0056) (w 0x31842c48bf902fa 0x9e4063402b81b2 0x33401b83090022 0x313c08f80ed018a))) (q (q (w 0xac035806f1856 0x5f45fc858901b2 0x940038c6102be 0x461618612800f) (w 0x963e1816b1011 0x42a015c0c50219 0xd64048802b178e 0xbb412b8037000e)) (q (w 0x1e641a483450026 0x4f4086402b82be 0x4c17680370056 0x1e640af83450692) (w 0x4c17382828057 0xac0c3815f00da 0xfa45e140378f32 0x4c064818506b2)))))) (q (q (q (q (w 0x61c003815f030a 0x240a009c7990056 0x132c00982f10906 0x309a009c799000e) (w 0xdc00980c50242 0x2022009c0250056 0x2c9400987a102de 0x2dc34e81f28027)) (q (w 0x2b140248325004b 0x45407180dd1096 0x11aa015caf518d6 0x85c10f40378852) (w 0xb744c486bd064e 0xa44149861e8077 0x12b434f403b8076 0x17603f857880af))) (q (q (w 0x241202fc0d11465 0x129c2e885d30c5e 0x2cbc28081b280cb 0x1c9c2558335163e) (w 0x1b60d0865b0dda 0x1b413285a90561 0x19430381d90dd6 0x29ec3b488e1105e)) (q (w 0x1a2c35c8a630eaa 0x318444e848b091e 0x83418b848311a6 0x167c2da88fe80cb) (w 0x101c11a86070a2e 0x162c57e843680df 0x344282862d11ea 0x13844a182b30b76)))) (q (q (q (w 0x1e043b6868b0d72 0x120c4698c61113a 0x174c48286010ba2 0x7443b886e48107) (w 0x175425a88ff0106 0x194330806f0c02 0x22744b188d1062e 0x23844178c610916)) (q (w 0x29ec3b486cd0552 0x6c0fc40658bfe 0x11a4299406f8032 0x14c41a6408381be) (w 0x2c02048c29f133a 0xc6c3424093863e 0x3163758b008137 0x31e0de80b70d25))) (q (q (w 0x2cfc064c36714d5 0x293c127878a8197 0x1ffc2038a830822 0x1f408c805a819b) (w 0xb3c0de86910706 0x1ae41368b3f056a 0x39c5df405b8d16 0xe7458a82bc81b3)) (q (w 0x1e7a06fc7f5081e 0x131a07ec86d1712 0x1ea082c7911496 0x3644ec81b70f3a) (w 0x19bc07e810501ce 0x19fc37c86b90eda 0x1e143458781022e 0xfd9326)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(2,1805962143481282566),(3,1761313),(4,16107331696),(5,98967590600839),(7,98967590600843),(8,16712007737),(9,15704342561),(16,139104395567159),(17,136901345615986),(18,32038157726939636452900870),(19,139104395960353),(20,127001244287006),(21,5801053904892124562017184873963549),(22,1058472920454586482),(23,14430126215),(26,53198971783196262018416775),(27,116006262300722),(29,34712057846536005809471313895814696332731686862872),(30,9187564043225575850098),(31,138554573168781),(34,14362787926),(37,100957481266335730660638790),(41,139103053217825),(42,14765187219),(43,1837537374155546711),(45,164715775311175016414308909852840652062726),(46,123615579906890551015989263),(47,14429339671),(49,623996741834561727563032961079),(50,70726625077493879454228512),(51,66498779098929819039178891),(54,10215629342199853625090585176947260403503561272684168151732562137255837730),(55,517972787932028935),(56,435807790716356108556700885127),(57,581888040229869106081342677015),(58,16980353057),(60,963203790936997240536834424849),(61,136127403725285994049282505562781470867474),(64,23575307942155871548686342),(65,1012735900651472686632214454295),(69,990910129078771859),(70,1121528813869998255),(71,563009333223759931),(72,139104932913266),(73,4611978784842451255321),(74,118209714733110),(75,517972787999858726),(76,680106769611423799),(77,11806208973588706730016),(78,284745856257174233466464870422),(79,37782621477511771707400221),(84,282281462007011051268118667286),(87,123322756476144509667369030),(88,421969577030705656456758333513648002187274),(89,960679253881880512021227913248),(91,1823976541990764550),(93,1058472916428152946),(94,47834259308566),(95,72542633564357355266506770),(96,247613398103517349159771635746),(97,312047499297970129331924029042210458677167662586478598),(98,20771215905378286051322624052652408857),(99,30829084315358019092299782),(100,6368961373795884011951493940174897),(101,52178486666293329288804682820804288534),(102,1121523312552976414),(103,1139543212648358002),(105,15089589791725851959306),(106,69520318695538267999698986),(108,93695994163116321102151711),(109,8117089873214856159274),(111,3925396716716939097659451161418642569640017951),(120,118207768846450),(121,1841990940500246534),(122,3408064),(126,4665404862539756725048136813510687),(127,1040455772025577647),(128,9335174030111238922385),(129,118211594100883),(132,7084387479602300649504),(136,15089589791726120427526),(142,17530678889124769464139782),(148,500916249596007452945182747866694723174472),(149,9187564043224904753297),(152,5132046387853694033956232042569760),(153,1139547609687883890),(155,284752505349182113926925770781),(159,6288304630892586417713187142393894),(160,1139543211641249949),(162,465525387689586840804952077868457921830927),(163,68727262249020),(165,4169324484365897695262),(166,5131994377749018893908951772061841),(169,139103993348301),(171,16926990841650492131721238),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(176,105563586494497),(177,8671010164367127076978),(178,19647221500728248306376718),(179,37480390175749196260900892),(180,1085496718316462194),(182,508942495779119121),(185,8892168412026620747834),(186,1017931725769457778),(187,276899572657911084732245871725231149004965029429477410),(188,1139547611097038878),(190,12886147105),(191,139104932995150),(193,2398342469450127876118),(196,4219246335129771293613252360093832),(197,914332989407846546),(198,7084401006901038776476),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,1139547611097555058),(208,14905419600110310195234),(209,9298240006262598221958),(210,99515601338502),(211,36574286156377732552253472),(215,138555109851260),(216,136352327458880),(217,194620672491619),(221,39880612679051971493057484462653366282),(224,136904365744242),(225,1121523315238051975),(226,139104932823221),(228,139104932765884),(229,139104060145757),(230,1135044009322422387),(231,9335137998015349260457),(237,1612345298024603689),(238,127008761258150),(239,819741454247182390),(240,7747992842361058353166),(242,35737819283481),(243,16712106153),(244,13208990287238907355206),(248,30225285546889652440727562),(250,277331515939561726011110653986),(252,517972787932479526),(253,1135012671697158205),(254,129758144094347),(256,76473450479738993235148974),(263,284745856294081232413839851546),(268,16644243486),(269,1058456975187476648),(271,1805998431794724936),(272,1121528813870252205),(274,1139547609687761010),(275,128107534303346),(278,136904366006386),(288,247607352588871973286095110160),(289,1139543208688459933),(292,864741710285242385),(294,13355924648407215857675),(296,1414163272303001611),(297,11806479192865622130720),(300,66526628151328),(302,1824012830304206920),(307,18136064266755552825303066),(311,371),(313,11289668611578937106450),(314,9298194962574374174876),(315,128108541436114),(317,129208119345182),(318,1044962122311319761),(319,10551785325185745502233),(320,1747451636638908488),(322,837769598330101906),(323,1837523629186318408),(327,921139219441970303187357958226),(334,9335043395481851289746),(335,139104932823154),(337,136905372786869),(338,8117526763068829286534),(339,2028471242300489109506482273075206),(343,93702598165047054264844328),(347,1769969634775760968),(348,14429511794),(349,1139547610493149365),(352,1121528812594897041),(355,188591442872195216207427061292494920106301537737867378),(360,299616248301339463385859964953),(364,1116992773347090489),(367,63779392733266),(368,62129386946608),(369,132505379938449),(370,277328793864097631546246447120),(372,1819518574713471015),(378,1116998272918601785),(379,311),(380,931007081019790585770514645048),(382,19647221536770239666315286),(386,39881586242154793436902133908132724768),(387,777502511240898437642916806682),(388,14228750536),(389,1139539913106604205),(390,9664208929),(391,9298244509318241820877),(392,1135044011469906035),(393,127008022642823),(400,11585073224685896048666),(407,1058464120469282930),(410,2515266397298923014271456770277404),(411,247603725516224686323537100806),(412,9335137998014275797193),(414,35737886392352),(416,100065759387702),(419,11806461178467179749408),(421,76171514199764864320847987),(422,16980353224),(427,118211661627592),(429,797233351043711040),(431,11584848044704326213661),(434,123323051687096784127180818),(439,170161124172583240076370522944585802842146),(440,1441187618913452064),(441,64475265903537215234865257122017591328),(442,1441187618644951072),(443,1751918947952836614),(444,8670960624772635492506),(445,1085497266796888209),(446,19647258430245742634549270),(447,118210788769875),(449,1769933346462318598),(452,297137347494716228791800496162),(454,9298280541963484373107),(455,139102651064474),(456,1139547610761756872),(458,12618090908207934595091),(459,8276050094276458866467115964661770),(463,111229698818183583326920775),(464,12027736550504451858438),(467,1139531664151781490),(468,71032915243979706371031154),(469,1139539913106628796),(470,76473745650166570851860680),(473,960749673774033640112840310822),(475,199018853261347),(478,18136064199188913963876374),(480,131957033410763),(481,544971292731113504),(482,20106845313730116569565395107298164752),(484,70730646814484620961644594),(486,1486246156249423882),(493,1630361895557537869),(494,43435876941838),(498,279804675123404139547209375778),(501,563012083009577008),(502,130306490867827),(503,1085473075057991713),(506,2535600812172100020686518409756689),(507,1139514620849135674),(508,1139547611030405333),(509,3394561215127013769238),(510,14362820694),(511,12322785372643846045710),(512,1085494517749325969),(513,1504246261309030414),(514,7505377983404543734616880419979314),(517,4464621016580431937568),(521,12214255649),(523,1499200),(525,61484137663773996925431986227134291995),(528,563012083009683516),(529,105565598990369),(533,2332724718724998253256490438705158),(535,1522263958689046546),(536,20771621605576233774097302412956287008),(538,126458267345010),(539,118211191832726),(540,14295916658),(542,14430134386),(544,132506923409578),(545,14161174642),(546,14832697501),(549,76171514195260713998024819),(553,139104931954781),(554,9335151512113034797232),(555,70730646814484620961529886),(559,139103053611165),(560,1139522869333803122),(566,1540278906820018198),(567,73752592532275843088703636),(571,19647110820264355939172366),(573,72542633564357355064721440),(575,131953609809974),(578,13872496542763081728041),(579,6715317436811363737627),(580,139102315413658),(582,76473450484245341574242449),(584,224307083575321),(593,98967590625448),(594,18438295717155610491609113),(597,1837523629790265373),(599,563016481592795165),(602,2292159901028889030869387816869922),(607,111064097464474),(608,1040449725651320946),(610,62870636662092568835793031),(612,52174227224088951577941800193437548550),(613,14362001441),(614,26296202859679909463449614),(615,1121528812528042168),(620,193520221159456),(623,194621209395299),(624,15705333875),(625,129208120270962),(626,15705358563),(627,15436898419),(628,614085060385566118166249226354),(629,98967926169768),(634,9335173996571838972018),(635,1139547607003398258),(636,1139543212648005808),(637,75264155635162102235725938),(653,1657386792527913033),(655,1612355193965133897),(656,9187564043223227007144),(657,8892371093253117788295),(658,13282160193960348811304),(659,13282196222757367775272),(660,14351832620417824284678),(663,1085494517749383337),(667,136905372598441),(668,7748141461148761579534),(670,2515296122368783587787465577086982),(671,9150670557827942711496),(672,1139543208419590174),(677,36272091640008665385730100),(680,12987345559550796709920),(681,58830449360938),(683,1139543210299138205),(692,138551351017505),(697,6774587281134231325918179115991110),(699,9187446934790850691186),(700,15089702383366206349318),(701,37480722275694266527842348),(702,13429788193594314162220),(708,12886081569),(710,1040453024387145842),(711,562985691509030944),(713,9335174029561348718773),(714,1058470171608981619),(715,1135039063399170220),(720,1657386792527921232),(721,1657386792527921200),(722,1657386792527724592),(723,1657386792259289136),(725,1139544862318485692),(726,9187577554025263587538),(727,9187564043225106022514),(731,299613227610234533879222730786),(732,102263642071154),(738,134705409843314),(739,145657469609199642671983077534381105168402),(740,1139547610090717298),(741,9150449853955188408377),(742,33853944816845430664527916),(743,124258908258418),(749,14020088512500382261301),(751,13724918087124272185396),(752,921139219441970303187357696050),(753,139104933027954),(754,136905641074802),(755,129207381975154),(756,139104060350578),(757,139104664068210),(758,11806479192865622065184),(762,53175488817531951890484530488921219104),(763,9150688572223633391731),(764,1139543212648366256),(766,1585317651671523360),(771,1693419988130267192),(772,563013732679901244),(774,1121530463137374361),(778,18943791099827918869356493720864964640),(780,1121523315976626377),(781,1711436585663037532),(782,1711436585663037500),(783,1711436585662906428),(784,126458267345050),(785,511804786775564539324151757568452537450530),(786,2028436574538595664740951072702495),(787,792358098593123057195991621664),(788,990902981179441290),(793,14020088512500852293692),(794,463918595677175822),(795,563016481593196636),(796,563013732679901276),(797,68724845707293),(798,623997044324487282061497999474),(799,968390481808662663),(800,4612231016111888105551),(801,1053963272775196819),(802,136352327458849),(803,14020088508102268911676),(804,4612231004564197179423),(805,1824026575273435208),(806,6490995069910590485377454237941792),(807,1837537374155546696),(808,75264229273503114548084790),(809,14315123789751604543522),(810,8295815049477050233384640035700768),(811,14351814606019314769930),(812,195612056885992719552767737871),(813,15089887040847405711394),(814,3449143),(815,41875550106098430973608688668591390752),(816,6174670880),(817,3547451),(818,990909579994415219),(820,8855274924974552252467),(821,3481873),(822,3186967),(823,1612415116274950179),(825,3318043),(826,864791192133902366),(827,3383583),(829,132504910127280),(830,16643711006),(831,3514655),(832,17594266599438),(833,14499591230488700059682),(835,14794739135668052885538),(836,1115125743146102711470055765401584230054576134),(837,432),(838,36271464324609369694601240),(839,3186983),(842,3350823),(843,287),(844,1139547061341495411),(845,1040449724912812182),(847,224307083665484),(848,136905574121529),(849,131954281152545),(850,3186995),(853,3350835),(854,3187043),(855,3383607),(857,123323420558927864206196765),(858,11437373169657520209951),(860,3547447),(863,3383611),(864,3416379),(865,66498373085891165921099818),(867,136905574195431),(868,4237642504136567911247601883808104931402391586),(869,80273610948638),(872,270248416054075421),(875,3547457),(876,30790016974870),(877,9187564030580252598417),(878,3219787),(879,8671014676764995158130),(880,3285329),(881,37783396483989684187627554),(884,19647258394216945615552526),(885,309515236398254127075517857826),(886,3318099),(887,10551893412126692425745),(889,3383631),(890,563012083009781840),(891,307039356098358474135409262620),(892,3514703),(893,563012081130143773),(894,3318109),(895,3187027),(897,2028471243509525438447118731927567),(899,58035302350015978734583834),(900,5111746632280372434350116660756511),(901,3514711),(902,6490995069910369124448569723273248),(905,120960708722802),(906,1080944184179867760),(908,8356649894051982899367662915436576),(910,299616248522722925113529073690),(911,2292159898610742275262346529480738),(912,1116972981198831736),(913,10551929453568162258970),(916,11806479223652350337056),(917,32989308665882),(918,990907379225952402),(919,560846487607681651635434046980475853226016),(922,16174686353),(923,3416427),(924,11806208973589243486237),(925,3568541202006726980070526151502835983642263568),(926,1121528812326477993),(927,76473081454763534049288306),(930,10551929453568162258958),(933,1139544862318485724),(934,75264635327069211141005426),(935,129207784300683),(938,3416435),(939,35738154827808),(940,277331515939638287204440408098),(941,116009685147786),(942,1040449725651321031),(945,923347885311082635),(947,28723126303),(949,369),(950,3449191),(951,11806208973589243494429),(958,940931153109499728499986358304),(959,1139539913106366621),(960,420),(962,428),(963,9150404751430273728542),(964,1135043453391888462),(967,1135007172125237302),(972,128655746220065),(973,1666466566462398514),(978,32040223802813787805122570),(981,1040455773166362759),(984,32989308600346),(996,96723216019005593306497079),(1000,29922832695026112912244742),(1001,9297996782740225589302),(1013,309519768837001462063827255318),(1017,14020088509751536082989),(1018,1585329197416046624),(1024,579393721486876025016562384936),(1030,1134986279256711183),(1033,123616834470152191827386402),(1034,1121528814205984976),(1036,819735405792378934),(1038,837749804301860922),(1040,864771402066083904),(1042,86322065752142),(1043,108211921663782136115421222),(1044,1824005133722869778),(1050,74962293205176722878677106),(1052,11806208974138932191257),(1056,1135006073687965820),(1058,1058472919582457970),(1059,4612231017211802509372),(1061,517946396431958042),(1062,50582836731921),(1063,13208413748962376736809),(1065,8634112156672665083962),(1067,37782916774043986778521632),(1068,12322933995829930942478),(1070,9298276030116244635762),(1075,4125806661722910743014263376384913609589063714),(1081,8117432186925086769185),(1087,117660227665978),(1093,136352327729185),(1098,28723617905),(1100,128657626120331),(1104,1116998272918429726),(1114,9150666030035837517881),(1117,1012669107979486758199131250722),(1123,96718677800160054364004384),(1126,9335174026812368273522),(1127,792729752825061391),(1128,35738154893344),(1131,508942496047562769),(1132,1085497268072161446),(1141,963872578529910807),(1148,131954280898624),(1152,1080966170586767418),(1155,6774587281134563385326454354542662),(1158,86441406101657428185833501),(1161,1504246261309063238),(1162,1504264403250921542),(1163,196819561537571),(1166,10884029392041627942946),(1169,6368939089060312379133258705018920),(1170,1058473471284658290),(1172,549957784193497929607120731413282958934050),(1173,13577366650333239771215),(1177,1139544860908757149),(1178,3547423),(1179,8855301932278463569979),(1181,136353804664890),(1182,4612194960923368349713),(1183,124523824041323385426673696),(1184,37783211921949166198521888),(1185,11437526296992653131814),(1190,37781330205429911647502367),(1191,1139543212648366288),(1192,1044962122311065775),(1193,76473745650164370754699433),(1194,170161124192880507379636556270046649131042),(1196,1121523315976298665),(1197,3514721),(1199,810745251450986526),(1200,13429788193594314203180),(1203,13577366650333239771216),(1204,86322065752122),(1205,1134987379708313724),(1206,827030392371196752716760342545),(1207,14430027890),(1208,1139543210634641553),(1209,2373289537630070031098943830769682),(1210,8634112154473641828406),(1212,864776895597092923),(1217,136353804632118),(1218,3416445),(1220,2434136759790973803798492227059736),(1223,139104932528242),(1226,1139547610090455154),(1229,9187564043226314358957),(1230,139104932921458),(1231,9335151511563212128460),(1232,819754099772031030),(1235,174),(1236,9335137998015349252265),(1238,614054529363309102598229131288),(1239,8117535768617138929778),(1240,1053905541636317214),(1241,1121528813870227632),(1244,9150670557827942449320),(1246,67959316865511071794822338479277752352),(1247,1139543212648169648),(1248,1504264403250921486),(1249,13557252179),(1250,3449203),(1251,3383667),(1252,10551893412126692392977),(1253,7084382987553988771984),(1254,9150670557278186627245),(1256,3039543),(1257,1135037413930401964),(1258,35738154893343),(1259,563012083009585200),(1261,1135043453391888414),(1262,9150639008432972570679),(1263,13651153631026661179442),(1264,136352327991360),(1265,8634067136076064587891),(1267,129207784136843),(1268,1085497266260017296),(1269,7932964726946336424000),(1270,1139543212648317098),(1272,118211526918258),(1274,9298240006267967611082),(1276,139102986403957),(1277,4612194975767178207264),(1278,139104060407989),(1279,11585073225236054728730),(1280,12987210451561975382044),(1281,9298240006267967348906),(1282,1085497268072161425),(1284,139104597278893),(1285,136904767873081),(1287,8782716688776668839248514517295126),(1288,35738087718941),(1290,118211057238130),(1292,128657626120396),(1294,616564261504849560192244039702),(1295,8634112159971199967296),(1297,76171514199766513923522731),(1298,126458267320520),(1299,16710967353),(1300,1121530463741853896),(1301,123617277192009961460531234),(1302,1135044010866016371),(1303,120956816351346),(1304,1058472919313989746),(1305,14429634674),(1306,139103993176218),(1308,124259109388402),(1309,14094540954),(1310,124259243802738),(1311,309504657042854804172140847118),(1314,16926990841650492131688462),(1315,13208413754460270772294),(1316,9150449851753615007760),(1317,819734300642762767),(1318,1116971880478400527),(1319,1121528813870252208),(1320,10551803340134145040406),(1321,837768498281513018),(1322,26296202859679909463449626),(1323,15906521293),(1324,1657386792527921231),(1325,102265051635847),(1328,136904701190297),(1329,416),(1331,563016481593065532),(1334,136904701657257),(1335,9335169523761758765171),(1338,32438948806682),(1340,126449676247070),(1341,413),(1342,17594266632214),(1345,16106790942),(1346,139104932528309),(1347,14765605011),(1348,1044962122311000233),(1349,9298276032309361516649),(1350,75264524642109965081100456),(1351,9335169526508390031475),(1353,12322934004626561294410),(1354,9298240006267967209642),(1355,1116991675178483832),(1356,13429788193594314154028),(1359,1121530462801936498),(1363,1040455773099180166),(1364,118208976740466),(1365,1414190210337841178),(1366,9187537021625127215218),(1367,1085494517279621265),(1368,14430027799),(1369,1666466560019808338),(1370,30225396254380090508771338),(1371,127008023060630),(1374,11806208971389213605905),(1375,1058472919582482546),(1376,124806650757288),(1377,1139539913509036205),(1378,517946946456313882),(1379,1135041810433212531),(1382,14765604891),(1383,14764564507),(1385,626472622171607639805522198643),(1388,1630361895557636173),(1390,13651113095330338922551),(1391,16711614581),(1392,16711065657),(1393,1139543212648267957),(1394,120960709116018),(1395,1085496718383489169),(1396,9335174026808475754610),(1397,1666456664415027250),(1398,698121168188039223),(1399,98416425255046),(1402,1288061931101593622),(1403,9298280541963484291187),(1404,1139544862318362834),(1405,1058473471284396146),(1406,1085494518957662409),(1407,1053960520640577650),(1410,132506990485680),(1412,127008022667399),(1413,517973337956999210),(1414,136903225057464),(1415,118210789040281),(1417,1139543212782485714),(1418,1504253408134668358),(1420,129207381500043),(1421,108203325485551235583762470),(1422,579425458704555253046377447483),(1423,111838108835827811588161620),(1425,132506923581645),(1427,10551893411576601034759),(1428,1058466873074098291),(1430,353),(1431,11437499272096421175334),(1434,1121528813870399654),(1435,1139539912703975539),(1436,120960709173362),(1437,1010267275345448851108805279782),(1438,129207784546474),(1439,11437499272096421175318),(1440,102265051004955),(1441,1080966175620202523),(1442,124829523335493560442282001),(1443,1445724207648178236),(1444,187),(1445,321),(1448,139104932503705),(1450,98967590600782),(1451,98967590600734),(1452,864790096045736000),(1455,9150404801458388541468),(1457,1035945574924869696),(1467,1085496717980590253),(1469,1116998272919207993),(1471,1085466478122246174),(1473,1121528814205984944),(1482,123617129618052973334986786),(1483,252569993078367505851036745734),(1487,1121530463808970936),(1488,563012083009732650),(1491,792729752825872427),(1495,562985691509047338),(1499,118479157797546218477649944),(1500,136905372786872),(1501,9187500967539139477657),(1502,76472675437228434505547921),(1504,6493974569610130817105),(1510,1139543212647948381),(1522,1080992561818869838),(1524,74960116241692341310070841),(1526,7505189786293508112291037849018378),(1529,594245071879327059109264850984),(1530,75264524664630713406521488),(1531,9187500967539676381337),(1532,12886179873),(1536,67963271965098576533545766693072289824),(1537,76471642491624498616574016),(1538,136351925338170),(1539,138555109343356),(1546,14765604947),(1548,12322934004626561294350),(1552,115461204394105),(1554,76472675437226785036771473),(1556,10469515297),(1557,864771402066083873),(1558,12885540897),(1559,139102315061402),(1560,126456722931745),(1563,203417369329699),(1565,120960373588107),(1567,1121530463070642386),(1573,108202661326179745518772275),(1574,1085494517279613073),(1576,1139543212648112304),(1577,7084401006900166336668),(1582,1139543212648104124),(1584,193),(1589,10551803340134145040398),(1592,1139547611097522389),(1593,9187564045425672847533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41607380cb0c49 0x2be04180af0fe9 0xc0c1b581510ff5 0x17d2089c26d1096) (w 0x298c3608a7b0d9a 0x48618f8430823f 0x48e2f5834f0b55 0x2932093c24f06f5)) (q (w 0x19fc4c187450906 0x1e1a09ec3fd0f0a 0x28fc3d34143863e 0x1fe20a7c88d101e) (w 0xff40d8813d0286 0x136401c8bc0827b 0x5ae0c084a7088a 0x1ce073807310c9))) (q (q (w 0x6163fa84831191 0x23220c3c6971391 0x247415741ab8152 0x6f6041869e835b) (w 0x10443b383dd0df2 0x205c43487911496 0x50c40841e381ce 0x137c07987268287)) (q (w 0x17dc0d4825e83e7 0x2a3c27c85ab091a 0x9b439d41a98afe 0x7fe198862283ef) (w 0x21d4488831f13fd 0xc7c38e42179146 0x39c51983fc843b 0x3e2122c0d10447)))) (q (q (q (w 0x43408380330172 0x219446388ca8067 0x3e6449887d1192 0x18c411588d908bd) (w 0x41e2bf81310352 0x43611f841d127d 0x9b456283690db1 0x103c38c85a68353)) (q (w 0x102425684d884af 0xb4c32d849084b7 0x9a44d6825f84b6 0x115422c848884f3) (w 0x1a6427c8c510612 0x7ec2588a668507 0x1872144c88f0fae 0xa463948a670eb2))) (q (q (w 0xa4214bc1b3163d 0x19e433b89850d9a 0x2b8c25384d88523 0x8436a8a5312b6) (w 0x1baa150c6271352 0x2754426848f0476 0x223440d88810786 0xaf644785cb10be)) (q (w 0xb3e292864b0e65 0x269a15ec2bd10f9 0x1e4c20882bd0542 0x443e888d10be) (w 0x2fa45e6884c8543 0xaf619e82f51492 0x8d400089a9048e 0xd8c34c857f13d2))))) (q (q (q (q (w 0x82403442478002 0xc0c044825b0cce 0x1afc335895b0cae 0x1b3436986d50232) (w 0xc7c2f6814f0dd2 0x2444136841102ca 0x20ec43a87a7149a 0x163c1e1887680d3)) (q (w 0x2322034c0690113 0x1e2034c0690112 0x194c33f80798cae 0x8dc06482c50d8a) (w 0x38c01241658476 0x45c0b287eb129a 0x9b411b814f0232 0x21d43d38a4d1222))) (q (q (w 0x25b20a7c8ed1076 0x1a2c3c289350df2 0x24a44e882ae82cb 0x10fc4b542098d26) (w 0x2dc021831308ea 0x34406e80e30412 0x8ec2668a4507fa 0x1ea413682cd046e)) (q (w 0x13f443b883f11e2 0x10440b2813c8087 0x111458c8818827b 0xc4c23a83a3087e) (w 0x1f544c182d388f2 0xa444e48c6b01a2 0x205c3c882370476 0xc7c00085990a86)))) (q (q (q (w 0x82211bc5d30542 0xee40c882050c96 0x25344a084ef03b2 0x8dc13682cd034e) (w 0x13f4021831f0ba6 0xa841238069029e 0x1faa021c5430002 0x2034166821d02aa)) (q (w 0x1a40a780431496 0x150c00082a1048e 0x219408f88ca8087 0x42a18043117a) (w 0x294a021c2470542 0xd345718173039e 0x1a62bf8021140a 0x7fa0a7c3c31119))) (q (q (w 0x23443b4848f065a 0x174c2e5881b14f6 0xb3a0b9c88d111e 0x25040d3848f03b2) (w 0x5cc0a741cf8ba6 0x166427e885f00d2 0x2a5a034c0430002 0x21d401089a71352)) (q (w 0x142c2388982829f 0x26a42fc89a11586 0x53c38e89a7049e 0x116418b849f021e) (w 0xc243a58ae30c62 0x1a642bf8a05069a 0x10341cc83fe829f 0x1c9405b864b00fe)))))) (q (q (q (q (q (w 0x10a41e385c30366 0x150c253849f0942 0x82c20685cc83ff 0x187c42b84d908a2) (w 0x256c181825b03fe 0x1afc37989c7130a 0x1b540878119022e 0x17b410786cd0d9e)) (q (w 0x7fe18f826d0a86 0x24444768543023d 0x1c0414b420f90ea 0x192c10f84830e4a) (w 0x18cc12d848f0952 0x1b544e3898512b6 0x174c43486cd0d9e 0xb941088146843f))) (q (q (w 0x1ca42f6825303ae 0x21dc18f85d3043e 0x150c27e8869102e 0x87e1bc84be828f) (w 0x43c23b88cf060d 0x1fbc34d8445043e 0xd7c0da80d107fa 0x1afc4a18b3f0d6a)) (q (w 0x9b41ba86cd0d5e 0xbdc5974237859a 0xc6c18c82e503a2 0x20fc16680870b32) (w 0x2dc104423b91e2 0xc0c00e81d1040a 0x1abc35f8943167e 0x45c11d83470d9a)))) (q (q (q (w 0x9b42a184fd0232 0x2de478883f059a 0x564183807d0049 0x1adc358867f0d82) (w 0x38c17281d1165e 0x55c18d831901ba 0x23c411b80b70e3a 0x21c2cc8543107e)) (q (w 0xb3413689a7049e 0x13bc079864e816f 0x45c0c880e3091e 0x1fac0d389410232) (w 0xc7c2e9821d129a 0x51c13682cd016e 0x21c034814f041e 0x2de2cc80010086))) (q (q (w 0x277c24784ad054d 0x271c4a0811901c6 0x9b418f821d0fd6 0xbd43c488cb0d9a) (w 0x22f441180f910ca 0x1a40a7820f016e 0x20a2021c0010086 0x17041588209014a)) (q (w 0x2964300806d051a 0x1d5411c823d0af6 0x123c24587470d72 0x96424183c311a2) (w 0x220453d868b01ea 0x217c207888d1036 0x13f430b80010b96 0x10c444887d0a86))))) (q (q (q (q (w 0x1b34600864e80d3 0x29ec12c848f0816 0x22242078069111e 0x220440d887d111a) (w 0x1d1c12b40698086 0x219c18c88d080db 0x8f433187550192 0x189434580f50472)) (q (w 0x20ec43a890904da 0x9bc2e140b791da 0x542bc87270366 0x12f458c84290e2a) (w 0x150c0878b43185e 0x1c5200ac0091066 0xff425e8b191612 0xb4452a89370f8a))) (q (q (w 0x21c445a80150e3a 0x185c05b80090cd2 0x1a0a00ac4fd0a86 0x1e9437380db102e) (w 0x2c5403e807f0742 0x1ce418c816707ba 0x13bc302860111a2 0x8e411e857b14b2)) (q (w 0x129c36687470df2 0x120c247848b0816 0x103c3308a7b0f0a 0x13f400080b7002a) (w 0x185c03480430a86 0x12f4412821e802b 0x3443ee83130d36 0x2cbc59f835f036a)))) (q (q (q (w 0x2de13686af0d7e 0x1ac43aa89f9163d 0x1a3c37f81b3055e 0x25e432984bd0d5a) (w 0x8e411e83170632 0x2dc3668375068e 0x9b424183fd0916 0x269c1b0886505ea)) (q (w 0x231445e88231192 0x10c2a184fd002a 0x47c488401580d2 0x73a05bc8ed10ea) (w 0x22d448581ff063e 0x2dc41988e510e2 0x1b2443b41478a86 0xb343018869102e))) (q (q (w 0x23c418c81ac829f 0x94c468826d107e 0x8e411e814f0fa6 0x1b343a387730d72) (w 0x1a2c044848f0916 0x405b814714f6 0x1a4021854309fa 0x47c4324043802a)) (q (w 0x22f446589a706c2 0x1a42a180150086 0xc6411e81ac802b 0x58c49d40438636) (w 0x1a600a89a706c2 0x1c6c2bc825b0d3d 0x1a0453d8a7d00fe 0x23b441d8911028f))))))) (q (q (q (q (q (q (w 0xff400080730906 0x1a400a80cf02d2 0x1f403f8688819f 0x18943408239047a) (w 0x1b3404d806c82af 0x21d40ab890880db 0x1cc24188ed1076 0x33c000817507fa)) (q (w 0x1a6034801509c6 0x5a404dc48307f9 0x2bec4f38226819f 0xb451e82bf15de) (w 0x26a016c4e31466 0x1a4464800102ea 0x2c1200ac01509c6 0x15fc1a6855f0452))) (q (q (w 0xe8c01b847080d3 0x174c04f87d9088a 0x225c40f8069114a 0xde43c886104da) (w 0x2082034c57f14dd 0x7ac58c84410c7e 0x174c04f86c30fb2 0x126c2198069114a)) (q (w 0x225c40f8037150e 0x21e4430826d1146 0x269c20b89e10136 0x208201bc0151146) (w 0x148c23a809f887e 0xf544f0809b13d6 0x544518037079e 0xde00a88a3019e)))) (q (q (q (w 0x27ac23a8313013d 0x218401587d91632 0x19fc1fe87b7082e 0x1e140d88493094e) (w 0x21e440f854304b2 0x5401b88f91146 0xde0d883fc8057 0xb60158015005a)) (q (w 0x138c0168175006d 0xea200ac0150056 0x138c51c84390176 0xb616682fc8057) (w 0xde08b807f00b5 0x132a02dc1710029 0x228c04fc0070906 0x5600a805b019f))) (q (q (w 0xa241a68afd1275 0x96202dc4e1111a 0x21f44468889081e 0x260c48687ec82d3) (w 0xff43c2867f0906 0x85c5338876834f 0x198c5af811513fe 0x7ec0d8c68b11a2)) (q (w 0x69c57e81cf869a 0x129c00a84e100b6 0xdc3ea405b8002 0x1a0461b87ed0fba) (w 0x3442148af514fa 0x1e1433f847908e2 0x73a01bc781138a 0x5a40d380370746))))) (q (q (q (q (w 0x129c27e800100b6 0x14b44a889a680b7 0x39c0a341a789c2 0x20ec43a8911039f) (w 0x3e424181ff91da 0xff449d8a7b0d9a 0x542708afd034e 0xe8c07f89a6834f)) (q (w 0x120c0c2890881ff 0x29ec38d80ff07fa 0x1fd432640ff89c2 0x29ec366871b01f2) (w 0x12f422281a701fe 0x5c4253801500b6 0x127c3b1835680b7 0x61639080ff824a))) (q (q (w 0x21d43f6826d06bd 0xd5c50c41a7911a 0xd1c3c742098d32 0x1b340fd82890362) (w 0x1a2c33181a714f6 0x138457e82088363 0x6c4104c09b03f7 0x1a2c331805b034e)) (q (w 0x4f2107c0150002 0xb140f682e5010e 0x18941298baf03ae 0x223443a891104da) (w 0x3e42cc88ed1076 0x5453d86cd0e1a 0x5cc1e140878002 0x10440b2413d90be)))) (q (q (q (w 0x20fc47881f682e7 0x205c1e241f790ee 0x94c39487f310d2 0x5cc0fb85d3118e) (w 0x197453d87730d9a 0x21c09e80890f02 0x13f40fd80f90e1a 0x29ec366859900b6)) (q (w 0xca09ec0150002 0x8d429784270302 0x1d5c16182d917d2 0x155c317831711a2) (w 0x278c1c3845b08b2 0xce34c81411432 0xff40198483010d 0x54000820f027a))) (q (q (w 0xe8c0c2403380b6 0x1eac23a8479087e 0x55c06880e707fa 0x21d448489a7034e) (w 0x23b441d88c9111a 0x21e345866309c2 0x4f6255832b1025 0x524250806b07ad)) (q (w 0x59c0c0896907b2 0x1bac3d5813d0fae 0x269c3c9823d062e 0xf0c1a3893b089e) (w 0x5a42478c05021a 0x220440d888910be 0x1ae53d86cd09c2 0xc6c18c81d10359)))))) (q (q (q (q (q (w 0x19a41e18347165e 0x20cc4728871116a 0x1e0432e8a7b0d9a 0xa2c277871e8293) (w 0x158c2c8800f14b2 0x30dc1848a6f037e 0x18421484330466 0x1dc31484a10936)) (q (w 0x24542018b15078e 0x13f401b83930746 0x27143c286f90e8e 0x1fd4227840f0f02) (w 0x3e11a8a7b0e36 0xde1f3839f1629 0x18627784f114b1 0x185c007812f02cd))) (q (q (w 0x18438d87f5089e 0x59a007ca7b0e8e 0x6c40a7812f04a6 0x269c01b8061001e) (w 0x113c241893f07fa 0x138424787f5081e 0x1dcc3a3871b0d9a 0x5243c286f914f6)) (q (w 0x10a007c4fd002a 0x21944ea837504da 0x3c45e882305ea 0x1e0432e8a7b0d9a) (w 0x21c03584fd0292 0x16c00a80330002 0x12bc452400f82e2 0x2bf4222834d0fb2)))) (q (q (q (w 0xce43c848307fa 0x96c247848b050d 0x2cbc0ea82ae8087 0x10c34a8b950c0e) (w 0x16e13685d30fe6 0x229427080330411 0x197420b886100b6 0x1c6c3b487730f02)) (q (w 0x228c44e889314f6 0x5440f889710f2 0x1f432b403389fa 0x59c1408c6b14a2) (w 0x1fd4245803700d7 0x218402d8033113e 0x138427e848f082e 0x228c43c8897103e))) (q (q (w 0x1d1c38d8893113a 0x19fc53d87730ed2 0x1e0432e87850df2 0x228c04f8015001e) (w 0x7b4181400f801e 0x64c5d7883e8067 0x293420881e080b7 0x1ce2043c8c90f4e)) (q (w 0x1b3408a831d04ce 0x2ce42d9414994f6 0x53e21e84bd1626 0x1c4c57f805902d5) (w 0x99c3e4810f142a 0x53c488831f04a6 0x1c6c366843d010e 0x20ec312823514f6))))) (q (q (q (q (w 0x5243f688c911da 0x31344b88460810f 0x7fc0878a4d134e 0x21c1fe87230e8a) (w 0x1e14312867f046a 0x222c41d88ed001e 0x23240008875111a 0x9140ab4087802a)) (q (w 0x3c46480871212 0x2234445883b11da 0x152a043c00110ea 0x1984047861f07c6) (w 0x5ae53d8773063e 0x6162a587f30cb5 0x11f40b584ad00ae 0x1dcc16482c50902))) (q (q (w 0x5ae0738a7b05fa 0x22640cd819d1479 0x66e21e84bd145e 0x2abc0d8c34d1431) (w 0x5cc11a879312e2 0x217c21e887d0786 0x1aac09f8942837f 0x1974172804303a2)) (q (w 0x5cc196820d12b6 0xf0c4ea87670f02 0x22042cc81bf111e 0x24ec42f887d1036) (w 0x404380150b96 0x17c17e413f801e 0x56a0dfc095059a 0x6fc04d415b81c6)))) (q (q (q (w 0x3c0438001027e 0xb6073802c827f 0x7860df809b010d 0x16e4602819b0e7d) (w 0x21c00780151276 0xff4016898283ef 0x21c00781f7037e 0x123c375402d8002)) (q (w 0xf0c4ea864103a2 0x172c44788890c2a 0x206c43e888710be 0x3c01681e11102) (w 0x5409f8001010e 0x90c5ac402d82e2 0x21e5fc8027074e 0x6c209fc02d082d))) (q (q (w 0xd8c1278c4d12e2 0x1a0402e8a7c8363 0x38c06e80f280bb 0x2b6403541bf80ba) (w 0x6c444f87f50916 0x9340df8043114a 0x10f40b984db0f2a 0x21e444b881f02ea)) (q (w 0x1e1433f8861113a 0x224c24780f50e6e 0x27c04d8a7b0e36 0x4fc00a88a3001e) (w 0x1c4c1fe400f805a 0x22d41668062805b 0x11c0538080827f 0x7861b0885e8363)))))))) (q (q (q (q (q (q (q (w 0x3c273836115a5 0x7ee18e86d083ef 0x30bc0ffc10f0f61 0x1d2c3188459062e) (w 0x7ec3ea84bd00d2 0x27b40f581e103ee 0x3c273857f15a6 0x786000885e80d3)) (q (w 0x7ec10286ef0789 0x284408a87390642 0x19fc53d86cd0faa 0x219434586630f0a) (w 0x7de40b887510d2 0x2c2c16b83010b8d 0x18ac18b856313aa 0x9c413485d10c5e))) (q (q (w 0x286421485c30b7a 0x21bc4ba81f7097a 0x21b44348875102e 0x1e044e281e10002) (w 0x1664007869900d2 0x296c152835280d3 0x13e44f482e30932 0x7862bf89bf0506)) (q (w 0x1a44468b4b0c4d 0x92c12782bc83ef 0x54c15481e1046a 0x2b4c0fe80690042) (w 0x3c273857f0ab6 0x1d2c2e880da83c3 0x7ac0fb81e1097a 0x1a400784e713da)))) (q (q (q (w 0x97425585fc81b7 0x78619581a10cb6 0xcd42ea828d0b7d 0x213c106848b03c2) (w 0x214c1e18347091e 0x206c43e888d110a 0x1c6c36686171102 0x1e044e2876d14f6)) (q (w 0x93406e833683ef 0xc6418d81b70372 0xd1c4a184dd05fa 0x1f9c3e787e116be) (w 0x1b3415481a70fca 0x198c3c0865d14f6 0x69e0a4826d0d16 0xd1c4ee84dd11f5))) (q (q (w 0x1744317831711a2 0x286421485c30b82 0x1e044e28a7b0d9a 0x12f40d387dc8413) (w 0x7dc13681490412 0x36c07a87370d32 0x269a034c00f00d2 0x1f40ac40db974e)) (q (w 0x194c32b8529034f 0x8f407188d10632 0x18940ab80c90472 0x23244d3836110ea) (w 0x2424446883b11da 0x1a2c33187850cfe 0x4a2104c54303ef 0x1d1c107c48b091e))))) (q (q (q (q (w 0x220453d8169043b 0x185c444887d081e 0x221403482090a86 0x4640dd4227801e) (w 0x1cec18d81b70dde 0x19a41a382fd165e 0x23dc0008871116a 0x1b34462883311ca)) (q (w 0x19743c2867f14f6 0x2e5a119c00f0f02 0x8e411e80e30632 0xf0c0ab83471286) (w 0x2374416886d04da 0x197453d86cd1182 0x83c3fa42378f02 0x4a2107c061081e))) (q (q (w 0x122c24784b507ca 0x21941e183470632 0x146448b820f117a 0x8cc4d38361046e) (w 0x1a410485430c2e 0x29ec3a3871b0d9a 0x3c11387810eda 0x8e40f081668413)) (q (w 0xf0c1a3884f0916 0x5a442f848f15b2 0x2224442885310fa 0x220440d888d110e) (w 0x1db453d871b0d9a 0x6fc38b41698f02 0x5241268ad90966 0x21d426e87f5089e)))) (q (q (q (w 0x23ec48189091192 0x78653d871b1076 0x213c126831b0375 0x21c426e82fd11a2) (w 0x231447b88ff116a 0x3d439b87810eda 0x7c06141bb801e 0x93456c8239047a)) (q (w 0x103c3fa82e1148e 0x21a44ba8b1b091e 0x29ec38d886f10ca 0x1db428c89170e6e) (w 0x1374202401f8f02 0xac41fe80d100ca 0x7c13682cd0906 0x7840dd82370a32))) (q (q (w 0x197430b800102d2 0x1cdc3c089c50eda 0x3c034820901ea 0x172c2428654803f) (w 0x174c021800110be 0x2234447888510fa 0x1da438d88811036 0x196007801f14f6)) (q (w 0x1bba034c1f50c39 0x74417286530a52 0x250c18c831b0372 0x23c441f826d068e) (w 0x7d2061c8fd10ee 0x1ca430e881705ae 0x231c12d831f04a6 0x2dc04480c30ba6)))))) (q (q (q (q (q (w 0x1664032800101f2 0x29ec3b9871b0d9a 0x1e0432e87850cfe 0x1960078543003e) (w 0x181a044c5290ca5 0x1dcc245848f0d92 0x174c53d87470ed2 0x222444788850a32)) (q (w 0x2de440881b111a 0x1c6c3a3820f1195 0x23f4488890b14f6 0x123c36440c38a86) (w 0x22d41668869102e 0x23443a387730952 0x174c18f8a7b0c92 0x2dc06181f70002))) (q (q (w 0x1942a1801f001e 0x15ac1fa841e80cb 0x10c05986370cc2 0x1aac35286e10c96) (w 0x1982059c6a70d52 0x1bac24585b707b6 0xd1c42786070662 0x2ac0598273059a)) (q (w 0x1cdc394851f0b7e 0x256c3b4876d138a 0x1e0407a85990dae 0x174c3c282df14f6) (w 0x221442980b70d16 0x206c4468887111e 0x3744b940b39102 0x170c2df83190636)))) (q (q (q (w 0xd1c42786d90d6a 0x443b826d059a 0x1b5c35c876d138a 0x241434584dd0f02) (w 0x23f448888f1107e 0x3c00f80650166 0x1fcc13c85be816f 0x153a061c83b11da)) (q (w 0x26b207cc1ed0ada 0x23b4061825f0bb2 0x271415488c91076 0xc7c46881d70f02) (w 0x1e417240c38b1e 0x85c16281190ca6 0x75c07c80c310ea 0x256c3b986630e6e))) (q (q (w 0x3d42c788d10cfe 0x1e1453d84dd0d16 0x23b441d88fb1206 0x2cc05b831f0b32) (w 0x30e007801f00ca 0x12b416a82d700d1 0x163c32488d10ee6 0x1a6417831f14f6)) (q (w 0x21a440b851f0181 0xb5c3f9897510da 0x12b425482cd05aa 0x234403487730eda) (w 0xc7c53d87810c92 0x2dc06180010ba6 0x7c03280b30b32 0x2c3c6034069801e))))) (q (q (q (q (w 0x3441bf40b7835e 0xb3436c85c305f2 0xe4c05b887704da 0x242c26e8a8b148e) (w 0x1da447e8911120a 0x1e044e2876d14f6 0x30628d864e816f 0x191c061c9bd0aca)) (q (w 0x20ec47d89031212 0x29ec3b9874711da 0x23fc41786e282d3 0x2fcc26e851e8377) (w 0x8440dd884711ee 0x192430e84ad0952 0x75c0b485d30e52 0x2dc18f858f04a6))) (q (q (w 0x1e0436687730eda 0x3c059806914f6 0x154a00fc065003e 0x178417d854f1532) (w 0xc6c32d87430eca 0x1963c089c50632 0x1a60f682110a9d 0x1940ec81d1012d)) (q (w 0x2ce26e88d1067a 0x12400b82710049 0x31ac1af8191040a 0x1e1433f81fb14a2) (w 0x168205bc68b0cc6 0xdc20b4c3db0ace 0x1e520ddc563168e 0x18c41ad84a70492)))) (q (q (q (w 0x7862bf859909f2 0xa0c3ec824b1805 0xc5c3d8810f022a 0x27b44e681eb03c2) (w 0x7c43c84e715a6 0x2b3c06a41e1801e 0x180c1b08b1c81ab 0xd8438341f590f2)) (q (w 0x269a0fbc4a7159a 0x35455541f583ea 0x7d206ac8790416 0x7c45288a303c2) (w 0x92c5ac41f5801e 0x28c13485c683f7 0x3082051ca7d0e56 0x29f42e180d10852))) (q (q (w 0x21e458582ff05f6 0x287c3c089c51136 0x9743a04209913a 0xf6c1da89610916) (w 0x84c0e5820b8cc2 0x225c18b82090ac6 0x3d439b88a50b32 0x2cfa0e5c89d143e)) (q (w 0xa041b088610cae 0x19841ed83b50916 0x1e0432e8897103e 0x15340288879134e) (w 0x226c58580f50e6e 0x15344d383c703ee 0x227450f80f50e6e 0x45425e87d880a3))))))) (q (q (q (q (q (q (w 0x35643c8aab01aa 0x454259844714dd 0x7de25388a510f2 0x56400b82710a79) (w 0x7dc53e87b10e56 0x2b642be87410dfa 0x1442b180d50416 0x228c43c88970396)) (q (w 0x198c3c2867f0b32 0x7d407a87370d16 0x78444e800f143e 0x224a028c01f114a) (w 0x226c451889f041e 0x14453d87470e36 0x35600f8543001e 0x43c08a841b0fb1))) (q (q (w 0x1cdc3c089c510f2 0x1ac43041cb81ea 0x123c4d383610916 0x225c40f88930fea) (w 0x1cdc0b4871b10f2 0x146453d874701ea 0x287c44e889b113e 0x36a035c7850cfe)) (q (w 0x35403540db846a 0x3c00f88a300a2 0x6fc000886080a3 0x464449806b8086) (w 0x228c43c8897103e 0x7c53d871b00a2 0x141c1c98b0e81ab 0x6845ca81d310c2)))) (q (q (q (w 0xff4325864f0f6e 0x181c241848f0926 0x12b425483270b6e 0x207c31b861d0bb6) (w 0x1da42e98879112e 0x1e043b68a7b0ee6 0x1f413880f282d3 0x7ac4498a750086)) (q (w 0x5c0b485630aba 0x139c06a8a7d02b2 0x226c43c8897103e 0x29ec38d88a300a2) (w 0x3c00f87850cfe 0x10c0008b1c8087 0x21e445180510ba6 0x24ea00fc00f003e))) (q (q (w 0x217c31384e502ea 0x1b34446801f0002 0x1542021c00f14f6 0x222449d8713094e) (w 0x223c53d871b0086 0x39c0d54043803e 0x269c1b0805190ea 0x1c4c1fe88fb1076)) (q (w 0x43c48887ed097a 0x189c27240d5822a 0x404d809502ea 0xbf20b4ca7b0d9a) (w 0x3c0b441ab81ce 0xcbc41a4169803e 0x301c2dc84e50206 0x10f438984b710ba))))) (q (q (q (q (w 0x5a43f7810f035e 0x43c02180d5022a 0x1fa20b4c00f003e 0x1c4c61784a71402) (w 0x26c53d871b087a 0x43c02180d5022a 0x7860b4800f003e 0x6042748059058d)) (q (w 0x2854076800112d6 0x1ea421e87131466 0x4340d78c070b72 0x55405440599216) (w 0x1643f7410d8c6a 0x35453d816903c2 0x7c0078043022a 0x31442304043821e))) (q (q (w 0x17141004059946a 0x3562bf874b0c62 0x1f411e82390d11 0x4c462941698c4a) (w 0x15fc12784f91372 0xce429f41318042 0x88c43a41818afe 0x28cc04d41af81a2)) (q (w 0x29f4068801f035e 0x269a021c0430002 0x27c40c04127824e 0x5d44754181887a) (w 0x28cc03983fc835f 0x129c2f341e181a2 0xccc1b941f58fea 0x12841bb811d094e)))) (q (q (q (w 0xf1c02780a101ca 0x1dcc366810d0152 0x1872050c10f14f6 0x1962086c4f309e2) (w 0x29e36c8681014e 0x206c30b84c3025e 0x188443e80d110be 0x10f451987131476)) (q (w 0x172c00f8043001e 0x29f449d810f0002 0x17e49d801f00be 0x28cc07780ed0e41) (w 0x231c2728b5f065e 0x234404a81750292 0x3be53d86cd063e 0xff441d805111f5))) (q (q (w 0xc7c4688b7b01de 0x3c021800100be 0x231c4c14051803e 0x3bc53d86cd00a2) (w 0x17c18f88d116f6 0x3c00f80430002 0x1cb422082748087 0x10f40068aa9065e)) (q (w 0x3540a081fa801b 0x48c02c8c2f097a 0x16603588a480a3 0x45408c87d900a2) (w 0x21e444b881f021e 0x782028ca7b0e36 0x14453e89a706c2 0x224c00f80431146)))))) (q (q (q (q (q (w 0x2cb40fa40518086 0x96202fc8930136 0x17a035ca7b043a 0x10c451889f003e) (w 0x4039405180a2 0x1c4c04d405f8152 0x4643ec8059097a 0x225c40f810f022a)) (q (w 0x16653d871b10f2 0x218204dc36102e9 0x26c1fe872306c2 0x7c4518059134e) (w 0x1443c2867f09ca 0x10c449800f0086 0xe041f08128803f 0x2ac07983648087))) (q (q (w 0x574593846d00fa 0x7a028c70b0cfe 0x4209405982e2 0x7c02c80ce8137) (w 0xc5c5868c5c803f 0x8d419e87570586 0xb8a02cc94f0bf2 0x2ae4a7860b0bde)) (q (w 0x272a067cc710611 0x266c5278bb9011a 0x2a3206ac52b04fa 0x1004290824f0576) (w 0x3be2958221149e 0x3be0778c7105c5 0x16ba08ec52b1339 0x17bc18441298a6e)))) (q (q (q (w 0x1c5c1ee84b28283 0x7863b5806082bb 0x21f20fbc23d06e9 0x259c02541fb9202) (w 0x1b7415b83b10772 0x7de16481f68403 0x1df20adc07f02b5 0x14d42bb420989a2)) (q (w 0x82e2d985b50b02 0x182412985171415 0x82a107c31f0dea 0x1e4c105c24f05c6) (w 0x84643e843502e6 0x85e1c68af7093d 0x8763638ac708e9 0x16427080ef01a9))) (q (q (w 0xb0c5dc42238a56 0x1282119c253044f 0x15e434f423793ea 0x51c12d80e50477) (w 0x90e41988e51216 0x164c318859116a9 0xe141c384c0848f 0x95e09287628493)) (q (w 0x1a0212cc4331449 0x9c63c286f910b2 0x3942bc88e50d3d 0xf74340815904e2) (w 0x1bda139c7850cfe 0x2fc34f812f0812 0x1c2c1ce839511ca 0x1acc37b40bf8f0a))))) (q (q (q (q (w 0x1c6c05f840f00c2 0x2fe1ce8a7b0e8e 0xc7c12d810d0d3d 0x1fc03e80f3017e) (w 0x1c6c1ce839504e6 0x1e143858a7b0ee6 0x10a423e828e817f 0x2d042948c2f0ebe)) (q (w 0x2714411887d021e 0x8ea139c6170f02 0x2bc054423b80fe 0x221444481fb073a) (w 0x1be453d871b1102 0x1e043b6866f0f0a 0x10f42f18c3e815f 0x2ac27080ee84eb))) (q (q (w 0x29c53e40ab8a56 0xb0c068863b014f 0x2ee4151821d080e 0x2ac4478735149e) (w 0x21f440d81730f26 0x43c10b40ab90be 0x2ac1fe82230e46 0x7c42f87850cfe)) (q (w 0x8ac4d980ce8157 0x1642708b3515fa 0x2e0a02cc52b06c6 0xc7c16185d10376) (w 0x21dc5dc86c7011a 0x8741618098819f 0xd8c0678bb90546 0x166055801f00b2)))) (q (q (q (w 0x20fc46585430209 0x8cc270887711e2 0x1b3432e86630696 0x29ec3c0868b0446) (w 0x7c055805907fa 0x15fc08089be80b3 0x184c26782768133 0xb8c36d83088157)) (q (w 0xb0c46883170392 0x2ae12789710156 0x21f40b98793134e 0x15fc0a989e8819f) (w 0x2cc034817681df 0x3bc3d0806989ba 0x1e743c68625046a 0x16640b987910f3e))) (q (q (w 0x1e044e2876d09ce 0x17fc055817f0c2e 0x1aca055c0cf134e 0x514079842b0812) (w 0x12041ca80bd00fa 0x39c3a2872302b6 0x221443e885f073a 0x29ec38d88811036)) (q (w 0x33e3c2870b0cfe 0xe740598a270a05 0x21b4434886f12ea 0x1e043b6866f0bfe) (w 0x1ec27685e081df 0x45c0e982c50eca 0x1c8c06c86b500ba 0x1e1433f826d01ce))))))))) (q (q (q (q (q (q (q (q (w 0x1ee3c089c50cba 0x3f4127809901de 0x1db42cc85ff0cde 0x5fc4d386170f02) (w 0x1cdc05583fd019e 0x7c000805901ea 0x7c410287568157 0x25c1e581b7156a)) (q (w 0x145c1458b0b0a9a 0xb042da8a530ac6 0x2204127873d06f6 0x221c42989a705c6) (w 0xc240b98b230f26 0x139c442887d10be 0xa2c172409784b2 0x3e40ed82c10ca2))) (q (q (w 0x1e444ba8a2d0b1e 0x205c43b886f0fa6 0x1db42cc886d10d2 0xb1417240ef8f02) (w 0x137407c81d701fb 0x1e343d0858f04a6 0x1b343d4879f0f3a 0x47c482410194f6)) (q (w 0x7b40bb410591c2 0x23c458584dd0166 0x1e044e2876d11fa 0x81407e4145876e) (w 0x94c5d7810d03ae 0xedc0a2831f0b1e 0x93c1bd8563020a 0x2c8c077826d0202)))) (q (q (q (w 0x1b342cc85ff0612 0x269c2738a7b0ee6 0xc4412c809702e6 0x94c57085be81df) (w 0x219446584dd04da 0x2c8c07788c31182 0xc4412c80970612 0x1e044e28a7b0d9a)) (q (w 0x4340a3409789ce 0x1dcc073807b063e 0x69c079407b94f6 0x1a7c1ca80e50af2) (w 0x21dc1ce825b028e 0x19bc03d886d10d2 0x1c2c33f8a7b0e36 0x3963c0876d0f0a))) (q (q (w 0x2ebc03b81b501b5 0x9b43a280d90b1e 0x33c07288651196 0x1cdc055809707fa) (w 0x1e0407a867f0cba 0x7c2ff80590f0a 0x1cbc3ab40598002 0x287204bca7b0e8e)) (q (w 0x11c406881b50852 0x14c41d18ab70a26 0x79c1fb818c8157 0x17bc0e485870c1e) (w 0x128a06dc3090722 0x4d440e8231006a 0x2a1c185812d0276 0xeac0fe89fd0abe))))) (q (q (q (q (w 0x36c2c283cf146a 0xd626d84e10156 0x207206dc15301b5 0x1224250843f07a2) (w 0x99416282ae81df 0x195c1c186530d22 0x56453e807d01ba 0x36c1d680ef021e)) (q (w 0x8e401a87ab0c32 0x7dc0ad8097046a 0x1b3433f865d134e 0x1e143c084a70f26) (w 0x7ec330816514f6 0x206c43e885f1112 0x16400085ff1102 0x1b201ac01f09fa))) (q (q (w 0x632077c23f168a 0x118c2c3860f0272 0x17bc0e4838f0866 0x3f61a683090722) (w 0x2eda080c1530c32 0x9a440986830922 0x8f408a818306fa 0x6740e18ac0822b)) (q (w 0x2c643bf8055025b 0x150c05b87d505a6 0x28a05bc1c509c2 0x18c418b8351090e) (w 0x21bc4d083ad0b22 0x2dc08089590c32 0x8f44d384a7038a 0x205c438806d0fea)))) (q (q (q (w 0x13f42ff886510d2 0x28e00f8a7b0e36 0x170c2e884290b59 0x239205bc4db0b7e) (w 0x4d653d862500da 0x243f482570e29 0x5a42bc81588273 0x4ee3c2867f02b6)) (q (w 0x1bfc001842f186d 0x12cc38887170276 0x4e40f087f5089e 0x18641a683ad07b2) (w 0x1c6c23286170f56 0x9b405b814914f6 0xe4d38781138a 0x2d541d68351048d))) (q (q (w 0x24ca09cc9590c32 0x12f44d381390be2 0x2dc08080030fba 0x2714051814904da) (w 0x16400080350f02 0x136c01b4003803e 0x119c53e823b0b7a 0x19941e3891508d2)) (q (w 0x268450485d10bde 0x1fd45308b51094e 0x205c438834104e2 0x1c6c432886910be) (w 0x1e1437c8a7b0e8e 0xd61fe8781138a 0x1c0c5298c250fad 0x29845a88793094e)))))) (q (q (q (q (q (w 0x222443f81870fea 0x1c6c440881b10fa 0xff400f810f14f6 0x74c00c80c68147) (w 0x36417e8117031e 0x1d1439180470146 0x19fc32e803501ce 0xc1fe87850f02)) (q (w 0x164000801f09fa 0x296427f8b1e8007 0x204c2bd8b150e0a 0x1dbc18c831b02ce) (w 0xb0c2e888d1067a 0xc244a981e7075e 0x150c56181531342 0x1d1c36684e70c2e))) (q (q (w 0x1e044e287850df2 0x205c434886d08ca 0x1fd425381c507f2 0xd653d871b10e2) (w 0x289451484291565 0x1a34069805c8147 0x93405183af050e 0xd4437897515b2)) (q (w 0x21c43fa89a7089e 0x2194434885f102e 0x271453d871b0bfe 0x29a01ac4650f02) (w 0xcf43da813d01ae 0x254c16182f311a2 0x2b0c0a983af14a6 0x71440d888101b6)))) (q (q (q (w 0x1c6c44487f5094e 0x9fa063c01f14f6 0xa1c0b3868d0222 0x214c56c80a3075e) (w 0x269c22780c7110e 0x21f4444815b0fea 0x185c2ff88811036 0x1e1433f8a7b0e36)) (q (w 0xd42328781138a 0xc27380f50e6e 0x28e00f800100b2 0x1c5406583a51561) (w 0x197447280090c4a 0x31e34586630f02 0x5a422783dd02cd 0x1c6c06381e10fea))) (q (q (w 0x19fc0ad814914f6 0x1412063c3af0f0a 0x6544168b2f144e 0x1e043b6865d031e) (w 0x54c06380fc81a7 0x150c00f86170e9e 0x4ec227815c818f 0x1c6c0f087f502d2)) (q (w 0x19fc0ad814914f6 0x1a418240db8f0a 0x36c47b88e511fe 0x185c2ff89a7018e) (w 0x1cdc3c089c50eda 0x1a600f84e701ea 0xbcc46884a50f75 0x7145aa89530586))))) (q (q (q (q (w 0x1f7425e877f02a6 0x295c31540c78292 0x170c2e88429133e 0x230c26e81118b7e) (w 0x23043ee84bd018e 0x52413680d300d2 0x271402c80350146 0x407a87370f02)) (q (w 0xd600f800309ce 0x21b44328817017d 0x32c2ba85a280d3 0x137428087d10d3e) (w 0x9cc46088bd118a 0x6416280f300f6 0x11c08b818f03a6 0x1d1439180d905fa))) (q (q (w 0xff4067806901ce 0x19fc32e8663006a 0x1e143c0868b0e8e 0x7c2ff800314f6) (w 0x672001c0590002 0xbc22e80551876 0xbe21985ad08ea 0xbc51685310611)) (q (w 0x2145d383bc805f 0x3fc25f819d021e 0x2e408a87d5088a 0x11c411a823901a2) (w 0x1434285865f08f2 0xf641e78a2d0a2e 0x17fc01783850716 0xc7c438881710d2)))) (q (q (q (w 0x1e44270885f10ee 0x205c438847f01de 0x17fc27e885f10ca 0x11142128188806b) (w 0x3b424f8a3b0082 0x14e423a8077016a 0x1063a781a3087e 0x190c07b806707ad)) (q (w 0xc242198475093a 0x2b8430e4067888a 0x1d2436b898504a6 0x28b428b892b0ea2) (w 0x19c1c58565063e 0x104437870903be 0xd430c89590f56 0x11fc0778791134e))) (q (q (w 0x217c40b887710e2 0xc02c85ff10ca 0xd600f800109fa 0x25a453e80d10625) (w 0x129c055821f021e 0x222437d87f50fae 0x136c53d871b111e 0x1a8417e406789c2)) (q (w 0x11d423880d10a16 0x16fc2e185d10852 0x136c3c089c504da 0x1a4033887c80d3) (w 0x1bd41dc852680cf 0x18643988041110e 0x12a44ac87ab0402 0x96c0fb87f5134e))))))) (q (q (q (q (q (q (w 0x223c44481fb0f26 0x1b3427e85ff1102 0x1be453d87470e36 0x16400180670f0a) (w 0x10601a801f02e6 0x111410f831f15d9 0x36a034c7e91216 0x78408f8077907e)) (q (w 0x5242a1861900d2 0x81408b833680d3 0x2b1412882c9058a 0x4d418f8253175e) (w 0x1b3441988e51216 0x56c345866314f6 0x21613687850cfe 0x1b3406d820f0209))) (q (q (w 0x20fa051c40f14f6 0x6440ca882f1742 0x1a404280a30173 0x19c27e85ff0082) (w 0x7c02c8003006a 0xb141f2820e8083 0x27ec2c782530952 0x208c46588c5023e)) (q (w 0x1b3402088bd10fa 0xc02c803514f6 0x96c0de4035803e 0x205c43b847f028e) (w 0x1c6c432886910be 0x1063c286f914f6 0x25c05388bb0d3d 0x22240fd86fb04b6)))) (q (q (q (w 0x1c6c440881b111e 0x1ea033c0e714f6 0x197403380d9031e 0x6404040698f02) (w 0x36408b831f11ae 0x21f441188cb118a 0x1d14391804700d2 0x1e0433f865d0082)) (q (w 0x13f401a83fd0f0a 0x164000801f0bfe 0x43c10f40358006 0x125413483af0e56) (w 0x1c3c12f886f05b6 0x1f5425382390d76 0x12a410081d7041e 0x1bec4fd858f04b6))) (q (q (w 0x1f4c438847f063e 0x21a442f881710ee 0x1c6c36685ff10ca 0x1e1437c8a7b0e8e) (w 0x314346408588ca 0x9642254097889e 0x7dc3fa8097075e 0x206c447888904b6)) (q (w 0x1c6c36685ff1102 0x25e042846514f6 0xb2416282050111 0xc7c1298baf158a) (w 0x20cc472890b0c4a 0x19fc0ad8a7b0d9a 0x47a051c26d0f0a 0x29e53d86cd041e))))) (q (q (q (q (w 0x28c20781e100ee 0x30a03bc085012e 0x47c4fd858f03ee 0x21f441188cb118a) (w 0x21403b88c1117a 0x1de53d87470d9a 0x45c18f88d70101 0x232c4628019008e)) (q (w 0x3643a287231046 0xff4067804101ca 0x1e0433f865d00ee 0x16400180350f0a) (w 0xd6000801f0bfe 0x295c572812b17e9 0x14ac27d830f06c6 0x138c1248091087a))) (q (q (w 0x129c4d7404782ea 0x43c4b480b507f6 0x1d342f284c11476 0xae44b780d10a16) (w 0x7ec0ba843d1466 0x21615c819c80ef 0x243f4858d01fe 0x1840b440978492)) (q (w 0x56c04b85390172 0x1e140a487470cfe 0x138c048843d14f6 0x231409088c2812f) (w 0x25c45e88231196 0x244271804700ee 0x42ff809502ea 0x18f203bc01f006a)))) (q (q (q (w 0x14ac1278c4d0dbe 0x78c5258680812f 0x288c50740a390ca 0x1a2c5dc808d0586) (w 0x35405184e301ce 0x41b1811d012e 0x1dc1fe801f006a 0x1f541618738811b)) (q (w 0x102051c4bd131e 0x16a020c3fd0122 0x90c03081690322 0x29f4340807f00ce) (w 0x29ec3a3871b01ce 0x27ec45d805680b7 0x232c46282fd0b1e 0x16c45e887d1046))) (q (q (w 0x23402080e70122 0x17fc27e807707fa 0x10600f80350002 0x17244ca84430539) (w 0x20a02dc85f0146 0x21dc12d869f0412 0x205c42f886900b6 0x1c6c366809507fa)) (q (w 0x1e1437c8a7b0ee6 0xff4054807309ca 0x21b44328817012a 0x11e4219875c80b7) (w 0x1794307406788ea 0x173c3ad810a80e7 0xad415982610586 0xc240ee8039036a)))))) (q (q (q (q (q (w 0xe627183d5079e 0x17244ca84430509 0x16fc226842e80ef 0x7bc00287010b86) (w 0x9b442584dd0322 0x19fc3918781138a 0x29f407180dd0f0a 0x1054021866080ff)) (q (w 0x12410380248087 0x2b1442580dd0322 0x6540f94017802e 0x1260ba83fc804b) (w 0x1fd425380af0059 0x222453d871b10fa 0x6bc42f402d821e 0x1d1c021408389ca))) (q (q (w 0x13c4e0404394f6 0xf32027c07d02b2 0x13c0aa89c107ba 0x1f63c2867f0df2) (w 0x1fd41ce8061120d 0x186240847d081e 0x279a046c43f0205 0x126c250842915d6)) (q (w 0x2c2404686cb07aa 0x10fc02a84748123 0x1c94224825c80ab 0x276c4ef85bf0366) (w 0x2714401880f091e 0x256c408825b0f02 0x1bc21540958f0a 0x30fc1fe8c190902)))) (q (q (q (w 0x16fc2e185d10852 0x1fd44d8824d15b2 0x1ffc403880b04da 0x1be440187f10ff2) (w 0x1e044e2878512b6 0x62a037ca630e6e 0x1c4c572819b011a 0x8642dc84a707fa)) (q (w 0x23640786610906 0x201a051c4530cc1 0x19f403583fd0122 0x27144058803101e) (w 0x2a0c33084a70f02 0x187a035c6170a86 0x1dcc258832915be 0x34420240af94f6))) (q (q (w 0x1ae44d8826d167e 0x1e044e2876d0d16 0x26c44ed8adc816b 0x269a05fc7f9100e) (w 0x92c4d340c3838e 0x31e11789a6818b 0x269a067c229134d 0x2ab44d340d396ee)) (q (w 0x36e3a789a681ab 0x269a06ec7ab134d 0x2b0c4d340e5898a 0x3be54489a681db) (w 0x269a038c071134d 0x1b6c4d340f392be 0x3fe0b189a681ef 0x269a066c0cd134d))))) (q (q (q (q (w 0xfbc4d3410383fa 0x4564d489a68217 0x269a095c131134d 0x8444d34097812e) (w 0x4d610589a68263 0xc2209cc0070995 0x504307413b8a6a 0x19f409c413d8a62)) (q (w 0x8e414a81a08283 0x181c1a3804304ba 0x122c247837503ee 0x120c36687690272) (w 0x1fec40187f114f6 0x150c405851918c2 0x7c4508807101e 0x10e30b82a918c2))) (q (q (w 0x189c14187350b11 0x29ec42586cd021e 0x1fe4273855d03d6 0x318400f87fb101e) (w 0xdea0a2c0430afe 0x30a42c4812316fe 0x112091c57f0ff6 0x48c09581810906)) (q (w 0x10c0a2857f0bd2 0x7c40787fb0552 0x27c468404398c2 0x22840218811063e) (w 0xaa43fc880f0ff6 0x112021cc61003e 0x562091c1f500c2 0x1bc403e8017802e)))) (q (q (q (w 0x28c0278b3f037e 0x21e42a1889311f2 0x1ae449a889f103e 0x31843c286f90d16) (w 0x1e6c13b407d8086 0x112095c6130c1e 0x28c136812b01be 0x1f4161889311f2)) (q (w 0x1fec43c85430552 0x1d5444f889b103e 0x1be453d871b01ea 0x10c63087850e16) (w 0x2ba401184f680fb 0x10a403a849a8047 0x2d8c54980bd078e 0x1c09c80e7185a))) (q (q (w 0x227c3c286f900fa 0x1f663087fb1136 0x1d1435a81b90361 0x2214444816d0e46) (w 0x1a2c35c89350ff2 0x22044448615031e 0x11f425a40df9036 0x6ac3f888031016)) (q (w 0x4cc25380df0632 0x37e468833d062e 0x4ae63080030ff1 0x79a001cc610005) (w 0x3445ab84750f36 0x52c25380cb038a 0x202c3ff8a830fea 0x1b042a180031006)))))))) (q (q (w 0x1c6c63080f50eaa 0x10c34586b914f6 0x4ac13684e701da 0x1843ff40cb80fa) (w 0x11400188071016 0x1f42a182a90196 0x1be453d87470e36 0x103c23d40618f0a)) (w 0x129c25e80df0cc2 0x31844c7829f0586 0xaa40308275008a 0x30c07d0086))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,9334890234054004965407),(2,1805962143481282566),(3,1761313),(4,16107331696),(5,98967590600839),(6,623994626251469100724702503026),(7,1117019714067316767),(8,16712007737),(9,15704342561),(10,9150643533478849101855),(11,5801053904892124562016085295185943),(15,136352328269855),(16,139104395567159),(17,9335174026807401980018),(18,4206335084793312657414),(19,139104395960353),(20,127001244287006),(21,8671010163267883942002),(22,594280738954312610794583613467),(23,76171514154726668285608051),(25,11585037196439035723821),(26,7084387457061439668255),(27,911224822743391341560090714189),(28,421989185740101442977432924392643497484310),(29,34712057846536005809471313895814696332731686862872),(30,9187564043225575850098),(31,138554573168781),(32,8523260555441211703327),(33,1117021915640709175),(34,14362787926),(35,616566985868115299846837420146),(36,1017915782581862486),(37,100957481266335730660638790),(39,100955857984381888701390859),(40,71282163684086375678262412946939527190),(41,139103053217825),(42,14765711507),(43,1837537374155546711),(44,72844865019238469215715359),(45,5050889499949102950858501340266527),(46,123615579906890551083130902),(47,4766826805010942991242582745677855),(48,76473413586253044636901408),(49,623996741834561727563032961079),(50,33067857354168633469377840186987115144480955891746),(51,127008023085206),(52,2810220596994087692667197441568141073505845279),(53,42041865998561920206610838003493634078),(54,68457675951880885056771382506451910688),(55,41377089726535841427925320126534254622),(56,53199119357155449502834823),(57,136903493353586),(58,16980353057),(59,76473745587089785239273586),(60,7890565455356656166736593024065546),(61,19940752629303603554591888795859419167),(62,76473413586253044636975159),(63,284758551601607176358121955354),(64,23575307942155871548686342),(65,579425458483194323058525724695),(66,1022435322712113266),(67,626470504743376650712245600289),(68,2028387053007461865898507810070534),(69,990910129078771859),(70,626472621913132484812081463326),(71,563009333223759931),(72,7505073454993165804084992848314398),(73,4611978784842451255321),(74,5111781273140234978525868544229406),(75,76171514199764863514976370),(76,9335174030111171543185),(77,442401),(78,284745856257174233466464870422),(79,991265),(80,1393951760783318796401924240471935919788908571),(81,1139547602573459488),(83,41374756954766327882684703108808237088),(84,282281462007011051268118667286),(85,75264155635157148459876407),(87,1121497470674100253),(88,421969577030705656456758333513648002187274),(89,33067857354168633469377841093755266830647962124320),(90,4746616196231838293312984754610206),(91,111834825833358228938711090),(92,138554169499683),(93,1058472916428152946),(94,47834259308566),(95,7505115550092952816782713630941214),(96,1010270297844469834767580037213),(97,15503515783),(98,16174686377),(99,1400999),(100,6368961373795884011951493940174897),(102,136904700469278),(103,1450155),(105,132506923581613),(106,1121525515335049330),(108,93695994163116321102151711),(109,15772434571),(110,127008761372807),(114,7674638256168789745799),(118,139103993348269),(119,127558852821161),(120,118207768846450),(121,98967925956638),(122,3408064),(123,1121528812326690961),(124,13356005718149585920045),(126,626472924181611530492065611962),(127,1058472920454971506),(128,626472924181683600181738078394),(129,15839617163),(130,623992506203507668607664840736),(131,23112760260770772661238221772779503024629979996192),(132,7084387479602300649504),(133,132504037433377),(134,208915598712892),(136,916152102484763147368038940722),(137,6369152019280504376591205026504719),(138,1139543212648358057),(142,1139547611097522290),(143,309519770349819128640803627040),(144,20771621605576233774097302412889178144),(145,500954136914342648964948399057271809237024),(147,132506990575761),(148,1121528813870252146),(149,9334890234054005178400),(150,616563963405992304086214656138),(152,41377110011421326228397420320773111839),(154,616566986015689263431629807730),(155,284752505349182113926925770781),(156,704545),(157,1121528814004502732),(158,9335174025712856826040),(159,41875712499088503712552542970529128503),(160,16643268638),(161,76171477040473068213108766),(163,2535548814761367306961288754880534),(164,2398342472198974070813),(166,5131994377749018893908951772061841),(167,9335137987016541839474),(171,18777373877036475300431007980816949270),(173,10551893424771143294983),(176,105563586494497),(181,1393959929387955402185391121461848171230789663),(185,968317352741691409),(186,1017931725769457778),(187,276899572657911084732245871725231149004965029429477410),(188,1139547611097038878),(190,12886147105),(194,306084846928036256627459973148713239285882166704406562),(203,91819019944070),(204,94018043199622),(207,1139547611097555058),(208,14905419600110310195234),(209,9298240006262598221958),(210,99515601338502),(212,34759015656392787813941270),(213,26296534919090934823256095),(214,51509653890049997393332488773183012898),(223,1012658830597341971164761939978),(224,136904365744242),(229,5131925054918252048440466153398299),(230,1135044009322422387),(231,2535548814761367306972833761198111),(237,1612345298024603689),(238,127008761258150),(242,35737819283481),(244,13208990287238907355206),(250,106394143064138610494791712),(251,11806425149669825126432),(252,517972787932479526),(255,85216178167850),(267,9298280541963483824243),(268,16644243486),(269,1058456975187476648),(272,1121528813870252205),(274,1139547609687761010),(275,136905372786745),(278,136904366006386),(283,9298240006267967455386),(288,247607352588871973286095110160),(290,837732206544936983),(294,13355924648407215857675),(296,1414163272303001611),(297,11806479192865622130720),(299,112713364906123),(300,126458267345096),(301,1585335793613381664),(307,18136064266755552825303066),(311,371),(317,129208119345182),(323,1837523629186318408),(352,1121528812594897041),(369,132505379938449),(370,277328793864097631546246447120),(372,1819518574713471015),(382,19647221536770239666315286),(388,14228750536),(389,1139539913106604205),(390,9664208929),(392,1135044011469906035),(411,247603725516224686323537100806),(414,35737886392352),(419,11806461178467179749408),(421,76171514199764864320847987),(439,170161124172583240076370522944585802842146),(452,297137347494716228791800496162),(454,9298280541963484373107),(456,1139547610761756872),(459,8276050094276458866467115964661770),(473,960749673774033640112840310822),(480,131957033410763),(484,70730646814484620961644594),(501,563012083009577008),(502,130306490867827),(528,563012083009683516),(529,105565598990369),(535,1522263958689046546),(536,20771621605576233774097302412956287008),(538,126458267345010),(539,118211191832726),(544,132506923409578),(545,14161174642),(546,14832697501),(555,70730646814484620961529886),(559,139103053611165),(567,73752592532275843088703636),(593,98967590625448),(594,18438295717155610491609113),(607,111064097464474),(612,52174227224088951577941800193437548550),(624,15705333875),(625,129208120270962),(626,15705358563),(627,15436898419),(629,98967926169768),(634,9335173996571838972018),(656,9187564043223227007144),(660,14351832620417824284678),(672,1139543208419590174),(692,138551351017505),(697,6774587281134231325918179115991110),(708,12886081569),(711,562985691509030944),(713,9335174029561348718773),(714,1058470171608981619),(715,1135039063399170220),(722,1657386792527724592),(725,1139544862318485692),(751,13724918087124272185396),(752,921139219441970303187357696050),(753,139104933027954),(754,136905641074802),(772,563013732679901244),(774,1121530463137374361),(781,1711436585663037532),(788,990902981179441290),(796,563013732679901276),(798,623997044324487282061497999474),(802,136352327458849),(809,14315123789751604543522),(816,6174670880),(817,3547451),(822,3186967),(823,1612415116274950179),(825,3318043),(826,864791192133902366),(829,132504910127280),(830,16643711006),(831,3514655),(832,17594266599438),(835,14794739135668052885538),(837,432),(845,1040449724912812182),(847,224307083665484),(849,131954281152545),(855,3383607),(858,11437373169657520209951),(860,3547447),(863,3383611),(864,3416379),(867,136905574195431),(876,30790016974870),(885,309515236398254127075517857826),(886,3318099),(890,563012083009781840),(892,3514703),(913,10551929453568162258970),(917,32989308665882),(922,16174686353),(923,3416427),(930,10551929453568162258958),(950,3449191),(951,11806208973589243494429),(958,940931153109499728499986358304),(959,1139539913106366621),(960,420),(962,428),(963,9150404751430273728542),(972,128655746220065),(978,32040223802813787805122570),(1018,1585329197416046624),(1024,579393721486876025016562384936),(1033,123616834470152191827386402),(1034,1121528814205984976),(1043,108211921663782136115421222),(1052,11806208974138932191257),(1056,1135006073687965820),(1058,1058472919582457970),(1059,4612231017211802509372),(1061,517946396431958042),(1075,4125806661722910743014263376384913609589063714),(1081,8117432186925086769185),(1098,28723617905),(1104,1116998272918429726),(1123,96718677800160054364004384),(1126,9335174026812368273522),(1128,35738154893344),(1148,131954280898624),(1161,1504246261309063238),(1162,1504264403250921542),(1169,6368939089060312379133258705018920),(1170,1058473471284658290),(1173,13577366650333239771215),(1177,1139544860908757149),(1178,3547423),(1182,4612194960923368349713),(1184,37783211921949166198521888),(1185,11437526296992653131814),(1194,170161124192880507379636556270046649131042),(1197,3514721),(1220,2434136759790973803798492227059736),(1223,139104932528242),(1226,1139547610090455154),(1230,139104932921458),(1240,1053905541636317214),(1241,1121528813870227632),(1249,13557252179),(1250,3449203),(1251,3383667),(1257,1135037413930401964),(1258,35738154893343),(1259,563012083009585200),(1261,1135043453391888414),(1267,129207784136843),(1270,1139543212648317098),(1274,9298240006267967611082),(1277,4612194975767178207264),(1278,139104060407989),(1281,9298240006267967348906),(1295,8634112159971199967296),(1301,123617277192009961460531234),(1304,1058472919313989746),(1308,124259109388402),(1322,26296202859679909463449626),(1323,15906521293),(1324,1657386792527921231),(1328,136904701190297),(1329,416),(1334,136904701657257),(1340,126449676247070),(1341,413),(1342,17594266632214),(1345,16106790942),(1346,139104932528309),(1347,14765605011),(1353,12322934004626561294410),(1354,9298240006267967209642),(1359,1121530462801936498),(1363,1040455773099180166),(1374,11806208971389213605905),(1375,1058472919582482546),(1376,124806650757288),(1378,517946946456313882),(1391,16711614581),(1395,1085496718383489169),(1403,9298280541963484291187),(1404,1139544862318362834),(1413,517973337956999210),(1422,579425458704555253046377447483),(1425,132506923581645),(1428,1058466873074098291),(1431,11437499272096421175334),(1434,1121528813870399654),(1435,1139539912703975539),(1437,1010267275345448851108805279782),(1438,129207784546474),(1439,11437499272096421175318),(1444,187),(1448,139104932503705),(1451,98967590600734),(1452,864790096045736000),(1457,1035945574924869696),(1473,1121528814205984944),(1487,1121530463808970936),(1495,562985691509047338),(1501,9187500967539139477657),(1502,76472675437228434505547921),(1522,1080992561818869838),(1526,7505189786293508112291037849018378),(1531,9187500967539676381337),(1532,12886179873),(1546,14765604947),(1548,12322934004626561294350),(1557,864771402066083873),(1558,12885540897),(1559,139102315061402),(1560,126456722931745),(1573,108202661326179745518772275),(1576,1139543212648112304),(1584,193),(1593,9187564045425672847533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7ac2b181130b49 0x30641e385610ab6 0x5c43ff8a831526 0x108c09c807d09ce) (w 0x29ec3a380f50d82 0x30c435187850df2 0x2fe40118c6100c2 0x10c630806102fa)) (q (w 0x13cc27685be8047 0x640c7808880c3 0x663a280d90e46 0x318443c80350ff1) (w 0x12a40df839680fb 0x224c12d87f5009e 0x227c45287fb0113 0x150c630881f1136))) (q (q (w 0x24d453d871b0046 0x1843c286f90d16 0x1f41368781138a 0x194c29480168197) (w 0xbf4106831901c6 0x1a2c49a89d5067a 0x9b43c089c500c2 0x47c01a8810802f)) (q (w 0x1e044e280610196 0x9b4011854318c2 0x27d460a40cb80fa 0x245407383c7017a) (w 0x1e1437c889f0ff6 0x23c2538872817b 0x15745018563007e 0x2ebc56281eb021e)))) (q (q (q (w 0x30b41ce80bd063e 0x108c13685690272 0x139c0118c611862 0x7d4022403f8196) (w 0x256c43e802d0e46 0x22243fc88950cfe 0xfc1548023111e 0x24d437c8088805b)) (q (w 0x29ec34587850e36 0x226c44f88a50ff6 0x150c630881f112e 0x6c28340898046) (w 0x242c09188ca8037 0x1d1c38d854311fa 0x32e3c286f914f6 0x2042cd801b1181))) (q (q (w 0x1db449e895502ae 0x1dcc086858f0f02 0x99c08c8681058a 0xc7c53d86cd04a6) (w 0x1740128b3a8037 0x6c47b88c502b6 0x1db449a82670232 0xab415581930f02)) (q (w 0x198c162892304d6 0x94c2c781d70d16 0x29ec3b9810d0d9a 0x15c022401b863e) (w 0x1ffc40989fb03ea 0x248c0c9801b1016 0x94c08681d7058a 0xaa4065831f0b1e))))) (q (q (q (q (w 0x1dcc38d86cd0a86 0x17fc345866314f6 0x22401f80430046 0xec36c401b805a) (w 0x12042848051036e 0x39c26d815109a6 0x1fec05e8c1908fa 0x29ec3b98897113e)) (q (w 0x1e043b687850df2 0xe740be80fb0ad2 0x15ca016c139185a 0x134c240808f0ae2) (w 0x5c43518a8308fa 0x2a7a028c139073a 0x434028405783d2 0x17fc2a1802d063e))) (q (q (w 0x1e1437c8a7b0ee6 0x30b43378c310ad2 0x108c09c87810eda 0x6c01f802318c2) (w 0x4ec309401b8086 0x1643fc402380e6 0x16aa016cc6110f2 0x31427583170be2)) (q (w 0xe440f58c510606 0xfe591857f13da 0x14618882590611 0x224c3fd81cf1149) (w 0x20fc03d4059903e 0x16408f88cb1022 0x18401f8051008a 0x1a2c3c08663138a)))) (q (q (q (w 0x2c8c2ff85430552 0x3184016826d09ce 0xea01fc01b0086 0x11f4269848103a6) (w 0x4e43fd80d90d6a 0x29ec3b9817d01f6 0x2714030868b0d72 0x244a01dc26d0f02)) (q (w 0x158c1e3808f09aa 0x2ebc0f5855d0ac2 0x1be43b6866f0076 0x2643c287810ad2) (w 0x30b41ce826d0e6a 0x4e461884230b12 0x10c2ff8c61007e 0x224a01fc4e70036))) (q (q (w 0x271403088cb023e 0x1e52028c26d0f02 0x11421a8173026a 0x225c44987fb00b2) (w 0xfc1548c6110f2 0x11202ec0430036 0x21f43fc813100be 0x12fa02fc81b110a)) (q (w 0x43c0118385079e 0x52453e82c30fba 0x232c3ff824504a6 0x6c0cf8a7b0d9a) (w 0x3c404240738086 0x360cf8175001a 0xb0c17982531081 0x7040698b230046)))))) (q (q (q (q (q (w 0x39c054407b833e 0x1db4337881111fa 0x29e462540818f02 0xb140e78923100e) (w 0x163c129810d0592 0x1ec26d8081063e 0x150c00680450cde 0x198c53d87730d9a)) (q (w 0x1cc3c0876d0d16 0xaa40cf805d00be 0x3601f80430036 0x1ee2c781e50f95) (w 0x1f2c16584a51071 0x21653d86cd1022 0x14a401282ab0765 0x56c4918119022e))) (q (q (w 0x1eb416482c504ce 0x94c3e087af0f7e 0x1ec0428093063e 0x16642ff8543001a) (w 0x198c49a8a7b0d9a 0x1cc3c0876d0d16 0xaa40cf805d00be 0x3601f80430036)) (q (w 0x15cc2e883df0c35 0x11f424080571226 0xaa444b84d709a6 0x1dcc09c839d0a86) (w 0x1db43c286f914f6 0x1433840258f02 0x94407080e90236 0x1a2c33186d90e56)))) (q (q (q (w 0x7040698b56800b 0x8c2c18bba80af 0x140c28b8ae70b62 0x5c4085805709b6) (w 0x9445240578e6a 0x1db40858057010e 0x30b41ce87350f02 0x4e4618858902fa)) (q (w 0x6c630803f001a 0x3184211400d8086 0x318400a87f88037 0x2540358218804b) (w 0x5427e85430ffe 0x941368c61001a 0x63c0d64025801a 0x2cbc18d831903a2))) (q (q (w 0x1a2c35c88d1067a 0x9b43c089c500c2 0x203c04f8024807f 0x96630800d002a) (w 0x454083834f16ad 0x10e3fd880f0042 0x8644e384a70121 0x231c18f86cd1282)) (q (w 0x19d4021881113b6 0x9b43fd82a9101e 0x1a6c22084368087 0x250c18181b503d6) (w 0x1b3406886af0d7e 0x1f3418e876f013a 0x19d424180450086 0x9b43fd82a9101e))))) (q (q (q (q (w 0x543fc880f013e 0x9ec0128c61001a 0x560068c61002a 0x4dc3ec84bd1265) (w 0x341548101008a 0x542f88c6110f2 0x941618a84804b 0x318453680ed16b2)) (q (w 0x30ba012c00d002a 0x4dc52a87d9021e 0x170c05b8429008a 0x3400a82a904de) (w 0x136c630887904da 0x9bc56f85be8087 0x318443c826d002a 0x9402182c309b6))) (q (q (w 0xc012cc610ff6 0x10c01f87f88087 0x15e006802509fa 0xc5ab8b510f59) (w 0x5400680ed14da 0x15e01280570596 0x5463080ab01f9 0xc2c096405d801a)) (q (w 0x40c4fe86290116 0x1742c284b9079e 0x17626d8015001a 0x17e29885870721) (w 0x2b02035c4fd007d 0x2d44530861300be 0x1ac16182cb0f5a 0x17459b80430ff2)))) (q (q (q (w 0x15c0128015001a 0x10e09e8612804b 0x2d440a6800b1855 0x16240be8bf900ea) (w 0x29b40af80ed01b6 0x94006801518c2 0x10c3bf8bf68017 0x2d440038b3700ea)) (q (w 0x54630817d17f2 0x24ca012c025001a 0x17c45a8816100a6 0x2e012800a8087) (w 0x21e43fc806910f9 0x17fc00684fd18c2 0x219a012c00b002a 0xc6c01f883f0592))) (q (q (w 0x1841818059023e 0x150c630802504da 0x2c2ff800d09fa 0x1e044e2868b0cc6) (w 0x24540844053802a 0x11bc1618009088a 0x19c30781a3015a 0x3184029804501ba)) (q (w 0xe4c06d800b0552 0x1e1437c800d0612 0x3945534009802a 0x57c003858902fa) (w 0xf0418485f30012 0x144428a81dd0516 0x31c06783c70946 0x165c0f5855b14da))))))) (q (q (q (q (q (q (w 0x2c00a8c61152a 0x279c0cb4009801a 0xc41c6821700aa 0x14ac59a850f0696) (w 0x3400580150012 0x279c06e81988013 0x165411b89f5150e 0x2459183cf167a)) (q (w 0x270a004c00b001a 0x9b442585c3021e 0x92018c781138a 0x2042012cc610846) (w 0x14402c811f00d2 0x3427e854318c2 0x9b4030800b0bfe 0x543c089c5004a))) (q (q (w 0x7ac2ac803080a7 0x2eec307405589b6 0x5f42df85d114c2 0x3184012805304da) (w 0x24017804509b6 0x2714154800d0016 0x109a012c0150f02 0x20545c181cd0e6a)) (q (w 0x3184211807c805f 0x2bdc1c6849a80af 0x54012802f0aaa 0x96004800d0016) (w 0xbe003805500f9 0x2ca425d8bf900a5 0x31842af802f008a 0x941e780090552)))) (q (q (q (w 0x170c136807c805f 0x1c2148781138a 0x136c01783ed14ae 0x26ca004c0250012) (w 0x940048441019e 0x242a004c00d002a 0x47c064883f00da 0xfc33189c500c2)) (q (w 0x29ec345878100a2 0xec4025402584da 0x6fa017c6f1050e 0x1be43458935009e) (w 0x13e3fd804b8f0a 0x113c37c84ad005e 0x224c47c87850cc2 0x207c44b88a5113e))) (q (q (w 0x150c01240518a86 0x1f402885ff09fa 0x318400680150016 0x8542208426804b) (w 0x88463981cd04aa 0x2c0068015004a 0x207c01d40258012 0x17fc6308879114a)) (q (w 0x146012800b002a 0x13416282c90f49 0xc7c5d7872b000a 0x150c2b487f11006) (w 0x9b40b8817b0272 0x2c63080510036 0x2601280090406 0x2e630804110f1))))) (q (q (q (q (w 0x224c07f81470089 0x9640f8897114a 0xa4026cc610081 0x9400680090a86) (w 0x150c01482450016 0x340048015119a 0x692012cc610552 0x86c51880bb0186)) (q (w 0xe41c98abf046e 0x233401580db017a 0x162406a815f09c6 0xa41228c2d02fa) (w 0x2434586b90a86 0x4e463082a9001a 0x7fa028c015004a 0xe4422823703d6))) (q (q (w 0x57c27188cd0056 0x1ae4154800d0012 0xc7c00a80250d16 0x5f42b4824500a2) (w 0x150c63080290b12 0x3400a8009119a 0x96012801b0552 0x179418483bb0251)) (q (w 0x14ac54f89251646 0x5400484e3004a 0x2d2004c2a9001a 0x19f440580450a32) (w 0x203c40387f91142 0x241548c61003e 0x240378808801b 0x72c03f4015801a)))) (q (q (q (w 0x318444d889d143e 0x5401a80258012 0x1fd200ac05718c2 0x22742b2804b0182) (w 0x229444f88930ff6 0x1d1c38d881f1136 0x318401a402994f6 0x2a0c05388108057)) (q (w 0x54014802b1016 0x318402b826d00c2 0x340048781138a 0x262408c81a8801b) (w 0x1ad40c781d30162 0x1a2c35c80e701b2 0x271413680610272 0xdb400240158f02))) (q (q (w 0x202c3f8831f06de 0x3e42ec80150ff6 0x16fc53187370ba6 0x13742e1842d00c2) (w 0x4e41368781138a 0x15a403a81108053 0x9b409780fb0052 0x6c5fc817d09ba)) (q (w 0x318400687991862 0x360048781138a 0x29ec3668347101d 0x7540dc83368053) (w 0x17640fc8503085a 0x2d8c07c824d0b86 0x224c44e8a1f163a 0xaa440f889b114a)))))) (q (q (q (q (q (w 0x18453187370eda 0xe63c089c504da 0xf1c2a485450061 0xee41d88a59122a) (w 0x1e1437c8a7b0e8e 0x13c1434031913e 0x1fd422780370062 0x1c6c44b881f1126)) (q (w 0x1e1437c8a7b0e8e 0x21e400684e1113e 0xc60048c61113a 0x44452c85451229) (w 0x145422f85170726 0x3640da81dd0a22 0x9b427087fb17f2 0x1a2c35c8a7b0e8e))) (q (q (w 0x1e044e287850df2 0x224c09c889f113a 0x2463088790062 0x3c4504037801a) (w 0x13f401f82a918c2 0xd9c2a38302801f 0x202c3a38a5900da 0x202430785d10b7e)) (q (w 0x145c01587f10ffe 0x1a2c3318a7b0022 0xb0c1368781138a 0x2427e803f059a) (w 0xdc03e802b801e 0x3184322404f801a 0x30aa028c04f0272 0x3cc5de8071024a)))) (q (q (q (w 0x10c0a6817116ae 0x2fe4186815f00ea 0x31840288a6d02fa 0x13c01b800d09c2) (w 0xac01840378012 0xea006c00d00ae 0x207c3fd801f0bfe 0x211c031402b98c2)) (q (w 0xc7c00480130d46 0x318400685690036 0x1ad40024031806e 0x18242ec836f06da) (w 0x18434586b90272 0x2fe40978781138a 0x15a45d78191063e 0xc42ff86a304da))) (q (q (w 0x31842b480130056 0x3400d80370012 0x318400f87f8801b 0x1dc14d85928063) (w 0x3400482a9132a 0xdc00584e4806f 0x2e3fc80090062 0xee31c84510bbd)) (q (w 0x1bac20c83b90de9 0xcb451587650076 0x206c01885ff0862 0x7dc63088791102) (w 0x21e40068a7b0d9a 0x2224005888f18c2 0x2e00d8009110e 0xee22f85311339))))) (q (q (q (q (w 0x10e630801f0ff5 0x232027c6450271 0x318400f80091506 0x146630804f001a) (w 0x3463088f90145 0x134272405380a2 0x14c0288009006e 0x14c06680a280a7)) (q (w 0x34004803709ca 0x134405405380a2 0x13d401d822480ab 0x5f4306898f05d6) (w 0x178c630805317f2 0x14401b84e5001a 0x94c40840378012 0x29ec36687fb027e))) (q (q (w 0x2401b800b0552 0x31840278c61003e 0x12a41dc82868077 0x1fd4495825b0096) (w 0x225c40f800b1126 0x1c6c452889d113e 0x2401b8a7b0e8e 0x12e63087fb18c2)) (q (w 0x147419183270481 0x134c37a89d70842 0x207c005816f09ae 0x229444e889f112e) (w 0x226c00480370096 0x14663087fb18c2 0x108419183270711 0x76409c84d30902)))) (q (q (q (w 0x2c44983eb1256 0x227c40f803b0bfe 0x29ec3a388a5113a 0x318400480370096) (w 0x112025c05109fa 0xaa446581750102 0x139401b800d00a3 0xe6c28340538012)) (q (w 0x20042cd88f50372 0x48425487a50992 0x2e44fd823912aa 0x1e043b6868b0cc6) (w 0x1dcc18f810d0b1e 0x1b3412982c9058a 0x5ac024405794f6 0x46402b883311fe))) (q (q (w 0xc7c129810d04ce 0x2c00682a900a6 0x1394025803b0bfe 0xdc53d87730d9a) (w 0xaac41340498012 0x9442cd872711ea 0x15c4aa88130242 0x1db434586630172)) (q (w 0xc7c086858f0f02 0x1b3412982c50ee6 0x11f40c2405794f6 0x176022869f0902) (w 0x12402980571015 0x2401b800b001a 0x126025803b0bfe 0xdc408804b009a)))))))) (q (q (q (q (q (q (w 0x16740178be4809b 0x204c09084a9095a 0x17fc05c89fb12aa 0x4343c286f90b1e) (w 0x15418f8a7b0ee6 0xdc00688d1058a 0xc7c024803b0012 0xbe025800b009a)) (q (w 0xdb44aa82630009 0x159421084d513ae 0x4340bd81710172 0x4e453d8773063e) (w 0x17fc00985690d46 0x3400580370076 0xbc630804b0012 0x19b424180ea8017))) (q (q (w 0x7c014831b0ca6 0x1ae44a1801d18c2 0x3613686d90d16 0x294006802715f1) (w 0x13740db85c30852 0x115c40385d10baa 0x1b6440187f11012 0x1e044e282a91142)) (q (w 0x2c34586b91286 0x318400f880f0012 0x36018826d0086 0x7c407809f001d) (w 0x124c006400f98c2 0x203c0188043001e 0x112006cc61003e 0x120c11a87cd029e)))) (q (q (q (w 0xaa43c3833d063a 0xaa43fc88a1101e 0x2c0218c61003e 0x318400f8141001a) (w 0x21e402087f8801b 0x4ac43c400f98c2 0xa644c7401d98c2 0x74013c99500ee)) (q (w 0x3400482a909ca 0x940bc400f801e 0x2c007800d0042 0x6dc0598016803b) (w 0x1ae4597803f031e 0x18453187370d16 0x5e3c089c504da 0x17fc01080030a81))) (q (q (w 0x5da001c00b001a 0xc00e40258066 0x137403280248007 0x1cdc3b6868b0cc6) (w 0x2714136806114c6 0x9a00ec2c90f02 0x2415484e50006 0xb0c5cf4003801a)) (q (w 0x14840da85f1165e 0x842708a6d0a22 0x24001811d0a56 0x2c007868b0d72) (w 0x17c43634003801a 0x2427080ef0a42 0x2c006852b0042 0x2c2c1098302801f))))) (q (q (q (q (w 0x76c3b0868703da 0x226c50f82930bc2 0x198c40f889d0792 0x2714030876d0d16) (w 0x6c00140258f02 0x8435a81788053 0x3434586b90016 0xa413680030272)) (q (w 0x64400e8c308043 0x8401283690606 0x1a2c331802904da 0x185c005859918c2) (w 0x24009800d0bfe 0xaa427280270006 0x3c001c00d0012 0x34001852b133a))) (q (q (w 0x7c05f40038016 0xc3c089c518c2 0xb4005400d8012 0x34423a8044801f) (w 0x9b41548b3f0d6a 0x29f408b842e8043 0x640d080d70dda 0x10a401081db1312)) (q (w 0x175c2ec80f90b86 0x226c50f88a50ff6 0x24d440f889d0792 0x1cdc3b6868b0d72) (w 0x9b403085ff14c6 0x204200cc781138a 0x29ec3668253002e 0x20fc00e88fc802f)))) (q (q (q (w 0x26c40578bec803b 0xb943398079100e 0x64410281a10ca6 0x163c5d78ac504a2) (w 0xb14164801d063e 0x6408280170586 0x1a2c33189350b32 0x271413680610bfe)) (q (w 0x2c630800f0f02 0x3600680090006 0x19cc08d40178036 0x140fc8ac505d2) (w 0x9341ce831f002a 0x174c2ec842d0cde 0x16fc2e18c2d0072 0x137409780fb01f2))) (q (q (w 0x15a46188bf902fa 0x4c09c800718c2 0x1e044e2876d001a 0x240018a630e6e) (w 0x112002c01704da 0x21f453e81750142 0x2427282a90106 0x21e4440881b000a)) (q (w 0xc447888518c2 0x164022400d8ff2 0x318444b81750027 0xc00284e50552) (w 0x50a00ac00d0012 0xc1548c61003e 0x13940018050802f 0xc2200cc0050012)))))) (q (q (q (q (w 0x129c29a84a10cf6 0x139451c877d0c26 0x8d4002800b0ee6 0x99c08782c30b1e) (w 0x29ec3668253063e 0x5c00c800d0012 0x17200cc00d002a 0xb24011817507b2)) (q (w 0x202412982c3058a 0x6440887f11006 0xaa400a80170bfe 0x1dcc366800509ca) (w 0x34004800314f6 0x3184027800d8016 0x95c2218c2a802b 0x3dc07289d314ae))) (q (q (w 0x8b417181270582 0x1cd40be8bf902be 0x2c63084e50b12 0x340048003000a) (w 0x5c3fc4005802a 0x360218c61003e 0x34630801f0281 0x6d41138b2e801b)) (q (w 0x1a2c35c84e1166a 0x541548046802b 0x2c002800d10f2 0xaa40098c610012) (w 0x31840018879112e 0x229401588788027 0x56009800318c2 0x5400bc0970b11)))) (q (q (q (w 0x2c6308013000e 0x4e00680050006 0x13f40078011007d 0x1400580130a56) (w 0x1c1a5400f801a 0xc00484e1001e 0x3e005800d000a 0x186c2408abd0dd5)) (q (w 0x174402287930ac6 0x1b1c01e863d1706 0xaa4468833d046a 0x4c00680050016) (w 0x2453d87730d9a 0xc44788811036 0x2c002800d044e 0x6ac4084009801e))) (q (q (w 0xcf411a803d008a 0x1400582a904a6 0x1b340078013001a 0x89c004800314f6) (w 0x26002800b001a 0x3c0048007002d 0x2c002800318c2 0xd43fb4003801a)) (q (w 0x40018c6110c2 0x7c020805a800b 0xc63088610fee 0x26a000c0050002) (w 0x5a480010006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3970 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1070,(R Z1982 u55 55),(R u44 Z3085 44)⟩,⟨⟨(R Z323 u23 23),Z4057,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1277,(R u48 (R u44 Z2228 44) 48),Z3467⟩,⟨⟨Z605,Z4159,Z605,Z605⟩,Z1464,Z2598,Z3703⟩,⟨Z814,(R u34 Z1719 34),Z2782,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),Z2053,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4076,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3546⟩,⟨(R u109 Z651 109),Z1506,Z2656,Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),Z1770,(R Z2880 u55 55),Z3913⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4016,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1203 u23 23),Z2106,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z455,(R Z4108 u103 103),Z455,Z455⟩,(R Z1391 u123 123),Z2375,Z3591⟩,⟨Z717,Z1535,Z2699,Z3816⟩,⟨Z952,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,(R u98 Z2163 98),Z3337⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,Z1427,Z2513,Z3637⟩,⟨Z778,(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),Z3847⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2991,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),(R u48 Z2013 48),Z3112⟩,⟨⟨Z377,Z4061,Z377,Z377⟩,Z1285,(R u44 Z2233 44),Z3493⟩,⟨⟨(R Z615 u108 108),Z4163,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1737 98),Z2789,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u95 Z1157 95),Z2064,Z3223⟩,⟨⟨(R u1 Z424 1),Z4081,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R u48 Z2341 48),Z3560⟩,⟨(R u109 Z663 109),Z1510,Z2673,Z3787⟩,⟨(R u82 Z907 82),Z1792,Z2897,Z3917⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4020 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1214,(R u44 (R u34 Z2119 34) 44),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z497,(R Z4112 u103 103),Z497,Z497⟩,Z1399,(R u63 (R u48 Z2392 48) 63),Z3602⟩,⟨Z721,Z1540,Z2710,Z3827⟩,⟨Z963,Z1855,(R (R Z2959 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4042,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1242,(R u44 Z2179 44),Z3385⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,Z1433,(R Z2539 u97 97),Z3649⟩,⟨Z783,Z1618,Z2757,Z3858⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2997,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3980 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),(R u48 Z2020 48),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,(R u18 Z1299 18),(R u48 (R u44 Z2241 44) 48),Z3500⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,(R u95 Z1487 95),(R (R Z2642 u119 119) u123 123),Z3742⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u95 Z1169 95),(R Z2089 u45 45),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4093,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3574⟩,⟨Z694,Z1515,Z2681,Z3794⟩,⟨(R u82 Z914 82),(R u44 (R u34 Z1801 34) 44),(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4027 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1222,(R u44 (R u34 Z2131 34) 44),Z3321⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1404,(R u48 (R u44 Z2446 44) 48),Z3616⟩,⟨Z726,Z1546,(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R u18 Z971 18),(R u109 Z1887 109),Z2965,Z3942⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,Z1254,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3446⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,Z1439,(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨(R u48 Z787 48),(R Z1629 u31 31),Z2767,Z3868⟩,⟨(R Z1044 u23 23),(R u98 Z1943 98),Z3004,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R u48 Z2028 48),Z3194⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R u82 Z1316 82),(R u109 Z2311 109),Z3519⟩,⟨Z632,Z1501,Z2652,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),Z1753,Z2859,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,Z1197,(R u109 Z2096 109),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R u109 Z2363 109),Z3579⟩,⟨Z703,Z1530,Z2692,Z3805⟩,⟨Z937,(R u44 (R u34 Z1813 34) 44),Z2912,Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4031 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1226,(R u98 Z2151 98),Z3327⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1413,(R u48 Z2459 48),Z3620⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1586 95) 127),Z2745,Z3839⟩,⟨(R u18 Z983 18),Z1905,Z2972,Z3946⟩⟩,⟨⟨⟨Z305,Z4050,Z305,Z305⟩,Z1267,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3462⟩,⟨⟨(R Z564 u79 79),Z4155,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1447,(R u98 (R u82 Z2586 82) 98),Z3686⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1663 1) 34),Z2776,Z3879⟩,⟨Z1059,Z1955,Z3015,(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3973 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,(R Z1983 u55 55),(R u44 Z3087 44)⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,Z1280,(R u48 (R u44 Z2229 44) 48),Z3488⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨Z815,(R u34 (R Z1729 u2 2) 34),Z2783,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3993 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1119 82),Z2056,Z3220⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R (R u109 Z2327 109) u125 125),Z3547⟩,⟨Z652,Z1507,Z2665,Z3765⟩,⟨(R u82 Z902 82),Z1780,(R Z2881 u55 55),Z3914⟩⟩,⟨⟨⟨Z194,(R Z4017 u23 23),Z194,Z194⟩,(R Z1205 u23 23),(R u109 Z2109 109),(R u63 Z3271 63)⟩,⟨⟨Z469,(R Z4109 u103 103),Z469,Z469⟩,Z1394,(R Z2381 u112 112),Z3593⟩,⟨Z718,Z1536,Z2700,Z3817⟩,⟨Z953,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,(R Z2166 u108 108),Z3339⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,Z1429,Z2525,Z3639⟩,⟨Z779,(R u95 (R Z1600 u79 79) 95),Z2753,Z3848⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),Z2992,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3977 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2014,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z382,Z4062,Z382,Z382⟩,Z1288,(R u48 (R u44 Z2235 44) 48),Z3495⟩,⟨⟨(R Z616 u108 108),Z4164,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1481,Z2623,Z3722⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1739 98),Z2793,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u95 Z1160 95),Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4087,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R u48 Z2342 48),Z3561⟩,⟨(R u109 Z664 109),Z1512,Z2678,Z3789⟩,⟨(R u82 Z909 82),(R (R Z1794 u97 97) u103 103),Z2898,Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4022 u23 23) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R u34 Z2122 34),Z3317⟩,⟨⟨Z498,(R Z4113 u103 103),Z498,Z498⟩,Z1400,(R u63 Z2399 63),Z3613⟩,⟨Z722,Z1541,Z2719,Z3829⟩,⟨Z964,Z1868,(R (R Z2960 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,Z1247,Z2185,Z3395⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,Z1436,Z2541,Z3661⟩,⟨(R u48 Z784 48),Z1620,Z2761,Z3860⟩,⟨Z1023,(R u98 Z1936 98),Z2998,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3981 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1094 18),Z2021,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z401,(R Z4067 u103 103),Z401,Z401⟩,(R u18 Z1303 18),(R u48 (R u44 Z2242 44) 48),Z3505⟩,⟨Z620,Z1490,(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2802,Z3902⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R Z1178 u119 119),(R u109 Z2091 109),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4095,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3575⟩,⟨Z695,Z1516,Z2682,Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4028 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1223,(R u34 Z2134 34),Z3323⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1406,(R u48 (R u44 Z2448 44) 48),Z3617⟩,⟨Z729,Z1547,(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨(R u18 Z972 18),Z1888,Z2966,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1256,(R (R Z2218 u108 108) u111 111),Z3447⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,Z1440,(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨Z789,(R Z1630 u31 31),Z2768,Z3873⟩,⟨(R Z1046 u23 23),(R u98 Z1944 98),Z3007,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R u48 Z2029 48),(R Z3198 u61 61)⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,(R u82 Z1319 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3521⟩,⟨(R Z640 u45 45),Z1502,Z2653,Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),Z1756,Z2872,Z3907⟩⟩,⟨⟨⟨Z186,Z4013,Z186,Z186⟩,Z1199,(R u109 Z2097 109),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4103 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1372 95),(R u109 Z2364 109),Z3582⟩,⟨Z705,Z1532,Z2693,Z3806⟩,⟨(R Z938 u23 23),(R u98 Z1826 98),Z2921,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4032 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,(R u98 Z2152 98),Z3328⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1418,Z2488,Z3632⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1588 95) 127),(R (R Z2747 u119 119) u125 125),Z3840⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2978,Z3947⟩⟩,⟨⟨⟨Z309,Z4051,Z309,Z309⟩,Z1268,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,Z1452,(R u98 (R u82 Z2587 82) 98),Z3688⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1666 1) 34),Z2778,Z3880⟩,⟨Z1064,Z1962,Z3016,(R Z3966 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3974 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R Z1984 u55 55),(R u44 Z3091 44)⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,Z1282,(R u48 (R u44 Z2230 44) 48),Z3489⟩,⟨⟨(R Z613 u108 108),Z4161,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨Z817,(R u98 Z1735 98),Z2787,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),(R (R Z2058 u103 103) u112 112),Z3221⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3553⟩,⟨(R u109 Z653 109),Z1508,Z2670,Z3773⟩,⟨(R u82 Z903 82),Z1781,(R Z2883 u55 55),Z3915⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4018 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,(R Z2114 u97 97),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z486,(R Z4110 u103 103),Z486,Z486⟩,Z1395,(R u63 (R u48 Z2388 48) 63),Z3595⟩,⟨Z719,Z1538,Z2706,Z3823⟩,⟨Z961,(R Z1850 u108 108),Z2946,Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4038 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,Z2170,Z3341⟩,⟨⟨Z530,Z4145,Z530,Z530⟩,Z1430,(R Z2537 u97 97),Z3641⟩,⟨Z780,Z1606,Z2755,Z3849⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2994,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3978 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),(R u48 Z2016 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,(R u18 Z1293 18),(R u48 (R u44 Z2236 44) 48),Z3496⟩,⟨⟨(R Z617 u108 108),Z4165,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u95 Z1484 95),Z2624,Z3724⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1740 98),Z2794,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u95 Z1163 95),Z2080,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,(R u48 Z2343 48),Z3564⟩,⟨(R Z665 u79 79),Z1513,Z2679,Z3792⟩,⟨(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),Z2901,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4023 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1216,(R u34 Z2125 34),Z3318⟩,⟨⟨(R Z509 u66 66),Z4116,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,(R u63 Z2401 63),Z3614⟩,⟨Z723,Z1542,(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z966,(R Z1877 u45 45),(R (R Z2961 u123 123) u125 125),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1248,(R Z2196 u59 59),Z3422⟩,⟨⟨Z542,Z4149,Z542,Z542⟩,Z1437,(R u34 (R u18 Z2551 18) 34),Z3663⟩,⟨Z785,Z1623,Z2762,Z3861⟩,⟨Z1032,(R u98 Z1937 98),Z3001,Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3982 u23 23),Z88,Z88⟩,(R u82 Z1103 82),(R u48 Z2025 48),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z402,Z4068,Z402,Z402⟩,(R u18 Z1306 18),(R u44 Z2247 44),Z3506⟩,⟨Z621,(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3747⟩,⟨(R u18 (R u1 Z840 1) 18),Z1751,Z2804,Z3903⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,Z1182,Z2093,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3577⟩,⟨Z700,Z1525,Z2690,Z3800⟩,⟨Z917,(R u44 (R u34 Z1810 34) 44),(R (R Z2910 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4029 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,(R u34 Z2137 34),Z3324⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1407,(R u48 Z2450 48),Z3618⟩,⟨Z735,Z1548,Z2732,Z3835⟩,⟨(R u18 Z974 18),(R u109 Z1898 109),Z2969,Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1260,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3456⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,Z1441,(R u98 (R u82 Z2577 82) 98),Z3683⟩,⟨(R u48 Z790 48),(R Z1631 u31 31),Z2769,Z3874⟩,⟨Z1053,(R u98 Z1948 98),Z3010,(R (R Z3963 u23 23) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R u48 Z2031 48),(R Z3199 u61 61)⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,(R u82 Z1323 82),(R (R u109 Z2324 109) u111 111),Z3524⟩,⟨(R Z643 u45 45),Z1503,Z2654,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2875,Z3910⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,Z1200,(R u109 Z2102 109),(R u63 Z3268 63)⟩,⟨⟨(R u65 Z450 65),(R Z4106 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R u109 Z2365 109),Z3585⟩,⟨Z714,Z1533,Z2696,Z3810⟩,⟨(R Z940 u23 23),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4033 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1228,(R u98 Z2160 98),Z3333⟩,⟨⟨Z524,Z4141,Z524,Z524⟩,Z1420,Z2499,Z3633⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),Z3841⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2981,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z315,(R Z4053 u103 103),Z315,Z315⟩,Z1271,(R u48 (R u44 Z2224 44) 48),Z3464⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,Z1453,Z2594,Z3692⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1668 1) 34),Z2779,Z3881⟩,⟨Z1065,(R Z1979 u55 55),Z3017,(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3975 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),Z2011,(R Z3093 u59 59)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1283,(R u44 Z2231 44),Z3491⟩,⟨⟨(R Z614 u108 108),Z4162,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3718⟩,⟨Z820,(R u98 Z1736 98),Z2788,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),(R (R Z2059 u103 103) u112 112),Z3222⟩,⟨⟨(R u1 Z423 1),(R Z4079 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),Z2329,Z3559⟩,⟨(R u109 Z654 109),Z1509,Z2671,Z3774⟩,⟨(R u82 Z906 82),Z1782,(R Z2884 u55 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4019 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1212,Z2117,(R u63 Z3273 63)⟩,⟨⟨Z489,(R Z4111 u103 103),Z489,Z489⟩,Z1398,(R u63 (R u48 Z2390 48) 63),Z3596⟩,⟨Z720,Z1539,Z2707,Z3826⟩,⟨Z962,Z1852,Z2948,Z3937⟩⟩,⟨⟨⟨Z244,Z4039,Z244,Z244⟩,Z1241,(R u44 Z2172 44),Z3372⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,Z1432,(R Z2538 u97 97),Z3644⟩,⟨(R u48 Z781 48),Z1617,Z2756,Z3854⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2995,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3979 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1088 18),(R u48 Z2019 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z391,Z4064,Z391,Z391⟩,(R u18 Z1297 18),(R u48 (R u44 Z2240 44) 48),Z3498⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R u95 Z1485 95),(R (R Z2641 u119 119) u123 123),Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2795,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 Z1166 95),(R Z2086 u45 45),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3572⟩,⟨Z671,Z1514,Z2680,Z3793⟩,⟨(R u82 Z912 82),Z1799,(R (R Z2906 u119 119) u128 128),Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4026 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u44 (R u34 Z2128 34) 44),Z3319⟩,⟨⟨(R Z510 u66 66),Z4117,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1403,(R u63 Z2402 63),Z3615⟩,⟨Z725,Z1545,(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨Z970,(R u109 Z1886 109),(R (R Z2964 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,Z1251,Z2211,Z3445⟩,⟨⟨Z547,Z4150,Z547,Z547⟩,Z1438,(R u34 (R u18 Z2557 18) 34),Z3665⟩,⟨(R u48 Z786 48),(R Z1628 u31 31),Z2763,Z3866⟩,⟨Z1043,(R u98 Z1942 98),Z3003,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R u48 Z2026 48),Z3177⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,Z1311,(R u109 Z2307 109),Z3517⟩,⟨Z630,Z1500,Z2647,Z3749⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2805,Z3904⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,Z1196,Z2094,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1368 95),(R u109 Z2362 109),Z3578⟩,⟨Z702,Z1529,Z2691,Z3803⟩,⟨Z926,(R u34 Z1811 34),(R Z2911 u128 128),Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4030 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1225,(R u98 Z2148 98),Z3325⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,Z1412,(R u48 (R u44 Z2453 44) 48),Z3619⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1583 95) 127),Z2736,Z3837⟩,⟨(R u18 Z981 18),(R (R Z1901 u97 97) u103 103),Z2971,Z3945⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1265,(R (R Z2220 u108 108) u123 123),Z3460⟩,⟨⟨(R Z559 u79 79),Z4154,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1442,(R u98 (R u82 Z2583 82) 98),Z3684⟩,⟨Z791,(R Z1658 u128 128),Z2773,Z3875⟩,⟨Z1057,(R u98 Z1950 98),Z3013,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),Z2034,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1325 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3525⟩,⟨Z650,Z1504,Z2655,Z3762⟩,⟨(R u18 Z894 18),Z1765,Z2878,Z3912⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4015,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,(R u109 Z2103 109),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),(R Z4107 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,Z2374,Z3589⟩,⟨Z716,Z1534,Z2697,Z3813⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1229,(R u98 Z2161 98),Z3335⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,Z1424,Z2511,Z3635⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R (R Z2750 u119 119) u125 125),Z3842⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2989,Z3950⟩⟩,⟨⟨⟨Z318,Z4054,Z318,Z318⟩,Z1274,(R u44 Z2226 44),Z3465⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,Z1455,Z2597,Z3697⟩,⟨(R u48 Z797 48),(R u34 (R u1 Z1669 1) 34),Z2781,Z3882⟩,⟨Z1069,Z1980,Z3071,(R (R Z3969 u79 79) u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
