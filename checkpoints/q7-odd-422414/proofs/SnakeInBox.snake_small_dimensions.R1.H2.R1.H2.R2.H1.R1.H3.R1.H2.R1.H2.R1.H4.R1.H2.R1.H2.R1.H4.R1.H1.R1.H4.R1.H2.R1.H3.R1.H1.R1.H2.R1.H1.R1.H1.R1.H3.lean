import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (lf 123705863954589) (lf 1581121) (lf 127558852591782)) (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637881001) (lf 1679437) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 12886327360) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 1089990970819895442) (lf 139104127525053)) (node (node (lf 102814874558603) (lf 15033172046) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023577) (lf 68725987057749) (lf 3440955))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 811075) (lf 136904835670185)) (node (node (lf 783713206245908618) (lf 10603487262) (lf 783713206245908618) (lf 783713206245908618)) (lf 7315234859) (lf 15906611405) (lf 134156727894226)) (node (node (lf 100615582834835) (lf 12214452278) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001642) (lf 139103322218709) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 102264245534736) (lf 110511187370119) (lf 110511187370119)) (lf 1482915) (lf 127007083520135) (lf 129758144315562)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510375) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 123157785346106) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622741) (lf 66526963769431) (lf 3490077)) (node (node (lf 17044242358287) (lf 15435874405) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311931) (lf 53332287299617) (lf 3408215))) (node (node (node (lf 13624254603) (lf 11678187544) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 15638077641) (lf 925803)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 121510733439179) (lf 3424553)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 133056343859362) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 123705863954577) (lf 1441187618913452080) (lf 66527500755017)) (node (node (lf 17043571204103) (lf 105563585773596) (lf 17043571204103) (lf 17043571204103)) (lf 10994736873683535806474) (lf 6241787981) (lf 132506722107568)) (node (node (lf 17044108140551) (lf 14631157850) (lf 17044108140551) (lf 17044108140551)) (lf 63225610002451) (lf 7852433491) (lf 139104060407996)) (node (node (lf 120407194820747) (lf 16107044942) (lf 120407194820747) (lf 120407194820747)) (lf 101717107875993) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 11953940565911115726914) (lf 1925227)) (node (node (lf 9346855575561) (lf 102265185058846) (lf 9346855575561) (lf 9346855575561)) (lf 7315365933) (lf 5436465227) (lf 2007157)) (node (node (lf 118208171548823) (lf 12214640694) (lf 118208171548823) (lf 118208171548823)) (lf 4094074931) (lf 1540279456911376406) (lf 3211535)) (node (node (lf 103914386137229) (lf 128657491050586) (lf 103914386137229) (lf 103914386137229)) (lf 12685107379) (lf 139103322218653) (lf 3457353))) (node (node (node (lf 900812294115631238) (lf 117657408552976) (lf 900812294115631238) (lf 900812294115631238)) (lf 98967590600866) (lf 1646665) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 132505178579089) (lf 139104933028021)) (node (node (lf 88520954929289) (lf 131953878499386) (lf 88520954929289) (lf 88520954929289)) (lf 16443154581) (lf 66526963769429) (lf 3473695)) (node (node (lf 1288046537603203086) (lf 16912449637) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 35738221912093) (lf 1585320401054597152) (lf 3293529))) (node (node (node (lf 11476885643) (lf 10201096216) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 1663051) (lf 876623)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 102158438020455122562727954) (lf 16712106168)) (node (node (lf 32437539397643) (lf 639043) (lf 32437539397643) (lf 32437539397643)) (lf 100617327796375) (lf 990912328639266970) (lf 3211569)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 893029) (lf 3342691)))) (node (node (node (node (lf 89070240874630) (lf 3252619) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938201) (lf 12953559201) (lf 136905372803303)) (node (node (lf 43432789794823) (lf 119857237147676) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 6241755149) (lf 1666395641519816786)) (node (node (lf 30238650327059) (lf 15704899690) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 6241820693) (lf 3195139)) (node (node (lf 8043618172539944263826) (lf 119861129461846) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614280857) (lf 123709890977997) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 14228750536) (lf 7181459499)) (node (node (lf 114910844559503) (lf 117658348077086) (lf 114910844559503) (lf 114910844559503)) (lf 15906218155) (lf 5302214671) (lf 68727597867093)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 7852204085) (lf 118211594469526) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 138553095848026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399583387) (lf 8265136760400524181660) (lf 3457359))) (node (node (node (lf 1812062219) (lf 128652524994576) (lf 1812062219) (lf 1812062219)) (lf 10847144904496058220550) (lf 7047094345) (lf 139104127639757)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 132506252353681) (lf 1117027414004367540)) (node (node (lf 6789122479188201341064) (lf 12885450816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 66526963769369) (lf 3195173)) (node (node (lf 720663361889681550) (lf 136354877866086) (lf 720663361889681550) (lf 720663361889681550)) (lf 139100906021045) (lf 15101296800) (lf 3490139))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 89464347826477860678582280) (lf 99740291179273090748661770) (lf 7584194665)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 50029859659787) (lf 827459) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558581) (lf 120410617757850) (lf 3309875)) (node (lf 53328528777233) (lf 1581215) (lf 6913024039) (lf 3309929)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 106113677861009) (lf 869298094524989600) (lf 136904835915945)) (node (node (lf 87420906365063) (lf 131951865233436) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 13758980237) (lf 134706483716307)) (node (node (lf 47832447049751) (lf 16912859260) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 14295916693) (lf 3293443)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 121510733455517) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434221) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 114910844559497) (lf 126454441230366) (lf 114910844559497) (lf 114910844559497)) (lf 12684992653) (lf 53331750412365) (lf 112434676557187076642734132)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058227) (lf 118211594469526) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 9298167940976408625308) (lf 3277139))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (lf 127005875364007) (lf 99135754527527676485877768) (lf 139104396091565)) (node (node (lf 5570256915) (lf 14362001443) (lf 5570256915) (lf 5570256915)) (lf 62126769446929) (lf 1728595) (lf 66528305946681)) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396146674501730326) (lf 1558296054712647754) (lf 3326245)) (node (node (lf 35736342749213) (lf 136355146301546) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 1859683) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 133051108442136) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 129207314768011) (lf 7584161841)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607889) (lf 133605092909203) (lf 1711436585126035516)) (node (node (lf 87421711769739) (lf 16643981379) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136281) (lf 68725987057755) (lf 3506487)) (node (lf 53330676293657) (lf 1499311) (lf 128108608413863) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391859) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 35738222010417) (lf 127008761233574)) (node (node (lf 1171471) (lf 11678220316) (lf 1171471) (lf 1171471)) (lf 15637749897) (lf 5436448843) (lf 132506990739632)) (node (node (lf 954862087519248530) (lf 1425475) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 1744981) (lf 139104597410012)) (node (node (lf 120407060603019) (lf 827470) (lf 120407060603019) (lf 120407060603019)) (lf 101717107974297) (lf 68725987057741) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773784) (lf 630857) (lf 1080992019110232232)) (node (node (lf 783713206245908614) (lf 10940039198) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094042157) (lf 14832738445) (lf 134156727894194)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273685835922) (lf 1761367) (lf 3547567)) (node (node (lf 103914386186389) (lf 123159932829786) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272303001626) (lf 123709890928797) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 105562780467216) (lf 92919001391241) (lf 92919001391241)) (lf 1417385) (lf 127008023044231) (lf 129207784521898)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702699) (lf 101553901283135817486237712) (lf 139104664576181)) (node (node (lf 84628054252200188107210760) (lf 12483076154) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 53332287348761) (lf 3359007)) (node (node (lf 1288047087694594070) (lf 15704342629) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860077) (lf 1585320401323098192) (lf 3424599))) (node (node (node (lf 10403045515) (lf 100065759117336) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 14027399305) (lf 925799)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 50029859676187) (lf 133053792796736) (lf 50029859676187) (lf 50029859676187)) (lf 12416639143) (lf 121510733439131) (lf 3244331)) (node (node (lf 35736342749201) (lf 136355683172466) (lf 35736342749201) (lf 35736342749201)) (lf 139100905971869) (lf 133056612294818) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (lf 123708011454623) (lf 1441187618913452064) (lf 66527500754985)) (node (node (lf 43431850270727) (lf 10469531676) (lf 43431850270727) (lf 43431850270727)) (lf 129204361732267) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 30238650343447) (lf 15033811040) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 120409073868947) (lf 16241279054) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 1679561) (lf 7315742795)) (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (lf 7315234829) (lf 5436465223) (lf 68727597867123)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 7852171315) (lf 1540278906820018198) (lf 3244303)) (node (node (lf 121506572181645) (lf 131956025983066) (lf 121506572181645) (lf 121506572181645)) (lf 12685107371) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 123154966773776) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 5436416071) (lf 139104396091627)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 11745452175) (lf 132506252353737) (lf 136905641074869)) (node (node (lf 101715631349911) (lf 133053390143546) (lf 101715631349911) (lf 101715631349911)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3490079)) (node (node (lf 10805829787) (lf 128658296356966) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 13624369291) (lf 10201186328) (lf 13624369291) (lf 13624369291)) (lf 3288670217) (lf 50033081294923) (lf 843855)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 120410953392339) (lf 16712007864)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 12282290327) (lf 120960977617050) (lf 3244337)) (node (lf 35736342732825) (lf 1581243) (lf 958565) (lf 3178857)))) (node (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 12953526433) (lf 132506789404873)) (node (node (lf 9961593089371192508422) (lf 123155772080156) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 129204361715851) (lf 14027432139) (lf 1666395641519816754)) (node (node (lf 47830836371475) (lf 16107552880) (lf 47830836371475) (lf 47830836371475)) (lf 133603213615283) (lf 7852433429) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 123159664394326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115288604825) (lf 139103322218715) (lf 3506497))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 1630279) (lf 7181262891)) (node (node (lf 114908697043081) (lf 119857371365406) (lf 114908697043081) (lf 114908697043081)) (lf 12685025453) (lf 5302181903) (lf 68727597867061)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 14430126230) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 15033213024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824107) (lf 9298167940976811344028) (lf 3490127))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (lf 127005338443943) (lf 5436416009) (lf 139104127639725)) (node (node (lf 3422740499) (lf 12886237248) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 1080987069898653896) (lf 1135041812513849524)) (node (node (lf 720660063086346376) (lf 12885540928) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437233557518980268054) (lf 66526426767385) (lf 3227941)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 123709823778976) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 11879653543) (lf 129207314784459) (lf 7584194641)) (node (node (lf 15944596496403) (lf 16241680498) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 120410819158163) (lf 1711436585663037532)) (node (node (lf 50031738740763) (lf 15435874371) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 1810525) (lf 3359031)) (node (lf 53330676293661) (lf 1532087) (lf 6912794663) (lf 3342697)))) (node (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (lf 123705863905425) (lf 581699) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 133051376877596) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 14832771277) (lf 134706483716275)) (node (node (lf 47832446984199) (lf 102266795671606) (lf 47832446984199) (lf 47832446984199)) (lf 133603213598867) (lf 16443482325) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7084382990303170461848) (lf 139103053766861) (lf 3195205))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 129207851638955)) (node (node (lf 114910844690577) (lf 128653464518686) (lf 114910844690577) (lf 114910844690577)) (lf 15906349229) (lf 53331750412361) (lf 139104933028083)) (node (node (lf 7896026205551422750854) (lf 12482887738) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 53332287348821) (lf 3522841)) (node (node (lf 1302559) (lf 133055940280416) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 1843297) (lf 3293523))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 127005338427527) (lf 14027399367) (lf 132507057627309)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 11216124826914660876304) (lf 63227757764691) (lf 1693419988130267224)) (node (node (lf 828750302635262088) (lf 12885729344) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396146124410372118) (lf 1558296054712647706) (lf 3162407)) (node (node (lf 53328528793629) (lf 138554169589866) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 128657491853515) (lf 7583965233)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 53332555816989) (lf 3522871)) (node (lf 53330676293649) (lf 1499295) (lf 127008828350631) (lf 3285391))))) (node (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (lf 106113677910169) (lf 35738222010401) (lf 1908841)) (node (node (lf 17043571204107) (lf 100066027552796) (lf 17043571204107) (lf 17043571204107)) (lf 8560118009301034123400) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 1425486) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 5973385299) (lf 139104597409980)) (node (node (lf 120409073885339) (lf 15435874382) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 53332555702301) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 696393) (lf 1117020816129196200)) (node (node (lf 783713206178758790) (lf 11678236702) (lf 783713206178758790) (lf 783713206178758790)) (lf 3288702989) (lf 15906480269) (lf 134156727763122)) (node (node (lf 87421443301511) (lf 119858981978166) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 1540279456911474758) (lf 3383707)) (node (node (lf 103914654638229) (lf 14630559834) (lf 103914654638229) (lf 103914654638229)) (lf 1414163272302936090) (lf 139103322218701) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 9664225296) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 117661167575174) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 1425443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 132506252353741) (lf 134706483601589)) (node (node (lf 84122774184073) (lf 126456320278586) (lf 84122774184073) (lf 84122774184073)) (lf 12685058197) (lf 66526426882121) (lf 3408159)) (node (node (lf 1288047087694594062) (lf 16107044965) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723570860061) (lf 1585320401323098144) (lf 3490135))) (node (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 15638012041) (lf 925775)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 16712106216)) (node (node (lf 32437539397651) (lf 136352327729216) (lf 32437539397651) (lf 32437539397651)) (lf 12416639127) (lf 121510733373595) (lf 3309867)) (node (node (lf 53328528793617) (lf 138554706460786) (lf 53328528793617) (lf 53328528793617)) (lf 139100905906333) (lf 827491) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (lf 88521223381137) (lf 1441187618913386528) (lf 108807751488355205487820872)) (node (node (lf 43432789811215) (lf 10469621788) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 5436448781) (lf 1990771)) (node (node (lf 47830836387863) (lf 1425509) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3162371)) (node (node (lf 120409073868939) (lf 16643981390) (lf 120409073868939) (lf 120409073868939)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 1745097) (lf 7315742763)) (node (node (lf 82209907429036952849072140) (lf 10603749406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686315) (lf 5436465167) (lf 66528306159701)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 4094107701) (lf 118211661586583) (lf 3457297)) (node (node (lf 121508719730837) (lf 133055537627226) (lf 121508719730837) (lf 121508719730837)) (lf 12685107355) (lf 139103053652125) (lf 3359055))) (node (node (node (lf 1138699) (lf 9664503824) (lf 1138699) (lf 1138699)) (lf 56628540137479) (lf 7047028807) (lf 132507057873101)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 792729753094504590) (lf 123709085524113) (lf 139104664330421)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 66526963769417) (lf 3522847)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 15101296848) (lf 3391835))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 58829979639883) (lf 1648379043383132238)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 828762948696850582) (lf 120960977551514) (lf 3162419)) (node (lf 53328528777241) (lf 1581239) (lf 1892455) (lf 3211625)))) (node (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (lf 123705863938193) (lf 12953460897) (lf 132506789404841)) (node (node (lf 87420906365067) (lf 126454307012636) (lf 87420906365067) (lf 87420906365067)) (lf 129205167022219) (lf 14832738507) (lf 1666395641519685682)) (node (node (lf 30238650327047) (lf 16241770610) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 14832804051) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136902151184553) (lf 123709890977949) (lf 3522881))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 47834058006599) (lf 130307900334283)) (node (node (lf 97317584773261) (lf 123155906297886) (lf 97317584773261) (lf 97317584773261)) (lf 11879686285) (lf 12322785372643846045710) (lf 112434528969722038816768052)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 7852236853) (lf 118211594469526) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 9298167940976811278492) (lf 3211601))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 127005875314855) (lf 7047159881) (lf 130307900154029)) (node (node (lf 5570224147) (lf 639011) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 1008921229187940496) (lf 1135043461982617780)) (node (node (lf 828750302635278484) (lf 117660629778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3260709)) (node (node (lf 18144022470681) (lf 131957099724906) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021037) (lf 15101198496) (lf 3244381))) (node (node (node (lf 9887797121271134789642) (lf 128653061865496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12416524455) (lf 120410282221707) (lf 7584194609)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 133605361377491) (lf 1711436585663037500)) (node (node (lf 85232590957988797898440714) (lf 15704342595) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558553) (lf 53332555817045) (lf 3408183)) (node (lf 35736342700049) (lf 1532079) (lf 128108608643271) (lf 3244397)))) (node (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 123708011454617) (lf 614467) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 136349911810076) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 15906513101) (lf 134706483585203)) (node (node (lf 84023517546404981246148614) (lf 105565330604086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6863008549520194945170) (lf 14832803989) (lf 3350935)) (node (node (lf 88521223397517) (lf 133055269191766) (lf 88521223397517) (lf 88521223397517)) (lf 9150449853405433594024) (lf 121510733389981) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 11678122000) (lf 40133852274697) (lf 40133852274697)) (lf 1384611) (lf 127008023060679) (lf 129758144512202)) (node (node (lf 6493974569610265067656) (lf 131951999451166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 62128917192783) (lf 136905641320661)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 66526426882133) (lf 3244315)) (node (node (lf 18144022454287) (lf 136354475212896) (lf 18144022454287) (lf 18144022454287)) (lf 35738222026797) (lf 53332555800609) (lf 3342675))) (node (node (node (lf 10403029131) (lf 86871619387416) (lf 10403029131) (lf 10403029131)) (lf 6715398561535624495238) (lf 15638012103) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 12416639155) (lf 1558296054712582170) (lf 3227943)) (node (node (lf 18144022437905) (lf 133057014022256) (lf 18144022437905) (lf 18144022437905)) (lf 106115557073053) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 774704907479523466) (lf 138548666662936) (lf 774704907479523466) (lf 774704907479523466)) (lf 15637815465) (lf 119860459298954) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 12215238710) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 981902380739747986) (lf 139104664527037)) (node (node (lf 102814874558611) (lf 14362001486) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 68725718605901) (lf 3359035)) (node (lf 88521357631641) (lf 1433759) (lf 127558852821190) (lf 3309935))))) (node (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 11806208974138999439392) (lf 66528037642343)) (node (node (lf 43431850270731) (lf 102265050841116) (lf 43431850270731) (lf 43431850270731)) (lf 1400875) (lf 7315497035) (lf 132506990543024)) (node (node (lf 17044108140563) (lf 14362722390) (lf 17044108140563) (lf 17044108140563)) (lf 63225878470707) (lf 6241820755) (lf 139104597278908)) (node (node (lf 120407194820755) (lf 15704342606) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 68725987057693) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 696397) (lf 1117024664621220008)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 3825639475) (lf 1540279456911474710) (lf 3178765)) (node (node (lf 121508719763613) (lf 126458467762266) (lf 121508719763613) (lf 121508719763613)) (lf 1414162721943142426) (lf 123709890863261) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 9664315408) (lf 110512261243017) (lf 110512261243017)) (lf 1482925) (lf 126457260597382) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 1425571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 123709085556881) (lf 139104933028053)) (node (node (lf 101715094462613) (lf 128655343566906) (lf 101715094462613) (lf 101715094462613)) (lf 16443220149) (lf 66526426882073) (lf 3440927)) (node (node (lf 1288047087694561294) (lf 16643981413) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311925) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 1044949476249747592) (lf 876647)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 138551351017536) (lf 50029725442067) (lf 50029725442067)) (lf 12282388631) (lf 120960977617098) (lf 3326251)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 860261) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 1441187618644951072) (lf 108807456308923179341512744)) (node (node (lf 43432789794827) (lf 117658213859356) (lf 43432789794827) (lf 43432789794827)) (lf 129204227498123) (lf 7315628109) (lf 64329148424243)) (node (node (lf 47832447000599) (lf 15436464230) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 5973385237) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 16912449614) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136902151184565) (lf 123709890978005) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 1745101) (lf 59930564976683)) (node (node (lf 114908697059465) (lf 10603839518) (lf 114908697059465) (lf 114908697059465)) (lf 12684992683) (lf 5302214727) (lf 66528306159669)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 3825639445) (lf 14430126278) (lf 3522833)) (node (node (lf 6936696433977169445004) (lf 136354072559706) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648939) (lf 9298167940976811344076) (lf 3440975))) (node (node (node (lf 1006739467) (lf 126453501706256) (lf 1006739467) (lf 1006739467)) (lf 10847144912192706764834) (lf 5973352521) (lf 132507057873069)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 132505178546321) (lf 1135043461982863540)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 31339772796951) (lf 53332287234073) (lf 3178789)) (node (node (lf 10671579287) (lf 133056342933606) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 123709823778976) (lf 3440987))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046897705) (lf 50033081278475) (lf 1974385)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 118211795902611) (lf 2072701)) (node (node (lf 32437673615371) (lf 15033172035) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 990912328639266970) (lf 3277107)) (node (lf 35736342732817) (lf 1581231) (lf 7047274535) (lf 3228009)))) (node (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (lf 123708011454621) (lf 106115557171361) (lf 136904835915977)) (node (node (lf 96216999387275) (lf 128653330300956) (lf 96216999387275) (lf 96216999387275)) (lf 6862972516324592599178) (lf 15906480331) (lf 1666395090623021106)) (node (node (lf 47830836371463) (lf 16644423800) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 16443416787) (lf 3285391)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 139103053766869) (lf 3547567))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 368681) (lf 43435608825863) (lf 130307900334251)) (node (node (lf 114909770817677) (lf 10604027934) (lf 114909770817677) (lf 114909770817677)) (lf 15906250925) (lf 1712209) (lf 112434676543674628493180980)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 14430027926) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 128657893703776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 102816351084699) (lf 9298154428528259072156) (lf 3162451))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 127004935774343) (lf 7047028745) (lf 139104396091597)) (node (node (lf 3422773267) (lf 1335374) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 1080978823225868432) (lf 2039929)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396146674501828630) (lf 1794139) (lf 3309861)) (node (node (lf 18144022470673) (lf 133056611369066) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021021) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 86321394720907) (lf 131951596797976) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 129206375243915) (lf 7584161873)) (node (node (lf 10182981059645284720658) (lf 16644333688) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030800529) (lf 120410953375891) (lf 1711436585662906428)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 53332555817037) (lf 3424567)) (node (lf 53328528744465) (lf 1532063) (lf 128108608643239) (lf 3309933)))) (node (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 123708011454609) (lf 680003) (lf 132506789159081)) (node (node (lf 711647915559436422) (lf 138548935098396) (lf 711647915559436422) (lf 711647915559436422)) (lf 3020251149) (lf 14027432077) (lf 133605898215603)) (node (node (lf 87421443301523) (lf 12214362166) (lf 87421443301523) (lf 87421443301523)) (lf 8929061901273753084066) (lf 16443416725) (lf 3449251)) (node (node (lf 103914654638235) (lf 136353804124246) (lf 103914654638235) (lf 103914654638235)) (lf 1531963) (lf 139103053766813) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 100065222246416) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 118210990497927) (lf 129758144512170)) (node (node (lf 7674566190327676371080) (lf 133051511095326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488486540) (lf 53331750412305) (lf 136905641320629)) (node (node (lf 31338296188951) (lf 119859250413626) (lf 31338296188951) (lf 31338296188951)) (lf 12685090997) (lf 53332287348809) (lf 3391773)) (node (node (lf 18144022421519) (lf 138553498501216) (lf 18144022421519) (lf 18144022421519)) (lf 35738222026781) (lf 53332555735073) (lf 3359063))) (node (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (lf 8486322021408760414342) (lf 13490512009) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 63228026216531) (lf 1693419988130136120)) (node (node (lf 17044376608779) (lf 128655746220096) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 1558295504352788506) (lf 3309863)) (node (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 128658297348258) (lf 3490145))) (node (node (node (lf 918828891648401546) (lf 86871887822876) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 128656552321162) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 12483674170) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 1089988771796639890) (lf 139104664395965)) (node (node (lf 120407060603027) (lf 14630469710) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 68725718605853) (lf 3391803)) (node (lf 88521357631633) (lf 864793395251757214) (lf 127558852821158) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24024f4c4f50a5d 0x26124f5c83d05b2 0x244a4f6c6630cca 0x1d0a4f7c90f0cc6) (w 0x27c63c587439062 0x20c43c549f38386 0x26e42a8887693eb 0x5cc0e149f793be)) (q (w 0x1e56391879493f3 0x1d2c20787210f25 0x27f640c881693f7 0x280636e89ff8f1e) (w 0x1f72501c5dd0bf9 0x1724502c8171032 0x79c2e44a078dbe 0x282e3a187d89413))) (q (q (w 0x1df2506c8311025 0x1f5c3ab4a0f9062 0x10a4508c23b0f42 0x283650687729427) (w 0x1d3250ac2770c4d 0x1a6431e474d8e46 0x286608c89f8942f 0xefc44c4a1b83ce)) (q (w 0x229414888a8943b 0x287e09585368523 0x288633086671399 0x212a511c1730389) (w 0x42512c1e703c6 0x1db2513c2310636 0xc343a7876d9042 0xddc1aa4a298476)))) (q (q (q (w 0x28b61e084089457 0x14da517c3430da9 0x42c0e34a3188b6 0xcdc18e4a3383c2) (w 0xabc1588704946b 0x28e6507878a946f 0x79c1e0840b0742 0x25642c989669477)) (q (w 0x192c3404a3d92ae 0x29063258640947f 0x10a43ea88110f39 0x9642ff4a438b16) (w 0x291e35d86a4948b 0x71a524c64b0c79 0x1f6a525c40d13e2 0x1b92526c8271052))) (q (q (w 0xfbc4524a4f8c36 0x84445a4a5187e2 0x2956392882494a7 0x1e4c52bc7e10fbd) (w 0x103452dc5c714b3 0x1ec63ff87b094bb 0x1eca52fc4cb0ba9 0x1c7c3bb47b38fc2)) (q (w 0x1dde50585c68e3f 0x298641388290f19 0x60c0084a63881a 0x20c43e54a6582fe) (w 0x1e12534c7d914cf 0x20a43bf4a6b8e42 0x1f42536c7450eff 0x299449f4a6b94d6))))) (q (q (q (q (w 0x237c0084a65919e 0x29940c2817d0302 0x2996533882491bf 0x42537c8fb0021) (w 0x238c00848d391a6 0x233e467801091c7 0x29c62d285a10861 0x6460c9800b0321)) (q (w 0xd620c9c8310ee5 0x27fc36f4773941a 0x29ce0c9878a941b 0x1de253ac2fd0745) (w 0x1d2c1ac8a778e42 0x1f0e40c87c294f3 0x29f62948a7b8e8e 0x204c3dfc8310f7d))) (q (q (w 0x2a0638f874694ff 0x42541c0e50275 0xddc4cf48cb9196 0x10c2542c9551246) (w 0x15044994a878b36 0x1f62544c9271246 0x20a44134a8b8f7e 0x2a3e1cb815a951b)) (q (w 0x26f23a5c7210e95 0x2a46493895906ee 0x1c8639087df0b8d 0x1d5418787170edd) (w 0x1f7e46d82488e2f 0x92246dc7990851 0x199445748fb91f6 0x19944a94a93917a)))) (q (q (q (w 0x1d6254bc961152b 0x284238ec23b0e3a 0x15aa197c429065e 0x1aec374475981d2) (w 0x2a6652c840c9423 0x1dd254dc0eb0021 0x1aec3514a9d8efe 0x2a862ee863e953f)) (q (w 0x1f323d6c8310f59 0x2a963e08aa39052 0x1b92553c4c50b99 0x18444cb4aa98d76) (w 0x195c3434aab9336 0x94c30a8600955b 0x243c3088912955f 0x2ace1b786e89563))) (q (q (w 0xd1428e81ad0205 0x2ade53e81c6956b 0x2ae645c866b115d 0x2aee45786691175) (w 0x2af61e083bf113d 0x2afe44183cd1231 0x2b0644b83cd13b5 0x42561c9fb038d)) (q (w 0x19ac4cb4ac5918e 0x235c0084ac792fa 0x13be277853291af 0x2b2613982770d11) (w 0x1a1c34184610c49 0x22e40b088949597 0x19042f14acd928a 0x150448b4acf80d6)))))) (q (q (q (q (q (w 0x184c2334ad1920e 0xabc15d864095a7 0x201640c880495ab 0x20c44004ad78f02) (w 0x2b6e349878b15b3 0xe7256ec6450d05 0xbea56fc243048e 0x29842054ae184f2)) (q (w 0x2b9653086f695c7 0x1dd2573c4eb0861 0x2bae4018ae99052 0x119a52aca551001) (w 0x64c4124aed8502 0x2bc651c83a295df 0x1d3c579c8210e19 0x1b7257ac23b0006))) (q (q (w 0x1ab436f4af78c0a 0x2be62a886de8d5b 0x200a57dc6ab1181 0x200434948039052) (w 0xddc4af48018e4a 0x2bec4614afd93b2 0x1c3c386800295f7 0x1c3e35586948e1b)) (q (w 0x2bfe1ba837710f5 0x2402580ca390749 0x1e1a581c8fd06ee 0x191437c47238e46) (w 0x2be61bc8af88f0f 0x20922f0c2330bc1 0x2c1e1d18b05941e 0x2c26034806b0c85)))) (q (q (q (w 0x1352583cb070ded 0x2c2e341868708c2 0x18fa586c377081d 0xee43834b0f8c96) (w 0x2a741aa4b118d52 0x2c4e3258702953b 0x1a5a58ac3771155 0x165c5434b17860e)) (q (w 0x2c665398356950f 0x1c1a58dc1230a61 0xd1c3814b1d8d52 0xc1c1d14b1f8e12) (w 0x2c8e30986809643 0x1eda592c51b0e11 0x2c9e3cc87b79042 0x244a594c6ab131d))) (q (q (w 0xde44b249eb93d6 0x2cb61fe89009657 0x15b2597c4f50ae1 0x16442184b318b22) (w 0x2cd62c885669667 0x1b7259bc3c51111 0xdc29847738ee6 0x3942994b398066)) (q (w 0x1aac37289649677 0x12542b54b3d8d52 0x2d0623085cc967f 0x1a04343827d0c49) (w 0x2d1615983e69687 0x124c5a3c45b0861 0x1f325a4c5cd0a6e 0x14542184ae995d2))))) (q (q (q (q (w 0x1bac1a186d29697 0x163c5994b4d8dca 0x2d3e2a386de9667 0x17425a8c4eb0a65) (w 0xcdc1cd4b53839a 0x1ba4140862296ab 0x61c56246238dca 0x217e42f801096af)) (q (w 0x1c9639288250df1 0x10a40018af30f31 0x1bfc1a386d48f33 0x14cc28a85d095e7) (w 0x8f611e801096b3 0x17425adc4cb0861 0x21825aec5d50936 0x17125afc8fd06ea))) (q (q (w 0x10bc2da4a999532 0x13d429945b38b66 0x2d8628d86a08b6b 0x1c1a5b1c4f10ad6) (w 0x18843724b658b26 0x1b9414086e88c43 0x1c5e38b823a96cf 0x17121d5c3ab0e09)) (q (w 0x2dae0e18b699416 0x70a59fcb3f0ae1 0xc5c3534b6d821a 0x2dc6414874496df) (w 0x78c1d18a6d0389 0x2ba41ab4b738782 0x2ba626f83070ab6 0x11be235846f0f31)))) (q (q (q (w 0x2dd6230845b0c01 0xe925bbc5dd0d41 0xaec3814b7994da 0x159c035847e96f7) (w 0x2a040e34b7d8ad6 0xf342054b7f86ae 0x2836506840a9703 0x17342e8821509ad)) (q (w 0x19725c1c42f085a 0x1c943e54b858942 0x14b429047258ab2 0x2e2617a8682970f) (w 0x17225c5c6110d11 0x1f325c6c5291516 0x15744fc87cd96e2 0x18143444b7182e6))) (q (q (w 0x2e463708b8f859e 0x2d6a5c9c381081e 0x58c2ae4b5b898a 0xadc5c24b9588da) (w 0x17225c2c6890d02 0x2e660e28b979416 0x70a5cdc08d097e 0x13ac23e4b9d82c2)) (q (w 0x75c42d4b9f8862 0x940254ba19066 0x1572025c0c70186 0x29a42e24ba38af2) (w 0x1f844034ba58ab6 0x1eaa5d3c7d10d22 0xc238871b0f12 0x2eae328863c9753))))))) (q (q (q (q (q (q (w 0x1af4124864f0c4d 0x74c2054bad8d8a 0xd5c53b87c4975f 0x2a06540835694ef) (w 0x29ec0e34bb18386 0x2e40a84bb38a4e 0x2e5e5cb81c28173 0x29f608c8a7d0385)) (q (w 0x9545dac6150bfd 0x2ee625d85c8976f 0x15fc1dc81b71105 0x220a5ddc6f30dea) (w 0x15ec48c8bbd87ae 0x1e8c2144bbf8af2 0x2f060aa88608f47 0x92432f82571769))) (q (q (w 0x17f401b85fe976b 0x1b045da8243175a 0x10bc2ee86a10d8a 0x2f1609688609787) (w 0x102c5e3ca610df1 0x24025e4c3c103f2 0x12dc2e34bcb94a2 0x1b925e7c7d9179b)) (q (w 0xf0447f4bd18cfa 0x29441fb890117a7 0xfac47f4bd5914a 0x1f163f087c497af) (w 0x17525ecc295144d 0x19ac4824bdb8436 0x2c14b4bdd921e 0x2c1437c4bdf863a)))) (q (q (q (w 0x111c2974be18746 0x2f961fb88a497c7 0x14ca3bdc7970ef5 0x1b725f3c52f006a) (w 0xf044804be986de 0x2fb61e283a297d7 0x197c1248bb70639 0x2ede2ee82b117b2)) (q (w 0x9725f7c35b11f9 0x17745d685ff06d2 0xd9c1258bee97e3 0x90c32f86150bfe) (w 0x209c414877517e2 0x190c030806b1776 0x4140738011176e 0x2f0c21786450a66))) (q (q (w 0x147c36286a9118e 0x246435382fd0a36 0x2f742ee86a10d82 0x2ede22285fc904f) (w 0x2eb62ee8243175a 0x2eda5f7c77b06b5 0x2eb432f82490c2a 0x2f0c2178909104e)) (q (w 0x1a8436086c5118e 0x2a6a413cbdd0bba 0x209c5b1856700d6 0x2f0c35086a70a36) (w 0x209e4638bdd0bba 0x71254dcbe717c5 0x27ba5d6c5c71416 0x2ede41384310c9a))))) (q (q (q (q (w 0x2f0e24e84a10b99 0x2f645ef4be38862 0x17f42ff803704aa 0xcf412486d50c32) (w 0x177435086a70c86 0x125c3288655176e 0x209e46388270862 0x1c925dbc1190385)) (q (w 0x1f5c406472588d2 0x1ade21486b70f42 0x1f745efc7c30a4d 0x2fce1ae86e897e3) (w 0x18642ff82750dd5 0x2fde14b864297eb 0x17fa1aec35d0d45 0x11125fcc61904aa))) (q (q (w 0x24125fdc47d000a 0x10a25fec9130cca 0xdc222479d8f3a 0x30062fe8bff8bfe) (w 0x3002601c2430c4e 0x28543014c058c0a 0x18443724a158bfa 0x2fde23e8bf6980f)) (q (w 0x14222825d0c05 0x924188831317ee 0x1a8c2ee8c010c2a 0x10c427884ed0a2e) (w 0x231c5fe864f0c9a 0x209e5ee85dd104e 0x184421885170dc9 0xde410e886097ef)))) (q (q (q (w 0x2f52604c8fd1606 0xe841d38c0b82e6 0x303e35d8702981b 0x2fa608cb811201) (w 0x2afc4804c13807e 0x305e1fb88fe982b 0x1bda59ac4731669 0x5cc2ae4c198d52)) (q (w 0x1e863d084289837 0x1a84353833d0da9 0xe040f5840a983b 0x308650286da983f) (w 0x1c142b986a90b86 0x13243434c238e12 0x7840fc8bca984b 0x14cc0918860984f))) (q (q (w 0x2ef447f4c298aa2 0x10a25dec17302c6 0xfcc47e4b27964e 0xbe441e4c2b91fe) (w 0x30b60f381e51202 0xa1c1d98c0d11fd 0x2acc2054c0d85fa 0x30be3f087d09567)) (q (w 0x23fa618c18d0ae1 0x27d43e54be597ca 0x27d608c83568f97 0x2f92619c66b121d) (w 0x14825f2c16302d6 0x165c3814c358202 0x18f4036847c986f 0xe045e24c398c7e)))))) (q (q (q (q (q (w 0x1c0a5e2c9011606 0x246261dc6c10b42 0x15cc2bc8c3d8e06 0x310608c88fc987f) (w 0xb3c621c6050d05 0xa5c5f38c02988b 0x15ac07583b70022 0x146c35e806d08fa)) (q (w 0x300e35386a1085e 0xebe1d782af052d 0xfb40468b731201 0xc7447f883d114a) (w 0x3ac1db84d10396 0x15ac2e685d102ba 0x1b4463890508fa 0x146c601891905fa))) (q (q (w 0xcf4463842f0d82 0x1732601c6a10d4e 0x10c4623c4950926 0x2a842ee863d1806) (w 0x23fa601c82717ba 0x2d8c0ae83b7074e 0x1b6a1dbc2fd050e 0x245c6008ad10c0a)) (q (w 0x20643c083b69893 0x445f38c49102e 0x1aa44638b6301d6 0x11f435086bd0d4e) (w 0xede485842f00da 0x1f4437b8c0b1745 0x1e1441887e1104a 0xecc60688ff0efa)))) (q (q (q (w 0xedc550477d8af2 0x2f7441385dd0c7a 0x1df448c43b79806 0x11cc24a89090e12) (w 0x300c48583b70862 0xebc23486a10d52 0x1774353863d00da 0x231c4138bdd1542)) (q (w 0xede3088680875f 0x177a3bec08d0389 0x8c419045df8466 0x976116825c8643) (w 0xa5a2f1c2330bc5 0x8b412f4297845e 0xc8e118832284bf 0xc7218fc231063d))) (q (q (w 0x8c451a431d8462 0x205e20089ea8fa3 0xa22418c51b15e5 0x179c3064289844e) (w 0x183e2f3860e8c1b 0x1ae2238c41d08e1 0x17ac35a46b98bd6 0xc3e114830e8d6b)) (q (w 0xc2a186c2290619 0x17a4324430b8452 0x13a620f84e88c93 0x139a272c41f09c9) (w 0x89412844e7883e 0x93e112824e84a3 0x176a21dc41b0875 0x48c27745db8456))))) (q (q (q (q (w 0x231e1148a2889df 0x2ea24f5c5a31705 0x8cc5674a29883a 0x11be20e846e946b) (w 0xa567c0091769 0x1c6c00147198e32 0x1c4638880028e37 0xa389c7130005)) (q (w 0x1d3c11d40038e2a 0x1d3e3a8823a8e2b 0x8ea3a8c7530475 0x1d5c11d47538eaa) (w 0x9c63b082708477 0x10a23aac79b0851 0x1ea422c44298f3e 0x19b63fe866c88b3))) (q (q (w 0x9c239fc8290e7d 0x1ffc39642719032 0x11663ff84588e5b 0x1d0239cc7e10e71) (w 0x1e5c39747418fc2 0x1cee3cb873a8e5f 0x1e923abc8210fc9 0x20843ad47619042)) (q (w 0x1c4641187108eb7 0x1d523a7c8230e9d 0x20443ae47559046 0x1e5e40887ee8ebb) (w 0x1d42389c8110e25 0x20443ce47519022 0xe3fd80028f37 0x10a23a9c7fb0ea5)))) (q (q (q (w 0x1f5c3dd44298ff6 0x1e7e3eb87c88f3b 0x1e8238cc7d70e31 0x1e243b347a18fae) (w 0x1c6e3c4871a8ecf 0x42116c22d0021 0x8cc00842418482 0x8be11780108467)) (q (w 0x42118c2310021 0x228c008423f847e 0x1e9647380108f13 0x423d4c8f30021) (w 0x220400847bb91de 0x1f5e47b80108f93 0x423f0c8eb0021 0x2412440119076))) (q (q (w 0x3600682488013 0x176a007c00f0491 0x28d2124c5e50842 0x7945cd45db80d2) (w 0x151429e87a08fcb 0x10c4278847c8a7b 0xebc5508c4700da 0x2f7441385dd0c7a)) (q (w 0x8c422184fc8fdf 0x1dfc1d147fb81de 0x90c31286888ffb 0x2fb2312c65d056e) (w 0xd843e847ff82d6 0x206633389109023 0x208600680090461 0x1a8a411c3bf0815)))))))) (q (q (q (q (q (q (q (w 0x1a1a414c4fd01de 0x195c5a1483b8942 0x18243058a129103 0x182e1fd88a48c13) (w 0x43c45283fb11f9 0x712451c527021a 0x1c643b848e78f9a 0x23be1e083a291d7)) (q (w 0x23ce36f8a7f0a4d 0xefc47bc1610745 0x1ff63fe8744946b 0x2d82579c163176d) (w 0x145c3534b618a2a 0xfb447e4b838d46 0x2ea633489049737 0x1fbc5dac6691221))) (q (q (w 0x1a2415b865c8fdf 0x1fbc4824bed8d02 0x2ea65d489108fdf 0x71c08b81130e35) (w 0x302e1e5871c9807 0x5ac37c8a650ab9 0x301a606c3c50afe 0x15fc5ca4c4b8d7a)) (q (w 0x31365e3840c972b 0x1fa2602c5d91809 0xfcc5e94c4f8e36 0x103c4ff86e097a7) (w 0x1a04167860518a3 0x245624c538d0e 0x1a9262ac00d001e 0x316617e8c5789b2)))) (q (q (q (w 0x2184441816316d9 0x316e0e9821d042e 0x313262ec6111709 0x1a043448645059e) (w 0x151c5ef4c4d8c22 0xfb46204bdf8e8e 0x61447f4c4194a2 0x2e0420588830782)) (q (w 0x220c0bd88a498bf 0xe0462f81eb03be 0x318e35486a098c3 0x1bda29cc4430a71) (w 0x138c2374c65951a 0x102a633c55b0aba 0x29942ad4c698f2a 0x31b65728b8098d7))) (q (q (w 0x1bcc2ec86451871 0x299c40288250d22 0x1d12637c55b0f9e 0x23fc0e183c518ca) (w 0x319652883eb03ae 0x2f1455f81ef18d9 0x14cc0828c651202 0x244463784df120e)) (q (w 0x24244418be50cd2 0x319648289190d56 0x20f2479c10f11e5 0x31962b984d118ca) (w 0xf345ea8c5b1201 0x299c3a688250dee 0x2f9426f855b0fa6 0x1a042fa8c3898db))))) (q (q (q (q (w 0x244454686f30c8a 0x22940e186690e8a 0x14cc4828105039a 0x2f9463689070a5e) (w 0x319448485d503a6 0x245c3558bdd17fa 0x168448c85150ae6 0x10c42c785a31106)) (q (w 0x156a5eec7ef122a 0x24045f28b810f96 0x30e440c4c658826 0x1784487858f17a2) (w 0x10c428d87ef180e 0x17540e98c649033 0x2e02632c4df06de 0x73448088a513e6))) (q (q (w 0x4140e98be50826 0x319448385330baa 0x2454374836f1032 0x242428a85730fde) (w 0x220c2d089190b1e 0x10c428d8bfd0b46 0x1f342ad481997ba 0x5ac63586f697bb)) (q (w 0x27c42054be5878a 0x31ae219852a98cb 0x42c636c3071761 0x218447e8c0911fe) (w 0x87452883ed07d6 0x298c37b4c6f83a6 0x298e355857f079a 0x190c638c2b10cbd)))) (q (q (q (w 0x2f141c08bc098e7 0x17425e0c90106de 0x4345ef4c759032 0x82c45284df18b6) (w 0x29da5efc21d10c2 0xde44794a77860e 0x30e433e8c0091e7 0x31de3d087f098b7)) (q (w 0x151c08681dd1765 0x1a4460286da98f3 0x31ee5898918980b 0x23cc5068bd311f9) (w 0x2ed25e9c3810d56 0x31fe3818c7d8c96 0x320e5e98c819232 0x11ba642c64b1871))) (q (q (w 0x12bc29581170226 0x1d1c55187c30abe 0x2340b181c50e8a 0x84441e88a51106) (w 0x1514430821b040e 0x74c462890d0a8e 0x157c2578524990f 0x1d143a38aa30f86)) (q (w 0x220c0468163038a 0x81c108883d114a 0x322664381d30436 0x204c2058b110dbd) (w 0x228c3e387bf0f2a 0x21841c08bd31232 0x2f7c4808c871912 0x228e48281d309be)))))) (q (q (q (q (q (w 0xa542348a411231 0x2b1425a83ff1702 0x13bc219812d178a 0x2444297853317ce) (w 0x1d0c3d8878b0cd2 0x2340b181c50e92 0x84448088a51106 0xa560e9821d040e)) (q (w 0x290632487a10fed 0x1bcc2358b118552 0x2a345ca855d0dee 0x2340e287451546) (w 0x220c45281630afe 0x240c48682170416 0x11ac63b4b9583a6 0x1ec436e84b50c1e))) (q (q (w 0xb543a3874913fa 0x22940468ac3038e 0x10cc08285ed16a6 0x243429785331536) (w 0x19bc21885031206 0x134441e84b7120a 0xe045e9c8190b9a 0x19bc3558b951202)) (q (w 0x136414a886103a6 0x173425b84d1107a 0x241428188a3120e 0x10c43f789151032) (w 0x22940b18c6e972b 0x2f7e10b820b1106 0x1c1c5a981a50441 0x14cc5e986a90a42)))) (q (q (q (w 0x2f7c480838103a6 0x134441e829510c2 0x228c48385cd096e 0x245440c89050a06) (w 0x24640d2c4310fde 0x71a5cac4d9172a 0x1d0c4528bd3811a 0x4140a1873716a6)) (q (w 0x134441e89050a66 0xf42a98c778b9a 0xa544308381172a 0x240425b81d309b2) (w 0x1734268883d17be 0x10c428188a3120e 0x1fbc48a8819120a 0x15fc63d8910972b))) (q (q (w 0x1d14551855b0cd2 0x145c0468163038a 0x84414a88a51106 0x12dc48281d3040e) (w 0xa562e684d1107a 0x1d3c63dc7ed0c1d 0xb4416a83c7190f 0x204c207840b0dba)) (q (w 0x313c1244c898f16 0x1a44084810702e2 0x1d0c56c81c7038a 0x23433586691912) (w 0x2b92084c6ab0702 0x220c55f8b810afe 0x1aac08488a50402 0x2314481890d0dde))))) (q (q (q (q (w 0x31fa084c38103a6 0x42448c81a50a2e 0x2e5414a88610cde 0x134441e8bdf1202) (w 0x140c45189070b9a 0x245440c89050862 0x42c47e41098fde 0x23fc3a681c707e6)) (q (w 0x2f541e0881f011a 0xe043558a0d0dbe 0x154c63b85171902 0x21841c08109007a) (w 0x2f7c4808b95052a 0x241c2e684d1107a 0x10c428189051146 0x74c3f789151032))) (q (q (w 0xf648b8bfd18ea 0x14cc5f380e51589 0x159c2b5806b0213 0x12214ac4eb034b) (w 0x3ac1b6815704aa 0x63c003812101be 0x302443083f30422 0x74c62f8c6106de)) (q (w 0x1240ab436d8396 0xdbc00381210486 0x8841ff818f07ce 0x67c1d6851f0816) (w 0x1c2438183b9068e 0x243c1b689190c96 0x7143a1878b0cd6 0x10c40e588a5011a)))) (q (q (q (w 0x20f42e881d3120a 0x57440c85cd09a2 0x5740358c6f1202 0x24542b3856b16fa) (w 0x48640c85d10fde 0x22941b6c08d18f1 0xeb610e820b10c2 0x228e43085471905)) (q (w 0x9242c4853d0fcd 0x27f434886f7180a 0x1d143a38803151a 0x30aa572c6ab0a46) (w 0x1df40e381610232 0x234481890d15ca 0x19ac334890f120a 0xeb448081d3079a))) (q (q (w 0x84444187ef122a 0x20f44828207114a 0x228c4828c8109a2 0x136428b83ad1202) (w 0x1fbc48a84310242 0x20f42e881d3120a 0x48640c85cd09a2 0x2ff40908295120d)) (q (w 0x242448b88190862 0x1e2c5c9403d807a 0x4863a3874313fa 0x14c458d812b1589) (w 0x228e2bf8be4875b 0x244a0c4c18916ad 0x8444304ae58cca 0x2e040e38883021a))))))) (q (q (q (q (q (q (w 0x240440487950e9a 0x17641b784130d22 0x184462d86a90dd6 0x137c335890f180e) (w 0x245463a81d3120e 0x20f4482808d0fde 0x17344848bfd09a2 0x2eea58dc03d1032)) (q (w 0x1fc3418a8d0c8a 0x5f416787450486 0xffc1cd82210016 0x4e44808ac3038e) (w 0x104c08283650296 0x1bac2998be706de 0x1aa428b851f0d96 0x19ac4878c070c22))) (q (q (w 0x74c452808d1636 0x134441e890518ea 0x20642e6890917fa 0x1ffa1b2c03d0862) (w 0x102c183878b141e 0x240447f88fd16be 0xfdc1fd8bd51106 0x6ec10082070416)) (q (w 0x1fbc48a836503a6 0x31521b2c90918ea 0x1c0c3838653067e 0x2c6e3638b670dd2) (w 0x206458d83651231 0xd965d48431007a 0x1df25abc15d0ad5 0x24044528c5f13e2)))) (q (q (q (w 0xdbc209815d0396 0x184428b86eb0ad6 0x20f4335890f180e 0x2c6c48c8bfd09a2) (w 0xf42e68c7503a6 0x2414218881906ca 0x1c0a0e5c905176a 0x184460043658d8e)) (q (w 0x2c6e26c85328827 0x2d7e0b1857f0ab5 0x2e4e35486ab1879 0x24025cacb5d0395) (w 0x1a1c167841514c6 0x2464332891303a6 0x169c538849b1106 0x242448281cb0942))) (q (q (w 0x1c225ddc7ef122a 0x13145724bdf868e 0xdb44304be58396 0xdb610a8211107a) (w 0x1732602c3470da1 0x245c4828bbb17ca 0x2e9c2ac4b95972a 0x1b6c3028680974f)) (q (w 0x15645ddc7cf13fa 0x1c0c602870897cb 0x30ae24a863c980b 0x2efc1f282970c7d) (w 0x30fc38488830d32 0x2f925dfc5730af6 0x30ca5f2c4690926 0x2efc5f24c3d8bba))))) (q (q (q (q (w 0x30f461c863d08ee 0x2ea441383af09b2 0x24544848905122e 0x2c4c6158c389753) (w 0x19a44888827187a 0x24644828ba90d52 0x2c9c2734ba9922a 0x2ea65d48bfc89cf)) (q (w 0x2c4c30a86c318a9 0x12541468b430d02 0x30e431e863f0926 0xbdc26a428d904e) (w 0x2efe30a86830d02 0xf9462a866b121e 0x1c2444186cd085e 0x15cc2bd8c3f180a))) (q (q (w 0x242c4828c7d0d1a 0x313e25585c297cb 0x2a8c3e187db0a4a 0x2a2c2924c5b8f9e) (w 0x156425484af0b86 0x2ff45f28c5b98b6 0x2414485890709be 0xf945df8c5497cb)) (q (w 0x1c245dfc6cd085e 0x24443258b13180a 0x244c3358669121e 0x15cc2bd88830cca) (w 0x2ff634689051216 0x2f02630c26f0c1d 0x1c1462a86e1068a 0xbdc17c82f10c0a)))) (q (q (q (w 0x1a1c340883d0d52 0x170c25b84bf1776 0x1f3c55189fd0fb6 0x23f2637c6651226) (w 0xeac1fd88ff060e 0x1aa43828bbd114a 0x1f6456c86910d2e 0x18f432085c30bb2)) (q (w 0x15642ad84690952 0x315263ac6691222 0xacc5e08b899712 0x3014384851f0d9a) (w 0x192c34189171626 0x147417c8bc098ef 0x31dc24d843109aa 0x1b7c30286830d02))) (q (q (w 0x31de32589170db6 0x41447e8bc506ad 0x229429983fb14a2 0x1aa43478705177a) (w 0x1f743bd89fd18ee 0x192c48b868d0fc6 0x4a44304bc589b2 0x229448081f90a66)) (q (w 0x1a1c41e8c2d05f2 0x170c2e284b7097e 0xe9c1d588fe98ff 0x1aa43478641050e) (w 0x27f42ae8c7708d2 0x1f8c3ee8bc50e46 0x31bc63a84d918fe 0x244c33489110c96)))))) (q (q (q (q (q (w 0x242c5f28bfd0cca 0x245c3468919120a 0x2f1626f8c5a8757 0x242448583ab1751) (w 0x2f0420589008757 0x1c2428f83b907c2 0x15cc48b8c3f180a 0x1b725d4c57b1106)) (q (w 0x2f044fe82610c1e 0xf841f2878f18aa 0x1c245d4851f0d9a 0x192c5898c051726) (w 0x199433489131222 0x1d5444187ed0cd6 0x15cc2bb85bd0af6 0x15345688903121a))) (q (q (w 0x16f648b868d0a92 0x10c25d4c1290a65 0x1c245f2c5ab0b5a 0x220c48083e117fb) (w 0x1c1261fc1db03ce 0x103c1dc8bc10692 0xbc462a8901081a 0x20f416782f705f2)) (q (w 0x171c25b84bf0d0e 0x1a0405886829783 0x57431e81d10bea 0x2c62ac855b08d2) (w 0x17645c985ad1871 0x1f3c40286970d2a 0xc1c441883d0162 0x240447f81f303f6)))) (q (q (q (w 0xfec52883f711fa 0x4a45d4853709b2 0x192c4848c3f114a 0x2ef45fe88828163) (w 0x12c40e24b9382c6 0x192c5c9855d177b 0x199448986691222 0x1f6453387e30e9a)) (q (w 0x31de2ec869698df 0x23fc23483070c7a 0xfec1fb855911fa 0x31bc4528ba909b2) (w 0x192c3ec8a6715b2 0x199448986691222 0x2e4c5d488a498ff 0x299c2ac855d09b2))) (q (q (w 0x2f042e3878b0952 0x244432580b118fe 0x1994334890f1226 0x242448285bd0cd6) (w 0x245c2a8886115a2 0x18f423485588163 0x16f61d785dd09b2 0xa5c34382b30e11)) (q (w 0x18f423b8493092a 0x209c61c828d0c7e 0x243c48989110bba 0x241433586650cd2) (w 0x1b042768c34851b 0x2c414689149727 0x2c648c890b0756 0xbdc1d5c2f118a9))))) (q (q (q (q (w 0x30d662089009783 0x14dc29780e90a01 0x2fa2641c43d1903 0x240434184190c0a) (w 0x19225f4c1e7185a 0x322637986f70552 0x319e0e2801918cd 0x17f2645c7f50c91)) (q (w 0x323e21e8c8d8c26 0x2c4641c42d1905 0x324656885570b76 0x1c1417d82470da1) (w 0x2ec13981a7041e 0x1a0c34086010b62 0x10b421e8613180a 0x74c2e38c7f0856))) (q (q (w 0x1a342ab85bb1922 0x2184335890f15a2 0x246432589170aa2 0x157205dc6691222) (w 0x220c452816311ce 0x184c058820d0406 0x12b425f8681107a 0x2ec25b85c10952)) (q (w 0x155c2dd89190c96 0x19ac48786651226 0x154443086691222 0xc1c5eb40bb922e) (w 0x4b40f388fd1202 0x13645d48533114a 0x12d20d3c6910d26 0x14bc4528433037a)))) (q (q (q (w 0x2e8c2ac84d91752 0x9243f387a108d6 0x1ecc481890d034e 0x69e4128ad9185e) (w 0x69a0dec6450de6 0x176434941a78d56 0x23fc47e8c39060e 0xfac1f684c915b2)) (q (w 0x240441e86871026 0x79c0f28c2d17d2 0x80e1dc86ab17aa 0x155c0de81a70dee) (w 0x80a0d3c6ab1222 0x20b437986f70c8a 0x1aac4888557034e 0x6f626c855a834f))) (q (q (w 0x2c0c36e8c45081d 0x24041e088ff07e6 0x5cc63389f88407 0x23fc1f5820288d7) (w 0x23144868bd508d6 0x2ef45d1446b8d56 0x1bdc322846a8f67 0x299c54689fd0de6)) (q (w 0x1f6c3ee87950e9a 0x69c2e387e30fb2 0x69e355866b0cd2 0x71c235c1050a65) (w 0x2294644882f0e9a 0x9245d384d91752 0x1e6c3d087f50fce 0x170425484ad0972))))))))) (q (q (q (q (q (q (q (q (w 0x19ac3348903121a 0x7f41028c148b83 0x220c1078202840b 0x81445287b302c6) (w 0x27f437986f70c8a 0x1e543a68a67151a 0x1f8c3ec87db0fba 0x17040d381d30b8e)) (q (w 0x244c05d86ef0d56 0x2b442a4854d0cca 0x2ee48b855110c2 0xcc0d3c12d04b9) (w 0x10f45ba853504e6 0x1a0c3408c2d18fe 0x229433489110c96 0x816335890f1752))) (q (q (w 0x8143098c3f18fd 0x24443258ba9114a 0x1364335890f0cd2 0x192c3ec8a6718ea) (w 0x244405d86651226 0x243a102c9190cd2 0x14ca29ac66b1906 0x2c463788a5039a)) (q (w 0x309c48c85570a6a 0x31d426c820510c2 0x1a342dd87d914ce 0x244c48c864b0176) (w 0x81633489110cca 0x74c34086130161 0x16ec2e185c5096e 0x155c48c82050c96)))) (q (q (q (w 0x19ac48786651226 0x2f1448386691222 0x1d5463d40b18176 0x1b6c36f84dd04de) (w 0x20ac53389fd0ab2 0x13742ac4205904a 0x19143fa8bbb0f36 0x12e410286f31912)) (q (w 0x19ac25b84a90976 0x3222102c6ab0cd2 0x1fcc3fc860f0846 0xaa4137832d0e3a) (w 0x1bcc37b86db0dbe 0x1f6c3ee8a8d13fa 0x1aac10284238b86 0x2314481890d0162))) (q (q (w 0x19ac3328913122e 0x2efa058c0bb0cd2 0x30143818709085a 0x19a448789110c96) (w 0x15ec48c88830cd6 0x244c05885730af2 0x2c62dd868d0cca 0x14da05dc43d0bf9)) (q (w 0x17746474205887a 0x209c3d9cc330b83 0x239e3348911122a 0x2e9e22e845b0d01) (w 0x19ac14685c1121d 0x244457285571232 0x2c448a8ad10cd2 0x1a1c23086829753))))) (q (q (q (q (w 0x28bc1a481569777 0x315401483130d46 0xab430a8603052e 0x1a1c34084430256) (w 0x10bc24984f9158a 0x18f461c83af08ee 0x243c55085dd0b82 0x239c5d486ef0cd6)) (q (w 0x2b442ab86691222 0x154443080b1122a 0x103a5d4cae5122e 0x110c50f4bbd859e) (w 0x2f5e17c8688977f 0x20f40178029017d 0x110c25f81d30c06 0x1f6c56285c30b8a))) (q (q (w 0x2a8c23b84990926 0x243c2ee85bd0c7a 0x13b427c84310cd6 0x24545d488e7075e) (w 0x1ecc33289130162 0x2c43328913122a 0x177460e4477976a 0x209c2168c330b7b)) (q (w 0x244c05889150c96 0x241c62d84d90cca 0x1ece5da8ba908ee 0xebc2158c3d1871) (w 0x316c26c89150aae 0x11dc48387b3176a 0x244a23bcba90162 0x15e448c866518fa)))) (q (q (q (w 0x239e2ee863c8f67 0x1a0c1398b750519 0x315461986150d02 0x244c38483e507c6) (w 0x15cc2ab87b30cca 0x15e448c857b1106 0x2c623b80b1122a 0x2442146c4ed0d41)) (q (w 0x1b0414644778b82 0x1ece21e8600851b 0x1a043418bc109a9 0x1814602842d085e) (w 0x1c0c35483470db6 0x8ea5d4c9170e12 0x103c19283c906fe 0xbdc4808c55081a))) (q (q (w 0x231448682cf05f2 0x14a406a84e88793 0x7cc5e54bc18a4a 0x5ec0e84be983b6) (w 0x280a60ac1bf114a 0x2f5261ec8270c26 0x10144808419185a 0x74c0418c14880b)) (q (w 0x5ec2b64c15820a 0x18545d38a02988b 0x1b042398c550862 0x2a8447382af068e) (w 0x316e32587090e06 0x319e0c184790ad9 0x110460e84fb158a 0x17744138c3d085a)))))) (q (q (q (q (q (w 0x31be334891118b6 0x12ac25d8b271781 0x10c427883ae964f 0x13ec2208ac498eb) (w 0x10b43098c1d1406 0x239c036847318ea 0x161c4418c6f1542 0x15cc2ee8c5b1232)) (q (w 0xf2263dc6691222 0x16fc343883d05e2 0x17221e4c4b7097e 0x1f542c683c917d2) (w 0x240c486879b0f42 0x181415986828793 0xec13f845918aa 0x14a4082815302aa))) (q (q (w 0x74c6138861086a 0x15aa01dc4bb0b92 0x172461f88a502f6 0xf242c284891106) (w 0x1e543df8a570076 0x207c409881b103a 0xd1c28f842d0a2e 0x1c243818c051752)) (q (w 0x16ec48b89190c96 0x242456889070ae6 0x1b6c63086de8077 0x103c1a7830a8793) (w 0xb3c17c89010782 0x2fac18544598652 0xc2e194834f1882 0xc2c61a8c5f0ad5)))) (q (q (q (w 0x149429484d909c2 0xc2e2b984ab0b7e 0x79c1838b9b1201 0x5ec0c288a511fe) (w 0x1a442e484d90ad6 0x1a4c37a830b0b1b 0x1efc56c8a8d14ae 0x204c40a881d0f2a)) (q (w 0x1dc412483c9103e 0x1d543d087ed0fce 0x19bc2b98903121a 0x161c44186ab0b06) (w 0x15ba185c6690c8a 0x23fc62481850c6a 0x1bd462089010782 0x1f6c3ee8a8d13fa))) (q (q (w 0x30d240dc645120e 0x15ac0bd88a503ce 0x2b44483881b0b92 0x241c292852909b2) (w 0xdbc202481b95a2 0x172436f83b903a6 0x2a343ee88130dea 0x206c3e087c30f7e)) (q (w 0xc2c22484bb086a 0x2b4448385730c8a 0x220c48b89150d56 0x242463d803b0b0e) (w 0x19ac48786691222 0x1164349430b8162 0x204c3ca8ad9081a 0x1b6c1248901103e))))) (q (q (q (q (w 0x13843f3877105f2 0x1e8441e8605059e 0x1a0434385250a52 0x12ac25d84bf0b7e) (w 0x19a4481890d096e 0x12d2202c6ab0b06 0x1a4a22cc529182a 0x207456c8a570b1a)) (q (w 0x1f9c1e482491026 0x24343aa87a10fda 0x1aac334866f1206 0x3104101458d9106) (w 0x80e48b86ab120e 0xb3c101840d1869 0x27f436d86050d06 0x17243f187dd0f2a))) (q (q (w 0x245c3558ad1120e 0x135408080b88407 0x4fc340868310c2 0x1b6c36f860506de) (w 0x116421887af13fa 0x74c2b3846908e6 0x14a426c81050406 0x163422484350a4a)) (q (w 0x241c2b985bb080a 0x2454355858315a2 0xec2c38883122e 0x19a4488890918f6) (w 0xc2c058866b121e 0x1d543f683c88173 0xab41fb8296827f 0x11e434885d90c7e)))) (q (q (q (w 0x5ec2b5856d09b2 0x12dc2e48c2d114a 0x1b6c30286810d06 0x1efc40187dd1026) (w 0xc2c05c87c10f86 0xec2c386ab1106 0x15cc48b8c7b122a 0x2444335890f15a2)) (q (w 0xee05889090cd2 0x24643258c5b1809 0x244401d85030b02 0x2424335890f0cd2) (w 0x17f201dc5730162 0x2b9205cc6910bb2 0x36c272403b8076 0x2b6406dc6930d22))) (q (q (w 0x1edc355813f1026 0x17041d7420391b6 0x1f9c124430b89ea 0x422101c7a10406) (w 0x4262b3856b08f2 0x101632684730c79 0x13ac34884310bb2 0x204c56c810909b2)) (q (w 0x110c59c860088b3 0x15ac23c817f158a 0x1324342458d8ace 0xa5c3f282ad107a) (w 0x5740bd8185114a 0x11cc320856d00d2 0x163427584310c9a 0x112422c86db0c0a))))))) (q (q (q (q (q (q (w 0x160c35588830406 0x15cc481890d0b0e 0x244418589150a46 0x243c33289130cd2) (w 0x3012101c9090cd6 0x80a22cc64b052a 0xc2c22c89190b02 0x19a448789131222)) (q (w 0x242448b866b0cca 0x80e01d85730162 0x15b427b81831589 0x13d40d245bf8ace) (w 0x2b1421e8a1e834b 0x1dc623984790862 0x13dc3b88bbf0b7d 0x243c4888109052a))) (q (q (w 0x161c441866b0cd2 0x154443085731212 0x244c22c89108b7f 0x24643b8c6650cd2) (w 0xec2b9868d0b7e 0x245c10180b11212 0x15cc01d81a5122a 0x322201dc0b11212)) (q (w 0x4fc3fa8815151a 0x1fd2101c6ab0f36 0x16fe64483c90f2e 0x1f043df8a8d1026) (w 0x12e410184db0a4a 0x19a433584ab0976 0x19ac35584230d56 0x18541d542038cd2)))) (q (q (q (w 0x12fc51f8687107a 0x207452b85c3096e 0x2c4c5d48c050d9a 0x244410189190c96) (w 0x24343358669121e 0x16ec48b88c51206 0x1994483868d1226 0xf6c5c444238076)) (q (w 0xee41598a991202 0x21c38d44db859e 0x1cc27080ad0116 0x9bc3f9871d0172) (w 0x1b4436f83c9064a 0x136c61187050d52 0x7c43978ad913fa 0x20f43f187d90fba))) (q (q (w 0xb3c25b84cf0b86 0x2e9c5dd8883147e 0x2a1c2cf84490c26 0x244448c864b0b2e) (w 0x19ac3348203121e 0x245c4628903121a 0x244c48380b11212 0x108c346803b0cca)) (q (w 0x4fc53f8b2680e7 0x21e25c84bb0cd6 0xcb4137871d0fe5 0x1b6c36f83c90552) (w 0x2a3440986f30dee 0x136429287c10f7e 0x19ac04385030b7a 0xa5a043c4bb0956))))) (q (q (q (q (w 0x1a1c03683b305e2 0x2f52045caa111ce 0x31bc37c888303b6 0x246401d808b0c8a) (w 0x243c334891118b6 0x171405889090cd6 0x1f043e18a8d0fba 0x1aa435886a3164e)) (q (w 0x12e425f883d010e 0x2314481890d096e 0x24642ee8907122e 0x244c334891118b6) (w 0x1cc48a803b0cca 0x2c4484866b121e 0x9bc2248c86810f 0x1b7c62482a9065a))) (q (q (w 0x243437986f70db6 0x22e4878917118a 0x184c473847318e9 0x318a05cca03187a) (w 0x27f4292808b09b2 0x1f6c3ee87bf151a 0x21c48c85c30fb2 0x10cc2ee890718b6)) (q (w 0x243c33489110172 0x244c03989150cd6 0x2c4484803b0cca 0x19405f883c810f) (w 0x2b1425f81d300be 0x116c22085c30b8a 0x1f0c41387dd08be 0x158429288e70c86)))) (q (q (q (w 0x10cc2ee84d909f6 0xebc3258ba680bf 0x21c5b0805f0b7a 0x243c48885dd0172) (w 0x244c483866b0cd2 0x1cc48a803b0cca 0x2c0a02fc0b11212 0x1a245eb8c2d0c16)) (q (w 0x27f42df40738c0a 0x1aac3ed87dd151a 0x1b6c03986de810f 0x1914616868680e7) (w 0x2a3437b86f317aa 0x21c2e28073102a 0x12ec25c84bf107a 0x1ce3558913096e))) (q (q (w 0x924644842701b5 0x1d443ce87570fea 0x9bc196823b0e2a 0x1bcc36d86df0552) (w 0x2b6454689fd0dee 0x170c3ec87db0fba 0x231448686ab00e6 0x244418589150a46)) (q (w 0x244c335890f0cd2 0xcc12e40739212 0x9cc518836b010f 0x10f43098601147e) (w 0x1dc43258a871776 0x244418580731232 0x245c3358669121e 0x16e2039c9131212)))))) (q (q (q (q (q (w 0x14ba045cb2f0306 0x1994039413f887a 0x17e058805f0076 0xeba039cc690fc5) (w 0x2c1a101c5bd085a 0x220c47f83c5060e 0x15c40ae8183031a 0x2b14096847911fa)) (q (w 0x2184614853317ce 0x36a137c6ab0aa2 0x1edc1248c8914aa 0x1e8446d87e70fee) (w 0x133c0f2883c8617 0x4a423385c7114a 0x974403804714ae 0x14dc3008691025a))) (q (q (w 0x10f430985d9143e 0x120425c8431191e 0x9bc26c84eb0616 0x1534481890d0c52) (w 0x218448485490a82 0x17b4355866f0aa2 0x11e6198915176a 0x11e4215842d0115)) (q (w 0x2b145da84f5075e 0x13d40d28c2917ce 0xec2dd86ef008e 0x17c058890915a2) (w 0x9cc0d3403b922e 0x2eec50f85370c02 0x1164543843d0c26 0xabc14b40478c96)))) (q (q (q (w 0x22e2b587090762 0x22c5438ba70759 0x13ac2b08c048117 0x18f431f84790116) (w 0x2ed432580470bc2 0x17c2a8886115a2 0x24640588909122e 0x10f461940478076)) (q (w 0x13d40d2852f150e 0x2b4401d8919008e 0xee02f80b11212 0x2b92023c183165d) (w 0x10c142403b8076 0x5ec04c81d080bf 0x2184441883d024a 0x74c61381f303f6))) (q (q (w 0x22e5288901114a 0x2c6301845d0bfd 0x30e20d2cbf10b89 0x69e2ee88e7092a) (w 0x14ba137c4430a6d 0x1ddc0e14285974e 0xa1632582848617 0xcb661c86990e09)) (q (w 0xeb62b680ed09fd 0x10bc2c88473166a 0xec65ad85cc875f 0xf45728423885a) (w 0x1032213c03b1216 0xfec48088a503b2 0x30242ea445987da 0x1f9c38c811b06ae))))) (q (q (q (q (w 0xe8c270824900ae 0xc1c34a86930742 0x1a24167845911fa 0x243c489861316b6) (w 0x1c8c56c866b0cca 0x20bc41287950ef6 0x165444183c50dee 0x241c46289030ae6)) (q (w 0xec48589170d56 0xec4485411b885a 0x109a240c42d0076 0x242c1d7803d0236) (w 0x18a448c89150076 0xec5ca890a8237 0x8041b688a4884f 0x242426f85d106db))) (q (q (w 0x245c01d890b120e 0x246435588a31106 0x245c483890909be 0x13865ad85d489b7) (w 0x136c2d186651226 0x137c451888306da 0xec485811b1212 0x246448a86ab120e)) (q (w 0x2a9c485411b922e 0x120401e44db8076 0x136e01d890b09b6 0x2ed22dfc2170ba1) (w 0x1fba08dc8ff0236 0xec485860b8846 0x298422c472f95ca 0x97432282cf0df2)))) (q (q (q (w 0x2e9c22086891592 0x177405c86130162 0x10b45ad8c33078a 0x220c2b98bb50fde) (w 0x242c08d872f0b2a 0x2b9447f89190076 0xdb61b685d488b3 0x241c48b820309b2)) (q (w 0x30cc3f7842d16b6 0x10ac305872f8b6e 0x242c3f7842d08b2 0x46e5da811b0076) (w 0x116623e800b09f9 0x2b92305c5730ba1 0xebc213411b8236 0x2ed401d890b0396))) (q (q (w 0xfac6048c10884f 0x1e542ea81d307e6 0x1a0432286f3105e 0x220c61984cb0c26) (w 0x242c24085730b2a 0x245c48a86ab0076 0x1dc608d8919084e 0x137c240836d0b6d)) (q (w 0x245448387711212 0x242c265842b122e 0xdb6213842d0076 0x2c42208ac904b9) (w 0xfcc61985dd0172 0xec48587ef0996 0x2e61b6811b176a 0x10b4215872f0b99)))))))) (q (q (q (q (q (q (q (w 0x242c1b687ef0996 0x2b945da80b90076 0x220c55f8c1e8173 0x2d4156807c8237) (w 0x1a1c31e85db033a 0x19342b684a70c82 0xf203ec4c508e6 0x2b942e8807d0846)) (q (w 0x72a01ec03b1216 0x1f62e684cb098a 0x175201ec03d1769 0x2d6c29b84670292) (w 0x243c4898613087a 0x46c335866510c2 0x2afc37b882f0f2a 0x163c2c888190b2a))) (q (q (w 0x242c05c803d0ae6 0x245435589010076 0x320201ec9171232 0x2b9208dc42d08b6) (w 0x14d45ca414989b6 0xf401d890b0172 0x67652f8ae4807b 0x19ac3348477121d)) (q (w 0x10ac3098bec86db 0x109e0828b1a8847 0x2e401e836d0fdd 0xf6572803b1216) (w 0x72c5ca859100f9 0x21a1b6c03b1216 0x180429b83ed1592 0x19ac4878613087a)))) (q (q (q (w 0xf405c836d0996 0xf6572803b1216 0x2e63a28aa316bd 0x29c401d819d1215) (w 0xec485803d0ba2 0xdb632b8c04833b 0x15b203ec07d15c9 0x13fc00580ed08fe)) (q (w 0x184c2f0447796fa 0x11fe3258a3f1872 0x172c334891115ca 0x52453885a50b26) (w 0xec485803d033a 0x129e3098a3e8903 0x19ac334890f1222 0x5242e586651226))) (q (q (w 0x242c24087ef033a 0x220a01dc03d0076 0x1a042c38635188a 0x30cc3088c4d1802) (w 0x2f2c01d85230782 0x11cc5fb403d914a 0x1c820a4c56b0ada 0xe8c44187850b0e)) (q (w 0xc1c0a4815d02f6 0x243c5ea83fb11fa 0x229401e84b70cd6 0x10b45a6403d8076) (w 0xec240c61b033b 0x305c48a8919007a 0xf6572890b114a 0x22c0c4819d0291))))) (q (q (q (q (w 0xec335890f0c22 0x242c01e8ae5114a 0x1be41678adc807b 0x1f6c3ca8a8d081a) (w 0x313425b85c70fc6 0x29444808bd50293 0x2b9401d8c330c22 0x220c2cc8b4c833b)) (q (w 0x1844528890103e6 0x16742cc843089b7 0xec26d8c3289ff 0x24642b9819d09b7) (w 0x1cbe30b8b4c8a6b 0x18f432184a118e1 0xf429a8ae48ee3 0x13ac5a6403d9216))) (q (q (w 0x52229ac6110b1a 0x184429a88830b0e 0x1d8c14445359232 0x14d4619458d8ea2) (w 0x2464528890117aa 0x4cc13745358076 0x14d629a8ae48267 0x11e45cf845d1699)) (q (w 0x15b414a853708e6 0x21840c481290212 0x14d44528c270116 0x18440a4408b8076) (w 0x15cc0ce89188213 0x242c01e89070116 0x52426d8ae48293 0x242c01e89070116)))) (q (q (q (w 0x22e13c86ea807b 0x1a0c36482b318aa 0x192c58986110e12 0x30cc01d8ae50293) (w 0x12dc1678a5c8313 0x2b943258a3f1776 0xfdc0f988ff077e 0x229452886171202)) (q (w 0x186c51f419d8076 0xa5625b84bd1226 0x167c441819d1865 0xf40c48573150e) (w 0x1be201ec9091216 0x9720cec5c7149a 0x136e2ff85fd006e 0x1aa4559453597ea))) (q (q (w 0xf601e8bb48f2f 0x184460385171699 0x1bac1b184da8f3b 0x13521b1c5ff17ea) (w 0x1a0c34082790756 0x1b2c2b386350757 0x1bac3ce842d085e 0x18441b18c07169a)) (q (w 0x19ac332890f1226 0x186c21847af8076 0x1ebe3d789088fe7 0x9ba05dc6170175) (w 0x2d5c5db47f5826e 0x146c5a6481589b2 0x206e3088c071033 0x2d2c54d48278076)))))) (q (q (q (q (q (w 0x209e4138c32918b 0x1bda47fc64d0d01 0x2b923cbc3c10f2e 0x159a3d7c7af104e) (w 0x2b5438443ad875a 0x194421848278ca6 0x1eba48bc709121b 0xbbc48041898312)) (q (w 0xb3c13c840f18aa 0x2b94526c36f1776 0x1b9437586c90df6 0x30cc01d8a870c2e) (w 0x76c2e387e30f2a 0x2a1c2cf82951106 0xec3d781890ae6 0xf601e890b1212))) (q (q (w 0x15aa0c4c3c10815 0xf04206429582fe 0xf601e8bb48f5f 0x1c1a441c4731755) (w 0x11845a64a5d87a2 0x1f401e4a61885a 0x72c3978c32954f 0x2424553858f0b22)) (q (w 0x1f22c8c03b007a 0x242401e85910b26 0xe643278c54807b 0x2d3437586cb0756) (w 0x244c3088c070902 0x1f63358665121e 0x244c21786111699 0x19ac332807d121e)))) (q (q (q (w 0x150c430803b00fb 0xf448c8579178a 0x1a222c8c90b122a 0x20b413c8a57179a) (w 0x191432786f318aa 0x1aa4365842f0756 0x301c6138b4d0dd6 0x244c4308c830c22)) (q (w 0x19ac332807d121e 0x164448389191216 0x155c48589190af2 0x1b4a01ec03b007a) (w 0xf94384407d868e 0x2932397c6530b23 0x24040fd85c714b2 0x315426782ef107a))) (q (q (w 0x9e425b849b0756 0x1a042b986eb0d92 0x5243088c070d06 0x2b9401d890b0c96) (w 0x22c341403d807a 0x28fa045c64b0c3a 0x1b2462a41498c0a 0xf601e8c328757)) (q (w 0x10bc5a686111865 0xec01e84810396 0x10b421781ca907b 0x20f641e8ae48397) (w 0x242633586651561 0x2d6c51f490b8076 0x20f44858ae51233 0x1c8201ec03d0396))))) (q (q (q (q (w 0xf45da41cb896e 0x1c865ad88fe807b 0x1a9a41ecae30ded 0x17741b148ff89f6) (w 0x242e5438c0e86c7 0x422345c2f10d15 0x42c0e14a4d8782 0x128424b8566954f)) (q (w 0x2ace24d84309563 0x2a6a55fc5730df1 0xd8c4884ac589b2 0x19ac3348909121e) (w 0x2f201dc03b007a 0xdbc375403d80f2 0x242632c870486c7 0x2ea414c8290d41))) (q (q (w 0x1934218490f8bba 0x2b4615882969223 0x1da256ec2631425 0x10c23b4c2db0e9e) (w 0xcac35c4ae38a2e 0x10c2572c6910d2e 0x194c3824b038d8e 0x2c9e1788686960f)) (q (w 0xd9654383650861 0x10ea59ac4ff0ad9 0x8629385250042 0x2ce621886511809) (w 0x103a5c4ca871625 0x1bda5cac6e10cf2 0x28142e24b9b8d56 0x2eae21685b09753)))) (q (q (q (w 0x2ed616982d70e39 0x231a5e2c119038d 0x203435a4327864e 0x17d437248c78f42) (w 0xcd428688c69797 0x14ca19ac6f90de6 0x18b41d04bd589f2 0x18925f4c3c10df2)) (q (w 0xce418e4625892e 0x18963128b4297d7 0x2d2a5f6c64b1775 0x13ec14a4bf1892a) (w 0x2fde61085c8852b 0xdb2604c7c5100d 0xe64375436d885e 0x29d43524c118c32))) (q (q (w 0x305e26f8526982b 0x283260fc4df0a49 0x137c5d94c218d56 0x29ac1d24c23821a) (w 0x30a62b0852e984f 0x2ce2616c68d0901 0xec4824b3994e2 0x30ce36486e88077)) (q (w 0x2dfa61ac10b16e1 0x1b0c3834c3d8216 0x310624c807e987f 0x2852622c16b0ab5) (w 0x3a41164a158bba 0x27447e4c498066 0x24b43348920813b 0x1234287832e989b))))))) (q (q (q (q (w 0x66c0cc8269054a 0x316e0bb88ca865f 0x218a62fc3811265 0x296c3d74c618252) (w 0x15446304c638af2 0x31862dd89331512 0x1be2637c5dd0c85 0x5e462d4c71878a)) (q (w 0x2f1e5e387ae98b7 0x31d60b6816f0e35 0x31ee1be83c70815 0xf1c20583310ded) (w 0x169c2d184308663 0xeec1bd840a98fb 0x2ab62648aac86f7 0x31fe007800d1195))) (q (q (w 0x1802644c5a10e11 0x2463f4c91858a 0x324e335892098ff 0x190264ac3fd11f9) (w 0x15e42e14c97893a 0x326e64a88a69933 0x54264ec62d0de9 0x3b42b34c9f867e)) (q (w 0xf8c3834ca18ada 0x24741f888a69947 0x2ade0868ab6994b 0x3082653c2530bfd) (w 0xb9c47e4ca98782 0xf741ec8c7e9957 0x6d406f81b8995b 0xa0c232804a81bf)))) (q (q (w 0xadc384404b818e 0x9dc12f4caf8566 0x239c2ee8c7284bf 0x232c51388fe98e7) (w 0xc4c35f86a291ff 0x32c61598686944f 0x32ce1c6839318fd 0x21fa65ac1630389)) (q (w 0x2a1c2b54cb783e2 0x206640c86e49973 0x1a4a59dcb3b0ad5 0x2bac1ac4cbb860e) (w 0x1bac354836f0d22 0xb845654cbd8dca 0xcbf8486 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,846849518089030855946956030024),(29,174),(30,53199119357155448965939336),(35,8966104026352293486731),(37,70427603630808318149271692),(47,70124486732194071539032209),(57,1589806406616678432),(62,1135041812513849533),(67,819750800968704151),(69,1139547611097555113),(78,819742553087795254),(88,127008761258150),(92,10588994098295986184221),(93,1121523315976626377),(109,916177787583101432530488442964),(111,8117414157133615882380),(132,5050916748228279694518374927663136),(141,1089990971021205705),(144,710650428004830577800832614425),(153,127008022716551),(159,127008023134409),(164,1139543212648169577),(196,11806479192865622130720),(200,981886983952629915),(201,3383607),(206,37782916796576829731733536),(210,29319845722928921511723030),(211,8966180598543021744346),(222,1558361475721682970),(229,1932159145617358880),(257,76171477315286115515252910),(258,127008023060630),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,99515601338502),(292,194620672491619),(295,1324114369164148775),(296,1324114368224616454),(302,819750800968704134),(303,1049465169229701254),(311,127008022642823),(312,127243279689435022388150280),(322,9335137998014275797193),(324,1342130966025822218),(326,1139544311555875029),(328,1058439931279917086),(330,1094495670428213395),(331,837765199746654346),(389,29319845686869884500394006),(390,11289920813158069854226),(391,11289920815357093109778),(398,837769598330101906),(399,1089973376620331187),(400,1089973376486105234),(401,1089973376620322962),(403,282280554205729115229634494482),(406,626471110829865676385589756092),(407,212523165492200682788326650029407069528578917757329434),(408,114859759342597481028821024),(410,517249969341432039186687935647780430217282),(430,1099011914909294775),(433,16712007737),(434,9335174027361318961352),(438,9335169527061703000269),(445,11806208973589042167833),(469,9335174032306101125288),(470,8929215044004330766538),(471,8929282601297611768013),(472,132506252443860),(475,1121528814205984976),(484,931039717331005828323848421448),(514,1085496717980950733),(521,9187564043226314358984),(529,9298244509318174605513),(531,14429085719),(532,14794739153262386675778),(541,12027736546106405347334),(556,8043744303020015976651),(565,14430126103),(567,2028466290842674116885172300431366),(568,12175328513094859710474),(571,73148646153823890047664332),(575,626470808782878213465190269129),(576,1135044011537342665),(595,9335137998015349522633),(621,8560329705972183711912),(624,132506252378272),(626,12470404365078758055954),(627,2312442308819152052944432278290450),(628,12470512453668838203410),(631,118211795427475),(639,121510733349021),(666,9187523510829667762350),(668,1040449725516660871),(670,122408203798455938494070850),(710,262473513392650549699564290058),(712,1139540462862180509),(729,1135030266232520860),(730,133605361377430),(734,76171477315286115515269330),(735,123709823656093),(736,8966203116541158547657),(749,1090000867430719627),(751,15705358563),(752,16242229475),(753,16242262243),(772,20106703344301110340738612848971055138),(773,15100805213),(774,13282196226605860044872),(775,13282160193960348811304),(784,136905573867689),(785,1121530463741853896),(786,623996742093032377856596467912),(804,13429734148749316948012),(822,1819515829223211086),(837,8892393620597372199057),(854,13872496542212319518776),(858,13724918087124272185396),(859,2515308503280075497729613917339700),(860,13724936103172250435636),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,3449143),(912,8892389116998885998797),(913,3547451),(914,61357597517900201402712124),(918,3481873),(919,1139539913106366621),(924,3514649),(925,3547417),(927,3416349),(928,3514653),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14647165183078376472610),(937,14794739135668052885538),(938,14499591248083033849922),(939,3187043),(940,990912324880752787),(941,3186983),(942,3252519),(944,3187015),(947,3350827),(948,277328793864097631546246447120),(950,3186995),(952,9298240006267967611082),(953,36574286156372784414244886),(955,1292586425543950368),(957,3547447),(958,10551893412126692425745),(959,3416379),(963,1711498158918041660),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,2028448957264014187361744988487686),(973,14647165200672710262850),(974,9298280542513911357651),(975,3318105),(976,14942313105852063088706),(977,15052993570294320398402),(978,1035908187906162790),(980,1089951383434608754),(982,3383631),(983,11806479192865622065184),(984,3481935),(985,1044962121573015718),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(996,702641815480746012),(997,2842945),(998,2842911),(1000,837771247731761298),(1003,1116972981198831736),(1007,963869287847886934),(1008,1053922586415644778),(1010,3579064710499651502097),(1015,133605763907758),(1017,1121528814004502732),(1018,127008022913159),(1021,69823509818040105039192202),(1022,1292566082363998234),(1023,11585118278274758623261),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1032,837771247530205330),(1034,708168201471382084932696539167),(1035,1080959577744744497),(1036,1135044011537268957),(1037,9298280542513911357661),(1040,810746350761476242),(1041,11806208973589243494429),(1043,1139539913106604205),(1044,9003105606939157643476),(1048,136355885326525),(1053,1085489020191482032),(1054,37783211921949166198521888),(1071,684627416971264024),(1088,76473708761179823231574216),(1089,1139539913509396685),(1105,4612208486017445355549),(1122,1035949424760160456),(1123,2434178864865468816033824912195636),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1131,80273610948686),(1133,14315123807345938333762),(1135,707150362641645626),(1137,1008886590141939808),(1139,1094504467595583690),(1141,11326598117525976858630),(1143,11585118263981107462170),(1145,36574286084332234618626073),(1147,11584825526706189361181),(1149,1135006073687965820),(1151,601707171482019217629267410998),(1156,1139544862318100653),(1157,9335174031210750632136),(1158,1139541013624946888),(1159,9187573052624927908041),(1160,1085497818096500936),(1163,9335110968169972957372),(1164,9335137998015416770772),(1268,133605361377478),(1269,131956496572573),(1270,1884273),(1271,16108011694),(1272,2629919),(1273,1445673074652561430),(1274,11437373169657520209951),(1275,9150666047626010296409),(1276,10551947470165694996502),(1277,1292568830941724704),(1278,3449209),(1279,3088705),(1280,1445722008624889912),(1281,1094503917638443206),(1282,3088737),(1283,36574286124865180886564896),(1284,12986944725439260139551),(1285,2892063),(1286,36574286084320138514333728),(1287,3383611),(1288,139104933011640),(1289,2028448957264014187371642338213922),(1290,74962367014719950362837190),(1291,9039999100585275711690),(1292,86441553801713007995387935),(1293,708131022280062442320593084447),(1294,8855139778499468304443),(1295,118210788794503),(1296,16108011627),(1297,10551947470165694996494),(1298,1008885485730537503),(1299,1121529913046163637),(1300,262466865186225991416331452422),(1301,11437526296992653131814),(1302,11806479192865622130736),(1303,1135043461982617785),(1304,118211527385238),(1305,10551974489564368805902),(1306,11584848044704326213661),(1307,139104596893867),(1308,2629947),(1309,309514328670813196232205615135),(1310,8154325639884241059904),(1311,1139543212648366288),(1312,2271899778577775247328590166507564),(1313,2028478672963555933725056765018140),(1314,1044962122311065775),(1315,1139547611231568050),(1316,1139543212648317130),(1317,19647258394216945615552526),(1318,5050916748228279694518374927654944),(1319,136905574195401),(1320,1581086),(1321,5940563246797531381790),(1322,3121523),(1323,3514721),(1324,2892097),(1325,1445708812874547232),(1326,1139544860908806325),(1327,132506252288160),(1328,1135044011537080521),(1329,309521584070549411513952895005),(1330,3121499),(1331,3383643),(1332,2892123),(1333,2842939),(1334,2580767),(1335,1134987379708313724),(1336,139103322218696),(1337,2629943),(1338,1414228693312036890),(1339,12654984380961251581974),(1340,1292563883072208918),(1341,2810143),(1342,26599578080272879938953242),(1343,3088727),(1344,1292563883072307222),(1345,7896026205551691227270),(1346,9150548936445525671993),(1347,139103053766856),(1348,9150593984536427307062),(1349,2892119),(1350,3416445),(1351,9187347831406638301320),(1352,9150593972441799458873),(1353,16107421726),(1354,12885827648),(1355,16107700288),(1356,29319845722916825407553568),(1357,126458267320520),(1358,1418664672638681126),(1359,1139547611231699122),(1360,1094504467595583658),(1361,3416411),(1362,2842967),(1363,10551785325735635533849),(1364,139104933011688),(1365,9187528005075795230806),(1366,1139543210634641553),(1367,1085494517078286505),(1368,130306826453197),(1369,121510263660744),(1370,121508719665298),(1371,26599578080260235488075790),(1372,15436333086),(1373,15704768542),(1374,1134992872366907451),(1375,1711489362825150524),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,126458267238483),(1379,15436791894),(1380,132505111175335),(1381,9150670557827942449320),(1382,8486340030308973068315),(1383,623993417178057513059625566343),(1384,1067455377946534026),(1385,8892371089404626256008),(1386,129206173802669),(1387,3039547),(1388,3383667),(1389,1445719259778662450),(1390,16617053857906804222948496783695994914),(1391,1116998273120780461),(1392,7084382987553988771984),(1393,134704336044232),(1394,921139219441970303187357958226),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1399,3121463),(1400,1445688469694595098),(1401,86441553801710807428620317),(1402,2028404384168011861222355525255174),(1403,1693481561117065272),(1404,13872496542762679066649),(1405,9298275992726473170974),(1406,9150639008432972570679),(1407,1116976274834137143),(1408,1445688469694529562),(1409,1139547611365736648),(1410,3121467),(1411,1139544861915447469),(1412,129207784136843),(1413,8892393616199057277072),(1414,11806461178466844147744),(1415,1139543212648317098),(1416,2271899778577775247328590166507581),(1417,1139544862318485724),(1418,7084261359569871495198),(1419,13651108582383788974135),(1420,1445686270402904086),(1421,14429634643),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,1139545411738575036),(1427,1085497266528428177),(1428,1134973634403524686),(1429,9150449786876590481433),(1430,12886204480),(1431,1094495120404332698),(1432,1013430326440575130),(1433,123709890977992),(1434,986399382491603098),(1435,7084252354570109820987),(1436,76473708765686172778922184),(1437,990912328974876819),(1438,8560154010057016500288),(1439,120410617782426),(1440,128108205932745),(1441,9150670557827942711496),(1442,7084401006900703273116),(1443,116562259968199),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044011537268948),(1447,13872496542762007986201),(1448,120410953392278),(1449,123709823377559),(1450,7084382990303103352984),(1451,120960977616923),(1452,1013428127953846422),(1453,132506252378321),(1454,15101173920),(1455,12765709898993713274909),(1456,133605831188693),(1457,1094498968963555482),(1458,1139544861244612796),(1459,16712106153),(1460,1292586425544015904),(1461,29319845722898681519357974),(1462,10551929440923711389721),(1463,1094498968359362743),(1464,27808651491856696322809878),(1465,309504657042854804172140847118),(1466,127007620407462),(1467,1099011915513651410),(1468,1292566082363932698),(1469,1139544860908822701),(1470,1053963273782313164),(1471,16926990841650492131688462),(1472,11806479192865420607517),(1473,133605831123122),(1474,9298244509318241820880),(1475,73752592532275843088703636),(1476,9335151512113035043016),(1477,1121528813870252208),(1478,29319698144468883111936022),(1479,132505110650929),(1480,113647919311233919278841905),(1481,76473524199155247959220377),(1482,931027628072796158036596424736),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,14020088512500852293692),(1486,10551803340134145040406),(1487,7933050323380293140618),(1488,5756068777307792465944),(1489,12765709902292852490266),(1490,29319845736440270149648410),(1491,132506990485703),(1492,1697910392007360544),(1493,8265136760399987286172),(1494,29319845686869884500393998),(1495,1441240395807162424),(1496,16926990841650492131721238),(1497,26599578134303431016497166),(1498,123616834470152191827386402),(1499,10551929453568162258970),(1500,12986944725439193096224),(1501,132506990485680),(1502,1441249191900151840),(1503,127008022667399),(1504,846853145309220565352855535686),(1505,15906644173),(1506,10551929453568162258958),(1507,309517654212968340240143351840),(1508,309517654397557380915957006361),(1509,1121530463137849543),(1510,1585381974309830688),(1511,1855597951952060448),(1512,1121530463809020113),(1513,10551893412126692392977),(1514,133605092409491),(1515,1085495067505336465),(1516,8966176068551625236614),(1517,123709018022033),(1518,1292583676697788442),(1519,1139545411738632373),(1520,37782916774041237999468570),(1521,130307229122760),(1522,139103053611165),(1523,14430126215),(1524,940929335145896711482962829362),(1525,851282596369686674),(1526,1139543212648112304),(1527,1950088878576943126),(1528,121510196502728),(1529,136905573720243),(1530,136904701657257),(1531,36574286156395326617550880),(1532,1121523315976364201),(1533,8043744298621432561863),(1534,1139540461520126109),(1535,8560329705974331408583),(1536,1044962122311319752),(1537,8296213655892576140887563882840074),(1538,9335169527061367455956),(1539,136905574195431),(1540,3039575),(1541,1012672734756945604285477224482),(1542,4612172457219889520669),(1543,1139547611231781084),(1544,136904701190297),(1545,62870046267194771252543623),(1546,94909679945346522674585626),(1547,12618090910408166268950),(1548,1711502556964552764),(1549,12765561280205473407007),(1550,9298276039463033012434),(1551,12618090910408166268998),(1552,309521584070535900715876286496),(1553,284753715345052483775252078606),(1554,1085497266327126161),(1555,1562782060006162458),(1556,995415928602190022),(1557,1062978719844114637),(1558,1135044011469906035),(1559,3514715),(1560,986403780672577675),(1561,139104932528309),(1562,227808473021290068920909422617),(1563,1139544861982810325),(1564,1062978719844090060),(1565,1139544312227045589),(1566,16926990841650492131713038),(1567,1139544311153000629),(1568,914325292021031050),(1569,132506990280809),(1570,12765561280206010277917),(1571,15101173963),(1572,116009685147786),(1573,1121529914053157077),(1574,15704965174),(1575,12986944727638820380743),(1576,36573843362462369216593952),(1577,596758433233301074223644999712),(1578,98967724851368),(1579,134156727500883),(1580,134156726722611),(1581,6715331001493094449206),(1582,76171514199766513923891408),(1583,9150404751430072582169),(1584,74960116147105199498666038),(1585,309514329630138468605683433504),(1586,1292568831210225696),(1587,1058466873409249419),(1588,1950094376806318112),(1589,1540340479806816278),(1590,284744042757759830836367278102),(1591,1094503917571096746),(1592,14020088505352482938909),(1593,76171292834334579537576138),(1594,123615100291544634567647238),(1595,1666456664415027250),(1596,36573216146123571549315086),(1597,11806479223652350337056),(1598,123709890822301),(1599,819754099772031030),(1600,1089990971021230278),(1601,1089998118048161993),(1602,9335137998015014060236),(1603,2271889873848535090615370251567138),(1604,1139540463198052540),(1605,14610325769466728251436),(1606,1085494518957547718),(1607,1085494518957662409),(1608,1044962120431968431),(1609,12214657078),(1610,12215115830),(1611,1058460825156141226),(1612,12987070831177367224400),(1613,12214255646),(1614,14020088509751536091179),(1615,57128423418805974448898184),(1616,120960977551507),(1617,1139544860908757149),(1618,100059853537310),(1619,1044962122311000233),(1620,309521584070535900715809177632),(1621,869294795520090166),(1622,7121294492848293650486),(1623,139102986313901),(1624,1085497266528559277),(1625,7121276478450052571190),(1626,10551947455322220896270),(1627,5829873742162616893457),(1628,1139531116342476954),(1629,13651113095330338922551),(1630,616564261504849560192244039702),(1631,9150670557827942441133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1032660c49309a9 0x39c1184cc39602 0x15b428a8ab2998b 0xcf418e4ab38ae2) (w 0x332635386a1198f 0x1a9a665c4f50d4d 0x333627a86a1067a 0x13d4666831d0d4d)) (q (w 0x180c13b825c999b 0x7bc2064ccf8bfa 0x10f46674cd1877e 0x2a7654e83a299a7) (w 0x2b463218ad10c79 0x16c266ac43d0861 0x335e38387050942 0x1a5266ccad70d29))) (q (q (w 0xc1c1aa4cdb860e 0x10842f28af499bb 0x338622e853699bf 0x2d9c19f84170735) (w 0x1bfc03e44178dd2 0xbc018860280fb 0x1bfe30885fe805f 0x3ce0b380f30331)) (q (w 0x1c120b3c61b0d01 0xcdc410865307aa 0x3bc3748b670fa2 0x338e35d86a30d42) (w 0x339631f84970c85 0x210a673c1190a4d 0x33a64ac88ab03ca 0x2232598c4731661)))) (q (q (q (w 0x33ae49d88af02c2 0x252445e81611131 0x33be2c385c499db 0x333a678c64f0c7d) (w 0x33ce23e8005088a 0x74c0638a2519d1 0x33de08c8b7e99eb 0x1f4467cc3f50075)) (q (w 0x1ba435186a101de 0x3400487a899f7 0x3400488ce8f53 0x343c44cfd801e) (w 0x234a67fc00f0012 0x3406004800d001e 0x340e3518b83145d 0x1a0c344849d0cb9))) (q (q (w 0x2ea65d486de9a0b 0x9d419b835f0739 0x342605884449a0f 0x17fa685c5dd0c05) (w 0x145427e4d0d8bba 0x2c9659286d09a1f 0x32fa020c04102a5 0x194c31f4d118cb2)) (q (w 0x2c943674d138516 0x12fc26089888d9f 0x34565ad8688964b 0x345e4a0857b110d) (w 0x262a68cc64b0d05 0x2d742db4b299652 0x1aec3824d1b8ba2 0x31424f80809a3b))))) (q (q (q (q (w 0x2a343c34d1f817a 0x315e3548c568f0f 0x3486215842d0b6d 0x348e2998be70271) (w 0x349604d80970f11 0x131e26384cd0861 0x1274230867d09a5 0x34a61588cfe9a4f)) (q (w 0x126c5388a870b61 0x33c2695c51b17ca 0x60c2b64d2d8516 0x34c621784d49a5f) (w 0x171a699c2790d05 0x2d842e64d35897a 0xd0c19b86a29a6f 0x34ee02281529a73))) (q (q (w 0x34f62168b5b0845 0x2f7e3258bdf1625 0x19645dd82e11149 0x1c1469587089a7f) (w 0x350630886829a57 0x32e2658c6591961 0x27c23e8007031e 0x2b542fb82cd00ce)) (q (w 0xf941ea82af19e2 0x131469582b30d06 0x2d6c3638cbf0a2e 0x229469f8a710e06) (w 0x2aea6a1cabb0cb2 0x1354660849b104e 0x2fda6a1cd3f1a86 0x11a456a4d458a82)))) (q (q (q (w 0x1f645338abb0aba 0x7cc2bd816b0b8e 0x3526035818e9a8f 0x217427785671972) (w 0x2fdc2a085511162 0x1aa446086830c0a 0xd942cb87030a2e 0x10c40f98d471166)) (q (w 0x350c26884c9116a 0xf7c454887f1156 0x34ac1ea83e50566 0x34fe32c84b71a7e) (w 0x350e36483d10e09 0x351e45c86671175 0x350c32586c9180e 0x352e36486e49a87))) (q (q (w 0x2ae26a6c3eb1155 0x1aec13a85e30bfe 0x18740458b670dd6 0x350e6a18cff1a9f) (w 0x1c1a6a8c6c716cd 0x150c2734d5394e2 0xc1c24680f5089e 0x66c0cc85c70b8a)) (q (w 0x295c1d18c4501e6 0x1e4c5078a670e7e 0x5ac205878b0f1a 0x2f94459887f077e) (w 0x7e43838573150e 0x21744538d53116a 0xe3c1c883851156 0x22dc456836f067e)))))) (q (q (q (q (q (w 0x1c12079c61b0d92 0x3cc37440f58c96 0x353c67f86c91a96 0x1572079cd431152) (w 0x11b42ae48b78c66 0x353e26784309a87 0x22926a9ca8d0f81 0x1c2234d558516)) (q (w 0x1a8a6abc5011902 0x356631a8cfb17e6 0xd762ee835d19f5 0x2b426adc5791165) (w 0x954129831d0016 0x1afc5ec8cff1abb 0x357e2ee86a10d4e 0x33fc6b0c2531149))) (q (q (w 0x35866b085fe9ac7 0x17fa6b2ccff0c32 0xa4c4524d678c32 0x17fa6b5c6431ad3) (w 0x2f6467f86151aba 0x239c3218c730562 0x6dc43f4d5d8bba 0x197c60682bd0576)) (q (w 0x11126b6c8c30c8a 0x94c0588d6f8a66 0x1b42ee8cff052e 0x136c22e8d6e9ae3) (w 0x39c6b882430516 0x1c07783150632 0xacc67f4d718bba 0x35ce30a87090d0e)))) (q (q (q (w 0x35d612183f9052d 0x1b0c18e8d730c4e 0x124c3fd8c1d1052 0x18e40d3847d085e) (w 0x1e2422084431802 0x1fee2ee806d1ae2 0x35d46aacd5519fd 0x13c435086c5063a)) (q (w 0x11043fd84730862 0x1b42ee8d710f12 0x1fec1cf82908ff7 0x111400384fc8ff7) (w 0x110c27c87889ae3 0x10c42398d709ae7 0x30e427d87889aeb 0x35cc6ba842b0882))) (q (q (w 0x1b43fd86a71706 0x1e223fdc5dd0c72 0x11646bbc4fb08f2 0xcf43298d6288b3) (w 0x116435086a7183a 0x10b421e84410162 0x17743fd8ce50c7e 0x1c0738d6e9ac7)) (q (w 0x90c67886269adf 0x1e242218acf1802 0x1a8436286c11ade 0x2e0c31f847909e2) (w 0x1fec6728d630862 0xc5c26d4d6f8bba 0x189c6b688a907ea 0x2d8431f8cff19e2))))) (q (q (q (q (w 0x177467284311706 0x197c30a8d609adb 0x1b1428f8d6d0486 0x1114276828d0d42) (w 0x22cc23e800500d6 0x33946b184311ade 0x177423487fb0c7e 0x1a843628d5c8ff7)) (q (w 0x10bc5c184ed051a 0x1fec6b54d5d8bba 0x243460e4d618bba 0x17742218d731aba) (w 0x3072486c7fb11ce 0x17742188d710ca2 0x22ac2bc8bc89abb 0x34dc1f78379116a))) (q (q (w 0xa5c453815710ba 0xc4419b833b1152 0x31cc567867d0626 0x239c15886451186) (w 0x17745c1842f0c86 0x358e3258a929793 0xac01a8d5d1792 0x35844868c01088a)) (q (w 0x239c46085dd1166 0x1b045674bc98ff6 0x10bc27886a10d8a 0x10c42028a92959f) (w 0x239c1588445159e 0x2f242ee87fb0c86 0x2cbc034890c959f 0x1fec3218bc9159e)))) (q (q (q (w 0x1bec2b7490d8bba 0x1a843538c1d01d6 0x151c4794acf89f6 0x38c0ab885d1793) (w 0xc6c35384d91892 0x95412988a715a2 0xac43618cff04ea 0x1aa42ee864311ce)) (q (w 0x9641f98ad09abb 0x21742a388f3114e 0x136462480e302ae 0x1aa46ae8c1d145e) (w 0x35843c48acf1052 0x110422f80b11162 0x239c486842d087a 0x117e2ee88c10ff6))) (q (q (w 0x239c32182b11ac9 0x1774215844108b2 0x1fee22f86bf0d7a 0x339447386191a51) (w 0x1fec2188d751802 0x1afc35e85dd1ae6 0xdc6af47fb88be 0xac467f86190bfe)) (q (w 0x23ce22f85dd11ce 0x136c01b83190f11 0xedc549490d8bfe 0x33944798493092e) (w 0x117c35f86bd0862 0x34b454948f38bba 0x35942ee8243121a 0x1fec35388f30c2e))))))) (q (q (q (q (q (q (w 0x1fee22f85dd0d7e 0x23ce351831119f5 0x2fcc18e490d8bba 0x177435086a301de) (w 0x2b3c18b8cfa959f 0x17743fd86a3121a 0x3564321431788be 0x117c18b828f0c7e)) (q (w 0x96445247fb8bba 0x1fec35e84310162 0x2fe467f828f19ca 0x177422f83170622) (w 0x14d61fa85348ff7 0x2f6467284310c2e 0x177435e86bf063a 0x117c18b800b000a))) (q (q (w 0x17743fd8cfb0ff6 0x10f422c445f88be 0x143218ce50862 0x117c5c186a7062e) (w 0xc5e18b8d690bba 0x116632686130861 0x1164313842b18e5 0x2e0c35f845f8d86)) (q (w 0x333c67f83110d46 0x1b4149828f11ce 0x17743018277000a 0x1e22147c3171406) (w 0x1a8c14b80ef04b6 0x1fee35f8a270d42 0xc4c3c4825b052d 0x243635086a301de)))) (q (q (q (w 0x1fec48686c508bd 0x9dc158863919fe 0xc5c50185dd0c06 0xfcc14b445f851e) (w 0x294c0d94a2784b2 0x5ac2b9857910fe 0x22aa529c55f0ab2 0xddc0aa88b5043a)) (q (w 0x27f436d86dd0a82 0x2f2442e8a530f9e 0x13e407688b31162 0x96c14887891aee) (w 0x312451388a7114a 0x1b0c60e88c309b2 0x1b141a383430692 0x1fec48688c10d52))) (q (q (w 0x18142ee8603048e 0x11a414783171406 0x1a1a147c45f11ce 0xa3c6aa42919a7e) (w 0x280c2ee860304ee 0x358c31f428f862e 0xc7222fc5dd051e 0x2294123825907ea)) (q (w 0x10b436a86a304b3 0x280c30182770c4e 0x339432f8247062e 0x1774147863f08be) (w 0x10c412c8b828ff7 0x280c32f87fb0c2e 0x339431f83170c06 0x96622f85dd051e))))) (q (q (q (q (w 0x1e24030806b036d 0x303443f8cf304b6 0x22a427684f11166 0xc4c19c833b0d42) (w 0x2d845c186c50622 0x184c678845919fe 0x9dc22f88c304b2 0x339418b8a030c06)) (q (w 0x18fc322864308d2 0x2e0a12cc5dd051e 0x33c422c8cff062a 0xc5c501860304ee) (w 0x9642ee828f0c7e 0x10b435e8a148623 0x117e30b84308627 0x33fc3298313183a))) (q (q (w 0x9dc07783150d42 0x18fc18b8a030c06 0x9642ee828f19ca 0x194c36a42598622) (w 0x1b0c32f431399fe 0x10c430b8313048e 0xc4412c86a31706 0x9dc147863f19ca)) (q (w 0x177418b8a030c06 0xa3e1b5853684b3 0xc465f283e50e15 0xc4e4a6854710c9) (w 0xc5e499854710c5 0x21c21b5c4610c4d 0x26f23fdc5410a8e 0x1fee3fd887b0a86)))) (q (q (q (w 0x22964c9855110d9 0xc82486c55110b9 0xc8619e869d01de 0x289e216842f09ad) (w 0x1fee3fd88a5133d 0x2296435854312f9 0x2a6a529ca550de9 0x1fa567c52f08ba)) (q (w 0x1c2402e8ad1894a 0x331a5ecc1b30372 0x14cc35080e706ce 0x22fa5f9cb8309da) (w 0x302434b4bf984b2 0x2a9a606c4df182e 0x1d9c3d54aa783aa 0x20dc0fd88b48f57))) (q (q (w 0x19443844a25944a 0xbb41798c7e998f 0x34a62ca85d099e7 0x56a64bc493192d) (w 0x1b342184d3f81fe 0x35561f788fc8d9b 0x3566374851b0ba1 0x54c19f81cf035d)) (q (w 0x232a0e7c0ff1a7e 0x1f26aec11f024a 0x184620407d8a36 0x357e1f68d549883) (w 0x33a21c3c3871965 0x49c6ae4a25944a 0x30de3608c36824f 0x337a410c00f1041)))))) (q (q (q (q (q (w 0x107c2734cb38456 0x231e2f588c689cf 0x73a66fc1bb19e9 0x179c30441cf83fa) (w 0x28400280a283fb 0x28e2d58b928143 0x24a23fc42b08fd 0x227a304c7130e56)) (q (w 0x1a8a395c9bf03b6 0x63a5c9cb830daa 0x173a674c005000e 0xf3441e4cf5898e) (w 0x35862b9856a9abb 0x2ffe50185dd17fd 0x97e01b85f904bd 0x17e64c784bf10b1))) (q (q (w 0x358e41a84bf1119 0x189a6b2c1ed1111 0x2e6a6b4c5ff0162 0x1b414b4d6b94ca) (w 0x2e6a6b6c63f0c7a 0x339432f4d6f878a 0x3c3eb4d718c7e 0x180a3ebc009001a)) (q (w 0x1aac4d04d099a12 0x19641484d73933a 0x35d628b85328523 0x1bda6bbc0e50271) (w 0x202532cb5f14ca 0x13cc2b744a5894a 0x35e631b86828adf 0x35ee32c86cf1211)))) (q (q (q (w 0x24006800f0465 0x35fe007822c9afb 0x26ba369c5170da5 0xd2a6c0c89d0afe) (w 0x24ca6c1c5190a2e 0xc5c4914d858d56 0x361e27a86a0862f 0x15b26c4c4f517cd)) (q (w 0x11e46184d8b830a 0x363636787049863 0x3582096c12d10b9 0x29545cd4d6189b2) (w 0x156c62b86f694ab 0x22fc12c88ba98af 0x364618383569b1f 0x2cba529ca530d25))) (q (q (w 0x217a034c06900da 0x1b6004800d001e 0xe9a597cb7b0e0d 0x159c0ae84d919b2) (w 0x243f04b7b8ada 0x8ba66cc00f001a 0x235a6c9c00f0012 0x3656007800d0012)) (q (w 0x365e37386fd0d05 0x1a1a6ccc61d0dd5 0x1b1c21886571a56 0x366e375861b0dd2) (w 0x3676382867f0dcd 0x288c6cfc1611121 0x36746cd4da1838a 0x368e30884da9b3b))))) (q (q (q (q (w 0x36641f783ab1b39 0x31521d5cd9b05de 0xf6c1ef8c5587de 0x20143a34d9b8756) (w 0x260423689a29b3b 0x367e0b98d9e9b4b 0x366c17a861d1b2d 0x29c42e842f58756)) (q (w 0x365e2368b708757 0xe541c7865918a9 0xe3c62a4d9b85ea 0x24221cac2f5072a) (w 0xbbc17a86830dc6 0xbd66cd839507be 0xe5608c810b10d9 0x34007800911c5))) (q (q (w 0x5ac0b9887e8dc7 0x366e0b1888698ab 0xe54431810d1245 0x7740f0884a9b4f) (w 0x4600680109b53 0x3400780090f49 0x1ea600787a88f4b 0xd626d5c45b13d1)) (q (w 0x5845534dad8232 0x36c666285329b5f 0x36ce1ba81df0815 0xe841d180570511) (w 0xe441c281389b6b 0x16ba002c00b000a 0x36de0d981af00f6 0x336a6dcc4550c1d)))) (q (q (q (w 0xdc41274cdb89be 0x19d420482650ea2 0x1d9c3ae87f90c92 0xa8424782890ec6) (w 0xe8c1d086f700ae 0x17a43ca8723104a 0x1a4c529880915b2 0x122112c2250782)) (q (w 0xc72057c463015e 0x15fc532424f8016 0x81c2ea4265879a 0x1d9e613855c8ebb) (w 0x1fe64918da718d9 0x29964cc86611335 0x19226ddc72f0cb2 0x16043d04dbd8fee))) (q (q (w 0x302e1e38c0a9b7f 0x37062c185810f45 0x2ee26e1c4790c85 0x160c6df4bb98a9a) (w 0x371613182509b7f 0x7c6da823704a1 0x64c6c8830719ba 0x7c1284dc7941e)) (q (w 0x28063548a009b93 0x32ea6e5c077035d 0x265a6e6c99d1ae6 0x1d6c1284dcf8bba) (w 0x2a826e8c01f0e2a 0x91c5c94dd38516 0x375e0b7870c9bab 0x37662ee8663132d)))))))) (q (q (q (q (q (q (q (w 0x28ec6edc6e91509 0x182c5cd4ddd92aa 0x376a305c99d133e 0x17745634ddb86de) (w 0x71a6efc9990d46 0x31d408a83590036 0x1d0c0c98a0f074a 0x20f42a6878b1b82)) (q (w 0x267c5428a0d0816 0x248c46c899512d6 0x37864aa81e70782 0x359e2ee82531acd) (w 0x378435f87df158e 0xa2c1438ddf0d52 0x1d446454de19332 0xa9c33a85831917))) (q (q (w 0x103435486f50dee 0xdc43c588251bba 0x28ec507836f06e6 0x37844ce83070742) (w 0x248c46c899503ce 0x377614389550782 0x35a45ad84590d0d 0x177416482c30bfe)) (q (w 0x1afc3628999158e 0x359c5c94de1848a 0x37843ef8ac70bba 0x264c6ef828b0dde) (w 0x377e4cc88b11bba 0x25545428baf0c15 0x2ebe1c886e88c17 0x2d9c3054de18c16)))) (q (q (q (w 0xe84507878b104a 0x25541e0899d060e 0x37843ef4de39246 0x36cc43688251bc6) (w 0xc1c1d08a0f0f16 0x248c4aa83c1133a 0x19d40e9840c9bc3 0x182c2ff8aab0ba2)) (q (w 0x1bdc2ec85730592 0x378435486930dea 0x1e2c4128ac70bda 0xe843c08a0f100a) (w 0x264c6ef899d060e 0x25541e089231bba 0x266414582871162 0x3776334897c8c17))) (q (q (w 0x182a6efc4d10d0d 0x2e8a305c93d1bba 0xb3c5164de182e6 0x20bc22d87950d12) (w 0x10c422c86f51406 0x19343518b830d52 0xf0455085dd0c8a 0x37546b84de3958e)) (q (w 0x2a146f1899b1bb2 0x266a6eac9550dde 0x378e4be8dd98cca 0x33ec35f87df0c9e) (w 0x2b1c55085dd1ace 0x1a226eac9991baa 0x31d43f44de589a2 0xe8c6e6801f0492))))) (q (q (q (q (w 0x283c56c8a2b1b22 0x1bbc46c896b0326 0x37364ce83070782 0x115424786751481) (w 0x2e6c37a82a70a16 0x209451686df0dba 0x35cc6e6878b1026 0x26544b5899f150a)) (q (w 0x26744aa83c10dde 0x139434b4d739246 0x20243bd8cdc89cb 0x30042ec8693044a) (w 0x184460384810d52 0x17b44ce83070dde 0x1d7c3b28dc6844b 0x7c08880570e32))) (q (q (w 0xd546c88dc78746 0x102c3c58193141e 0xc1c1e081e71476 0x36446e383a09b9b) (w 0xc1c0c98a0f06aa 0x19d455f85d09b8f 0x20942058a2d03a6 0x37344c98dc70f16)) (q (w 0x23644b582251336 0x2b1c2f6899d0782 0x19342398640844b 0x371e30886ea957f) (w 0x1bac555866512f9 0x17b46b9822506de 0x8964918955158e 0x131a6b9cdd51162)))) (q (q (q (w 0x37362ea85d10b46 0x17526eac849111e 0x37746b94de783a6 0x264a305c93d0c16) (w 0x79c0f181d91baa 0x2e0c27e4d7383a6 0x18bc2ae4dd58d4e 0xff4305462f8df2)) (q (w 0x37a66258b5a8c17 0x315e5468aa318ad 0x122c2278513118d 0x1be42e381990dee) (w 0x28a26f5c5870b8a 0x12c402a84830c56 0x171c37c8111022a 0x20944fc8a231746))) (q (q (w 0x283c3a58c2f14ae 0x15e40b983a30f0a 0x182e1f7860a9453 0x19144cc8aa1158d) (w 0x2fa61e086f917d2 0x6cc0db80b51881 0xc7412383390676 0x2fa42b982950ada)) (q (w 0x5743c68a8d0586 0x58444781731322 0x10343c58a0f0746 0x25541e082cf1ae6) (w 0x2d649e860b05fa 0x2d4112cddd0449 0x1a2205ac8b1127a 0x10c43098a0308b6)))))) (q (q (q (q (q (w 0x17740ae840516c6 0x2344cc899b16e6 0x25f456386690cca 0x264c4248a291322) (w 0x248c46c8211041a 0x24f44aa83c105fa 0xb642f68aaa9453 0x86c4248ac70dd6)) (q (w 0xddc1b88deb1326 0x102c206836f150a 0x1d0452b878b104a 0x5841d18785141e) (w 0x248c4b58a29111e 0x24f44aa83c105fa 0x2c646d94a298d1a 0x248c4368da706ea))) (q (q (w 0x37b66b9895497d3 0x55469f80270275 0x9e18a833b066e 0x1f7c00382531a11) (w 0x17746968027063a 0x19a433289991336 0x2fa4514897d158e 0x2d46f689550782)) (q (w 0x24f430582fd1162 0xcc41bb8dea804f 0x295c3c588250816 0xe8c3c28a0f0e82) (w 0x9c44781610b0e 0x25541e0892312d6 0xbf44588ded0d1a 0x2bd2013c93d0c16)))) (q (q (q (w 0x4441b9837105a2 0x1e2c0e1840b081a 0x283c04480850e96 0xf041d18b730f0a) (w 0x5cc69489908663 0x25ac6e688490662 0x175219dc8d9132a 0x2a146ac8deb898e)) (q (w 0x21243c5840b06de 0x5841d18331141e 0x9c4c9833b111e 0x26544b58ded1452) (w 0x2fa405a892311b2 0xbf44aa83c11162 0x24f4112893d0c16 0x45438640279162))) (q (q (w 0x89614382cc816b 0xd4c1d080830496 0x1d0c0c98a0f038e 0xb3c20643318f16) (w 0x9e1fe80268677 0x32c00c844f0f31 0x1bdc246804f0a26 0x7140e185c50b8e)) (q (w 0x295c412819b0332 0x1e1450787410e96 0xf140b085870746 0x1236046897c8197) (w 0x265a013c3ef004d 0x198433189991a1a 0xb9413e82731336 0xf8c1f287de8c17))))) (q (q (q (q (w 0x356630e899a9453 0x2f926f6c6151a31 0x37be32c87091776 0x26644cb86531ba5) (w 0x37bc4cd86610cc6 0xdbc5088a849ba7 0x2a143548af69be3 0x303c3818683133e)) (q (w 0x299c0de86a495ef 0x264420781730f16 0xd2c2b9859f06de 0x1f7c36180ff0e0e) (w 0x182c51482cf05c2 0xad615a81ae837b 0x37ce282848309cd 0x265c12985dd0161))) (q (q (w 0xbac6ec80929beb 0x2eec5434093814e 0x26843058a289bb3 0x1aec57c899e9bef) (w 0x167c6fb87070d52 0x1d0c4fe89f91322 0x264c207878b0f1e 0x37de16783751342)) (q (w 0x265c2ee8a9f1ad1 0x266c33086631332 0x24f4162860b037a 0x22c44aa80271342) (w 0x37766ee8998837b 0x37e638186a30c6a 0x18143038ca7132d 0x267c57b86dd1336)))) (q (q (q (w 0x1aa435d86fd0d32 0x26442b6856b1bf2 0x2662303c15d02e6 0x198c4cd8d190cce) (w 0x2bde1298277132e 0xe94112c0830449 0x37e65078743038a 0x5cc303859f1321)) (q (w 0x1e2c3c789fd1bf2 0x28a457b89550816 0x17fc56346079be2 0x5cc4c8856b0d32) (w 0x2bdc3028df902ba 0x1b0c4cf87df0dba 0x37ee38386a90d76 0x156c60d81111be5))) (q (q (w 0x2644224817313f2 0x167c5f285c50b8e 0x27f452b8dfb0ae6 0x1e3c3c9874314ce) (w 0x1a344ca840b0f16 0x248c3038df11ba6 0x2dd44cb460792aa 0x266430f86670d12)) (q (w 0x37ce32b864b0862 0x198c4cc8df5122d 0x2bdc6f9899b0cc2 0x1c2436086c30fbe) (w 0x11406249178e0e 0x12dc424820d1bf7 0x7142e380ab0106 0x1e543a687d9081e))))))) (q (q (q (q (q (q (w 0x26626fec7d314ce 0x266c33086631bea 0x1b0c37d87df1776 0x156c6ed8dfc9beb) (w 0x5cc6fa86a509b2 0x15cc2cf8be51322 0x181c1dc8dd3122e 0x8442e8460792aa)) (q (w 0x264c6fac5a91bb7 0x22c449e81bd0c0e 0x1f7a0dec0271342 0x32bc3058a29187e) (w 0x22c44d08df70b52 0x17b456346079246 0x1c643af82510c17 0x28cc1ac816f0036))) (q (q (w 0xc143a181931bf2 0x2fa41308af70f16 0x25ac1dc8a291b66 0x9c4d0893d11b2) (w 0x248c43683751b4e 0x245e6e9891684a3 0x174410a848d1091 0x264c3c58743038e)) (q (w 0x245c1dc82511b66 0x21b401389a11246 0x1aec5b342519b4e 0x369c3038250891b) (w 0x24f4013886d1162 0x136452387fa84a3 0x2a8c3ec855b0b8a 0x5cc4fc87450e86)))) (q (q (q (w 0x167c2d489911326 0x6f46d382510ae6 0x26844588955127a 0x2c4c6ee41bd804e) (w 0x198c6e7899884a3 0x9444cd4be98cc2 0x662128c6a317d2 0x1cc446d80f70b0a)) (q (w 0x45417f80530e1a 0x7141d183a50222 0x1d0c507873f173a 0x15342a4878b0f1a) (w 0x267c5428a0d0816 0x25ac12886a90d76 0xefc49188d9132a 0x161609e816112aa))) (q (q (w 0x94436083b11bc5 0x268444785851326 0x22c40de893d004e 0x2a4306827084a3) (w 0x19843338849141a 0x24c212850f0a26 0x1d9439480f70512 0x1c4439887eb0e2a)) (q (w 0xd3c14f870d0e32 0x4541a8805305fe 0xe940cd81990222 0x1cfc5ce81c50746) (w 0x1e343c78743141e 0x26544b5840d0f16 0xb3c0b083bf11b2 0x15cc45889551246))))) (q (q (q (q (w 0x3dc28785c48127 0x1c342c987311326 0x45402782ff1322 0x31140cd81990222) (w 0x295c5ce81c50746 0x1d0c5078a670e7e 0x102c3c5878d0f26 0x25ac35284d91be2)) (q (w 0x25541df892311b2 0x2a62b9813d02c2 0x66c3ef8071057d 0x37e439f82c915ee) (w 0x2a14205878b0f1a 0x1aec36188310df6 0x5844aa83bf0152 0x4f412880930ae6))) (q (q (w 0x223c45880271342 0x2a9a038c93d037a 0x36ca049c1610e86 0x21b41df80930f16) (w 0x1c44aa88b1111e 0x1c6491893d037a 0x2682049c5090d71 0x1c52054c3b90e0e)) (q (w 0x99c6e840f78eb6 0x1b745158d910bde 0x23644ca899f150a 0xef4491899d060e) (w 0x26620ccc9550776 0x2aac3ef86610e5e 0x17c44cb85ff04fa 0x7120dec5d90496)))) (q (q (q (w 0x32cc0b783a700a6 0xd6c1b98111022a 0x66436481bd19ba 0x27f405486a90d26) (w 0x1d0c0c98a0f15b2 0xc1c4d0878b0f1e 0xeec1de8923133a 0x9f437540a992aa)) (q (w 0xb843978a64837b 0x9440de87de84a3 0xdbc54287070d92 0xb3c4d080a9081e) (w 0x1f7a054c9550772 0x266c4cc82e517be 0x25f412886650cd2 0x187434141bd9342))) (q (q (w 0x1f7a128ca290dfa 0x26644cb872f1822 0x922138c6610cc6 0x18c438c87e70c16) (w 0x13640e38697022a 0x2644166856b0106 0x5b40b9816f050e 0x2b646fc83a102ba)) (q (w 0x23644b58743141e 0x356217fc99d060e 0xdbc54286e704e2 0x2bdc17f878b0816) (w 0x248c65187071452 0x15ac4c842ff92aa 0x1a540ae817309b2 0x10965078ad90746)))))) (q (q (q (q (q (w 0x37bc3ef8af71be5 0x9c44cd82510e12 0x102c54286c90d8e 0xbfc35484250f16) (w 0xc1c4aa80271342 0x94649e8923133a 0x1fa440982491001 0x103c33c8bb50dba)) (q (w 0x23644ca899f150a 0x9c6331866112aa 0x266c33086630491 0x2bdc38a8df30eae) (w 0x1b2436387df04c2 0x2b644fe86930332 0x26543c5878f0326 0x248c4ce830711b2))) (q (q (w 0x1aa44aa83bb077a 0x266c3258ddc8333 0x248c4ce830704e2 0x1aa438489550776) (w 0x265a138c3b90e0e 0x37cc4cd86631822 0x1b2436387df15ee 0x1c246dd819904e2)) (q (w 0x24f412883b90e0e 0x36620ccc0271342 0x6f40cc42718732 0x66603888b1004e) (w 0x2144cc866105b5 0x1d44659863f0ed6 0x1c241f38299055e 0xb6e2ec88d9132a)))) (q (q (q (w 0xbfe13886590fbd 0x198c5da87e90491 0xb6c17f899b0cc2 0x1ba435486c90d26) (w 0xdcc1b88111022a 0x2e740e2836f150a 0x23644ca840b081a 0x1e0440280271342)) (q (w 0x1e143a58a0f0f16 0x248c4ce83070746 0x255444783bf02c2 0x13442eb42db927a) (w 0x22c40cc82da884b 0x6f4447419980e2 0x1e2c50783a302c2 0x22c44aa82cf081a))) (q (q (w 0xa541f1831c837b 0xe8c0b98991122e 0x2a14205878b141e 0x255401389a1127a) (w 0x2fa4350450985fa 0xc7417f80ef1336 0x1aec607870707c6 0x9c4d082510a12)) (q (w 0x1e2c6f8840a84a3 0xb6c0b083a3141e 0x24f40de8251111e 0x22c44aa80271342) (w 0x1c1a0dec19905fa 0x2b42128c339067a 0x6cc0db870b041a 0x3ac0708247067a))))) (q (q (q (q (w 0xb6e191831f0016 0x6dc10682bd15a1 0x2c07580e10366 0x1c2434d83211992) (w 0xefc44782db0e0e 0x24f40cc81bd0772 0x3864aa80271342 0xbf418380711339)) (q (w 0x101a038c923127a 0x22c46d382cf1632 0x666491886d06ea 0x369c1ba83311b65) (w 0x22c40cc886d1246 0x5843fe8dae8333 0x369c30380a8837b 0xefc447886d1162))) (q (q (w 0x2682054c9550332 0xefc44783b9122e 0x38405489550332 0x2a649e802700e2) (w 0x1a5426c8b570ff1 0x27e44c887070d52 0x1de43ba874b1006 0xee4054899d1b22)) (q (w 0x21b46d383750332 0x2684491893d01c2 0x1c44588955004e 0x141424187988153) (w 0x44408a805501c3 0x306c2ad85c50b8e 0x30bc52b89f91446 0x5cc1d187850e96)))) (q (q (q (w 0x16a44c884491326 0x26544b5859f17ca 0x6662b988b111b2 0x1c3216dc16115e1) (w 0x7140888115009e 0xa9438a8161173a 0x1e143a0874b0336 0x102c1b983710746)) (q (w 0x23644ca896b081a 0x5842b989551246 0xa9630d8d14809f 0x66444782db009d) (w 0x382027c8b11246 0x171c088811500a6 0xe9c60d855b0b8a 0x299c52b81c3038a))) (q (q (w 0x1e2c3c98743141e 0x29ac60d40e182e6 0x1c340298055074e 0x70c0e28111022a) (w 0x13742aa419982e6 0x2a8c3ec855b0b8a 0x26740cc87450e86 0x1c5411d879f1422)) (q (w 0xdbc542837706e6 0x248c46c899512d6 0x25540b98449027a 0x8342678dfa85b7) (w 0xb5416b88491336 0x7140cc80830e2a 0x5cc46c899512d6 0x11b42614199859e))))))))) (q (q (q (q (q (q (q (q (w 0x2ed43da828905aa 0x1e8c3aa87650476 0x16428284830f42 0x306c2ad85c50b8e) (w 0x1dfc55187d9074e 0x103c0cc87450e86 0x264c0b980e105b6 0x2f942d489910892)) (q (w 0xefc1dd888f0b3e 0x26544b5804f077a 0x22c44aa892311b2 0x141456e404f8ae6) (w 0x156c1a985c5077a 0x36cc1bd840f0906 0xc2c551871f0fb2 0x1d143a3874301c2))) (q (q (w 0x264c0b989f916e2 0x2f942d489910892 0x23644ca896b0b3e 0x6f2070c3750ae6) (w 0x369c070888f077e 0x1c4054804f10da 0x9c4d08923127a 0x22c46b988b112aa)) (q (w 0x1aa4589402792aa 0x1c65ef83e6809f 0x9a054c6bb0e0d 0x283c590402787fa) (w 0x2f3434340e18f16 0x1f8c3918b208333 0x9e1f78026837b 0x32ea16dc6170dd5)))) (q (q (q (w 0x5b46eb42ff8d52 0x2d608880b4863f 0x241a190c54d0b85 0x24c34b4027804e) (w 0x1d5c40782490d26 0x338a049c7150e3a 0x2dd459143318bba 0x924357869286a7)) (q (w 0x1c1a1bdc7e70476 0x192c34344078d82 0x130e6d388b08893 0x315a26ec5930ba1) (w 0x9a284c57902e6 0x1422287c90707f2 0x1902284c17314ea 0x1fca2aac2ad056e))) (q (q (w 0x161634386890cb6 0x1614303c4c91a9d 0x182e03c80c28b0b 0x18361a1833f0e09) (w 0x2c8a318c40506c9 0x133c344465b899e 0x3fc0d9469b8c26 0x1b9e32d8bfc8d73)) (q (w 0x10c237ec9110d0d 0x86c2e8470b8c3e 0x1d0610085d08e53 0x241a1c1c3831a7d) (w 0x262a3a8c8b107fa 0x22123b5c9d70cd2 0x23ac187479f86ee 0x279c2bc89ae8f6b))))) (q (q (q (q (w 0x1fae0468bc48fbf 0x204c20586f10dbd 0xf3c1e98c7e8de3 0x1c4c39e8174879f) (w 0xf4e4f881c482eb 0x1cf620d841f0a55 0x35e11480d70f69 0xdcc3dac2d5081d)) (q (w 0x4645408bb68ff3 0x195632a86408ffb 0x203e55d82591571 0x1a7e34e869f19f5) (w 0x212615d82b31a81 0x10d429f84bb1719 0x19a43308988886b 0x21b623280488cc3))) (q (q (w 0x2c9442384bd10a5 0x236626f8b5e9163 0x1802475c16316d5 0x317c43149078c32) (w 0x2cac433491195fe 0x43c42e491795fe 0x21d2491c5231b4e 0x364a4c9c86b0cd2)) (q (w 0x1b245d74995801a 0x2bcc2bd8b689333 0xbc417b8820933f 0x23ae2bd88ea93af) (w 0x2f12514c64b1371 0xddc41f4a6594f6 0x11e43204a8190ae 0x2aae17b8dec950b)))) (q (q (q (w 0x26aa568cd5b1185 0x223256ec89902c6 0x1b6a578c97f02d6 0x2582579c5eb0bce) (w 0x46449241498292 0x122c5884af79322 0x182a245c6f30dee 0x302c6e0460b85e2)) (q (w 0x24007801095ff 0xcf619e88208023 0x6c2588c3b9057d 0x4040d84b1980f6) (w 0x3fc0a84b258b32 0x60c0bf88d69657 0x2dae30a868896af 0x2ef208ec7350239))) (q (q (w 0x12dc5b547358f16 0x6040be88e296e3 0x7cc0fd8834975f 0xc8625d8320977b) (w 0x2f361bb85410dc1 0x22725f4c51d02a5 0xddc4c6479f8f3e 0x3c3e44bfd9242)) (q (w 0x33f2605c00d0012 0x1eea60dc3e507c6 0x30fe0068009001e 0x1a5a62fc1f31119) (w 0x284a657c30709be 0x284e47689c512ee 0x1f8215fc079057d 0x15e44d44cb382f2)))))) (q (q (q (q (q (w 0xae40d84cbb93b6 0x3bc3e84ce387d2 0x1bda077c6a10d46 0x33041db4d4f905e) (w 0x356e1cc8d7c9ab3 0x26526c9c1db1111 0x36be13e8d99855a 0x20d26ddc3df1af5)) (q (w 0x37526e7c1db03ca 0x1cac4614dd19042 0x373c65b88368e57 0x373e0ed8b9c996f) (w 0x224a3c3c7870d0d 0x76c4cf4dd383ae 0x79c0f08866933f 0x79c0fc885c9baf))) (q (q (w 0x3c6be8dd09bbb 0x7840ed885a9ba3 0x21740f6887e9bc7 0x15444c641ed9bc6) (w 0x15444194de390d6 0x171c6f184bf10ae 0x15444f34df18b8a 0x161c4c74df390fa)) (q (w 0x7dc42e4df7911a 0x7844194df983ca 0x21ca6fccdf9106e 0x2da44fc4dfb8a86) (w 0xbb420c4b698af2 0x2da44bf4dfd8426 0x208454f4b699276 0x36ee1238dba9bff)))) (q (q (q (w 0x27e26b6c64b1ad9 0x2da2700cc1714f6 0x37f25b4c98f1bc6 0x5cc4d84dfd87ba) (w 0x126c2d74e03929e 0x340048d7e9c0b 0x2c1e1ef8b069aff 0x1b4268bcd17127d)) (q (w 0x58c49f4d759aea 0x2e744fc88909c0f 0x11cc3b883ac9c13 0x150c4cd4e0b885e) (w 0x150c49e4e0d90ee 0xaf42524e0f90ca 0x9601280ae857b 0x306a057c34d1245))) (q (q (w 0xbd46dd43d787ae 0x248e1238d7a894b 0x322a520c5e91481 0x10b41524c1b8bd2) (w 0x322e1068dcc854b 0x1612065c1db0195 0x76c475458585e2 0x35ee1f28dee91d7)) (q (w 0x34c26ddc4051c15 0xac44ca4d31885a 0x382e15083a09bdf 0x221a708c16b113d) (w 0x20d2709c93f0afe 0x15cc3944e1583ba 0x2e865d0885c9c2f 0x386646181d5113d))))) (q (q (q (q (w 0x386e45e81d51131 0x38565d081d51c29 0x387644a816b134d 0x24f649e85411281) (w 0x27b44e6866b1311 0x265c2a38872939b 0x276c33389d293db 0x26d433589809c3f)) (q (w 0x388e335898e9c43 0x3896046866b109d 0x32dc4258dd31169 0x26fc2a089a0996f) (w 0x251c33389449343 0x386e70d88769ba7 0x269a713c1d51125 0x31646224e298af2))) (q (q (w 0x38ae5078a670746 0x23da716c4f50acd 0x2d6426348f7878a 0x2d661028430898f) (w 0x3352717c13f0861 0x35ba718c53716ba 0x19a44c24d6f8afe 0x388e71189d29c67)) (q (w 0x2c1c6be88210d45 0x21fc0f48836960f 0x25120f4ce151742 0x26e25d0c9490cc6) (w 0x38564ef899b0a82 0x350a71ac93d1299 0x5ac2bd8d3514d2 0x31546cf88b294d3)))) (q (q (q (w 0x277c33189d09c6f 0x38ee1178d709c73 0x38f66eb8ddd1155 0x21920fbc1f71085) (w 0x372a71fc93703f2 0x15cc0d24dcb841a 0x6962b8856d09b2 0x22aa0fbc1f710cd)) (q (w 0x10c00645719b26 0x370e1498dc29b27 0x6ba720c4ed0d49 0x27f45ca4e43841a) (w 0x2e563f187dd0f2a 0x172433d867718a1 0xfe401d4b95972a 0x7cc0f3887e98a3))) (q (q (w 0x79c45745718ae2 0x167c2b54e4592a6 0x25740f388b89c8f 0x234c0f387889c93) (w 0x393602280be9c97 0x1ed2727c59f1139 0x220421847b586fe 0x2c3c15789229103)) (q (w 0x2c3c5c94d6d9ada 0x8cc11782410462 0x394e1c08b4e9ca3 0x376272ac64f197d) (w 0x19ac49d4dd98e02 0xb3c3d74e57928a 0x272e71989ca9cb3 0x272c333866b130d))))))) (q (q (q (q (q (q (w 0x38ce1fe803a9397 0x1a9a72dc33f07cd 0x20ca72ec0eb01da 0x340272fc1fb03f2) (w 0x338451f4e6183ce 0x2d842d74e639102 0x22240f888429ccb 0xf0428441f1977a)) (q (w 0xf9c3834bbd8efe 0x77c4354e67965e 0x39063608e409cd3 0x1a9a735c4ed0a65) (w 0x159a18cc31909f2 0x13ac54d4e6d88ea 0x39c628c81529cdf 0x2df2739ca6109ad))) (q (q (w 0x11e42b34e6d9cda 0xfbc01d4e7596fa 0x39e656b8b209cef 0x9bc22180330c05) (w 0x2c8456b86968067 0x14e6082853895af 0x972057c0af0985 0x119c56482c50052)) (q (w 0xa630986890c02 0x2d8460e8bf10ee1 0x52c5088d208987 0x125c2b64ac98422) (w 0x10bc2788b7c892f 0x4be0978bd49cf7 0x20f271dc23f1c75 0x39fe1e68e7d8d56)))) (q (q (q (w 0x38ea740c43f0a61 0x33544f44e3b8466 0x2d9c5aa86a299ab 0x19944a44b558dd2) (w 0x1742742c93b1d07 0x13b454d4e87840e 0x1baa745cc4b1d13 0x2fd430886cb0736)) (q (w 0x31f42e84e8d980e 0x3a4659985d09d1f 0x39ea749c45b0a5d 0xd040814e959666) (w 0x1372081c15302b2 0x19a44a344dd840e 0x247274cc93b1d2f 0x38444d84917922e))) (q (q (w 0x11ee24a847a9c23 0x3a6e4af866912a5 0x3a76330866513a9 0x3a7e018802d0a6d) (w 0x20d60f181d91069 0x2162750c1730ab5 0x1f347504ea3811a 0x184c4e54ea593f2)) (q (w 0x3a92753cb8518fa 0x3a9a754c10509b2 0x3812753c5a316b6 0x13645674e059a62) (w 0x15cc5b48ea518ba 0x30d445a4b6992fe 0x249c4db88711b4a 0x21440b9877c986b))))) (q (q (q (q (w 0x1f8c3a686691176 0x26a26d2cc351be2 0x36966d28df18cd2 0x37e44388da91169) (w 0x37e672289809b53 0x39164db81e712bd 0x3aae45981e712ad 0x1d9a756ce451175)) (q (w 0x2242236c46d18aa 0x22aa3b3c8b303b2 0x3abe444886703aa 0x16da758c1df10b5) (w 0x69c2ee84a116c2 0x1e2c3548e2a9d67 0x3ad61e28189107a 0x99275bcc5117f9))) (q (q (w 0x1bac3548611158a 0x3ad41b78eb70dd2 0x39dc4a9426583b2 0x22bc4468af104ca) (w 0x3ad2132c98f12fe 0x276449681d906ee 0xfe433488bb112e 0x31744e54ac598aa)) (q (w 0xec5628e8b16b6 0x38cc2b98d2104ca 0x34841328df11d36 0x2b1673b85731c66) (w 0xbac5c2825f0599 0x21641fc853709a2 0xa1c01d8083020a 0x11b45118d970efa)))) (q (q (q (w 0x227c4618abd03b2 0x276c6a187d30e9a 0x39dc4b3425f8ae6 0x26c4708825f08db) (w 0x38cc2b98265158a 0xe141ff425f9a42 0x105416186e91afa 0x1a1c30e8699055a)) (q (w 0x1c845a1863d0c82 0x16dc2e58bc3092a 0x3acc54d85151a36 0x38cc1cf8d2104be) (w 0x36cc08589f284bf 0x994628892084cb 0x297c0e9821110d6 0x254c63e81730782))) (q (q (w 0xab64c7897f115e 0x24440c48e2507a5 0x1afc1cd438582e6 0xa9437286eb05ca) (w 0x31f42e083850c36 0x203c1fc8211042a 0x19ac4ae42a583a6 0x297c2e082a5070b)) (q (w 0x19ac4d342a598fa 0x31f42e082a5082b 0x27ce53a8c56854b 0x274a152c2a50075) (w 0xab415289d38cd6 0x38cc7538c7d0b82 0x31f452f821704be 0x1afc603425f84be)))))) (q (q (q (q (q (w 0x21c40fa884a854b 0x48c66442ad9cbe 0x29d629785330bea 0x41461a8da516d1) (w 0xe7c2b9853314ea 0x97c7028c5d1c66 0x1e5472c868694eb 0x3a842d787d30942)) (q (w 0x15cc53a84d90a2a 0x29d612f8e05170a 0x2b164d4866912fd 0x203c4e58e9b14ea) (w 0x38cc01d8a2507f2 0x1e340c44a7584be 0x26045fe8bbd15e3 0x126c28a85ae96d3))) (q (q (w 0x1aa432286870d4a 0x1bdc37c82eb05fa 0x1c8c412803b0746 0x5cc6a187d314ce) (w 0x341261ac5731c8a 0x16163088c4b0b0a 0x2bc2625ceab1345 0x24b44ec8bbd06ee)) (q (w 0xfe45b48669136e 0x30d46fc4af18076 0x3a6c1e0880f15e2 0xec1758585158a) (w 0x38cc12f8a751396 0x17742508e6494eb 0x1e1c3ed4af1834e 0x12fc63185c7059e)))) (q (q (q (w 0xf0445a88af106e 0x146c3918c148f0f 0x1be42d7882f0a2a 0x2da62b986450942) (w 0x1e2c3c68a0f13e5 0x2da434382cf0f5e 0x15cc702878702e6 0x145454d47878782)) (q (w 0x12fc3bb877c93e7 0x20ee24d883a982b 0x2ef45b487db0331 0x6660b985730782) (w 0x6621c2c38512a5 0x6660f3878705d6 0x6643c3c41512fd 0x2ae4710803b070a))) (q (q (w 0x97c7198a7515e2 0x5cc6138ea08333 0x2da63348e4494eb 0x12845a14bbd9bf2) (w 0x39dc0cc4c278936 0x263c33489da8333 0x30d457889d2986b 0x6660cc898f04be)) (q (w 0x97e3308e9d130d 0x136439246618332 0x19145b08c1d0ee2 0x15cc4e681a70bba) (w 0x274e4a983c10e4b 0x258262ec4cd0ba9 0x274c39286650782 0x2732392c6610332))))) (q (q (q (q (w 0x90c04349d395e2 0x130c05883ef1c62 0x168c0d385dd0cbe 0x273475982170b4e) (w 0x1c94330819907da 0x21e0cc866113a6 0x130e4d5866512fd 0x1f82043c0870332)) (q (w 0x31f457845a7812a 0x21c330890f1d66 0x2042043c199139a 0x284037466181ce) (w 0x14263bf85088143 0x12e24d84a30095 0x1c9637285f50d41 0x3a7c60949d38a5e))) (q (q (w 0x2784332898e9827 0x21e0cc808718c7 0x3ac20ccc66513c1 0x2d0c4e64d1b83b2) (w 0x180414780289a87 0x3696309843d1b2f 0x29c42d08b5b1396 0x3a944574df1810e)) (q (w 0x13345ed4e0592fe 0x22bc0f1884697b7 0x37c412f4e1192a6 0x33847548ace9be3) (w 0x396621f8a1e9c63 0x283c53388b70749 0x31445fe840b0f16 0x22344c38df9077e)))) (q (q (q (w 0x38aa45bcc5512a6 0x2ab43c585b10a36 0x21441bb82eb0816 0xfe41df8c15125a) (w 0x26dc44b89d91c8a 0x3a6c40786690076 0x2b142b98c55116e 0x22de7198df1010e)) (q (w 0x256444981d91169 0x22dc12f4c158ae2 0x397e6d28be4916f 0x14cc66480e70d4d) (w 0x4145188be49ccb 0x1f4c3a68bbd0386 0x397c0b984d91d42 0x15cc4e5880f1c5e))) (q (q (w 0x16ac2d68e331be2 0x97c5628087116e 0x260433489b6916f 0x29e653c81c2977b) (w 0x54a6f8c2eb0d35 0x334a72fc0fb0246 0xa341fe843107f6 0x69c2ee81330942)) (q (w 0x14dc0828ea48267 0x964717843d09b2 0x2464718880e99a7 0x10c466989cd0862) (w 0x21c2b985a50b42 0x199451481a69c5f 0x21c71789811c42 0x10c2514ce33116e)))))))) (q (q (q (q (q (q (q (w 0x1774250828d19a6 0x334e0438573034e 0x1774250828d0b61 0x19944dc428d834e) (w 0x38c64c085c11c5f 0x414492837714f1 0x2c429b824b051e 0x10544d785dd087a)) (q (w 0x16a471988b31b3e 0x25fc4ab89a314e2 0x105645b80871452 0x350a514c42b1755) (w 0x14542d8849b0942 0x21c1468a291536 0x2eae20a85bb116e 0x1f8c0828bef1249))) (q (q (w 0xbf429b824b051e 0x1a8c21e80b11a6a 0x1bec4bf8be51356 0x69c2ee8cd30c96) (w 0x35f2147c0870ae6 0xb941968c3907c6 0x192c1428bed1caa 0x1c525f7c9cd0076)) (q (w 0x2fbc5f24cd386fa 0x38cc14780870b5a 0xa3e45b84151756 0x2a6c61385150b61) (w 0x297c514441594e2 0x105632581a7082a 0x29c4230845b1405 0x10544e6828d0baa)))) (q (q (q (w 0xa3c0e988b7010e 0x2f947188e20882b 0x22dc04384150b52 0x56c15681f69757) (w 0x35f413c827b05ee 0xcb41f181ad07ca 0x30e4218828517da 0x16b42dd81d30c96)) (q (w 0x11469f41ad8b56 0x280c13b8d071042 0x1bec3518a251c7a 0x4cc21e86030ca6) (w 0x16ec0e981a70bba 0x7de04b8e4a8267 0x6b45f281331399 0x22dc1478bab082a))) (q (q (w 0x30542054133810e 0xec715878b07fa 0x2564449816b077e 0x2d520d6c6bb1346) (w 0x175456486a306c2 0x185c2308ce10bbe 0x1aec3728a1114e2 0xcfc094839a84f7)) (q (w 0x39042fa8cd70a6e 0x28441fd87d1153e 0x4bc35d8b670dca 0xfec3e886a2851f) (w 0x1aec097828f0bbe 0x28411f412f9422 0xe6c3fa83f90096 0x22f2025c4a30446))))) (q (q (q (q (w 0x3a9443f88bb14d2 0x22cc6cf830a8143 0x381406388b10142 0x14dc082814d0296) (w 0xe2c3e88a9f0bea 0xf9c1598a370096 0x335c24d84a3067e 0x136427c85150b62)) (q (w 0x11ec5b3861113a6 0x1b94508836f035a 0x4bc0c885730d76 0xe7c043813304f6) (w 0x13e462887d08097 0x12c2ef8a9b0d46 0x9ec51486bb1422 0x30541cf80870266))) (q (q (w 0x4cc13d839f025e 0x13e4408404b810e 0x33842ef8acf0d46 0xe7c0258be50c2e) (w 0x4cc35d86e51422 0x1aec1ae404b810e 0x1f4c1df8c688143 0x3a942ad887f1156)) (q (w 0x31945ce412f98aa 0x224445981ad877e 0x74c0e6812f12ae 0x118467085d5020a) (w 0x1aec372857314e2 0xf9a097ca1106de 0x335c5f8833f15aa 0x1aec1cf812f1452)))) (q (q (q (w 0x4be28a84d91422 0x4bc5f2861b1399 0x284402580a1159e 0x21c09986bb0dca) (w 0x87c62e404b9cee 0xcb41428430810f 0x31541d140a18c96 0x4ce62f8952825f)) (q (w 0x88e514828d184d 0x103a13dca1d12c1 0x31642ad428f9222 0x1f8c3918c55025e) (w 0x38aa097c7d914ce 0xfd43f742ad82d6 0x12c69085b31d32 0x21740f5887e865b))) (q (q (w 0x23121b0ceaf1a36 0xcb475989cd184e 0x7644b3438b9a42 0xb0c3f743fb913e) (w 0x2a6c5f886411076 0x3acc4f985b70942 0x10562d98d21065a 0x128420a8a170c45)) (q (w 0x2a6c4f98bf10b6e 0x34841c5832d1d66 0xe2e0258e98865b 0x33f220ac03b07ea) (w 0x241a23dc2f105ee 0x96c30144a384a6 0x369472b45b38886 0x16de2d18b5b18fa)))))) (q (q (q (q (q (w 0xcb42db8af11cad 0x24ec741804b082a 0xcb601d83f50096 0x29e220ac1e30ef9) (w 0x2c429b824b020a 0x21022dbc5dd087a 0xbac0828a4b011a 0x2fb473183b9059e)) (q (w 0x22a449d8b5b0142 0x7642db8e8507fa 0x24fc1fe88a902c6 0x246c01d894d06ee) (w 0x1cd22dbc937110e 0x2a9c15e80c10e86 0x34740028e9f02c6 0xe6c09c82211152))) (q (q (w 0x2b2443281cd082e 0x2b3c2ea84f903a6 0xdbc670846508c2 0x243c50886210dca) (w 0x24fc49b85b70d76 0x29c42d085a51236 0x24ec74b85a9110e 0x1673b804b065a)) (q (w 0xcb449d82231d05 0x27cc2d840c18096 0xcb4514828d0182 0xf5a060c38b000a) (w 0x2845f683ff05ca 0x16ac719893b1d06 0x30419685ad17ca 0x28673b804b0716)))) (q (q (q (w 0xacc3c981cb0891 0x18341dc83e70816 0x188c1b7864b1a3a 0x28a444381f31422) (w 0x24dc35d89410ae6 0x1b9430d8e828183 0xcc435d80c117ca 0x1aec51486228183)) (q (w 0xe3c583413985ea 0x4e45f286211422 0x28435d83310182 0x12c49d80050716) (w 0x1752002ccf9065a 0x2b0a025c4cd0412 0x23f2050c08d05b2 0x7bc41b40c187ea))) (q (q (w 0x4cc4c0413990fe 0x26f40f388c08267 0x249c0f388a68397 0x192c6958b428413) (w 0xa366be8dfe8447 0x4e2002cc510009 0x17542688139906a 0x27cc6ab42bd83a6)) (q (w 0x2632196c0051536 0x19a44ec438b9652 0x2c143ff438f931a 0x320c63e43d79ade) (w 0xe8c5828b9a882f 0x12c42548bac8b6f 0x71425685c68c43 0x1f4c533874d0fb2))))) (q (q (q (q (w 0xb32310c6210aba 0xd6416780830496 0x1d343bd840f038e 0x2ccc19646238f2a) (w 0x1cd61f78914865b 0x2bc45347ef92c6 0xba401d40af9b4e 0x2046170803a8feb)) (q (w 0x14aa410c2c30075 0x186c538483594f6 0x22ba41dc6bb0dca 0x22c64be892119ee) (w 0x30e245bc2cd0075 0x3112462c4c50cfa 0x27e46cd490794d6 0xfb4013490f8386))) (q (q (w 0x274e1fe88be92fb 0x157a50bc0770361 0xff448a4427884e 0x165420b4a1d917e) (w 0x29a61a1839a882f 0x29ae51189f10311 0xf4e0b083d319a1 0x1bac374861b15c5)) (q (w 0x10c436587a8953f 0x12e42bb85c68f53 0x2b8e24984d29593 0x2152578c1610389) (w 0x3643cc4b0585d6 0x3343cc40d98a0e 0xaec0da45078a22 0x18541c4805e8a23)))) (q (q (q (w 0x1b1c603405f84aa 0xedc15b8b8a8713 0x1e663278d40856f 0x41c0a080cd0385) (w 0x41e30380be819b 0x41a583c1e71439 0x3932083c1450202 0x2ca62d58be50c0e)) (q (w 0x1742583cb070fdd 0x76450e4b558b52 0x2c1c4dd8c8b1136 0x2872583c73512c6) (w 0x258c583885503c6 0x77c4e94a1d8e6a 0x1cd44b18a1d10f2 0x5e40d84735922a))) (q (q (w 0x4845b6496380ee 0x124c23e41218a8e 0x28760ee886693a7 0xea583c8350391) (w 0x5843fe4bab85ca 0x1c2c48c4bad860e 0x2fbe19f87068e17 0x14aa5f8c6c90dd2)) (q (w 0x39e466d4c099812 0x3ce07988c0984f 0x11f23e6c7cd0abd 0xc1c4a44c59892a) (w 0x317e175803a98bb 0x31a6433810f1239 0xaa615482a10749 0x1562488c911122d))))))) (q (q (q (q (q (w 0x16941b649178ae6 0x2a761838a9c99af 0x341e2d482150ba1 0x1ca468dcbdb14e1) (w 0x34d6628891c9a43 0x1d02522ca450075 0x297c1d547418b52 0x350e005847c8757)) (q (w 0x11fa6abc8111775 0x11fe2c98a710b96 0x1642318c64b0c61 0x22c2f145918cb2) (w 0x366e30e8aa917ea 0x1f360b987cd1445 0x19646a082e11209 0x301c3648d9b1b2a))) (q (q (w 0x369e40886869b4b 0x1c1a6ffc4df0ab5 0x13cc2904e05950e 0x224a120c3450482) (w 0x38ae4ac89411046 0x243e704890f127d 0x34ce30e8d330dd9 0x34aa704c667136d)) (q (w 0x124c61c4e318c96 0x186c5434c398c7a 0x2412726c6e50e06 0x171a731c9cb1a5a) (w 0xff449d84b7025e 0x26041ea8cb10266 0x20ec6be831112fe 0x186c72683b90ae6)))) (q (q (q (w 0x1aec68e8c0f0c1a 0x17840458a111552 0x369448289cb0c96 0x183430d86ec8117) (w 0x34cc62c8d950c62 0x4be325863d1626 0x365430e82e51a31 0x2c3c149812f0d92)) (q (w 0x272c482808b1cc6 0x15cc2e3408b9b4a 0x4ce0ef8264825f 0x996600845b0bf9) (w 0x149a376cbfd12a5 0xa22482c547021a 0x16424284710f56 0xe8c750855f053a))) (q (q (w 0x201c3918c2f074e 0x1660b986971012 0xa7612f85dd1399 0x2232238c57f18ad) (w 0x58c553448583b2 0x26c01f80c48f57 0x1d466b98750954f 0x1d444aa83eb12f9)) (q (w 0x255652f8e8e8ea3 0x54a4bec5790b89 0x3140d08bfd805a 0x31a600c03f018e) (w 0x6c262bc07b0992 0xd42334d3381f6 0x9e67c80269ae7 0x29a63728a690dd5))))) (q (w 0x3452260c4c10b8d 0x369653885a10c26 0x2552643c26d190d 0xed42b54e4d8422) (w 0x3b58d3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(2,133605495619799),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(16,846849518089030855946956030024),(18,114910240563337),(19,14362787926),(20,8892371089404626256054),(23,127008760782983),(25,127008761372807),(29,174),(30,53199119357155448965939336),(32,7416311777694326096007),(35,8966104026352293486731),(37,123708548309137),(39,1139543212648267893),(44,2332739577330310856690096788619295),(47,72846303851798961763590289),(52,1094495120404078731),(54,810742502202212376),(56,5132046387855317505098096957554844),(57,1589806406616678432),(62,134706416558269),(67,123708548587665),(69,1139547611097202766),(73,4125806661722910743014263376384913609589063714),(78,819742553087795254),(80,279798327561762279809043578897),(81,9335146994218279608473),(84,1139547611231649980),(87,963870386419859479),(88,127008761258150),(90,117570471175457090184601610),(92,10588994098295986184221),(93,1121523315976626377),(96,12550848566),(101,2535548817783202240660741470543901),(102,708186330525489717430808944659),(107,282270278373146871828672757766),(108,16617236416925606785221221818539524102),(109,916177787583101432530488442964),(111,8117414157133615882380),(112,11843327642267988451354),(119,9003105606937009922230),(121,9335137963375833579550),(122,1139544862318485692),(123,10884029392041627942946),(129,64078972100324597892792456),(131,4888456902748607697545472590856332),(132,5050916748228279694518374927663136),(141,1089990971021205705),(142,118477903405421912725274630),(144,4888575734109611359928573638164505),(147,716156463526002742),(150,7932924197298468274200),(151,1585388571379499040),(153,2398346975798534291481),(156,711654512695713825),(159,127008023134409),(164,76473228997194221915807808),(179,1121528814205796553),(186,1825580289944514897476308764278790),(196,11806479192865622130720),(200,981886983952629915),(201,3383607),(204,138554572243023),(206,37782916796576829731733536),(210,542278793642921171429886263318),(211,8966180598543021744346),(214,19647221536757595215470614),(222,13023919262985399754778),(229,9150593953745940783137),(231,6678437513345541177480),(244,711654513233231905),(246,711654513232846881),(248,864776900026572833),(251,3894655970672827581642032573849633),(254,2454431560583041301546289728946210),(257,76171477315286115515252910),(258,127008023060630),(260,8264961087019841667105),(273,76473708761182573486997692),(274,792729752825061391),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,604181238171977653676791644294),(292,194620672491619),(295,837769598330101899),(296,139102986346675),(300,1094503917570736158),(302,819750800968704134),(303,1966314),(306,1044962122311319761),(311,127008022642823),(312,136905372278937),(317,8855301932278463569979),(322,9335137998014275797193),(324,1342130966025822218),(326,9335174031206992150696),(327,96723215973969593341706272),(328,9335137965575863779358),(330,1094495670428213395),(331,837765199746654346),(334,16309420259),(338,1121529914053157045),(340,1414190210337841178),(342,1022612225890252600466699935773),(346,56826044448500371395133588),(347,1121528813870252205),(350,8892344040316050350113),(351,71333560125763489681875089),(365,136904701452472),(378,139104932995265),(383,13651694059682269716535),(389,29319845686869884500394006),(390,11289920813158069854226),(391,11289920815357093109778),(392,9335151509361906786461),(393,9150422813659485626426),(395,9150548930945954291766),(396,1094498968694874259),(398,837769598330101906),(399,117570471193471488694116358),(400,12987052816778924777545),(401,1089973376620322962),(403,282280554205729115229634494482),(406,1035951624186159304),(407,212523165492200682788326650029407069528578917757329434),(408,9335174031210683621558),(410,517249969341432039186687935647780430217282),(413,1441249191900184608),(414,134702188298408),(425,1085497268072161446),(430,9187577560622870356153),(432,864778000343957537),(433,16712007737),(434,9335174027361318961352),(437,1117024664621293736),(438,9335169527061703000269),(445,549957784193497929607120731413282958934050),(449,6752323570481717518472),(450,15436611648),(451,869296444452053046),(452,1139547611097522389),(453,1135043461780512846),(455,16644915320),(458,963853886832238615),(469,139104395993248),(470,8929215044004330766538),(471,8929282601297611768013),(472,132506252443860),(474,9039999091788108751027),(475,1121528814205984976),(484,931039717331005828323848421448),(487,6973711533059362496566),(489,160950038533970314825782403086),(491,37783396492986988307562525),(509,9298023790048297885727),(514,1085496717980950733),(515,1139544311153205436),(521,9187564043226314358984),(522,10551893430268634284049),(523,8929264586899236511901),(529,9298244509318174605513),(530,1085491220019675281),(531,12766115222959639707671),(532,14794739153262386675778),(538,3579060206902842753046),(541,12027736546106405347334),(548,1139543212648169648),(556,8892398125847945208020),(559,1121524415823773900),(565,14430126103),(566,16912449600),(567,2028466290842674116885172300431366),(568,1032515441575152628214060523546),(571,73148646153823890047664332),(573,8892168412026620747834),(575,76473487400253688637005985),(576,1135044011537342665),(578,702604427185627167),(581,517249969260297448407461202620828797698114),(582,139104933011625),(587,1067474072664383642),(593,1121523314097250473),(594,1139543762806513837),(595,9335137998015349522633),(608,12987016787981905428497),(609,16107913306),(611,8302003221998886633617),(621,8560329705972183711912),(622,1139534415481004185),(624,132506252378272),(626,7505328435577908255056601729613842),(627,282280555275775397087943393298),(628,12470512453668838203410),(631,118211795427475),(639,121510733349021),(643,16617236399593237087901235419493253126),(644,1032515439619671655611281924127),(647,14362820694),(648,71636972158769917806723212),(666,9187523510829667803318),(668,1040449725516537879),(670,122408203798455938494070850),(682,129206173704365),(695,8117553797862142460051),(696,864778000343506977),(706,623997044398305785206686482577),(710,262473513392650549699564290058),(712,1139543211641249949),(723,70728027169676516144496746),(729,1040455773166362759),(730,133605361377430),(731,309521584070553912365539541018),(734,76171477315286115515269330),(735,123709823656093),(736,8966203116541158547657),(749,1090000867430719627),(751,15705358563),(752,16242229475),(753,16242262243),(764,1134986279256858705),(771,132505379938449),(772,193138594659002634868287946758),(773,72845455256526777952116878),(774,139104060121269),(775,13282160193960348811304),(784,29319845736435318991872026),(785,8782716688776668839248514517295126),(786,623996742093032377856596467912),(791,7708172341677700124820318760296474),(792,76473745654670720637821128),(804,13429734148749316948012),(810,1058458625931321514),(813,1085497268072161425),(816,102266997989527),(822,1819515829223211086),(837,8892393620597372199057),(845,1085494517279621265),(847,1121529912039489715),(854,13872496542212319518776),(858,13724918087124272185396),(859,2515308503280075497729613917339700),(860,66497856869815823421882521),(870,1139545409590984885),(871,9150688575525389566132),(873,1135041812513841332),(881,1008905284121591904),(883,76473450484245341574242449),(886,1116998272918601785),(888,8357145076113027251948350610014240),(894,8892389106002628772016),(895,1121528813870399654),(901,76473450479738445022986409),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,3449143),(912,8892389116998885998797),(913,3547451),(914,9187577560622601748679),(916,123709823328401),(917,9298167906338033598497),(918,3481873),(919,1139539913106366621),(922,16241279009),(924,3514649),(925,3547417),(926,188022327369750),(927,3416349),(928,139103321710749),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14362001441),(937,14794739135668052885538),(938,14499591248083033849922),(939,3187043),(940,990912324880752787),(941,3186983),(942,123709018071193),(944,3187015),(947,8043492070646436339745),(948,277328793864097631546246447120),(949,16242262130),(950,3186995),(952,9298240006267967611082),(953,36574286156372784414244886),(955,1292586425543950368),(957,3547447),(958,10551893412126692425745),(959,3416379),(963,15436824666),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,9187564045425672847533),(973,14647165200672710262850),(974,9298280542513911357651),(975,9150404801458388541468),(976,14942313105852063088706),(977,15052993570294320398402),(978,1035926881885814886),(980,616568195199713748898828058738),(981,10551947467966604615705),(982,3383631),(983,11806479192865622065184),(984,3481935),(985,1044962121573015718),(986,11806461178465904492561),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(996,702641815480746012),(997,2842945),(998,27506087995559712257204238),(1000,837771247731761298),(1003,1116991675178483832),(1007,9298276025712023183453),(1008,1053922586415644778),(1010,3579064710499651502097),(1013,86441406191729420733243409),(1015,16241279040),(1017,1121528814004502732),(1018,16174817457),(1020,11806208971389213605905),(1021,1117015867252736089),(1022,26296202859679909463449626),(1023,11585118278274758623261),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1031,16308748318),(1032,16174686381),(1034,708168201471382084932696539167),(1035,1080959577744744497),(1036,1135044011537268957),(1037,9298280542513911357661),(1040,1450155),(1041,11806208973589243494429),(1043,1139539913106604205),(1044,9003105606939157643476),(1048,136355885326525),(1050,1292580927314640918),(1053,9335174031211086225629),(1054,37783211921949166198521888),(1060,1121528813870096557),(1071,684627416971264024),(1078,1049431081818857606),(1088,76473708761179823500034248),(1089,1139539913509396685),(1105,4612208486017445355549),(1106,963853889651286094),(1112,529893348768457662137108791310),(1115,96768433111182),(1122,72846451650959024357851345),(1123,297140974714950986839901093940),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1131,80273610948686),(1132,104576695600647841765384221),(1133,14315123807345938333762),(1135,707150362641645626),(1137,1008886590141939808),(1139,1094504467595583690),(1141,3579078226246335963158),(1143,11585118263981107462170),(1145,1121530463943147701),(1147,11585118260681968443421),(1149,1135006073687965820),(1151,601707171482019217629267410998),(1154,12618117929806504124441),(1155,11621863147636018077725),(1156,1139544862318100653),(1157,9335174031210750632136),(1158,5829855740962542395422),(1159,86446239720617418101612566),(1160,1116998272919207993),(1163,1558366973212639306),(1164,9335137998015416770772),(1169,9335169527061702738093),(1182,8265105217604838694970),(1194,132506251952285),(1201,66496823753066854013345931),(1214,12987070831177367224352),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1231,29319808829440772280672285),(1232,9298167937122211668057),(1253,1917158),(1254,1966310),(1257,119860794843274),(1259,1085466478256726161),(1268,133605361377478),(1269,131956496572573),(1270,8486466127797655748697),(1271,16108011694),(1272,2629919),(1273,1035949424760234184),(1274,11437373169657520209951),(1275,9150666047626010296409),(1276,10551947470165694996502),(1277,1292568830941724704),(1278,3449209),(1279,3088705),(1280,1445790178681356344),(1281,1094503917638443206),(1282,3088737),(1283,36574286124865180886564896),(1284,12986944725439260139551),(1285,2892063),(1286,36574286084320138514333728),(1287,3383611),(1288,139104933011640),(1289,594245071879327059109264850984),(1290,74962367014719950362837190),(1291,66496823744058005491163275),(1292,86441553801713007995387935),(1293,708131022280062442320593084447),(1294,7084234306634415071249),(1295,118210788794503),(1296,16108011627),(1297,10551947470165694996494),(1298,1008911880251637793),(1299,131955691233424),(1300,1008927827197239452),(1301,11437526296992653131814),(1302,11806479192865622130736),(1303,1135043461982617785),(1304,118211527385238),(1305,10551974489564368805902),(1306,11584848044704326213661),(1307,139104596893867),(1308,2629947),(1309,309514328670813196232205615135),(1310,8154325639884241059904),(1311,1139543212648366288),(1312,277331515939597768003812868140),(1313,2028478672963555933725056765018140),(1314,127558852821175),(1315,1139547611231568050),(1316,1139543212648317130),(1317,19647258394216945615552526),(1318,5050916748228279694518374927654944),(1319,136905574195401),(1320,1581086),(1321,37783212025555599678210098),(1322,13688047119174080364604),(1323,3514721),(1324,2892097),(1325,1445708812874547232),(1326,1139544860908806325),(1327,132506252288160),(1328,1135044011537080521),(1329,309521584070549411513952895005),(1330,12654858277971051143182),(1331,3383643),(1332,9187523489386238115992),(1333,309512515282083774287235506190),(1334,2580767),(1335,1134987379708313724),(1336,139103322218696),(1337,2629943),(1338,27808651527886044909617183),(1339,12654984380961251581974),(1340,16926990787607296603275286),(1341,2810143),(1342,26599578080272879938953242),(1343,3088727),(1344,9150404794861318774800),(1345,7896026205551691227270),(1346,1062978719373934731),(1347,139103053766856),(1348,9150593984536427307062),(1349,2892119),(1350,3416445),(1351,9187347831406638301320),(1352,9150593972441799458873),(1353,16107421726),(1354,12885827648),(1355,16107700288),(1356,29319845722916825407553568),(1357,126458267320520),(1358,34758831188952601950732314),(1359,1121528812528042168),(1360,1094504467595583658),(1361,3416411),(1362,2842967),(1363,62870636662092568835793031),(1364,139104933011688),(1365,9335137998015349203089),(1366,1139543210634641553),(1367,1085494517078286505),(1368,130306826453197),(1369,986403230916870298),(1370,121508719665298),(1371,26599578080260235488075790),(1372,15436333086),(1373,15704768542),(1374,1134992872366907451),(1375,1085496717511073962),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,15705260122),(1379,15436791894),(1380,12986944727088460570656),(1381,9150670557827942449320),(1382,8486340030308973068315),(1383,128108541436114),(1384,9298140884736309698590),(1385,8892371089404626256008),(1386,129206173802669),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1390,8855419025868774957083),(1391,1116998273120780461),(1392,7084382987553988771984),(1393,1080987069898645704),(1394,921139219441970303187357958226),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1399,3121463),(1400,10551803340134145040398),(1401,206716307021912),(1402,2028404384168011861222355525255174),(1403,8043744286519219970071),(1404,13872496542762679066649),(1405,9298275992726473170974),(1406,9150639008432972570679),(1407,20771215915288153484462613428554760226),(1408,1445688469694529562),(1409,1139547611365736648),(1410,8929309596504143314960),(1411,26297162157915291007500302),(1412,129207784136843),(1413,8892393616199057277072),(1414,11806461178466844147744),(1415,1139543212648317098),(1416,8707655931444491026493),(1417,1139544862318485724),(1418,7084261359569871495198),(1419,13651108582383788974135),(1420,66498483964537087903039633),(1421,14429634643),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,66196547657538609962229900),(1427,1085497266528428177),(1428,5132046383621863369512268780912780),(1429,55617266144289887205113992),(1430,12886204480),(1431,139104597278893),(1432,1058469622188712090),(1433,123709890977992),(1434,986399382491603098),(1435,7084252354570109820987),(1436,76473708765686172778922184),(1437,990912328974876819),(1438,8560154010057016500288),(1439,120410617782426),(1440,128108205932745),(1441,9150670557827942711496),(1442,7084401006900703273116),(1443,116562259968199),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044011537268948),(1447,13872496542762007986201),(1448,120410953392278),(1449,123709823377559),(1450,139103321718941),(1451,986374640459890766),(1452,1040449725651320982),(1453,132506252378321),(1454,15101173920),(1455,12765709898993713274909),(1456,133605831188693),(1457,1094498968963555482),(1458,1139544861244612796),(1459,16712106153),(1460,8634085138371019284511),(1461,1085494517749383337),(1462,10551929440923711389721),(1463,1094498968359362743),(1464,1085494515601842257),(1465,309504657042854804172140847118),(1466,127007620407462),(1467,1099011915513651410),(1468,1292566082363932698),(1469,544759813427198308464242081834),(1470,1053963273782313164),(1471,16926990841650492131688462),(1472,11806479192865420607517),(1473,133605831123122),(1474,9298244509318241820880),(1475,73752592532275843088703636),(1476,9335151512113035043016),(1477,1121528813870252208),(1478,29319698144468883111936022),(1479,132505110650929),(1480,113647919311233919278841905),(1481,9298276039463032750258),(1482,36574175444400737622622240),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,14020088512500852293692),(1486,10551803340134145040406),(1487,7933050323380293140618),(1488,131956831895610),(1489,12765709902292852490266),(1490,29319845736440270149648410),(1491,132506990485703),(1492,36574286124867380446691360),(1493,16174686377),(1494,284752505349182113926925770781),(1495,8264983604474263158880),(1496,16926990841650492131721238),(1497,26599578134303431016497166),(1498,123616834470152191827386402),(1499,10551929453568162258970),(1500,12987052816778052313120),(1501,132506990485680),(1502,15705309280),(1503,127008022667399),(1504,846853145309220565352855535686),(1505,15906644173),(1506,10551929453568162258958),(1507,309517654212968340240143351840),(1508,4464634531228745654297),(1509,1121530463137849543),(1510,113643491624268673533354039),(1511,1855597951952060448),(1512,1121530463809020113),(1513,10551893412126692392977),(1514,133605092409491),(1515,1085495067505336465),(1516,626464157735231702525732356240),(1517,123708548259985),(1518,1292583676697788442),(1519,1139543212648267957),(1520,37782916774041237999468570),(1521,130307229122760),(1522,139103053611165),(1523,14430126215),(1524,8154420235271450837128),(1525,851282596369686674),(1526,1139543212648112304),(1527,1139544860908789941),(1528,139104932823221),(1529,1094498968695120058),(1530,136904701657257),(1531,36574286156395326617550880),(1532,1058472916629209118),(1533,8043744298621432561863),(1534,5903647235703502340231),(1535,8966176093294126874824),(1536,515036254982446491992696430727),(1537,8296213655892576140887563882840074),(1538,9335169527061367455956),(1539,136905574195431),(1540,1670883296013762582),(1541,810742502202245148),(1542,34760233285634986286137366),(1543,1139547611231781084),(1544,136904701190297),(1545,64987437370481044064665735),(1546,1008911880251736097),(1547,12618090910408166268950),(1548,1711502556964552764),(1549,277331515939561726010775109666),(1550,9298276039463033012434),(1551,12618090910408166268998),(1552,309521584070535900715876286496),(1553,284753715345052483775252078606),(1554,1085497266327126161),(1555,287236849089221411937397956634),(1556,995415928602190022),(1557,1062978719844114637),(1558,1135044011469906035),(1559,3514715),(1560,1058466323049701515),(1561,139104932528309),(1562,16913350780),(1563,1139544312226996437),(1564,1062978719844090065),(1565,1139544312227045589),(1566,16926990841650492131713038),(1567,1080962878159519856),(1568,111611974123661),(1569,132506990280809),(1570,12765561280206010277917),(1571,15101173963),(1572,116009685147786),(1573,8265123235304366096417),(1574,15704965174),(1575,12986944727638820380743),(1576,183),(1577,596758433233301074223644999712),(1578,711654509138894875),(1579,72845344589573134576918664),(1580,121510666264714),(1581,6715331001493094449206),(1582,8855274888140710928435),(1583,16174686353),(1584,74960116147105199498666038),(1585,16913399932),(1586,1292568831210225696),(1587,1058466873409249419),(1588,7084369463005371957271),(1589,1540340479806816278),(1590,284744042757759830836367278102),(1591,1094503917571096746),(1592,14020088505352482938909),(1593,76171292834334579537576138),(1594,123615100291544634567647238),(1595,1666456664415027250),(1596,36573216146123571549315086),(1597,11806479223652350337056),(1598,123709890822301),(1599,819754099772031030),(1600,1089990971021230278),(1601,1089998118048161993),(1602,9335137998015014060236),(1603,2271889873848535090615370587144226),(1604,1139540463198052540),(1605,123705595469969),(1606,1085494518957547718),(1607,1085494518957662409),(1608,1044962120431968431),(1609,12214657078),(1610,12215115830),(1611,129206643695786),(1612,12987070831177367224400),(1613,12214255646),(1614,14020088509751536091179),(1615,57128423418805974448898184),(1616,120960977551507),(1617,1139544860908757149),(1618,100059853537310),(1619,1044962122311000233),(1620,309521584070535900715809177632),(1621,869294795520090166),(1622,7121294492848293650486),(1623,111829881506892948957519927),(1624,1139543210836074669),(1625,70728027219221609805037674),(1626,10551947455322220896270),(1627,1008893188419747873),(1628,1139531116342476954),(1629,9298212975316300472413),(1630,616564261504849560192244039702),(1631,9150670557827942441133),(1632,1008921229120831632),(1633,19647258443765338347929626),(1634,98416425255046),(1635,1139539913106628796),(1636,8966135548799832473746),(1637,1094498968963571890),(1638,73450582456316567458594962),(1639,8523413684433464967302),(1640,11806208973588706598929),(1641,960678044181140015910979174434),(1642,8966158071747718054092),(1643,9335169527061703041229),(1644,1053941280395296874),(1645,111829918476942290041921591),(1646,11437499272096421175334),(1647,554660008826812758685718421535),(1648,128107534688406),(1649,41875144472763757057525538908229812372),(1650,129207784546474),(1651,12617969311018801094687),(1652,837756402579759239),(1653,837756402579128347),(1654,8855274911783164182555),(1655,12987070831177165439005),(1656,1085496717980573866),(1657,7121262966551994310710),(1658,1013430876665806993),(1659,26296202859679909463449614),(1660,187),(1661,1121530463943147702),(1662,837768498281513018),(1663,810742502202261534),(1664,864790096045736000),(1665,9298276039463032791218),(1666,9298244509318241452204),(1667,139103321694353),(1668,1040455773099180166),(1669,1094503917571063974),(1670,1094503917638443174),(1671,995415378779332754),(1672,9335169526511208620205),(1673,1139539913509036205),(1674,1085495068646342832),(1675,8265123232005697019962),(1676,1139543212648366256),(1677,1139534415615172753),(1678,1139547611231781052),(1679,435806883542358030672054009992),(1680,139103321661585),(1681,7933045807683017572498),(1682,6457072074813548388382),(1683,130307766091985),(1684,123709756276893),(1685,1139540462124204220),(1686,1085496717980590253),(1687,990912328102027403),(1688,123159598211216),(1689,66496823744058005826723980),(1690,12885426230),(1691,1094498969366208720),(1692,133605830893749),(1693,7416311777694326096017),(1694,9298244509318174744777),(1695,6789217058629136621704),(1696,1121528814205984944),(1697,119860459298963),(1698,36574286156395326550442016),(1699,128658296782878),(1700,7490215850328657715346),(1701,139104932921525),(1702,102814940921886),(1703,1945623766286172220),(1704,139104932765865),(1705,3121495),(1706,12953501750),(1707,132506990485677),(1708,616566986052654815771297906832),(1709,9187500967539676381337),(1710,37783211921949165929889821),(1711,1581110),(1712,120406858768467),(1713,702640713217220636),(1714,7084252339176946802713),(1715,9187573052624927580329),(1716,9150666051479267508390),(1717,12802603403636021887036),(1718,626472622208528154501192302766),(1719,114852565094406981922807837),(1720,9298240006267967209642),(1721,8560226109434778157191),(1722,9150688575523980214422),(1723,6715326496793754263686),(1724,8892389116999019921579),(1725,1139543208688459933),(1726,124806650757288),(1727,98967590600871),(1728,9150566931049000927325),(1729,7859263338288086687922),(1730,9150404784419448447030),(1731,1099011914909573335),(1732,133605361377415),(1733,990912328102273181),(1734,9335169527061367193780),(1735,1040418382992457758),(1736,11437499272096421175318),(1737,6641602569793717756041),(1738,98967590600782),(1739,72846340961481334390857926),(1740,98967926169768),(1741,1139547611097522345),(1742,3039519),(1743,981870484633411611),(1744,86446239585456102966550542),(1745,75264524642109965081100456),(1746,9335137995815923720368),(1747,132506990543021),(1748,1008893188151312417),(1749,1094495120404390089),(1750,11437373169657520111647),(1751,128105185681579),(1752,968389380619190406),(1753,11806208974138932191257),(1754,94911671576630870917136428),(1755,41875225666782005104206695762565955729),(1756,13282160193960348950568),(1757,76171255918323485374070989),(1758,14905473674646081077292),(1759,122408351372412926619615298),(1760,123315045737123898500644930),(1761,1058470171944280203),(1762,1324114368828596230),(1763,136905372786872),(1764,1324114368224616471),(1765,56825306493165181198278795),(1766,123705796829329),(1767,10551974491763392094230),(1768,8966099522201434030248),(1769,128658297012282),(1770,8966135553199758000274),(1771,864774697848676383),(1772,9335137990317962666160),(1773,123709823361177),(1774,711652310518341665),(1775,1085497267669303441),(1776,104576695519583047600529439),(1777,1116976276981882958),(1778,1085495068646047889),(1779,15101198369),(1780,9187573055923462873297),(1781,123709286514833),(1782,9335137998015349260457),(1783,130304208887976),(1784,1085494517279613073),(1785,9298275989428407902297),(1786,139103321694361),(1787,1134992874514653262),(1788,1008911880251097121),(1789,8486186877131357364311),(1790,869295894763380881),(1791,12765664863547799822362),(1792,284753715345052498618726211606),(1793,9298140900131283918875),(1794,1139544860841803964),(1795,8043618117555973234715),(1796,128657893679200),(1797,11585046203638290464813),(1798,8855401009271242760281),(1799,7896044216647773003834),(1800,864777999538044961),(1801,8043618171438351753274),(1802,9150666047630171045977),(1803,123705326968925),(1804,9297870667660967288857),(1805,8855148809893817745441),(1806,8486484144393913065499),(1807,138554170458236),(1808,15436873824),(1809,16913318012),(1810,1035907084434268175),(1811,8264843959342521901081),(1812,8486484127351483146333),(1813,792349332072929274772731658272),(1814,1094495670428688586),(1815,131956428505167),(1816,9335137998013873062076),(1817,159),(1818,9150593984536695742522),(1819,981871590654828571),(1820,136355549855864),(1821,9298240006262598221958),(1822,864778000075071521),(1823,7084387477404552478753),(1824,1139544310817661106),(1825,56825306493165181198278796),(1826,8634085138372831223839),(1827,1139531116342124698),(1828,8486367051903113371681),(1829,58034269170230913495998497),(1830,132506251927705),(1831,9335169515515353694236),(1832,74962367019223544285446278),(1833,13872496542762008059929),(1834,9150670557278186627245),(1835,15436562490),(1836,118210990121095),(1837,7084401006901038776476),(1838,133605830647955),(1839,7932820613957418115208),(1840,58035080944080237218766879),(1842,8966135551550222188726),(1843,76473561092630749182853276),(1844,684590028676145183),(1845,133605092925590),(1846,1053963273782313099),(1847,1035948325248606408),(1848,7859263322892843270280),(1849,76171514204273410609610896),(1850,990912328639283339),(1851,193),(1853,1094503367077224661),(1854,309521584070553915114385768480),(1855,309521584070553915114117136413),(1856,968389382095683719),(1857,131953878229050),(1858,16107651130),(1859,123709823377561),(1860,1094501167718375624),(1862,616566985868164850988013240472),(1863,123708481208477),(1864,123709756604576),(1865,118211594559689),(1866,8966171585845403492552),(1868,15704997946),(1869,15705047104),(1871,14429577351),(1872,12765561280206010277919),(1873,9297807599670978142223),(1874,27808651527885493341773846),(1877,8043645194133748531233),(1878,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14542b180ed09f9 0x1be4315855c8ac7 0x364436c8cda8d3b 0x1f4c3bd811919ce) (w 0x137c3e788050f86 0x14ec29f87a28db3 0x228e35588a29cc7 0x54151833315e9)) (q (w 0x103c066814104d6 0x2cca135c1c70286 0xb5466943338996 0x2bd6206840b05a2) (w 0x334e2b38d490ad5 0x208a6a4c32d0b99 0x9ac2054e7983b2 0x4c409b87ba84d7))) (q (q (w 0x4de3b389568263 0x1d9e4a68377126d 0x24c445f87351789 0x26ac0b989489d17) (w 0x375e6eb89589d2f 0xe8274ec48f1835 0x32763bf8a8d193a 0x2b2e12186591595)) (q (w 0x23da05cc0b90f55 0x29dc29447ab94da 0x151c753c10f14ef 0x364453981889d53) (w 0x27e40b984269d5f 0x14ac28284e8884f 0x181c37e44e98a52 0x1bf625985288a0b)))) (q (q (q (w 0x3ac638482af0c7d 0x8ea759c6651315 0x371c4f14eb58776 0x103c75bc36f06ee) (w 0x34b467287a89d73 0x1bac37485e10c3a 0xddc4f184811b8e 0x12061fc893106de)) (q (w 0x1ea629984eb16b1 0x19ac082899d139e 0x1d0c55f81c71d16 0x624535878b135a) (w 0x22fc39a89e50902 0xb2c04183f91c66 0x278c5008b129d77 0x350423e85970816))) (q (q (w 0x19c21883b91d6e 0x18142498e310bc2 0x34642248b0f0c82 0xb2c75d864b17da) (w 0x24c44c58735058e 0x1df458242c787f2 0x32e4302815d1a32 0x2c4c35485170dba)) (q (w 0x38cc45f8735150e 0x1e3c4fe878b0e86 0x2864213899c8597 0xe244f182cb135a) (w 0x38cc45f87351d6e 0x2c3c2f083f91262 0x1d0c325864108d2 0x3012165c78b14ce))))) (q (q (q (q (w 0x10c42498495076e 0x178432586410596 0x184c64842cb961e 0x109e3258ba717da) (w 0x1cd468c82cf1d71 0x278c1678b0c9403 0x28042fb8611059a 0x2c3c2f084270596)) (q (w 0xb2e1fc89310e6a 0x35042f086311871 0x109e2248bed0c96 0x5cc3548b891359) (w 0x283c4fe83a50dba 0xddc205878b0f1e 0x38c41dc842713c6 0x2fb468c84490c0a))) (q (q (w 0x1cd416582870586 0x24c44c58e33117e 0x14aa165c2c707f2 0x267421984278232) (w 0x11cc26c8b9f0c06 0x13fc59a856b0c76 0x5844e789ad1136 0xe94335815d02e6)) (q (w 0x38cc45f8a0f0f7e 0x3a72318c2871316 0x1aa437a86f7054e 0xdc41bb89e30dd2) (w 0x1ebc0c4836f04d2 0x1cd4478878b104a 0xb24318489b8782 0x18c61fc89310526)))) (q (q (q (w 0x23c62998abf15cd 0x3a2c08289ad133a 0x1cd40468bd31446 0x26ea4f1ce33117e) (w 0x1ca44d684691bc2 0x17ec28a84eb0c86 0x42c43c85370a66 0x36b41ac899d020a)) (q (w 0xbac28282cd0496 0x18c424089e310aa 0xfe44988e33117e 0xb2c4f283c1058e) (w 0x273c53381930e86 0xa2163c98b0cd6 0x26745188029887a 0x2345e98e8b020a))) (q (q (w 0x273c1638df110aa 0x279444d87430cd6 0x1cd41fc89310596 0x262c4ee8e33117e) (w 0x3acc3b5803b0c52 0x202163c7ef1296 0x1d9414442cb80b6 0x141607287588903)) (q (w 0x134a318c20d1a75 0x9f451f473593d6 0x8442e9427d8892 0x77c61e45d38b52) (w 0x19c4e9476b86ea 0x5f60be81ae8fdf 0x2f1242ac219018d 0x1a4a41ac119106a)))))) (q (q (q (q (q (w 0x77c6eb4879900a 0x38f443888b51137 0x244e1fc89129263 0x14024a5ce0d1371) (w 0x2b4445a498b8a2e 0x26b62308ae2933b 0x26ee0e980bd1449 0xada145c28b0075)) (q (w 0x314448d49cf9bd2 0x150c087852893a7 0x278e3df852a93bb 0x156a500c51b0b71) (w 0x1eac5ce455b985e 0xb9e173803a8f57 0x219a518ce69115d 0x1e2c2058965169e))) (q (q (w 0x2b8e3a3874313fa 0x2c1621686c71c09 0x17225a7c5410b89 0x13ac65c4b898a82) (w 0x18743444c91885a 0x375e7238c149a77 0x378617983930831 0x222445581d71085)) (q (w 0x10bc3904de98272 0x22e17a808a8e43 0x378244dc13d1135 0x166c1b642198432) (w 0x17e17b805e9bc3 0x36ea0ffc1ff12c5 0x10b44f949639106 0x1636113858c93e7)))) (q (q (q (w 0x321a1e9c1d907a5 0x8346004c878bce 0x36ee1bc8ea89803 0x362120c3470481) (w 0x10b439a40d9883e 0x41e10681068e6b 0x282594c20d1651 0x10bc39a40a183c6)) (q (w 0xe4c1c680088e6b 0x39a62a08ba89c0b 0x2d3a58acb15114d 0x5ac4494e8b94b2) (w 0x381e6cf8e069d53 0x221a751cea31185 0x15cc2c3856d11be 0x198435245878aae))) (q (q (w 0x237e71f89408cc3 0x21c2392c6bd0e49 0x1882713c1ed1c4e 0xfbc7224e3f82c6) (w 0x5cc1fa89469c8b 0xec3348ac50c42 0x15ec6bd88969d67 0xb847228eb31976)) (q (w 0x19a4562825f0076 0x55c4354e45977a 0x1a1c6d786809d67 0x1a06672864d1872) (w 0x6540c8805d0371 0x64667181b280bb 0x22bc4bf81731275 0x93e1278296915f))))) (q (q (q (q (w 0x338e27c831b0d4d 0x27a0cac0630329 0x259204fc0070016 0x2c5446041cb8396) (w 0x1d9e3b3891a9b5f 0x24bc4b0837713bd 0x3ae63408c849d6f 0x195c303845b09a9)) (q (w 0x303a75dc6830d12 0x62215dc0a90576 0x15e44c74ebd86ee 0x3c609180f09d7f) (w 0x2af444383cd129d 0x3b063618ca2957b 0x16e02d8195036d 0x25fa02ec05d0365))) (q (q (w 0x19ac4e84ebf9d7e 0xea43834ec3931a 0x14bc22d84310d82 0xf045e34ec58b9a) (w 0x18f46f78642978f 0xf0418389e48c87 0x22e24f2c3a5074e 0xea45cc92b0232)) (q (w 0x38cc4984def9a26 0x25640f7884a9d8f 0x254a0f8c1f11126 0x11a25ec961097a) (w 0x2b5468e404788f2 0xb9469d4ec98ca6 0x1afe35f88f29a77 0x331407282330d4d)))) (q (q (q (w 0x2f9c23c85330ad6 0x190a479ce2d09ea 0x12ec6e04ecb8d7e 0x1632766c5c50b92) (w 0xe8c1d080570536 0x4b609a812c9d9f 0x1c2209ac44f065d 0xcbe5f284310cae)) (q (w 0x3b4616f82e319fd 0x290a769c3ef1261 0x3ec0be4a43891e 0x26c01f803c82fb) (w 0x4e46f288bc9dab 0x102c30282cf0cf2 0x2aea204c6dd0812 0xc1c1eb425984b2))) (q (q (w 0x19e61e68d4c87af 0x22a457d84091a99 0x21fc62888a707ae 0x1e5459988b318fa) (w 0x2e6c41589fd105e 0x206c4608573117e 0x29c44618a9304b2 0x35361f58dae8813)) (q (w 0x22a46a686790811 0x2a4c40d88c107ae 0x31444538259117e 0x29c44618b331166) (w 0x96655c8c7d10fe 0x3aca204c3f51ba5 0x7144878e25020a 0x484206878b0e86))))))) (q (q (q (q (q (q (w 0x395c55c81391b3e 0x4e6335886a8243 0x2444629854713da 0x1d7452f83f903a6) (w 0xee41e883450242 0xe1430686c30e0a 0xb3c17582e91afa 0x11947618e55158e)) (q (w 0x1c2c41d80050892 0x17845ad8a711232 0x272c01d864b190a 0x164c2d285a10b52) (w 0xba63e5855c8243 0xd82090c1211399 0xd162d483ef1a42 0x16a41a283ef1bd1))) (q (q (w 0x2c0c1b543458076 0x27621b5c24308c2 0xf464af892d161a 0xd060ac834102a5) (w 0x221a2d0c669112d 0x367c49f816318aa 0xb2e16580c48cf3 0x29c2385cbdd0385)) (q (w 0x168444647cb8c2e 0x22341df89528b43 0x24740f1883e917f 0x24663348cd8921f) (w 0x21ba4f6c2e51bd9 0x26444ab89af1ca6 0x32d45e288849323 0x22f40ec8898958f)))) (q (q (q (w 0x28c65188952961b 0x28225eec34317dd 0x1d1c3e185290956 0x1712504c7430fb2) (w 0x103420585c7026a 0x1d0c39f878b0fb2 0x311209ac3bf0e8a 0x2a9626f8c17154a)) (q (w 0x21ec42b8d211379 0x7ce0f581ef03e6 0x2e2a5f7c6531d61 0x2502622cd41093a) (w 0x224c45a895907a6 0x123419f828c996b 0x3972146c0a91422 0x2c0473c4d4d8bba))) (q (q (w 0x36c45c14b01877e 0x16ac2034d9f89da 0x1a062028680880f 0x224a077c0ef0dd1) (w 0x1ff445a4db183d6 0xfd449b4de5924e 0x39563a689f91ca7 0x207c2e486770dc1)) (q (w 0x25944888e550fc6 0x5244b346778076 0x25f43708677096e 0x39543f1881f0b92) (w 0x226c48889650aa2 0x219c48e810b0b76 0x6c02881748293 0x70c06683591b22))))) (q (q (q (q (w 0x1d3439d877b1466 0x1aac67786df103e 0x172425b8a3f12ce 0x226c2a888d112a2) (w 0x394a066c10b0b76 0x19de085877b1b22 0x1b8430280cd0979 0x19dc3f1881f0b92)) (q (w 0x24744b285510292 0x219c2dd889b1222 0x5262298506819b 0x234a066c0cd0075) (w 0x24da25ec1230256 0x322459c467799f2 0x32265ed8b329137 0xa32677c66512c1))) (q (q (w 0x30ac642428d8576 0xa0c4364c2b8c96 0x214c0f188bc90db 0x243c4534e5392c2) (w 0x210c7268a1c921f 0x78c7268832943b 0x3a8250eca1d03be 0x336a72ac4df0db2)) (q (w 0x38c451f4e5d8d56 0x330424d85669d43 0x36ae6d584f509aa 0x49604c812503a1) (w 0x3ac60c489f113f1 0x103c20582cf1621 0x3ace26385d49623 0x3b5e60a8de903a6)))) (q (q (q (w 0x22625edcbdb1d21 0xaf4748c88d0cca 0x1bc215ec401182a 0x1bc63e387bf0f2a) (w 0x67276cc6651119 0x1a920cec6750cf6 0x1bfa33acbeb1062 0x1ba233dcd7f1afa)) (q (w 0x13b435e85330cc2 0x34ec01d46618862 0x2d6c2658e889063 0x3a262168e889a77) (w 0x14ba749ce931535 0xf740074bcb9796 0x1c942974edb87b2 0x17d473247258862))) (q (q (w 0x17d46714edd8a5e 0x26d276ec52f1dba 0x22418f4dfb9bf6 0x1f7a044c1c70386) (w 0x373276fc57317be 0xccc2ea4ee1842a 0xfd41634ee38ba2 0x3b960d5815a858f)) (q (w 0xd62163c2c71229 0x29b4578491586f2 0x37645894ee791ee 0x38c65f68e309dd3) (w 0x3bae15b861104c9 0xee4718ce310891 0x3bbe2558a7c9ddb 0x2e2a778c08d14d5)))))) (q (q (q (q (q (w 0x1752779c61104ca 0xfe44804ef5843a 0x7745e94ef787da 0x3bee42483e89df3) (w 0x21da77ec16b1111 0x3c064358eff8cca 0x2442781c3f510c9 0x1fd44334f0598a2)) (q (w 0x219c1f588648feb 0x2442783c3cd078a 0x4e44394f0987f2 0xec42768e928273) (w 0x82c42e4f0b8b9a 0x1d345c08bd310ce 0x1a92105c1d30f2a 0x125c0c51b0a2a))) (q (q (w 0x184c6cb4f0d93d2 0x14547868c811666 0x1fd26cbc5cd0a5e 0x1a243fac2cf14c6) (w 0x1fd60e987f494c7 0x1b741fc83ef1221 0x1bcc415803b13fa 0x18143fa86870c8a)) (q (w 0x206c43d86ab14c6 0x216c4378005058e 0x365c21e8c7d1666 0x17342ea857303a6) (w 0x35723fac13910fa 0x1aac1f788671e12 0x21ec163857f03a6 0x3bc2531c86110fa)))) (q (q (q (w 0xec1fa88651e12 0x16fc100886710ba 0x74c2e58a6310b6 0x1fd4268883310d6) (w 0x7bc5ce45cb90fa 0x218c3a68ef7025a 0x4146b783d7105e 0x216c299803b1e06)) (q (w 0x172c2e885a30a2a 0x13444198b5b10f6 0x4b643e82c70fea 0x15fc1058f071a9d) (w 0x3bc467c886483df 0x16fc100886710ba 0x20cc43581ef10b6 0x74c43e87f509a2))) (q (q (w 0x1aa429981050ba2 0x301c40d879d06de 0x4b609c812d1b8e 0x2f9c73a850510bd) (w 0x21bc59984eb0a66 0x13142658b5b025a 0x338c691412d8fea 0x2fcc5b78b6116a6)) (q (w 0x13b429989930bba 0x4e43fa8b5b025a 0x7be2c98004825b 0x3b1407383670639) (w 0x390427682510a66 0x7bc2e683b1098a 0x35d2100c12d03df 0x21d45ef8b13039a))))) (q (q (q (q (w 0x27b403641cd8cd2 0xec43a8bdf0e5e 0xe240e682210cd2 0x155c6418a710762) (w 0x21ac100812d0756 0x217a036c0a70272 0x39d42998be701ca 0xec426284eb1922)) (q (w 0x73609685930b9a 0x21d432584111135 0xe2443583ab0cd2 0x7346418a710762) (w 0x1b409682010272 0x1734268883310de 0x4e40968c8314e2 0x1b67808201039a))) (q (q (w 0xb1a096c58d0749 0x80621981cd9a16 0x82e2ba857711b5 0x218443883fd1bb9) (w 0x131666582c686cf 0x2482284c509058d 0x26322e5c83f011a 0x1b23fac857011a)) (q (w 0x164c2b5485b8216 0x1a9e35382c690bf 0x21863438bbb1a55 0xb1a44dce95058d) (w 0x36740e441a7834e 0x72608c8173195e 0xe52523ca47058d 0x298e726885b90b6)))) (q (q (q (w 0x2f6a5a9cbd5058d 0x2dbe1b08de903a6 0x25845eac4d10ba9 0x30546f481d3152a) (w 0xadc152867a952b 0x2a540ec82bc97b7 0xa040ad42bd9526 0x121624289529997)) (q (w 0x96652f82590e51 0x37a415e81d317a9 0x1bf45e242bd982a 0x1f8c3ec874d0f7e) (w 0x2a3434e46fd8232 0xd9c634469d9546 0xd9c4334a5f821e 0xb8c7308ed086cf))) (q (q (w 0x77c4194c6985be 0x78c42e4833906e 0x2ffa419c83303ea 0x23ba41bc5dd118a) (w 0x1b145bb48ef82e6 0xdc47674d0b8b7a 0x2e32691c269060e 0x28240e384b3095a)) (q (w 0x34ae0868543171b 0x1dde25f877717a5 0x1afa550caa1058d 0x243446046bf8bba) (w 0x13d627a82c6921b 0xb1a18ac315058d 0x1b0c16346c58d8a 0x1a8e35182c68d87)))))))) (q (q (q (q (q (q (q (w 0xb1a350c6a1058d 0x177416346a58d4a 0x1b4634686d08bbb 0xb1a2f1c68d0bc5) (w 0x1a3428046998d32 0x1aee35d82c68a03 0xb1a360c6c1058d 0x13c416344ed89da)) (q (w 0x13ee27d82c689e3 0xc8a27cc4f9058d 0x1af416343238d1a 0xc6e18d82c68d7b) (w 0x17822edc68d0bb5 0x1a345a645e18d1a 0x2d8e5b182c6969b 0xb1a60ecc1d058d))) (q (q (w 0x30ec1634c0f981e 0x16f62de82c69877 0x3202602c68d1809 0x17041634c818d1a) (w 0x280e50182c68b83 0xb1a051c0a3058d 0x2d8416342038406 0x2e0e5c182c696c3)) (q (w 0x206a61bcc37058d 0x239c163481b8d1a 0x320e3468c8291cf 0x11da4f4c9e9058d) (w 0x1a341d644778d1a 0x29863468a60875b 0xb1a08dc68d0235 0x1a341d748299052)))) (q (q (q (w 0x2ce63468b38875f 0xb1a1b6c68d06d9 0xa541634a15942a 0x333666682c6852b) (w 0xb1a67dccfb058d 0x23fc1634c7398e6 0x2066346881891ff 0x1b3a03ec68d00f9)) (q (w 0xd7416346cf8d1a 0x34de69b82c686bb 0xb1a69ccd39058d 0x2e4c1634d039a06) (w 0x2ffe5ff82c69727 0xb1a6a7cd89058d 0x1a344914d5d9b0e 0x347668e82c69247))) (q (q (w 0x36325f9cbf3058d 0x33241634d878d1a 0x1a603482c69993 0xb1a485c90b058d) (w 0x2a416345b58b6a 0x284650882c68153 0xb1a6c4cdd5058d 0x31bc16343318662)) (q (w 0x359e6b382c698df 0x35d2407c80f058d 0x2ddc1634d758d1a 0x129634684a496ef) (w 0xb1a4b1c68d12c5 0x1a3473943198632 0x35b63468d6c9b1b 0xb1a6cbc68d1bc1))))) (q (q (q (q (w 0x141634d9d9ca2 0x375673282c6800b 0xb1a6eece7b058d 0xab41634de19c5a) (w 0xa9615282c6855b 0xb1a66accd5058d 0x1a341c5469f8d3e 0x1e76346879c8717)) (q (w 0xb1a66bc68d19ad 0x2aa41634dd19ba2 0x20ee41d82c69553 0x1b4a23fc68d08fd) (w 0x343416346d38d1a 0xed61da82c69a1b 0xb1a2c2c585058d 0x11c416349cf939e))) (q (q (w 0x262e346898a88e3 0xb1a15dc2bb058d 0x23cc1634e2d9d92 0x390676082c691e7) (w 0xb1a4f2c68d13c9 0x11c163448d891a 0x338e67182c6808f 0xb1a728cecb058d)) (q (w 0x35341634407880e 0x19d633a82c69a9b 0xb1a392c725058d 0xa341634d3b9a76) (w 0x367e6cf82c6851b 0xb1a730ce6b058d 0x3bc1634dab9b56 0x399674482c681df)))) (q (q (q (w 0x105a735cedd058d 0x3c2c16344178d1a 0x2e065c082c68d1b 0xb1a0f7c1ef058d) (w 0x2f6c16346618cc2 0xa7614e82c697b7 0xb1a41bc837058d 0x1afc1634d0b9a16)) (q (w 0x1afe5408842858f 0x2522540cc890e51 0x360c6bf4c8984f6 0xddc73f4d838a02) (w 0xf1431783a49ce7 0x32317c16b0afe 0x1ffa171c2e305be 0x64c6c847ff920e))) (q (q (w 0x39ee74c89078f16 0x1c2438386570d99 0x1b365458c1e8caf 0x22ea545c6651275) (w 0x247273fc89703b6 0x95c3004e8987e2 0x355448e42578886 0x10bc23983ac9d2b)) (q (w 0x11cc2cd83ac9d83 0x290c37a43ad885e 0x3a52521c6ab1736 0xa9c38e4ec583ce) (w 0x23cc5be471d8dea 0x124e6f084f50926 0x3a52764c2091d29 0x7546524e9583f2)))))) (q (q (q (q (q (w 0x49a0eac88503d6 0x7ae0e880bf00ee 0x329664a8d211d91 0x75665281d510c5) (w 0x24740fc8d07124d 0x754652886307e2 0x7845aa89269d97 0x218c0ea8ecb114e)) (q (w 0x243a0eac1d3194a 0x75664a81d51abe 0x357c48e81d91935 0x3b942e74c9b910a) (w 0x824655891c994b 0x32ae0e98151024e 0x33cc0f582091239 0x329465580ff0342))) (q (q (w 0x74c05f80c500ee 0x74c0ad41eb9936 0x32ae332892e994b 0x3b2e3038d5f9242) (w 0x326c0f58ca50202 0x25404c88ca83d7 0x7ac07d8ec90133 0x232a0f5cc9b1916)) (q (w 0x329603180e5005a 0x7ae0e981eb02b5 0x232a764cc8b0411 0x54c07d81a1024a) (w 0x326c03b81d3024e 0x4040d58cf4824b 0x24740928ec88343 0x7ac64d8079070e)))) (q (q (q (w 0x326c0e98dcc824b 0x33d615983e8870f 0x2f41fb81cf1c86 0x824093809502f2) (w 0x7540e98401070e 0x7ac0a381251936 0x2f465281ae812b 0xe341c98cf3195a)) (q (w 0x51e0a38c9b03a6 0x24720e7cdcd0411 0x4940f58147012a 0x49476580be812b) (w 0x74c04a81530202 0x2640e741479936 0x2540a980fb028e 0x31a04ccc9b03a6))) (q (q (w 0x26448e8cf31d96 0x2540a983410202 0x25664d81d3024a 0x355448e809d0411) (w 0x326a04ccc9b1916 0x2cc2eb409d9916 0x30a059c04518fa 0x31fc21882b30936)) (q (w 0x1a9433a83470d7a 0x354c60b412597d6 0x1ba44998c611736 0x2494687812500fa) (w 0x7fc03b857309fe 0x4a4093811f004e 0x744082814d028a 0xf3c48e820918b6))))) (q (q (q (q (w 0x24d40e983b9195a 0xfc0228c9b03aa 0x249c04c80950086 0x372c093407d813a) (w 0x74c62d81d1028a 0x26404a803f1936 0x3b14453407d80fa 0x1f604e892700fa)) (q (w 0x355403e8c95121d 0x2560d0815280fb 0x77445381f51d11 0x175463e84cd107e) (w 0x218c64d81d30ba2 0x3a54493409980fa 0x1f603e88630132 0x1f448e89110311))) (q (q (w 0x2761dc840a8133 0x229a08fc3f51235 0x496013807d156e 0x24ba093cee1107d) (w 0x24aa094c92b0cc6 0x16542e641479926 0xdbc0c489348343 0x73e03e8dc70712)) (q (w 0xb3c2058eed1269 0x73c14789110132 0x24920e7c91d00fa 0x2f4c511810516a2) (w 0x246c0e7878b0e86 0x105c1fa85bf0762 0x19a4496814700fa 0x3b842e5883f11fa)))) (q (q (q (w 0x24bc7268c95114e 0x47a0e8c9210cca 0x51c2df83b1039e 0x393447e8669125a) (w 0x308a08fc665125e 0x165440d8925062e 0x1d0c3c5811f0b52 0x74401380af17a6)) (q (w 0x51c03e8e4d10c6 0x24bc77085cb107e 0x325445389210cca 0x74654686f4823f) (w 0x1e2c19d41eb8f1a 0x7fe2ca800483eb 0x273c1528d6718fd 0x19a4495892d11fa))) (q (q (w 0x357c08f89210cd6 0xcee77085ca8413 0x3254453807d1446 0x1df409343479236) (w 0x9c27a856b02ba 0x165464a88a700fa 0xcec4534127823e 0x3934655433b992a)) (q (w 0xcec0e380af070f 0xd1c49281270a46 0x248464a88a700fa 0x2641c38920824f) (w 0x82409387430f16 0x7fc2df40999236 0x16f44954127823e 0x19ac26c85a3125a))))))) (q (q (q (q (q (q (w 0x218c63c85d10cd2 0x9c332892f1c9a 0x3b8441f85cb024e 0x229c3778099042e) (w 0x824499811f192a 0x85c5aa40999242 0x2645aa8934824f 0xec40e7892c8677)) (q (w 0x24bc495878b0cd2 0x2f4c05084390e86 0x24440578317024a 0x148c19d821110c6) (w 0x20fc490891b00fa 0x32544538ee10b96 0x24d42d48127123a 0x24ba050c2090132))) (q (q (w 0xee416782d91c62 0x24b43c5840b051e 0x249451186690e86 0x1f448885cd0926) (w 0x172c41f89211236 0x247464a88a71dc2 0x24d408f85a9024e 0x28401382090132)) (q (w 0x26449a85a91bb6 0x2861fa84da8133 0x168204cc0c10131 0x3762060cac50af6) (w 0x49615d8d1d0566 0x49e54386591aad 0xe3a0e7cd110075 0x37840138bbd1a8a)))) (q (q (q (w 0x2d6c660860503e2 0x32c434184b70c0e 0x1aa40e78aa11776 0x2cbc1ef82b3055e) (w 0xd3409387090b22 0x19640928659186e 0x826267868a824b 0xabc2f08b0f1395)) (q (w 0x49432c87091092 0xa3e0e78127824e 0x74c1d583fd1829 0x301428b8b7c862f) (w 0x2eec6cb8a87165e 0x49c49182b30cb2 0x2444571433b824a 0x2a0c0138bc502ae))) (q (q (w 0xa44041802519d2 0xff41668cb90a5e 0xd34123839d062e 0xf541dc84a50486) (w 0x17dc2fa8cb107ca 0x1aa434182af0c7e 0x365c21885170a3e 0xa3c32c8ee91776)) (q (w 0x49c49182b30676 0x3642012c03b024a 0x2b1474c8cdb15d6 0xe740138155020a) (w 0x49e121834d048e 0x1f144098c171321 0x297c6c887790326 0x74c09388df0ff6))))) (q (q (q (q (w 0x28a2093c34d004e 0x94093428f87ca 0x49e0e983ab094a 0x1964491828f1809) (w 0xc5e012828f885a 0xc440f884c9164d 0x196412386d10862 0x7cc44e433b894a)) (q (w 0x38cc60a41f392ca 0x147c188c311068f 0x196409383170676 0x49e0e983ab094a) (w 0xeac25286590621 0xa3c09386a903a6 0x49e0e980250756 0xa3e12383d51b0d))) (q (q (w 0x18fc3f785f7116d 0x2b546588d191596 0x49c49182b3055e 0x49e32c828f004a) (w 0x2182188c3e5068d 0x2892177c65905de 0xcee17783179c66 0x73a1c3cc250b61)) (q (w 0xcec17883870dce 0x1c143608709004a 0x1b0427081270cb2 0x49c0e986590e0a) (w 0xcee71982bc824f 0x49e09383e507be 0x74c1d583df0621 0xe1e0e983aa8623)))) (q (q (q (w 0x196449180050e11 0x49e01281270622 0xbc40f38e311d35 0x49c5488a251b5e) (w 0xeac719834d05de 0xddc596431183a6 0x74c1d581f3182a 0xc4409383df07ca)) (q (w 0x49c17a8346824f 0x82630d820883e7 0x19641048be50b21 0x49c17a81f3062e) (w 0xb846d141f3870e 0x3232104c2431a82 0x20446bd4311974e 0xbbe1ef82ee868f))) (q (q (w 0x250449e899f1151 0xd340138887127e 0xe264368156870f 0xe766d68cdd1151) (w 0x5ac41183bf01c1 0x26a444b895f128e 0xec6968408879f 0x22c65f43df8bc2)) (q (w 0xfde32c866b0076 0x24c4e886690115 0x208c1b8837306ee 0x1e0450788050f16) (w 0x23944e083bf1642 0xfdc70e889512ba 0xd1c0f982990dde 0xf7c183802505de)))))) (q (q (q (q (q (w 0xfde77e895687bf 0x3a8438484cb1451 0x18441db88490bc6 0x2502104c6590412) (w 0x1c0c2b98da50b8e 0x27f452b86dd0d52 0x24dc205878f0f26 0x1a0c302894d0ece)) (q (w 0x124e75489a28813 0x283c52b8b210b8e 0x6f2252c78b0f26 0x255c44485c702d6) (w 0x6f6252840b1c56 0x1e7c1bb816b135d 0x1f8c3918b2107ee 0xd340de8a910b8e))) (q (q (w 0x12dc20485731b4a 0x248c1dc82b31962 0x941a38209051e 0x19640f982ef07be) (w 0x27fc205416b869a 0x26344a981bd8dba 0x1afc36e44a58dda 0x27f46d0877d0fea)) (q (w 0x2c843c287810e96 0xec1fe82911c6e 0x1a0c3028ddf094a 0xacc65884b70812) (w 0x82414789230772 0xbbc1ef8025068e 0x1aa41a6865903e6 0x21e2265c16b165e)))) (q (q (q (w 0x2c8464287810bb2 0xff41488e371c8a 0x12dc20483070076 0x248c1dc82b31962) (w 0x19640f982ef051e 0xd1c1ef820906da 0x2cbc354834d004a 0x1aa425284cb02d6)) (q (w 0x1a0c302816b165e 0x82449183b90566 0x9432c834d07be 0x5ae177834703e6) (w 0x22a0dec3770379 0x6f474d408b8cd6 0x181417781f3071e 0x21841578aa10d06))) (q (q (w 0x8260b58659039e 0xa3e32c8cb11a39 0x2e047168d430639 0x126c07785b10bbe) (w 0x350415d86bb051e 0x1964123834d0412 0xe7c0b58347004a 0x204462140ef9022)) (q (w 0x196467c894d037a 0xbbc33b80ef03e6 0x22c4a2420981de 0x3474147c84907aa) (w 0x5ac32c80ef0412 0x102c25b8a5a81df 0x250414787670d0e 0xacc1ea8659126e))))) (q (q (q (q (w 0xe8c5e683f68413 0x1f741c7872313fa 0x15cc10485c70fc6 0xbf425b81f305de) (w 0x1a0c30285150d4a 0x140138a371542 0x1a1c24d85b11596 0x1c0c48482b3068e)) (q (w 0x3bc35480250cb2 0x3792147c34d02d6 0xa3c54884931c66 0x1a9417e8005004e) (w 0x1a1c24d85b10a2a 0xd1c01282090566 0x242432c87030ae6 0xbbc0b580ef0d52))) (q (q (w 0x2842147c34d03e6 0xab43c58e2b06de 0x15cc10489a31126 0x24241ea86590e06) (w 0x32c41568bce8523 0xa440458895134e 0x15cc104828f1092 0x3bc35487031212)) (q (w 0x7cc0128659069a 0x22e0b582ef068e 0x73a077c83b0575 0x5ac04580ef1b4a) (w 0x2d6c34340ef9022 0x30ec07787090566 0x22e0b5808b0cb2 0x29c45ad8b23039d)))) (q (q (q (w 0x1c1428d816b1a3a 0x196404583b90e12 0x16c424d8da681df 0x1c24382851b01de) (w 0x941a3808b0772 0x191c37c408b8cb2 0x1e9c3aa874f0786 0x99c22680230876)) (q (w 0xd5c6e4835481df 0x73e333892a82d7 0x1140e9860d1a7d 0x8265b48aba83e7) (w 0x7cc325828f9bf2 0x7ce4988a2517ca 0xa461788079018d 0xbdc156c61f0d11))) (q (q (w 0x1140f98291001e 0x28944988be50c0e 0x3120f9c5ab03a6 0x181c5eb8465014a) (w 0x1c17c83ef065e 0x3a159c3e10016 0xaee0aa838d0726 0x1fc07d81af01ca)) (q (w 0x75409382b31b52 0x7cc1f682f507c2 0x2c0e985ab0b5a 0x10c4022885480ff) (w 0x1a920f9c2f90c0e 0xfac44382b39caa 0x331409180e9111e 0xbd444e800b000e))))))))) (q (q (q (q (q (q (q (q (w 0xbbc07e82ba85df 0x7cc28d85971122 0xbbe00585730102 0xe1a18ec2f91559) (w 0x48c3a883eb0566 0x268c4de82bb198a 0x3f428a851b0b2e 0x389c17781f303b6)) (q (w 0xc7404080070ae6 0x49c00581d3196e 0x30541f681d505ea 0x2a9435242b380fe) (w 0x1d441f583870a82 0x22cc0828cc50246 0x145428d85970576 0x21fc0f681f301fa))) (q (q (w 0x20415980f3116a 0xbd40ea8127063a 0x1fc60a8cb707da 0x15cc0e980070016) (w 0x381401f815a80ff 0xe341c9800c81e7 0x56c1ed8d9281fb 0x3cc3c480fd0832)) (q (w 0x11416542b38a3a 0xacc303843103e6 0xbe403f88b503da 0x49c0e98cb7063a) (w 0x30541f681d505ea 0x34141815a83db 0x1c0455a83db0d06 0x1f2207ec0fd0832)))) (q (q (q (w 0x347a159c8e303b6 0xfc0f98be9005a 0x389c07e80810566 0xc740ea812703da) (w 0x32dc1f682f505f2 0x20603f81d3182a 0x1dc725802d0c61 0x74c66f80c50356)) (q (w 0x24c4022808100fe 0x3f65128c5f144a 0x1dc0a9812b11c5 0x2ebc0ca41278356) (w 0x3fc1a081af0256 0x2ca417b86e307c6 0xa442cf812719be 0x3f40e98931008a))) (q (q (w 0x1fc2188a250c0e 0x39dc04085ab0b5a 0x4ec33f8d72824f 0xe0c1a08d3f0c1a) (w 0xa4403f82f70dc6 0x7560e98081008a 0x1dc0a9802d11c5 0x75466f80c50356)) (q (w 0x24c402281d3024e 0x10c4512860701fa 0x2042d585ad00fe 0x2ff405240fd9cee) (w 0x3140d580771a4a 0x181c0228c5f018e 0x1fc0e98a251262 0x16ac2d680fd0862))))) (q (q (q (q (w 0x7a203fce770102 0x6ec1b08e27010e 0x2060dd8e2714e2 0x2042d48e771261) (w 0x3b1c040ca510376 0x7e46d840878b52 0x2946b28958814b 0x38cc1b040a586ce)) (q (w 0x32da040c081010e 0xd12043c1f107e2 0x202043c0871c66 0x3052043c0871a36) (w 0x375a043c0871cee 0x39c2da40fd90be 0x24b2093cccd098a 0xed46ae41cf839e))) (q (q (w 0x73a0eac127098a 0x353c66a88cb1862 0x131418d84f5167e 0x353c47f41e9824e) (w 0x7a20c6c127031a 0x6360ea818d16c2 0x51a0eac66b1255 0x636626818d0bba)) (q (w 0x3bac6e3827518fd 0x7120f4c2a50dfe 0x1edc0478bc114f6 0x1e8c46d8c750e36) (w 0x24d20f6c113022e 0x140c2c08431094e 0x172424484b703da 0x23244948b4f1772)))) (q (q (q (w 0x9c2ab807d123e 0x7b62ee8405031a 0x192c61b83110861 0x2ffa0f8c5dd080a) (w 0x1b6c60e8605085a 0x13645bb86a903e2 0x1f743df89fd0a4a 0x24cc54481ed0fb2)) (q (w 0x63401385dd03d2 0xdbc0c441e98b76 0x24bc0f481d483db 0x293a0f4c91b0cca) (w 0x7ce325890b0d76 0x7c40f98acb00e1 0x1c632585930e12 0x1c449a832711ed))) (q (q (w 0xb543bf878b1cf2 0x1d143a182cf05a2 0x172c48e877d07a6 0x3b8c540821d107e) (w 0x6ec057807d1252 0x5840c680270226 0x32ac48d8099110a 0x333a038c1e9124e)) (q (w 0x332419e80071a5a 0x10c42788b8316ee 0x9dc65584050c26 0x24ac2ee81cd1406) (w 0x9c03884330872 0xdbc0394071831a 0x1a1c25b86e90b8e 0x1fc41e440738ae6)))))) (q (q (q (q (q (w 0x247c4948dbf1b0a 0xbac62241e99266 0x24ec6e38e8283f3 0xc1c1b787671cae) (w 0x229213bc35b06b2 0x1aac5e442918cca 0x279c6dd894e854b 0x307a159c93510fa)) (q (w 0x299c3e187d9189e 0x1b3464c42bb8f9e 0xaec2ac84a9095e 0x295472e42bb89be) (w 0x2ef42a0838e8597 0xbd6452898085df 0x371c60383430cf5 0x26f217cc2e505c2))) (q (q (w 0x24646ca43118fbe 0x102a18dc25f05ca 0x30b4209431d86ee 0x2af459b8966864f) (w 0xd1e4128796868b 0x103a1aace8b0639 0x15045ca436d94b2 0x392c471438786ee)) (q (w 0x149c53f86e0873f 0xf0e70489b4876b 0x186030806b0361 0x2582035c20d142d) (w 0x205c20643c983ce 0xf6e4d089e687ab 0xd161a28abd126d 0x24e2066c0cd1155)))) (q (q (q (w 0x18460a43df87ea 0x1584687406183a6 0xfde280800487d7 0x1b7437086ab07b5) (w 0x102619b8d0287b7 0x2452209c49b1709 0x4640d64439821e 0x5240a141ad83b2)) (q (w 0x25a20a4c4890282 0x5fc0d9443b8cd2 0x2e741ef444d89fe 0x46439e87c70e9a) (w 0x134410a85d487bf 0x1f340d0896c8927 0xfd425a8939096e 0x77477c87490f62))) (q (q (w 0x216c2498845011a 0x107420d8e4d10d2 0xdc409641a1883e 0x1fe473c83bf05a2) (w 0x1dfc3c5895119a2 0x2bc43a2874307de 0x75c1fa893902c2 0x60008971011a)) (q (w 0x57459984eb0ad5 0xf7c099896d12d6 0x254443483cd0172 0x87c10d845912f6) (w 0x377c344844903a6 0x13441758df10baa 0x6844458001108a 0x2e621d8975083e))))) (q (q (q (q (w 0x13ac35486ab16ed 0x181422c897b037a 0x1a24343844912f2 0x4b621d89751716) (w 0x334c08285730615 0x181c27584ef0a66 0x4cc434812d096e 0x6ec1f78951077e)) (q (w 0x24e40b082eb03b6 0x38fa096c88b07ea 0x76c096896d0af6 0x442280b912de) (w 0xf7c4b5843b1116 0x2e44b7888b03b6 0x15e41438a748003 0x10c44b683c119ca))) (q (q (w 0xfbc5f9812712a2 0x24e420f85dd0b82 0xfbc4a8412d87ea 0x62469187ae8343) (w 0x1c8c1f789510782 0xc1c34b88090f2a 0x107c4b88421025a 0x25bc1fa8939069a)) (q (w 0x4b621d89750172 0xf7e32582f91a81 0x103c18e82cf1dd9 0x13c0de441d86ee) (w 0x2fb430283b917ca 0x13e32586831c62 0x13c1618b171541 0x25e420e878b15b2)))) (q (q (q (w 0x192c1f7895107be 0xfd449c812d12f6 0x10ec4ba841f0842 0x79c0d040018002) (w 0x107c2108b16825b 0x2e2c4bc41a19272 0x25ec4a886071d7a 0x17740f883ef16c6)) (q (w 0x24e450c896d0342 0x2edc175815d07ea 0x1e543a68803108a 0x20d43e387c1011a) (w 0x44b581190e7a 0x106c05c896f025a 0x25a421d8975083e 0x10c428d88f28003))) (q (q (w 0x17742e084051aba 0x600089028173 0x445683fd1205 0x4b635e86e88003) (w 0x44b9866b12d1 0x25dc33289688003 0xfe448f40018002 0xec2000c9030002)) (q (w 0x170a0d0c42d0b26 0x2e7c2b543df8ae6 0x231450a441b88e6 0x10b45c18d370d3e) (w 0xea20fca030bba 0x2d02210c1cd04b6 0x2fcc6728431000a 0x280c0e683f50592))))))) (q (q (q (q (q (q (w 0x10ee21085dd199e 0x2c664841f09f9 0xb246378ce508fa 0x177466781cd07ea) (w 0x107e628843b0842 0xcf437586530b79 0x2c4550825506be 0x9562ee8ce50862)) (q (w 0x16f21afc6fb0b99 0x954664835f0a6a 0x20a40058d8909fa 0x116c22e843d08fa) (w 0x33946378aa10862 0x1ba212ac41f0bba 0xd7612a86bd06ba 0x197c121862717fd))) (q (q (w 0x31bc2768bfa8843 0x954216841f19ca 0x329c101443b8bba 0x2e0c678833d0c2a) (w 0x10ec2ee86a104aa 0x284664420386ba 0x14cc6b4862706d2 0x80c32f84210486)) (q (w 0x2e0c2168ce51542 0x10ec1ae85dd04aa 0x17746728c6f1a86 0xea44f583e68143) (w 0x1c1c12885d10822 0x28458786530d82 0x2a8412a8b8316c2 0x1b0473340a18bba)))) (q (q (q (w 0x135c2188d07043e 0x17342e8825108b6 0x1bec00288288407 0x17741d9820316c2) (w 0x107c328864b0142 0x2e0c5a3835e8407 0x177432882030d46 0x69c2e64203883e)) (q (w 0x177410181a79872 0x69e2ee81a68407 0x2fca10fc5dd1a6d 0x31cc10f88370766) (w 0x1774216842f1706 0x2840d386390406 0x87c5f181a6843f 0xfcc005829684a3))) (q (q (w 0xb0419e84db1b12 0x31cc68a882904e6 0x10ac058845d087a 0x18e4101841f0bba) (w 0x87c05081a70562 0x185c53440a184a2 0x23c0b881c4834f 0x87e002828c8407)) (q (w 0x70a128c6070d0d 0x1054427425598ca 0x27ec0e24273930a 0x1b7c3578c86852f) (w 0x1b2c21842b18dc2 0x2e7c30986008583 0x2f9c221826f1892 0x15b4650818e867b))))) (q (q (q (q (w 0xd7e72c843086bb 0xda62d785150a65 0x22aa1d4cb790385 0x20cc433884303ba) (w 0xfce41889cc8767 0x1302208c1730751 0x1ada20ac1fb06da 0x107e00085770aea)) (q (w 0x2162210c5dd1725 0x7840ee89bf1dc2 0xca21dc8c31c32 0x367c2de445d8bba) (w 0x124e2ee800b09f2 0x24bc4ef8ebd1291 0x2d62253c9e112c2 0xa4c01d44a99cc2))) (q (q (w 0x13062ee84a919ca 0xb2412e8243049d 0x39ac3538d0d062a 0x8bc27c8ce30632) (w 0x12a4672845d0982 0x1ad4245424f8bba 0x171c4be844f0a76 0x1d143a18a8d0fb2)) (q (w 0x2f7a12ec0010af2 0x1b0c5bb43199856 0xf9415f444f9a16 0xf966fd8996857f) (w 0x122e5c58d311699 0x1d1c3e184ab13b9 0x172437e8a928953 0xc6618c8eb88983)))) (q (q (q (w 0x1eca1eac3d512c1 0x9fc0aa44cb99c2 0x9fe07d82111cbe 0x36f212bc61904ad) (w 0x121c02a82ab0e32 0x66c37c80d50032 0x2a340e18b5f0aba 0x1e343a18a670e7e)) (q (w 0x156000857f0f16 0x4ca06acc51125d 0x22f41f789611912 0x2edc299899a8337) (w 0x2c3451a87850e96 0x3940ae83ef12c2 0x22640c388bd01da 0x62c4a4830702fe))) (q (q (w 0x2a044294187925e 0x386c0ed81d71372 0x25820c5c899117a 0x353412f42ab87de) (w 0xfe40c34487939a 0x22f20c3c4870076 0x16544dc44879c66 0x133645e818b03c2)) (q (w 0x1a9428d8cd51399 0x15ac59f85b501ce 0x262226dc4fb030e 0x38342e284870dfa) (w 0x13ec0c3856b0ae6 0x121e49784db1336 0x22f45e284ad1311 0x284450086e889c3)))))) (q (q (q (q (q (w 0x33b409a8961072e 0x15cc4e288ed1132 0x4d600089b91292 0xdbc1cb818912c1) (w 0x2784022815b0a07 0x391c27f80fb041a 0x15ac3a1878b026a 0x13ec0c38b3f1292)) (q (w 0x56c3ca8502826b 0x8343f189e1008a 0x171c72384ff01f6 0x4d45db84e119da) (w 0x26e445e89490ae6 0x61c2b584db1336 0x1ddc4c4413589f6 0x46409a885309c3))) (q (q (w 0x26e42438e33117a 0x13ec0c3856b0ae6 0x4d649784db1336 0xbf45468c190d49) (w 0x4645ce87ab0e8a 0x1d741cd4487878a 0x2d9c18a83f108c2 0xe6e35286e90dca)) (q (w 0x1e541f883fd07a9 0xe6c35486f7105e 0xf1424388bd0096 0x217c599889913c2) (w 0x15ac2b981350b2a 0x266c4a484fb030e 0x2a3a025c92f09b6 0x79c4298961008a)))) (q (q (q (w 0x21dc4dc80fb03ca 0x62c26684ff0b2a 0x12c0e98e33117a 0x12e27d81870ad6) (w 0x56c0738a2f0d49 0x11407d82130c62 0x84e1738418826b 0x14a437085f301dd)) (q (w 0x1efc54689fd0872 0x1bf435886b30ef6 0x1f8c3ec87db0fba 0x13341bc8b4f1cd2) (w 0x4642b989c511da 0x1382077c001117a 0x21dc09a885303ca 0x166427f89e101de))) (q (q (w 0x61c2b585731c8e 0x4644ef894909f6 0x38544dc899b117a 0x282c5a740ef89b6) (w 0x3bc44c818b173a 0x61c2b585731372 0x4644ef894909f6 0x3be26d899b117a)) (q (w 0x22640c5848713c1 0x25242b9859510be 0x391c4f04135917a 0x79c1aa8c890782) (w 0x4d44dc80ef12c2 0x61c2b58573117a 0x136c4cd894909f6 0x24bc0258e3313be))))) (q (q (q (q (w 0x21da025ccf918a2 0x26e40f3899b1a56 0x22640c587aa81df 0x77c7574135917a) (w 0x66a173c3750216 0x48c299439b99da 0x2560598094878b 0xae404a8c410ad9)) (q (w 0x8442ca81b30362 0x8744b0409581f6 0x164c3bf85d1146a 0x4d45ce89e10e8a) (w 0x2ce45e88990316 0x2cc2ca87590129 0x25667c8949030e 0x2584429808d0ed5))) (q (q (w 0x26246948217042a 0xea059c92f060e 0x21dc0598ced0336 0x24bc1838119012a) (w 0x12c67c894918a2 0x28ca04ac99b117a 0x24bc26084a9095a 0x252c0f0896107da)) (q (w 0x22f44c4887701de 0x2582059c9b91336 0x62e0f380ef9cee 0x15ac76084f30861) (w 0x1cbc61f419b89fe 0x2d3437283430b3e 0x66c21686170dd6 0x273412f804b030e)))) (q (q (q (w 0x373c5368a34843b 0x2734608821c8573 0xfbc4b082b91132 0x252418389b91c2a) (w 0x266c08c804b19f2 0x12b4260404b8076 0x46450481e7038e 0x12b45328528843b)) (q (w 0xe3461f43d58956 0x87415544398726 0x266c45e89890096 0xec04a80b31372) (w 0x12ac1ef856a8097 0x256293852909b2 0x13fa025c04b01a9 0x21dc497839b027e))) (q (q (w 0x15ac29983c50262 0x12c27b89cd0076 0x38cc67c81870016 0x4c648388228097) (w 0x2f1209fc12316a5 0x97a0c3c31d13e2 0x12c10ec9cd0142 0x3a9473b8e528557)) (q (w 0xaac26f8c8b0ae6 0x314449781191356 0x38cc45e8cf91292 0xe6e10885d10096) (w 0x9fc02484630ba9 0x266c09180499cbe 0x1c1088c8b0736 0x174420b89cc84ff)))))))) (q (q (q (q (q (q (q (w 0x33e44a4439b8556 0x24bc42d85731d4a 0x21dc42981dd18a2 0x137c71988bd04fe) (w 0x26ac155839b1336 0x77677085d10096 0xe6e4a48e9718d9 0x85c4b0837519f2)) (q (w 0x216c0ee81d310ee 0xaac628892f04fe 0x7760258e33117a 0x25241f7827b1641) (w 0x22f40ee8add07ea 0x1d143bf804b1c66 0x77456e81c3042f 0xec71988bd0096))) (q (q (w 0x9fc58680ee84ff 0x3aca077ce3303ba 0x266c42d81050436 0x38cc45e80ef0232) (w 0x1df410b803a81df 0x2624077885303ae 0x12c0ee8add1132 0xaac06a8e33117a)) (q (w 0x3adc08c825481ab 0x2782077c961125e 0x26ac2b98579051a 0x1364752871683bb) (w 0x103c523832904c6 0x258414c82fd0816 0xe5c61f8dad0ffa 0x1234508899906de)))) (q (q (q (w 0x1c7c08c89c511da 0x2edc3a1878b0e8e 0x192411c825c842f 0x1e8431587f7101a) (w 0x27845d18483066a 0x252c29f853b042e 0x1f640ee85c50616 0x1d143a18aa3151a)) (q (w 0x26e44d589c5176e 0x436b899b0232 0x26e402580c90316 0x22f4489892f01aa) (w 0x10c0ad418b9c66 0x2f620eec20f01f6 0x25f42b989e107c2 0x2edc3a187d90b8a))) (q (q (w 0x267c44c885303ca 0x36dc0728154842f 0xc541a586c30d8a 0x85c0ee8edb187e) (w 0x267c44c820f01f6 0x3544dc818b1c2a 0x244c497804b1356 0x77671988bd1336)) (q (w 0x55420c80e50569 0x83c07d81dd07ba 0x62c70a899f1132 0x12c4d580d51372) (w 0x22f44cd8913125e 0xcac20f41dd9c66 0x1f6436f85c512fa 0x1d1c3a1844b13fa))))) (q (q (q (q (w 0x2edc53e8b970ffa 0x2f9436a42178232 0x1a94022825d8a36 0x39407580ed02a6) (w 0x214c03c81b9035e 0x10e476d821703ca 0x7741b78393071a 0x3ec4ef89c5041e)) (q (w 0x62c70a899f1132 0x12c4d580d51372 0x22f44cd8913125e 0x79c10b41dd9c66) (w 0x24bc4e289611d6e 0xde410b420f93be 0x83c0ee887703c2 0x266c0c589df1c2a))) (q (q (w 0x22f402589ab138a 0x24bc06a89b91c66 0x114420f418b9226 0x1b842e2897d0656) (w 0x1d0c4fe87d90dbe 0x70c5cb8bb10e8e 0x77427c846a83bb 0x26ac06a89b913be)) (q (w 0x38cc45e89c50096 0x83e0c58913125e 0xde410bc3c510ed 0x62c27c892f041e) (w 0x62a107c91313be 0x22f40f08877027e 0x83c06a89b91c66 0x83c1e289f6841f)))) (q (q (q (w 0x83e0c584f901aa 0x139c55184830ab9 0x70c385830b0e8a 0x7842a5854f0af2) (w 0x48c523887713c2 0x324299810501ce 0x38cc45e89ab138a 0x13e429180d51372)) (q (w 0x326107804b0316 0xee41f0813312c1 0x25f42b989e10152 0x1d0c44c87d90b8a) (w 0x78408581c311d6 0x13e410780c9042e 0x26ac489892f0316 0x26e471988bd0096))) (q (q (w 0x429e40a981aa 0x35600087128193 0x1c62001c0010005 0x438d40e78002) (w 0x83e0008c028317 0x10a210bc0010f35 0x43d0427f8002 0xad600088da8557)) (q (w 0x1c32185c0010f45 0x438843158002 0xcd600088c68653 0x7f21a5c00118e9) (w 0x452041fd8002 0xf860008dbe87bf 0x32a1f7c0011b81 0x405a40cb8002)))))) (q (q (q (q (q (w 0xc7e000831e816b 0x35a0bac00102e9 0x428340d78002 0x9ae000826a882f) (w 0x182220cc0011cc5 0x4766441f8002 0x22600080888853 0x82a21cc00115fd)) (q (w 0x4521420b8002 0x6000814888d7 0x19e20a4c1971c0d 0x7943bb44838376) (w 0xfde1fb8d0e890f 0x16a0edc1db1c7d 0x28746f4405b8016 0x1e742b3448d944a))) (q (q (w 0x3af44ec44a99036 0x276c496895f128e 0x102c1ab891c8983 0x14ac3e387950ef6) (w 0x136e047818a899b 0xad2270c4f50ad5 0xd5c3568309062a 0x11b60f3846c8613)) (q (w 0x381459544e79186 0x2f417982ed11f6 0x21644b3803f00f6 0x26fc39581e503ce) (w 0x10c45ae88c303a6 0x39840e98a6f1cb2 0x13ce5a9843b10fa 0x13cc5a98e9f14dd)))) (q (q (q (w 0x13e60e98b5c89e7 0x13e4461846d137d 0x10c421f8a6e88db 0x29ba071c10101c6) (w 0x54c218802b09de 0x14dc29980e30c62 0xae23681d30e56 0x74c01584c71de9)) (q (w 0x79c77089be8057 0x230c015896707f6 0x14c2015c43b10fa 0x118c22d8e5f0a02) (w 0x3bd42ca8c7d0b46 0x227c4b389bf0b7e 0x21640eb81e303ca 0x13cc21d887d0056))) (q (q (w 0x2cd2015c8c303a6 0x1a3c1ab40e38306 0x17220ebc3770dbe 0x29c2fc81fb06da) (w 0x7ee1038ee283c7 0x81e30882f90915 0xdb6566866b19d5 0xfee72b8bc71c45)) (q (w 0xe1472b836d1985 0xfee1fd83848877 0x15e1d080570745 0x77c4dc8c8b10ed) (w 0x22f45868e5303ce 0xfc3dd446d92c2 0x8340aa815901f6 0x386070840c8917))))) (q (q (q (q (w 0x25846448ced161a 0x42c1cd44c79292 0x2c6c2af44f386ea 0x70c08281c50962) (w 0x143c61789ab1312 0x2c843c2874b176e 0x214a27cce971292 0x2d402680850916)) (q (w 0x23b40e281c3020a 0x24c2f689cc8917 0x1c5424587451006 0x27141b7837306ee) (w 0x21dc74b830711da 0x32241de83bb09e6 0x18a427c83c10802 0x35842e244019292))) (q (q (w 0x1e4c3df8a570a4e 0x15dc20b448b8f16 0x17142e48453002a 0x1ce452b81430282) (w 0xd5c5d880510ef2 0x14608581e1187a 0x172400a81710001 0x50c0e18a330b8a)) (q (w 0x78439c874b14ae 0x1a3c5d240018216 0x9fc18781710aee 0x1cc4399876d062a) (w 0x5c067851301f2 0x7840a1814108ae 0xc2406b40158656 0x5c400d857708a2)))) (q (q (q (w 0x70c51985c50b92 0x1cdc39d87430fc6 0x1b841ac832b002a 0x440e877915f2) (w 0x15440f0810b00a2 0x16ec1fe8ed28003 0x1eea00ac03b027a 0xc5a00bc8d70cca)) (q (w 0x3022028c5bb1cee 0x17642ee8caf09be 0x35e2ee8cc8819f 0x7da07cc3c91179) (w 0x12cc0e4409b8136 0x17742ec8119019e 0x360c1dc8a52827b 0x14dc2978b3d029a))) (q (q (w 0x259c183813d004e 0x541b381e7126e 0x1764129807d017a 0xfe41fa85dd0646) (w 0x3aac32786451a32 0x17dc341863501c6 0x30c2678293059a 0x15c404d81d300ee)) (q (w 0xec33280f905d6 0x38cc02885bb1bf2 0xc1c1e08be08283 0x22ac45488c315a2) (w 0x38c037815d0282 0x1a0c68c86450c6a 0xb341fa85dd0bee 0x133c14983f900fa))))))) (q (q (q (w 0x74c2b880770186 0x14401d82eb0136 0x16ec6fc866501f2 0x349c2fe406f9c66) (w 0x30c0378dc31872 0x26c0e9857100ee 0xec33280f905d6 0x14471985bb1bf2)) (q (w 0x1be4577827680df 0xda41dc810509ce 0x1ac0d786450ae6 0x370c5848c39190a) (w 0x1bc22285fb17e6 0x132426786070202 0xb34061807d0496 0x392c149807707f2))) (w 0x15c400a836703a6 0x3e4175809b07ea 0x37e401d80510cca 0x37ce330b76)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,164713282907300581937537245383196120678425),(1,1805962143481282566),(2,121510666362994),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,6509830169),(11,131951194357894),(16,846849518089030855946956030024),(18,1139543211574140983),(19,14362787926),(20,8892371093253386739894),(21,76170259447324546872344609),(23,127008760782983),(25,127008761372807),(29,174),(30,53199119357155448965939336),(32,7416311777694326096007),(35,8670956121169920614514),(36,4564074523401344310263866176176262),(37,131956093378672),(39,5132046387853694033956232042569760),(40,9664471073),(42,3579439764158967585178246059538173872339894287),(43,1414163272303001611),(44,2332739577330310856690096788619295),(45,4462669911486872341406305186078859),(46,4462669911486872350414054800654482),(47,8892371075658583056529),(48,554663636010172039685301428257),(52,986406527370879090),(53,66496713050082214595928203),(54,123709487775768),(55,71032915162892919624179745),(56,4766908530817115286564888622915607),(57,41377170873507231264878560947940589600),(62,12214255649),(63,9335137991967364071457),(64,139103053217825),(67,1139532212364083233),(68,963203790936997240536834424849),(69,139104395567159),(73,4125806661722910743014263376384913609589063714),(74,7140254997666629847310661516386326),(76,123707273224246),(77,475421871420022898149661876257),(78,1441255788969918496),(79,86871284777103),(80,1058472921126355058),(81,9335020892325443477618),(82,1008911880117485601),(84,1080944732324888602),(87,963870386419859479),(88,127008761258150),(89,8855446079355464384624),(90,14351814606019314769930),(92,8892389116448727556210),(93,1121523315976626377),(96,1053962170041901149),(100,14942407690241203429452),(101,309515236545769524621889232925),(102,5030619471559233061865463296565312),(103,4766938253766190357717882698653718),(106,1787947744971800582),(107,71032915243979706371031154),(108,2028471242300489109506482273075206),(109,916177787583101432530488442964),(111,8117414157133615882380),(112,284745856294081232413839851546),(115,1823976541990764550),(119,41210936123061253803760776063729524762),(120,64987511238522682488291475),(121,58337017197027276717432967),(122,1139544862318485692),(123,10884029392041627942946),(124,8855301933377975492641),(126,76472638710391065552306209),(129,64078972100324597892792456),(131,596734554919356978718689050764),(132,5050916748228279694518374927663136),(141,981902930294153331),(142,118477903405421912725274630),(143,1013409982253522998),(144,139103657795805),(146,9335137989215363416119),(147,8338914727845095194738),(148,131956831862838),(150,136903493353586),(151,1585388571379499040),(152,284745856257174233466464870422),(153,2398346975798534291481),(154,4868320570371933720248125938352150),(155,8043645194137707954209),(156,15436283928),(158,4766938253766190357722830500978719),(159,118207768846450),(163,15436529718),(164,981886975428763675),(179,1121528814205796553),(181,93702598165047054264844328),(186,222846737750257574251306500102),(190,56826413324833400894414988),(195,299607786041985620508739362830),(196,11806479192865622130720),(197,1841990940500246534),(198,986406528108871734),(200,5111711971772808855189187672096916),(201,3383607),(202,8043618172539877081231),(204,138554572243023),(205,581898015048859899945064489075),(206,37783101264017565484982304),(208,1139543211977171145),(210,542278793642921171429886263318),(211,75264155572101810371231896),(214,26296534919090934823247901),(222,36574286156377732552253472),(229,9150593972440189042721),(230,1058472919313989746),(231,128658296979510),(232,1878069771875745852),(234,126456051654710),(235,7626953570371634206016490975977494),(237,3579082731498452017181),(238,1349350269887736214376938461898709597021224982),(241,623959260079304414858322509841),(244,4192877687674215211631825992392432482469347382),(245,1445724207648178236),(246,11806749441829015871520),(247,1139543211977138290),(248,9335137998015349612658),(249,9335174030111171895410),(250,1855580357618270240),(252,9187564043224904753297),(253,1085491219952558233),(254,299613227610234533879222730786),(255,1013431426622922866),(256,1058472917166080071),(257,10551947481160811274251),(258,127008023060630),(259,623997044324473767414258073715),(260,8634085138376321261601),(261,14315123814493904920648),(263,1012721393541430119660534218762),(265,869298094524858513),(267,1787984033285242952),(268,869298093518168209),(270,131956496613490),(271,1139547609553887346),(273,76473708761182573486997692),(274,792729752825061391),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(288,66499000712079526019022982),(292,194620672491619),(295,1058472920454709362),(296,1085497266796888209),(298,19647258430245742634549270),(299,1121523315238051975),(300,72846082387277389140992030),(302,9150688563978101489821),(303,1966314),(306,1044962122311319761),(309,29233222134314316329594321042099601097795785900042),(311,127008022642823),(312,136905372278937),(313,86446682253294318181933082),(315,767580859659285786415587442710),(317,8855301932278463569979),(318,1139543212648169641),(319,1805998431794724936),(322,9335137998014275797193),(324,1342130966025822218),(325,15772000427),(326,139104932823154),(327,1053965470993203233),(328,963853890725093465),(330,990912325082046578),(331,19647110820264355939172366),(334,16107987058),(338,37783396492984790827851801),(340,1414190210337841178),(341,1824012830304206920),(342,1085481872895901865),(344,511804786755282129721090455014657052999714),(345,5111781294601472406989464989786182),(346,1747451636638908488),(347,1121528813870252205),(348,29318849468124207614500886),(349,309519770017741720812610314319),(350,105563720744993),(351,76473265746556739791331473),(352,1121531011081502901),(355,1121525515335147634),(357,2535600816705977789725482202652727),(365,136904701452472),(369,810745251450986635),(371,37783174906860529969782809),(372,1445706064028319770),(375,1117021365481447511),(378,1008923974476439630),(380,1121528813869998255),(383,13651694059682269716535),(389,1837523629186318408),(390,11289920813158069854226),(392,9298276029017134923869),(393,9150422813659485626426),(394,1751918947952836614),(395,123158188392481),(396,1139543212648317146),(397,1053941280730898604),(398,11806461178467179749408),(399,14351832620417824284678),(400,12987052816778924777545),(403,76171514199764864320847987),(404,1769933346462318598),(406,1035951624186159304),(407,9335137985368885264541),(408,9335174026812368273522),(409,1085491220087267537),(410,36272091640008665385730100),(413,12886179873),(414,72846303995929545283813511),(416,815239503753166984),(418,1135012671697158205),(419,1020159315623764066093530308640),(421,15089702383366206349318),(425,1085497268072161446),(426,299610809352780439751368302624),(430,66499000662538279307149450),(431,968390481808662663),(432,864778000343957537),(433,16712007737),(434,9335174027361318961352),(435,1008911879848075288),(437,76473598076213430681436333),(438,1035930179481075739),(445,549957784193497929607120731413282958934050),(449,6752323570481717518472),(450,15436611648),(451,36574175444400187866800160),(452,70426718083504490834690182),(453,1135043453391888462),(455,16644915320),(458,963853886832238615),(461,39881261899389527615064919489227513878),(462,767579045237236939775961128998),(463,67706930159792552986853409),(468,18136064199188913963876374),(469,139104395993248),(470,9335110967620351402099),(471,8670983144970533838963),(472,132506252443860),(473,864778000075456545),(474,36573843362474465589395478),(475,1121528814205984976),(481,128658297323616),(482,118211594100883),(487,38884340917427581238689006064270499872),(488,792356587177400500631468638240),(489,19647221500728248306376718),(490,217903744039531901117022855190),(491,37783396492986988307603485),(493,7626810007714493832351594782195768),(495,33853944816845430664527916),(496,14942425704640249831496),(498,8486511197880870289497),(501,995413179554685074),(503,15053106169082507141192),(505,136904634400937),(507,995415378645115026),(509,623991300118846952941665255456),(512,326710122738502948880034163708071736770591),(514,1085496717980950733),(515,1139527816330846322),(516,9298276030114432458866),(520,27505276271257128777539606),(521,9298244509318241820877),(522,34155733486830477442940945),(524,15052993577442018517068),(525,581898317464849823625718743178),(526,792358098593123057195991621664),(527,23575307942155871548686342),(528,76171477279255116050219122),(529,9298244509318174605513),(530,1085491220019675281),(531,12617964804669589348383),(532,1010265462141132823407404638240),(538,3579060206902842753046),(540,2535548817784198423395765091368994),(541,4665429634035850269335508341833760),(548,1139543212648169648),(550,66196068168295132548989075),(551,9150643533480057020530),(556,8892398125847945208020),(558,1058472920454586482),(559,1121524415823773900),(565,517249969361716922252418954640481151582236),(566,1080969474289303585),(567,2028466290842674116885172300431366),(568,1032495794575179479080858001434),(571,70730278001254219290083443),(573,8892168412026620747834),(575,76473450479738445626613875),(576,1819512526527094794),(577,981886983817388059),(578,864776895596863519),(579,3579082724898160951313),(581,794823699591872109683300106262),(582,8892195421527541555231),(585,623996741871657929922768322674),(587,1067474072664383642),(593,1121523314097250473),(594,614076294640027436117242904608),(595,6490995069910590485377454237941792),(596,76171514199764863850987635),(606,7932964726946336424000),(608,6490995069910369124448569723273248),(609,16107913306),(610,1017933926738837618),(611,4868253730072366973605221719531568),(613,1040449724912812182),(614,31905163512812197951481212663652155414),(621,123615579794298910191771654),(622,1139534415481004185),(624,990912328974418034),(626,7505328435577908255056601729613842),(628,846853145309220564801958363154),(630,118211795902578),(631,118211795427475),(632,120410819158130),(633,39881261899389527615105451885873848345),(634,120410953375858),(636,4868318102952823195200553453092895),(637,120410684416114),(639,121510733349021),(640,981901281160478835),(642,120960977133715),(644,1032479775902164654429017956383),(647,14362820694),(648,71636972158769917806723212),(668,1040449725516537879),(682,129206173704365),(685,1932094823784398874),(689,121510397894811),(695,8117553797862142460051),(696,864778000343506977),(706,623997044324487282061497999474),(707,542278794823679445675146977338),(710,32040223802813787805122570),(712,1139543211641249949),(723,70728027169676516144496746),(729,1040455773166362759),(730,120410952876146),(731,309521584070553912365539541018),(734,76171477279255118197964914),(741,819734300642762767),(745,1139534414742790297),(749,1062974317032202355),(750,129208120270962),(751,15705358563),(752,15436898419),(753,15705333875),(764,1134986279256858705),(771,132505379938449),(773,72845455256526777952116878),(774,139104060121269),(775,13282160193960348811304),(784,29319845736435318991872026),(785,8782716688776668839248514517295126),(786,623996742093032377856596467912),(791,940939013525403961419945697309),(792,7416298266895443984529),(801,1058470170803470504),(810,1058458625931321514),(811,9335137989766931775669),(813,1085497268072161425),(816,9187446934790850691186),(822,1819515829223211086),(829,9187564043223227007144),(832,1085496717980836020),(838,8892366595152122929266),(844,134705409843314),(845,1085494517279621265),(846,126035128862779262621941786),(850,134154512908402),(854,13872496542212319518776),(860,66497856869815823421882521),(861,139104933027954),(862,136905641074802),(871,9150688572223633391731),(873,1135041810433212531),(876,859166961513258265664530341919),(881,1008905284121591904),(883,76473450484245341574242449),(886,1116998272918601785),(888,849264650346164774728439889952),(894,106690950599804599530684447),(895,1121528813870399654),(901,27808651527870649867649046),(903,13651153631026661179442),(906,14315123789751604543522),(910,67964488909673283996701188193312374818),(911,3449143),(912,1085496718383653069),(913,3547451),(914,75264155635162102235725938),(916,123709823328401),(918,3481873),(919,1139539913106366621),(922,131955691233437),(924,3514649),(925,3547417),(928,139103321710749),(929,3383583),(933,3514655),(934,3547423),(935,14499591230488700059682),(936,14362001441),(937,14794739135668052885538),(939,3187043),(941,3186983),(944,3187015),(947,9150449853955188408377),(948,277328793864097631546246447120),(949,2398324455051618361358),(952,9298240006267967611082),(953,36574286156372784414244886),(957,3547447),(959,3416379),(963,15436824666),(964,711649014735487006),(970,3547457),(971,940931153109499728499986358304),(972,9187564045425672847533),(974,9298280541963484291187),(975,9150404801458388541468),(978,1035926881885814886),(980,1040451924875903126),(981,37781108803955435071840278),(982,3383631),(983,11806479192865622065184),(984,3481935),(986,11806461178465904492561),(987,3187027),(989,1080944184179867760),(991,3383639),(993,3449175),(994,3514711),(997,9335174025712856998109),(998,27506087995559712257204238),(1000,837771247731761298),(1003,1116991675178483832),(1008,1053922586415644778),(1010,3579064710499651502097),(1013,86441406191729420733243409),(1017,1121528814004502732),(1018,1116971880478400527),(1022,26296202859679909463449626),(1023,37782326473739374294351901),(1024,1860050425496748082),(1025,3416435),(1026,3449203),(1031,10604134430),(1032,16174686381),(1034,708168201471382084932696539167),(1036,1135044010866090099),(1037,9298280541963484373107),(1040,1450155),(1041,11806208973589243494429),(1043,1139539913106604205),(1048,136905372598441),(1049,711652313672458273),(1053,9335174030110500823154),(1054,37783211921949166198521888),(1060,1121528813870096557),(1069,1013393482733314071),(1088,76473708761179823500034248),(1089,1139539913509396685),(1101,8634089656823047585906),(1105,37783396492986989851140125),(1111,981886983951990811),(1112,529893348768457662137108791310),(1115,96768433111182),(1116,8486322015906839584791),(1119,864776895597092923),(1125,819735405792378934),(1127,837749804301860922),(1129,864771402066083904),(1132,104576695600647841765384221),(1137,1008886590141939808),(1139,1062978720179503218),(1143,94905288935630121780789279),(1144,72846451587902580582596758),(1149,1135006073687965820),(1154,12618117929806504124441),(1158,9150296712870456139806),(1160,1116998272919207993),(1163,1558366973212639306),(1169,9335169526508390031475),(1176,1008911880251703329),(1194,132506251952285),(1201,8670987648570161209459),(1221,1103501769634365555),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1230,9298167939323516395550),(1232,9298167937122211668057),(1238,1080992018707652811),(1245,554655172533157426116802183201),(1253,1917158),(1254,1966310),(1255,9187564043226246914162),(1257,12482723894),(1259,1085466478256726161),(1265,1860034480363323414),(1266,777502511240898437642916806682),(1268,120410953269362),(1269,131956496572573),(1270,9335137998015349252265),(1271,16108011694),(1273,126458670014677),(1274,11437373169657520209951),(1276,10551947470165694996502),(1278,3449209),(1281,1058473471284658290),(1282,3088737),(1283,36574286124865180886564896),(1284,710606902247952746125117874198),(1286,36574286084320138514333728),(1287,3383611),(1289,594245071879327059109264850984),(1292,86441553801713007995387935),(1293,708131022280062442320593084447),(1295,118210788794503),(1296,16108011627),(1297,10551947470165694996494),(1298,1008911880251637793),(1299,131955691233424),(1301,11437526296992653131814),(1302,11806479192865622130736),(1304,864778000074915873),(1306,11584848044704326213661),(1308,2629947),(1309,309514328670813196232205615135),(1310,8154325639884241059904),(1311,1139543212648366288),(1314,127558852821175),(1316,1139543212648317130),(1317,19647258394216945615552526),(1318,5050916748228279694518374927654944),(1323,3514721),(1324,2892097),(1325,1445708812874547232),(1326,1139544860908806325),(1328,1135044009322422387),(1329,8892344039759516262423),(1331,3383643),(1332,9187523489386238115992),(1333,309512515282083774287235506190),(1334,2580767),(1335,1134987379708313724),(1336,139103322218696),(1337,2629943),(1339,284752808613717738307371589654),(1340,16926990787607296603275286),(1342,26599578080272879938953242),(1346,1062978719373934731),(1347,139103053766856),(1348,9150593984536427307062),(1349,12483174458),(1350,3416445),(1352,9150593972441799458873),(1353,16107421726),(1354,864778000343236641),(1355,16107700288),(1356,29319845722916825407553568),(1357,126458267320520),(1358,34758831188952601950732314),(1359,1121528812528042168),(1360,1062978720179241074),(1363,62870636662092568835793031),(1364,139104932921458),(1365,9335137998015349203089),(1367,1085494517078286505),(1368,130306826453197),(1369,986403230916870298),(1372,15436333086),(1373,15704768542),(1375,1085496717511073962),(1376,9298212941231439749181),(1377,19647110820264355939139598),(1378,15705260122),(1379,708156714351824009264122552334),(1380,12986944727088460570656),(1383,128108541436114),(1385,8892371089404626256008),(1386,129206173802669),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1391,1116998273120780461),(1392,7084382987553988771984),(1394,921139219441970303187357958226),(1395,986406530055766216),(1396,2332704912893443004169322554933270),(1397,3039543),(1398,7674750867052342616200),(1400,10551803340134145040398),(1401,206716307021912),(1402,7870367244415686452791706793541649),(1403,8043744286519219970071),(1405,9298275992726473170974),(1406,9150639008432972570679),(1408,19647221536763092773609498),(1409,1139547611365736648),(1410,1139547609620979900),(1411,26297162157915291007500302),(1412,129207784136843),(1413,8892393616199057277072),(1415,1139543212648317098),(1416,792352958149339777467081490464),(1417,1139544862318485724),(1418,7084369466306188484638),(1420,66498483964537087903039633),(1422,139102986403957),(1423,139104060407989),(1424,11585073225236054728730),(1425,1085497268072218825),(1426,66196547657538609962229900),(1431,139104597278893),(1432,1058469622188712090),(1433,123709890977992),(1434,986399382491603098),(1436,76473708734155476956676211),(1437,990912328974876819),(1441,9150670557827942711496),(1442,7084401006900703273116),(1444,8302025743299048464534),(1445,121510196510920),(1446,1135044010866016371),(1447,12987052816778924843040),(1451,986374640459890766),(1457,1017933926604423282),(1458,1139544861244612796),(1459,16712106153),(1461,1085494517749383337),(1462,10551929440923711389721),(1463,8302021227051413110817),(1464,1085494515601842257),(1465,309504657042854804172140847118),(1466,127007620407462),(1467,1099007517198532722),(1469,544759813427198308464242081834),(1470,1053963273782313164),(1471,16926990841650492131688462),(1475,73752592532275843088703636),(1476,12987052816778589241376),(1477,1121528813870252208),(1478,240186967199484584104573526038),(1479,132505110650929),(1480,113647919311233919278841905),(1482,36574175444400737622622240),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,14020088512500852293692),(1488,131956831895610),(1492,36574286124867380446691360),(1493,16174686377),(1494,284752505349182113926925770781),(1496,16926990841650492131721238),(1497,26599578134303431016497166),(1498,123616834470152191827386402),(1499,10551929453568162258970),(1500,12987052816778052313120),(1501,132506990485680),(1502,15705309280),(1503,127008022667399),(1505,15906644173),(1506,10551929453568162258958),(1507,37782916774043986778521632),(1509,9187577554025263587538),(1512,1121530463809020113),(1513,10551893412126692392977),(1514,132506251952273),(1517,9187564043225106022514),(1518,139102986379445),(1519,1139543212648267957),(1522,139103053611165),(1523,14430126215),(1524,8154420235271450837128),(1526,1139543212648112304),(1527,1139539913509404845),(1528,139104932823221),(1530,136904701657257),(1531,36574286156395326617550880),(1532,1058472916629209118),(1534,5903647235703502340231),(1535,8671014676764995158130),(1536,62870636581025026764054663),(1538,9335169523761758765171),(1539,136905574195431),(1541,810742502202245148),(1542,34760233285634986286137366),(1543,1139547610761887858),(1544,136904701190297),(1545,64987437370481044064665735),(1546,1008911880251736097),(1547,12618090910408166268950),(1548,1711502556964552764),(1549,277331515939561726010775109666),(1552,309521584070535900715876286496),(1555,287236849089221411937397956634),(1556,995415928602190022),(1558,1135044011469906035),(1559,3514715),(1561,139104932528309),(1562,16913350780),(1563,1139540462795399282),(1564,1062978719844090065),(1565,1139540463198052466),(1567,1080962878159519856),(1570,1121528813870227632),(1571,15101173963),(1572,116009685147786),(1573,8265123235304366096417),(1574,15704965174),(1576,183),(1577,596758433233301074223644999712),(1578,711654509138894875),(1579,72845344589573134576918664),(1580,121510666264714),(1582,8855274888140710928435),(1583,16174686353),(1585,16913399932),(1587,1058466873409249419),(1588,475423383278404302773246763041),(1589,1540340479806816278),(1592,14020088505352482938909),(1595,1666456664415027250),(1597,11806479223652350337056),(1598,123709890822301),(1599,819754099772031030),(1600,981902930495455347),(1601,1040451375120064627),(1603,277330306866150144393750085666),(1607,1085494518957662409),(1608,1139531116678127770),(1611,129206643695786),(1614,126035128903319903525101618),(1615,57128423418805974448898184),(1616,120960977551507),(1617,1139544860908757149),(1619,1044962122311000233),(1620,309521584070535900715809177632),(1621,131953609793590),(1625,70728027219221609805037674),(1626,4543735176413940246811616043212814),(1628,1139531116342476954),(1629,9298212975316300472413),(1630,616564261504849560192244039702),(1631,9150670557827942441133),(1632,1008921229120831632),(1635,1139539913106628796),(1637,8596943934656875757704),(1641,66499000698567076326113426),(1642,8523382168583935721586),(1643,9335169526510873321587),(1644,1053941280395296874),(1646,11437499272096421175334),(1650,129207784546474),(1651,12617969311018801094687),(1652,837756402579759239),(1653,837756402579128347),(1654,8855274911783164182555),(1655,131954280882240),(1658,9298023808194401697969),(1659,26296202859679909463449614),(1660,187),(1661,1121530462801936498),(1662,837768498281513018),(1663,810742502202261534),(1664,864790096045736000),(1666,9298244509318241452204),(1668,1040455773099180166),(1670,1058473471284396146),(1673,1139539913509036205),(1674,1085495068646342832),(1675,8265123232005697019962),(1676,1139543212648366256),(1678,1139547610761625714),(1680,139103321661585),(1681,52174531574135881825911143057186021425),(1684,123709756276893),(1686,1085496717980590253),(1687,990912328102027403),(1689,66496823744058005826723980),(1690,12885426230),(1692,124257230561394),(1693,8892366595151787335794),(1694,9298244509318174744777),(1695,6789217058629136621704),(1696,1121528814205984944),(1699,128658296782878),(1700,1035951623783448776),(1701,139104932921525),(1702,1058472916428152946),(1703,120410952753266),(1704,139104932765865),(1708,616566986052654815771297906832),(1709,9187500967539676381337),(1711,16107618358),(1713,702640713217220636),(1715,9187537021625127215218),(1717,12802603403636021887036),(1718,626472622171607639805522198643),(1719,114852565094406981922807837),(1720,9298240006267967209642),(1722,9150688560678224183411),(1723,6715326496793754263686),(1724,8892389116999019921579),(1726,124806650757288),(1727,98967590600871),(1728,9150566931049000927325),(1733,990912328102273181),(1734,76171514195249168588603507),(1735,1040418382992457758),(1736,11437499272096421175318),(1738,98967590600782),(1739,9335169526510470668403),(1740,98967926169768),(1741,1139547611097522345),(1742,74962293205176722878677106),(1749,8265127751551800180850),(1750,11437373169657520111647),(1753,11806208974138932191257),(1754,94911671576630870917136428),(1756,13282160193960348950568),(1761,1058470171944280203),(1762,1324114368828596230),(1763,136905372786872),(1768,8043744285425212391538),(1769,128658297012282),(1770,8338896710697806643314),(1774,1053963273782337650),(1776,990912328974811250),(1777,1116976276981882958),(1779,15101198369),(1780,864778000343892001),(1781,123709286514833),(1782,9335137998015349260457),(1783,139103993348269),(1784,1085494517279613073),(1785,9298275989428407902297),(1786,139103321694361),(1787,1134992874514653262),(1788,1008911880251097121),(1790,869295894763380881),(1791,12765664863547799822362),(1792,284753715345052498618726211606),(1793,9298140900131283918875),(1797,11585046203638290464813),(1799,7896044216647773003834),(1800,864777999538044961),(1801,8043618171438351753274),(1802,9150666047630171045977),(1803,123705326968925),(1807,138554170458236),(1808,15436873824),(1809,16913318012),(1810,1035907084434268175),(1812,8486484127351483146333),(1815,131956428505167),(1816,1139543212648005808),(1817,159),(1818,9150593984536695742522),(1819,981871590654828571),(1820,136355549855864),(1821,9298240006262598221958),(1822,864778000075071521),(1824,1139531664151781490),(1825,56825306493165181198278796),(1826,8634085152670979055647),(1827,1139531116342124698),(1828,8486367051903113371681),(1829,58034269170230913495998497),(1830,132506251927705),(1831,9335169515515353694236),(1832,9187537018878160076914),(1833,8855301933380123099169),(1835,15436562490),(1836,118210990121095),(1837,7084401006901038776476),(1839,7932820613957418115208),(1840,118211795402866),(1842,126458267345010),(1846,1053963273782313099),(1847,1035948325248606408),(1848,7859263322892843270280),(1849,309521584070553915114050027549),(1850,990912328639283339),(1851,193),(1852,11806208973589243486237),(1853,97024930938033243708383254),(1854,309521584070553915114385768480),(1855,8633787881006215995425),(1856,968389382095683719),(1857,131953878229050),(1858,16107651130),(1859,123709823377561),(1862,616566985868164850988013240472),(1863,123708481208477),(1864,16107405340),(1865,126458267320529),(1867,8855419042361449373723),(1868,15704997946),(1869,15705047104),(1870,277331515939638287204440408098),(1871,14429577351),(1873,9297870661063897899023),(1875,284752808613717738307371589657),(1877,8043645194133748531233),(1878,8634085138376321482785),(1879,309519768837001462063827255318),(1880,309512515282083774287235506198),(1882,1000285777286429109445917474850),(1883,9150666030035837517881),(1885,76473450466227096385020080),(1886,96718677800160054364004384),(1887,1135026959375114318),(1888,8670960626972396986483),(1889,16644882552),(1898,435807790716356108556700885127),(1899,7932964729695451136033),(1900,10469908508),(1903,614091105937131996633853861981),(1904,15100780689),(1905,132506252435616),(1907,37781108803955435071840270),(1908,76473561187229983072297136),(1909,9187564043226314358957),(1911,217903744039531901117022855194),(1913,9187564043226314358960),(1915,1499200),(1917,623997044324473749823011897524),(1919,131951596527640),(1920,16107372568),(1922,136352327991353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd440df83a71151 0x1efc1ce84b50a52 0x204c3bd87230f5a 0x1b84234815d103e) (w 0x18f41b78d390ad6 0x39c42a080091872 0x185433e815117d2 0x10cc01a81cb0c0a)) (q (w 0x180c37f85ff0ea2 0x3b5401f83f50b66 0x2a9c3038101096e 0x15c400a836703a6) (w 0x26c12d82cd050e 0xbac03783f900fa 0xec028866501f2 0xd671985bb1bf2))) (q (q (w 0x34fc26c836f0769 0x1d9a071c4ff0ace 0x137c60683b5060e 0x4142a080e31d56) (w 0x2450f80390ea2 0x181430a85f50396 0x18ec31b86831a82 0x1f401a85d90bba)) (q (w 0x3b5426782cd07f2 0x1bc01f8aa704b6 0x3e4175809b07ea 0x74c6fc86650076) (w 0x16ec00a836700a2 0x22a200ace330ae2 0xaea01ac93703ce 0x79c4b340398af2)))) (q (q (q (w 0xbac68c40519186 0x38e1cc815a80df 0x392a0a0cc5100f9 0x30c553814380ee) (w 0x26c2b88e3d03a6 0x19ea0a6c5bb144a 0x54660382710d96 0x6fe71e84ef0029)) (q (w 0x3141668d7904c9 0x72630a825305ca 0x3aac0bf84ff0add 0x150400a8df90072) (w 0x18543a880511a1a 0x10b40df82531bda 0x10c08080e30396 0x38f451282e50ae2))) (q (q (w 0x37e201cc5bb03a6 0x38e72485bb0cd6 0x332c68c40398072 0x11341fa83e8837f) (w 0x7de2168243048a 0x26c0fb847d0071 0x315c08081bf012e 0x289417285710086)) (q (w 0xe62dd81d31c7a 0x74c01c81c901c5 0x38f42dd8a250086 0x4ac0a180bc8073) (w 0xe472f81530136 0x15c471e80430202 0x74c2dd8a2505ca 0x2894303814c8073))))) (q (q (q (q (w 0xab4218409b8b76 0x10c62b80390c0e 0xb945128e3d0ae2 0x2a1201cc5bb03a6) (w 0x317449740e38526 0x5cc31089528287 0x42c5d8414d8782 0x388c3358e28837f)) (q (w 0xd0c60341c99d7e 0x66475f41f79b8e 0x6fa129c4c30af2 0xc72138c30706f2) (w 0x82a156cb211472 0x80c5dc82bb816a 0x23e44e4874b14ae 0x2d40e343098af2))) (q (q (w 0x2b242e382b5095a 0x1b72187c74b14ae 0x1e4c40e840f190e 0x2f7c4a74323861e) (w 0x195a195c5730af2 0x2daa1a8c3e317ca 0x1d8415a42f785ee 0xda617c803a86cf)) (q (w 0xde64ab8173126d 0x27e404883290239 0x289208ec2031446 0xd0216ec2df05ba) (w 0x26a16fc12b007e 0xcdc352409b85d6 0x1b443843298686 0xe9e29681cc866f)))) (q (q (q (w 0x46c0ff43b5849e 0xa8460d411b98fa 0x40c738853283ff 0x48c5438cd28207) (w 0x13d44f485b5087a 0x10609580408793 0x2f216ec2dd0075 0x2bb2062c0c5093e)) (q (w 0x1e42188009087e 0x74c60943e980f6 0xfd42ea8a2487eb 0xfd67198e7703a6) (w 0xfd420bc5d51261 0xfd67198e7703a6 0x38cc73b81d3082d 0x31f40d58040882f))) (q (q (w 0x4041f440418b9e 0xfc16f815902a6 0x105c0958041144a 0x38cc73b81d307ea) (w 0x1042ea8c148083 0x1067198e7703a6 0x25020d5ce491369 0x3b841d94035806a)) (q (w 0xfa649883b386c2 0x74c5128e8f1bd1 0x1042318e331cee 0x24c477083608083) (w 0x38cc73b8041007e 0x38cc73b83b28083 0x31f41fb8e8086c3 0x1c08085d10b2a)))))) (q (q (q (q (q (w 0x74c1b0812b02a6 0xd8409581030082 0x1e020800703a6 0x56413c82dd0011) (w 0x396421880c505be 0x4ac0a981011d3e 0x289460a89310082 0x38cc00381d31cee)) (q (w 0x13dc0bf8568800f 0x104697839e8083 0x31673b8c15000e 0x184c21e860708cd) (w 0x1143328e211372 0x39dc6fc8a251262 0x3e404d803a8207 0x37e451281030cca))) (q (q (w 0x31427f85991cee 0x13fa04dce77182a 0x26c09180fb0c62 0x289460a8931018a) (w 0x3f4015409b9cee 0x2c09184f702fe 0xae73b8c151262 0xea028c051137d)) (q (w 0x10c402280bd05c6 0x19c23a80ff0202 0xe7c2cf807700c2 0x1c0e9802b00a2) (w 0x39dc5128c151262 0x3fc67a402b8136 0x18603b806b036a 0x2fc05e845b1852)))) (q (q (q (w 0x11d45928431008a 0x24c40e9807700ce 0x1bbc73b8a25182a 0x13fc0228e5e817f) (w 0x6cc19c8190818b 0x3ec27b80f1018a 0x1c0e980bf073e 0x39dc5128c151262)) (q (w 0x5fc1cf40bf8dde 0x26c01580bf0306 0xae0038e77182a 0x26e2ca81d30ba1) (w 0x39dc5b740bf8056 0xae719802b017e 0x121205fc11b0ba1 0xaf2062ca930cca))) (q (q (w 0x3c67198e771dc2 0x37a401581d3017d 0x2fe73b8e3301e2 0x126c24f8d330a01) (w 0x2c4c26940f1885e 0x3f6280898b085e 0x2094477899d1735 0x1a544048ad90e46)) (q (w 0x93c26c83070d56 0x23ba081c3c10a66 0x543ba88b50efe 0x35c1bb83071b22) (w 0x40c08281230a5a 0xac62580351262 0x39dc719805100fa 0x134c32781508207))))) (q (q (q (q (w 0x1aa08dc49d0862 0x4ae303881b0202 0x18403281451375 0x134c24d8c9700d6) (w 0x74c61c85db0256 0x289460a80771262 0x48c296839f01ae 0x314408181cb0236)) (q (w 0x116c00384470056 0x38cc05f8e771262 0x3c4076850080c3 0x1e74269842f00cb) (w 0x72c0308533049e 0x305449881d30206 0x314422d8007088e 0x38cc05f8e770056))) (q (q (w 0x39dc05f8df90412 0x35f461c40619c66 0x266408d872f1822 0x1bc39a40f197ca) (w 0x17742fa8c0507fe 0x19a475680f11872 0x1c2238df917ca 0x24c460a8a2508b6)) (q (w 0xac71980bf1cee 0x127432584d280df 0x31443348ead00de 0x18473b8e331bf2) (w 0x2a72030c0bf08b6 0x1741258a910772 0x145416680fd0f3a 0x133c175807d09da)))) (q (q (q (w 0xfe408381730c0e 0x14dc29788b51372 0xec00a8293012e 0x19ac33481ab1d5a) (w 0xd449881d30cca 0x1846fc802b1896 0x3054003839f00ee 0x39dc71980bf144a)) (q (w 0x1bc091853680df 0x38cc05f893100c2 0x39dc67740619cee 0x289430380611bf2) (w 0x1be73b8e33017e 0x3a6a078ce770709 0x3c427780fd802a 0x38cc73b893112b2))) (q (q (w 0x18605f806100de 0x19ac0d5406f9bce 0x1bc71980bf9bf2 0xc1c0a041039cee) (w 0x10c40768b188237 0x48c07d84ef0a66 0x19a43208eac8257 0x6bc19f800f055e)) (q (w 0x14cc0aa804301da 0x3ec09181d31cbe 0x12547198e771bf2 0x31f4218807b0942) (w 0x74c318812b09de 0x2892007c0fb0246 0x39dc0e9800f0092 0x3b5c0918e33000e))))))) (q (q (q (q (q (q (w 0x3e7198e770246 0x16da024c81b1c5d 0x5cc02481cb0236 0x15cc6fc8c4b03ce) (w 0x2f9402880350782 0x40c01580051906 0x39dc719806f182a 0x22d400a8aba8093)) (q (w 0x1bc081800f0092 0x2562024ce771c66 0x1bc007804901fa 0xea024c1031cee) (w 0x1994236407b98d2 0x38cc73b806f1bf2 0x46e3328df881db 0x182c34381950a21))) (q (q (w 0x317c061414585e2 0x320a9c1b1032a 0x5140a980ff05ee 0x1dc03081d301da) (w 0x3054003800f073e 0x39dc719806f144a 0xfa4081802b0092 0x1e67c8e771c66)) (q (w 0x3e2dd8e331d59 0x4ea015c0fb02b5 0xac0ac802d0b4e 0x10c00383ed017a) (w 0xf6466c839305e6 0xae0e9800f07ba 0x10c01581a902b5 0xf641ee8cd90726)))) (q (q (q (w 0x84a015c00f03a6 0x74c03c8cd9071a 0xb6007802b0432 0x3cc0aa8cb30275) (w 0x3fc7218dfd07da 0x1c0e98dfd19b2 0xb4007802b0432 0x300403187e08087)) (q (w 0x364435240498186 0x22ec4a387d10232 0xdbc49681790302 0xfc5fe803c80c3) (w 0x1b7c35480610fc2 0x1f8c3ee877b13fa 0x158c02484b70b86 0x74c72181b90ae6))) (q (q (w 0x15041b7802d07da 0x1c3a8839713b2 0x10c1c68cd905da 0x126007802b0432) (w 0x53c063860704bd 0x336417680490202 0x8640e98043071a 0x10e016800f0056)) (q (w 0x2ba4352863104b9 0x24b41b78397071a 0x5742b1857307da 0x26a408c81551c86) (w 0x5fc07580e51176 0x37c721894702ee 0xb402180fb02fa 0x1c3a881d30056))))) (q (q (q (q (w 0xae00783ed125a 0x784016c3f11175 0xae007802b10ea 0xac42881e50059) (w 0xfc4007402b801e 0x1202015c02b1cfe 0x112c2e4402d81ce 0x160c1f784190a52)) (q (w 0x2f1400d835a8087 0x6e08c87430326 0x3352024c1050b69 0xee418e4061885a) (w 0x1f8c35487950e0e 0x2e3a031c5c9140e 0x17241e886e1096e 0x64c52b878b1026))) (q (q (w 0x1b5c1a68d910ef2 0x257c0158b9513aa 0x2e441e8406f9cee 0x39dc015878b1026) (w 0x33e44a340bd8dae 0x17bc307406f80de 0x29744a38cdd04ce 0x1fc43448bab19b2)) (q (w 0x12244ed82ab0116 0x1aac3028451096e 0x1b8435685c90d52 0x64c4fe8a570dbe) (w 0x270c3c5878f0f26 0xac5ca89d50ae6 0x1722061ce7712be 0x64c52b80bd096e)))) (q (q (q (w 0x2f2063c02b0ef2 0x12dc35485f11002 0x1d6c031870702d6 0xc1c66e82630e2a) (w 0x275406389c311d2 0x39dc4af802b172a 0x22ea05ec325069a 0xec1fe88750216)) (q (w 0x12dc344846502ae 0x18c5ee86570692 0x275405e894714ba 0x39dc4af802b172a) (w 0x197205ec2cf020a 0x281c25b8c53092e 0x2b0426086ab030a 0x91c05e89db1976))) (q (q (w 0x1bc5ca89d50ae6 0x257c18e82a30772 0x1b5c1a680c307a2 0x130205ece770056) (w 0x30c66c808b19f2 0xac5ca89d50dae 0x2f41a68e7712be 0x13043128d8a817b)) (q (w 0x257c0158cbb1582 0x55a063c5731cee 0x31c44087070a3e 0xff445d810b10ea) (w 0x187c14182810076 0x4142b9868916d6 0x1b5c1a683d1059e 0x257c015831d0772)))))) (q (q (q (q (q (w 0x18c4ed40c79cee 0x31c25b8a070d56 0x2e544ea8573017a 0x257c01580c300de) (w 0x19ac1f2406f9cee 0x30e30b8a86817b 0xea063c28d1552 0x3344ac40df8946)) (q (w 0x3ae25b8c52819b 0x3a9c18384b316fd 0x3ce2ee831881db 0x4062b98e410181) (w 0x1d1c0ee89fd15e5 0x802081c9f902e6 0x12b42e441458496 0x53e50486fd038e))) (q (q (w 0x1c7c3e181d70a4d 0x5c4135415393fa 0x1d3439d837516da 0x24dc46689430f2a) (w 0x305c70087c71236 0x1e2c1354157821a 0x64c0b787390e96 0xc1c6c88bb10ef2)) (q (w 0x255c492893f06ea 0x4340ab88dd134a 0x55e26c8bb2821b 0x365433d8665187d) (w 0xc1c26f893e82b3 0x348a0bbc6930d22 0x5f66c881798806 0xc5411d83bd15e9)))) (q (q (q (w 0x1ed40e3811701ce 0x5bc3f187950e9a 0x12fc3f285c902da 0x232449485cb107e) (w 0x53c49b41819242 0x60e08c8e351276 0x103c5c480ab083d 0x1f7400e816d02de)) (q (w 0x54c53b8bb10f1e 0x23544c686ed1162 0xc1c0138119029e 0x1bf41ea8b88803b) (w 0x1e2c00d834a8157 0xc1c5da87af01c2 0x58c385401b8782 0x1c8c0be87ae82c7))) (q (q (w 0x33fa0bec7950ef6 0x1fac427418597be 0x46470041959256 0x274433389d88353) (w 0x464333892c8357 0x22120d7cd471172 0x6c604c892511b2 0x22746c0811902c5)) (q (w 0x12cc21341639266 0x1f146178ac70362 0x1a4440488070e9a 0x6c626f81630d56) (w 0x384c06481a91109 0x37fa0d4c57d0afe 0x9243f381a91ad6 0x6c424183450bca))))) (q (q (q (q (w 0x22120b1c4df02c6 0xf0445182ad0132 0x6c61e08c268353 0x1d12004c0091a11) (w 0x3620dac3c10a12 0xd642e4844b0046 0x64c52b852919ce 0x1e4c378858302de)) (q (w 0x3af41aa82550f16 0x942011c3770782 0x60449941d785d6 0x143c48e891b1512) (w 0x23045b988568303 0x12dc21141e1929a 0x7962b984ff0b8e 0x53c4c188d50045))) (q (q (w 0xe3c6268e990232 0x53e40782ef1d36 0x1c608c80711241 0x5aa011c5410045) (w 0x91417d40f781ee 0x38c407a86e70d9e 0x35f2100c64b1246 0x2c82104c591163e)) (q (w 0x259449989e70782 0x74c5ea848c8427 0x28640f7850e8433 0x77c726886e848f) (w 0x4de4ab81bb026e 0x9464de83110c41 0x9765de8cbb0c41 0xc841018549061d)))) (q (q (q (w 0xcac3a18a570b8a 0x107467e878b0f26 0x250c01d808b13da 0x80e3348947119a) (w 0x5c42a685490645 0x18845d483c70796 0x253c3558579107a 0x253448d87670406)) (q (w 0x25044a188cd126e 0x1f5a0b8c66f0bda 0x18844f6808b1dbe 0xec4de838f1266) (w 0x302c04588848407 0x15cc2bd8bdf0412 0xd42104c64b0c42 0x35f428788931906))) (q (q (w 0xab4045813d077e 0xc644f68209124e 0x1f3209ec1730076 0x14cc05a84d9011e) (w 0x143c2a6846f0416 0x1bc0828111022a 0xddc2ba8bb10ffa 0x270c6268621060e)) (q (w 0x19a409e8bbd11d2 0x15cc58f406f82e6 0x188432589ed1a02 0x24744ac8e9b0116) (w 0x5cc01d820300de 0x3da037cc5102e2 0x1de42078cdd04c6 0xef41dd83090f26)))))))) (q (q (q (q (q (q (q (w 0xc1c1bb82ad1762 0x15e447c89c9126a 0xab207bc1730c42 0x26fc493813d8782) (w 0x188207bc17301ee 0x25644b382098af2 0x1bc12880f70417 0x17b4628817102e6)) (q (w 0x12c42578b0680df 0x1f408c86d90abe 0x72c26f817307f2 0x1bc0038751006a) (w 0x2f4a037c03b0376 0x3de3c588410e86 0x35f45ef847f0755 0x5c618c89ed0116))) (q (q (w 0x1b7436f87ed1b71 0xb4416a89fd0e9e 0x1dac56187470602 0x3b84420808d17a6) (w 0x19bc726886510b6 0x39ca133c8cd1286 0x1aac13388871c26 0x246c3b38171129e)) (q (w 0x17b449b894d128e 0x3144037803b0cd2 0xe3c0b8893284cf 0x19c2fb82cc84d7) (w 0xabc56a8d1908fa 0x2f7c3848c7f168a 0x5c41d5809908fe 0x192c18c89ed19ae)))) (q (q (q (w 0xf3c726887480cf 0x19c6268afd04e2 0x19e01d866904d6 0x288c6c084b10ab9) (w 0x21ec3a58c2f1c9a 0x279c10982e70f0a 0x5c60b989651266 0x138c417874d0239)) (q (w 0x22140b181a91ade 0xddc04c88c9126a 0x4760b986690702 0x24d4442805514d5) (w 0xd14156840b1192 0x298c5d8416382e6 0x4740b18099060e 0x5c40b986690cde))) (q (q (w 0x219c72688888133 0x24744b3827107ae 0x5cc03381710132 0x1bc2f68c5104ce) (w 0x19e0dd806f0432 0x1be4a081830a1d 0x25c0358077020d 0x48c2438d9d1082)) (q (w 0x14127845d020a 0x120c000886500de 0x15e431081db02ba 0x246c3b380f3129e) (w 0x250c466894d128e 0x314401d86691282 0x414730400180ce 0xee417782550a1e))))) (q (q (q (q (w 0x3aec25b840700c6 0xc6c30a8aaf16d6 0x15cc060810119b2 0x3a6c626862115fa) (w 0x3cc1018e45177a 0x19c628803b0cd2 0x24d2035c00102e6 0x375203bc9270412)) (q (w 0x2684125824f074e 0x26fc2ee81dd14f2 0x93c28740979392 0x25a04cc1050232) (w 0xddc0b980991d62 0x406334825c812f 0x1dc08080970415 0x40b9806b04a2))) (q (q (w 0x91a000c06718a2 0x1ae73c878b0e86 0x18541dc84071a29 0x21d466c831b0266) (w 0x225c2d48e4d1c82 0x3a640b9808b00d6 0x154726889680d7 0xf047588a6b10b6)) (q (w 0x5cc0358c350982 0x3a644748c4d15fa 0x314400080a11d36 0x19c01d86690cde) (w 0x3c5ea89b68003 0xd02007c1d301e6 0x13f46538d7f01d2 0x184c05880450b7a)))) (q (q (q (w 0x1ae2ee8d2d085a 0x55401f80e90275 0x113c07f840902b6 0x1ac5ff86151ba2) (w 0x24c475685dd1a5a 0x2f5415e800703a6 0x74c24683f9001e 0x19a40dd80670002)) (q (w 0x132c1a840018076 0x41457b824b1122 0x283c6c88cdd146a 0x10746be878b0326) (w 0xc1c18c808b13da 0x11aa007c92506ee 0x2a340a4834b07de 0x45415684550a16))) (q (q (w 0x6f4506883d0f1a 0x1aac75e8eaf0782 0x24941bb800f1362 0x24fc4d288dd07f2) (w 0x4dc625400f935e 0xe9c06b40678376 0x93c22e84930496 0x8c0c9850f06b2)) (q (w 0xc741bb80990f16 0x26c41fc83c1124a 0x3c05080f31346 0x255c56289af00ce) (w 0x446e89a5127e 0x3af44c740018076 0x254c49d898d1242 0xb141a98be4801f)))))) (q (q (q (q (q (w 0x192c02782010e12 0x1c1c1a88d748047 0x8c2f18c8f17ca 0xee445f850f020a) (w 0xc1c15687fd1762 0x22bc4c689210dda 0x40dd89531276 0x1ed41de8eb480cf)) (q (w 0x1ae18a80e715ea 0x2482033cc5100cd 0xec1e083f9055a 0x24ec457898d131e) (w 0x403381bb12a6 0x16447208d7c80cf 0x39e431982e880ef 0x261c060888d1602))) (q (q (w 0x18c0518de2812f 0x185455784b71d76 0x390418d8d9516d6 0xec4c68981012e) (w 0x7bc002808b01e6 0x184c5ba8688812f 0x103c203832f059e 0x22343c5824b0772)) (q (w 0x6b43a18a7904aa 0x25c2878a190232 0x22bc62889210dda 0x40dd89531276) (w 0x39344c0409780ce 0x18bc34e888d1d7e 0x283c5338a8d130e 0x1e2c3c6886b0132)))) (q (q (q (w 0x1bb400781331d62 0x263c1e08c511242 0x6ec4a9893b115e 0x25fc04b80670002) (w 0x393424240678002 0x25e0dd8a311bf2 0x277a000c0670002 0xb5450940678cca)) (q (w 0x2343f282970a9a 0x140428c805c8147 0x8342998c830256 0x15dc051885300bb) (w 0x143c31085730aea 0x9ec1de83bb020a 0xe6c3fe88770772 0x3adc0a184f3055a))) (q (q (w 0x19c0b981bb125e 0xaea051c6650002 0xb6414b8415010a 0x320c5f2805d108e) (w 0x143c4c7854d020a 0x2ec443583b9117e 0xab41c3813d172a 0x2484376830704e2)) (q (w 0x26244c188d5131a 0x3a140b981bb0146 0x260202ec00118a2 0x402e80a39c5e) (w 0x19202ec0010986 0x320c29984d7144e 0x143c2e982111a42 0x21dc13d89e1020a))))) (q (q (q (q (w 0xab409e839b0ffa 0x24bc75b814309e6 0x1746288e8502e6 0x403386650002) (w 0x21ac6fa898e80cb 0xab4138813d117e 0x5cc032898d1242 0x1740008c511d0a)) (q (w 0x11b202ec0010986 0x19602e80010376 0x19402e81bb0235 0xe2c0d8898e8183) (w 0x19945188e111a42 0x1d440dd8a8b02e6 0x314403e84c3000e 0x17400080650182))) (q (q (w 0xed202ec001152e 0x40c53c8e150496 0x3adc12f809901ae 0x25244dc8c51125e) (w 0x3a5c05489df1356 0x410e805d0002 0x2a6332806580ba 0x29e4296824b0399)) (q (w 0xa7404c824f1baa 0x1bb41c3850f04be 0x22bc4c689811242 0x19462881bb0152) (w 0x410e800100ba 0xe1c287406580ba 0x40328a968153 0x2847178df880cb)))) (q (q (q (w 0x19402e80010376 0x403281e704be 0x1740008a9680bb 0x12e42c185c68003) (w 0x182c592860680bb 0x3012032c20d00f2 0x145c65c40c19922 0x38c45f684311dd2)) (q (w 0xd2c1f740f39b2e 0x20e442681c31772 0x2343a18a570b8e 0x1e2c3c984ad0122) (w 0x3fe1e087af1496 0x3a72080c24901b5 0x1e2c37a86f718f6 0x40e3a28743151a))) (q (q (w 0x33f452b812f17bd 0x10744f680250f26 0x12d42348586820f 0x1eb452b84330b8e) (w 0x1e2c3c9826f0a6e 0x46e561840f020a 0x321c2e38a050db9 0x281c2a683c70872)) (q (w 0x183c1f087f0823b 0x4740de883d0247 0x153408d82d105aa 0x253c3558a0700de) (w 0x23344a180010bda 0x2343b3891b129a 0x46e4a0893b097e 0x12fc08d81070075))))))) (q (q (q (q (q (q (w 0x253448d89411082 0x314433780011276 0xf4c7278bde820f 0x46e42b87f50fae) (w 0x22146b18a5b0839 0xefc38485730b3e 0x4208ec64b0772 0x12fc6b18b2306a2)) (q (w 0x3042874011896e 0x442e38b890ae6 0x460e28af102ba 0xddc15681c106ad) (w 0x39a060c5cb060e 0x19b4490812b822a 0x44068816f11aa 0x295c0608a4b038a))) (q (q (w 0x1e2c3c987430326 0x18a42f6811d081a 0x4608d864b0cde 0x23465a859f17bd) (w 0x444c0884b0dc6 0x31440dd89ed05c2 0x192c58582cf020e 0x4601d80011b2e)) (q (w 0x174393829f00e9 0x295c05a83a1015a 0x1e4c0b78a0f0e5a 0x784525878b0f22) (w 0x12fc1e983c10f5e 0x215c3fa89e7060e 0x1d60dd88f51266 0xc2c05684910b8d)))) (q (q (q (w 0x15241a5872d14ae 0x4543c887930a9a 0xa5c561840f03c6 0x272442c85f906ee) (w 0x402056c93511f2 0x8d43dc820f0fce 0xf7c13f830b0556 0x2ee40b785810bd2)) (q (w 0x7145cd86f500ba 0x1d0c56c8a8d14ae 0x1ebc3c5878d0f26 0x2b605683c10d56) (w 0x3a8c09e81c101fd 0x6ec03a80ad0b96 0x2b60b6812a80eb 0xf043368a0f00ae))) (q (q (w 0x1e2c183813d1d5e 0x3c49086ed131e 0x17b403a88d5131a 0x22202bc0010aae) (w 0x1e1438a874b016a 0xb54168817906e2 0x22608a802c80eb 0x5b403a8eaf1476)) (q (w 0xc1c16881e102de 0x24cc42b87f513ce 0x1d60dd89c711ea 0x1d7c1bd8aeb02d5) (w 0x14cc27b8a6e816b 0x2d4073804d04de 0x143c0828111022a 0xb4416a8cf716fe))))) (q (q (q (q (w 0x272442c830706ee 0x3062f6893511f2 0x13dc27f8c671195 0x14dc1378533087a) (w 0x2a241be8c2081a3 0x41444280d10302 0xb540818bd315e2 0x4464883f05a2)) (q (w 0xf04628866f0c52 0x2d207fc6ab020e 0x1154113829b07c2 0x308441e85e704da) (w 0xc1c1bb81bd1476 0x3041e086ab01fe 0x15c03a80010bda 0x314408380110cde))) (q (q (w 0x70475740c18c52 0x172c7518377027a 0x15c03a81bb0182 0x314408380110cde) (w 0x5bc05640c18c52 0x263c09e8eaf0cda 0x30446a89210dda 0x18a42f6805700ea)) (q (w 0x440838c510cde 0x1154546846a80af 0x6f403ac78d0a16 0x3af47738c21107a) (w 0x2341e086ab060e 0x212c4df89271522 0x15c4d989bd1302 0x42ab81070022)))) (q (q (q (w 0x37b467e401198a2 0x196c5438bdf08f6 0x40202bc64b004a 0xaac15a87e70f6e) (w 0x1b7c02e8bb90a92 0x148c56c89fd14ae 0x1bc3c5878f0f26 0x42ab85ed081e)) (q (w 0x1aac4a0893b1286 0x181c553408d929a 0x14cc27b84eb119e 0xf341068175009a) (w 0x253c4668557068a 0x15341368122809b 0x1aac610883d037a 0x3061f785c6815b))) (q (q (w 0x71404784ad0316 0x42c5dc8865009a 0x1f740828111022a 0x1b744fe87730e8e) (w 0xec3b4826d04c6 0x23344a180a70cde 0x253c1e583c7059e 0x1aac046806f015a)) (q (w 0x1d9c4a08057129e 0x250c49d894d1236 0x19bc00086290bda 0x1f5a026c01118a2) (w 0x9401d808d93da 0x2a245fb40ff9266 0x344c2fa852f124e 0x346463f84b70c0a)))))) (q (q (q (q (q (w 0xec17589ed0892 0x15ac0ae80ff055a 0x1c2435485170772 0x2a1c2188b1317be) (w 0x3fe6cb864b0cb6 0x24425d84370969 0x9243f380e707c2 0x15b426c84690d2e)) (q (w 0x41e31485730ad6 0x143415084bb07bd 0x2a6437b8bc70b8e 0x295c1d0805d020e) (w 0x283c3d68ad9151a 0x1e4c0ae816f02da 0x1ebc070878b0f1a 0x42e1e083070c52))) (q (q (w 0x209415381070df1 0x283c3b487b1100a 0x5e41b887830f02 0xf04183862904d2) (w 0x41e0b6816f02ba 0x28ec757829b0111 0x18a40b7816d020e 0x1392044c10b060e)) (q (w 0x1fa43de85810492 0x12b4088818b0b8e 0x70c5db808f0122 0x1d2c52b8805038a) (w 0x22410987850f02 0x23d44e386290aae 0x2634499830713ce 0x1f9c3dc81008113)))) (q (q (q (w 0x7a41f0827f0a82 0x2e6c02e8bb90b02 0x2b6454689fd14ae 0x1e2c3c6878f0f26) (w 0x302080c6ab1252 0x30604884ad0696 0x143c54481e9169d 0x3040e3810501a2)) (q (w 0xe945dc8161110a 0x1d343918a5713fa 0x1bd4417882d1056 0x9a43b482a70536) (w 0x40463d87af0312 0x232449a83c10d56 0x18a42ab85ed1252 0x319c20d8b3481a3))) (q (q (w 0xa5c11289e48203 0x132c27f810102ba 0x92c082850f113e 0x28ac6c889f5146a) (w 0x103c3c58193141e 0x1ae2083c377060e 0x1942e388fb0ae6 0x1961068083095a)) (q (w 0x14dc21e84ff0201 0x37cc0328b7f020a 0x204c5dc82b107b6 0x33743bc819314ae) (w 0x1da4130826d04c6 0x17b41dc83bd0776 0xddc18380a70cde 0x227c0ae89c911f2))))) (q (q (q (q (w 0x39c05a406582c2 0xe8400f82630536 0x64c5078a2b1b22 0x5b4032831d0f16) (w 0xc1c31485ed02de 0x1964e488f906ee 0x7144f2808f0059 0x1de43ba874b0efe)) (q (w 0x4543b4826319ba 0x2ec41de83bb0222 0x27240838065055a 0x29c337862911f2) (w 0xddc183803b05d6 0x1960c583ee805b 0x89c08a854d0bce 0x6f441e816f02da))) (q (q (w 0x4f451d8eaf1842 0xb4041c3c10d56 0x224068830706ee 0x44053804d01fe) (w 0x17b4000866f18a2 0x15342c180d8805b 0x20f40b781150e1e 0x4f47578ad91842)) (q (w 0x263c3c583070782 0x3c49086ed0716 0x224016898311aa 0x3fc053866f0bda) (w 0x46288011009a 0x20f40b08074805b 0x4f475e8c21037a 0x249c54883c10d56)))) (q (q (q (w 0xb44d989bd137e 0x3144008804d01fe 0x3a14008c0010aae 0x414137850e805b) (w 0x1eec0c98d9113ea 0x103c2cf8c670f16 0x13602581bb098e 0x20243bd8dc51455)) (q (w 0x1fa43af82490d2e 0x1eec009834b01ce 0x391c2cf8c6709b2 0x5740b7816d19da) (w 0x12c47686290376 0x319c5df87ba8027 0x9ec43b850f0b3e 0x4c15682710ffa))) (q (q (w 0x50c4978eb7009a 0x17b403380010096 0xb40088c510cca 0x167c5ab81008097) (w 0x414446826f0996 0x33746c88a350496 0x1d61838193141e 0x1dd44018b1d01b5)) (q (w 0x1d6c3db824902d6 0x22fc38a859f0eae 0xb4c16b83b90776 0x1d43c5840f063a) (w 0xe1c5ca850f0a92 0xfe449086ed060e 0x260c46a898d0076 0x155c2f6804b1312))))))))) (q (q (q (q (q (q (q (q (w 0xb400880010c52 0x42c1e080ac8097 0x27144978eb713c2 0x3144332806711da) (w 0xb400880010bda 0x19c40e840758096 0xfe400784a50f1a 0xe2c4c783c10076)) (q (w 0x4402580751312 0x4600880a3005a 0x2e4628806f1235 0xb674180110002) (w 0x2d8c08b81570b79 0x12e2ee815d063e 0x1d0c52b80c1176d 0x1ebc525878b0f26))) (q (q (w 0x1c72037c3c1086a 0x9a41b88419066a 0x1e2c3ec840b00ba 0x14ec3a28743151a) (w 0x1ef43df84e880eb 0x3041a587d90113 0x2edc04884b302da 0x1bc5c68075038e)) (q (w 0x23d449989e70782 0x2e32037c435138e 0x1c403780758a82 0x7c405c850f18a2) (w 0xb400880010aae 0x1c403a806680df 0x1bc62881270a1e 0x1be00885dd0002)))) (q (q (q (w 0x12cc0b6834b0111 0x61c12a878b0122 0x249c54880711d7a 0x143c1e0803b07f2) (w 0x155c0f880b9137e 0x238401680110002 0x1bc717806f137a 0x12241b38020805b)) (q (w 0x2e245a784d908a2 0x27f452b8b770dc2 0x1e4c35486b10f7e 0x624506878b0f1e) (w 0x862a083c10bda 0x143c0108c510dd9 0x40f880b9131e 0x864c6893b1306))) (q (q (w 0x314449081270151 0x26344c080211312 0x400885dd005a 0x8608c8eae8023) (w 0x2eea016c11902a5 0x192c54386410586 0x20243bd827680df 0x180434981050496)) (q (w 0x323c21e85d90a6e 0x32c44484ff0c26 0x234403789670d56 0x24dc48e830712b6) (w 0x1d63258c0480df 0x319c55f835f11a5 0x32c5bd8889050e 0x13ac03a89670d56))))) (q (q (q (q (w 0x40378ca10ace 0xc1c4b2895b11a2 0x2e5a037c937123a 0x4640d2815d1dde) (w 0x334037850f0a82 0x6ec01d8ef7123a 0x254c4ac89650002 0x13dc469406f8022)) (q (w 0x22625e833d0a66 0x143c2a081190155 0x3bdc48e80cd0112 0x6ec037847308f2) (w 0x254c4ac89650002 0x12c53e406f8022 0x160425584ad056a 0x1bf45a78b8900ba))) (q (q (w 0x3bdc48e8071086a 0x2e44b3850f0a82 0x2344000806f03e2 0x25644b2893712b6) (w 0x254c677801112a6 0xa459940118022 0x39340c740298666 0x14cc73a85051aee)) (q (w 0x10bc275856b17ce 0x3b9a014c0290762 0x37c444e89e70fea 0x12e59985950b26) (w 0x24d444f81610559 0x1e345468b9b129e 0xd1468a82cf081a 0x163c2ca85930c26)))) (q (q (q (w 0x232037c5731666 0x2272012c02517be 0xb9c3d5887b1c9a 0xec025802513ce) (w 0x25344998119060e 0x3644f140258a1e 0x12cc3c585450b12 0x308441e815f0122)) (q (w 0x221c0c3831d04aa 0x4644668943068a 0x2052025c94f0d56 0x219401682a50e8e) (w 0x253c0258e4d0626 0x107402b80f6805b 0x246c3b38119005a 0x94037850f1276))) (q (q (w 0x440dd8c510052 0x3941c4402d8002 0x334c674868315be 0x67c5a2822107ce) (w 0x145c28f84d10ad6 0x2c4c5ef87090b9a 0x12e1d5864b00ea 0x22143cf8021113d)) (q (w 0xb4416a810280af 0x172c41f81c507a6 0x24d42e686ab09a2 0x15c0b082ad1192) (w 0xaca02bc66f068a 0x3abc67b898f0966 0x47c4888395060e 0xb402580571c9a)))))) (q (q (q (q (q (w 0xa4287802500de 0x6ec00080110c52 0x19c4c6402598a2 0x11e46248b74805b) (w 0x15b42b58b491672 0x3a1202bc5cd1922 0xab46af4067804a 0x164c748834502c2)) (q (w 0x9ea037c0010b2a 0x22665582ad0cca 0x47c108827100d9 0x248445f82ac811b) (w 0x17440ae808d0112 0xab4655405780ae 0x226748834502c2 0x38ea046ceaf0331))) (q (q (w 0x14dc221853309ee 0x319c1bb808d020a 0x40088089023e 0x6f433886f4811f) (w 0x263c3c683c1151a 0x2624490800f0716 0x19c0378057011e 0x9401680010022)) (q (w 0x4c026405798a2 0xddc18387fd0cca 0x15c2878e851956 0x314401285ed005a) (w 0xb6442340138002 0x1e2c694840f042a 0x2eb46c8888d0326 0x262449086ed0232)))) (q (q (q (w 0x15c2878e850026 0x40088c51004a 0x4641bb808c8027 0x263a026c089023e) (w 0x13449086ed0042 0x15c2878e850026 0x446288025005a 0x1dc41f585bc8027)) (q (w 0x3452010c5dd0b1e 0x163c30980b1058a 0x353406b40259666 0xb62ee8b6309e2) (w 0x17741d8802507fd 0x11841324025805a 0x164c44184310b9a 0x33b4077404d8bba))) (q (q (w 0x15e0dd83450cca 0x1e2c0e687bf18d5 0x199401d84a704b6 0x8402b8c671c76) (w 0x1342de84d909f6 0x143c038802d004a 0x4c62885dd024e 0x8600881bb0002)) (q (w 0x1efc6d681450a55 0x1bb4007878b0326 0x16f426c80211242 0x143c038802d009a) (w 0x4c2ee8c51024e 0x33ba009c0010022 0x6ec00080110052 0x1eac44440218026))))) (q (q (q (q (w 0x155c2ca8a3d0053 0x151c076404d8b76 0x4644b288671222 0xa44b34057923a) (w 0x1340dd804b1c9a 0x33bc49b891d060e 0x84287811900ae 0x440008ef7123a)) (q (w 0x860098953126e 0x33ba014c0131ded 0x254c0108029004a 0x4c0dd80010022) (w 0x1441e08b9a8023 0x1b8a009c57300fe 0x865ef859113da 0xa6c05a848f0191))) (q (q (w 0x2e6c1d086f50dbe 0xf043558a2d04da 0x4c010805107b6 0x1dfc546878b1026) (w 0x1dd40c989b90076 0x2a4418389f50cca 0x17b46fc8c5100fa 0x72c01a87510c52)) (q (w 0x26cc4708007182a 0x4e00881bb03ce 0x110401d8dc3073d 0x239c3b884591406) (w 0x167c2de84fb0ac2 0x177460a84ff0b32 0x1b8c4eb803c8043 0xfc02f83830842)))) (q (q (q (w 0x2b4a012c5dd005e 0xb421886070882 0x17740f88405004a 0xa544718e2f007e) (w 0x46fc802118ce 0x289460a893103a6 0x4c00881e70376 0x6ec212848c8027)) (q (w 0x1654394402183a6 0x38443328e52804b 0x9477f8a308053 0x165401081df0052) (w 0x400881bb16de 0x295c04a40138026 0x1bcc412882d0f7e 0x5fc17586850c8a))) (q (q (w 0x1f408c80fd1202 0x1aac30984cf1dee 0x167c332896701f2 0x6ec512857309fe) (w 0x1c3a889590a82 0x2aac680402192a6 0x327a012cbdf0b22 0x6440d980e9008a)) (q (w 0x5fc07d856b0336 0x1c0e9802501fa 0x844ac8a251262 0x4c4b281bb152a) (w 0x254c67780010022 0x13ec07e40218026 0x962cc859f0b7a 0x4012829501f9))))))) (q (q (q (q (q (q (w 0x444ac81bb152a 0x2a52010c0210026 0x440dd80130136 0x72008c0210002) (w 0x4e6268bbd05de 0x39f2010c1bb0a1e 0x31341c78c3506ee 0x846478a87068a)) (q (w 0x15cc00885e31d32 0x4412f8c510002 0x178c3098a448043 0x143c0098e98804b) (w 0x178c0dd8c8f004a 0x8427f825f0022 0x6ec14780110002 0x2b9c5be40138022))) (q (q (w 0x862f18c8f1b2e 0x6ec28785410039 0x270c4748064803b 0x840418c34804b) (w 0x31341838377003a 0xe3c5de8e9918a2 0x4c008800104be 0x4e00881bb051e)) (q (w 0x2ee418585490851 0x4c74d401d80ba 0x441c740138022 0xffc55780768053) (w 0x8cc262402f8b3e 0x167c14a8e6d0462 0x4474c403589ea 0x4cc1e48874807b)))) (q (q (q (w 0x6ec44b8161077e 0x110c017403f8cd2 0x21aa017c127006a 0x33ac45f81330792) (w 0x6ec017803f0376 0x4540e3402f831a 0x136a01ac0c10696 0x9540e281150222)) (q (w 0x270c474801d006a 0xf041bb86691772 0x1e4c52b878b0e86 0x18b4580401d9d7a) (w 0x22346758df718e2 0x79427040358376 0x2d5c29c8254807f 0x261c01a803f02ba))) (q (q (w 0x1e4c5468a57003a 0x30d41e08ebd0f1a 0x63427a8377005e 0xc6c5b88d94803b) (w 0x22342cf8e4100c6 0x46409281ad171a 0x143c2a08c4d06ee 0x4c628803d003a)) (q (w 0xbe01480010022 0x143c017814f1869 0x40dd803d003a 0x314401480130022) (w 0x97c0088bbd0076 0x440dd828f0022 0x4c0088e9a8027 0x164c69e8b328027))))) (q (q (q (q (w 0x7600880130002 0x46467584b30999 0xc1c1bb82ad030e 0xee41c78e99189a) (w 0x143c26c851716ca 0x365c0108b7d08ee 0x314400880010376 0x225a014c01d0026)) (q (w 0x1aac3c68161193a 0x30d4183831d055a 0xd141c78e99189a 0xa662880110052) (w 0x11da017ce7b0815 0x845b28b7d0a2e 0x3abc61a40219b2e 0xbc1dc80211d32))) (q (q (w 0x47c726891110b6 0x4400980010052 0x4412f801d18a2 0x164c6ee83b0803b) (w 0x226c59983b08043 0x4c00880211a7a 0x4412f8001003a 0xaf200ec0111d36)) (q (w 0x740e980219a52 0x60dd80010026 0x42f083f91ad9 0x44e58001028e) (w 0x33a412083e68027 0x38c458586070aca 0x76325844901e6 0x10ea014c0011cad)))) (q (q (q (w 0xbac08d8e21023a 0x6ec00e82cf05ca 0x4c0458883069a 0x18f418c8d6d01c6) (w 0x178458782870c96 0x3b0a00ec0290002 0x2f7c4ca82e5009e 0x2c3c18c801d0b3e)) (q (w 0x22c00085e11ada 0x4e00089cb0026 0x24fc2418d170ab9 0xbe00089cc803b) (w 0x75400740138026 0x20bc1bb879518a2 0x3b0c3558b9b107a 0xd672b8e230782))) (q (q (w 0x24ac08583770159 0xf0433589c111ca 0x17bc0c98a2a807b 0x2484252878b060e) (w 0x314401e800f130a 0x1aac1e080350392 0x395c7118ec31c42 0xbc33780130002)) (q (w 0x40098e1f005f 0x401781aa8027 0x45464e8024806b 0x1e340b7816d08aa) (w 0x6f46548eaf107a 0xc1c1bb8ebd027a 0xd43558c51039e 0xbc6e980130782)))))) (q (q (q (q (q (w 0x401783c30002 0x960008ec28027 0xbe44a8e4d10e5 0x88c38481a118b1) (w 0x391a01ac2930c96 0xf9c28b8c39033e 0x2c4c5ef80750b9a 0x34b41d580350242)) (q (w 0x192c6b68b0f1492 0x388c00980010bc2 0x44e540358002 0xd600089cd006a) (w 0x191401ec1eb0815 0xaa40b9846a807f 0x115411083df032e 0x27f42e686dd09a2))) (q (q (w 0x123c2e88a0f151a 0x1e3c2b9850b0bd2 0x20f401e878b0f1a 0x6ec7828ca90312) (w 0x1aac314866f0b76 0x89c0ff40458782 0x1bd437b848f0876 0x19bc3d7878d151a)) (q (w 0xdfc1be83c10d56 0xa6c4c1858c8097 0x7141d28e2500a6 0x1d3439181bb06da) (w 0x1bd410d882f009b 0x18a434386450baa 0xdfc1be83c10d56 0x8ac349404f859e)))) (q (q (q (w 0x123c1538c1b0452 0x202441786f50dee 0x12c02784d1009a 0x1aac314866f0376) (w 0xd401480450782 0xdfc1be80010026 0x7f4139404b804a 0x134415482290606)) (q (w 0x17341b683a30dba 0x123c3a18a0f13fa 0x142c3c5878f0ae6 0x32a40c4883d007a) (w 0xf040228e4d0096 0x6ec01286ab0052 0x272c01a80130002 0xfe409440258002))) (q (q (w 0x1164f78e3906ee 0x1f540b981610b15 0x11541ef82170552 0x283c4fe86dd0ce2) (w 0x1e2c3c785e9091e 0x62441e803d0a16 0xf0451080451952 0x9471c86ab1742)) (q (w 0x400985bb006a 0x9600083848027 0x21403540138026 0x192c1428b42806b) (w 0x17a437a40459b56 0x30ec1d8404b8bd6 0x3a4c13e404d8242 0x2f7c5898d7d0d32))))) (q (q (q (q (w 0x164e58319000a 0x13e1bb81d50dd9 0x1aa43ca809d01e9 0x12dc5c48a070fc6) (w 0x143c2a0804f18a6 0x192c01d8cbf000a 0x4c62889cb1c42 0xd441f40058002)) (q (w 0x44c08b87951192 0x2e643f185eb0232 0x12dc5c48a07172e 0x13201ac54118a6) (w 0x144e5804d8c96 0x3b0c4e680130002 0x160008e230002 0x122a022c4f50089))) (q (q (w 0x150401a805182ba 0x102c022850f00e2 0x30dc71081d7023a 0x13c325804d0076) (w 0xa476189cb18a2 0x273400980050002 0x160008e230002 0xfe4284878d001d)) (q (w 0x1884009803b0782 0x724014878702e6 0x3e00286ef0002 0xbc726866b1119) (w 0x8e4186813310b6 0xc3b1876f0512 0x34c029805501aa 0x283c47783a50452)))) (q (q (q (w 0x29ac758878b0032 0x38841fc804f0312 0x18a43c38173001e 0x44e58ec30076) (w 0xa400283c10026 0xe00089cd0cde 0x334c55f89f30b71 0x13d40058069008e)) (q (w 0x1a942b98c188017 0xd5c0ae82fd09c2 0x63402484f504aa 0x2a343c581930782) (w 0x952007c1890f1a 0x1c42a0801980a2 0x13c0c4800f0a1e 0x3b0c1e08e2107f2))) (q (q (w 0x4c01480050006 0x6201ac03b0002 0xddc2878541035e 0x31440e781271d7a) (w 0x3b0c01a85df0786 0x141e080010376 0x6600980030052 0x389426c890510d5)) (q (w 0x39342ca82150ad6 0x71c0ae836d1a52 0x1d0c3df807104aa 0x624007878b0a1e) (w 0x3b0c01d83f9009e 0xa400283c10002 0x640dd80130006 0x44e680011396)))))))) (w 0x3804a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,1116998273186660383),(3,1761313),(4,69823804974935439404499110),(5,343044673616614768745893196732674589417586),(6,98967590600843),(8,9150643533478849101855),(10,8671010151720326799393),(11,131951194357894),(13,37361029557394780168056576227783341733437218488351),(14,856722215074999740898906423327),(16,8302021227051547344929),(17,23112760260770772661238221772779503024629979996192),(19,14362787926),(21,128649974784033),(22,71032915284526946693070962),(23,8892366595144202551320),(25,127008761372807),(28,596758130411793599123986063393),(29,174),(30,37783211994006760236449824),(31,71633467020638500919115808),(32,8117553798961654112403),(33,67797768039999964398932169738355474454),(37,208915598712892),(40,794823697488902752330318045206),(44,2332739577330310856690096788619295),(45,4462669911486872341406305186078859),(48,8523382168583398826098),(54,123709487775768),(57,41377170873507231264878560947940589600),(61,58035080966592741019230241),(63,9335137991967364071457),(64,139103053217825),(67,1139532212364083233),(69,139104395567159),(73,4125806661722910743014263376384913609589063714),(75,1085473068547317791),(76,71032915135853724371771415),(79,86871284777103),(80,1058472921126355058),(81,16107962464),(82,1008911880117485601),(87,963870386419859479),(88,127008761258150),(89,8855446079355464384624),(93,1121523315976626377),(94,8486511197880870182991),(95,1035951072483721249),(96,3925101312742167678801309775330626084567998479),(97,9335174025712856965339),(98,8855301933380928413729),(99,1139547610426335346),(103,4766938253766190357717882698653718),(111,136904701427881),(112,284745856294081232413839851546),(113,1062978719373975691),(115,1823976541990764550),(117,596758430023418982762189094944),(120,1884224),(122,1139544862318485692),(132,5050916748228279694518374927663136),(133,11802293822167368935827891598122790287963871852444646073696287),(134,36225357568351563639451569706118668313),(147,8338914727845095194738),(150,136903493353586),(152,284745856257174233466464870422),(153,2398346975798534291481),(154,4868320570371933720248125938352150),(156,15436283928),(159,118207768846450),(160,442401),(163,15436529718),(166,3894532158230787802892022227140639),(168,9187564043225441599641),(172,1121523312889266344),(179,1121528814205796553),(181,93702598165047054264844328),(187,916141522391061676920597569591),(190,71947000857817277339220382600986361878),(194,626470506329994801637519245342),(196,11806479192865622130720),(201,3383607),(202,5801338654073886930349219314401311),(205,581898015048859899945064489075),(206,37783101264017565484982304),(211,75264155572101810371231896),(214,26296534919090934823247901),(218,710615365687965782955581202463),(223,16926990841650492131721241),(228,1135033564565086301),(246,11806749441829015871520),(249,9335174030111171895410),(250,1855580357618270240),(251,136905372786869),(252,9187564043224904753297),(253,1085491219952558233),(258,127008023060630),(259,623997044324473767414258073715),(260,37782510941178460310331418),(270,131956496613490),(271,1139547609553887346),(278,91819019944070),(279,94018043199622),(281,124804368777350),(285,14905419600110310195234),(286,92918531571846),(287,95117554827398),(297,1135039062123225181),(298,19647258430245742634549270),(299,1121523315238051975),(300,72846082387277389140992030),(303,1966314),(306,1044962122311319761),(311,127008022642823),(325,15772000427),(328,963853890725093465),(342,299616248522722925113529073690),(347,1121528813870252205),(348,29318849468124207614500886),(351,76473265746556739791331473),(352,1121531011081502901),(355,1121525515335147634),(357,2535600816705977789725482202652727),(365,136904701452472),(371,37783174906860529969782809),(378,1008923974476439630),(380,1121528813869998255),(383,13651694059682269716535),(395,123158188392481),(396,1139543212648317146),(403,76171514199764864320847987),(404,115461137539186),(406,1035951624186159304),(408,9335174026812368273522),(411,118207701319704),(413,12886179873),(418,1135012671697158205),(419,1020159315623764066093530308640),(421,15089702383366206349318),(430,66499000662538279307149450),(433,16712007737),(434,9335174027361318961352),(436,136905372786865),(437,76473598076213430681436333),(444,8043645209524696244251),(450,15436611648),(461,39881261899389527615064919489227513878),(462,767579045237236939775961128998),(468,18136064199188913963876374),(470,9335110967620351402099),(471,8670983144970533838963),(472,132506252443860),(475,1121528814205984976),(482,118211594100883),(495,33853944816845430664527916),(496,14942425704640249831496),(505,136904634400937),(509,623991300118846952941665255456),(512,326710122738502948880034163708071736770591),(514,1085496717980950733),(520,27505276271257128777539606),(521,9298244509318241820877),(526,792358098593123057195991621664),(538,3579060206902842753046),(559,1121524415823773900),(566,1080969474289303585),(568,1032495794575179479080858001434),(579,3579082724898160951313),(581,794823699591872109683300106262),(596,76171514199764863850987635),(609,16107913306),(613,1040449724912812182),(622,1139534415481004185),(628,846853145309220564801958363154),(634,120410953375858),(636,4868318102952823195200553453092895),(639,121510733349021),(642,120960977133715),(644,1032479775902164654429017956383),(682,129206173704365),(685,1932094823784398874),(706,623997044324487282061497999474),(750,129208120270962),(752,15436898419),(753,15705333875),(771,132505379938449),(774,139104060121269),(784,29319845736435318991872026),(785,8782716688776668839248514517295126),(801,1058470170803470504),(810,1058458625931321514),(816,9187446934790850691186),(829,9187564043223227007144),(832,1085496717980836020),(838,8892366595152122929266),(844,134705409843314),(845,1085494517279621265),(861,139104933027954),(862,136905641074802),(873,1135041810433212531),(881,1008905284121591904),(895,1121528813870399654),(912,1085496718383653069),(914,75264155635162102235725938),(919,1139539913106366621),(928,139103321710749),(929,3383583),(936,14362001441),(937,14794739135668052885538),(948,277328793864097631546246447120),(952,9298240006267967611082),(963,15436824666),(964,711649014735487006),(971,940931153109499728499986358304),(972,9187564045425672847533),(974,9298280541963484291187),(978,1035926881885814886),(980,1040451924875903126),(981,37781108803955435071840278),(991,3383639),(993,3449175),(997,9335174025712856998109),(1017,1121528814004502732),(1022,26296202859679909463449626),(1023,37782326473739374294351901),(1025,3416435),(1026,3449203),(1031,10604134430),(1032,16174686381),(1036,1135044010866090099),(1037,9298280541963484373107),(1040,1450155),(1041,11806208973589243494429),(1043,1139539913106604205),(1048,136905372598441),(1049,711652313672458273),(1053,9335174030110500823154),(1054,37783211921949166198521888),(1060,1121528813870096557),(1069,1013393482733314071),(1089,1139539913509396685),(1111,981886983951990811),(1115,96768433111182),(1143,94905288935630121780789279),(1144,72846451587902580582596758),(1158,9150296712870456139806),(1163,1558366973212639306),(1176,1008911880251703329),(1194,132506251952285),(1201,8670987648570161209459),(1225,15704719384),(1226,98967590625448),(1228,139104932503705),(1230,9298167939323516395550),(1238,1080992018707652811),(1253,1917158),(1254,1966310),(1255,9187564043226246914162),(1257,12482723894),(1269,131956496572573),(1270,9335137998015349252265),(1274,11437373169657520209951),(1276,10551947470165694996502),(1281,1058473471284658290),(1287,3383611),(1292,86441553801713007995387935),(1293,708131022280062442320593084447),(1298,1008911880251637793),(1301,11437526296992653131814),(1309,309514328670813196232205615135),(1311,1139543212648366288),(1318,5050916748228279694518374927654944),(1323,3514721),(1324,2892097),(1328,1135044009322422387),(1332,9187523489386238115992),(1334,2580767),(1336,139103322218696),(1337,2629943),(1339,284752808613717738307371589654),(1347,139103053766856),(1350,3416445),(1353,16107421726),(1355,16107700288),(1357,126458267320520),(1359,1121528812528042168),(1360,1062978720179241074),(1363,62870636662092568835793031),(1364,139104932921458),(1368,130306826453197),(1369,986403230916870298),(1372,15436333086),(1373,15704768542),(1375,1085496717511073962),(1378,15705260122),(1383,128108541436114),(1387,284755830743754298146871984154),(1388,3383667),(1389,1445719259778662450),(1392,7084382987553988771984),(1394,921139219441970303187357958226),(1405,9298275992726473170974),(1409,1139547611365736648),(1410,1139547609620979900),(1412,129207784136843),(1415,1139543212648317098),(1416,792352958149339777467081490464),(1418,7084369466306188484638),(1423,139104060407989),(1431,139104597278893),(1432,1058469622188712090),(1437,990912328974876819),(1445,121510196510920),(1446,1135044010866016371),(1459,16712106153),(1466,127007620407462),(1470,1053963273782313164),(1475,73752592532275843088703636),(1476,12987052816778589241376),(1477,1121528813870252208),(1478,240186967199484584104573526038),(1493,16174686377),(1502,15705309280),(1503,127008022667399),(1505,15906644173),(1506,10551929453568162258958),(1509,9187577554025263587538),(1512,1121530463809020113),(1514,132506251952273),(1517,9187564043225106022514),(1523,14430126215),(1526,1139543212648112304),(1527,1139539913509404845),(1528,139104932823221),(1530,136904701657257),(1532,1058472916629209118),(1535,8671014676764995158130),(1539,136905574195431),(1543,1139547610761887858),(1544,136904701190297),(1546,1008911880251736097),(1547,12618090910408166268950),(1555,287236849089221411937397956634),(1558,1135044011469906035),(1561,139104932528309),(1562,16913350780),(1564,1062978719844090065),(1570,1121528813870227632),(1571,15101173963),(1576,183),(1578,711654509138894875),(1583,16174686353),(1585,16913399932),(1587,1058466873409249419),(1595,1666456664415027250),(1599,819754099772031030),(1600,981902930495455347),(1601,1040451375120064627),(1608,1139531116678127770),(1616,120960977551507),(1617,1139544860908757149),(1619,1044962122311000233),(1620,309521584070535900715809177632),(1630,616564261504849560192244039702),(1632,1008921229120831632),(1635,1139539913106628796),(1641,66499000698567076326113426),(1650,129207784546474),(1660,187),(1661,1121530462801936498),(1663,810742502202261534),(1664,864790096045736000),(1666,9298244509318241452204),(1668,1040455773099180166),(1674,1085495068646342832),(1678,1139547610761625714),(1684,123709756276893),(1686,1085496717980590253),(1690,12885426230),(1693,8892366595151787335794),(1696,1121528814205984944),(1700,1035951623783448776),(1701,139104932921525),(1703,120410952753266),(1704,139104932765865),(1708,616566986052654815771297906832),(1709,9187500967539676381337),(1711,16107618358),(1715,9187537021625127215218),(1720,9298240006267967209642),(1726,124806650757288),(1727,98967590600871),(1734,76171514195249168588603507),(1735,1040418382992457758),(1736,11437499272096421175318),(1738,98967590600782),(1740,98967926169768),(1741,1139547611097522345),(1749,8265127751551800180850),(1750,11437373169657520111647),(1753,11806208974138932191257),(1754,94911671576630870917136428),(1761,1058470171944280203),(1763,136905372786872),(1776,990912328974811250),(1780,864778000343892001),(1781,123709286514833),(1783,139103993348269),(1784,1085494517279613073),(1788,1008911880251097121),(1793,9298140900131283918875),(1797,11585046203638290464813),(1799,7896044216647773003834),(1800,864777999538044961),(1803,123705326968925),(1808,15436873824),(1809,16913318012),(1817,159),(1819,981871590654828571),(1821,9298240006262598221958),(1830,132506251927705),(1832,9187537018878160076914),(1835,15436562490),(1837,7084401006901038776476),(1842,126458267345010),(1847,1035948325248606408),(1850,990912328639283339),(1851,193),(1858,16107651130),(1859,123709823377561),(1862,616566985868164850988013240472),(1868,15704997946),(1869,15705047104),(1879,309519768837001462063827255318),(1886,96718677800160054364004384),(1888,8670960626972396986483),(1900,10469908508),(1905,132506252435616),(1909,9187564043226314358957),(1913,9187564043226314358960),(1917,623997044324473749823011897524),(1920,16107372568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc0f380011c41 0x25c335802e800b 0x140ef81d9139a 0x41c280030002) (w 0x1b9436386068003 0xbe45704003947e 0x9947758b8b1b8e 0x20c45ed40058c22)) (q (w 0x193430d8660801f 0x181c009c6870d12 0x192c607401985d6 0x206c3ce856a804b) (w 0x301c36985328053 0x1163b8856c806b 0x31fa023c42b00c1 0x29a41c88d410cb2))) (q (q (w 0x18446cd8dc705f2 0x1aa401f8d408093 0x301c17c83c106de 0x2b3a01fc9351b8e) (w 0x32f2026c6eb153e 0x14bc082824b09b2 0x185c21e82050c02 0x1ba40d18e5a809f)) (q (w 0x324427585210ca6 0x10c41b286c7160a 0x220c05d8053950e 0x8cc12b8d7c80ab) (w 0x141473a823280af 0x2f2c2998be70a36 0x117c5a6405d89d6 0x7e46ac405d80ba)))) (q (q (q (w 0x104c1ff8ab11bc2 0x31c27a86110e4a 0x11e09385dd008e 0x161202fcd4f0465) (w 0x18441758df117fe 0x18e10e80a280c3 0x21a032c57f0ffd 0xac4db40678b3e)) (q (w 0x1a627b83c48057 0x15b426c8c771611 0x1a43c484790ace 0x1be27b8b3a80d7) (w 0xbd2035cbbf00d5 0xb2401d4071817a 0x1de696803a80eb 0xea03ecd670075))) (q (q (w 0x188c01d40839b86 0x21e553803a810b 0xea044cca70075 0x38c01d408d840e) (w 0xe601c803a811f 0xea048c9ed0075 0x12401d406180c2 0xfe01f803a8093)) (q (w 0x1d4200cc0190075 0x2c0c374403b800e 0x35f400440958c2e 0x39dc0008ab88013) (w 0x20f4165803a812f 0x230c1e088b3133a 0x25e71980968137 0x2762a080eb1711))))) (q (q (q (q (w 0x29e4468e4d10d5 0x6fa054c19d01c1 0x1e2c1a340ab86ea 0xf7c5078e0a815b) (w 0x286453688ee816b 0x2b650780ac8173 0x2ee09687f30dd5 0x1b2407a40bd86de)) (q (w 0x2eac6cc80c78772 0xd941438bed0742 0x326202864b161e 0x32e6168e6f0861) (w 0x2c3c1b2882117d9 0x3652066c4050c96 0x1bac218861d0d96 0x1e92068c6e9185a))) (q (q (w 0x1bac218861d0d96 0x34433586e9185a 0x9c08c8eaf06de 0x2ae406680cb1c46) (w 0x25c73b8e57070a 0x1784202834d00ee 0x1de73b80bf139a 0x72471180ad11dd)) (q (w 0x3c47108ab90f0e 0xc6404b8e57060e 0x2fc4e685e100ee 0x31c20640779cee) (w 0x1e2c1678bab1b32 0x3241b28a0f17da 0x31e202864b161e 0x3261ba810f1d5d)))) (q (q (q (w 0x17a03bce3300ed 0x7cc093800b027e 0x102c53989f48017 0x13a41a587bc80bf) (w 0x1efc6d685f3049a 0x102c12a878b0326 0x57455940cb8232 0xa1c41083a90d0e)) (q (w 0x10ac55f864d08e6 0x14fc0608984819b 0x122c0658bc50096 0x8a43a18a8d14ae) (w 0x1e343c9815d02da 0x102c12a805f0f16 0x46406680bb06de 0x2ae4710800b004e))) (q (q (w 0x388c1e085571c66 0x1dc1a689cd03e6 0x395c73b8385012e 0x2afc194804c8017) (w 0x4c40888211afa 0x13d400c8dab07e6 0x4ca00cce65024e 0x2e344358db300a2)) (q (w 0x640138071015e 0x7cc71183c10016 0x39dc1c28e21069a 0x1dc7198ab91cae) (w 0x1ca005c097139a 0x286c1dc874303ea 0x1aec0138c0f1a3a 0x661a6821f0c96)))))) (q (q (q (q (q (w 0x1d140c4834f0385 0x2b428483a30f1a 0x6471181c90782 0x2ae4005878702e6) (w 0x39dc71083851cae 0x25c4e680771c66 0x2e73b8e33017e 0x30e200cc0c70631)) (q (w 0xec4737851717a2 0x30b41968d491536 0x12e2f083070032 0xbe017866b014d) (w 0x2ae4026c1190f55 0x14609c802f03f6 0x1e1c26f8065005d 0x12c01380c900a2))) (q (q (w 0x395c18380191c46 0x273404b834d01e2 0x9200cc5e10016 0x19141fd40259076) (w 0x4c2b98167059e 0x39dc69d868d1a92 0xdd402f4013804a 0x652025c3c100a2)) (q (w 0x261444a8743042a 0x102c06581ad0f16 0x8a418280bd069a 0x155c77180cd0096) (w 0x4640128e230782 0xba025ce33101e 0xbf43a2813308e2 0x1e1c05c8a1902e6)))) (q (q (q (w 0xf0400980270096 0x38cc1c2880f1c46 0x64012834d1cee 0x395c04b89cd0016) (w 0x74c4aa833a8027 0x39dc4e6800b0026 0x2c0088a928017 0x26a009ce331cee)) (q (w 0x27200cc8c115f6 0xf8c67f402594b2 0x230404580910046 0x15cc03540239156) (w 0x1e2c41e890d15b2 0x6475e83c11952 0x2c5401188c315f6 0xc1c455834d1182))) (q (q (w 0x9420e4023916a 0x150465488c30c96 0xa1c26588f0804b 0x283c51583a10496) (w 0x1e2c0828e370326 0xefc4118131055a 0x94013802310fe 0x22ac1a688c1162a)) (q (w 0x612011c8b5060e 0x66a012c08b00fe 0x9400c817f0d36 0x305401c8c5f002a) (w 0x22d40118007144a 0x22ac1a688c1162a 0x16a40488184802b 0x123c05a40198116))))) (q (q (q (q (w 0x20f43c5850b0aa6 0x3af41e08ca9007a 0x217400c88c315f6 0x230433786291c9a) (w 0x8dc6da4019860e 0x39c3af876502d6 0x64c5078a2b003e 0xab43c5816902ca)) (q (w 0x21fc1df88230262 0x23042f686290032 0x20ca00cc3071142 0x37a200fc1d317aa) (w 0x74c00f8e4d04b2 0x22a445580150032 0x441a688c1162a 0x38cc0098e770016))) (q (q (w 0x447198bf88027 0x46009800b1cee 0x3202009c36f1865 0x1ba437586c70bea) (w 0x6673b8a96802b 0x7e5f880c314d1 0x37bc5fa81591332 0xd3473b80110016)) (q (w 0xc1c0558f008047 0x130c742899902e6 0x96005801102b2 0x39dc707810d10c9) (w 0x2fd4012402f804e 0x2a4c6f7800b0022 0x562011c0190046 0x9600580111866)))) (q (q (q (w 0x4473b804f00a5 0x209c02b40398016 0x23c58f835d0082 0xe4328859b08e6) (w 0x1062ec80110016 0x202437282ff1d09 0xa2c1b280850c2e 0x444cc81590ca6)) (q (w 0x194c1b2404b8016 0x7c53481590c2e 0x4641d685d90096 0x640118041004e) (w 0xd3473b80110016 0x2cc1488a76803f 0x10cc37583991d0a 0x46400f861901be))) (q (q (w 0x2c0118041004e 0xd9200fc34d0022 0x1baa025c65305b6 0xdbc02580250c32) (w 0xeb4008800b003e 0x7e54980230082 0x320c5f88b4b1795 0x183461940258d92)) (q (w 0x2c00880250ca2 0x2cbc28a8bca804b 0x12e64184310d8e 0x2c4418386a915b5) (w 0x125424c8e85165e 0x194c14586410096 0x13e2ec800b0022 0x3c02028cd510861))))))) (q (q (q (q (q (q (w 0x5cc18380ab1822 0x4400584c31d0a 0x13c1b7801480a7 0x4401280531afa) (w 0x22bc3fe40158016 0x13e4cc802e804b 0x4641cd86650049 0x13c1838013004b)) (q (w 0x8c00f8015004e 0x4e1a680110032 0x7426f89170e5d 0xc1c012401d927e) (w 0x46404287d3003a 0x194c3208469004e 0x7c01180150516 0x1a42012c34d0032))) (q (q (w 0x20145728c170a1a 0x137c3e7880b0f86 0x250c49f801d0ea6 0x7614c86ef119a) (w 0x2232027c0950dd5 0xae402784950e5e 0x1004332801d060e 0x941b7837306e2)) (q (w 0x194c145864108d2 0x9c08c85d90dae 0x64011801f002a 0x761a680110016) (w 0x2c0088c11005d 0x200c0494025869a 0x269446e83bd0776 0x3644067805f0eea)))) (q (q (q (w 0x17b43148025060e 0x9c08c86ef0dae 0x10cc130834d002a 0xd8c005801101be) (w 0x4c00e8d7d0c32 0x8c00c80110016 0x4e0518a93003e 0x22c0488d4b0cf5)) (q (w 0x2c00880130c22 0x1542ec80388027 0x5600580111cee 0x4a00ecc8300a1) (w 0x79c67f40139c66 0x37bc49889991a02 0x4473b8e3317ea 0x356a00fc0130016))) (q (q (w 0xeb4033804f0e5e 0xafa011c999000e 0x30446be86530516 0x24c460a899900f6) (w 0x4473b8e33144a 0x328a012c0130016 0x1b244cc80a50102 0x7e012801e805f)) (q (w 0x2fd40178def0dc5 0x39dc009800b0022 0x8c60a4025803e 0x2c0088e331262) (w 0x8e0128e770026 0x199471980591169 0x176401189a309be 0x25044dc8307004a))))) (q (q (q (q (w 0x4c01d8629003e 0x18440018316803f 0x4473b8013003e 0x35fc00440038016) (w 0x1545f78bf517e2 0x190a004ce770b26 0x1b92006c00d08fa 0x343648bf10f96)) (q (w 0x2fd44ca400d97ea 0x19442d28ce5163e 0x266f78009001a 0x9d43638b750861) (w 0x18643758b670b9a 0x1040bd83e6801b 0x341d78b31198e 0x2fc40048e771afa))) (q (q (w 0x4400580030b26 0x1a4c1838e84801b 0x92c1ce87751006 0x9c5ba84dd06de) (w 0x185c2e68a690dd6 0x1b1c2398431002a 0x22c59788270d52 0x39dc2c9800d0486)) (q (w 0x4400180090bb2 0x69a006c34d0016 0x35f45f88a711332 0x3c0408780ce8027) (w 0x180421984c31d0a 0x366c608802704ea 0xc004801d0dd6 0x4430c800d069a)))) (q (q (q (w 0x216c20840158016 0xa1c2618e851526 0x311c3a08c110c82 0x194430c8721001a) (w 0x169466383e70772 0x240098015048a 0xd3400580110006 0x33c742401d9cee)) (q (w 0x2c60880af0986 0x10cc1a680270022 0x5430c872101be 0x2c0018009001a) (w 0x240098e330022 0x39dc1a6800b0022 0x1c00e40138006 0x315461340138026))) (q (q (w 0x29a42618e851d0e 0x173435483b906d6 0x39dc3978b2f0e12 0x9c329808b0486) (w 0x2400680130096 0xd3400580110006 0x137c62a855a802b 0x130c74288071c66)) (q (w 0x185c37286a902ee 0x542b985a914e2 0x242ec804b004e 0xd3400580110006) (w 0x26009808b001a 0x242d28c47104d 0x3422001c0030026 0x1c5128931010e)))))) (q (q (q (q (q (w 0x28ec444400783a6 0x2e1c1b787ab09fe 0x1ba471d810501ba 0x10c404180330f52) (w 0x29dc2a18f008013 0x464374836f0722 0x2a4c1838009004e 0x1c0518c631d0a)) (q (w 0x26b421984310d96 0x26542ff86030162 0x38cc5fa80751042 0x35c432f82870c7a) (w 0xc008834d1cee 0x2c2411640078016 0xdc40d802900de 0x184437f85fd064e))) (q (q (w 0x2c0018011000e 0x2c24019822e800f 0x258c02287711942 0x1c202847319ca) (w 0x8ca003c0030016 0xb02004c069177e 0x1bac3748d7d0c2e 0x17c780836f1822)) (q (w 0xc1c1e081e705ce 0x318c7428a971526 0x9c73b8e330146 0x44001800700ba) (w 0x1352006c34d0016 0xedc6a08a6118be 0x4c31a84a88027 0x2c0018011001a)))) (q (q (q (w 0x24780400d800e 0x3a1454b8a9305ce 0x2c73b8e3318c6 0x3b6409a40098006) (w 0xc1c009c119009a 0x30546318e851526 0x9c760859d1c66 0xd3473b808f0012)) (q (w 0x2600680070006 0x2a5c18383c115ad 0x15b40ae8c631d0a 0x2455884a109b2) (w 0x1c2ec80031cee 0x3112003c00d08e6 0x340038abf1042 0x2a2003c00b0022))) (q (q (w 0x94c0a684f902e6 0x28c6318a971526 0xc7428e770986 0x38cc54940099c66) (w 0x28c0f38a92801b 0x2400ace330032 0x2dc0d9401d800e 0x2345c5851f036e)) (q (w 0x206c2188369180e 0x10bc5a6401f985a 0xd141dc8611003e 0x57473b85790212) (w 0x4400588a90c42 0x24ec73b8937003a 0xc4a789410af2 0x7e7198007127e))))) (q (q (q (q (w 0x255c4a983790411 0x39dc455895912ce 0x18440a88b4c8047 0x380c055887d004b) (w 0xc1c005801d1186 0xc0038023003e 0x9443740298022 0x2932017c8b305ce)) (q (w 0x7b437540338af2 0x22d44778a0f0f16 0x8c014802f0066 0x7430880070006) (w 0x7c18380110016 0x9449840079c66 0xc73b80071c66 0x1e008800b003a))) (q (q (w 0x371c60883910cf5 0x11e432a805c803b 0x1a45df823f0106 0x38cc54982e71e02) (w 0x3a146318a970516 0x2c0088003000e 0x19cc37c401f9cee 0x1f8c41780430b8e)) (q (w 0x23540be801b0f8e 0xdc408c86651306 0x6e18383c100be 0x10d43b483e1090d) (w 0x27144c4810b0476 0xdc41b9801b11da 0xc1c314811900be 0x9c14c800d0782)))) (q (q (q (w 0x28c631834d003e 0x1c2f68e85152e 0x2473b800b0006 0x2440887988013) (w 0x54003800b0022 0xbc466085548013 0x2415b879914c2 0x1c001800b0022)) (q (w 0x4147578c62800f 0x1b471d837504de 0x8442ca8c6700de 0x36342e640099a52) (w 0x34a410a8009075e 0x2f0c02e40098b2a 0x2efc00b8083011e 0x362dd833700d2))) (q (q (w 0xb9c0068013004d 0xc1c0048c631526 0x44005834d1d0a 0x2600c80070006) (w 0xb643cb8e17108d 0x283c070878b104a 0x23bc0b986651e02 0x2a4c1e084f905ce)) (q (w 0x3a1418384c318c6 0x6400880070006 0x8f2004ce330012 0x22dc018805b013e) (w 0x88431b86350ace 0x745fa827501be 0xda43cc8d4102b2 0x17342688e771df6)))))))) (q (q (q (q (q (w 0x371c1a18b4d0a3e 0x20643ce85d1180e 0x2430880070006 0x26719800b0022) (w 0x199470889eb1bd5 0x1c73b846d018a 0x36719800903a6 0x3430888190ba1)) (q (w 0xc003800903a6 0xf2001c00b0022 0x185c32286eb06de 0x11cc14584311542) (w 0x33ec72881590d52 0xf0403e85dd058e 0x3a1454b802d18c6 0x2c00180110662))) (q (q (w 0x27e2003ce77069a 0x18c2618c63036a 0xcc473b8a97000e 0x3a1404c834d0022) (w 0x2c00186291b1e 0x79c05140079c66 0xc3148d8f0032 0x2671980070016)) (q (w 0x240508e330041 0xc00381d31cee 0x116c00740078016 0x280c34086bd0862) (w 0x1c30882c719f6 0x2c00880030bba 0x1e12f8003869a 0xc73b80011575)))) (q (q (q (w 0xc4e540099c66 0x19ec3648c068017 0x22c00185e30112 0x2aa400380090c22) (w 0x1c004800b0c22 0x273c1b48d04801b 0x3a340a58034801f 0x3bcc6e38d1503ee)) (q (w 0x206c2e883690c22 0x8340dc40118bc6 0x2d3442480790a3e 0x184400e8c07011a) (w 0x4c3ce8cd28027 0xb9c193899300d2 0x1c00580090bc6 0x3a6c55d800d186a))) (q (q (w 0x4e0018e991cee 0xda434c8c4516f9 0x11c0308005180e 0x293456285730026) (w 0x3a6c5de8e990066 0xc1a68e77186a 0x24005800d000e 0x38cc6fc40059c66)) (q (w 0x39dc002802b0cd2 0x4400740058006 0x2c0048611000a 0xd340018007001a) (w 0x314445340039cee 0x673b80010006 0x357a002c0030281 0x34d2003cc510006))))) (q (q (w 0x51a004c0031cee 0x274a005cc510006 0x3144024400d8006 0x3e00380031cee) (w 0x240078c51007d 0x40038003001a 0x33e471980050016 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,Z807,Z1606,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z298 u66 66),Z3942,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1011 82),Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z498,(R Z4019 u23 23),Z498,Z498⟩,Z1239,(R Z2115 u97 97),Z3223⟩,⟨⟨Z652,(R Z4105 u103 103),Z652,Z652⟩,Z1413,Z2341,Z3593⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,(R u34 (R u1 Z1669 1) 34),Z2693⟩,⟨⟨(R Z350 u103 103),Z3961,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z541,(R Z4038 u103 103),Z541,Z541⟩,Z1286,(R Z2166 u108 108),Z3337⟩,⟨⟨Z702,Z4123,Z702,Z702⟩,(R (R Z1469 u31 31) u61 61),Z2367,Z3639⟩⟩,⟨⟨⟨Z176,Z3902,Z176,Z176⟩,(R u82 Z903 82),Z1782,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,Z1156,Z2031,Z2997⟩,⟨⟨Z588,Z4056,Z588,Z588⟩,(R u82 Z1328 82),Z2229,Z3456⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,Z1504,Z2453,Z3718⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3922 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,Z1370,Z2307,Z3510⟩,⟨⟨Z784,Z4164,Z784,Z784⟩,Z1542,(R (R Z2538 u97 97) u114 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z812,(R (R Z1628 u31 31) u64 64),Z2655⟩,⟨⟨Z305,Z3946,Z305,Z305⟩,(R Z1046 u23 23),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z517,(R Z4024 u23 23),Z517,Z517⟩,Z1251,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z659,(R Z4110 u103 103),Z659,Z659⟩,Z1428,Z2349,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2700⟩,⟨⟨Z354,Z3965,Z354,Z354⟩,(R u18 Z1094 18),(R u55 Z1961 55),Z2965⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,(R u18 Z1293 18),(R (R Z2195 u47 47) u59 59),Z3384⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,(R u95 Z1474 95),Z2371,Z3656⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3907,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,Z2776⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u95 Z1166 95),Z2053,Z3004⟩,⟨⟨Z596,Z4061,Z596,Z596⟩,(R u82 Z1334 82),Z2235,Z3464⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4151,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1514,(R (R Z2460 u47 47) u64 64),Z3730⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3926,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),Z1852,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,Z2089,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z626,(R Z4079 u103 103),Z626,Z626⟩,Z1381,(R Z2324 u111 111),Z3546⟩,⟨Z788,Z1548,(R u34 (R u18 Z2560 18) 34),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3854,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z816,(R u95 Z1635 95),Z2678⟩,⟨⟨Z318,Z3951,Z318,Z318⟩,Z1064,(R u34 Z1923 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z524,(R Z4029 u23 23),Z524,Z524⟩,Z1265,(R u34 Z2135 34),Z3319⟩,⟨⟨Z667,Z4114,Z667,Z667⟩,Z1436,Z2357,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u55 Z2713 55)⟩,⟨⟨Z389,Z3970,Z389,Z389⟩,(R u82 Z1109 82),(R u55 Z1974 55),Z2977⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R u18 Z1303 18),(R (R Z2218 u108 108) u111 111),Z3412⟩,⟨⟨Z719,Z4132,Z719,Z719⟩,Z1481,Z2377,Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3913,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z940 u23 23),(R u34 Z1811 34),Z2787⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,Z2057,(R Z3015 u114 114)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1355,Z2242,Z3489⟩,⟨⟨(R Z772 u111 111),Z4156,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1533,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3739⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,Z995,Z1875,(R u55 Z2860 55)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1224,Z2096,Z3196⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,Z1395,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨Z792,(R u127 (R u95 Z1589 95) 127),(R u55 Z2607 55),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z820,(R Z1658 u128 128),Z2682⟩,⟨⟨Z331,Z3957,Z331,Z331⟩,Z1076,(R u98 Z1938 98),Z2946⟩,⟨⟨Z531,(R Z4033 u23 23),Z531,Z531⟩,Z1277,(R u98 Z2152 98),Z3325⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1440,Z2362,Z3632⟩⟩,⟨⟨⟨Z139,Z3898,Z139,Z139⟩,(R u18 Z894 18),Z1763,Z2736⟩,⟨⟨Z398,Z3975,Z398,Z398⟩,(R u82 Z1119 82),Z2013,Z2991⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨Z723,Z4137,Z723,Z723⟩,Z1500,Z2381,Z3703⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3917,(R u1 Z213 1),(R u1 Z213 1)⟩,Z961,Z1824,Z2794⟩,⟨⟨(R u1 Z424 1),Z3995,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1202,Z2064,Z3087⟩,⟨⟨(R Z616 u108 108),Z4070,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨⟨Z780,Z4160,Z780,Z780⟩,Z1538,Z2488,Z3758⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,(R u82 Z1007 82),Z1898,(R u55 Z2866 55)⟩,⟨⟨(R Z484 u2 2),Z4015,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1228,Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z646,Z4099,Z646,Z646⟩,Z1404,Z2332,Z3578⟩,⟨Z796,(R u127 (R u95 Z1597 95) 127),Z2630,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3835,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,Z1617,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z300,(R Z3943 u23 23),Z300,Z300⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4020 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z653,(R Z4106 u103 103),Z653,Z653⟩,Z1423,Z2343,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z826,(R u34 Z1719 34),(R Z2696 u114 114)⟩,⟨⟨(R Z351 u103 103),Z3962,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,Z1287,Z2170,Z3339⟩,⟨⟨Z703,Z4124,Z703,Z703⟩,(R (R Z1470 u31 31) u61 61),Z2368,Z3641⟩⟩,⟨⟨⟨Z184,Z3903,Z184,Z184⟩,(R u82 Z906 82),Z1792,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u95 Z1157 95),Z2034,Z2998⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,(R u82 Z1329 82),Z2230,Z3460⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4143,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1509,(R (R Z2456 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3923,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,Z2083,Z3112⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,(R u95 Z1372 95),Z2309,Z3521⟩,⟨⟨Z785,Z4165,Z785,Z785⟩,Z1545,(R (R Z2539 u97 97) u114 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,Z813,(R (R Z1629 u31 31) u64 64),Z2656⟩,⟨⟨Z307,Z3947,Z307,Z307⟩,Z1053,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z518,(R Z4025 u23 23),Z518,Z518⟩,Z1256,(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨⟨Z663,(R Z4111 u103 103),Z663,Z663⟩,Z1430,Z2351,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R u55 Z2703 55)⟩,⟨⟨Z363,Z3966,Z363,Z363⟩,(R u18 Z1095 18),(R u55 Z1964 55),Z2966⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨⟨Z715,Z4129,Z715,Z715⟩,(R u95 Z1475 95),Z2374,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3909,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R u34 Z1800 34),Z2781⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1169 95),Z2054,Z3007⟩,⟨⟨Z597,Z4062,Z597,Z597⟩,Z1337,Z2236,Z3465⟩,⟨⟨(R u95 Z753 95),Z4153,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1515,Z2476,Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3928 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z982 18),Z1854,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,Z2091,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,(R u95 Z1384 95),(R (R Z2325 u111 111) u125 125),Z3547⟩,⟨Z789,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34),Z3793⟩⟩⟩,⟨⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z817,(R u95 Z1638 95),Z2679⟩,⟨⟨(R Z323 u23 23),Z3952,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1065,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z525,(R Z4030 u23 23),Z525,Z525⟩,Z1268,(R u34 Z2137 34),Z3321⟩,⟨⟨Z668,Z4115,Z668,Z668⟩,Z1437,Z2358,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),Z1746,(R u55 Z2716 55)⟩,⟨⟨Z392,Z3971,Z392,Z392⟩,(R u82 Z1113 82),(R u55 Z1977 55),Z2978⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R u18 Z1305 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3417⟩,⟨⟨Z720,Z4133,Z720,Z720⟩,(R u95 Z1484 95),Z2378,Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3914,(R u1 Z206 1),(R u1 Z206 1)⟩,Z950,(R u34 Z1812 34),Z2788⟩,⟨⟨(R u1 Z420 1),Z3988,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,(R Z2058 u103 103),(R Z3016 u114 114)⟩,⟨⟨(R Z613 u108 108),(R Z4067 u103 103),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1362 u31 31),Z2243,Z3491⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1534,(R (R Z2485 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨Z261,Z3934,Z261,Z261⟩,(R u82 Z997 82),Z1886,(R u55 Z2862 55)⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,Z1225,Z2097,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z634,Z4091,Z634,Z634⟩,Z1399,Z2329,Z3572⟩,⟨Z793,(R u127 (R u95 Z1592 95) 127),(R u55 Z2613 55),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,Z821,(R u34 (R u1 Z1663 1) 34),Z2690⟩,⟨⟨Z332,Z3958,Z332,Z332⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2947⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,Z1280,(R u98 Z2160 98),Z3327⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,Z1441,Z2363,Z3633⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,(R u18 (R Z900 u2 2) 18),Z1769,Z2745⟩,⟨⟨Z399,Z3976,Z399,Z399⟩,(R u82 Z1120 82),Z2016,Z2992⟩,⟨⟨Z564,(R Z4053 u103 103),Z564,Z564⟩,(R u82 Z1322 82),Z2224,Z3439⟩,⟨⟨Z724,Z4138,Z724,Z724⟩,Z1501,Z2435,Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,Z962,(R u98 Z1826 98),Z2795⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1205 u23 23),Z2067,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z617 u108 108),Z4071,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3498⟩,⟨⟨Z781,Z4161,Z781,Z781⟩,Z1539,Z2511,Z3759⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,(R u82 Z1008 82),(R (R Z1899 u97 97) u103 103),(R u55 Z2869 55)⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1229,Z2109,Z3220⟩,⟨⟨Z648,Z4101,Z648,Z648⟩,Z1406,Z2333,Z3579⟩,⟨Z797,(R u127 (R u95 Z1598 95) 127),Z2636,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,Z809,Z1618,Z2647⟩,⟨⟨Z302,Z3944,Z302,Z302⟩,Z1021,(R u34 Z1910 34),(R Z2908 u119 119)⟩,⟨⟨Z512,(R (R Z4022 u23 23) u103 103),Z512,Z512⟩,Z1247,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z654,(R Z4108 u103 103),Z654,Z654⟩,Z1424,Z2344,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R Z2697 u114 114)⟩,⟨⟨(R Z352 u103 103),(R Z3963 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u18 Z1088 18),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨⟨Z709,Z4125,Z709,Z709⟩,(R (R Z1471 u31 31) u61 61),Z2369,Z3642⟩⟩,⟨⟨⟨Z185,Z3904,Z185,Z185⟩,(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),Z2753⟩,⟨⟨Z404,(R Z3981 u23 23),Z404,Z404⟩,(R u95 Z1160 95),Z2051,Z3001⟩,⟨⟨Z593,Z4059,Z593,Z593⟩,(R u82 Z1331 82),Z2231,Z3462⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4145,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1510,(R (R Z2458 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3924,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u98 Z1841 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2086,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z624,Z4077,Z624,Z624⟩,(R u95 Z1373 95),Z2311,Z3524⟩,⟨⟨Z786,Z4166,Z786,Z786⟩,Z1546,(R u34 (R u18 Z2551 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,Z814,(R (R Z1630 u31 31) u64 64),Z2668⟩,⟨⟨Z309,(R Z3949 u103 103),Z309,Z309⟩,Z1058,(R u34 Z1918 34),Z2912⟩,⟨⟨Z519,(R Z4026 u23 23),Z519,Z519⟩,Z1259,(R u34 Z2131 34),Z3317⟩,⟨⟨Z664,(R Z4112 u103 103),Z664,Z664⟩,Z1432,Z2354,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R u55 Z2704 55)⟩,⟨⟨Z377,Z3967,Z377,Z377⟩,(R u82 Z1103 82),(R u55 Z1968 55),Z2968⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,(R u18 Z1299 18),Z2211,Z3395⟩,⟨⟨Z716,Z4130,Z716,Z716⟩,(R u95 Z1476 95),Z2375,Z3680⟩⟩,⟨⟨⟨Z194,Z3910,Z194,Z194⟩,Z937,(R u34 Z1802 34),Z2782⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1178 u119 119),Z2055,Z3010⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,Z1341,Z2240,Z3467⟩,⟨⟨(R u95 Z756 95),Z4154,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1516,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),Z1866,(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,Z2093,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z790,(R u127 (R u95 Z1586 95) 127),Z2594,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,Z818,(R u95 Z1640 95),Z2680⟩,⟨⟨Z328,Z3955,Z328,Z328⟩,Z1069,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z529,(R Z4031 u23 23),Z529,Z529⟩,Z1271,(R u98 Z2148 98),Z3323⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,Z1438,Z2359,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z886 18),Z1751,Z2732⟩,⟨⟨Z393,Z3972,Z393,Z393⟩,(R u82 Z1114 82),(R Z1980 u47 47),Z2989⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u18 Z1306 18),(R (R Z2220 u108 108) u123 123),Z3424⟩,⟨⟨Z721,Z4135,Z721,Z721⟩,(R u95 Z1485 95),Z2379,Z3690⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,Z952,(R u34 Z1813 34),Z2789⟩,⟨⟨(R u1 Z421 1),(R Z3993 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,(R Z2059 u103 103),(R Z3017 u114 114)⟩,⟨⟨(R Z614 u108 108),Z4068,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3493⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1535,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3935,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z998 82),Z1887,(R u55 Z2863 55)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1226,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z643,Z4093,Z643,Z643⟩,Z1400,Z2330,Z3574⟩,⟨Z794,(R u127 (R u95 Z1594 95) 127),Z2623,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,Z822,(R u34 (R u1 Z1666 1) 34),Z2691⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,(R u18 Z1081 18),(R u98 Z1943 98),Z2948⟩,⟨⟨Z536,Z4035,Z536,Z536⟩,Z1282,(R u98 Z2161 98),Z3328⟩,⟨⟨Z699,Z4121,Z699,Z699⟩,Z1442,Z2364,Z3635⟩⟩,⟨⟨⟨Z159,(R Z3900 u23 23),Z159,Z159⟩,(R u82 Z901 82),Z1780,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,(R u82 Z1121 82),Z2019,Z2994⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u82 Z1323 82),Z2226,Z3445⟩,⟨⟨Z726,Z4139,Z726,Z726⟩,Z1502,Z2448,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3919,(R u65 Z225 65),(R u65 Z225 65)⟩,Z964,(R u98 Z1828 98),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2070,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,(R u95 Z1368 95),(R (R Z2300 u47 47) u61 61),Z3501⟩,⟨⟨Z782,Z4162,Z782,Z782⟩,Z1540,Z2525,Z3760⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3939,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1009 82),(R (R Z1900 u97 97) u103 103),Z2897⟩,⟨⟨Z489,(R Z4017 u23 23),Z489,Z489⟩,Z1235,(R Z2112 u97 97),Z3221⟩,⟨⟨Z650,(R Z4103 u103 103),Z650,Z650⟩,Z1407,Z2337,Z3589⟩,⟨Z804,(R u127 (R u95 Z1599 95) 127),(R (R Z2641 u119 119) u123 123),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R Z1627 u31 31),Z2652⟩,⟨⟨Z304,Z3945,Z304,Z304⟩,Z1023,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z513,(R Z4023 u23 23),Z513,Z513⟩,Z1248,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z657,(R Z4109 u103 103),Z657,Z657⟩,Z1426,Z2345,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1723 34),(R Z2699 u114 114)⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R u18 Z1089 18),Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3372⟩,⟨⟨Z713,Z4127,Z713,Z713⟩,(R (R Z1473 u31 31) u61 61),Z2370,Z3644⟩⟩,⟨⟨⟨Z187,(R Z3906 u103 103),Z187,Z187⟩,(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),Z2773⟩,⟨⟨Z405,(R Z3982 u23 23),Z405,Z405⟩,(R u95 Z1163 95),Z2052,Z3003⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R u82 Z1332 82),Z2233,Z3463⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4149,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1513,(R (R Z2459 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3925,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),(R Z1850 u108 108),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,(R u95 Z1379 95),(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨⟨Z787,Z4167,Z787,Z787⟩,Z1547,(R u34 (R u18 Z2557 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,(R (R Z1631 u31 31) u64 64),Z2670⟩,⟨⟨Z315,Z3950,Z315,Z315⟩,Z1059,(R u34 Z1922 34),Z2922⟩,⟨⟨Z522,(R Z4028 u23 23),Z522,Z522⟩,Z1260,(R u34 Z2132 34),Z3318⟩,⟨⟨Z665,(R Z4113 u103 103),Z665,Z665⟩,Z1433,Z2356,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2710⟩,⟨⟨Z386,(R Z3969 u103 103),Z386,Z386⟩,(R u82 Z1107 82),(R u55 Z1970 55),Z2969⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,(R u18 Z1302 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3399⟩,⟨⟨Z718,Z4131,Z718,Z718⟩,Z1478,Z2376,Z3683⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3912,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z939 u23 23),(R u34 Z1810 34),Z2783⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2056,(R Z3013 u114 114)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,Z1344,Z2241,Z3488⟩,⟨⟨(R u95 Z762 95),Z4155,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1532,(R (R Z2483 u108 108) u111 111),Z3737⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,(R u18 Z985 18),Z1867,Z2859⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,Z2094,Z3177⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,Z1394,(R Z2327 u125 125),Z3559⟩,⟨Z791,(R u127 (R u95 Z1588 95) 127),(R u55 Z2601 55),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,Z819,Z1644,Z2681⟩,⟨⟨Z329,Z3956,Z329,Z329⟩,Z1070,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z530,(R Z4032 u23 23),Z530,Z530⟩,Z1274,(R u98 Z2151 98),Z3324⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1439,Z2361,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z890 18),Z1753,Z2733⟩,⟨⟨Z394,Z3973,Z394,Z394⟩,(R u82 Z1115 82),Z2011,Z2990⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R u82 Z1316 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3432⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,Z1490,Z2380,Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,Z953,(R u34 Z1815 34),Z2793⟩,⟨⟨(R u1 Z423 1),(R Z3994 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,(R Z2060 u103 103),Z3071⟩,⟨⟨(R Z615 u108 108),Z4069,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3495⟩,⟨⟨Z779,Z4159,Z779,Z779⟩,Z1536,(R (R Z2487 u108 108) u128 128),Z3756⟩⟩,⟨⟨⟨Z275,Z3936,Z275,Z275⟩,(R u82 Z1000 82),Z1888,(R u55 Z2865 55)⟩,⟨⟨(R Z483 u2 2),Z4014,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1227,Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z645,Z4095,Z645,Z645⟩,Z1401,Z2331,Z3575⟩,⟨Z795,(R u127 (R u95 Z1595 95) 127),Z2624,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z823,(R u34 (R u1 Z1668 1) 34),Z2692⟩,⟨⟨(R Z348 u103 103),Z3960,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1082 18),(R u98 Z1944 98),Z2958⟩,⟨⟨Z539,Z4036,Z539,Z539⟩,Z1283,(R u98 Z2163 98),Z3333⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,Z1447,Z2365,Z3637⟩⟩,⟨⟨⟨Z172,Z3901,Z172,Z172⟩,(R u82 Z902 82),Z1781,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,Z1126,Z2020,Z2995⟩,⟨⟨Z571,Z4055,Z571,Z571⟩,(R u82 Z1325 82),Z2228,Z3452⟩,⟨⟨Z729,Z4140,Z729,Z729⟩,Z1503,Z2450,Z3716⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3921,(R u65 Z226 65),(R u65 Z226 65)⟩,Z967,(R u98 Z1829 98),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2076,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z620,Z4074,Z620,Z620⟩,Z1369,(R (R Z2302 u47 47) u61 61),Z3505⟩,⟨⟨Z783,Z4163,Z783,Z783⟩,Z1541,(R (R Z2537 u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3940,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),Z2898⟩,⟨⟨Z497,(R Z4018 u23 23),Z497,Z497⟩,Z1236,(R Z2114 u97 97),Z3222⟩,⟨⟨Z651,(R Z4104 u103 103),Z651,Z651⟩,Z1412,Z2339,Z3591⟩,⟨Z805,(R u95 Z1600 95),(R (R Z2642 u119 119) u123 123),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
