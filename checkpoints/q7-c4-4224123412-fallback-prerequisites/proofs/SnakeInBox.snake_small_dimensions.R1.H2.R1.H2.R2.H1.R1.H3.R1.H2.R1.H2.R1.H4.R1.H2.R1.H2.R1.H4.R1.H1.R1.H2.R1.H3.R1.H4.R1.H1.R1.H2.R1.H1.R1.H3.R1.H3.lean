import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 155655) (lf 1581209) (lf 208914994790460) (lf 155655)) (node (lf 46731190542357) (lf 129207314784459) (lf 3514795) (lf 46731190542357)) (node (lf 10805813401) (lf 972895731106496662) (lf 1966192) (lf 10805813401)) (node (lf 792729753094504590) (lf 1630362445917470794) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 13356032135) (lf 1548349) (lf 3375389) (lf 13356032135)) (node (lf 963853893275631750) (lf 15906611405) (lf 3449251) (lf 963853893275631750)) (node (lf 127005338427527) (lf 121510733439179) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953460909) (lf 132507057627309) (lf 12953460909) (lf 12953460909))) (node (node (lf 13624500363) (lf 175926223011888) (lf 3522863) (lf 13624500363)) (node (lf 120407060603019) (lf 120410953392339) (lf 119857237147676) (lf 120407060603019)) (node (lf 58827831894059) (lf 121510666272924) (lf 58827831894059) (lf 58827831894059)) (node (lf 102816619585683) (lf 1085498367919587536) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 792721504878035080) (lf 117661167575174) (lf 3293509) (lf 792721504878035080)) (node (lf 121508719763613) (lf 14832836821) (lf 131953878499386) (lf 121508719763613)) (node (lf 11879686315) (lf 1071984270166999238) (lf 11879686315) (lf 11879686315)) (node (lf 3691405351) (lf 1675403390463148084) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 1204363) (lf 1414163272303001642) (lf 1949918) (lf 1204363)) (node (lf 117108525703317) (lf 128657491853515) (lf 3391851) (lf 117108525703317)) (node (lf 1417385) (lf 14564384981) (lf 131957099724906) (lf 1417385)) (node (lf 1071952929991475342) (lf 131407546245323) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 13490135177) (lf 4362575917) (lf 3473695) (lf 13490135177)) (node (lf 10268893333) (lf 183623811153990) (lf 3391869) (lf 10268893333)) (node (lf 1035927981128999046) (lf 8191345281055680184474) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132504104607913) (lf 16175194347) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 95118293049483) (lf 12953460897) (lf 3391803) (lf 95118293049483)) (node (lf 837755303000948874) (lf 133605361377491) (lf 1425454) (lf 837755303000948874)) (node (lf 102815948431499) (lf 1859683) (lf 102815948431499) (lf 102815948431499)) (node (lf 837769598330101906) (lf 1990771) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 936845490254889096) (lf 14027399367) (lf 3408207) (lf 936845490254889096)) (node (lf 8117414157133615939732) (lf 16443416725) (lf 128655746220096) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 1071983720075411622) (lf 12685025453) (lf 12685025453)) (node (lf 12282388647) (lf 942183) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 10134560903) (lf 103916399648939) (lf 3350935) (lf 10134560903)) (node (lf 5838675991) (lf 7315496973) (lf 3285391) (lf 5838675991)) (node (lf 1368103) (lf 14564384921) (lf 1368103) (lf 1368103)) (node (lf 62126769446953) (lf 1071986469458493610) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 10403029131) (lf 103916399599773) (lf 3195173) (lf 10403029131)) (node (lf 3959660571) (lf 1712209) (lf 85772107743256) (lf 3959660571)) (node (lf 15637749927) (lf 1810525) (lf 15637749927) (lf 15637749927)) (node (lf 1466419) (lf 16040943791) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 1745097) (lf 3350935) (lf 1171471)) (node (lf 981886983751221386) (lf 1089990970954121427) (lf 1490998) (lf 981886983751221386)) (node (lf 129205167055019) (lf 16242262243) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852171285) (lf 133605898215603) (lf 7852171285) (lf 7852171285))) (node (node (lf 12013707411) (lf 14564335817) (lf 3342675) (lf 12013707411)) (node (lf 157232310468630) (lf 119311441748167) (lf 126458199326806) (lf 157232310468630)) (node (lf 15906349229) (lf 132506789404873) (lf 15906349229) (lf 15906349229)) (node (lf 1499317) (lf 843831) (lf 1499317) (lf 1499317)))) (node (node (node (lf 11208351879) (lf 103366643826842) (lf 3547567) (lf 11208351879)) (node (lf 118209782161559) (lf 13758980237) (lf 3539313) (lf 118209782161559)) (node (lf 127005875314855) (lf 1558296054712647754) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702697) (lf 7584194667) (lf 11879702697) (lf 11879702697))) (node (node (lf 11476787339) (lf 864795044787683484) (lf 3359023) (lf 11476787339)) (node (lf 6107389979) (lf 16174948553) (lf 100066027552796) (lf 6107389979)) (node (lf 1384585) (lf 121510733455517) (lf 1384585) (lf 1384585)) (node (lf 102816619602099) (lf 1657386792527921200) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 11745222795) (lf 12027736550504451858438) (lf 3506497) (lf 11745222795)) (node (lf 103914654638235) (lf 7852433429) (lf 119859250413626) (lf 103914654638235)) (node (lf 1053937981860438154) (lf 128108608643239) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1548469) (lf 133605831098546) (lf 1548469) (lf 1548469))) (node (node (lf 12013756563) (lf 15638012041) (lf 3490139) (lf 12013756563)) (node (lf 1318945) (lf 118211661586583) (lf 128657491050586) (lf 1318945)) (node (lf 1360113478899417102) (lf 16175145161) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1499289) (lf 2007257) (lf 1499289) (lf 1499289))))) (node (node (node (node (lf 141838208024582) (lf 1384601) (lf 208914994659388) (lf 141838208024582)) (node (lf 86321931657363) (lf 120410282221707) (lf 3211625) (lf 86321931657363)) (node (lf 12953329821) (lf 999917878962077846) (lf 1982578) (lf 12953329821)) (node (lf 1071953480082866342) (lf 1630362445917470762) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 7305658333200028598407) (lf 4362575931) (lf 3359007) (lf 7305658333200028598407)) (node (lf 10330573015638421454868) (lf 14832738445) (lf 3187075) (lf 10330573015638421454868)) (node (lf 127005875298439) (lf 122610245066955) (lf 127005875298439) (lf 127005875298439)) (node (lf 132504104607917) (lf 131957302050988) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7453250302387237781643) (lf 175926223011872) (lf 3162419) (lf 7453250302387237781643)) (node (lf 120409073885339) (lf 133605092925651) (lf 1277980) (lf 120409073885339)) (node (lf 102816082665643) (lf 121510263619740) (lf 102816082665643) (lf 102816082665643)) (node (lf 133603213631667) (lf 1085498367919587504) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 936836692953890952) (lf 126457260597382) (lf 3342661) (lf 936836692953890952)) (node (lf 121508719730837) (lf 16443449557) (lf 119859653066816) (lf 121508719730837)) (node (lf 12684992683) (lf 1071984270166999206) (lf 12684992683) (lf 12684992683)) (node (lf 3691405335) (lf 16443662549) (lf 3691405335) (lf 3691405335)))) (node (node (node (lf 9799024774) (lf 1414163272303001626) (lf 3162371) (lf 9799024774)) (node (lf 954862087250813074) (lf 119860459298954) (lf 3457387) (lf 954862087250813074)) (node (lf 1482921) (lf 119311441764505) (lf 133057014022256) (lf 1482921)) (node (lf 1450033) (lf 131407411962027) (lf 1450033) (lf 1450033))) (node (node (lf 13490266249) (lf 4362575901) (lf 3490079) (lf 13490266249)) (node (lf 10805780631) (lf 183623811153934) (lf 3416479) (lf 10805780631)) (node (lf 3288670247) (lf 999920078253867162) (lf 3288670247) (lf 3288670247)) (node (lf 16174686377) (lf 16175194343) (lf 16174686377) (lf 16174686377))) (node (node (lf 11611119757) (lf 106115489988768) (lf 3473723) (lf 11611119757)) (node (lf 981870491076804746) (lf 120410953375891) (lf 105565330604086) (lf 981870491076804746)) (node (lf 129205167038635) (lf 133606435250403) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089973376486105234) (lf 134706483716307) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 936845490254872712) (lf 14564270279) (lf 3457359) (lf 936845490254872712)) (node (lf 8117414157133615939724) (lf 1761367) (lf 131954281152576) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 1908841) (lf 11879686285) (lf 11879686285)) (node (lf 12282388631) (lf 942167) (lf 12282388631) (lf 12282388631)))) (node (node (node (lf 11208302727) (lf 103916399648923) (lf 3449251) (lf 11208302727)) (node (lf 5838921751) (lf 14027432139) (lf 3375473) (lf 5838921751)) (node (lf 10847144912192706764806) (lf 14564368537) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106114751783085) (lf 1062978719843958954) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11476770955) (lf 106115557138589) (lf 3260709) (lf 11476770955)) (node (lf 6107144219) (lf 7583965261) (lf 105563317338136) (lf 6107144219)) (node (lf 1450153) (lf 6241869909) (lf 1450153) (lf 1450153)) (node (lf 32439284441139) (lf 16040911023) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 122891) (lf 1745101) (lf 3375425) (lf 122891)) (node (lf 1286173) (lf 981902380739747986) (lf 126456051843126) (lf 1286173)) (node (lf 129204361715851) (lf 1892455) (lf 129204361715851) (lf 129204361715851)) (node (lf 1482931) (lf 134156727894226) (lf 1482931) (lf 1482931))) (node (node (lf 10403111059) (lf 15638077641) (lf 3359067) (lf 10403111059)) (node (lf 157232310468622) (lf 122610110881991) (lf 131955757547606) (lf 157232310468622)) (node (lf 15906218125) (lf 132506789404841) (lf 15906218125) (lf 15906218125)) (node (lf 1581239) (lf 712759) (lf 1581239) (lf 1581239)))) (node (node (node (lf 13355835527) (lf 103366643761306) (lf 3383707) (lf 13355835527)) (node (lf 118209782145171) (lf 14832771277) (lf 3277173) (lf 118209782145171)) (node (lf 127004935774343) (lf 1558296054712647706) (lf 127004935774343) (lf 127004935774343)) (node (lf 132503030849705) (lf 132507057873101) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13624270987) (lf 864795044787617948) (lf 3408175) (lf 13624270987)) (node (lf 102814874558611) (lf 131955422757064) (lf 102265050841116) (lf 102814874558611)) (node (lf 1908905) (lf 121510733389981) (lf 1908905) (lf 1908905)) (node (lf 133602945179827) (lf 1657386792527724592) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 11745222791) (lf 127008023060679) (lf 3522881) (lf 11745222791)) (node (lf 121506840682651) (lf 14564368595) (lf 1523770) (lf 121506840682651)) (node (lf 1053944578930204810) (lf 128108608413863) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1482901) (lf 2007157) (lf 1482901) (lf 1482901))) (node (node (lf 14161240211) (lf 8560262142083443769480) (lf 3539291) (lf 14161240211)) (node (lf 2214830105) (lf 122609976533143) (lf 131956025983066) (lf 2214830105)) (node (lf 1360113478899384334) (lf 16175145129) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1581237) (lf 1908953) (lf 1581237) (lf 1581237))))) (node (node (node (node (lf 1138823) (lf 864791196094234776) (lf 208914457788476) (lf 1138823)) (node (lf 117108257235091) (lf 129206375243915) (lf 3342697) (lf 117108257235091)) (node (lf 105563922071704) (lf 999917328870719638) (lf 128658296356966) (lf 105563922071704)) (node (lf 1071953480082866318) (lf 1630362445917274154) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 40134926082057) (lf 4094124061) (lf 3408159) (lf 40134926082057)) (node (lf 10330573015638421454856) (lf 15906480269) (lf 3219847) (lf 10330573015638421454856)) (node (lf 819750800968704134) (lf 122610245066907) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174686381) (lf 130307833036972) (lf 16174686381) (lf 16174686381))) (node (node (lf 10537246859) (lf 1441187618913386528) (lf 3424567) (lf 10537246859)) (node (lf 120409073868947) (lf 118211795902611) (lf 126454307012636) (lf 120409073868947)) (node (lf 96218878664843) (lf 14967070935) (lf 96218878664843) (lf 96218878664843)) (node (lf 133602945163411) (lf 1085498367919390896) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 936845489046913160) (lf 5436416071) (lf 3211591) (lf 936845489046913160)) (node (lf 6936696433977169445004) (lf 16443482325) (lf 1572928) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 1044962122311188646) (lf 11611234445) (lf 11611234445)) (node (lf 3691307031) (lf 16443662517) (lf 3691307031) (lf 3691307031)))) (node (node (node (lf 1105927) (lf 1414163272302936090) (lf 3187075) (lf 1105927)) (node (lf 1237015) (lf 128656552321162) (lf 3506539) (lf 1237015)) (node (lf 1482925) (lf 14564384969) (lf 1482925) (lf 1482925)) (node (lf 62126769446959) (lf 1071986469458690250) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 900812294652502150) (lf 106115557187757) (lf 3522847) (lf 900812294652502150)) (node (lf 7969714099905612644488) (lf 183623811121166) (lf 3539325) (lf 7969714099905612644488)) (node (lf 7046766631) (lf 999920078253801626) (lf 7046766631) (lf 7046766631)) (node (lf 16174817457) (lf 16175194287) (lf 16174817457) (lf 16174817457))) (node (node (lf 13758603405) (lf 178126521466952) (lf 3506491) (lf 13758603405)) (node (lf 981886983818403986) (lf 133605092909203) (lf 117659958689846) (lf 981886983818403986)) (node (lf 129204227498123) (lf 15705358563) (lf 129204227498123) (lf 129204227498123)) (node (lf 4094074931) (lf 134706483716275) (lf 4094074931) (lf 4094074931))) (node (node (lf 5570224147) (lf 15638012103) (lf 3490127) (lf 5570224147)) (node (lf 8117414155484147122316) (lf 5839151127) (lf 119861129461846) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 1621353597059530792) (lf 15906250925) (lf 15906250925)) (node (lf 100617327796375) (lf 942135) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355786375) (lf 102816351084699) (lf 3482023) (lf 13355786375)) (node (lf 118207768879251) (lf 14832738507) (lf 3457393) (lf 118207768879251)) (node (lf 100617059377319) (lf 14564270233) (lf 100617059377319) (lf 100617059377319)) (node (lf 11879702701) (lf 1071985919098699946) (lf 11879702701) (lf 11879702701))) (node (node (lf 13624254603) (lf 106115557073053) (lf 3326245) (lf 13624254603)) (node (lf 50031738724379) (lf 7583965257) (lf 1245208) (lf 50031738724379)) (node (lf 11879653513) (lf 6241869853) (lf 11879653513) (lf 11879653513)) (node (lf 32439284424723) (lf 1080995317913796782) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 122887) (lf 14228750536) (lf 3408193) (lf 122887)) (node (lf 85837127663781805736280084) (lf 1089990970819895442) (lf 131953610063926) (lf 85837127663781805736280084)) (node (lf 129205167022219) (lf 7047274535) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685058227) (lf 134156727894194) (lf 12685058227) (lf 12685058227))) (node (node (lf 12013723795) (lf 14027399305) (lf 3391835) (lf 12013723795)) (node (lf 157232310435854) (lf 122609976631495) (lf 1785946) (lf 157232310435854)) (node (lf 8707709976289488486540) (lf 15638257865) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12282306713) (lf 16443580633) (lf 12282306713) (lf 12282306713)))) (node (node (node (lf 11208417415) (lf 846779546229620890) (lf 3375385) (lf 11208417415)) (node (lf 118209782145159) (lf 15906513101) (lf 3309941) (lf 118209782145159)) (node (lf 100617059360903) (lf 1558296054712582170) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953460911) (lf 132507057873069) (lf 12953460911) (lf 12953460911))) (node (node (lf 11476885643) (lf 864795044384964764) (lf 3457327) (lf 11476885643)) (node (lf 120407060603027) (lf 1728595) (lf 105563585773596) (lf 120407060603027)) (node (lf 1400875) (lf 121510666338508) (lf 1400875) (lf 1400875)) (node (lf 102816485367955) (lf 1657386792259289136) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 95667109314694) (lf 118210990497927) (lf 3195205) (lf 95667109314694)) (node (lf 103914386186381) (lf 14832804051) (lf 126456320278586) (lf 103914386186381)) (node (lf 4094042157) (lf 131407143526567) (lf 4094042157) (lf 4094042157)) (node (lf 2007221) (lf 7852679253) (lf 2007221) (lf 2007221))) (node (node (lf 14161436819) (lf 1663051) (lf 3244381) (lf 14161436819)) (node (lf 4362346525) (lf 999917878962176198) (lf 1884262) (lf 4362346525)) (node (lf 1360112928808026126) (lf 132506789159081) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1482905) (lf 16376463576) (lf 1482905) (lf 1482905))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 1958111) (lf 1204359)) (node (lf 99516339658901) (lf 129207314768011) (lf 3359083) (lf 99516339658901)) (node (lf 160532187676712) (lf 1777753) (lf 131956831289446) (lf 160532187676712)) (node (lf 1071953480082833550) (lf 1630361895557480490) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 11342651529) (lf 4362575925) (lf 3440927) (lf 11342651529)) (node (lf 84122774184073) (lf 8707854109071898132620) (lf 3375485) (lf 84122774184073)) (node (lf 1035923583082487942) (lf 999920078253867210) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953460905) (lf 131957301805228) (lf 12953460905) (lf 12953460905))) (node (node (lf 11610988683) (lf 175926222913568) (lf 3359035) (lf 11610988683)) (node (lf 120409073868939) (lf 133605361361107) (lf 131951865233436) (lf 120409073868939)) (node (lf 129204361732267) (lf 14967062742) (lf 129204361732267) (lf 129204361732267)) (node (lf 133603213598867) (lf 1085498367650955440) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936845490254889100) (lf 7047028807) (lf 3359055) (lf 936845490254889100)) (node (lf 8117288054694580748428) (lf 14832803989) (lf 126456722931776) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 1071984270166769830) (lf 15906218155) (lf 15906218155)) (node (lf 1396146124410372118) (lf 134706416484532) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 9597689991) (lf 1414162721943142426) (lf 3326211) (lf 9597689991)) (node (lf 3691192343) (lf 1679437) (lf 3539307) (lf 3691192343)) (node (lf 12081004712) (lf 119311441666201) (lf 12081004712) (lf 12081004712)) (node (lf 62126769446957) (lf 1071986469458690218) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1138699) (lf 103916399665309) (lf 3178789) (lf 1138699)) (node (lf 1269787) (lf 183623408467982) (lf 3383707) (lf 1269787)) (node (lf 1384615) (lf 999919527894007962) (lf 1384615) (lf 1384615)) (node (lf 8855301943827497320616) (lf 16040943847) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 112711552966797) (lf 1679561) (lf 3522875) (lf 112711552966797)) (node (lf 981886983818403978) (lf 133605361344659) (lf 119858981978166) (lf 981886983818403978)) (node (lf 102816082649227) (lf 16242229475) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852171315) (lf 134706483585203) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403094675) (lf 13490512009) (lf 3539279) (lf 10403094675)) (node (lf 8117414157133615890572) (lf 122610110882003) (lf 1753174) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 16175145191) (lf 12684992653) (lf 12684992653)) (node (lf 100617260679318) (lf 843863) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 103366643826858) (lf 3514795) (lf 10134610055)) (node (lf 118207768879239) (lf 15906480331) (lf 3482023) (lf 118207768879239)) (node (lf 127005338443943) (lf 1794139) (lf 127005338443943) (lf 127005338443943)) (node (lf 132503030849709) (lf 1941613) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403045515) (lf 864795044787683500) (lf 3211559) (lf 10403045515)) (node (lf 6107127819) (lf 16174948557) (lf 131951596797976) (lf 6107127819)) (node (lf 15637815465) (lf 12839352759550854397980) (lf 15637815465) (lf 15637815465)) (node (lf 11289920813158069854226) (lf 1657386792527921232) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 385039) (lf 1630279) (lf 3473729) (lf 385039)) (node (lf 85837127663781805736280076) (lf 7852499029) (lf 105565599039546) (lf 85837127663781805736280076)) (node (lf 837765199746654346) (lf 128108608643271) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443154611) (lf 134156727763122) (lf 16443154611) (lf 16443154611))) (node (node (lf 14161207443) (lf 15638143177) (lf 3473755) (lf 14161207443)) (node (lf 157231907782670) (lf 122609976631447) (lf 126458467762266) (lf 157231907782670)) (node (lf 1433647) (lf 15638257833) (lf 1433647) (lf 1433647)) (node (lf 1499305) (lf 2007273) (lf 1499305) (lf 1499305)))) (node (node (node (lf 13355901063) (lf 102816283967642) (lf 3424537) (lf 13355901063)) (node (lf 819738705199775878) (lf 14027432077) (lf 3252619) (lf 819738705199775878)) (node (lf 127005875364007) (lf 1558295504352788506) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174686383) (lf 130307900154029) (lf 16174686383) (lf 16174686383))) (node (node (lf 13624369291) (lf 1581121) (lf 3506479) (lf 13624369291)) (node (lf 102814874558603) (lf 12470512451469814947858) (lf 117658213859356) (lf 102814874558603)) (node (lf 58827831877675) (lf 121510666338460) (lf 58827831877675) (lf 58827831877675)) (node (lf 133603213615283) (lf 132507057856721) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10805698701) (lf 127008023044231) (lf 3227973) (lf 10805698701)) (node (lf 121508719730843) (lf 16443416787) (lf 128655343566906) (lf 121508719730843)) (node (lf 7315234829) (lf 127008828350631) (lf 7315234829) (lf 7315234829)) (node (lf 1499191) (lf 7852679221) (lf 1499191) (lf 1499191))) (node (node (lf 7748434236364146507923) (lf 7181393995) (lf 3318163) (lf 7748434236364146507923)) (node (lf 4362346521) (lf 999917878962176150) (lf 1917034) (lf 4362346521)) (node (lf 96218744414351) (lf 1080992019110232232) (lf 96218744414351) (lf 96218744414351)) (node (lf 1581225) (lf 208914994790492) (lf 1581225) (lf 1581225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a286c27104a9 0x1446229850f895e 0x12bc229451381e2 0x145e05c80f08a2b) (w 0x116222dc41908b5 0x14662158247082e 0xd8228dc0b909b5 0xc3c12a451d8696)) (q (w 0x148625784388a3f 0x10e2223c4af088d 0x12bc24945238a2a 0x149e15382548a4b) (w 0x86a216c4190859 0x3cc0bc80af027a 0x108e20d84230872 0x91a249c5210925))) (q (q (w 0x125c2144529831a 0x2e4079452b887a 0x14be0a081788a5b 0x110a298c1c70015) (w 0x41c0db842f0946 0x110e1118240836f 0xf0a299c26904c5 0x74c0e44535832e)) (q (w 0x14e622384528a6f 0x93423e849f08bd 0x47c1b14337866e 0x11ae24b846a88bf) (w 0x10fc236c48108d9 0x104e209844488fb 0x111625484ab08a9 0x113224fc4af08e5)))) (q (q (q (w 0x12ac224444d882e 0x11e229ec4250a77 0x127c253444d889a 0x147e185851e8a7f) (w 0xbf22a0c11f0305 0x105421e45438592 0x151622b817b087b 0x10e620d843902f5)) (q (w 0x33606780090199 0x1102067c1b10415 0x47c0f744418832 0x12a625584a88a8f) (w 0x10d220bc4170855 0x85a208c1070822 0xbfa215c219007a 0x5441c844358596))) (q (q (w 0x152e1a5838e8a93 0x11d22a6c5450489 0x11ac214454f8956 0x154e08f81888aa3) (w 0x13d22aac51901e9 0xf1a2abc4c30166 0xb1417f45338a66 0xf1a185c30b0ab3)) (q (w 0x12522adc27104ee 0xcd427a455d882a 0x5c41c8455f8986 0xa741d3456182c6) (w 0x12be25784868ac7 0x159611281410419 0x182249c4930771 0xe92019c0330072))))) (q (q (q (q (w 0x159e1e383c3053a 0x90a243c515090d 0x12bc2534445888a 0x74c0ec82188a2b) (w 0x90c29c820a8ad3 0x10bc251840a8a73 0x5f2251c1070006 0x148c122456b8282)) (q (w 0x102c001452382f2 0x5840ad440b881a 0x1124255843a881b 0x106620c844e8877) (w 0x112601e803f0729 0x113e01c803b0729 0x115a233c52508cd 0x5e220ac495082a))) (q (q (w 0x125c24544938926 0x112e1c3844b092b 0x14960b181690309 0x12222b6c1410709) (w 0xe6420244898956 0x15c6164832e8adf 0x9522b9c3990775 0x7741f3457585c2)) (q (w 0x74c102457787fa 0xff409d837e8af3 0x15ee097812686ff 0x10122bec1d90495) (w 0xd3220dc41b094e 0x128a2bfc3b30762 0x7ba251c1b3036a 0x70c10f45818386)))) (q (q (q (w 0xae01582548b07 0xcfe19f82530681 0xf4a1a0c2c905fd 0x4ec1fe458585ca) (w 0xa6c15180648277 0x152e1d7854a8b0f 0x162619782950655 0xf622c5c09101e1)) (q (w 0x12ac212458d8386 0xc9c01f828c8957 0x8ac121458f8656 0x164e15083a48b23) (w 0x106e18c841b08e5 0xb2239c3990701 0xf1a00ac01504de 0x165e203859586de))) (q (q (w 0x145c23ac4ab08e9 0xc72255c0b9063a 0x164a2ccc27f0166 0x164e1e383c102da) (w 0xc64245849708ed 0x952245c27f070e 0x125e2ad83c30742 0xa2a2cdc0b101e1)) (q (w 0xb2160c2550582 0x3e0358067001e 0x10a2cec1c307a9 0x5542c1459f808a) (w 0x168e1f183d28b43 0xbf2231c4630499 0x7c17f45a584c6 0x16962d285a785fa)))))) (q (q (q (q (q (w 0xd8a2d4c3af0811 0xf522d5c377025e 0x9822d6c3e50376 0xd84130c3630042) (w 0x16c61b783fc8b5f 0xc722d9c0b9041d 0x118412645b58172 0x16de1d4840888c3)) (q (w 0xcba23cc48108f1 0x1041454481818e 0x55a2dcc38f071a 0xf022ddc21102c6) (w 0xfc14545bd86de 0x15c61a285708b7f 0xa185c0950615 0x10bc0834003881e))) (q (q (w 0x10be2188106881f 0x932083c433020d 0x128420f424d88ba 0x10be252842e883f) (w 0x41a126c4a50499 0x11fc23041078922 0xe22880028863 0xf12219c1eb0a6d)) (q (w 0x58c0ac44518542 0x1ec22ec21f0432 0xb742c244618012 0xf5416f83d888ff) (w 0x12862a880f28923 0xeac20444a5855e 0xf1c0b683a48b0b 0x8a420843a58782)))) (q (q (q (w 0x101429f831c8453 0x17061128335016a 0x92a2e1c3e30b61 0xcd42cc45c5846a) (w 0x172603e82d28b8f 0xf5a2e5c34907b1 0xaf42e545cd857a 0xdbc2c945cb8362)) (q (w 0xe6413f841a8b9f 0x174628882428837 0x10022e9c0190015 0xe641db45d58952) (w 0x176605780f08baf 0xef612384150779 0x176e05983350635 0xffa2eec01b0609))) (q (q (w 0x1dc16a45df8732 0xd822f0c30305fa 0x178e12d83ab06e2 0xd820d6c1ad0495) (w 0x48c1b445e584b6 0xebc28e45e784be 0x6400980628a3b 0x17ae1a5838c8bd3)) (q (w 0x26418145ed875e 0xe6c140838c8bdf 0x17ce06085708be3 0xd2c2f582950b71) (w 0x17d612f83028bd7 0x33a2fbc0bf0435 0x17e619583d7015e 0x952230c07d08c1))))) (q (q (q (q (w 0x4922fdc33b0672 0x17f61b183610042 0xc0a2e7c3ab0b9d 0x9522ffc25b061a) (w 0xc2412a460186f2 0xdd42f24603861a 0xd8413585ae8bcb 0x181622d82468b5f)) (q (w 0xc4e18a831304a9 0xdbc2d882e50aed 0xb8414d850c862b 0x15de11182428a1b) (w 0x912303c3450b09 0xebc1a746098446 0x8bc0dc8218869f 0x18361fc83d48c17))) (q (q (w 0x85a222c4450805 0xf62307c1c30296 0x6ac1e34611859e 0x185604780f08c27) (w 0x185e1508297064d 0xf5a30cc1c30431 0xf0a30dc3e5037e 0xf5230ec39d034a)) (q (w 0x17922e4c3d30b92 0x27a30fc34b075e 0x17ec1964621800a 0x189605c80f68c47) (w 0x1042042c08500fd 0xf820c7c18f0322 0xbfa208c431093a 0x168a218c2cd0136)))) (q (q (q (w 0x14c410c449d8586 0x18a6226820c8c4f 0x1232255c08f0955 0xa841e0446d88da) (w 0x1dc005448d84aa 0xd2c1ca462b803a 0xb8c16d83d28c5b 0x18be02d818685c7)) (q (w 0x612171c34b05c5 0x10340c44631832e 0x1ec193440d830e 0x45c1b14633865a) (w 0xe3c14b828a8c6b 0x6842e24637872a 0x18e60e382188b8b 0x8ce11a8233021d))) (q (q (w 0x1be075806f01dd 0x6fe0df83e507a9 0x18ee10d8079042d 0xc0a31ec0b301e5) (w 0x8f2315c2fd0c56 0x72231fc16903aa 0x19061ec83d303ae 0xc1417f826b04c5)) (q (w 0x191616483d88c87 0xb241e981d707b1 0x191c0e483d88c8f 0x4c409246498592) (w 0xe9a098c36106d2 0x96c12a464b8542 0x9dc13683028c9b 0x19460b883a68c9f))))))) (q (q (q (q (q (q (w 0x194e00c801b06d1 0x102232ac36f06c5 0xe52191c3890646 0x124a14bc38f052e) (w 0xfbc2834389831a 0xfc4265449389e6 0xfc427e44f389ce 0x141a32cc4d10caf)) (q (w 0x130a26ac4d507e2 0xfc4266465b8456 0xfcc26944cd87de 0x13ba266c4cd09e2) (w 0xfec2d744f187e6 0xf4c2d483af05de 0x23c2aa43fb8cb2 0xea41ce838e8b5f))) (q (q (w 0x133c1f984ec8cbb 0x16fe2df821a89db 0xb1c1c78171072a 0x43c0a5829704aa) (w 0x1f429b813b03a6 0x197e1e983fb07aa 0xc8e1e983230b91 0x94419182c90b7d)) (q (w 0xe541c781710cbe 0x43c29b814b052e 0x1f41fd813b03a6 0x192191c3d507a6) (w 0x197e00585c9806e 0x197c330c01700c9 0x197e29b81710436 0xe4c145803b00c9)))) (q (q (q (w 0x9cc13c824f0cbe 0xebc1bf864f0592 0x43c29b814b0cba 0xf4c03e813b03a6) (w 0x101c1fd83fd07aa 0x16fc1c9464f8646 0x16fe0a5816d02d2 0x5cc1c980350515)) (q (w 0x93c16485bf0c9e 0x197419183af06fe 0x74c08785370296 0xf541e9807d0276) (w 0xfbc27743fb87f6 0xebc1fd84cc8a6f 0x194410d43238646 0x174a1fdc297071e))) (q (q (w 0x16fe0c28183006e 0x50c2e9c21b0c76 0x19460a1810e8c9f 0x197610f81630431) (w 0x60a32fc34b06d1 0xb4a331c133025e 0x9fc154466585ba 0x199e16686428553)) (q (w 0xa3619785890519 0x18da334c11d03dd 0xebc1b3466b8762 0xea41d5834c8cdb) (w 0x19c601d85708cdf 0x1732335c1510cd5 0x169c04f45cd87b6 0xefc15d467385fe))))) (q (q (q (q (w 0xcb21dfc29d04e6 0x5b40c146758182 0x56a33bc40702ce 0x198c0adc1870072) (w 0x19e6099812f0212 0xf0a33dc0290159 0x32233ec36f0756 0x9fc18e40c9807e)) (q (w 0x1a0615c82548cff 0xb542f0800704c5 0xe0e0a083828d07 0x9de13b826b0a39) (w 0x342342c37706c5 0x43411d4687807e 0x1f40e542398472 0x60a0e5c1d7079e))) (q (q (w 0x18520ebc1870072 0xecc204423b81f6 0xdb412684828c2b 0xd142a14483825a) (w 0x17c61d485f08a87 0x16f22a4c3b10a91 0x27433445bd8756 0x17ae1d785ea8cd3)) (q (w 0x154a2eec0170bb9 0xd2c13045538766 0x9fc2e042618a3a 0x1a26149828a8b83) (w 0x16fa345c2630605 0x16c005468d807a 0xe9a348c1c50d1f 0x13ba349c38f052e)))) (q (q (q (w 0x9fc18f469587d6 0x1a6613f83868d2f 0x86234dc0730195 0xd14204469d80e6) (w 0x1a860dc810e8d3f 0x32a16fc2df07cd 0xf9e31d821b007e 0x18ee0a883b10ba5)) (q (w 0x169a351c2c907a5 0xa1c24046a58592 0x86c11886a08d4f 0x16c0c446a9843e) (w 0xe441a783928d57 0x1ab6081824a869f 0x15d2357c1c3042d 0x9ae17f830504d6))) (q (q (w 0xd9a2bac1950309 0x1ac61a6857f04be 0x1492359c0590311 0x1ad610b821f006e) (w 0x1ade349816d071d 0x173618d85cd0805 0x43a35cc1fb021d 0x1af60f886bb83ee)) (q (w 0x10601e80410ae1 0x130235fc5450481 0x3cc29686c18162 0x1b1613f84f48d87) (w 0x12ea360c0b90d81 0x11f415546c78166 0x9ac195417982f2 0x11f61a282c90b12)))))) (q (q (q (q (q (w 0x9c613482710a85 0x912364c057055d 0x3fc1214245831a 0x1b3615283a68d97) (w 0xdb61aa812d06d9 0x1b3e04a80970015 0x140fe81f1013d 0x15c31246d18012)) (q (w 0x1b4e23a85da8c4b 0x19c0318135035d 0x6be0ce824a826b 0x56236ac1c307ad) (w 0xc7236bc57f0716 0x89c114431d8c52 0x8a609e8384844f 0x8621c2c14f0d69))) (q (q (w 0x54c0c246298176 0x1a1608b86848d6b 0xb4e1ec849105a5 0x1246254854f0b99) (w 0x9520cec19d0d59 0xadc15c83130b86 0x11d42cc45978b2e 0x173628780f28b33)) (q (w 0x110a356c203021d 0xa8412a444388a6 0x7222adc3c50ab6 0xb842ad46d980fa) (w 0x5840b683908ab7 0xf1c1d086008db7 0xadc3404601878a 0x822300c601056f)))) (q (q (q (w 0xae41e342098282 0x15c296437186e2 0x15b613f856c8d03 0x504297843b0419) (w 0x1b76118810e8877 0x53c2fb46df845e 0x87c0b1823c8bef 0x14ac0be46e18432)) (q (w 0x1444079452b81ea 0x1b961cf83908dc7 0x19f2355c1510d55 0x1b92373c17102d2) (w 0xfcc26846e58296 0xd9a375c1f90dd3 0x36c10c46ed86ee 0xdec30946ef81c2))) (q (q (w 0x1bc60a185748c27 0x244379c05701e9 0x66408a81868deb 0x1be609d810e8def) (w 0x13f237dc2870721 0x8ac26346fd87d2 0x15c37185908457 0x139426183450aae)) (q (w 0x1bac07c810109de 0x108c22946e38992 0x16662cc863c8847 0x18f2211c423048d) (w 0x2bc2e6463d885a 0x1ba427745cd88a6 0x86a37fc1f90dd7 0x1c06547018292))))) (q (q (q (q (w 0x14a41154703800a 0x8c4380422b8486 0x1400380d08e0b 0x1876203861c8e0f) (w 0x1a1a384c04d01cd 0x39a343c2a700de 0x10e219cc3390112 0x10e62aa845303ca)) (q (w 0x97c336470b848e 0x1c360a5810e8cdb 0x2fc387c0bb0015 0x1c4e02280628e23) (w 0x62c0c685970a01 0x8840f286be8b2f 0x108e02b84230aaa 0x5ec05781e501ed))) (q (q (w 0x4f4220842d0436 0x5ee1dc83890932 0x1c44367825f0601 0xf341e582190856) (w 0x80c20383fd0bfa 0x6fc38643898622 0xe6427f834b0a96 0xdbc280817b072e)) (q (w 0x132402b838906d6 0x134410183ed0a06 0x3f426182030dbe 0x1bfc1f884fd0846) (w 0x140a0bdc4d10992 0xfc41f684fd0b2e 0x1344264817b0713 0x16aa0bdc1f909b6)))) (q (q (q (w 0x1a1c0754423880e 0x17b42f582930857 0x43c12a839f009e 0xc8c101849d03ba) (w 0x13e1a583450c3e 0x157c1ed80fd0889 0xd2c02783230986 0xfc427e83ed0a06)) (q (w 0x13fc10386e309a2 0x2e402b82230876 0x1bfc1a284f502f6 0x58c14b404f8992) (w 0x12740ee8255046e 0x140c30f834b0646 0x13c1f883ed09fa 0x10ec27f81f909a2))) (q (q (w 0x81c2648057080e 0x1bfc1a284f50172 0x1342027c17b0446 0x13c1c4817b83f2) (w 0x101c31b404f8992 0x8dc0b780e68713 0xf4c36c83d482df 0x10ee0b8838e873f)) (q (w 0x16ca027c04f09c9 0x14fc1ff44418282 0x15560b0810e888b 0xfa42694597826e) (w 0x2c407944d387da 0x18de31e847a8b67 0x171a31ec1a3021d 0x80402746378c6e)))))))) (q (q (q (q (q (q (q (w 0x1a1e0f8810e809f 0x11d607984750cfd 0x39407582e70115 0x6b608181ac85cf) (w 0x171235fc0170b01 0x27400541038206 0xfa428345c58136 0xdcc2b345078a16)) (q (w 0x6a608481a906e7 0x142e25d80b309b1 0x13062cd85170981 0x12fa2b3c56f09f5) (w 0xb225fc4c507de 0x9d6030806704ea 0x1a922cdc1730d99 0xebc31646a5868a))) (q (q (w 0x1b3605f87048c5b 0xdc222fc3b308bd 0x101c37b43718756 0x9861d782608d9f) (w 0x1aaa34ec0750d39 0x69430046ab8762 0x18060b3810e834b 0x1a4a36cc39909fd)) (q (w 0xec420446e382e2 0x1c1607d84c28dff 0xc9a386c1470309 0x2c410547158592) (w 0x75c2e24717844a 0x10dc00081128e33 0x734095842f036e 0x1104106817d02ba)))) (q (q (q (w 0x14ec21e81410a5e 0x605c84250852 0x60a089c3ad0811 0x4340412b82b6) (w 0x16fc338400180ae 0x1ad2020c041030a 0x26c21a415b80b2 0x5f62bd858082bb)) (q (w 0x86409e82210a45 0x71430841b7843e 0x56e1d8815a839b 0xb5412882db0d15) (w 0xac13d42db8c86 0x1ec1ec402b86fa 0xb842d2407980f2 0x10d623f833c885f))) (q (q (w 0x194221bc4590485 0x11060c381890266 0x87a22cc0210605 0xb341ec457b829e) (w 0xa0c19341c5838a 0x14a40c685448c23 0x1846308858e8a8b 0x163a338c18d0771)) (q (w 0x150a345c253058e 0x15e41ea464d8c9a 0x105412045798276 0x10560aa800a8483) (w 0x153c18d856709f1 0x5c18144f98952 0xe642e045678036 0x13ac25e84e309d2))))) (q (q (q (q (w 0x170605c831a89c7 0x13fc25a86c50955 0xfc427b44ab89a2 0x14fc2b744cf899e) (w 0x13fc36282230b6a 0x1ad6272850109ea 0x3ee25e80fb0965 0xc7238dc0ff0961)) (q (w 0x144a05ac0b5044a 0x1242365c6cb011e 0x94419e4491819e 0x172c18c471d849e) (w 0x9fc0a08209070e 0xe1e257849f088e 0xcf2257c3e50b61 0x172e2e7829b0b86))) (q (q (w 0xcf222dc45b0aed 0xf141eb829b05ba 0x67c0d883db072e 0x13241058403080a) (w 0x127c0a08419094e 0x9fc33f831d08f6 0x88c19884ff0172 0x9fc0a0831c8e3f)) (q (w 0xeb426484ff0172 0x139419882230e3e 0xa8421a431d89ea 0xf5a21ac5eb0696) (w 0xb741728419019e 0xa84202833d095a 0x1242067c331072e 0x12462298455088e)))) (q (q (q (w 0x1324229850f0d01 0x62c0cf86090bd7 0x1c860d885388e3f 0xcf416e82e507ae) (w 0x33c38f83c50536 0x88c18e83a90172 0x1c7e1f8817a819f 0x33c07f84fd096a)) (q (w 0x33e272831d086a 0x13d218ec29b08a1 0x8cc0d640cf819e 0x8ce0f984d0835b) (w 0x6b2228c4fd07e2 0x33c19f81ad83fe 0x15f62be810e819f 0x1c8e14a86db0639))) (q (q (w 0x90a392c22309c9 0x10d435a47278922 0x10ca394c0cf0662 0x111433f443380ea) (w 0x2e439344458732 0xcc415e85c08e4f 0x4f405c820c8b83 0x17042d284070722)) (q (w 0xa8414a8419093e 0x100c19e84ad094e 0x1ad438e83db05ca 0xdfc19880cf0e52) (w 0x33e067871d0e52 0x12b62b7853f0cfd 0xf4a067c725019d 0x43a1abc3fd06ae)))))) (q (q (q (q (q (w 0x7fc0fd853f8206 0x13d4067833f0b83 0x19fe30a84c8819f 0x140238dc0fd0e35) (w 0x173c35a46d98db2 0xcf414d8331086a 0x822392c0cf05c2 0xaf40d88319089a)) (q (w 0x100c1ed83d307aa 0x88c13f8387094e 0x1322104c4e509fe 0x13d419882090226) (w 0x1c94198834d0d6a 0xc661d4855a8413 0x14040c686ff0991 0x1244304818b0632))) (q (q (w 0x12d411180b901fe 0xa6c19884f509ca 0x82418882e1067a 0x1b642b64209819e) (w 0x13fc30a85cf0992 0x16d423b849508a2 0x13d427f827f0662 0x33c170833d0536)) (q (w 0x10d422843198412 0xf4a104c2090632 0x173c1e0834d07ea 0xf5c0e9810e8633) (w 0x11141ed810303fe 0xe1e27f85010172 0x13d2226c27f08e5 0xc6435a833f070e)))) (q (q (q (w 0x1434170833d0542 0x824198840705de 0x3fc3934209819e 0x13d427284b50446) (w 0x33e06783110662 0x33a18cc68109e9 0x33e104843508a2 0x82627280fd0985)) (q (w 0xe1e04180950159 0x3ea0d7c0f9035d 0x11640be40fb8e36 0x4241b944598b02) (w 0x17dc31343738756 0x156e090862e8923 0x16022b6c53108b9 0x1c3a2dac123013a))) (q (q (w 0x189e3578619007a 0x173a09cc13900c1 0x172c170833d0536 0xcf40cf831c8b97) (w 0xeb42e5834d08fe 0xc7606784da833f 0x189a2e7c5cb0cb1 0x101c22c809d0dba)) (q (w 0x18340fb83f70b26 0xa6c2e781c30b3a 0x67c18e81bf067a 0x172c1a6847f067e) (w 0x17dc3878490833f 0x164e17b85808923 0x140422685150add 0x19440c4451589fe))))) (q (q (q (q (w 0xc041b3801706ee 0x5e1d9825f0242 0xbec0a7807f0015 0x4ec1b383cd0cc6) (w 0x8c4087811706ee 0x5c24880df01c6 0x13fa00bc3b30c36 0x85c071c13d0916)) (q (w 0xf2c09d86df0692 0xcc400b82bd07a2 0x50c0ca8174802f 0x4843588377021e) (w 0x45c37643678922 0x8c41b3448b8766 0xa8c30d848b021e 0x180c17782f30542))) (q (q (w 0x5e26d8615002e 0xecc12f812106d1 0x43c1d9868486cf 0x6fc1b384910462) (w 0xcfc06784db002e 0x86c05f8530802f 0x80c33945cb842e 0xbfc30d810f0d3a)) (q (w 0x14c4314800a8b9f 0x189c2e585cf0292 0x33c19f84db0b4e 0x113424385288b97) (w 0x121e27f84e50a02 0x161a173c2e701f2 0x5640b08109005a 0x240e3805d043a)))) (q (q (q (w 0xd24264871105ce 0x180c15183110c36 0x36e06d8062805b 0xc1400884c905ce) (w 0xb4003825f0bba 0xc44301850d0546 0x136c38e861b0b96 0x67c19f80170692)) (q (w 0x1b641c0402d819e 0x11dc24a84ff04fe 0x8720acc0af0636 0xaf41e8815901c6) (w 0x67c1a484db005a 0x121a016c331019e 0x132427284b501fe 0x5c1a4802d009e))) (q (q (w 0xe409a402d833e 0xb4110851481c7 0xb6198819f0692 0x15e20acc5b50c4d) (w 0x80c339821d879e 0x14c40a4810f05cf 0x1c4431c82190436 0x86218dc4db037e)) (q (w 0x25c00880db043a 0xc6c2d385f50ace 0x56426d82a30536 0xb9c10f415989b6) (w 0x15b408780e30012 0x6fc35d8231037e 0xddc1b240e38462 0x1412f810f0c56))))))) (q (q (q (q (q (q (w 0x37c11880e101c6 0x6fc151829b02b2 0x1b3408740e189b6 0x566388856c81c7) (w 0xc041e780db08b9 0xda42bc801d0026 0x136c12f85b50ca6 0x13c21180e302b2)) (q (w 0xa8c14d80e1080e 0x16ba009c4db037e 0x140425a818d00ae 0x12d407f84e509a2) (w 0x36e18884c909ca 0x36c070c1c30c19 0x11fc19e84db0026 0xcfc0678017005a))) (q (q (w 0xcfc2e084f5033e 0x5e0a7800a8027 0x87a016c0130cb1 0x19a431380df002e) (w 0xed420440178386 0x36e1a681c5002e 0xbdc0be85e90b01 0x163400b80db0dde)) (q (w 0x136c01681c3038a 0xa6c067833f033e 0xd3423f833d0546 0xa542a440138026) (w 0xb7421740178542 0xb7417286d4805b 0x16941e5837e819f 0x4c21a865881b7)))) (q (q (q (w 0x1af41d4872282b3 0x27420a8392833f 0x36e22c80db0862 0xe2c35780df0b05) (w 0xcfc20480db01c2 0x5c14a82a10e3a 0x564067833d033e 0x1af200bc013086a)) (q (w 0xa5400b84070dca 0x4c18e80cf067a 0x15c23a401382b2 0x33e0eb8530802f) (w 0x1aba06dc42d091d 0x1a0a06fc619007a 0xb600985a5005a 0x7bc334809b0015))) (q (q (w 0x47c39081ee81c3 0x67e22084c882b3 0x4ea05ac3350169 0x166425d413b87c6) (w 0x4a210cc4d909be 0x145c363421d8032 0x10e429442a181e2 0xb7a172c057031a)) (q (w 0x39a173c5b103ba 0x774102431b808a 0xcfe2888576863b 0x26c2ac43658a5a) (w 0x19402581048717 0xab602b82ac80cb 0x1aa21c9c3ad0c61 0xeac2ca43cf8186))))) (q (q (q (q (w 0x1960328068882b 0x1a62de816d0829 0x1aa217c39d0cf9 0x1a32056c0ad0a1a) (w 0x16400544318012 0x10e602c86f0886b 0x1ce0e08073043d 0x116606280770519)) (q (w 0x67a22ec4670555 0x67e203805100ae 0xaaa168c68305a1 0x2bc07942ab8942) (w 0x130415084d888cf 0xe3414985b88543 0xeb40cb864e88eb 0x11fe07f86ca832f))) (q (q (w 0xb4a1dec18d0779 0x51c2ba44878176 0xbb617680f08943 0x10ee20381470875) (w 0x39a11dc0b30475 0x1ec00544c18106 0x15c38545158c36 0x8b40c985d28a93)) (q (w 0x36c22645598286 0xc7618e83fc81b7 0x60a0cbc6e7032d 0x118a10ec185043a) (w 0x1552231c2b50566 0x15b612585678266 0xcaa2bac34b0711 0x43a064c3270192)))) (q (q (q (w 0x15e608a832783b2 0x13ec28386450925 0xec42bf85090b8e 0x127c07980510a4a) (w 0x3f42c884530a1e 0x13ac08f80af0426 0x15e411884c7045a 0x3f42c1850681fb)) (q (w 0x3f608f857902c6 0x50c357811f0a0d 0x3f608a868701fa 0x3f42c083b30a0d) (w 0x84e07e814f0d66 0x141c1d986530aa5 0x43c0a1858106a2 0x70400581b903ee))) (q (q (w 0x2c35580fd0426 0x7bc10980fd0382 0x144c12140fd81fa 0x88405780ff0373) (w 0x7ac0468217043e 0x13ac35e814301fa 0x3f60fc84b703e6 0xeea109c6d30475)) (q (w 0x1184146421f88ba 0x19ea062c009018a 0x2ec072445d8202 0x124e2aa867c88c3) (w 0x11d225bc3a90789 0x1392263c4070ac6 0x141e25a84fb81fe 0x140a2a9c18d0ae5)))))) (q (q (q (q (q (w 0xeac32a456387d6 0x180c18980a08af3 0x140436c86708143 0x414007431389ca) (w 0x1bcc2a886c88b2b 0x82405f831a8aa3 0x196c272459981f2 0x31c05f855e8b4f)) (q (w 0x55422483fa8b7b 0x11c13a45c1880e 0x1a7c0094047800a 0x9fc15545c7880e) (w 0xbb42ed42ab89fe 0xbb624f850f0166 0x14540fb86010925 0x186435780df0e06))) (q (q (w 0x90c11082230976 0x764370422b8456 0xa8405781c30c32 0x8ac229850f0b16) (w 0x12e425884bd0122 0xfcc17580fb097e 0x114a115c3170ac6 0x2d426b42a185da)) (q (w 0xd2c09e827d0b3a 0x29205ac54b0bda 0xc1c2598091004a 0xe6427585b103f2) (w 0x126c08380b509d2 0xe5c1ed83e10822 0x57c14882d903a2 0x35c06a84050806)))) (q (q (q (w 0x13aa012c0b3066a 0x19f41ed84e90bbe 0x18042aa83d70696 0x145403d807903ee) (w 0x186406f87030196 0x89426b81c30d5e 0x108425380250442 0x132c27382ed083a)) (q (w 0x34c19a82a10b22 0xfbc1f5856307e6 0x10b40784025862e 0x1abc09e8698814b) (w 0x70c17582d30692 0x158c30c80bb062e 0x14242898528816b 0x234052848f016a))) (q (q (w 0x19f400581230b02 0x50c30085550992 0x37c35780af0176 0x434118860f0c32) (w 0x1a6a052c5630212 0x2d61d98547070a 0x2d426481f90455 0x9418b80a50dc2)) (q (w 0x158c0e1810d09ca 0x18641a68486814b 0xbac25f82310c1e 0xc5c05285630386) (w 0x6542644025804a 0xfcc01284d0814b 0x4bc2b4810e804b 0x9435e86e881a7))))) (q (q (q (q (w 0x99c1db402589b6 0x45409540d584ca 0x7c2c040d7821e 0x6435f401f8042) (w 0x1cc0b1869c8043 0x160c0b180d281e3 0x3c436b858c81a7 0x1ce004807300ee)) (q (w 0x70c0f780d30c31 0x15fc1ae817c81a7 0x1cc0f780d300f2 0xf1a039c1c3000e) (w 0x572078c37b075a 0xd1438a4107868a 0x4ae1d581a8821b 0x18d2097c3b30ab5))) (q (q (w 0x2422c415d8766 0x3fe07f85ae82bf 0xaa023c109008d 0x12ac27a402b84a2) (w 0x106004804082fb 0x1a92015c2b90055 0x31c2bd41a98622 0x8961e582fc83a3)) (q (w 0x14402b870d0991 0x99614982888457 0xf5a133c037008d 0xf8c1ab42898866) (w 0x88c2e886c28523 0xd14104855f0432 0x1392149c1f309ca 0x1b0c28784530aee)))) (q (q (q (w 0xd140f9820909b6 0x13940f9817c8543 0x1c1425a42b98abe 0xb6415c821885b3) (w 0xbb62e0866a8433 0x61219ac3a70b71 0xd7622783578d6e 0x11d41e285970781)) (q (w 0x3ea1d3c2970736 0x3b207dc0f901d2 0xc407743b78096 0xa4a066c0d1019a) (w 0x3a2077c4c900ae 0xd1410c416f82de 0x4dc0674219847e 0xc02067c11702ba))) (q (q (w 0x8120aec3d307ea 0x43c20381310ab2 0xc72098c1c30846 0xf4c1fb85fd0ab2) (w 0x43c09882f305ea 0x4c60e184070846 0x101c02784390a61 0x13c0678131021e)) (q (w 0x13ea067c4070262 0x8ec37984c30206 0x79a098c4b5011e 0x23c09884270826) (w 0x43c27a84d1096a 0x13241b481110236 0x33c1b3825f009e 0xd1420381b10386))))))))) (q (q (q (q (q (q (q (q (w 0x12541148216819f 0xc7c2af84770462 0x1b6427f827f088a 0xd8208dc4f50a02) (w 0xf641ea82f507ee 0x33e20380cf03cf 0x1a5a0f3c40703cd 0x172407642298172)) (q (w 0x3e4133816e8477 0x7240f4836884cf 0x33c0f382f5059a 0xfdc1b141c9880e) (w 0xd8218ec40705e7 0x7a418e415d82ba 0xc760e481e707a6 0x8620aec40702b9))) (q (q (w 0x8d410cc0510abe 0xd861a284070a4a 0x17e0bf805f02e9 0x138425d80b30889) (w 0x5f4059c4d909be 0x6140b280ed0abe 0xd142e3840700be 0x614076821880bf)) (q (w 0x92c02f860102e6 0x8140c98361035e 0x4942e38345080e 0x138c111853880bf) (w 0x157c10480b30d82 0x5fc080816e82ff 0x171c1a2805f0402 0x6be0a3857480bf)))) (q (q (q (w 0x6bc02f83a10a69 0xd14203812506b6 0x43c12a815d05e6 0x1c403a84230bca) (w 0x1904003800900f2 0x7241e983db063a 0x101c06781e70362 0x7fc283405f893a)) (q (w 0x1342cd85b880e3 0x43c0a3821c819f 0xa641c64125880e 0x19620aec407054a) (w 0x52c35d41af80be 0x4d20e4c5c10712 0x112422780ed020a 0xcd40ab823702ba))) (q (q (w 0x7cc2e38407098e 0x7140e4804f0116 0x4d61a2849d035e 0x16e4082824f001d) (w 0x344007c0ed08ea 0x58c0a6816502ce 0x101c09a810902c2 0x13c04581f30b8e)) (q (w 0x12740d781c50392 0x41413a4135868a 0x113c01a817101da 0x1adc08480050892) (w 0x1a4c1c48395071e 0x101c027808b026a 0x71424e85c7068a 0xffa09ac1af03e6))))) (q (q (q (q (w 0x3ca0aec4250952 0x1aea0e4c6c30a16 0x5741cb838f028e 0x51c1ab415d880e) (w 0x72402886cf021e 0xbb40d7840702ba 0x3420aec345026a 0x157c0ae41c98892)) (q (w 0x10ec11b415d868a 0x33e06780ec83cf 0x22c06780fb02b9 0x7140e4849d0b8e) (w 0xd1417681e7080e 0x5760d781f3026a 0x51c0e4c35d0711 0x5740f3c1f5021e))) (q (q (w 0xd1420381af026a 0xbb40f3839e826b 0x7220aec407009e 0x16c36741c9880e) (w 0x51c0a9810f0016 0xd14176839f0392 0x4d41ed83d3059a 0xf4c17786f880b7)) (q (w 0x11a0a3c13507b6 0x7cc0b880cf020a 0x5341cf838f0d6e 0x101c2e08449089e) (w 0x12741a2815d0116 0x4d41ed83d3059a 0x3a023c1470b8e 0x5840b2870703e6)))) (q (q (q (w 0x2c0a581af02ce 0x42402383890b76 0x574045805b028e 0xf6c1ea83d3059a) (w 0x171c1a28407026a 0x974015400f893a 0x43c24e82550c06 0x101c1d385b9073a)) (q (w 0xf62023c345001e 0x2a02dc2cd038e 0xe240ab805b008e 0x101c1d385b9073a) (w 0xaa023c00f068a 0x1aea015c2ef05ea 0xd141d385b9073a 0x952067c407001e))) (q (q (w 0xe74087849d0056 0x3c1a283a70b72 0x4cc299402b880e 0x27c01586030602) (w 0x2412a837d019e 0x12740278047000a 0x16e41ce810f00be 0xd140078407074e)) (q (w 0x127415b80f08057 0xe74087802b0336 0xd1400783a70b72 0x33407d400f880e) (w 0x164c2c6402b81f2 0xbdc0f583d8808f 0x12a436c8400819f 0x884280824508aa)))))) (q (q (q (q (q (w 0x99c02482690476 0x1372024c00b04c6 0xd5427b85050002 0xac428083bd0a8a) (w 0x5bc07c806500ae 0x139402487070036 0x3c02f85c70792 0x22c0f981df068a)) (q (w 0x7dc00a81c5093a 0x61c00d800a8003 0xc0400084c903ae 0xf6c1fc81f902fe) (w 0xd1420383d3021e 0x7dc0f981c5001e 0x60f781b1008e 0x101c0eb868f030d))) (q (q (w 0x115c2ae8312802b 0x3b407c82210486 0x144149804b00d6 0x171c1a287070046) (w 0x6e0f984c909ca 0x63430284990625 0x8e0f982670a02 0x2c01180570541)) (q (w 0x5426484e50036 0x9e4139808b021e 0xff41bf81f906d6 0x3c02f849d0b8e) (w 0xbbc0fb81f3038a 0x11c00081cb05ea 0x9ec293400183de 0x6e0d2810e802b)))) (q (q (q (w 0x7dc24e84070002 0x143c23380ec8003 0x91c02b84530526 0x7cc2e384c909ca) (w 0xd14045802b032a 0x5ac0c581f30b8e 0xdc068402382d2 0x8c0ca804e8057)) (q (w 0x3c24e8001021e 0x33c02381f7038a 0x10340a281888003 0x7b417b83d88047) (w 0x88c27c8454806f 0x62c27186c1048e 0x5141c981850166 0x3bc0f9811d0016))) (q (q (w 0xf5408782bd07b6 0x7dc0e2840707b2 0x8241a2855f0002 0x3c150805103e6) (w 0x342023c00103d2 0x14940c280ed028a 0x47421a804b032a 0x14040c6854c8093)) (q (w 0x5bc11080f900ae 0x139438381a501da 0x12c02484c9024e 0x171c1a28407021e) (w 0x4440fb81f300be 0x7e404580470002 0x46a023c1c5093a 0x1abc0b381610786))))) (q (q (q (q (w 0x43c0e184070462 0x1c0c1c281268093 0x43c1fb80490196 0x34c1ed82bd015e) (w 0x11c2ce81c30b1a 0x7140fb8001006e 0x3c02f8345080e 0x8a000c05f0cb2)) (q (w 0x3ac104400f880e 0xaac27a402381f2 0x101c0ca864e806f 0xc43444047821e) (w 0xe740ba83c50722 0xa6414540498346 0xc60b980310722 0x17e1a2810307cd))) (q (q (w 0x9b41808661013d 0xff41bf8279077e 0x1b9436d83910c06 0x814024803100be) (w 0x43c1a284070696 0x86c0e181c707a2 0x41e68047009e 0x140406d81308093)) (q (w 0x17e27a84d109fe 0x68c24b4065868a 0x16c41b78309040a 0x1324024834d00ca) (w 0xd242038047009e 0x41e681c3021e 0x132433e805e808f 0x59c2aa834d009e)))) (q (q (q (w 0xd14023814b0286 0x40e1810f0692 0x6421c800a808f 0x81402785250306) (w 0x8440e181c7080e 0x11c11682310c7e 0xc442ca4019821e 0xb3412782630602)) (q (w 0x2c344828b0d36 0x5a42b08703007e 0x85c018822d0462 0xd14203814b0696) (w 0x408780190cba 0x8b42b682168063 0x11340348500808f 0x109401b84890562))) (q (q (w 0x13c264813100ae 0x12b2024c4ff09ea 0x140411082310abe 0x1240a18197042e) (w 0xd3432e80af0692 0x13441a284f50002 0x50c027404989fe 0x13ec11884b5042e)) (q (w 0x12407c80470412 0x11e0188019021e 0x132427a801709fd 0x1c442af8209016a) (w 0x2bc02381f30b6a 0x43c00c83450cba 0x5e0008031069a 0x49200cc2350339))))))) (q (q (q (q (q (q (w 0x8040be40318696 0xc426d80190abe 0x7cc000810f0326 0x1a6200cc017068a) (w 0xc640a084250912 0x11e27a84db09fe 0x8fc26d81030571 0x1241a584508093)) (q (w 0x43c1a28019009e 0xb6200cc0170002 0x43c00c81030402 0x1261a586588033) (w 0x1b641c0845b091d 0x13fc13f82b1078a 0x4f4225820c80bf 0x17c01b8051030a))) (q (q (w 0x139413f82230172 0x17e27a84db09fe 0x1bc07584310015 0x17a032c1010096) (w 0x192037c349032a 0xc02032c209025e 0x10d416680950622 0x1bc33b812106be)) (q (w 0xd142e3819500ca 0x614027834d080e 0x101c032806f0c02 0x13c0ca834d0b8e) (w 0x408780170032 0x16fc0b74065868a 0xc0404a80ab0152 0x101c18883fd0796)))) (q (q (q (w 0x6400b80010b8e 0x60c1ac835f009e 0x65403281630472 0x40878407069a) (w 0x1960278019002e 0x13c03281950061 0x1392032c001021e 0x13d426d806f86ca)) (q (w 0x22e00b8019068a 0x11fa054c0ff0969 0x59c02f40ab8446 0x101c0458051030a) (w 0xc400b80190692 0x41a2810f032a 0xd2402480468063 0x41a280310992))) (q (q (w 0x640328507002e 0x143c18c80a48063 0x13940c5860908a6 0x17c115806e80bf) (w 0x101c1a28507069a 0x17e1a284f509b6 0x56408f81950e31 0x11c05c82230992)) (q (w 0xd2c27a84db09ca 0xd14203850700be 0x6401881f90692 0x5e000810f002e) (w 0x1bdc2e2869103dd 0x12400b8407022a 0x5c0cc815b0002 0xc628f83868033))))) (q (q (q (q (w 0x5a024c3090275 0xadc1e3405f8356 0x1241bd840700be 0x63426a4049802e) (w 0x2a4268405f89e6 0x17e279805f00cb 0x1394280818d00c9 0xd2c02b805e80cb)) (q (w 0x6402784c90002 0x42435e40198092 0x132200cc019002e 0x4cc2c080d7008e) (w 0x4241a48345080e 0x400c834d0232 0x12600b81f50a0e 0x46402482fb0dd9))) (q (q (w 0x641a68017080e 0xd1402340498002 0x141c00080190692 0x11c33c84c8808f) (w 0x11e00c8017080e 0x101c0238679009d 0xaba023c019002e 0x13fc362869908da)) (q (w 0x110409e805109ea 0x45c24582570cc6 0x5c1a48345080e 0x11c0008019069a) (w 0x13c03284c8808f 0x132402b8049008e 0x6ac1b94047808e 0x64000834d008e)))) (q (q (q (w 0x7fc00b4001802e 0x176407640018002 0x1134247804d085a 0xdd427f850104aa) (w 0xfc427e834b095e 0x141c04782130986 0x76c0fe84d1096a 0x7ec1fe81f103b2)) (q (w 0xd2415e82ef0586 0x41f283d507ae 0x5e1a284f50b8e 0x5a00cc0ab09c9) (w 0x1fa000c00103a6 0x3340744017812a 0xe343008394808f 0xb84286848c8093))) (q (q (w 0x17e14385f2809f 0xc8a032c19b01e1 0x124037c3e50b5a 0x1fe14086028093) (w 0xc52045c08308c1 0x13e1b783ab009e 0xeea052c03b054d 0x6341dd40a98482)) (q (w 0x2ce2b880128157 0x1e00380010ccd 0x2d633e829d0829 0x18f2065c5f1074d) (w 0xebc32f40cd8256 0xd1416485dc819f 0xb8c13b825481a3 0x15dc288851681af)))))) (q (q (q (q (q (w 0x1ec03b80d281b7 0x1de0e1858d05a6 0xe3a076c39d069d 0x8942f140ef8dc6) (w 0x41d2825504d2 0x16c412a861f0756 0xdbc05a86030b86 0x140c000858481e3)) (q (w 0xfcc27783ed01f7 0x145c0f1853881ff 0xbfa082c223067e 0x416183e30512) (w 0xfc407f84fc8213 0xc2416185a481ff 0xbf208ac00104a2 0x430182550522))) (q (q (w 0x3bc35b863a822f 0x16ca077c1510762 0x65408741198a7a 0x4860f984e48237) (w 0x4960ca81990d0d 0x952067c0cf0a05 0x140a084c6030212 0x1c28141278c8a)) (q (w 0x1a4257810e800f 0x4c620385408257 0x4d605c82230415 0x140a09dc0590b3d) (w 0xd2c03741458a96 0x51e164850280df 0x140a0a6c1bb0a05 0x14c428141518696)))) (q (q (q (w 0x56e1e4835082af 0x140a0aec3c905a9 0xb1c28141638586 0x59e167850282cb) (w 0x140a0b5c2cd0a05 0xf8c28141738386 0x5f62b8850282eb 0x140a0bfc58d0a05)) (q (w 0xf242f041838b42 0x64e28e8502830b 0x140a0cac3c90629 0x150c28141978c3e) (w 0x6762fc85028337 0x140a0d1c6490a05 0xc8c28141a58c8e 0x6c60df8502835f))) (q (q (w 0x140a0ddc2610a05 0x1a8c28141bf8d4a 0x7162ce85028387 0x140a0e3c6af0a05) (w 0x190428141c98c36 0x74e13885028397 0x140a0edc47d0a05 0x18b428141e38b5a)) (q (w 0x7360e6850283cf 0x140a0f4c3c905b5 0x1e428140418082 0x4e009850280f3) (w 0x140a0f5c4910a05 0x43428141ed8d16 0x37e06f8502821b 0xb9a0f7c64d0a05))))) (q (q (q (q (w 0x160c28141fd8792 0x8461e482d0840b 0x140a109c3c905bd 0x34c28142178c32) (w 0x6a60d4850281a7 0x140a039c0730a05 0x7c28140218042 0x8662d18502803f)) (q (w 0x140a059c0b30a05 0x17c28140018002 0x16e02d850280bf 0x13a024c0490a05) (w 0x35c281404f8792 0x45e08b850281af 0x140a10ec2890a05 0xf2407642258682))) (q (q (w 0x3c6078850281db 0x140a08ac1150a05 0x344281407780ee 0x426084850281a3) (w 0x140a095c12b0a05 0x88c054406f80de 0xa32115c5010db2 0x66408d422d828e)) (q (w 0x3de02a80f68237 0x87a0ccc169046d 0x115210fc39904fe 0x54407742358baa) (w 0x1e403a81da81df 0x39a03ac1a3024e 0xc6a01ac035007e 0x57400940798202)))) (q (q (q (w 0x32e1d480ca8203 0x33633e81fb0199 0x3be0a880ef00e9 0xcaa0b2c1650431) (w 0x17ec14382810582 0x163a0d1c5ff0c46 0x2dc07941fb8686 0x41a3405380a6)) (q (w 0x840998138816f 0x8bc1188711021e 0x3660e380d901ba 0x21206ec51901e5) (w 0xb741354085858a 0x7ac2d34139867a 0xfd40d741eb8442 0x97c0c980cf0246))) (q (q (w 0x8660a880010bea 0x33a000c0010b51 0x7610c801d04be 0x79c0a8803f07f5) (w 0x8b201fc155075e 0x25413540cf868a 0x8b604a82fe8433 0x8120b5c16b002d)) (q (w 0xd1411240d981b2 0x8de1d884a0844b 0xcaa080c1010cc9 0x16c03a4239828e) (w 0x8fe18882fe8477 0x1bea0e5c1510395 0x180c2d8415382a6 0x7760ee8241816a)))))))) (q (q (q (q (q (q (q (w 0x5860b081690435 0x50c0a786a101c1 0x184a070c131023e 0x1a60348687080e) (w 0x43c17486e7076d 0xc240fb85b1032a 0x2dc03482b703e2 0x4942684131868a)) (q (w 0x4961a280b707da 0x47c0c3805106c9 0x139420383e909fa 0x13d41f684d103e6) (w 0x136c0928345016e 0x7cc06e84e4824b 0x132402b83ed09a2 0x13d426d80b9024a))) (q (q (w 0xda123c345016e 0xac40fb86870c3a 0x634280806906de 0x15c1f484fd048e) (w 0x7cc27281250992 0x136c05c83ed09a2 0x4961a284f5016e 0x1a421782b1006d)) (q (w 0x43c264818d0a02 0x139409281f701c2 0x2dc1f484fd03e6 0x6342644037868a) (w 0x42c0ee80e10a02 0x2dc1f484fd006e 0x7cc2728125068a 0x140409886fc806f)))) (q (q (q (w 0x7cc27280b7031a 0x1a61a28557015e 0x7dc36f864f021d 0x182c20380690992) (w 0xdc05783450aae 0x50c3544037824a 0x56c2f34069821e 0x1aa4071814b0016)) (q (w 0xfa427e81f7021e 0x2dc20381b70382 0x155c30581f309ca 0x38609280af068a) (w 0x38426481f700d1 0xd1405785570c16 0xdc06e8037024a 0x1bf201bc1f309ca))) (q (q (w 0x15c2648187023e 0x2dc203803700a2 0xfb42684037868a 0xd1405b803700d3) (w 0x48407080dc806f 0x132402b83ed09a2 0xdc0c58345016e 0xdc0c5851881bb)) (q (w 0x582070c1f309ca 0x7c4087819f08ce 0xfa427e811f0266 0xdc0928345016e) (w 0x2dc03480e101ba 0x7cc0344037868a 0xfb40bd40dd8a0e 0xdc06ec0dd01c3))))) (q (q (q (q (w 0x15f201bc345016e 0x1c603880f90206 0x1c40d081a70d71 0xebc0a885fc80e3) (w 0x1c603882d8816f 0xa1436d40e38402 0x38c18885068207 0x61c2b381888217)) (q (w 0x13f438f8506824b 0xdc28380970bea 0x38c283831101c6 0xb2c05e8328812f) (w 0x19d40054131806e 0x82404b80370262 0x2642ff413181c6 0xfa41f684fd09a2))) (q (q (w 0x2c2fd80c10166 0x8242838097006e 0x1172059c13101c6 0x25404185fb0a3e) (w 0x141c098833b0166 0x662059c0e30412 0x11403c80eb010e 0x4c419082fc8263)) (q (w 0xa4031806104d2 0xa0c19c851f04aa 0x3e401b80450076 0x58607182090a0e) (w 0xcec2fd80290061 0x3a40ea816e82f7 0x20c165801702f6 0x25c07c81610016)))) (q (q (q (w 0x5e07182090a0e 0x5c06080bd0015 0x25c07182090166 0x11a42a78228802f) (w 0x13040ae40b38552 0x2f6129829b053e 0xe2c04480790015 0xdc05e82550272)) (q (w 0x264104809701f2 0xaea03cc0e30a0e 0x1ec0ae825303fa 0x2cc27f800100f2) (w 0x5c27a84db0562 0x9a404b826304ae 0x26411f82f1057a 0x1e60718507006e))) (q (q (w 0x25417c83ed0395 0x25c131807909a2 0x306071850704d2 0x94c05e807b02b9) (w 0xbfc00081fd0576 0x141c07c80370182 0x9a404b82630412 0x2f607180170216)) (q (w 0x3dc05481910945 0x83436c8501027e 0x2e407f82230416 0x23404a800b005e) (w 0xaf4216841905fe 0x13fc15480b308de 0xac401b810b017a 0x5c27a84db0a0e)))))) (q (q (q (q (q (w 0x134404b825701c6 0xdc182407980f2 0xdc0b182fc8153 0x2f601b85ee8167) (w 0x1342059c3ed0165 0x38c28380bd01fe 0x3a60c084c88183 0x13fa08dc6d10235)) (q (w 0x60413f8129028a 0xa74057803d063e 0xa405382bb01ce 0x16408d8061004e) (w 0x824022850701f2 0x143c0c684428253 0x64420741398c4a 0x13fc115840b027e))) (q (q (w 0xf40f381b3036a 0xd407b8135041a 0x29c216841901ce 0x46c094806108f6) (w 0x140409c84c900b2 0x40432b82230172 0x13d415880f9030a 0x141c05e84d1002e)) (q (w 0x3041048045005e 0x23426d80970016 0x42c17e82bd0606 0x2cc03c803701c6) (w 0x1e408580bd09a2 0xc0a017c0e30a0e 0x1e4085802f012a 0x13940718507006e)))) (q (q (q (w 0x254003402f81c6 0x18c0158130806b 0x98c137805980d6 0x26403440618606) (w 0xa4018807983d2 0xdc009802d049e 0x141c1888209012e 0x1e2016c0e301f2)) (q (w 0x84203cc097006e 0x20c185864308ba 0x25c01b8079012a 0x38c28383110412) (w 0x95403d870880f3 0x254041830b05fe 0x5c03c40b3806e 0x2641f884d080f3))) (q (q (w 0xd4005804500c2 0x25c01b802d00f2 0xc4427e8209002e 0x38c07c802f0a0e) (w 0xd60228058805b 0x19c02e854700d1 0x1f407281d90332 0x3e401b82ff00f6)) (q (w 0x24016802f012e 0xc440718083012a 0x5c12a804d0026 0x1172004c0370616) (w 0xc440594059861e 0x25407c80590012 0x2607182090106 0x16600b80e10025))))) (q (q (q (q (w 0xc9a01ac0a70069 0x18c033802702d2 0x3e407380470056 0x2c0228017005e) (w 0x38c10480970012 0x3e401a404780b2 0x240058017005e 0x8240238059012e)) (q (w 0x4cc035403581c6 0x294033405d804e 0x174087819902e2 0xd4181825b04aa) (w 0xb401b802f01f2 0x25c004800b008a 0x11c044808700b2 0x10aa016c0e30412))) (q (q (w 0xa4087825502da 0xac0318067004e 0x21c044802d0046 0x2c0228059008e) (w 0x25c07180f90412 0xc44004802f002e 0x1c4a004c0e30a0e 0x2c01481d30076)) (q (w 0x5f42c482190bf6 0xdc06181470472 0x824283809701f2 0x3aa00bc00901c6) (w 0x2fc02280298026 0x5aa015c00901f2 0x2c0ab80bb0106 0x8242838009012e)))) (q (q (q (w 0x79c32b402d81c6 0xadc01f8656805f 0x9c017803b00c6 0xac118822f021e) (w 0x11400b850701f2 0x2fc0c184d102aa 0x240718209005a 0x22400985988057)) (q (w 0x2400b85070056 0xae0718209005a 0xfc400a825b09f9 0xa9c09b851f04aa) (w 0x36426880f900d6 0x43c01385990112 0x4c0118231045e 0xb402280bf002e))) (q (q (w 0x38c28380090412 0x87c0c684e4802b 0x14041d180150562 0x132401584ff09ea) (w 0x8c11880510276 0x2fc00b80430026 0x824004802d008a 0x6ac035401581c6)) (q (w 0x43c0138015056e 0x1664118822f0112 0x141c07c80130046 0x11400480bf002e) (w 0x4e0718209005a 0x56043822f01c9 0xac413f805702f1 0x9c01980630316))))))) (q (q (q (q (q (q (w 0x53c01c84c9021e 0x5c27a813d0292 0x11400a802b09fe 0x141c104802d017e) (w 0x8e07c800901c6 0xbe013826500c5 0xbc08782310051 0x5401180130076)) (q (w 0xb405f80450056 0x141c00480f9002e 0x1c02009c0e30412 0x8c4045800b017e) (w 0x2404b80f90096 0x5e07182090a0e 0x43c00981f500d1 0x141c10480bf002a))) (q (q (w 0x5c07c800901c6 0x9c09980ac8027 0x20c00a80e7021e 0x4c00580bb012a) (w 0x141c004809701f2 0x4e00b80e30412 0x95408781bd0109 0x254041845d004e)) (q (w 0x2c28f80310176 0x5c0098045009a 0x38c07c85070412 0xd1a004c009012e) (w 0x50c2644013806e 0x7241928568802b 0x8e01b8694802f 0x3a013c0710a0d)))) (q (q (q (w 0x1442648237023e 0x114c28780f50dea 0x43c1f784fd0aee 0x2440f981f109ca) (w 0x136c01b84ef096a 0xa601b84f0801f 0xa426881f7001d 0x30c2d381b8801f)) (q (w 0x5cc272865d015e 0x24408786e903e6 0x3c00b84ef096a 0x3e01b80130046) (w 0x13bc00781f70dd1 0x3e0fc8027006e 0x1ba2009c51b09e9 0x3e01b84ef001e))) (q (q (w 0x88c06d808d02b1 0x427740178172 0x3c08940018126 0x15c08c85648047) (w 0x130c05880230992 0xa60078614804f 0x492015c2350485 0xec408e8669029a)) (q (w 0xafc0018470805b 0x3c308800a8007 0xb6068802c805f 0x4aa018c00f0b09) (w 0x90a019c3ab0c26 0x13d411180170bd6 0x414268401789b6 0x5c26d84f50026))))) (q (q (q (q (w 0xeb4032801a802f 0x16da00dc1f1056e 0xde40844035801e 0xea425b83c70736) (w 0x1e04d8006806f 0xe6264800f0dfd 0x1a1a01dc00f0811 0x1441d882370dee)) (q (w 0xcfc18c852d0992 0xc6201fc4f509b6 0x45400d84c9067e 0x6e27e853709b6) (w 0x154114806d0005 0x10dc296805308f2 0x12b419980db067e 0x14dc27a82eb0446))) (q (q (w 0x13fc37e801b0a02 0x136c27e8013007e 0xe00b8659002e 0x6e027830d0329) (w 0xcac196807f03f9 0x19b201fc00f0036 0x3c2d440438246 0x180c10982fe808b)) (q (w 0x11e00780b50482 0x18ca014c0290991 0x12e007810700fe 0x93c128830d03dd) (w 0x13e1fc81be809b 0x2842a882570335 0x162413e808d013a 0x3c0a3832f03b6)))) (q (q (q (w 0x117c2db815a80a3 0x1af2029c00f06de 0x2c01e828701da 0xdbc01f80430096) (w 0x234023401b8036 0x4440c5852b03ba 0x56c0a085790a46 0x132402b801b09fe)) (q (w 0x136c001822300a6 0xee40c784628037 0xdac1ee83df0bae 0x56c36c845f0802) (w 0x1154254804509fe 0x88c12184570aba 0xf600d850109b6 0x2bc26181a309fd))) (q (q (w 0x3cc2d9852f011a 0x132402b818d0de6 0x114c2878521007a 0x6c28082230486) (w 0x1a5400784db0006 0x17ec0f6401b8dfa 0x62c20a8371056e 0x9c02b81410a46)) (q (w 0x13fc01184c90446 0x1c5a013c00f008a 0xacc2088337039e 0x2a01ec2d7056a) (w 0xecc08f812f03ae 0xfc2a984c8807f 0x59c01e85730316 0x100419883db033a)))))) (q (q (q (w 0x111c254855d0ade 0x90c229845508ae 0x9c28086d90446 0x136c18b804509fe) (w 0xdc27f4027801e 0x83430481410316 0x143c15b853b08a6 0x14405780f3084a)) (q (w 0x88c02b8007022a 0x6c01380230992 0x13f429b84db0006 0xde001801b004e) (w 0x3241a181030c95 0x2c02f804102a6 0x3c0a3802d0762 0xf61ed802a805b))) (q (q (w 0xb41a686d90386 0x136c1118115000e 0x1442e68244805b 0x88c01684c900ae) (w 0x140401384db000e 0x9c27e80370a6e 0x95200dc0030036 0xf410e402786ea)) (q (w 0xb61118147044a 0x15ac0f08013041d 0x14ec21e84ff0282 0x1bcc02b84250852) (w 0x16a400786150992 0x13801e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1058472913675935767),(1,119859250208800),(3,1035946124077326450),(4,1761313),(7,223),(9,69823509700862942178967574),(10,102815948431406),(11,1040451373172793376),(12,864723567739355161),(13,102266862837792),(14,1058472920454586482),(15,896319142465953906),(16,842273745229897842),(17,1974447),(18,864741162073145376),(19,128108608520396),(20,1892398),(21,522476934765445152),(22,4442382558283312613674678057656352),(23,8634067138824708964486),(24,1974503),(25,1085494518286516338),(26,1974507),(28,1925166),(29,238),(34,1925351),(36,8781708649256549941362),(38,1040451924875878514),(39,1103502319658524786),(45,1017931725836279922),(52,1491059),(55,129208119894130),(57,1076463127560872050),(58,8338914727845095194738),(59,8338910223695779127410),(84,118211594469526),(85,13577312604387119996975),(91,71032952232041246404968562),(98,8634076146022420430995),(101,1085496717980836020),(102,1085497268273733825),(103,8634062633022300176498),(105,842273745968218226),(106,1657386792527667271),(107,1058472920589369458),(110,942113),(111,846779546564911218),(113,1581089),(116,792727004046802990),(119,594282251772267059997515833458),(120,1085494518219145330),(125,132506655055986),(126,1080966727188471920),(127,1974327),(134,990912328974811250),(139,8523364151436110266482),(144,1499200),(147,1017933926738837618),(163,120410953375858),(168,129208120270962),(171,842271545871089778),(175,8634076146022420242579),(178,124259512524914),(185,102816619585650),(186,16443416690),(190,986406529451376754),(191,1017928977057505394),(201,1058473471284658290),(203,1058472920455127154),(205,986407080079966322),(210,1017933926738862194),(212,986406526162886770),(214,16174817437),(215,1099007516862759026),(216,124257364779122),(221,8671014676764995158130),(225,1099002568590942322),(226,1099002566443196530),(227,846779546565165170),(230,1017933924591100018),(232,986391134678147211),(237,986406526230118514),(241,124257096343666),(245,7084391993651047055421),(253,70730351788229414482444444),(258,842273747041992818),(267,846779546565034098),(274,986407080079573106),(275,224854490456104),(278,8191327264458147045523),(281,1581110),(285,8338914727844826472562),(294,216059672625224),(331,1071985919098724522),(342,183623811121199),(370,508942495712141344),(396,1288149344155197472),(410,72544330885527008106348716),(438,197919140020263),(449,13355929156955920621615),(487,8080516178031825715357),(523,3514655),(525,4169446096402129764412),(527,3449113),(552,1884353),(565,3481935),(569,1630365194696540234),(576,8191340772507713495179),(577,3874275668825586860071),(580,3416427),(594,333304857480085518),(607,126458199769116),(614,15436791990),(615,126458468417626),(617,15436529779),(630,119861130215514),(632,1753143),(643,12886147105),(647,3383583),(660,1441214007527989280),(671,106114953052317),(674,4169256920475211399182),(676,292764215570456608),(680,333304858486767638),(686,3481969),(693,11142315338119445266446),(707,995408229403050120),(708,999919527894032538),(712,175926222782493),(725,130857387704489),(734,102814740209757),(738,118209782145162),(750,999917328870269063),(769,14564384972),(770,238048629882912),(771,132506655088855),(778,15503966383),(779,1067475172176052429),(784,819738705199775883),(795,481935190055428110),(811,1884215),(812,1884342),(820,968374537145409671),(823,16175194339),(824,13577312604388730609711),(825,67103352950441142543122578),(831,15503966254),(835,12282331304),(851,8670969634171383144587),(854,12081004697),(866,14630608971),(876,16108044397),(884,1491031),(885,1753270),(889,157233317150742),(894,1884275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x15ac21f84170631 0x3c27f867f00ae 0xf618884b4806f 0x4c00081e5006d) (w 0x13441f6823309b6 0xf4112400183e6 0x234049808f09de 0xe0a009c3ed0002)) (q (w 0x13fc06684db0db2 0x45c1a481510c2e 0x12240a38075009a 0x3d41f9842509de) (w 0x13240f980570026 0x3c1f680010c2a 0x607181f309a2 0x1344004c00909e1))) (q (q (w 0x600084508027 0xde00782cb0459 0x162201ec00f0605 0x3c240403f801e) (w 0x10e00786728083 0x1772023c00f0d4d 0x3c0af404b801e 0x14e00780c480a3)) (q (w 0x1322007c00f03f5 0x53c2644055823a 0x1760bb83b480b3 0x132202fc6690991) (w 0x5dc029406181fa 0x1960e884c880a7 0x1322033c0ef0991 0x5dc05b406b83d6)))) (q (q (q (w 0x8e01184c880db 0x195c1f6806709e1 0x4272801703be 0x427240178cae) (w 0x1c6172850080cf 0x5e004801700ce 0x35c12a82690065 0x6bc0c980cb02ea)) (q (w 0x54400b836f00de 0x5e0ef865707da 0x62019c311006d 0x180c25a803f015e) (w 0xc0a3802d0622 0x436c86e909de 0x5c26d83ed03be 0xe07f800900ce))) (q (q (w 0x6c033400989a2 0x7e428340098012 0xc00484d10002 0x2001c2070003) (w 0x55c00040098296 0x660638000802f 0x200dc0c30001 0x86c000402d842a)) (q (w 0x19e0b98000806f 0x200ac0150001 0x8c4000405980b2 0x1d60bf800080df) (w 0x2020c0410001 0x11c00040798362 0x1ee0e28000808f 0x203ec1c70001))))) (q (q (q (q (w 0x814000407f81be 0x14602880008107 0x2042c3cf0001 0x85c000406180c2) (w 0x14e0298000810f 0x2001c0030049 0x34c000402580ca 0x2262de800080cb)) (q (w 0x2039c0730001 0x7c00040218042 0x16e02d8000803f 0x203bc0770001) (w 0xb4067400180d6 0xd3402c84cd024e 0x1ab2016c4d30072 0x1404f800f00de))) (q (q (w 0xdc06781db007e 0x13c00b4005828e 0x6940b280050032 0xd3411d81270386) (w 0x133401684d30072 0x7dc00a8686800b 0x84074400f800a 0x8f4005816900aa)) (q (w 0x73403e81e3004a 0x3c04286fd00ce 0x7cc01c834d03ee 0x22420d4005800a) (w 0x5400580010106 0x43c003805f057a 0x13fc03c807700ea 0x1427a8039069a)))) (q (q (q (w 0x18403381f703e6 0xa432c86fd0046 0x13bc00184ec8003 0x160ff853e8007) (w 0xaa003c0450df9 0x4b41ee8485044e 0xacc2a2848306da 0x12640558671056a)) (q (w 0x4840c686d90c0a 0x4034805706a6 0xc428086fd000e 0x192003c0dd0dfa) (w 0x1bcc079808d015e 0x402b80070002 0x140417284d0801f 0x152426840158002))) (q (q (w 0x400380f10316 0x1443104015802a 0x52010c1db019e 0x196437584e50a0e) (w 0x8e2948000802b 0x2c2e2801f0079 0xfe4121822100fe 0xec039866f00f6)) (q (w 0x3c2878453000e 0x114c27280230a02 0x54283800f0a1e 0x13940118500803f) (w 0x141c007850f08a6 0x6c0434023802a 0x164412184bf0442 0xec018866f00ee)))))) (q (q (q (q (w 0x143c22980070046 0x7c00a8507001e 0xddc0dd400f89ca 0x2419a810f049e) (w 0x260a88079075e 0x56007804508a1 0xa8c2c3824900c5 0xab413e82b1021a)) (q (w 0x402b8007094a 0x93404080a2803f 0x7c06a825908ca 0x97c02580a90022) (w 0xa3c36c8307001a 0x45c02184c30016 0x51c057801b0032 0x7cc0108053009a))) (q (q (w 0x1574213841f06a6 0xbac379842908d6 0x401d83ab0a02 0x36003800f002a) (w 0xd2426180790009 0x1b1427a84730c6e 0xec1d58501001a 0x10942448057000e)) (q (w 0x13fc04780010de6 0x12d4278800f002a 0x1600781f309a2 0x51c0e183f90085) (w 0x1312006c05b03e6 0x133c1f88637035a 0xec02e800d03e6 0x15c002834d000e)))) (q (q (q (w 0x3c00a84ff0002 0x1400781f3099a 0x3c071800f0466 0x2a006c1f9000b) (w 0x6a40a38033008e 0x342668007000a 0xa14024400f808a 0x16c10182550016)) (q (w 0x5440028197003a 0x1b2005c3af000e 0x242d58297004e 0x5d400583af0002) (w 0x3c0038151035e 0x2601a800d0cb2 0x23404981db09dd 0x3e03880008017))) (q (q (w 0x3e007860709e1 0xbc02082950685 0x51c0198127002e 0x1c0b280050352) (w 0x46007834d099a 0x5f412b827d0aa1 0x400283110336 0x6c00584cd000e)) (q (w 0x139400780070022 0x1392004c4d10012 0x3ea000c00100e2 0x240008003000e) (w 0x4c00684d10cb2 0x8040024001801a 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h48 h59 h72 h79 h92 h95 h97 h103 h112 h124 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R u92 Z1439 92) 124),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u1 Z9 1)⟩,⟨Z472,Z1886,Z3763,Z472⟩,⟨(R u72 Z814 72),(R Z2220 u123 123),(R (R Z4137 u48 48) u112 112),(R u72 Z814 72)⟩,⟨(R Z1176 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z3451,(R u65 Z130 65)⟩,⟨(R Z560 u79 79),(R u98 Z1948 98),Z3861,(R Z560 u79 79)⟩,⟨Z962,Z2307,Z962,Z962⟩,⟨(R u72 Z1222 72),Z2795,(R u72 Z1222 72),(R u72 Z1222 72)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3543,(R u65 Z239 65)⟩,⟨Z653,Z2091,Z3951,Z653⟩,⟨Z1038,(R (R Z2379 u112 112) u126 126),Z1038,Z1038⟩,⟨Z1273,(R Z2906 u128 128),Z1273,Z1273⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z1794 u97 97) u103 103),Z3639,(R u72 Z400 72)⟩,⟨Z713,(R u98 Z2154 98),Z4061,Z713⟩,⟨(R u82 Z1103 82),(R Z2641 u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u59 Z1356 59),(R (R Z2989 u50 50) u60 60),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1469 u31 31) u61 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z28 65)⟩,⟨Z498,(R (R Z1899 u97 97) u103 103),Z3803,Z498⟩,⟨(R u82 Z906 82),(R u124 Z2252 124),Z4158,(R u82 Z906 82)⟩,⟨(R Z1181 u95 95),Z2729,(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u72 Z185 72),(R u62 Z1515 62),Z3464,(R u72 Z185 72)⟩,⟨(R u92 Z594 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3874,(R u92 Z594 92)⟩,⟨(R Z967 u81 81),Z2324,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1226,(R u127 Z2834 127),Z1226,Z1226⟩⟩,⟨⟨Z281,(R u92 Z1649 92),Z3591,Z281⟩,⟨(R Z665 u79 79),Z2102,(R (R Z4025 u48 48) u112 112),(R Z665 u79 79)⟩,⟨Z1057,Z2488,Z1057,Z1057⟩,⟨(R Z1282 u81 81),Z2912,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u72 Z404 72),(R u98 Z1826 98),Z3682,(R u72 Z404 72)⟩,⟨Z720,(R u98 Z2163 98),Z4074,Z720⟩,⟨(R u82 Z1113 82),(R Z2646 u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u92 Z1369 92),(R u63 (R u59 Z3029 59) 63),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1478,Z3328,(R u65 Z116 65)⟩,⟨(R u15 Z519 15),(R u34 Z1924 34),Z3823,(R u15 Z519 15)⟩,⟨Z917,(R u124 Z2259 124),Z917,Z917⟩,⟨Z1200,(R Z2750 u125 125),Z1200,Z1200⟩⟩,⟨⟨(R u65 Z225 65),Z1534,Z3489,(R u65 Z225 65)⟩,⟨(R u15 Z621 15),Z2011,Z3918,(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),Z2329,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1235,(R u127 Z2847 127),Z1235,Z1235⟩⟩,⟨⟨Z300,(R u98 Z1736 98),Z3613,Z300⟩,⟨(R Z670 u79 79),(R Z2111 u97 97),(R (R Z4041 u48 48) u112 112),(R Z670 u79 79)⟩,⟨Z1064,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨(R u18 Z1308 18),Z2958,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1836 98),Z3706,(R u65 Z440 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2198,Z4118,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2679,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u124 (R u92 Z1424 92) 124),(R u63 (R u59 Z3036 59) 63),(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1496 u95 95) u125 125),Z3339,(R u65 Z126 65)⟩,⟨Z548,(R u98 Z1938 98),Z3832,Z548⟩,⟨Z952,(R (R Z2297 u47 47) u61 61),Z952,Z952⟩,⟨(R u72 Z1214 72),(R u62 Z2755 62),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1549 u126 126),Z3536,(R u65 Z232 65)⟩,⟨(R u15 Z634 15),(R u72 Z2056 72),Z3944,(R u15 Z634 15)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2362,(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1262,(R (R Z2881 u55 55) u64 64),Z1262,Z1262⟩⟩,⟨⟨(R u72 Z329 72),(R Z1770 u33 33),Z3618,(R u72 Z329 72)⟩,⟨Z700,(R u34 Z2137 34),Z4055,Z700⟩,⟨(R Z1072 u81 81),Z2624,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z2964 u123 123) u125 125),(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1841 98),Z3739,(R u65 Z449 65)⟩,⟨Z777,Z2211,Z4128,Z777⟩,⟨(R (R Z1153 u31 31) u55 55),(R u124 Z2690 124),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u124 (R u92 Z1440 92) 124),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z486,Z1887,Z3794,Z486⟩,⟨(R u72 Z817 72),(R Z2221 u123 123),(R (R Z4138 u48 48) u112 112),(R u72 Z817 72)⟩,⟨(R Z1177 u95 95),(R (R Z2722 u55 55) u61 61),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨Z139,(R u62 Z1504 62),Z3460,Z139⟩,⟨(R Z588 u28 28),(R u98 Z1949 98),Z3866,(R Z588 u28 28)⟩,⟨Z963,Z2313,Z963,Z963⟩,⟨Z1223,(R (R Z2801 u114 114) u126 126),Z1223,Z1223⟩⟩,⟨⟨Z244,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3553,Z244⟩,⟨Z654,Z2093,(R (R Z3952 u48 48) u112 112),Z654⟩,⟨Z1051,(R (R Z2381 u112 112) u126 126),Z1051,Z1051⟩,⟨Z1274,(R Z2907 u128 128),Z1274,Z1274⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z1795 u97 97) u103 103),Z3641,(R u72 Z401 72)⟩,⟨Z716,(R u98 Z2157 98),Z4069,Z716⟩,⟨(R u82 Z1107 82),(R Z2642 u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u59 Z1357 59),(R u124 Z2994 124),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1470 u31 31) u61 61),Z3317,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z509 u66 66),(R (R Z1900 u97 97) u103 103),Z3806,(R Z509 u66 66)⟩,⟨(R u82 Z907 82),Z2253,Z4162,(R u82 Z907 82)⟩,⟨Z1182,Z2739,Z1182,Z1182⟩⟩,⟨⟨(R u72 Z186 72),(R u62 Z1516 62),Z3465,(R u72 Z186 72)⟩,⟨(R u92 Z597 92),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3875,(R u92 Z597 92)⟩,⟨(R u18 Z971 18),(R Z2325 u125 125),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u72 Z1227 72),(R u127 Z2837 127),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1656 u95 95) u128 128),Z3594,(R u72 Z287 72)⟩,⟨(R Z666 u79 79),Z2103,Z4035,(R Z666 u79 79)⟩,⟨Z1058,Z2525,Z1058,Z1058⟩,⟨(R Z1286 u81 81),Z2946,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u72 Z405 72),(R u98 Z1827 98),Z3684,(R u72 Z405 72)⟩,⟨Z721,Z2170,Z4075,Z721⟩,⟨(R u82 Z1114 82),Z2647,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u92 Z1370 92),(R u63 (R u59 Z3030 59) 63),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1479,Z3333,(R u65 Z117 65)⟩,⟨(R u15 Z531 15),(R u98 Z1932 98),Z3826,(R u15 Z531 15)⟩,⟨(R Z941 u17 17),(R u124 Z2265 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1210,(R Z2751 u125 125),Z1210,Z1210⟩⟩,⟨⟨(R u65 Z226 65),Z1538,Z3493,(R u65 Z226 65)⟩,⟨(R u15 Z622 15),(R u39 Z2014 39),Z3925,(R u15 Z622 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u62 Z2335 62),(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1236,(R u127 Z2850 127),Z1236,Z1236⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u98 Z1739 98),Z3614,(R u39 (R u15 Z315 15) 39)⟩,⟨Z671,(R Z2112 u97 97),Z4044,Z671⟩,⟨Z1065,Z2594,Z1065,Z1065⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2959 u123 123) u125 125),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1837 98),Z3733,(R u65 Z443 65)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2201,Z4120,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1121 82),Z2680,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R u63 (R u59 Z3037 59) 63),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1497 u95 95) u125 125),Z3341,(R u65 Z127 65)⟩,⟨Z554,(R u98 Z1942 98),Z3847,Z554⟩,⟨Z953,(R (R Z2299 u47 47) u61 61),Z953,Z953⟩,⟨Z1215,Z2782,Z1215,Z1215⟩⟩,⟨⟨(R u65 Z233 65),(R Z1550 u126 126),Z3538,(R u65 Z233 65)⟩,⟨Z650,(R (R Z2058 u103 103) u112 112),Z3945,Z650⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2364,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1265,(R (R Z2883 u55 55) u64 64),Z1265,Z1265⟩⟩,⟨⟨(R u72 Z332 72),Z1780,Z3619,(R u72 Z332 72)⟩,⟨Z701,(R u98 Z2145 98),(R (R Z4056 u48 48) u112 112),Z701⟩,⟨(R Z1074 u81 81),Z2630,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2965,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1850,Z3741,(R u65 Z450 65)⟩,⟨(R u15 Z778 15),Z2214,Z4129,(R u15 Z778 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u124 Z2691 124),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z1433 92) 124),(R u124 (R u92 Z1433 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1441 92),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u65 Z24 65)⟩,⟨Z489,Z1888,Z3800,Z489⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2222 u123 123),Z4153,(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1179 u95 95),(R (R Z2724 u55 55) u61 61),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨Z161,(R u62 Z1510 62),Z3462,Z161⟩,⟨(R Z590 u28 28),(R u98 Z1950 98),Z3868,(R Z590 u28 28)⟩,⟨(R Z964 u81 81),Z2315,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u72 Z1224 72),(R (R Z2804 u114 114) u126 126),(R u72 Z1224 72),(R u72 Z1224 72)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z1630 u31 31) u64 64),Z3575,(R u72 Z275 72)⟩,⟨Z663,Z2094,Z3955,Z663⟩,⟨Z1052,(R u127 Z2420 127),Z1052,Z1052⟩,⟨Z1277,(R Z2909 u128 128),Z1277,Z1277⟩⟩,⟨⟨(R u72 Z402 72),(R u34 Z1800 34),Z3644,(R u72 Z402 72)⟩,⟨Z718,(R u98 Z2160 98),(R (R Z4070 u48 48) u112 112),Z718⟩,⟨(R u82 Z1108 82),(R Z2644 u123 123),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u59 Z1361 59),(R u124 Z2995 124),(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1471 u31 31) u61 61),Z3318,Z88⟩,⟨Z512,(R (R Z1901 u97 97) u103 103),Z3808,Z512⟩,⟨(R u82 Z910 82),(R u124 Z2257 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1191,(R Z2747 u125 125),Z1191,Z1191⟩⟩,⟨⟨(R Z191 u66 66),Z1528,Z3467,(R Z191 u66 66)⟩,⟨Z613,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3879,Z613⟩,⟨(R u18 Z974 18),(R Z2326 u125 125),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u72 Z1228 72),(R u127 Z2841 127),(R u72 Z1228 72),(R u72 Z1228 72)⟩⟩,⟨⟨(R u72 Z288 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3595,(R u72 Z288 72)⟩,⟨(R Z667 u79 79),Z2106,Z4039,(R Z667 u79 79)⟩,⟨Z1059,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1059,Z1059⟩,⟨(R u18 Z1293 18),Z2947,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1828 98),Z3686,(R u1 Z421 1)⟩,⟨Z722,(R u59 Z2186 59),Z4114,Z722⟩,⟨(R u82 Z1115 82),(R (R Z2671 u50 50) u60 60),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1381,(R u63 (R u59 Z3031 59) 63),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1490,Z3335,(R u65 Z118 65)⟩,⟨Z542,(R u98 Z1936 98),Z3829,Z542⟩,⟨Z948,(R u124 Z2269 124),Z948,Z948⟩,⟨(R u72 Z1211 72),(R Z2752 u125 125),(R u72 Z1211 72),(R u72 Z1211 72)⟩⟩,⟨⟨(R u65 Z227 65),Z1540,Z3496,(R u65 Z227 65)⟩,⟨Z628,(R u39 Z2017 39),(R (R Z3931 u48 48) u112 112),Z628⟩,⟨(R u82 Z1008 82),(R u62 Z2339 62),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1247,(R Z2855 u103 103),Z1247,Z1247⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3615,(R u39 (R u15 Z318 15) 39)⟩,⟨Z694,(R Z2115 u97 97),Z4046,Z694⟩,⟨Z1069,(R u59 Z2603 59),Z1069,Z1069⟩,⟨(R u82 Z1319 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1838 98),Z3735,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2207,(R (R Z4124 u48 48) u112 112),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1126,(R u124 Z2681 124),Z1126,Z1126⟩,⟨(R u92 Z1428 92),(R u124 Z3111 124),(R u92 Z1428 92),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1498 u125 125),Z3432,(R u65 Z128 65)⟩,⟨Z558,(R u98 Z1943 98),Z3848,Z558⟩,⟨Z960,(R (R Z2300 u47 47) u61 61),Z960,Z960⟩,⟨(R u72 Z1216 72),Z2783,(R u72 Z1216 72),(R u72 Z1216 72)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1552 u126 126),Z3540,(R u65 Z237 65)⟩,⟨Z651,Z2064,Z3946,Z651⟩,⟨Z1023,(R (R Z2376 u112 112) u126 126),Z1023,Z1023⟩,⟨Z1267,(R (R Z2884 u55 55) u64 64),Z1267,Z1267⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1781,Z3633,(R (R Z352 u79 79) u103 103)⟩,⟨Z705,(R u98 Z2148 98),Z4059,Z705⟩,⟨(R u18 Z1087 18),Z2633,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u62 Z2971 62),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u65 Z452 65),Z1852,Z3745,(R u65 Z452 65)⟩,⟨(R u15 Z780 15),(R Z2217 u123 123),(R (R Z4135 u48 48) u112 112),(R u15 Z780 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2692,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,(R u127 Z3260 127),(R u65 Z25 65)⟩,⟨Z497,Z1898,Z3801,Z497⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2223,Z4154,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1180 u95 95),(R (R Z2726 u55 55) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R u72 Z184 72),(R u62 Z1513 62),Z3463,(R u72 Z184 72)⟩,⟨Z593,Z1955,Z3873,Z593⟩,⟨(R Z966 u81 81),(R Z2323 u125 125),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u72 Z1225 72),(R (R Z2805 u114 114) u126 126),(R u72 Z1225 72),(R u72 Z1225 72)⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3589,(R u72 Z276 72)⟩,⟨Z664,Z2096,Z3957,Z664⟩,⟨Z1053,(R (R (R Z2430 u79 79) u103 103) u112 112),Z1053,Z1053⟩,⟨Z1280,(R Z2910 u128 128),Z1280,Z1280⟩⟩,⟨⟨(R u72 Z403 72),(R u34 Z1802 34),Z3680,(R u72 Z403 72)⟩,⟨Z719,(R u98 Z2161 98),Z4073,Z719⟩,⟨(R u82 Z1109 82),(R Z2645 u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z3016 u114 114) u126 126),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1473 u31 31) u61 61),Z3327,(R u65 Z115 65)⟩,⟨(R u15 Z518 15),Z1905,Z3809,(R u15 Z518 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2258,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,(R Z2748 u125 125),Z1197,Z1197⟩⟩,⟨⟨Z194,Z1532,Z3488,Z194⟩,⟨Z618,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3881,Z618⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2328 u125 125),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1230,(R u127 Z2843 127),Z1230,Z1230⟩⟩,⟨⟨Z293,(R u98 Z1735 98),Z3596,Z293⟩,⟨(R Z668 u79 79),Z2109,Z4040,(R Z668 u79 79)⟩,⟨Z1063,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1063,Z1063⟩,⟨(R u18 Z1297 18),Z2948,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1829 98),Z3688,(R u65 Z437 65)⟩,⟨Z723,Z2197,(R (R Z4115 u48 48) u112 112),Z723⟩,⟨(R u82 Z1119 82),(R u124 Z2678 124),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3035 59) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1495 u95 95) u125 125),Z3337,(R u65 Z125 65)⟩,⟨Z547,(R u98 Z1937 98),Z3830,Z547⟩,⟨Z950,Z2276,Z950,Z950⟩,⟨Z1212,Z2753,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z231 65),(R Z1548 u126 126),Z3500,(R u65 Z231 65)⟩,⟨(R u15 Z633 15),(R u72 Z2053 72),Z3936,(R u15 Z633 15)⟩,⟨(R u82 Z1009 82),(R Z2351 u48 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1259 u17 17),(R (R Z2880 u55 55) u64 64),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1746,Z3617,(R u39 (R u15 Z320 15) 39)⟩,⟨Z695,(R u34 Z2134 34),Z4050,Z695⟩,⟨(R Z1070 u81 81),Z2623,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1839 98),Z3738,(R u65 Z447 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2209,Z4127,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1129,(R u124 Z2682 124),Z1129,Z1129⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1499 u95 95) u125 125),Z3434,(R u65 Z129 65)⟩,⟨(R Z559 u79 79),(R u98 Z1944 98),Z3854,(R Z559 u79 79)⟩,⟨Z961,(R (R Z2302 u47 47) u61 61),Z961,Z961⟩,⟨(R u72 Z1218 72),Z2789,(R u72 Z1218 72),(R u72 Z1218 72)⟩⟩,⟨⟨(R u65 Z238 65),Z1606,Z3542,(R u65 Z238 65)⟩,⟨Z652,(R Z2088 u33 33),Z3950,Z652⟩,⟨Z1032,(R (R Z2378 u112 112) u126 126),Z1032,Z1032⟩,⟨Z1268,Z2897,Z1268,Z1268⟩⟩,⟨⟨(R u72 Z381 72),Z1792,Z3635,(R u72 Z381 72)⟩,⟨Z707,(R u98 Z2151 98),Z4060,Z707⟩,⟨(R u18 Z1095 18),Z2636,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1341,(R u62 Z2972 62),Z1341,Z1341⟩⟩,⟨⟨Z455,(R u39 Z1866 39),Z3756,Z455⟩,⟨(R u15 Z783 15),(R Z2219 u123 123),(R (R Z4136 u48 48) u112 112),(R u15 Z783 15)⟩,⟨Z1167,(R Z2696 u114 114),Z1167,Z1167⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
