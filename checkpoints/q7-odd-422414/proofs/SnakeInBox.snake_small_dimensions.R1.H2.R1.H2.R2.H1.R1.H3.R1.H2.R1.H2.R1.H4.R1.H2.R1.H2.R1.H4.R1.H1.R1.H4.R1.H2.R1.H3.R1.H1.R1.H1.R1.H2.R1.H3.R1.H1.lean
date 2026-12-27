import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695672337) (lf 123709890977949) (lf 10940039198)) (node (lf 7600842263877932630150) (lf 68723839311901) (lf 68727060930667) (lf 123157785346106)) (node (lf 972878684850667656) (lf 58829979639883) (lf 1711436585663037500) (lf 972878684850667656)) (node (lf 35736342732825) (lf 7852466261) (lf 3285391) (lf 35736342732825))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 1425571)) (node (lf 936845489248239752) (lf 139100905906333) (lf 1892559) (lf 15369617486)) (node (lf 120407060603019) (lf 14027432077) (lf 3482023) (lf 120407060603019)) (node (lf 1384611) (lf 118761685926086) (lf 3539325) (lf 1384611))) (node (node (lf 13624254603) (lf 16443220149) (lf 133606435250403) (lf 1425462)) (node (lf 117108525703317) (lf 811075) (lf 133605831098546) (lf 15033213024)) (node (lf 121506572230797) (lf 62128917192781) (lf 3391803) (lf 121506572230797)) (node (lf 12416524455) (lf 136904298930389) (lf 138548129792016) (lf 12416524455))) (node (node (lf 918828892453707914) (lf 1414163272303001642) (lf 1908841) (lf 12482723894)) (node (lf 963853893275631750) (lf 127008023109831) (lf 843863) (lf 131956831289446)) (node (lf 87421510402190) (lf 8265082710607389065360) (lf 3293523) (lf 87421510402190)) (node (lf 3288703019) (lf 121510733439131) (lf 138548666662936) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 121510733389981) (lf 105563719991326)) (node (lf 97316511015049) (lf 139101174472891) (lf 139104127639725) (lf 117660629778496)) (node (lf 50029859676187) (lf 120410282221707) (lf 139104127525053) (lf 50029859676187)) (node (lf 53330676293661) (lf 14295916693) (lf 3482023) (lf 53330676293661))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 1585320401323098192) (lf 12886237248)) (node (lf 5570453523) (lf 9298023808193998979228) (lf 1657386792527921232) (lf 136353267253326)) (node (lf 102815008776331) (lf 1504246261309063238) (lf 3408159) (lf 102815008776331)) (node (lf 1482921) (lf 118761685827734) (lf 86871082516496) (lf 1482921))) (node (node (lf 11476885643) (lf 106115288703129) (lf 958565) (lf 13825851470)) (node (lf 30238650343447) (lf 1745097) (lf 139104933028083) (lf 131956428636256)) (node (lf 121508719730837) (lf 114912858316945) (lf 3408193) (lf 121508719730837)) (node (lf 11879653513) (lf 123709622395033) (lf 11678187544) (lf 11879653513))) (node (node (lf 43432789794823) (lf 103916399648923) (lf 136904835915977) (lf 14362001462)) (node (lf 84122774184073) (lf 14027399367) (lf 8121131113) (lf 131957099724906)) (node (lf 87421510402190) (lf 102158438002440724053245970) (lf 3539291) (lf 87421510402190)) (node (lf 12684992683) (lf 120960977551514) (lf 10469425180) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 106114751766673) (lf 139103322218701) (lf 123155906297886)) (node (lf 114908697043081) (lf 139100906021037) (lf 9298240007367613317292) (lf 126456722931776)) (node (lf 50031738740763) (lf 981897982156300426) (lf 139104060407996) (lf 50031738740763)) (node (lf 53330676293649) (lf 16443482325) (lf 3342709) (lf 53330676293649))) (node (node (lf 900812294115631238) (lf 7852236853) (lf 12986944727638820388896) (lf 15033720928)) (node (lf 12013723795) (lf 1441187618913386528) (lf 132506789224625) (lf 136353804124246)) (node (lf 8043618172539944263826) (lf 13893165199) (lf 3195173) (lf 8043618172539944263826)) (node (lf 1876149) (lf 136903762043093) (lf 105562780467216) (lf 1876149))) (node (node (lf 86321394720907) (lf 136902151184553) (lf 2007269) (lf 1425509)) (node (lf 87421443301523) (lf 1876181) (lf 139104664576181) (lf 15436914790)) (node (lf 990895282651873420) (lf 123709085573265) (lf 3178821) (lf 990895282651873420)) (node (lf 15637749897) (lf 9150562459341049888920) (lf 117657945423896) (lf 15637749897))) (node (node (lf 87420906365063) (lf 103366643761306) (lf 8855486620552901755048) (lf 1876022)) (node (lf 119307280507017) (lf 14564335817) (lf 136905641238745) (lf 138554572243056)) (node (lf 53328528793629) (lf 133605361377491) (lf 3473761) (lf 53328528793629)) (node (lf 15906250925) (lf 53332555816989) (lf 119857237147676) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 139103053652125) (lf 131951999451166)) (node (lf 936828446616682632) (lf 106115557073053) (lf 1974447) (lf 138551351017536)) (node (lf 120407194837147) (lf 15906480331) (lf 3260675) (lf 120407194837147)) (node (lf 1400995) (lf 5839151175) (lf 3375485) (lf 1400995))) (node (node (lf 2885902347) (lf 12685090997) (lf 15101264080) (lf 16107044899)) (node (lf 14161436819) (lf 12953551024) (lf 134706483585203) (lf 128657491050586)) (node (lf 86322065875085) (lf 53331750412361) (lf 3326245) (lf 86322065875085)) (node (lf 1035920284480454790) (lf 123709622509721) (lf 15369109520) (lf 1035920284480454790))) (node (node (lf 95118293082253) (lf 1116998273120764072) (lf 15638257891) (lf 16107552880)) (node (lf 118207768879239) (lf 98531217821732469624815622) (lf 991319) (lf 16242221170)) (node (lf 1288047087694594062) (lf 132506252353737) (lf 3408207) (lf 1288047087694594062)) (node (lf 10994736873683535806474) (lf 1558296054712647706) (lf 126454038577176) (lf 10994736873683535806474))) (node (node (lf 96217938911371) (lf 68723839311931) (lf 15906726091) (lf 16241279030)) (node (lf 119309428007049) (lf 14564270217) (lf 136905573990584) (lf 119309428007049)) (node (lf 35736342749201) (lf 981902380739747986) (lf 3309923) (lf 35736342749201)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 128653330300956) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 139103053766869) (lf 11678236702)) (node (lf 79724190736521) (lf 106115557187765) (lf 68726792478797) (lf 15369453626)) (node (lf 972878684850651272) (lf 120410416455883) (lf 1711436585662906428) (lf 972878684850651272)) (node (lf 53328528777241) (lf 14564368595) (lf 3375473) (lf 53328528777241))) (node (node (lf 84122371432583) (lf 1466419) (lf 9298154428528259072156) (lf 442403)) (node (lf 3422740499) (lf 7084401006900703232156) (lf 1892527) (lf 126457662455886)) (node (lf 120409073885339) (lf 15906611405) (lf 3547567) (lf 120409073885339)) (node (lf 1417379) (lf 972895731106496662) (lf 3383707) (lf 1417379))) (node (node (lf 10403045515) (lf 3825655859) (lf 1053968771944571042) (lf 12483674170)) (node (lf 954862087250813074) (lf 696393) (lf 2007157) (lf 15369764960)) (node (lf 121508719730843) (lf 62128917192777) (lf 3522875) (lf 121508719730843)) (node (lf 11342766217) (lf 123709622493337) (lf 85772107743256) (lf 11342766217))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 66528037642313) (lf 12885426230)) (node (lf 963857191810515078) (lf 118211393151111) (lf 843831) (lf 133056342933606)) (node (lf 10671571094) (lf 8855378520966094717072) (lf 3359067) (lf 10671571094)) (node (lf 4094009387) (lf 120960977617098) (lf 86871887822876) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 106114751783081) (lf 139103053766813) (lf 113260301500446)) (node (lf 114908697059465) (lf 103916399665309) (lf 139104396091597) (lf 119859653066816)) (node (lf 50031738724379) (lf 120410416439435) (lf 139104597410012) (lf 50031738724379)) (node (lf 35736342700049) (lf 14832836821) (lf 3506545) (lf 35736342700049))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 1585320401323098144) (lf 13825761358)) (node (lf 10134659219) (lf 1581121) (lf 1657386792527921200) (lf 138552290541646)) (node (lf 120407194820747) (lf 1504246261309063182) (lf 3473695) (lf 120407194820747)) (node (lf 1876137) (lf 118211594469526) (lf 10939924496) (lf 1876137))) (node (node (lf 13624369291) (lf 136902151184565) (lf 1876195) (lf 14362722390)) (node (lf 47830836387863) (lf 1876169) (lf 136905641320661) (lf 136354475212896)) (node (lf 846763051944411276) (lf 123709085573321) (lf 3473729) (lf 846763051944411276)) (node (lf 15637815465) (lf 136904298930329) (lf 10200989720) (lf 15637815465))) (node (node (lf 87420906365067) (lf 102816351084699) (lf 136904835915945) (lf 14630469686)) (node (lf 101715094462613) (lf 14564270279) (lf 8121131097) (lf 136355146301546)) (node (lf 18144022470681) (lf 133605092925651) (lf 3318163) (lf 18144022470681)) (node (lf 11611234445) (lf 120410617757850) (lf 102265050841116) (lf 11611234445)))) (node (node (node (lf 4764852231) (lf 132504104607917) (lf 123709890863261) (lf 15369224222)) (node (lf 114910844559501) (lf 139100906021021) (lf 1974507) (lf 128655746220096)) (node (lf 87421711769747) (lf 1053955576194228362) (lf 3162371) (lf 87421711769747)) (node (lf 352291) (lf 14832803989) (lf 3252619) (lf 352291))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 123709823844560) (lf 15436374118)) (node (lf 14161207443) (lf 106115490054320) (lf 1085497268139327664) (lf 123159932829786)) (node (lf 8043618172539944263818) (lf 936862535504150670) (lf 3227941) (lf 8043618172539944263818)) (node (lf 1026919682631073954) (lf 119311441764505) (lf 113259361976336) (lf 1026919682631073954))) (node (node (lf 112709673787531) (lf 136902151184537) (lf 1892455) (lf 1876142)) (node (lf 118207768879251) (lf 125358554317000) (lf 139104933028021) (lf 15705350250)) (node (lf 990895282651824268) (lf 132506252353741) (lf 3293509) (lf 990895282651824268)) (node (lf 1400875) (lf 9150593986187708924056) (lf 119856968712216) (lf 1400875))) (node (node (lf 96216999387271) (lf 102816283967642) (lf 1630362445917470794) (lf 15435874358)) (node (lf 119309428007063) (lf 15638077641) (lf 136905641107641) (lf 138555109113976)) (node (lf 18144022437905) (lf 120410953375891) (lf 3490145) (lf 18144022437905)) (node (lf 12684992653) (lf 68725718605909) (lf 123155772080156) (lf 12684992653)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 9298167940976811344076) (lf 136350046027806)) (node (lf 7674638247921714299016) (lf 139101174472877) (lf 1925351) (lf 15435874371)) (node (lf 102814874558611) (lf 13758980237) (lf 3293443) (lf 102814874558611)) (node (lf 1466531) (lf 119311441748167) (lf 3391869) (lf 1466531))) (node (node (lf 9597722763) (lf 12416622741) (lf 123709823844560) (lf 16107462768)) (node (lf 7748434236364146507923) (lf 12953518256) (lf 134156727894226) (lf 131956025983066)) (node (lf 103914386186389) (lf 62128917192783) (lf 3244331) (lf 103914386186389)) (node (lf 1384489) (lf 136903762043081) (lf 126453501706256) (lf 1384489))) (node (node (lf 112710479126669) (lf 1116994424494424216) (lf 128108608643271) (lf 16241770610)) (node (lf 118208171532435) (lf 118211393167559) (lf 991287) (lf 16644874360)) (node (lf 1288047087694561294) (lf 123709085524113) (lf 3457359) (lf 1288047087694561294)) (node (lf 102816082665643) (lf 1558296054712582170) (lf 128653061865496) (lf 102816082665643))) (node (node (lf 113810124955787) (lf 68723570860085) (lf 15906726059) (lf 16643981366)) (node (lf 828746454143238280) (lf 15638012041) (lf 136904768684216) (lf 828746454143238280)) (node (lf 53328528793617) (lf 1089990970819895442) (lf 3342691) (lf 53328528793617)) (node (lf 11879702671) (lf 123709890978005) (lf 131951865233436) (lf 11879702671))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 121510733455517) (lf 10603642910)) (node (lf 97316511015053) (lf 106115557187757) (lf 68726792478765) (lf 126456320278586)) (node (lf 1269787) (lf 113813212455051) (lf 1711436585126035516) (lf 1269787)) (node (lf 35736342732817) (lf 14832804051) (lf 3408241) (lf 35736342732817))) (node (node (lf 92919001325703) (lf 32439284441139) (lf 9298167940976408625308) (lf 1335350)) (node (lf 5570224147) (lf 9298023808194401697964) (lf 1695919) (lf 128656685744206)) (node (lf 102815008776339) (lf 14832738445) (lf 3383707) (lf 102815008776339)) (node (lf 1482915) (lf 118761685926038) (lf 83572547584016) (lf 1482915))) (node (node (lf 11476787339) (lf 1515577) (lf 827491) (lf 12886327360)) (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 68727597867061) (lf 126458870415456)) (node (lf 103914386137229) (lf 62128917192721) (lf 3350935) (lf 103914386137229)) (node (lf 15637749927) (lf 136903762026649) (lf 86871619387416) (lf 15637749927))) (node (node (lf 43432789811215) (lf 1414163272302936090) (lf 108807751456828358694338600) (lf 548918)) (node (lf 1253401) (lf 1035941177416278150) (lf 712759) (lf 136354877866086)) (node (lf 10671571086) (lf 8855446076609772716176) (lf 3391835) (lf 10671571086)) (node (lf 4094042157) (lf 990912328639266970) (lf 10940022812) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 139103322218709) (lf 117658348077086)) (node (lf 114910844559503) (lf 139100906021045) (lf 132507057627309) (lf 123158187999296)) (node (lf 50029859659795) (lf 129207314768011) (lf 139104597409980) (lf 50029859659795)) (node (lf 53328528744465) (lf 16443449557) (lf 3277173) (lf 53328528744465))) (node (node (lf 110512261177481) (lf 837768498751226002) (lf 1585320401323032608) (lf 14631067738)) (node (lf 10403094675) (lf 1441187618913452080) (lf 1657386792527724592) (lf 15369683030)) (node (lf 120409073901723) (lf 1504246261309030414) (lf 3522847) (lf 120409073901723)) (node (lf 1482925) (lf 1777753) (lf 11678122000) (lf 1482925))) (node (node (lf 13624500363) (lf 136901614280857) (lf 1908965) (lf 14631157850)) (node (lf 47832447000599) (lf 1745101) (lf 136905641320629) (lf 138553498501216)) (node (lf 990878240020267148) (lf 114912858284177) (lf 3506497) (lf 990878240020267148)) (node (lf 12416524425) (lf 136903761928345) (lf 105563317338136) (lf 12416524425))) (node (node (lf 96216999387275) (lf 103366643826858) (lf 136905372803273) (lf 15033172022)) (node (lf 119307280507029) (lf 15638012103) (lf 8121131065) (lf 138554169589866)) (node (lf 18144022470673) (lf 118211795902611) (lf 3375457) (lf 18144022470673)) (node (lf 12685025453) (lf 1810525) (lf 105563585773596) (lf 12685025453)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 139103322218653) (lf 126454441230366)) (node (lf 114910844559497) (lf 106115557138589) (lf 1974503) (lf 131954281152576)) (node (lf 87421711769739) (lf 14027432139) (lf 3187075) (lf 87421711769739)) (node (lf 811043) (lf 9003002018649834406036) (lf 3187075) (lf 811043))) (node (node (lf 1138699) (lf 12685058227) (lf 15101296856) (lf 15704342563)) (node (lf 12013756563) (lf 106115490054320) (lf 1990771) (lf 15369715802)) (node (lf 8043618171440365453450) (lf 1712209) (lf 3260709) (lf 8043618171440365453450)) (node (lf 96218610196615) (lf 123709622509769) (lf 119856431841296) (lf 96218610196615))) (node (node (lf 95118293049483) (lf 136901614182553) (lf 7047274567) (lf 15436464230)) (node (lf 87421443301511) (lf 1630279) (lf 9298276040562678857908) (lf 16107044965)) (node (lf 1302559) (lf 123709085556881) (lf 3211591) (lf 1302559)) (node (lf 58827831877675) (lf 1794139) (lf 123155503644696) (lf 58827831877675))) (node (node (lf 96217938927759) (lf 1548349) (lf 1630362445917274154) (lf 15704342582)) (node (lf 101715094446217) (lf 14027399305) (lf 136905574121688) (lf 101715094446217)) (node (lf 35736342749209) (lf 133605092909203) (lf 3514795) (lf 35736342749209)) (node (lf 15906349229) (lf 68725718605901) (lf 15369207836) (lf 15906349229)))) (node (node (node (lf 11208417415) (lf 132504104607889) (lf 8265136760400524181660) (lf 138549069316126)) (node (lf 936845489248256140) (lf 139101174472861) (lf 1925327) (lf 119860592590926)) (node (lf 120407060603027) (lf 14832771277) (lf 3326211) (lf 120407060603027)) (node (lf 1859747) (lf 119311441748119) (lf 3416479) (lf 1859747))) (node (node (lf 10403029131) (lf 16443187381) (lf 1859683) (lf 16644333688)) (node (lf 86321931657363) (lf 581699) (lf 134156727894194) (lf 136354072559706)) (node (lf 121506572230805) (lf 53331750412305) (lf 3309867) (lf 121506572230805)) (node (lf 3825606697) (lf 119311441666201) (lf 131951059927056) (lf 3825606697))) (node (node (lf 112711552966797) (lf 1531963) (lf 15504007367) (lf 16644423800)) (node (lf 118208171532423) (lf 127008023060679) (lf 942183) (lf 16913309820)) (node (lf 1288046537603203086) (lf 132505178546321) (lf 3162451) (lf 1288046537603203086)) (node (lf 102816082649227) (lf 1558295504352788506) (lf 131951596797976) (lf 102816082649227))) (node (node (lf 96217938911367) (lf 68723570860061) (lf 1062978719843958954) (lf 16912449590)) (node (lf 972861642219094152) (lf 8560262142083443769480) (lf 2072701) (lf 972861642219094152)) (node (lf 53330676293663) (lf 5973385299) (lf 3211625) (lf 53330676293663)) (node (lf 792729753094504590) (lf 123709890977997) (lf 136349911810076) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 106114751783085) (lf 139103053766861) (lf 102265185058846)) (node (lf 114908697059469) (lf 106115557187741) (lf 139104127639757) (lf 113262583201856)) (node (lf 32437673631771) (lf 129207314784459) (lf 139104664395965) (lf 32437673631771)) (node (lf 53328528777233) (lf 16443416787) (lf 3457393) (lf 53328528777233))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 1843297) (lf 12483584058)) (node (lf 5570256915) (lf 9298010295745849426076) (lf 1080992568866095278) (lf 131955220676686)) (node (lf 120407194820755) (lf 1695823) (lf 3359007) (lf 120407194820755)) (node (lf 1417385) (lf 972895731106496662) (lf 85771570872336) (lf 1417385))) (node (node (lf 13624270987) (lf 35737953558553) (lf 860261) (lf 1425475)) (node (lf 1237015) (lf 1679561) (lf 112434528969722038816768052) (lf 128657893703776)) (node (lf 121506572181645) (lf 123709085573325) (lf 3375425) (lf 121506572181645)) (node (lf 12416589993) (lf 136904298930377) (lf 10939990040) (lf 12416589993))) (node (node (lf 43432789794827) (lf 103916399648939) (lf 136905372803303) (lf 13825065014)) (node (lf 48932092846103) (lf 1035945575462789254) (lf 2039929) (lf 138553901154406)) (node (lf 10671538318) (lf 1728595) (lf 3473755) (lf 10671538318)) (node (lf 11879686315) (lf 120960977617050) (lf 11678220316) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 106114751783057) (lf 123709890928797) (lf 119857371365406)) (node (lf 97316510998665) (lf 103916399599773) (lf 8855504637150434525356) (lf 15369502784)) (node (lf 50029859659787) (lf 1053962173398221003) (lf 139104597278908) (lf 50029859659787)) (node (lf 53330676293657) (lf 14564368533) (lf 3309941) (lf 53330676293657))) (node (node (lf 110512261243017) (lf 7852204085) (lf 1585320401054597152) (lf 15033172003)) (node (lf 10403111059) (lf 1441187618913452064) (lf 1657386792259289136) (lf 126458199326806)) (node (lf 120409073868939) (lf 14027448519) (lf 3178789) (lf 120409073868939)) (node (lf 1876141) (lf 123709622509781) (lf 9664118800) (lf 1876141))) (node (node (lf 7453250302387237781643) (lf 106115288604825) (lf 1941733) (lf 15033811040)) (node (lf 47832447049751) (lf 1876173) (lf 139104664576213) (lf 15435874405)) (node (lf 990895282651873428) (lf 132506252353743) (lf 3522881) (lf 990895282651873428)) (node (lf 15637881001) (lf 9150593986187843240136) (lf 113259898847256) (lf 15637881001))) (node (node (lf 113809185431691) (lf 103366643826842) (lf 136904835670185) (lf 827446)) (node (lf 101715094462601) (lf 13490512009) (lf 8120901689) (lf 136355548954736)) (node (lf 35736342749213) (lf 133605361361107) (lf 3408225) (lf 35736342749213)) (node (lf 11879686285) (lf 68725987057755) (lf 113260167282716) (lf 11879686285)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 139103053717661) (lf 128653464518686)) (node (lf 792713258540826760) (lf 139101174472885) (lf 1974479) (lf 136352327729216)) (node (lf 102815008792731) (lf 14832738507) (lf 3195139) (lf 102815008792731)) (node (lf 1368227) (lf 1761367) (lf 3219847) (lf 1368227))) (node (node (lf 1812062219) (lf 16443154611) (lf 15101296848) (lf 15704809578)) (node (lf 14161240211) (lf 12953551032) (lf 134706483716307) (lf 126458467762266)) (node (lf 8043618172539877081226) (lf 53331750412365) (lf 3309861) (lf 8043618172539877081226)) (node (lf 783718705347707014) (lf 136904298930391) (lf 123154966773776) (lf 783718705347707014))) (node (node (lf 112710479093899) (lf 864792845361676440) (lf 6913024071) (lf 15704899690)) (node (lf 118208171548823) (lf 56630687948871) (lf 991335) (lf 16108003440)) (node (lf 1288047087694594070) (lf 132505178579089) (lf 3359055) (lf 1288047087694594070)) (node (lf 10994520700901422022666) (lf 1558296054712647754) (lf 15369175064) (lf 10994520700901422022666))) (node (node (lf 113810124972175) (lf 35738222026781) (lf 15906726115) (lf 16107044918)) (node (lf 119309428007061) (lf 15638143177) (lf 136905574121656) (lf 119309428007061)) (node (lf 53328528793625) (lf 133605361344659) (lf 3539297) (lf 53328528793625)) (node (lf 15906218125) (lf 68725718605853) (lf 126454307012636) (lf 15906218125)))) (node (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 9298167940976811344028) (lf 1425443)) (node (lf 936845489248256136) (lf 139100905971869) (lf 1925295) (lf 123159127523406)) (node (lf 102814874558603) (lf 15906513101) (lf 3350935) (lf 102814874558603)) (node (lf 10773348927599370633250) (lf 119311441649815) (lf 3506557) (lf 10773348927599370633250))) (node (node (lf 11476770955) (lf 12685058197) (lf 106994141352965631956762658) (lf 16912769148)) (node (lf 99516339658901) (lf 680003) (lf 134156727763122) (lf 138553095848026)) (node (lf 103914386186381) (lf 62127843434513) (lf 3359035) (lf 103914386186381)) (node (lf 7046832169) (lf 136903762043033) (lf 136349106503696) (lf 7046832169))) (node (node (lf 918828891648401546) (lf 33539064422427) (lf 1044962122311188646) (lf 16912859260)) (node (lf 711652314142883974) (lf 118210990497927) (lf 942135) (lf 128658296356966)) (node (lf 87421510402190) (lf 132506252353681) (lf 3277139) (lf 87421510402190)) (node (lf 6862972516324592599178) (lf 121510733439179) (lf 136349643374616) (lf 6862972516324592599178))) (node (node (lf 113810124955783) (lf 68723839311925) (lf 1941613) (lf 105565599039546)) (node (lf 972878684850667668) (lf 1663051) (lf 1711436585663037532) (lf 972878684850667668)) (node (lf 18143888220177) (lf 7852433491) (lf 3359083) (lf 18143888220177)) (node (lf 1450033) (lf 139103322218715) (lf 138548935098396) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xca237ac3710741 0xbc416946f78676 0x149e2d185268df3 0x153a37dc11102ad) (w 0xef4169454f8a46 0x1bfe293856c8dfb 0x1be229fc5a30a7d 0xd341694701862a)) (q (w 0x148c29643498692 0xd140c6842e869b 0x1c0e06c83a88a5b 0x5f4382c11102b1) (w 0x197426c864a8e0f 0x1364272867a8e13 0x1ac426d86688e17 0x136c33946b18e16))) (q (q (w 0x138c372470d89ae 0x16da372c70d0cf6 0x3a387c17d02f2 0x1402388c19b0456) (w 0xea213dc4c504f6 0x8b2262c2e905e2 0xe0c38047138466 0xfa41f38435086e)) (q (w 0x1c5e26484be8e2b 0x15ba38cc3c90871 0x59a38dc59b0b3a 0x35c0b1471d81ae) (w 0x58c06b86688e3f 0xee406b80fc8e43 0x189403c800e8e47 0x14942cc47258c82)))) (q (q (q (w 0x1ca62ba85728e4f 0x1cb6216872b8a9a 0x10e22adc5890ab5 0x1bfc216458986b2) (w 0x166c2ce85488e5f 0x474090800e8e63 0x1cd62d185628e67 0xa740a947378ada)) (q (w 0x15062ce85408e73 0x1662316c62d001d 0x18fc007473b8e6a 0x18a6314800e8e7b) (w 0x3a318c631001d 0x7b415346278c4e 0xb4a153c2b70576 0xae239fc411081a))) (q (q (w 0xa6c288874183e2 0x1bf61d986fc8e87 0x4c609980090261 0x98a099c34705a5) (w 0x136c33347458446 0x139433147478d52 0x139430646898d12 0x189400747498c0a)) (q (w 0x1d2e10382b88c4b 0x101c169474d8536 0x166e2ce859a8e9f 0x5923a8c3bf09f1) (w 0x1144286475380f6 0x18fc0d94755889e 0xf2c358463f8dba 0x136c30d46dd8772))))) (q (q (q (q (w 0x147c29c47578c0a 0x1e40b2451f833e 0x1d6606881628a73 0x12f23adc4c909f1) (w 0xac23aec44b08a2 0x494316475f8e56 0x1a5a3b0c12d0252 0x1b2a3b1c66309b6)) (q (w 0x12f23b2c66d09b6 0x1c9c2ab47678992 0x1da609381628e4f 0x15b42abc5a30aad) (w 0x1db62ce85648ed7 0x14aa3b7c4c909e9 0x1dce19687718ab6 0x3123bac2130571))) (q (q (w 0x1dde11f83930292 0xc2c1f147798156 0x1df6310800e8ef7 0x2b41c9813d0189) (w 0x18ae315800e8eff 0x1e0622584510975 0x1e0e226845109ed 0x12423c2c5210b0d)) (q (w 0x15fa248c44f063e 0x6b412d45a38b46 0x6b412c4787834e 0xc5c18941a7834e) (w 0xaba3c4c3e707d6 0x73c17e47318e62 0x37406d800e85fb 0x1d8403885b48f17)))) (q (q (q (w 0xbe4018478d825a 0x145428980008f1f 0x14562bf84748a27 0x14522bfc59b0b09) (w 0x49c31845158a4a 0x1e4e09683e68f23 0x1662291c5230a85 0x1fc0b345438a7e)) (q (w 0x161c290854a8f2b 0x12402281648a43 0x100e201874e8a97 0x9c22c3c0b302c5) (w 0x16542ae474f87c2 0x49c39e45518aa2 0xd3e1a784328abb 0x14122cac2f90141))) (q (q (w 0xbac17247978902 0xfaa3ccc3ab074a 0x1204256479b86e2 0x1e7e1fe82d28f3b) (w 0x8600e80210755 0xb4a3d0c38b05a5 0xed416947a3871a 0xb8c1d547a5875e)) (q (w 0x1ea61e382d28f4f 0x1e7a3d5c38505a5 0x130c27a47ad87f6 0x95a3d8c4610f5f) (w 0x73c23847b38466 0x13ea3dac4f509f2 0x1ee60e387b78396 0x1df2099c34b0265)))))) (q (q (q (q (q (w 0x7d43a047bb824e 0x171c00744918922 0x10e419783a08b8f 0xaec11c82b8865f) (w 0x14942cc85048e83 0x8b411a82b68a4b 0x127c22147bd8e26 0x90426a47bf8946)) (q (w 0xa640a545078a0e 0xe1421a405580aa 0x68400747c1874a 0xadc0e3825a8343) (w 0xd6416947c38572 0x1f16035816486b3 0x10d23e3c29902a5 0xf443e4c439063a))) (q (q (w 0x10d21e8c2c7059a 0x110a3e5c43705e2 0xb416944438896 0x1d7c215402d8356) (w 0x107c16684208ebf 0x10862ba858a883f 0x1c0a2bac3710749 0xe4425d458b8dfa)) (q (w 0x1f361b783e70e07 0x11be23783bb09e9 0x73e27a81cf09f1 0x1f3e1d582eb0749) (w 0x1f461f5831707cd 0x10da2cec59d0a51 0x110425d47d386aa 0xf8c02583128883)))) (q (q (q (w 0x14942b1431387ce 0x1dac214452587ae 0x15922b1c33b0656 0xf0c16945658b3a) (w 0xf043d4459d8792 0xd661a983588f53 0x1f56180810907b5 0xca3ebc6ff085d)) (q (w 0x1f66050809d002a 0xf6a170c2e10755 0x1cdc21547db87de 0x108621085728fbb) (w 0xca22b9c11902c9 0x1f7e217876b8ed6 0x55a3f0c4e30ca9 0x1f8432047d78fae))) (q (q (w 0x1f8e27186408fc3 0x19523f2c051009d 0x19623f3c65d09ae 0xa7415b47e98676) (w 0x1fb6270864a8fd7 0x19723f7c1770b91 0x10aa3f8c4cb09ae 0xb941d347f38ade)) (q (w 0x1fd626d8640874f 0x9f413185430a09 0x2d4007812f0c86 0x1ccc2f381050446) (w 0x1bfc0ab45438c42 0xe8400f83a48c87 0x12a421084288dff 0x1bfc17283a08e67))))) (q (q (q (q (w 0x1fe61db87b48fef 0x10b23fdc3b70865 0xdac3f647fd8e6e 0x139432047ff85a6) (w 0x12a42bf84fe9003 0x20162b684289007 0x13d2403c49b0fc1 0x1324285480988ce)) (q (w 0x1fbe3f786029017 0x1884007878b01a6 0x1e2e01180988c43 0xf6a0e2c1c508e1) (w 0x154c162480d8222 0x130411b84d48aa7 0xedc3fb480f8976 0xb162a882c49023))) (q (q (w 0xe522a8c12f07d5 0x103428543958182 0xfbc285865e9027 0xe2c21c481587da) (w 0x1940ac4817886e 0x1943b981589033 0x110e0ce84428ee7 0x77a0dbc197036d)) (q (w 0x65c0dc41df8332 0x6e60cd822c832f 0x123a116c45109a9 0x1134238448f889e) (w 0x13560cd871288e3 0x141a389c19d0f7d 0x64c0ec45078722 0xaf615e82d883b3)))) (q (q (q (w 0x131a16cc44708c9 0xafc1b444478892 0x75e0c981d686d3 0x1ef20cac195087d) (w 0x146c000443f8336 0x131e28e800088cb 0x228bc5170001 0x14bc0cf40018a32)) (q (w 0x146e298819e8a33 0x67a28ec533033d 0x14dc0cf452f8a6a 0x145e2cb8516833f) (w 0x147228dc5970a35 0x1604000451d8b26 0x14be2c0852e8003 0x1192298c56b0ac1))) (q (q (w 0x15ac2a944658ad6 0x131e2a284c68a67 0x3a0d2c1a5001d 0x664007419d833a) (w 0x66e0cd800e8333 0x3a0d1c1a3001d 0x18cc00745358c02 0x151631d800e8a6f)) (q (w 0x3a2a9c5e5001d 0x18dc00745618c7a 0x3e2d5800e8ad7 0x6ca003c0070365) (w 0x340d9400b8016 0x11141608194801b 0x6ce2258712832b 0x1ffa160c4510a0d))))))) (q (q (q (q (q (q (w 0x1562222c6550ca6 0x110c25d45078eda 0xb4c32a87f1100e 0x66a222c4450ca6) (w 0x1fb22acc00b000e 0x1f242224581876e 0x111632a87e70b02 0x56212fc25f08e9)) (q (w 0xe1438145818aca 0x12f41c384c08b27 0x165e3b88158870f 0x13d22d5c10502c9) (w 0xe5c38485e588b2 0x18ce24a86588c03 0x1176325845d0741 0xe442c986018c02))) (q (q (w 0x1c2231bc38b070a 0x194c30083af0f52 0x197426c845c8c03 0xb4c300838d0996) (w 0x10d222ec4450ca6 0x117425d8637071a 0x111632982d3088a 0x204c28781f5091d)) (q (w 0x1806400864a88bb 0x194c169844506d6 0x141439d83da888b 0x18de13e83f70216) (w 0x53231dc4cb1011 0x18f608a81650076 0x11ca381c2990571 0x111221ec5a3087a)))) (q (q (q (w 0x2cc1bc44458f92 0x1c4e05c83788e13 0x544055823f0185 0x15ea3dec163029a) (w 0x1f4a263c195098e 0x1fd432e457b8826 0x111430083b70f7f 0x34003877c888b)) (q (w 0xd9c25f47e78016 0xcaa3f8c2230fdb 0x165e032833f0b2e 0x1fec1b8831507c5) (w 0xf0431d47f587fa 0x7fc13a82b88c77 0x200616a83288fff 0xca2404c73b07b1))) (q (q (w 0x120418084ff0e4e 0x120418085248e4f 0x202640485028a4b 0x1cd41ec48138216) (w 0x2076149850e9037 0x59a400c8010741 0x12c3be481f80e2 0x1bfc1f183e7015e)) (q (w 0x4ac3dd477d874a 0x208624084a88f77 0xe92411c2ff07c5 0x130c401482586ce) (w 0x54405680c2904f 0x6c1d5482982a6 0x1f9e32987e69057 0x1952162c2c506d1))))) (q (q (q (q (w 0xc041eb482d892a 0x4c15e482f86ce 0x20c63948428857b 0xb4a419c0d70749) (w 0xaba41ac4170832 0x120427f4837831e 0xb541b383a09073 0xae237bc6f707ae)) (q (w 0x2cc1bd483b853a 0xae2059c3a90742 0x16b42f3829d043a 0x63c0c681830c8a) (w 0x20f606b83a8843b 0x6541b485310af1 0x1f6c1eb8473014e 0x13fc2cc87350b46))) (q (q (w 0xcac15e8328832b 0x4c05384c6857b 0xf6c1eb8473006e 0x168c19484c78656) (w 0x10a42b685570e6a 0xb0c15e45318602 0x145c2af855506d2 0xdc00980a70002)) (q (w 0xca419583db07ae 0x10a42b685570e6a 0x133c1b584ba8003 0xde14a800a8027) (w 0x1fba15ec31b0131 0x145e31080dd01b2 0xe822aac3710ef9 0x1c6c215457985ba)))) (q (q (q (w 0xabc395842a8c43 0x1fbe090879a8efb 0x8b241fc28904e1 0x9a428848418482) (w 0x210e39781568a23 0x10da422c11f04e1 0x1de4081484786b2 0x10d23bcc2b70202)) (q (w 0x1952424c847075e 0x2ac062484b8936 0xcaa055c1010206 0x147c2c847718ee2) (w 0x102420282d28a3f 0x213626184f68b23 0x76628e853b03b1 0x9f4216871b0a09))) (q (q (w 0x137c320451d87f2 0xcec319453b8cb6 0xeec1d882d28cb7 0xf341e282d2909f) (w 0xf3612982ba878b 0x1be61c5831d0df1 0x200617f83df1001 0x13ea428c253056d)) (q (w 0x9e4157485384a6 0x215e13c82b090ab 0xb541cd88230fbd 0x7040db439b875a) (w 0x6de1d4845f003a 0x1e1427f87b10951 0x1ec62b7859b0ae2 0xa7e14f82a10fcd)))))) (q (q (q (q (q (w 0x10d2150c7350ded 0x9e43af46f78e7e 0x179c14f850e8ebf 0xf6a411c3ed07e2) (w 0x138442548598e6e 0xbb41d0484b8c96 0x1cc6398850290b7 0x1fa21bbc3770981)) (q (w 0x191c32a800108ce 0x120439947e98c3e 0x196c00047338676 0x12d430f86470caa) (w 0x85425940018a76 0x1f8c000448d891a 0xc041d683ef072e 0x1204298485d8cae))) (q (q (w 0xeb431983ef0676 0x191c30f84b50cae 0x192c27086550a76 0x193c403865f10ba) (w 0x1fa423588228a63 0x8743f946338caa 0xeb41eb84a70eda 0x122c253421d86ce)) (q (w 0x110c25d821d102a 0x195c180832708a6 0xabc395842e843b 0xa7419d8645031e) (w 0x143c2f3865904ea 0x9141f683f1092a 0x195431984f70002 0x213c1df85c9043a)))) (q (q (q (w 0xc0425a8653072e 0x1efc26483ad0cae 0x193c29886010a76 0x155c1504001900e) (w 0x12042548583043b 0xa861f783010676 0x122e32c84670fc1 0x118432b87bf0542)) (q (w 0x1cd41be83d68a63 0x11542148599032a 0xa8439387b109fe 0xfbc180833b0902) (w 0x20b432c4195872e 0x14c427a84c3032a 0x14ec25a86570cbe 0x65630087e30f7e))) (q (q (w 0x191210ec21d0ad9 0x1f9c2f3829b0312 0x164a14fc239053e 0x12a41698583087a) (w 0x143c286847f0646 0x11a410e842d053e 0xcec32084e30caa 0x73c27c83010ca6)) (q (w 0x14ec26484f508c2 0x13d432b848b0f7e 0x1efc29d81950992 0x13240e788230c02) (w 0x1efc29d8001032a 0xb62000c8070c9e 0x15f422984470586 0x14bc28d84430b1a))))) (q (q (q (q (w 0x130c11881e50976 0x12b427f8505037e 0x15c42b787850b36 0xcec24087330852) (w 0x12542214195896a 0xc641f141bf8976 0x12343f341e58646 0xcf425985ad0436)) (q (w 0x12543f0421d866a 0x19440ca829f8cb2 0xeb432b84e70c3e 0x65629d83710f7e) (w 0x197c150c4071015 0xdc442781e5032a 0x180429d87bf0ca6 0x432688070c9e))) (q (q (w 0x31c19d87d6832b 0x116c23383ab0cb2 0xeb427884bb0886 0xb0e1df85c902ee) (w 0xe6c3eb80c70755 0xb661f38105075a 0x19640df84cd0439 0x5dc16182d90676)) (q (w 0x172408281190c06 0x213c1df83e703ca 0x179c300865306e2 0x19340ca83ed07f2) (w 0x193c3df853b0002 0x213a0dfc65f100e 0x180410ec37103ca 0x6541f681bf1016)))) (q (q (q (w 0x432687bf0ca6 0x120441341958a76 0x119c22d86590976 0x118417687f70cb6) (w 0xfb432f8657064e 0x5c430141bf8742 0x1e6c09087bb0bce 0x145c2cc85571002)) (q (w 0x1ec4261842d09fe 0x1bfc2aa83ed09ea 0x120419d8371074a 0xdc40df829f0cbe) (w 0x14ec30086570aaa 0x216c20141bf8f7e 0x1804329855506e2 0x6540df84c909ea))) (q (q (w 0x14ec40380010c9a 0x2082000c64f0f7e 0x87415041958676 0xa4c20e41bf909e) (w 0x876264880b0a1a 0xa7e25d87130979 0xf1c150c2f30871 0x1efc29d8001088a)) (q (w 0xb6617484388587 0x155c39a85a3098d 0x200c27f84550b32 0x195c24083010e4e) (w 0x12d430f8647100e 0xb0c27a84c30cbe 0x429d8445078e 0x1bd218cc64d0f7e)))))))) (q (q (q (q (q (q (q (w 0x212c22283c705b2 0x110c2a184c085b3 0x200437f82dd07d6 0xc9e1b885550dea) (w 0x18021cdc35b0871 0x13fc2cc8557064e 0x197c16c86570902 0xf1c16184f50986)) (q (w 0xc643df853b088a 0xcd421c42c38002 0x422283c70586 0x1962161c7bf0a76) (w 0x11141e382c30b12 0xb0e3df80010a76 0xfb43df83c70869 0xb0c29d8001088a))) (q (q (w 0x132415084f48587 0x422283c70586 0x11c2000c7bf0a76 0x122428641cb8396) (w 0xb0e17984f48543 0x1f8216cc2c90839 0x600086490942 0xc66299858f088d)) (q (w 0x111a193c3170f41 0xe0418c43eb8a3e 0x132c25d42318462 0x13fa201c36b0633) (w 0xe92118c5050462 0xb341e7443d86ea 0x8d40dc4447858e 0x122e115827288a7)))) (q (q (q (w 0x12f2246c3170f55 0x108421744b38446 0x22401844c78952 0x145e1ba81b889e3) (w 0x9ba28dc6fd1079 0xf7c1d0451f8e22 0xdc416d83a08a63 0x150e26984f88a77)) (q (w 0x10e421b83c70e7d 0x15f6268850e8aab 0x14322c6c3470f51 0x42c1ec41f183e2) (w 0x5bc0b286048b1f 0x179e03a86408b5b 0xfc433e82930bd1 0xfbc3af460187de))) (q (q (w 0x187e2f381648c07 0x215a319c1130c49 0x18ca322c3ef0e5a 0x14843ce4633822a) (w 0xabc11785028c93 0x103c169422f84fe 0x2c312427f8826 0x9c2326c671001a)) (q (w 0x1c326464f8246 0xe341c184ba8c9b 0x44442c84288ca3 0x195e1c183788cab) (w 0x1c2232cc38b0f3d 0x1cdc1eb465b8706 0x1892389c42b0e13 0x1932393c129024a))))) (q (q (q (q (w 0xd4421b464d8ce2 0x1cb612782ba8e57 0x92415b4733842e 0x1c0a3cfc2950ebf) (w 0x83c32047ab8422 0x1efe14a82b68f77 0x1f5e14c82950c99 0x2840e882fb0fb1)) (q (w 0x1894388837683a3 0x8a426684bc85f7 0xa14141864c8453 0x53c0f9805e86ef) (w 0x93c326405f829a 0x4240ac47e18492 0x1f9e0c385e28fc7 0x6e23f4c0b10335))) (q (q (w 0x200626084bb046e 0x13023b4c0db0ed1 0x8dc260480386e2 0x130211bc3710976) (w 0x201e1b882370372 0x215a0cfc201033d 0x1e42100c2050c92 0x36c0b146498256)) (q (w 0x174406d85c68f23 0x208e0958164902b 0x10c2413c2dd05a5 0x1072210c79d0842) (w 0x10c6287850d0646 0x1b6a416c4bd04d2 0x1284368483d8f06 0xbdc17683a89097)))) (q (q (q (w 0xc00480e090b3 0x2176207813290b7 0x2b40b1485f8872 0x218e193843690c3) (w 0x6e2173c2eb05cd 0xc5c11a847d04ce 0x2196243850b0a1a 0x14341ef826708f9)) (q (w 0x14243a743df8a16 0x143c13483e88a13 0xf7c23c847b0a12 0xbdc14f84f709aa) (w 0x2e443282d3109e 0x194426484bd0976 0x8741dc825688f3 0x14341ef8289053e))) (q (q (w 0x6ac227883d0372 0x139c32884790362 0x12f425d80b910ca 0xa44286429f8992) (w 0x8cc22685590912 0x13e40e784f509aa 0x12f425d80b9053e 0x138c351429f8992)) (q (w 0xcfc25743df8cce 0x11ee19d84c688f3 0x122633b84e30dc1 0x12be34884e30cc5) (w 0x16c2263c49f0001 0x1426346860902f6 0x183c0b1878d02cd 0x142e2e9852d02ee)))))) (q (q (q (q (q (w 0x1874296c11702c5 0xfc42f085ff02ee 0x10a4217850b07de 0xfe4215450b8676) (w 0x75c232853c87f3 0x82c103800683af 0x82c103855888cb 0x2c00386268a7b)) (q (w 0x1f40b3474f8d06 0x49c3ac478d81aa 0x7f42518196907b 0x1d3e006874e90cb) (w 0x14d2433c1dd0331 0x3430980070016 0x1f431448698c26 0xe141bc486b80f2))) (q (q (w 0x9e01380fc90db 0x7060e381c103f9 0x21be19e83450d4d 0x67a438c1b30979) (w 0xc04194419f8a66 0xcae180832a8653 0x54a299c1130f21 0x21ce20984370642)) (q (w 0x1e4243ac3750f31 0x1e40074791824a 0x5a243bc07d00ea 0x1a0b4c0dd00fa) (w 0x108a43cc24b04a2 0x143243dc4350f92 0xa0c15b487d8992 0x123e191848e8507)))) (q (q (q (w 0x1fb243fc1c901f5 0x161c3c447ed8986 0xb2421145878012 0x220e3e58881858e) (w 0x143a442c2510575 0x7f2247c50d091e 0x6d610681b500e6 0x221e1aa835b05a5)) (q (w 0x13dc27c82f70389 0xfa609083e8838b 0x3f2444c33b0859 0xa34286488b8056) (w 0xd64219428d89a6 0x223e2718604911b 0xf6a448c25109ed 0xd7416943db8602))) (q (q (w 0x224e09183e686bb 0xdec059800505c9 0xdee1f7860e8167 0xf9244ac46905a5) (w 0x1fda44bc3fd0612 0x162244cc3a105da 0x21a22c4c2c70b3a 0x15aa434c2510496)) (q (w 0x1b4c43c800b001a 0x13ea44dc2510496 0x184244ec3a105da 0x1c3e38785a90322) (w 0x227e10c82130c99 0x228633b833b0ccd 0x228e10882170c99 0x10e238ac4010e29))))) (q (q (q (q (w 0x221c11048a58f4a 0x2fc081422186b2 0x19661da8658914f 0x22a606880d50c49) (w 0x142232dc39d0cb5 0x342ac45098e1e 0x1c3e06a881e8ab3 0x203a44ec3bb1139)) (q (w 0xafc162480f8f02 0x75e0c981d6858b 0x161a0e2c7830389 0x5c42ff4587824e) (w 0x1a0c3a748ab8d9a 0xe1c11684bc8d07 0x1d3e00c882a870f 0x18da415c7290855))) (q (q (w 0x166c3cb46378602 0xd9c26048ad8ade 0x22c60c185ec915f 0x1e4459c11502c9) (w 0x22de12084f6916b 0x22e62db833f0d3d 0x158245dc07502cd 0x1b6c003800b001a)) (q (w 0x1dc618087708ac3 0x1e9245ec73b0a05 0x340ce48bf8826 0x230622580070016) (w 0x230e128820b0569 0x12ea462c4a30885 0xdc437f48c786e2 0x22b645688889193)))) (q (q (q (w 0x1e722a8c30d0aa1 0x1e822bfc7970afe 0xbae1d283ab05d6 0x232e17982f109f5) (w 0x1fb61ec87ed0a05 0x1de2466c49b0c2d 0x233e15d84350392 0x13dc448824b1181)) (q (w 0x124026879a9123 0xe5c06e8814809b 0x2c00685c6902b 0x23462eb80070bae) (w 0x234e00680070331 0x3400580070c55 0x41c2f848d58d42 0x2136230884c820f))) (q (q (w 0x13da46bc4990001 0xc0435944f78992 0x44408348d98d3e 0x236e144826c820f) (w 0x1b8a46ec2890a19 0x3242e846e389c6 0x1c31840c9819e 0x1692067c00b001a)) (q (w 0x178a46fc1870306 0x19a2470c10b0222 0x32606485cb0196 0x32e33a832b0ccd) (w 0x238e0b981770b6d 0x33a472c00b001d 0x1c29b40cf8d86 0x239e368800b001a))))))) (q (q (q (q (q (q (w 0xdc43e882eb07cd 0xbb417b86f491d3 0xba417886f485db 0x66c185889891d7) (w 0x1bd425f845b0162 0xc9c1c885931192 0x23a43cd82ed05a6 0xc2e1b883e70fa2)) (q (w 0xaba193c01902c5 0x37a476c24702ea 0x9360048003049a 0x22e17a808b0061) (w 0x23be228844d09e9 0xae210fc1c7043d 0x84415c48f1841e 0xb5e16b832c91e7))) (q (q (w 0x12ca196c54f106d 0x1440a544b38986 0x1d66089875891eb 0x59247bc0c702ad) (w 0xfbc21648f980ea 0x1f1608a87c491f7 0x1cc42cf84ef1055 0x13ac3be44ef8a06)) (q (w 0x13e2275c4ef09da 0x138c35744ed8796 0x138c25186ae89df 0xd4421c46af8cd2) (w 0x10d420788868e63 0x1674415c4390efb 0x13bc33448fd8af6 0x11e6102847889df)))) (q (q (q (w 0x19a61b384c31011 0x1fb62cd876d0fd9 0x2026266824b09f1 0x1efa47dc34511f5) (w 0x221c21c48ff8496 0xd1e1a3859c9203 0x210a070c07d01c1 0x52a481c11107de)) (q (w 0x167421a490583de 0x1f562b287d4920f 0x10d2484c3f10b1d 0x221a485c8470782) (w 0x243621a84370786 0xada487c4c90a1d 0x1ea421c49118496 0x103c20981331227))) (q (q (w 0x10e420987a8922b 0x1abc3254917886e 0x1abe05c81b88c97 0x183248cc35f086d) (w 0x94c276460d8192 0xfbc08887ec89db 0x203248dc1110e8a 0x2134280491d8602)) (q (w 0xd5e1ab835c8a03 0x1d6c27b82f70395 0x243c17b88348397 0x1df217bc75b09ee) (w 0xd762bd89170f52 0x2112426c35b0e7d 0x76c000484583ba 0x247e1f7850283b7))))) (q (q (q (q (w 0x2490c4e10ce5 0xcec2de49238946 0x24822dec86f0b66 0x3342e2486f89ca) (w 0x234a066c3970192 0x86c2ac48d38016 0x1e0436c4215842a 0x17041f785b48437)) (q (w 0xdee1bd861c8db3 0x24862fd81090d75 0x17f23eac7d50fc5 0x23922fec5e909b6) (w 0x4da472c007001a 0x1982492c003000a 0x16c0a649278222 0x1014060814c9253))) (q (q (w 0x24ae05f80fa880b 0x17e2496c0510131 0x6442d3492f8602 0xe4c07e49318312) (w 0x1c40af49338716 0x1204353415f81aa 0x1be40a649358d4a 0x24e60608102926f)) (q (w 0x154a277c86f09dd 0x21be0058007001a 0x24ee30d84d70c29 0x2c003800d0a89) (w 0x24fe0c485ee927b 0x250615281f30299 0x12ec25e80b909a9 0x25160b885ec9287)))) (q (q (q (w 0x13fa4a3c3f10bd9 0x79c46949498e76 0x137c26e867283cf 0x252c37186789297) (w 0xc0408485968cf3 0xa6c14b88c08213 0x1f8426d85608b2f 0x1f8a2b0c249049e)) (q (w 0x19aa371c3f10e5e 0x169a35ec6bd09b6 0x123a3f1c17102f6 0x18724a5c1ad052e) (w 0x136c37948ab9156 0x1f9c2d446f38cfa 0x5b42f947e38fc6 0x169c37185b48fcf))) (q (q (w 0xa1614288f28b6b 0x1b8e2ee818f0d29 0x25360be81770b99 0x253e0be818f0b89) (w 0x1bbe33b84db0ddd 0x25462e584e30bb1 0x3400580070c59 0x169410888d092a7)) (q (w 0x170a4aac17b02ee 0x178a4abc17702e2 0x255e4ab85c50306 0x254a49ec6d71279) (w 0x234c46d49538d6a 0x16e62dc88e492b3 0x237c2e1818d0b4d 0x23440c1886e91bf)))))) (q (q (q (q (q (w 0x256e14d88f291cb 0x17124aec2171109 0x16924afc17b031a 0x257e4af85a902ee) (w 0x6342e983ef0bc1 0x60c2fa49618db2 0x1412472c8e511a2 0x30a4b1c6ab126a)) (q (w 0x25960a581510726 0x84e10882130b79 0x1d9a4b3c2110565 0x194440749698ab2) (w 0x7dc188847c92d7 0x13a0f5c1eb00ba 0xa644824311862e 0x259e14c8966920b))) (q (q (w 0x123a01bc299006d 0xa6c15041f183e2 0x71626481c48543 0x1b42437c5f510dd) (w 0x1e5c35d496d89ae 0x77e2a581de92df 0xca2a5c06b1045 0x208e04b809d05ea)) (q (w 0x22a3bac2990ee9 0x35c40a408b802a 0xc2e226830a902b 0x233a226c2530ac1) (w 0x25544a64561849e 0x1176206845c919f 0x1622084c16d0211 0x133c22e45898596)))) (q (q (q (w 0x25562ac895888bb 0x1b1a23bc4770885 0x5ac2ff49598902 0xa1c32745ff8c3a) (w 0x25c62ce84388c9f 0x24341fd83fd110e 0x10d41e1884692e7 0xb5e19f82d68787)) (q (w 0x165621c85950fb1 0x1f8c2db87e70c21 0x1f8e1f7842a8fb3 0x163a3a5c2990e95) (w 0x14fc39a82630fe2 0x1fc63a580008fcf 0x1f024bac37107c5 0x1f061aa88870f4a))) (q (q (w 0x20922bcc57905a5 0x156425e4825875a 0xa8428688c1089e 0x143610582ba889f) (w 0x25de36284d70d95 0xfc4444873707b5 0x253c30447378216 0x64443b4979929a)) (q (w 0x135c348486b90d6 0x49408b855292f7 0x25164a2860892fb 0x9ca4bfc36b097d) (w 0x251c34542738332 0x6240be85e2928f 0x5f43054945928a 0x102c1f349818d0e))))) (q (q (q (q (w 0x1a440be86149307 0x3fc3c780fa930b 0x18a40be85348f1f 0x26260158098930f) (w 0x2283c5070651 0x9e4275498b83ba 0x2dc26044eb87de 0x63c2d2498d816a)) (q (w 0x6242a9498f8322 0x17b40c385b09323 0x9e448d49319262 0x133c4bf49938a82) (w 0x25fe26587f8899f 0x23ba4cac49d0885 0xc241f14997876e 0x74c28a49998626))) (q (q (w 0x336066860c8a2b 0x1692306c4990889 0x37440f499b830a 0x267606b88ba903f) (w 0x267e0c0818b0b4d 0x170a21ec0db0879 0x3543ca499b9336 0x816102857e8f2b)) (q (w 0x3a1d1c2df0745 0x209c37a49a18316 0x73c3d984bc904f 0x95c3c147b389f2) (w 0x10d24d1c1b10356 0x4a42a249a58772 0xba41d04545824a 0x26a63ff879c934f)))) (q (q (q (w 0xab24d5c0d502cd 0x267c4cd42ad8a42 0x141e28383da8a43 0x1bb435583db0d7d) (w 0x267e18b830e9337 0x19844d6c4e30d09 0x25be4b786b8935f 0x166c3b6899b07b2)) (q (w 0x26ce29c80009363 0x11242af81bd0a5d 0xda442b822f03c2 0xda6157850306fe) (w 0x6e00d80190751 0x178c30c84810c6d 0x1126307860b0c2e 0x169a054c0a906d1))) (q (q (w 0x1baa297c17902de 0x4441ec455f89b6 0x159637d85650b4f 0x18de33584e30d6d) (w 0x184235bc8bb0001 0x1bae4af85d511c6 0x1d8a471c9810d3d 0x5f4349495f82fa)) (q (w 0x5f434549818d8e 0x141e0888506936b 0x8122afc55f0ce9 0x1b1c2db82791172) (w 0x1e5a102c68d0d92 0x184413c880d0e76 0x1b2435986c711b2 0x26d430748d98d1a))))))))) (q (q (q (q (q (q (q (q (w 0x26064c08616936b 0x1e5a4d9c1151365 0x166425687ff8ffe 0x24dbc4810b06) (w 0x138c33649b980ea 0x16643cb86ee9377 0x5ac30449bd8e6a 0x170a4dfc5ed0b9a)) (q (w 0x63c25749c182ea 0xcec21049c392a2 0xfaa301c6030d2a 0x18e436a837f090a) (w 0x1e5c48f8505037a 0xdfe13c822f10aa 0x1a543cb848104bd 0xc041eb860306fe))) (q (q (w 0x1cd42bb854f07b6 0x15bc2cd856d0b46 0x9e44b7437f8856 0x20c42cf46038d16) (w 0x1aec301833b1063 0x203427586088c07 0x15b439a830106fe 0x2941b444eb8856)) (q (w 0x1bec2d3827904ca 0x185c31a86930222 0x148c39a859b09d6 0x15b42b7854f069a) (w 0x1e5a052c42b0aee 0x5f430c833b1062 0xcec32a436984f2 0xc041b486950c12)))) (q (q (q (w 0x109c30180a51302 0x235412586a8814b 0x1084255821309d2 0xadc15c81c703fe) (w 0x166c4b184ff04ea 0x10ac2b8856f0f0a 0x1a9435386ab126a 0xda64d4896e8427)) (q (w 0x108635d891d0c31 0x1cd4180825f07b5 0x1ffc3ce425f8b46 0x15bc3c2859b0957) (w 0x1d143f644e98ae2 0xb1c164841a89d7 0x17540c585b68cab 0x86444246a5931e))) (q (q (w 0x1aa644786148433 0x13aa3a2c9b50d65 0x13ae2a385490a7e 0x14fe19e872f1031) (w 0xe9a2a4c4950dc9 0x13e426a80050162 0xe9e1c28391097e 0x1cbe343827912c5)) (q (w 0x140a2bcc7810af1 0x1a5a259c2630966 0x248c37247ed92f6 0x157c4de891c8fff) (w 0x15bc44448198eae 0x23bc44a84f49063 0x245a447c40f0826 0x2592161c7f90586))))) (q (q (q (q (w 0x98a44ac4cd0e3e 0x148c4d882650152 0x1c6c44485770ade 0xce416240a99112) (w 0x1ca41eb842d058b 0xce62a3854d0e6a 0x215c11781bd07d5 0xdfc1c0833910aa)) (q (w 0x140c24184850602 0xcdc16241bd8a0a 0x1ca41eb842d06fa 0x6f42cc859f0e6a) (w 0x98a0dec30106fe 0x1bec0de85230146 0x264c0be85690a52 0x1b5430c84210222))) (q (q (w 0x2a2051c4b50c72 0x185c088817d09d6 0x12d431a86e90d26 0x1b7c27186748153) (w 0x1cd41eb8301037b 0x130c162c5030b32 0x20041b3887b0586 0x235c1f684430b26)) (q (w 0x1ffc477843d07be 0xcde263892304ba 0xcdc19cc279095d 0x22f42d343379246) (w 0x20443da83670986 0x23bc1f688810892 0x169c11188ae86fb 0x444291873504c6)))) (q (q (q (w 0x1cbc30585a10b32 0x148c2cc84b28703 0x4441f5c5690e6a 0x1352210c6190842) (w 0x227426084498162 0x14942104483874a 0x4441f585a68843 0x120c1b384210c2e)) (q (w 0x110c1be827f0702 0x248c46b825d07da 0xdf619b87ff11de 0x238440886690f69) (w 0xe0647783ed1102 0x23bc1f5c2f3122d 0xdf6263837c8843 0x1216240894907b5))) (q (q (w 0x130c24284c70d25 0x44413f842109ea 0x1a1c34a86090bda 0xcdc1be827904fa) (w 0x1ffc46b83ed11de 0x22540f481de866f 0x6f423e81df893e 0xf5c0f4c1050602)) (q (w 0x140c2cc873507b2 0x9741f684c3096e 0x1ffc46b87b506ce 0xc9419182cf087a) (w 0x1fdc1c2841b062e 0xcdc20f865507be 0xc5e49183391246 0x173c07f81470139)))))) (q (q (q (q (q (w 0x31c07385b3066a 0x10b412281ff00c6 0x1c1c37d842b11f6 0x14a42b7885510ae) (w 0x9e4088899309d6 0x1a9c343860b11c6 0x2612073c3ed0d3e 0x2224194847308ae)) (q (w 0x16643d885570b46 0x28c3cb84810676 0xe5c46c80a90602 0x107c07384c709ce) (w 0x1ffc4918337062e 0x1ed2051c3ed11ae 0x1cec1ed40a991de 0x28c25740e78f2e))) (q (q (w 0x28e49183391246 0xc5e1c885e50b25 0xb7446584b7036d 0xb4c2bc888f08d2) (w 0x23bc25183170846 0x22041d3887a836f 0x20401f81de85bb 0x5940de849f08fa)) (q (w 0xf7c08282ff0602 0xfb439a83d907ae 0xfe25b836704ba 0x1d2c44d84811279) (w 0x24120efc251094e 0x127c11081a3022a 0x13fc13a82b903be 0x30c01f85990a06)))) (q (q (q (w 0x94412983a101ba 0x232c17484c50986 0x23fc13f82c3110e 0x12440db82dd081e) (w 0x9741f687c90872 0x28c21e88ef11ae 0x7a41ef403f8ffe 0xfb439a83d907ae)) (q (w 0x6de25b836704ba 0x9440ef81e708f9 0x13fc13a82b70572 0xc940db85990a06) (w 0x106c25b848d0646 0x2a41d387f70986 0x107c32a88ff1246 0x9741f6843d007e))) (q (q (w 0x1ffc05188ef11ae 0x6de2a0891a807f 0x77e27a845b0975 0x12ec25e824b0a2d) (w 0x12142fc41e789f2 0xe0413e85ef0bf6 0x1c0a0f4c3ed11c2 0x30c4928879120a)) (q (w 0x1314129837501be 0x9fc21c88cb0906 0x79c26184cd03d2 0x23bc12e84430b26) (w 0x248c01f87ff0146 0xfac44041e991ae 0x88647787f909ea 0x1ffc491825d05b9))))) (q (q (q (q (w 0x7ac14c89648587 0x37c001892510f2 0x94c1d08375096e 0x10e446582e9098a) (w 0x88426682c304fe 0x23bc46b825d03d2 0x248c01f87ff0146 0x24d44a485a68147)) (q (w 0x121424441e98c16 0x7a43548111037a 0x130c3fb8367098e 0x1edc44241e98152) (w 0x26ec36241eb84a2 0xb0e27185ae8443 0x248c051865503d1 0x1ffc46b83ed007e))) (q (q (w 0x28e0ef83a0807f 0x1e2a0efc3850722 0x248c31b41e98036 0x1ff4406403f807e) (w 0x138c33e42dd82fa 0xfc49183178dce 0xcde0b789c0807f 0x1ffa19cc96d0db5)) (q (w 0x23621bec03f076e 0x63c31040a5814a 0x1a7c34385cf0e5e 0xe9e4ac86c88703) (w 0x16aa1f5c6030d65 0x81436380e700ea 0x1f400042058d92 0x238c4c987f28843)))) (q (q (q (w 0x235c1c044578c16 0x9e410280008703 0xdfc0de42058d1a 0x12d41f689c309ce) (w 0x235c10283bf075a 0x1ffc1df89230702 0xfb401f83ad06fa 0x81446b83ea840b)) (q (w 0xdf41d683ed0702 0x81601f87ff077e 0x1a7c34e84570d0d 0xdfc46b80a486ff) (w 0x12d41f68397040a 0x131c01f837d075a 0x33c1058884814b 0x1d9447f80010e96))) (q (q (w 0xd9c3a740cf883e 0x8161ed83d90ad6 0x10a419d85490ddd 0x1d1c10287350ada) (w 0x41408a81130d7a 0x81638e80d702c6 0x120419d825f1009 0x1524377855f1032)) (q (w 0xe2c1e982050e8e 0x107c05280cf0caa 0xfb401f83ad06fa 0x1dd446a42058d7a) (w 0x235210cc8ff0432 0x6342d9895d0f56 0x23fc2e782190426 0x138c49186e08427))))))) (q (q (q (q (q (q (w 0x97c3cb42198cee 0x425181bd0902 0x10a42b6856f0b36 0x84c46b82190676) (w 0x33c20f83ad07da 0x166c1b44213877e 0x10a42b8856f0f0a 0xfb446b86bb0676)) (q (w 0x814109869d0d72 0xfc1be83ad019e 0x239a052c4c7014a 0x16ec47f895d0f56) (w 0x816127850c819f 0x266a109c0a50de5 0x15b40b28735020a 0xcec2b1842900c6))) (q (q (w 0xc041f688d70de2 0x97e35586bf0dda 0x187440681770fb9 0x1bb418083ed04be) (w 0x17841d686ab0d7e 0x127c32f425f877e 0xdf4366821304be 0x182a01fc03f014a)) (q (w 0x162a052c69d0aca 0x24242f7421385be 0x184212fc69f0d3a 0x251434685f302de) (w 0x200405884c086d3 0x257c3ab437d874a 0x5f44bb437f8eca 0x3f21c0c93b0fda)))) (q (q (q (w 0xb621cbc0bd01a6 0x23143b342d9858e 0x15a429182630446 0x9dc1f5c00107b6) (w 0x1a7c34685f30216 0x155213bc6c70d66 0x13d4477873f05e6 0x35c12b44578992)) (q (w 0x116c21883a90472 0x1d6c26a8767099e 0x10f426481cf09ea 0x110c26a84bc88e7) (w 0x1d6c264843d08e6 0x185c39b861888e7 0x210a23ec5650bc6 0x16f423e860f020e))) (q (q (w 0x31c07780a50142 0x13543b3845b0752 0x8e415181ed04ae 0x1074218831d064a) (w 0x28c1b38375070a 0x1d6c13b81cf08ce 0x11cc1f684c909ea 0x97401f87ff08ae)) (q (w 0x28c46b80a88147 0x1ffc22b82d90992 0x9742398369007e 0x28e01f87ff08ae) (w 0x226425e837509a9 0x28c41a84690886 0x13d4477875b04ba 0x131c01f87ff0992))))) (q (q (q (q (w 0x21c428b84ba8147 0xe82052c4a30886 0x11a422d82d3070a 0xa8443e84430646) (w 0x79c12588c10b2e 0x1d6c47784f5039e 0x97405187ff0992 0xed439f40a3807e)) (q (w 0x79e49f8686820f 0xfaa13bc49b0dc9 0x1a7c36385f30216 0xcec37142a3876e) (w 0x79e215842903ce 0x6f41ef882f0975 0x24bc12f43eb8886 0x12ec1b3858f07ae))) (q (q (w 0x1cd400084a30886 0xeb446b81e70ada 0x10c413a82a3077e 0x1ffc1db84c90716) (w 0x97e1f6803f0146 0x292151c10b0fcd 0x426488d71296 0x1ffc01f825d04be)) (q (w 0x20dc123866a814b 0x1a2c21585770a9e 0x10c413a83ad07da 0x60c01f84c90716) (w 0x1acc1df85d30be2 0x28c3ff83b7014a 0x13dc235863684bf 0x252c14d895304a2)))) (q (q (q (w 0x10c4052825f11ae 0x132405183b70716 0x15a2052c03f0ffe 0xa741eb868f065a) (w 0xd9c122830104ea 0x1e0c36985d70eaa 0x1b0c35a86a10f02 0xfc1f680a5106a)) (q (w 0x1ffc1dd83bf076e 0x111201fc4c70146 0x28e440841f0946 0xcdc2e281810bc5) (w 0x28c37240a5937e 0x107c440860c8147 0x122424081bc84a3 0x77c4bf425f89fe))) (q (q (w 0x97a0efc3b711de 0x21ea12fc7350b32 0xedc440825103be 0x13a051c41f0146) (w 0x211428f404f80f2 0x9461dc843883bf 0x9b2027c117009d 0x77c388811b0332)) (q (w 0xe9c3664199908a 0xcb6394888883bf 0xf620b4c11702d1 0x12e4137810504be) (w 0x162c1b387b30986 0x110c0cc82df0dfe 0xd9c162425f91de 0xba427a83a10986)))))) (q (q (q (q (q (w 0x97c13a891705e6 0x23bc13f841307da 0xf7c0008317076e 0x248c3ff803f135e) (w 0x66212fc0a311ae 0xa1c15c84a708ca 0x8a41db88ef04be 0xfc05188d7135e)) (q (w 0x97e49184430ffe 0x9ca027c1dd009d 0x5a402787110f22 0x1454138404f822e) (w 0x121427f81050b32 0x142a0b4c4810602 0x196c39a82210ada 0xeb422184bb07d6))) (q (q (w 0x9be06f879883bb 0x78444482b10d19 0x440da81d70a12 0x1304245855904de) (w 0xafc05381d30072 0x1ca4292847506ce 0x9d4147854f0b46 0x4142d085990b3e)) (q (w 0x130c24284ff02d2 0xc04244848103ba 0xefc0de83170886 0x2612008c4430452) (w 0xca4254842d08aa 0xcec3c2855b0ada 0x12242b387350902 0x8840de830107ae)))) (q (q (q (w 0x443fb831706ce 0xb3c32a899f009e 0x164c20d83df064a 0xfc4d7825f0886) (w 0x28c46b89230ffe 0xae2008c00107da 0x4143819908ca 0x97c20d82cf0022)) (q (w 0x28c01f89af0452 0x1ffc49184430b26 0x424f89230c6e 0xe141c587f68023) (w 0x198449189ac809f 0x1f54349403f807e 0x128c32040a38bda 0x178c0c285a8814f))) (q (q (w 0x1b2c0be861a82d3 0x19b40be86048333 0x74e1db8456836b 0x18420e5c1c70395) (w 0x1b1c36485b70212 0x1a2a0eec6b30be6 0x248423c80a38146 0x7f403185b50a7e)) (q (w 0x71627b81c508c2 0x70415780630145 0x153c3c281c5048a 0x79c35485770ae2) (w 0x72c1b481dd0b7a 0x73427b40a387be 0x72c05180a103a2 0xefc32d855902c6))))) (q (q (q (q (w 0xb3c18e8325075a 0x2a413a829104ce 0x12ec218882d083a 0x110c43880130452) (w 0xfc1f684990946 0x1ffc0e982d90992 0x25a2009c0010022 0x131c00940a39182)) (q (w 0x113c0f882b88027 0x1d6c0e781c18496 0x23743aa8323109e 0xfc00988d70512) (w 0x4e00887ff0992 0x3ac0cd811f0295 0x1ecc11588590426 0x123c22181f70ece))) (q (q (w 0x13d4234846d05ee 0x13241498755109e 0xa7c0d98000838b 0x1d5441a8419038a) (w 0x13d423681c10526 0x20d442782f708de 0x1054149821d0eaa 0x13240098419082e)) (q (w 0x46008803f0ffe 0x2ca009c52f02d1 0x1eb400887f7009e 0x3240668604807f) (w 0x17dc13e8684809f 0x326032815a8167 0x532066c9230cf1 0x153c476415b80a2)))) (q (q (q (w 0x70611e825682d3 0x20e2c0db02cd 0x1be408141cd894a 0x1be405041d1829a) (w 0x50404c41d381fa 0x77604981528283 0x79e21a877f01f9 0x5320fbc3c90735)) (q (w 0xaba10ec051022a 0x36c3144229848e 0x8e4287424581ba 0x7b40f980a0848f) (w 0x97e443843684af 0x1bda133c4150869 0x31407e426f8736 0xa4644c84f484e7))) (q (q (w 0x24a2149c2070001 0xa1c138429f8826 0x162413f83c28563 0x21e0438936857f) (w 0x9ca062c3930189 0x22da139c2c905e2 0x248c27742c58472 0x13d40e084fa85b3)) (q (w 0x24340fb873e8383 0xbde19d842e85e3 0xe141f080b706f1 0xcde3d684348653) (w 0x1a321bcc63302c5 0xec030438b929a 0xaf2030c09f0142 0xbe43d042bd862a)))))))) (q (q (q (q (q (q (q (w 0x176217cc0fb01fe 0xe9e30a86c502ee 0x175430881750715 0xdec308438b92f2) (w 0x16f445c86c886f7 0xf5e47789008787 0xf863338133122d 0xb9a1f5c20f0575)) (q (w 0x13240f842e7873e 0xe7e269894a83e3 0xda220bc0730001 0x93c159441b9306) (w 0x5b42d8441d842e 0x4e00985ed0c12 0x12ea20fc12912f9 0xb3422e442f8992))) (q (q (w 0x11163bd89988863 0x25fa109c2c70425 0x5ec29f444f8592 0x64e0c981d888ab) (w 0xf820ecc2f504e5 0xb9c39842738ce2 0xccc0b384a1003e 0x84a173c35100ee)) (q (w 0xb4422742138596 0x93c12480068597 0x113e08c816287c3 0x222bc2050001) (w 0xa5c2be445b8416 0xa243aa895488bb 0xee01d896488cf 0x11ae19d84810a39)))) (q (q (q (w 0xf62187c315061d 0xf40a943158b02 0x53a098c1370262 0x136c2e541379282) (w 0xb0e16185ba88db 0x11be1ba822b0981 0x8b20ccc1990d2d 0x7d4405438d871a)) (q (w 0x136c2ef41f5921e 0x83e107800088e7 0x53a05dc0d30175 0x218c39841318262) (w 0x11e6441835105ce 0x49e09581270c51 0x214a017c02f0155 0x6142db40ab878a))) (q (q (w 0x11f649885f30d1a 0x59a241c30d0fdd 0x1422245c0d5002a 0x674260448d840a) (w 0xe941f387e9015e 0x25d41b886ff061a 0x2dc05a8716891f 0x12a642786e48923)) (q (w 0x200c221848f060e 0xf9c08282630446 0x12be1b886d112ea 0x66c372884f1191) (w 0x23a43e8830d0162 0x88c13181050f36 0x130c25d84bf0886 0xdc425783ed0a06))))) (q (q (q (q (w 0x88e2cd85410da2 0x98401c81e10325 0x1234375403984c6 0x78609187148327) (w 0x1e8a130c3930205 0xc3620a82670f96 0x15ec45287a50ef9 0x12be14b875e891b)) (q (w 0x93c2ce802f0e7d 0x103420a81a90356 0x12c4238402f8822 0x42433a440d85e6) (w 0x42633b85e90b5e 0x8ee080823b01f9 0xb610b802d00c1 0x73a030c4690e7d))) (q (q (w 0x138432544118992 0x11c645185ae88d3 0x16ba258c29d0f85 0x19aa259c66302f2) (w 0x104405144b5924e 0xab615684ac896f 0x42123c23d048d 0x1443a44ad8f36)) (q (w 0xa0e12582828973 0x104447782390145 0xe92208c90f0eb6 0x13e225dc36b0766) (w 0x6242e644c59286 0x17ca267c5c30baa 0xdc43a744d38302 0x13ae0fa841089cf)))) (q (q (q (w 0x15ca259c4b30c09 0x3f2193c119064e 0xa042fb44f78706 0x95c15244f98dce) (w 0x7e4191815084af 0xe2427b41f980ba 0x23bc3e084388647 0x184c0b785f489ef)) (q (w 0xc942ce44fb8d1e 0xcda27fc439121a 0x13942f4433783ee 0x142e4b586fe8a0b) (w 0xd1e21b83470869 0x200446382c104e1 0x1972160c37107ce 0x143626d86e50946))) (q (q (w 0xf0e19a87fb0785 0x37440a818d001d 0xefc419451581b6 0x5c40c1861512a2) (w 0x1b94272864b09c6 0x147e1db84388a3b 0x2cc111c2230add 0x130405884b88a5f)) (q (w 0x33c2fb44b99002 0x1fda067c18d1386 0xb2616483b106d6 0x8a2260c9a70fed) (w 0x1c041f1422984f2 0x10a21f1c4c10df2 0x25d41f684090a5e 0x213c0df83070dce)))))) (q (q (q (q (q (w 0x1a8c19d86d1075a 0x110c46b848909c6 0x97437283710972 0xc1e272864b019a) (w 0x12b444482ff0ed5 0x10f4069811d074e 0x1dbc21284830a6e 0x226416a83ed058e)) (q (w 0x1bd4464848f0fee 0xcec22183070aea 0x122412e86a30972 0x192c1b886e511ae) (w 0x138c36280cd09ca 0xdc44ca837c860f 0x147411183f886fb 0x25d42c885f70166))) (q (q (w 0x213c0df83030dce 0xc1c1be83ad0776 0xdc436886e504ba 0x1b1406684e50c96) (w 0x2654201422389c6 0x192c37282230592 0x10e2111c0cd09ca 0xedc165837d07c6)) (q (w 0x139432583710446 0x1b9446b825d019a 0x204a111c4e30da2 0x9742fb80b307ee) (w 0x88c00884348607 0xc1e06684e50c96 0x2224082871f1385 0x167c39a872907b2)))) (q (q (q (w 0x1a4413c85030b32 0x1224272864b09c6 0x88c31b83ef11ae 0x10744b388e686fb) (w 0xe9c4c2827504a6 0x15b42cc8889123e 0x169c22a87350b76 0x1b141f786150222)) (q (w 0x7bc06181528777 0x7ac15b88e704a6 0x130c1be43e38572 0x7ac14c88e686fb) (w 0xeec21e837d07c6 0x1a8c31b88d70912 0x4427586e70592 0x1b14272864b0446))) (q (q (w 0x133426184e3060e 0xf8a1bec6e5019a 0x8a448f869104ea 0x15dc2b7854f0b36) (w 0x874161818d1112 0x20cc29b89510186 0x1a8c46b8489087a 0xc1c36283ef0592)) (q (w 0x4427586e70c6e 0x133426184e30446 0xdf41b386ff0dca 0xb0e06684e50c96) (w 0x240c1d380ab1309 0x31c16382c30c2a 0xd9c1d287f71132 0x1b9c31b86d106fa))))) (q (q (q (q (w 0x192c111801109d6 0xcec37280cd09ca 0x235c24483070d8a 0xcb2055c4e30d46) (w 0x140c1b3859f0a3a 0x2ac2fb80b30606 0x235c244825d0986 0xc1c36283ef0d46)) (q (w 0x4427586e70c6e 0x334272864b0446 0x1d42055c4e30dca 0x6244a8869104a6) (w 0xa8c2b688890306 0x192c27185f70166 0x122412e80cd09ca 0x18dc1f786e511ae))) (q (q (w 0xdd41f140b38446 0x13d447388990532 0xb240e7c809039e 0x35c35b85ba8547) (w 0x1a444c289c30322 0x1b1405580b30546 0x4427586e7060e 0x334272864b0446)) (q (w 0xa8e27186a30dca 0x1e5c10182430071 0x9e432282af045e 0x138c36788d70912) (w 0xe6111863707de 0x166c01c81cf0d21 0x15dc2b7854f0a46 0x2ac05982a31112)))) (q (q (q (w 0xc1c362833b07de 0x235c24484eb0dce 0x4427186a30c6e 0x33437282c90446) (w 0x6f201cc4e50c96 0x15c43c284ab098e 0x8a4348856f0b36 0xfbc21485770a9e)) (q (w 0xcec1d682230c6e 0x1b1435188d70912 0xe41df8951076e 0x138c272864b0dca) (w 0x1b140c180ce8157 0xefc4a884e3076e 0x2ce272864b0dca 0x10bc25e82c50a2d))) (q (q (w 0x121c23d844308c2 0x202c48784c908fe 0x1b1405980ab062e 0xe41d683b7109e) (w 0x139432586a30022 0x235c244825d019a 0x88c27186d10dca 0x12f41ba84528073)) (q (w 0xe2055c4c9085e 0x1743e34039839a 0x2ce491803880bb 0x32055c0ab121d) (w 0x59a067c2950532 0x118c0cf41cf81ba 0x10d43e987a8833f 0x8a61e585608447))))))) (q (q (q (q (q (q (w 0x322117c1470205 0xec0b242a382e6 0xabe23685de8077 0xdac26042c3876e) (w 0xb161a78433111a 0xb262e484a312a1 0x18627580610edd 0x1722181c8eb0f59)) (q (w 0x22ec2e443078a72 0xd3e40a8166865b 0x421bec4eb0bc1 0xa8422143a78606) (w 0x18426484b7098a 0x1d41a740619012 0x174403ac5c9116a 0x133c4a785cb09ca))) (q (q (w 0xa8635285d50556 0xaba1a7c8030199 0xabe15085cd1222 0x1f0c4ae88cf0571) (w 0x173403a85c5055e 0x11ca157c5d50542 0xa5414c88d112ba 0xa842e682af0b96)) (q (w 0x46418385c6855f 0xabc37583270ed2 0x207c3b485c6855f 0xabc4ab88df0a96) (w 0xeb41be42af8baa 0x177419d84290956 0x15b42cc850d11ae 0xf6c2b387350f0a)))) (q (q (q (w 0x126c2e780110bb6 0x172c06689510942 0x4142ea85d307e2 0x207c2e3806b02ca) (w 0xc1c06d832c860f 0xa842e685c312ae 0x2342183c2af0baa 0x11cc4ae87ab11fe)) (q (w 0xa842e685cb060e 0x6de0db80cc865b 0xdf62d780650ccd 0x186c2df817b0d95) (w 0x103c1ac89168777 0x216c00c808086b3 0x58a1f1c16302ca 0xfc622484d5016a))) (q (q (w 0xf5c44383cb0b29 0x100e1ff83e687af 0x88a0f8c1f10199 0x252a20ec555109a) (w 0x44405443389a2 0x115642785428893 0x1cac16782d10845 0x4448642cf88f2)) (q (w 0x1a24168c731066e 0xee416843378dba 0x4c27d897285a3 0xb443a44461814a) (w 0xb44282864a88c7 0x4c0b784fb014a 0x4c27d846306d2 0x13ec19b8369014a))))) (q (q (q (q (w 0xcde1b480a50026 0x171a231c2a10b99 0x1943b8446d831a 0x7b441442a38546) (w 0x5d42d2447383de 0x5e42e244798b52 0x98a0bcc4790316 0x1f92131c11104f2)) (q (w 0x121c22a447980da 0x6c41cf828d05b2 0xdc4066424b8496 0xdc625e80cc851b) (w 0x3321cfc4bf0199 0x132406644558e22 0xdae1b580cc88f7 0x3321b7c36f0199))) (q (q (w 0x132c066437586ea 0x8ae11580cc88ff 0x332241c79b0199 0x203c066448f8f9a) (w 0x12e640580cc896f 0x332218c4310199 0x18ec06644bd8fea 0x13162c980cc897f)) (q (w 0x332264c6f50199 0x194406641bf837e 0x133629d80cc8997 0x332267c8070199) (w 0xbec0664237846e 0x13463b380cc85f7 0x33226ac8710199 0x23240664387870e)))) (q (q (q (w 0x13ee46380cc89eb 0x332282c87d0199 0x13406645179002 0xc2e18580cc809b) (w 0x33228ec8eb0199 0xbb4066452f91d2 0x14ee48780cc85db 0x332220c4410199)) (q (w 0x263406642cb8596 0x4600880cc8a7f 0x3322a0c9750199 0x10f40664543904e) (w 0x72e0e580cc887b 0x332217c42f0199 0xc6406645478eba 0x7d60fa80cc8633))) (q (q (w 0x332208c4110199 0x28c06644918922 0x12b625680cc8147 0x33222ec45d0199) (w 0x2ac066446f88de 0x13ae27580cc8157 0x3322a4c5750199 0x142c06644bb8976)) (q (w 0xb0616080cc8a17 0x332273c4e70199 0xc0c06642c5858a 0xe9e1d380cc8607) (w 0x332030c0610199 0x112406644338866 0xb4616880cc8893 0xab2066c3370199)))))) (q (q (q (q (q (w 0x1b2436681df04f2 0xab603e81ce83bf 0x189425184e30a6d 0xcde15685390f22) (w 0x1cf426183f70909 0x219c0cd88db06e2 0x129431584990a8a 0x107c3b0819d0ad6)) (q (w 0xcdc08281250252 0x143220fc2ad093e 0x1c9c13682a908f6 0x67408b841f06e2) (w 0x68c0d2819b10ce 0x4960928129055a 0xcda094c28d0f11 0x8240054125824a))) (q (q (w 0x63c150420d841a 0xa8640f863084db 0x1f1438788a906f1 0x19343a682588553) (w 0xcde034815c855b 0xde60bf87d30b5d 0x107e41e854b0c49 0x1902242c2f10b5d)) (q (w 0xc843de45378416 0x21c02f453985a6 0xb341d7838f10b6 0x10dc0b281630a72) (w 0x17e08c84010f96 0x5f42e588510cc5 0x1f5c15c438f82ee 0x63c331895d0a8b)))) (q (q (q (w 0x17a40c1866c8a97 0x153633888350e7e 0x153e14e88f10c81 0x60c33185af0bd2) (w 0x1ac22aac18f031a 0x16bc20e839b020e 0x19b420a85e902fe 0x19c42e5854d0aaa)) (q (w 0xadc14b88a2820f 0xa5e4ad87e10576 0x12bc326874d0c81 0x16bc0c3866d005e) (w 0x19b2017c107052e 0x19c40c48185090a 0xe6c01786628737 0xab4320402f820e))) (q (q (w 0x1fac3cf8253049e 0x19b408381910cc6 0xab601785e9082a 0x222a242c6330c3d) (w 0x12140af80d5027a 0x50209ec671106a 0x22a20a0c15f00e2 0x15360b0809900a2)) (q (w 0x4f437c81410909 0x4f633888350056 0x1f820a0c4d70ce5 0xa7415b84858f56) (w 0x16bc09e81b50cc6 0xbc2f48415055a 0x153c331402f820e 0x41e33882f1036a))))) (q (q (q (q (w 0x41a09ec70f0c65 0xa5c33141078552 0x41e08385e90736 0xa5e3e987a50d61) (w 0x60c336841d04de 0x172c01786710bd2 0x8f4287426f820e 0xa743f582b91146)) (q (w 0x10c422081408553 0x2464186867b0706 0x15ec133835d04be 0xaa4331818f0cda) (w 0x41c2e5802f0ce2 0xc34287410784de 0x3dc258426f853a 0x143c43984f3047a))) (q (q (w 0x1f82154c29d086a 0x19b2156c5cb0e86 0xbc156818d0552 0xaa63f581070b5e) (w 0x9bc336818d0559 0xbc33887eb0552 0x99a137c1070b5e 0x62c33685cb0dba)) (q (w 0x16bc13786630322 0x8143204267820e 0x12bc3a1864d04df 0x5fc0c285cb0cc6) (w 0x41c2d782670bd2 0x1b742e5402f805e 0x41e2f487c906f2 0xf34358899d0c81)))) (q (q (q (w 0x16bc0b886050f76 0x17a40c185cb030e 0x41e08382678cda 0x3bc154c8bb0c81) (w 0x1c840358134855b 0xddc38e86fd087a 0x1cb415c86b10e16 0x1c3c20f87bb079a)) (q (w 0x10d2178c1070ce2 0x19b43388223052e 0x17a417885cb0306 0x172c483866c8447) (w 0x88c2d7817f030e 0x41e08385e90ce2 0x172c336890d0b5d 0x18140b5817102da))) (q (q (w 0x41e2f48671020e 0x20cc0b8c4ed0d61 0x167416983850722 0x2820fbc67103ee) (w 0x1f243dd82bb01f2 0x41c0fb831d064a 0x22141eb41f784ce 0xb3c00883d10f76)) (q (w 0x19c416683fd064a 0x7dc1338107005e 0x19d424d80a88447 0x1984335810b01ce) (w 0x1eb41c886670cee 0x221c1a8835f06ee 0x244c3d4888506b6 0xfb4017867d0ce2)))))))))) (q (q (q (w 0x9d41118267020e 0x1ac2054c5e90572 0x19c42118817074e 0x88c1338107005e) (w 0xd6c01642978152 0xa5a016c7ad07f6 0x1e1c12d802d059e 0x19c415d87410152)) (q (w 0x7dc1338107005e 0x26aa016c7bb0446 0x1de417a80310116 0x8a41e582530872) (w 0x2a438e86b08153 0xb42d7817f0b96 0x2a62f4810704ce 0x5fc2e586dd0871))) (q (q (w 0x17a4133802d0b5e 0x88e06a872483ef 0xf5443d893301a2 0x2a42b0808b005e) (w 0x172c33881f70df2 0x99c01685af02fe 0x762114c5e9020e 0x19ac3d6883d0446)) (q (w 0x22c3bc82490452 0x1be405482670ac2 0x172c338810703ee 0x17a401685af02fe) (w 0x5b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,121510666363086),(9,864778000343892001),(13,118761685377159),(16,118211594215559),(19,7969898747490334834823),(22,869282149726339105),(23,16978984993),(27,8412584596254762442891),(28,15435522103),(29,465519862299957406928664150155),(31,569521335145023207765188395208),(38,120410953048203),(39,117658348617751),(42,7121222421509420777611),(46,8117490736470296862868),(47,68917073739274658333827224),(48,76473745596118427252564154),(58,7932816110357723619352),(67,564566249851293671611146838159),(69,114910240563337),(81,9335174022960654942376),(82,864778000343957537),(83,1892406),(85,9335174021863828021434),(89,483383),(93,64987511238522682488291475),(98,995394484165582994),(100,10551893412126692392977),(101,100953939941839588544659470),(102,105563720744993),(103,8412584596254762442899),(112,64683988425964372960100495),(115,309519165923766794971609792538),(131,990898031363014689),(132,594281946773462707135102500895),(146,118210050777247),(147,8080538682834816122944),(148,8634062633025789968522),(152,544759510679549846363074363538),(153,1026944424327389391),(155,623988277804297955955510034580),(158,5866771765803554578486),(160,15436030006),(173,8117274542246028517515),(175,716157013416091783),(180,15975173134797290856473),(184,1099002018499403929),(188,711652313672458273),(201,8264929567876005888033),(202,111225787599529900205940815),(203,126455112851590),(204,9150593972440189042721),(205,98416089710726),(206,124804368777350),(207,1349348909589096857882681025443643410027397137),(208,92918531571846),(209,95117554827398),(210,99515601338502),(211,136352328261805),(217,1859759),(218,1008893182312103969),(219,126035128817742714512039967),(220,102266662445202),(222,15705358442),(223,9335174022963272556759),(224,9187523502581048737944),(226,118208171499662),(229,9335174029561080193193),(230,207),(231,118208171458695),(232,4624906904185382819165433150668936),(233,4624936612328326437093035213947016),(235,19949416044135956002979846),(237,12550774955),(238,66498631664601462463430801),(239,41875550224953368170963243486224515120),(240,1026944424796971165),(242,130306826453197),(243,68010047157495888950247560),(244,65289927295974515405848711),(245,136903694753961),(248,9335174029561348718769),(250,139104932823213),(252,61964385023750113577902234),(256,309519165923712737481087778833),(258,106114617516185),(262,8412526042863006523531),(263,12953460881),(265,118210990121095),(266,8892357563211104788625),(268,1966192),(269,15369650290),(270,8117283551094550700171),(271,8855301948225745174700),(272,15436873824),(277,12550824083),(278,1135043461982617780),(279,66801121355896757796577416),(280,517249969341432039186687935647780430217282),(283,124259512541365),(285,972877035583225992),(290,7932964730244871307328),(291,139102986379445),(293,9335174029558597247157),(294,9187311814154826997899),(296,123709488234649),(299,623984651026852626166946341000),(303,1026944424864284817),(304,8154433775209471484040),(305,94905288935630121780789279),(307,1008912429872496673),(310,1008889885924794401),(311,106114214731830),(313,9187491975182284341302),(315,2031851),(317,14020088512500382261301),(319,1026944424931295389),(321,136902151200949),(322,106115422855313),(326,14698602707),(328,75264635318065312367788238),(329,12953460909),(335,8301958157414907936913),(336,67707778714523543723393120),(337,264946674421302464850335809553),(339,9298028310144627409052),(340,87421241925686),(342,6826011463735657439286),(343,8265127751547974066200),(344,869297543829495962),(350,923349533773119624),(351,1085492869622636697),(352,74961739730834852853006482),(353,1013429227599626264),(354,72846267160999739034108119),(356,1245208),(357,9187559539076864073941),(360,1026944424528257169),(363,100949475365900790123339790),(364,214),(366,240188176272882659873069162527),(368,1040449725517127830),(371,1013423729169129617),(373,8412710711340798935190),(374,128107803238601),(379,12987016787981637378080),(380,68916926097749931902288020),(381,8338914712448710787126),(382,65289669010057027776749704),(385,8412728729038447370449),(387,67707778701016043375304728),(389,128107803238554),(391,1053962173599563979),(392,66800715464475091397607563),(393,8634067138824709456076),(394,27808651527870649867649038),(395,16913318012),(396,136904366006482),(401,959382729375531144),(403,120407194837127),(404,121510397894811),(405,12322906976431257542670),(406,8265109702514378547224),(407,1013428677844287695),(411,10551893411576601034759),(412,16644882661),(419,1026944424864243865),(420,1026937277300465809),(422,3547423),(423,124259512541362),(427,1085492868750647441),(428,9187564041576979865757),(430,1121521666641600657),(436,1008911880251736097),(437,14430150867),(439,14698586323),(440,16376414386),(442,14430134419),(445,9298167939323516395550),(446,927820691699654671),(447,1117015865776390177),(448,9150621011632421322785),(451,1135043460707287218),(453,1008911880251703329),(454,1135043461982658740),(455,9187325278767240454175),(458,73752592536779443454320793),(459,7969961800084342595720),(463,16376283314),(465,7969961829224621981831),(467,8412728729038178885838),(477,9150593953747551846433),(481,75264487699076176057335889),(482,1121521666105114777),(486,136902151110809),(493,12765628834750780792858),(495,15436726350),(496,8412584594056007590023),(497,64685132191654785854931088),(500,990912328102027403),(501,106115221545105),(504,102266997989535),(508,12987070831177165439005),(513,1139534415481421978),(514,8080633257327412322444),(518,1049465171041722536),(520,1139547609688113324),(523,9731956871),(525,626465367804920604102992543777),(528,10671480967),(535,139104932872402),(537,1139542662825124021),(542,118761685508243),(543,106115355795602),(545,15705358563),(546,1053963273782313099),(547,1117015867454570701),(548,9335174027361251942606),(550,106115288629401),(551,120407194837142),(553,103916332540050),(554,102816350814342),(555,12953395353),(557,12953460905),(558,139102986444981),(560,8302021227051413110817),(561,1008911879848075288),(562,8412584591307564245127),(563,9334921798841533825192),(564,1753191),(565,309519165923789306371334471709),(566,45944568216195854193926161),(567,124259243876499),(568,869293696007716880),(569,66498742309037108775592088),(571,15906685155),(572,61057211016662830317445259),(573,16980582645),(574,1008911880117420065),(575,16712114389),(577,120410953302170),(578,7121276464704882090038),(580,16108011632),(581,87421443186823),(582,1026944424528289937),(583,124259512524954),(584,139104932290707),(596,1035953273185165516),(597,940945658153299779342303985744),(598,995413728974946458),(600,9335169500119573962904),(601,864777999537848353),(602,981886976972283931),(603,1135043460707549394),(604,139104932954332),(605,118211795427478),(606,1121520016971981005),(607,1121528813870391509),(608,8486475169637500330190),(610,15168413909),(611,235),(612,120411020517574),(613,15168381141),(614,986407080080040137),(615,1017933926738903186),(616,139104932872370),(617,8264843959344669401113),(618,16376021167),(627,120410952818823),(628,106694824587215559564427344),(629,139104932823256),(630,1121530462734917785),(631,1884374),(632,7379494858986439647366),(634,120411020517511),(635,9187491977385200500881),(636,9298194926832661831741),(637,134155586986199),(639,8412728721887192031373),(640,114857140170669537115316284),(642,139104932954300),(643,264946977058590268120166260767),(644,1008911880251637793),(645,9298276030116445962375),(646,2031671),(648,9335115471767922434203),(649,14351864145614343323654),(650,64985629549024475609833505),(651,124258908323986),(652,14315123789751604543522),(653,8412683683694915084441),(654,120410953359561),(655,136904298914000),(656,702645114417717281),(657,3547451),(658,309519165923766794971811274812),(659,3383583),(662,102815008792726),(663,1026941125993382038),(664,8154447287659701821638),(665,118208171581587),(666,711649014735487006),(667,106114751733814),(668,4624934147330646503386432945733784),(669,139104932823228),(670,68915892971992665942253714),(671,15167873171),(672,120960977658058),(673,69823878784449526474899660),(674,869291496381325366),(675,1876146),(676,120411020517526),(677,616547338093113135004156960793),(678,4219134909948060905287810949382198),(680,1058466323049701515),(681,702641815480746012),(683,3383631),(684,1026919683100868776),(685,3481935),(686,76170407025783484955279484),(693,1053922586415644778),(697,120407194837134),(703,37783101309053563100954672),(707,1053962723153666195),(710,9187505493132019638479),(712,1026942225773822109),(715,1139535513248047272),(717,3416445),(718,1026944424662892697),(721,3383659),(723,12765561280206010277919),(726,5682236721587380559901),(732,810742502202146832),(755,87420906364982),(766,16644276252),(767,9297870667660967288857),(768,6973711486325084610614),(783,87421510361142),(786,80273610948662),(787,837749804301860922),(788,864771402066083904),(790,981864992377716826),(792,1008886590141939808),(793,716158662817660982),(795,15436824666),(798,990879339733221515),(799,1135006073687965820),(801,1589788262728417302),(804,8265127720761850642528),(805,1753174),(806,98967590600758),(807,986394433816969373),(810,1135030266232520905),(811,981904030141407378),(812,8412728729038447386839),(833,837768498281513018),(836,14362869824),(852,15436333086),(855,116010960453811),(856,2031830),(859,10671538321),(876,9298140877039728304144),(878,15101272217),(882,2031846),(885,1008893188151312417),(892,125359158403281),(894,1026940026482163865),(896,1026940026280878283),(898,10551947470165694996494),(900,1589821252104241226),(902,1884281),(905,29319845736440270149992480),(906,1026944424796725402),(908,123709018415257),(910,118208171548814),(911,118208171557017),(913,8302003194510626160776),(914,716152614698401846),(918,106114684625049),(921,106114214731921),(922,3383643),(923,279806791223248854758038175773),(924,9335043399328464011404),(926,1134987379708313724),(928,12953493680),(929,139102986444973),(930,8265123235304366096417),(933,106114617548957),(935,118211594018951),(937,113810125045899),(940,87421711753363),(945,16644571200),(948,120410952949907),(949,1589814654229102662),(950,3416411),(953,24181431293125797785845777),(954,132504104575133),(955,121508719665298),(962,3481969),(966,96217938993287),(967,55616786497414924738887814),(969,990912328639144095),(970,113810125037703),(974,13577366650333239574576),(975,106115020071065),(978,1026944424662982860),(979,968389382498336903),(980,1121521666642092236),(981,106114483200145),(983,136904768684149),(988,136903694622889),(989,106114751537206),(990,66498742214450520209424524),(991,106115221594269),(993,1116998823077904536),(994,87421711687819),(996,15101264077),(997,15101296841),(999,118211594494102),(1000,120410617782426),(1003,869298643206905910),(1004,1008893188419747873),(1005,12765709902292852490266),(1007,29319698112943136233275424),(1008,869296444452053046),(1009,12987070831177367224352),(1013,139101174431901),(1016,12953428125),(1019,8486475169637500305608),(1021,1121520017039089872),(1023,248),(1034,968361341193633816),(1035,15101239504),(1037,1860037229746470938),(1038,1139544860908806301),(1039,118208171483271),(1040,13577366650333239771216),(1041,53198934853679317580349574),(1042,118207567044691),(1045,1026944424595398801),(1048,15348200029416728420384),(1049,972895731106177177),(1052,14020088509751939129436),(1053,139101174366365),(1055,1139516821147566234),(1056,1135043461982617789),(1059,1085492869623152852),(1060,1085492869623152855),(1061,15369625702),(1063,1121521666105204940),(1070,8412728729037776216221),(1071,8412728729038245978269),(1072,87421241958547),(1074,6494042137350315819142),(1076,9187347845151808798750),(1077,58034896418080613427060769),(1078,995415378779332754),(1079,810742502202245148),(1083,788217355763310608),(1084,9187505475537685807239),(1085,9298172442927037055132),(1087,6789199049178161004692),(1090,136902151110825),(1091,1026944424327389329),(1092,12987016787981905813536),(1093,7969898747490334834833),(1094,8892357587952868196564),(1096,9187577554575019221164),(1097,990912328639144093),(1099,8302021236950171861131),(1103,1085473625149415478),(1104,1080977166776803382),(1105,869293696008462390),(1106,1026944424528707788),(1107,7969822201690302128264),(1108,716156463526002742),(1109,9298167906338033598497),(1110,309519165923789313519502458912),(1112,7084252339176946802713),(1113,87421711663243),(1114,96217939026059),(1117,96217938968721),(1119,8412728729038313152669),(1121,1121502422705234089),(1125,136903225057464),(1126,127004197077022),(1128,810742502202212376),(1129,1026919682631098536),(1130,927840490828922958),(1131,241),(1135,702645114417979425),(1137,8265069192108837552161),(1138,54408008319310178454085665),(1139,1035926881885814886),(1143,16711983320),(1144,106115489980561),(1145,106115489964177),(1146,6936682921528617214091),(1147,1288112508703596570),(1148,96217939001489),(1150,1026944420635943057),(1151,136902151151773),(1153,309514329630138465305336471574),(1157,1121528813669064924),(1158,1026944424863801489),(1161,1121521666642018508),(1162,9187505493132288057501),(1163,1121521666642018461),(1169,231),(1173,6789217056979600720008),(1174,7674552679528794251400),(1177,995412625906122888),(1180,7969952807728763314312),(1182,1080962878159519856),(1187,8043645193034236928064),(1192,15436283928),(1195,711654513232846881),(1198,136902151053457),(1200,76170370100764090078830625),(1208,1026944424058912921),(1209,1026944424796692625),(1216,8634085138376321482785),(1218,8486367051903113371681),(1219,58034269170230913495998497),(1220,7674750842310646415500),(1221,12550758539),(1224,47153494035810483368894497),(1227,136904567431383),(1232,44131105699797613446176793),(1233,136904567160984),(1234,123709823836313),(1239,15436562490),(1241,10671595659),(1243,124526480426531339891343440),(1244,10671497359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c2054c67105a1 0x2a433888870722 0x5ac2e5816d0b5e 0x17a413381070872) (w 0x1902054c02d0c0a 0x18140b685af07d6 0x74a0b8c5e9005a 0x3cc07b80f91146)) (q (w 0x167419281710492 0x5b42e585af0152 0x99c016860502d6 0xb62f48671020e) (w 0x1c8c33a849b09dd 0xfb40ff80950afe 0x243443d8393066a 0x1b7421c835f0cee))) (q (q (w 0x172c4b9867d0502 0xbc0b786050302 0x62433681850b5e 0x19c42f4802d0cc6) (w 0x25c01e861e8153 0x243449988a900d6 0x19c44b986dd10f6 0x181401781810b96)) (q (w 0x19b40c285af02de 0x17a401686630312 0x6042e582ad0152 0x6142d7816f0c0a) (w 0xf62f4802d0cc6 0x2a6166839305f1 0x16b402488650c81 0x2a404a808b1152)))) (q (q (q (w 0x5bc302890d102e 0xf433881890cda 0x6142d780230052 0xb433181810b96) (w 0x3c415440f98bd2 0x19b44b980f910f6 0x19c40c285af0312 0x5bc30281810b96)) (q (w 0xbc2f4802d0cc6 0x189443080fa81e3 0x172c03580711152 0x18140c285af0302) (w 0x17a4016866302de 0x221a07cc0f1007a 0x262083c6f904c2 0x3c407c810709fe))) (q (q (w 0x172c2d7890d007a 0x6240c081850cda 0x19c42f4802d0cc6 0x1674117843a805b) (w 0x6d43dd8662807b 0x198a078c0fb1152 0x4e4451854d036a 0x14401e80f1017e)) (q (w 0x19c404c809f00b6 0x57c0da403d805a 0x2f415986250cc6 0xb402881450272) (w 0x6d415d866281e3 0x14407880fb1152 0x221a049c093005a 0xc84049859d1272))))) (q (q (q (q (w 0x228a049c02d0ce2 0x87445440f1852a 0x7740788663036a 0x19c408180fb0df2) (w 0x4f40b240f9805a 0x2fc4518663036a 0x24c04b88fd01f2 0xf60168671007a)) (q (w 0x1c603580710c49 0x198c15987330fad 0x23405e8071036a 0x19c401688fd007a) (w 0x3e600c8624811b 0x3ec083c043015e 0x19c4049808d03a2 0x1672046c03d005a))) (q (q (w 0x3c40a54093853e 0x33a078c02d0142 0x3c404282b30e66 0x2bc04981b50cc6) (w 0xb433888a90c4a 0x3ec00c8103011a 0x12b40a64085807a 0x1bc023804301c6)) (q (w 0x214004806b00a2 0xf401680fb0032 0x24e0368640810b 0x198c078c8fd0369) (w 0x19c402880a11146 0x2f403880bf011a 0x23601e802d010a 0x23431280730c81)))) (q (q (q (w 0xb401e8085017a 0x1f5c0e98152807b 0x19c4124824f1146 0x1ce07b80f3005a) (w 0x25c04c8357043d 0x21c11c8256810b 0x14b408981610296 0x3c4043c0f701e6)) (q (w 0xf4016802f0ce2 0x8e4326408d8cc6 0x2840a98113838e 0xd744438413034e) (w 0x4f6166802d0ce2 0x21437c81ed03b9 0x22ec03880970132 0xb34046813d036a))) (q (q (w 0x3dc079802d0ce2 0x59a046c663007a 0x16740da808700e2 0xb40178671011a) (w 0x21e331803d01e6 0x16c2ce82a90369 0xb43388663010e 0x1ca043c03d01e6)) (q (w 0xb404387e100b2 0x57c3124073807a 0x22a407e80bd0272 0x3c4016805100e6) (w 0x19c402c87e10cc6 0x25a043c03d005a 0xa940e3811f01f2 0x54c05782390c9a)))))) (q (q (q (q (q (w 0xd7420781a7029a 0x236016802f0ce2 0x22a2078c1ed0549 0xaac04681b50f8a) (w 0xf40758087005a 0x25c083814a811b 0x92412788a30fae 0x282079c0eb005a)) (q (w 0x221c0a581a70226 0x18940da80af06ba 0x3ac01686711152 0x21c0798663011a) (w 0x6600c8093007a 0x22d40a581ed0109 0x6d445480d50c66 0x6404b8099110e))) (q (q (w 0x3ac0798663011a 0x21c01e802d0ce2 0x221c0b381b48033 0x30404386710132) (w 0xb4039801901fa 0x9640e380a0810b 0x1c40da835d110e 0xf433882ab010a)) (q (w 0x2f4060823b010e 0xb4039801901fa 0x93c4518544810b 0x6411d80850cc6) (w 0x66016803d00e6 0x14bc05e80110299 0x198c0da80d700e2 0xf601686710fae)))) (q (q (q (w 0xb4c312804503f1 0x19c40a580c1017a 0xf42234045805a 0x1dc07f814d05f2) (w 0x6d403880d1017a 0x1143eb866304b2 0xf60168671035a 0x11633185e70369)) (q (w 0x193405f814b052a 0xaca01ec02d007a 0x6d433187d7090a 0xac016803d0c66) (w 0x20c04480290046 0xf34022403d8032 0x23f400c8089007a 0xb201ec02d0ce2))) (q (q (w 0x592022c67111fa 0x1f5c33181b50c66 0x640148023005a 0x22a2038c045007a) (w 0x18cc0b080e911ea 0xf400c8023005a 0x1eec159407380e2 0x1cc0da866301de)) (q (w 0x20e00c8071008a 0xf3a042c8f30fc1 0x19c404280ff0152 0x2743cf88a2810b) (w 0x21400884bb0692 0x19b4302838f007a 0x1cc0da866300e2 0x19c40168591008a))))) (q (q (q (q (w 0xf604180190056 0x16c02c87e105f1 0x198c0168671007a 0x20c0228073036a) (w 0x3d445182b2807b 0xaca041c02d017e 0x54c02c808f0fc2 0x6d43318083007a)) (q (w 0x64022807100e6 0x9bc3eb4019805a 0x116016803d856e 0xa640a981ef0571) (w 0x11601680450fc2 0x19b4038c6dd0869 0x16bc02286630322 0x22d432040458032))) (q (q (w 0xbd407e88a900e7 0x19b413f83c90e32 0x19c433184b30322 0x11400c85af005a) (w 0x2163a586408107 0xbd408180878fc2 0x64041802d06c6 0x11418e86710df2)) (q (w 0x40c3ba87e08113 0x22415f836105ea 0x1be40418019005a 0x226022831d0ce2) (w 0x1dd4326889f0e59 0x22a2046c02d0f3e 0x181407e857300f6 0xd940bd82f50caa)))) (q (q (q (w 0xc74016802f0cda 0x16bc33886f9011a 0xb4338808910ba 0x22604180450032) (w 0x1892046c41312e1 0x1d643ca86330ea6 0x234336817b0c0a 0x16bc33880450112)) (q (w 0x1812047c02d0032 0x234336817b00e6 0x19c401680450112 0xf3a049c0190b5e) (w 0x3f449982530022 0x113c00a865501f6 0x24c454862502ce 0x5ec3028759011e))) (q (q (w 0x20c044808d0cda 0xb40178671008a 0x190200ac0190b5e 0x5405e86250f1a) (w 0x1160168073005a 0x10d40a48087056d 0x18140bd866d0966 0x5400c85af008a)) (q (w 0x3dc01e4073805a 0x6402284b300e6 0x1ac200ac02d002a 0x19c400cc48d06ba) (w 0x1ac2022c02d007b 0x1ce0168671117e 0x1b94041c49b0ce9 0x160c017867d0956))))))) (q (q (q (q (q (q (w 0xe0c1cf40878b32 0x130c0438677108e 0xbc33e86710a06 0x21e2cc8437066a) (w 0x221403988490d61 0x19c401682b90fae 0x172c2d7818b0cc6 0x9ec0cf4089802a)) (q (w 0x19d424088210f3a 0xfd41f986e50936 0x19bc2c18599010e 0x62c33186650c46) (w 0x19c4016805f0cd6 0x19ec0dd802f0cfa 0x5cc3028437066a 0x73a043c0150b96))) (q (q (w 0x14e4065863300c6 0x126c35883af0942 0x135c04386730aae 0x10dc19a80890cee) (w 0xfc433d80730f96 0x1f5c14388850cc2 0x198c15c82bb04ea 0x181402f866b0316)) (q (w 0x542e585af02e6 0x1f5a039c671005a 0x1cc01687c30a6e 0x1142d7818b0cc6) (w 0x1932043c0150b96 0xf0413f84730a6e 0x198c0398087078e 0x19c402285af0316)))) (q (q (q (w 0x11600a85cb005a 0x10e420680850381 0x1ee432680150936 0x1eba039c02d008a) (w 0x9fc2cd883905e6 0x1e7421a858507da 0x11c43314085866a 0x542e5817502e6)) (q (w 0x1cc0428674810f 0xbc21c81ff0cfa 0xbe0228671005a 0x10d401783590ced) (w 0xbe022802d0ce2 0x50c105801107c5 0xd2c33187c30fae 0x16bc13f84010316))) (q (q (w 0xbc41584350872 0xb433880870c0a 0xbe02280150b96 0xd2c039c0110d61) (w 0x10d421c827f0802 0x216022802d0ce2 0x198c15c88850fad 0x19c441585af0316)) (q (w 0x21400a85cb005a 0x19ca017c045005e 0x19ec26b8045814e 0x6342d788a30a96) (w 0xbc336818f0cc6 0xbe01680150b96 0x63c33182950571 0xbc00a85cb005a))))) (q (q (q (q (w 0x6343dd85ae810b 0x542e5818f0cc6 0x1352042c66d010a 0xb43df823d0466) (w 0x16ba017c641005e 0xbc331818b0032 0x542e5802d0ce2 0x46438a4015810a)) (q (w 0xb625086e48033 0x1d2c23288790575 0x804331864111fe 0x1984277849b0cea) (w 0x543388633022e 0x19dc25c867d0f7a 0x1be41a9831f0642 0xf2c1db87a90782))) (q (q (w 0x245c19a803d0b5e 0x112017c6710ffe 0x44022c64b09c2 0x640178435122a) (w 0x10d200cc6710ffe 0x245c2c6802f90be 0xedc02240858ce2 0xe643b94045886a)) (q (w 0x44088864b062a 0x1141f684010cd6 0x214333837d067e 0x6430280150cee) (w 0x11601e85af0cc2 0x216022849509dd 0xb12043c4010021 0xedc043888d097e)))) (q (q (q (w 0x125c0228671010a 0xb62022c7ff008a 0x2163388915010e 0x1c4042802d00e5) (w 0xb6022867103c2 0x138415180830ce5 0x21c19f864b009e 0x19c4207891504e6)) (q (w 0x172c2d780190c0a 0x126c33940718cee 0xa8c2ad867505ae 0x324032833f0a56) (w 0xf04325804f04e6 0x1ffc0388435076e 0x6430280150cee 0x784335803d0b5e))) (q (q (w 0xb42e580450ce2 0xd64338890a8033 0x663ff80190ce2 0xb637283b709dd) (w 0xf6124824f0015 0x116318817b001d 0x13e4d985330541 0x1a32032c18f09a5)) (q (w 0x19623180651162 0x1c62dc818710dd 0x14ba039c4030835 0x133c1a7853f0162) (w 0x1f4433884a88107 0x85404d4085851a 0xcec19e86770b5e 0x1dac21640898ce2)))))) (q (q (q (q (q (w 0x12da046c0150112 0x23433683ff1226 0xbbc33380470082 0x1324266862505aa) (w 0xbfc28e808509ea 0x120c3e882d307da 0x8dc146848f07ce 0x110c041834f0456)) (q (w 0x14443e840858ce2 0x1e9425b83fd03ca 0x132c1a7828d076e 0xbb422f8140811b) (w 0x132c217867b07a6 0x36400e84c9011a 0x20c1f3812f05f6 0x7614683ab0ce2))) (q (q (w 0x7433e864307f1 0x1e4c2f481050c0a 0x31c00a889307ce 0x19b41d6828d0756) (w 0x19c404184c9011a 0x18942a88084803b 0x1f4442784f50a86 0x20c1a7822b051a)) (q (w 0x2641be408f8ce2 0x18c1d587a7002e 0x540ab8159018e 0x15b409685270c0a) (w 0xc9427a83ad0856 0x4bc21282fb063a 0x12dc04781050246 0x19c4041828d002a)))) (q (q (q (w 0x24e26283ed084e 0x15dc175834d11ed 0x19b4049842b080e 0x181427a83ad011a) (w 0x54097812d05f6 0xfb43388083051a 0x117c13b80848127 0x14bc1858021003e)) (q (w 0xa34262808f0ce2 0x189402682c0803f 0xd3c115808f003e 0x7e26286710106) (w 0x7e00f81050125 0x19b418d80890fbd 0x23438082d30cce 0xb8c00b83ad0996))) (q (q (w 0xbec27384f505be 0x7417f812f05aa 0x20c00f854107ce 0x19c400a834f046e) (w 0x6cc3204017851a 0x12042804017802e 0x166c2b88785032a 0x21ac318401d8ade)) (q (w 0x1d0200fc07900fa 0x26443144021841e 0x18c40c88628809b 0x9407d4079801e) (w 0xadc12082a6804b 0x21604581e680fb 0x1ab2044c1250001 0x239c19c84e1132e))))) (q (q (q (q (w 0x6bc0d581b11246 0x23647c80008117 0x86a047c3b91065 0x24e0d885470d5e) (w 0x1b6c47783bf1345 0x19c427284db0d5a 0x119c26f80928137 0x19c40d781ab0362)) (q (w 0x1c2421440938136 0xcec1f783ad0602 0x1a8435a88ef0da6 0x212c1b384fb098e) (w 0x138c10d86ad0db6 0x112c26f84e509b6 0x24c31f867108a2 0x1b5c0d881af0356))) (q (q (w 0x24c24c86528127 0x24c04586c28127 0x24e4c386308117 0x26e03783490665) (w 0x532050c4390715 0x26a025c0410096 0x11429a409b8116 0x12e0258368808b)) (q (w 0xc14020898905a5 0x22c1a4806f0136 0x1be01c89ae8083 0xd1c21c83850265) (w 0x1ec459409b8116 0x1984481867c80f7 0x181400a866d0cd6 0x114c420839e814f)))) (q (q (q (w 0x4840088131053a 0x2a61d983bf023e 0xa5414c84570015 0x22c37e80570296) (w 0x38c1ce80ed0152 0x2a60e6800301be 0x2057c1c90575 0x3bc05740b183fa)) (q (w 0xda057c00301be 0x2bc15b80378116 0x2be00180df01de 0x2bc08180550079) (w 0x22c054800301be 0x2be14982b280ab 0x32602b831102a1 0xacc057845b0015))) (q (q (w 0x37c02a80bf01d6 0x37a02ac08b0006 0x15401b800308ae 0x70c0e480b080ab) (w 0xdc09d803d0206 0x22c02480430532 0x93c22d82b2806f 0x81c01e82b6815f)) (q (w 0x4045800310ca 0x10c0248037015e 0xc06f80a900aa 0xf6045848c806f) (w 0x1bf202ac08b05a5 0x22c09940a98116 0x2c604587a4815f 0x2a006c08b0019)))))))) (q (q (q (q (q (q (q (w 0x22c003400b8116 0x32e045884e800f 0x1642068c08b037d 0x22c1e240d58116) (w 0x3ae045851a81c7 0x14f2076c08b0ab1 0x22c23240ef8116 0x3d6045888681e7)) (q (w 0xbaa07bc08b10f1 0x22c29740f98116 0x44e04588d2820f 0x9fa092c08b117d) (w 0x22c1ab41338116 0x4f604581d08273 0x97a0a0c08b1055 0x22c01f41438116))) (q (q (w 0x51604588a4807f 0xf820a4c08b0691 0x22c051415f8116 0x33e04580ce8147) (w 0x244a030c08b00c1 0x22c1d3416b8116 0x5be045830282db 0x17a0b8c08b0419)) (q (w 0x22c017405f8116 0x20e0458082805f 0x882045c08b0cb1 0x128c34d41758946) (w 0xc620c4c64709c6 0x624332419586de 0x67e21283128313 0x19e033810f02b1)))) (q (q (q (w 0x1d8a087c0f50ff5 0x520acc6890892 0x5cc30441a789c6 0x5e60bc85cd0b62) (w 0x5cc366803d0b81 0x5ce30e85ff02ee 0xd8a07cc0d301f1 0x232c23f80f5015e)) (q (w 0x94c27684390f92 0x106439c41ab8796 0x6be1ba80ba835b 0x8c20d8c1890a25) (w 0x6240eb41b58312 0xde00480368313 0x21b20ddc42704d9 0x2401d41bf8022))) (q (q (w 0x19f410085ae8077 0x19dc33a86630cc2 0x70e04184ee8383 0x20a0e7c28d07cd) (w 0x47445541d188de 0x1d3c1d2873d0772 0x15740b985e10086 0x139c14681070086)) (q (w 0x1cf401182bc83a7 0x35408e85c10a82 0xee436688ab02f6 0x41c2a487cf0152) (w 0x178430e828d03a6 0x57c49541d382e6 0x25c10b82110c7e 0x170434c802300b6))))) (q (q (q (q (w 0x1b34455817b02fa 0xee43e441d78c3a 0x1cf4109805503ae 0x75e0b985e10976) (w 0x2f40a98733019d 0x127422184b6819f 0x16c067801105c2 0x5ec0be85c10d32)) (q (w 0xee41df86cd1156 0xdd43e783a500aa 0x12ec30e81d7019f 0x54e0e981730bc2) (w 0x178425d80cf0c39 0x105c2e040cf82e6 0x6c1dc86cd02f6 0x74c0a980cf0e7a))) (q (q (w 0x33e30e81730bc2 0x181a0a9c46d001d 0x1a620b9c67f02fa 0x40a0bdc61d02fa) (w 0x19fa071c25501c6 0x1422081c68b0222 0x8ea0e9c209040e 0x18b20ebc0d90046)) (q (w 0x1f1440f873d07de 0x520ecc5330db2 0x1eac43441dd8a1a 0xfac00041e18dd6) (w 0x1bac4ab81e103cb 0xa1414188e483c3 0xac20f3c95d0bd6 0x1eac0898683022e)))) (q (q (q (w 0x25740c181e711fe 0x1cd44db411383ba 0x7642b5833b07b6 0x28c24d893d0e7a) (w 0x23fc12e806f11ae 0x41408c85330c5a 0x1eac3e288d5011a 0x7340c6801511fe)) (q (w 0x774089895d103e 0x8444dc8822811b 0x8443788f303e6 0x60c0ee895d103e) (w 0x22cc28a4021811a 0x21dc000408d82ce 0x8446f8533011a 0x5dc0ee81e1031a))) (q (q (w 0x1bac1968021884e 0xc1c46f40a3884e 0x10c01d4113884e 0x6c46881530532) (w 0x1d4046853303d6 0x84051811311fe 0x1ec03f81528077 0x10a440d856c80f7)) (q (w 0x4fc0d685d312c2 0x58c1b382b7020a 0x54c28a874f01ee 0x32c061863d00ba) (w 0x23fc01d83ad0762 0xcf421382af0022 0x14cc046807b0b9e 0x28c08980750b4a)))))) (q (q (q (q (q (w 0x91c25840218042 0x84286403b8fd6 0x5d40004021802a 0x4943de40218042) (w 0xff4008405d875e 0x143203ac145086e 0x21c21a407b876e 0x10d40b6843880ff)) (q (w 0x1ec00084a50042 0x1302010c021002a 0xd5407a80b106d6 0x26c197407580ea) (w 0xee421c843502da 0x1432046c02100f7 0x794010801504a6 0x1f643cf80208137))) (q (q (w 0x1a051c08d0136 0x9606c815f004a 0x112061c1930f1d 0x1f6401080d3006e) (w 0x8201bc08d0136 0xdc046809b0186 0xef406c80268187 0xef417783a8804f)) (q (w 0x93c061800081ef 0x26c01080f70062 0x74c0004031806e 0x94c26d83ba8187) (w 0x5401b803101f6 0xc6046809b0042 0xc405180f30001 0xc401282990572)))) (q (q (q (w 0x26c01087d90146 0x2c0224025811a 0x30c1594031800e 0x2f405180310532) (w 0x26c01087d9004a 0x115c0104037811a 0x1fc40184037806e 0x9405e8037049e)) (q (w 0x26c05187d90042 0xdd41d54025811a 0x1c743ca8331001e 0x139c008403181ae) (w 0x10642a940378102 0x3ac1ba8631030e 0x1e5419880310756 0x1ec38f871d0086))) (q (q (w 0xc6010802501ae 0xdc09681b30105 0x1c7402180310022 0xc601280210e3e) (w 0x5d40fd883b00e1 0x1d0c22e8001040a 0x9438e807b0062 0x93c43f40318042)) (q (w 0x36056800d0e5a 0x9406b86b70061 0x35c35b40318042 0x6740cd8386806f) (w 0x206210871c808b 0x113415b813b0f1d 0x340d0863100e2 0x1ec38f871d0086))))) (q (q (q (q (w 0x9404080d7006e 0xe341cf400d8042 0xdd405a843d077e 0x10c040800d0346) (w 0x94018871f0e3a 0x122c278400d8042 0x8fc07f80fb077a 0x35c38e8741056e)) (q (w 0x8412481a9004a 0xc8404b400d801a 0x10840b34021813e 0x5fc2f6402581ba) (w 0x262018c5210b62 0xbf2038c05b082e 0x16402a800705be 0x10e4284405980b6))) (q (q (w 0x284012800d03d2 0x28202dc025001a 0x9a03dc025001a 0x9e21d8133028e) (w 0x40407e80c100b1 0x9c284802303ae 0x3402d807b01b2 0x10e41b44027804a)) (q (w 0x9e012800d004e 0x1a0202cc9850d89 0x8c038405b82e6 0xee405483690a12) (w 0x9e0138025001a 0x294038c03d02f1 0x34013838b00f7 0x4cc21a4027804a)))) (q (q (q (w 0x5e428480130772 0x9c17a8025001a 0xe2c01e80a48103 0x340408023011b) (w 0x3403d4023804a 0x6fc1d14081804a 0x2bc21a84010266 0x3f401380050182)) (q (w 0x8c04083b901b2 0x9c0628434804f 0x3641dc823b01fa 0x1601180050102) (w 0x4040e380c3000d 0x84c02a802103ae 0x36407e80c10036 0x14241b4838b0046))) (q (q (w 0x1e0128005001a 0x1c00dc3bf06fd 0x9400680050716 0xdcc08e83e4800b) (w 0x1c1f48092800f 0x1e0068369000a 0x12b2010c4790001 0x1404981cd0242)) (q (w 0x8e003800d06d2 0x2f406a80a91115 0x1024011802581a6 0x14241b4838b000e) (w 0x1cc0674007801a 0x240698373023a 0x2600683690716 0x2011c17b0d99))))))) (q (q (q (q (q (q (w 0x154015809702e2 0x11c18480bf0182 0x24c20580510096 0xe2c00280090046) (w 0x1c006850906d2 0x54405f80f08013 0xba4298805102b6 0x1540158099012e)) (q (w 0x11c18484050152 0x14241b4838b00a2 0x92013c4fd001a 0x8d409b40258812) (w 0xdcc05d8025029e 0x140138093017a 0x3428483690716 0x474049402589fa))) (q (q (w 0x1c00480250242 0x1e002800d06d2 0x1c400384011349 0x1182004c007001a) (w 0x1e0038009001a 0x26200805f0869 0x9621a816f0871 0x50c44b85210c51)) (q (w 0x941d780b10116 0x35c0048769000a 0x1ada004c00d02c6 0x604012c00f102a) (w 0x4640938553030a 0x1400680090256 0x92004c28d0ed2 0x18c43148191031e)))) (q (q (q (w 0x243b48005001a 0x9600389b3000e 0x584035804d0c61 0x94032847d01ae) (w 0x243b48005001a 0x1343244025800e 0x24012812b0232 0x1400680070ed2)) (q (w 0x19401b847c800f 0x960278009801a 0x59c299801f0001 0x91200fc009001a) (w 0x7c00680d70376 0x7e00489b3004a 0x26404e81c90065 0x142998078804b))) (q (q (w 0x2400f89b3001a 0x7e017807e8013 0x172013c0310591 0xbe1dc811500ae) (w 0xb0c01789a10c51 0x104c299843b0772 0xb0a017c005001a 0xc600683b90062)) (q (w 0x10e2013c00d004d 0xbc0a240318062 0x21438e402f8062 0xb2440a83b90e3e) (w 0x3c0d281a10316 0x14cc002800d0c52 0x23a007c02f1366 0x58c0218135016e))))) (q (q (q (q (w 0x3c01380d70e3a 0x962007c009000e 0xdb407f8029034a 0x3d441983890646) (w 0xee427b8005001a 0x9e1dc843901ae 0x6042a98087086d 0x1400680db048a)) (q (w 0xbe01386b70592 0xed4058831b0049 0x1dc1738439000a 0x21ba017c027005e) (w 0x68c0d081810282 0x140068629034a 0x2c416489b9038a 0x24013802f06aa))) (q (q (w 0xfc21a4027801e 0xd54058835b0946 0xbe004800f0002 0xed405880530049) (w 0x1ac00282510872 0x941a8802e804b 0x26004800f004e 0x24006803d0199)) (q (w 0x4c1dc801e801f 0x2400781790027 0x126c4c0400f801a 0x1449182e4803f) (w 0xefc275402585d2 0xe2c26d8199004f 0x6c1c5402f801a 0x6e004800f001a)))) (q (q (q (w 0x5c404a824d114d 0xc0400f81968063 0x41402483dd03fa 0x25c01480e9029a) (w 0x238c1c5806d0062 0x7e284836900a2 0x18641bd85251199 0x75410185188067)) (q (w 0x89c4c081df0362 0x99424d8243044a 0xd34291833704c6 0x1b24000801f0ad2) (w 0x5f4088862f0d82 0x66401182790066 0x6fc26d806f005e 0x238c0038745066a))) (q (q (w 0x24c46b8035002a 0xea4063805b000a 0x3c00d83a106ce 0x7e012800d0012) (w 0x6c00f80d30751 0x24007838b004a 0x2dc1d2401b801a 0x24402a831d029a)) (q (w 0x2f406983971116 0xefc00d8762803f 0x24006800f0716 0xda41c5801f004b) (w 0x24006800f0a12 0xfbc0ac8022803f 0xc7c24d89810a0e 0xb5417482e500aa)))))) (q (q (q (q (q (w 0x238c3a2805b066a 0x6c30480070d1a 0x340028009001e 0x126c29289808067) (w 0x25c074813104ea 0x57400080630062 0xfbc2d38569069a 0x16c3b1802f0046)) (q (w 0x40c34688e30e8a 0x6c09c86950c12 0x1400f809300a2 0xe2c00a850906d2) (w 0x440068009001e 0xd9c1d480c7000e 0xe401980250742 0x24007801500b6))) (q (q (w 0x11fc3b1401f801a 0xecc008836b072a 0xe2c1b4801b003e 0x24003800d001e) (w 0x9442844007839a 0x10e2007c00d02f2 0x340048381000e 0x6c1dc83808037)) (q (w 0x3c0468009001a 0x3e0038009001a 0x3428f81a700b1 0x248c0078009000e) (w 0x1474023892c800f 0x3e406a80930056 0xa340e784830fa2 0xda41c580050246)))) (q (q (q (w 0x26003800d0a12 0x115408d80bd035d 0xe2c00380050126 0x82002c00d06d2) (w 0x1c2848005023e 0x52a007c00d06d2 0x1200dc0bf0516 0x4f200fc0071316)) (q (w 0xc3c0e381490182 0x860148099012e 0x30402082db00a9 0x5440a580c90022) (w 0x11c010800b051e 0x131c00d801f001e 0x24002811f00a2 0x14241b4838b000e))) (q (q (w 0x39403d4005801a 0x12004c00d000a 0x4c00680cd007a 0x3400280090592) (w 0x189a002c0070112 0x14cc3e286250166 0x12e2003c089103e 0x128c0de4009890e)) (q (w 0x7417b400b8002 0xa6c0f882b8801b 0x19d42358676801f 0x4e33386610bd2) (w 0x15b41ec88250fc5 0xfbc29485270eda 0x7600880268037 0x7e18083ef05b9))))) (q (q (q (q (w 0x2600480cb09d5 0x9e41f781b71061 0x241ef8489062e 0x18dc4d784ef0022) (w 0x8649187ff0926 0xf7c18b88a1003d 0x440558039037a 0x13bc46b89af0886)) (q (w 0x248c3ff80210c6e 0xa4200fc9230442 0x86146847b01a2 0x23c2011c01709dd) (w 0xdd40dc40258fae 0x70a013c42f09a2 0xdf2014c9230886 0x230c2f48025094a))) (q (q (w 0x1c14372827504fa 0x12d449184ef0036 0x19ac00081750cfa 0x12941ef401b8052) (w 0xfbc491801b115a 0xa4335800102ea 0x6e33b800b0cfa 0x166c2b681b50fc5)) (q (w 0x14a429383430682 0x6c0638157014e 0x55433e83ef0902 0x19bc00081750016) (w 0xa425a866b0cee 0x248c386867309ba 0x6c21980268037 0x248c22186e509de)))) (q (q (q (w 0x13ba00dc92300de 0x248c00d8005800a 0x1ba00dc001093e 0x126400d40259246) (w 0x6e49189af0002 0x248c013c0250045 0x6c03780188053 0x1d4277402b9246)) (q (w 0x6e0e689230036 0x9433581090ccd 0x73401484c70036 0x10fa00dc8d70056) (w 0xa6268842f0172 0xae3f5824f0075 0x14142cb81cb1109 0x2242017c02908ee))) (q (q (w 0x11ec0178459001e 0xac326400f8052 0x19ac3a187370bfa 0x136432580170022) (w 0x1984219800f0cf6 0x19b433b800b0cce 0x15cc1938724801f 0x13a444440298b0e)) (q (w 0x4c014866b07de 0x19dc450800f0cfa 0x6c30286670cda 0x9426388d70016) (w 0xedc030400b839a 0x58c0708164801f 0x1f427984350652 0x161c21f851706e2))))))))) (q (q (q (q (q (w 0xa62218083094e 0x2015c0ef0001 0x5400540019186 0x3c234400b804a) (w 0x9437286730016 0x42c1fb80e6801f 0x6ac33380290cd6 0x642f4866104fa)) (q (w 0x19d433b800f0cfa 0x9400d8605098e 0x235c0e6800b0dca 0x84008400b9246) (w 0xd140e040098012 0x9433b800b0b5e 0x195c43684ea801f 0x7c49180228033))) (q (q (w 0x9400586630c0a 0x1c009401b839a 0x734012867d001e 0x110c05540078036) (w 0x9400b80110012 0x1c4918009839a 0x19b416c87ff098e 0x440874007804a)) (q (w 0xf0c0e0400f8596 0x13bc0088009001e 0x1c012800b098e 0x1e3728027039a) (w 0xedc14684c10ff5 0x5449180068013 0x974003c8d7004a 0x3e32780068017)))) (q (q (q (w 0x92c144800108cd 0x11540034001800e 0x5609780068027 0x1a00dc123000d) (w 0x9a4003401f84d6 0x9613880068047 0x1a013c1db000d 0x8ac00340299316)) (q (w 0xc61478006805f 0x1a019c601000d 0x2c0c44035907e 0xde40e80068017) (w 0x4a2003c089000d 0x734277834f003e 0x7e26384430052 0x74411b850b0089))) (q (q (w 0x843724029851a 0x1112010c1cd09de 0xa34014822d098a 0xad2014c23709f6) (w 0x1f443fb802309e6 0x3c015819f058e 0x3b417780e2801f 0x32c02a80310992)) (q (w 0xc06f8777033e 0x4a408381cf0fa2 0x32001c28d004a 0xc5c0de869109f2) (w 0x13cc11084e307be 0x5400984f5075a 0x65400780030036 0xd3c27d82370052))))) (q (q (q (w 0x86400b828d03a2 0x73400f84c70886 0x235c00284ef0042 0xd401380008007) (w 0xcc0b489468003 0xbdc18087130aee 0xf7c0de863712a2 0x104401b8275075a)) (q (w 0x74008853b03ea 0xbc1b380190432 0x110c268847b085e 0x435481cd098e) (w 0x14ea000c0030dca 0x124401180190022 0x110c00084d1085e 0x1b9400181cd098e))) (q (q (w 0x4340f1800a8003 0xcac3ed847500d2 0x155c39a85a300ce 0x22b42bb856d069a) (w 0x120418083ef085a 0x6f418b86370676 0x1aa4263848907be 0x140018001039a)) (q (w 0x13ba000c8d70442 0x10d2000c001000e 0x5b40b540038022 0x7342778009097a) (w 0x13ba002c0010dca 0x400281cd0006 0x4918001005a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h80 h91 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1198,Z2359,Z3962⟩,⟨Z349,Z1516,Z2755,Z4056⟩,⟨(R Z616 u80 80),Z1866,(R (R Z3199 u61 61) u64 64),(R Z616 u80 80)⟩,⟨Z789,(R u34 Z2131 34),Z3823,Z789⟩⟩,⟨⟨(R u65 Z130 65),Z1231,Z2379,(R Z3982 u23 23)⟩,⟨(R Z405 u80 80),Z1546,(R u127 (R u119 Z2849 119) 127),Z4107⟩,⟨Z653,(R u98 Z1944 98),Z3335,Z653⟩,⟨(R u82 Z901 82),(R (R Z2217 u111 111) u123 123),Z3879,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),Z2525,(R (R Z4017 u23 23) u91 91)⟩,⟨Z498,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4133⟩,⟨Z706,Z2025,Z3591,Z706⟩,⟨(R u82 Z998 82),Z2261,Z3917,(R u82 Z998 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1469 u31 31) u61 61),Z2647,(R Z4034 u91 91)⟩,⟨(R Z562 u91 91),Z1789,(R u63 (R u59 Z3035 59) 63),Z4154⟩,⟨(R (R Z772 u80 80) u111 111),Z2059,Z3704,(R (R Z772 u80 80) u111 111)⟩,⟨(R u18 Z1077 18),Z2309,Z3939,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2364,Z3966⟩,⟨Z385,Z1530,Z2788,Z4068⟩,⟨Z622,Z1887,Z3223,Z622⟩,⟨Z793,(R u98 Z2152 98),Z3830,Z793⟩⟩,⟨⟨Z184,Z1268,(R (R Z2456 u47 47) u64 64),Z3988⟩,⟨(R u1 Z426 1),Z1552,(R (R Z2880 u55 55) u64 64),Z4112⟩,⟨Z658,(R (R Z1979 u47 47) u55 55),Z3462,Z658⟩,⟨(R u82 Z907 82),(R (R Z2221 u111 111) u123 123),Z3897,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1432,(R u34 (R u18 Z2561 18) 34),(R Z4022 u23 23)⟩,⟨Z518,(R u98 Z1736 98),Z2992,Z4137⟩,⟨Z716,Z2041,Z3615,Z716⟩,⟨(R u82 Z1008 82),Z2267,(R Z3922 u23 23),(R u82 Z1008 82)⟩⟩,⟨⟨Z318,Z1479,Z2681,(R Z4039 u91 91)⟩,⟨Z593,(R u98 Z1826 98),(R u59 Z3073 59),Z4158⟩,⟨(R (R Z776 u95 95) u111 111),Z2088,Z3741,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),(R Z3944 u91 91),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1222,Z2369,Z3972⟩,⟨Z392,Z1535,Z2805,Z4073⟩,⟨Z634,(R Z1900 u97 97),(R (R Z3227 u125 125) u128 128),Z634⟩,⟨Z797,(R u98 Z2160 98),Z3849,Z797⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1306 18),(R Z2461 u64 64),Z4000⟩,⟨(R u65 Z446 65),(R (R Z1630 u31 31) u64 64),Z2904,Z4122⟩,⟨Z667,(R u119 Z2003 119),Z3489,Z667⟩,⟨(R u82 Z914 82),Z2252,Z3903,(R u82 Z914 82)⟩⟩,⟨⟨Z275,Z1438,(R u98 (R u82 Z2587 82) 98),(R Z4026 u23 23)⟩,⟨Z539,(R u98 Z1742 98),Z2998,Z4142⟩,⟨(R Z721 u80 80),Z2046,Z3632,(R Z721 u80 80)⟩,⟨(R u82 Z1012 82),Z2273,Z3929,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,(R (R Z1497 u95 95) u125 125),Z2696,(R Z4043 u91 91)⟩,⟨Z600,(R u98 Z1836 98),Z3111,Z4164⟩,⟨Z781,Z2102,Z3761,Z781⟩,⟨(R u82 Z1115 82),Z2333,Z3951,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,Z2375,Z3977⟩,⟨(R Z401 u80 80),Z1540,(R u127 (R u119 Z2841 119) 127),Z4078⟩,⟨Z648,(R u98 Z1937 98),Z3323,Z648⟩,⟨(R u82 (R u65 Z862 65) 82),(R u59 Z2184 59),Z3873,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4009⟩,⟨(R u65 Z452 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2948,Z4128⟩,⟨Z702,Z2016,Z3496,Z702⟩,⟨(R Z967 u91 91),Z2256,Z3911,(R Z967 u91 91)⟩⟩,⟨⟨Z287,(R Z1442 u91 91),(R u119 Z2621 119),(R Z4030 u23 23)⟩,⟨Z547,Z1770,(R u63 (R u59 Z3024 59) 63),Z4148⟩,⟨(R (R Z748 u31 31) u47 47),Z2054,Z3682,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1046 u23 23),(R (R Z2299 u47 47) u61 61),Z3934,(R Z1046 u23 23)⟩⟩,⟨⟨Z340,Z1504,(R u119 Z2729 119),(R Z4047 u91 91)⟩,⟨Z611,(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),Z611⟩,⟨Z785,(R Z2112 u97 97),Z3773,Z785⟩,⟨Z1126,Z2345,Z3956,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1200,Z2361,(R Z3963 u23 23)⟩,⟨Z380,Z1527,Z2761,Z4058⟩,⟨(R Z617 u80 80),Z1880,(R (R Z3200 u61 61) u64 64),(R Z617 u80 80)⟩,⟨Z790,(R u98 Z2145 98),Z3826,Z790⟩⟩,⟨⟨Z172,Z1235,Z2380,(R Z3983 u91 91)⟩,⟨(R u1 Z420 1),Z1547,(R u127 (R u119 Z2850 119) 127),Z4108⟩,⟨Z654,(R u98 Z1948 98),Z3339,Z654⟩,⟨(R u82 Z902 82),(R Z2218 u111 111),Z3881,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1345 59),(R Z2537 u97 97),(R Z4018 u23 23)⟩,⟨(R Z509 u66 66),(R u34 Z1720 34),Z2965,Z4134⟩,⟨Z707,Z2028,Z3596,Z707⟩,⟨(R u82 Z999 82),Z2262,Z3918,(R u82 Z999 82)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z2664,(R Z4035 u91 91)⟩,⟨(R Z564 u91 91),Z1790,(R u63 (R u59 Z3036 59) 63),Z4155⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2060,Z3733,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z3940,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1213,Z2365,Z3969⟩,⟨Z386,Z1532,Z2793,Z4069⟩,⟨Z628,Z1893,(R (R Z3224 u125 125) u128 128),Z628⟩,⟨Z794,(R u98 Z2154 98),Z3831,Z794⟩⟩,⟨⟨Z185,Z1280,(R (R Z2458 u47 47) u64 64),Z3994⟩,⟨(R u65 Z434 65),Z1606,(R (R Z2881 u55 55) u64 64),Z4113⟩,⟨Z659,(R (R Z1982 u47 47) u55 55),Z3464,Z659⟩,⟨(R u82 Z909 82),(R (R Z2222 u111 111) u123 123),Z3899,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1433,(R u98 (R u82 Z2577 82) 98),(R Z4023 u23 23)⟩,⟨Z519,(R u98 Z1737 98),Z2994,Z4139⟩,⟨(R Z718 u80 80),Z2042,Z3617,(R Z718 u80 80)⟩,⟨(R u82 Z1009 82),Z2268,(R Z3923 u91 91),(R u82 Z1009 82)⟩⟩,⟨⟨Z328,Z1490,Z2682,(R Z4040 u91 91)⟩,⟨Z594,(R u98 Z1827 98),(R u59 Z3074 59),Z4160⟩,⟨Z778,Z2093,Z3756,Z778⟩,⟨(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z3945,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1223,Z2370,Z3974⟩,⟨Z395,Z1536,(R u127 (R u119 Z2834 119) 127),Z4074⟩,⟨Z645,(R Z1901 u97 97),Z3317,Z645⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),Z3854,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),(R (R Z2482 u111 111) u128 128),Z4006⟩,⟨(R u65 Z447 65),(R (R Z1653 u80 80) u95 95),(R Z2911 u128 128),Z4124⟩,⟨Z668,(R Z2006 u111 111),Z3491,Z668⟩,⟨(R u82 (R Z916 u66 66) 82),Z2253,Z3906,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z277,Z1439,Z2594,(R Z4027 u23 23)⟩,⟨Z542,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3004,Z4144⟩,⟨(R Z723 u80 80),Z2051,Z3639,(R Z723 u80 80)⟩,⟨Z1023,Z2275,Z3930,Z1023⟩⟩,⟨⟨Z332,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),(R Z4044 u91 91)⟩,⟨Z601,(R u98 Z1837 98),Z3113,Z4167⟩,⟨Z782,Z2103,Z3762,Z782⟩,⟨(R u82 Z1119 82),Z2335,Z3952,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,Z2376,Z3979⟩,⟨Z402,Z1541,(R u127 (R u119 Z2843 119) 127),Z4091⟩,⟨Z650,(R u98 Z1938 98),Z3325,Z650⟩,⟨(R u82 (R u65 Z864 65) 82),Z2198,Z3874,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1328 82),(R (R Z2487 u80 80) u128 128),Z4010⟩,⟨Z455,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4129⟩,⟨Z703,Z2019,Z3521,Z703⟩,⟨Z970,Z2257,Z3912,Z970⟩⟩,⟨⟨Z288,(R Z1444 u91 91),Z2623,(R Z4031 u23 23)⟩,⟨Z551,Z1777,(R u63 (R u59 Z3025 59) 63),Z4150⟩,⟨(R (R Z749 u31 31) u47 47),Z2055,Z3684,(R (R Z749 u31 31) u47 47)⟩,⟨Z1051,(R (R Z2300 u47 47) u61 61),Z3935,Z1051⟩⟩,⟨⟨Z341,Z1507,(R u119 Z2730 119),(R Z4048 u91 91)⟩,⟨(R Z612 u80 80),(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),(R Z612 u80 80)⟩,⟨Z786,(R Z2115 u97 97),Z3774,Z786⟩,⟨(R u119 Z1165 119),Z2356,Z3957,(R u119 Z1165 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,Z2362,(R Z3964 u91 91)⟩,⟨Z382,Z1528,Z2762,Z4059⟩,⟨Z618,Z1882,(R (R Z3201 u61 61) u64 64),Z618⟩,⟨Z791,(R u98 Z2148 98),Z3827,Z791⟩⟩,⟨⟨Z175,Z1236,Z2381,(R Z3984 u91 91)⟩,⟨(R u1 Z421 1),Z1548,(R u127 (R u119 Z2852 119) 127),Z4109⟩,⟨Z656,(R u98 Z1949 98),Z3341,Z656⟩,⟨(R u82 Z903 82),(R (R Z2219 u111 111) u123 123),Z3895,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R u34 (R u18 Z2551 18) 34),(R Z4019 u23 23)⟩,⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),Z2978,Z4135⟩,⟨Z714,Z2031,Z3613,Z714⟩,⟨(R u82 Z1000 82),Z2265,Z3919,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,(R (R Z1471 u31 31) u61 61),Z2671,(R Z4036 u91 91)⟩,⟨Z565,(R Z1795 u97 97),(R u63 (R u59 Z3037 59) 63),Z4156⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2063,Z3735,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R Z2324 u111 111),Z3942,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2367,Z3970⟩,⟨Z389,Z1533,Z2795,Z4070⟩,⟨Z631,Z1898,(R (R Z3225 u125 125) u128 128),Z631⟩,⟨Z795,(R u98 Z2157 98),Z3847,Z795⟩⟩,⟨⟨Z186,(R Z1282 u91 91),(R (R Z2459 u47 47) u64 64),Z3998⟩,⟨(R u65 Z437 65),(R (R Z1628 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z4117⟩,⟨Z660,(R (R Z1983 u47 47) u55 55),Z3467,Z660⟩,⟨(R u82 Z910 82),Z2223,(R Z3900 u23 23),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1436,(R u98 (R u82 Z2583 82) 98),(R Z4024 u23 23)⟩,⟨Z522,(R u98 Z1739 98),Z2995,Z4140⟩,⟨(R Z719 u80 80),Z2044,Z3618,(R Z719 u80 80)⟩,⟨(R u82 Z1010 82),Z2269,Z3925,(R u82 Z1010 82)⟩⟩,⟨⟨Z329,(R (R Z1495 u95 95) u125 125),Z2690,(R Z4041 u91 91)⟩,⟨Z595,(R u98 Z1828 98),(R u59 Z3075 59),Z4161⟩,⟨Z779,Z2094,Z3758,Z779⟩,⟨(R u82 Z1113 82),Z2329,Z3946,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,Z2371,Z3975⟩,⟨Z398,Z1538,(R u127 (R u119 Z2837 119) 127),Z4075⟩,⟨Z646,(R u98 Z1932 98),Z3318,Z646⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,Z3866,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4007⟩,⟨(R u65 Z449 65),(R (R Z1654 u95 95) u128 128),Z2912,Z4126⟩,⟨Z669,Z2011,Z3493,Z669⟩,⟨Z949,Z2254,Z3908,Z949⟩⟩,⟨⟨Z281,Z1440,(R u59 Z2602 59),(R Z4028 u23 23)⟩,⟨Z543,Z1746,Z3017,Z4145⟩,⟨Z724,Z2052,Z3644,Z724⟩,⟨Z1032,Z2276,Z3931,Z1032⟩⟩,⟨⟨Z334,Z1500,(R (R Z2724 u55 55) u61 61),(R Z4045 u91 91)⟩,⟨Z605,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),Z605⟩,⟨Z783,Z2106,Z3763,Z783⟩,⟨(R u82 Z1120 82),Z2337,Z3954,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1228,Z2377,Z3980⟩,⟨(R Z403 u80 80),Z1542,(R u127 (R u119 Z2846 119) 127),Z4104⟩,⟨Z651,(R u98 Z1942 98),Z3327,Z651⟩,⟨(R u82 (R u65 Z866 65) 82),Z2200,Z3875,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1329 82),Z2488,Z4014⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨Z704,Z2020,Z3524,Z704⟩,⟨(R u18 Z981 18),Z2258,Z3914,(R u18 Z981 18)⟩⟩,⟨⟨Z293,Z1447,(R u119 Z2632 119),(R Z4032 u23 23)⟩,⟨Z556,Z1780,(R u63 (R u59 Z3029 59) 63),Z4152⟩,⟨(R (R Z750 u31 31) u47 47),Z2056,Z3697,(R (R Z750 u31 31) u47 47)⟩,⟨Z1063,(R (R Z2302 u47 47) u61 61),Z3936,Z1063⟩⟩,⟨⟨Z343,Z1510,(R Z2751 u125 125),(R Z4049 u91 91)⟩,⟨(R Z613 u80 80),Z1850,Z3177,(R Z613 u80 80)⟩,⟨Z787,(R u34 Z2119 34),Z3794,Z787⟩,⟨(R Z1176 u95 95),Z2357,Z3959,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1210,Z2363,Z3965⟩,⟨Z383,Z1529,Z2787,Z4067⟩,⟨Z621,Z1886,Z3222,Z621⟩,⟨Z792,(R u98 Z2151 98),Z3829,Z792⟩⟩,⟨⟨Z176,Z1247,Z2435,Z3986⟩,⟨(R u1 Z424 1),Z1551,(R u119 Z2855 119),Z4110⟩,⟨Z657,Z1958,Z3460,Z657⟩,⟨(R u82 Z906 82),(R Z2220 u123 123),Z3896,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1400,(R u34 (R u18 Z2557 18) 34),(R Z4020 u23 23)⟩,⟨Z512,(R u98 Z1735 98),Z2989,Z4136⟩,⟨Z715,Z2039,Z3614,Z715⟩,⟨(R u82 Z1007 82),Z2266,Z3921,(R u82 Z1007 82)⟩⟩,⟨⟨Z315,Z1478,Z2678,(R Z4038 u91 91)⟩,⟨Z575,(R Z1796 u97 97),Z3071,Z4157⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2064,Z3738,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),(R Z3943 u23 23),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1216,Z2368,Z3971⟩,⟨Z391,Z1534,Z2802,Z4072⟩,⟨Z633,(R Z1899 u97 97),(R (R Z3226 u125 125) u128 128),Z633⟩,⟨Z796,(R u98 Z2158 98),Z3848,Z796⟩⟩,⟨⟨Z187,(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),Z3999⟩,⟨(R u65 Z443 65),(R (R Z1629 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4118⟩,⟨Z664,(R u119 Z1990 119),Z3488,Z664⟩,⟨(R u82 Z912 82),Z2250,(R Z3901 u91 91),(R u82 Z912 82)⟩⟩,⟨⟨Z244,Z1437,(R u98 (R u82 Z2586 82) 98),(R Z4025 u23 23)⟩,⟨Z531,(R u98 Z1740 98),Z2997,Z4141⟩,⟨(R Z720 u80 80),Z2045,Z3619,(R Z720 u80 80)⟩,⟨(R u82 Z1011 82),Z2270,Z3928,(R u82 Z1011 82)⟩⟩,⟨⟨Z330,(R (R Z1496 u95 95) u125 125),Z2693,(R Z4042 u91 91)⟩,⟨Z599,(R u98 Z1829 98),(R u59 Z3081 59),Z4163⟩,⟨Z780,Z2096,Z3759,Z780⟩,⟨(R u82 Z1114 82),Z2332,Z3949,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,Z2374,Z3976⟩,⟨(R Z400 u80 80),Z1539,(R u127 (R u119 Z2840 119) 127),Z4077⟩,⟨Z647,(R u98 Z1936 98),Z3319,Z647⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z3868,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4008⟩,⟨(R u65 Z450 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2946,Z4127⟩,⟨Z670,Z2013,Z3495,Z670⟩,⟨(R Z964 u91 91),Z2255,Z3909,(R Z964 u91 91)⟩⟩,⟨⟨Z282,(R Z1441 u91 91),(R u59 Z2608 59),(R Z4029 u23 23)⟩,⟨Z545,Z1763,(R u63 (R u59 Z3023 59) 63),Z4146⟩,⟨(R (R Z747 u31 31) u47 47),Z2053,Z3680,(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1044 u23 23),(R (R Z2297 u47 47) u61 61),Z3933,(R Z1044 u23 23)⟩⟩,⟨⟨Z335,Z1503,(R u119 Z2727 119),(R Z4046 u91 91)⟩,⟨Z607,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z607⟩,⟨Z784,Z2109,Z3764,Z784⟩,⟨(R u82 Z1121 82),Z2339,Z3955,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1230,Z2378,(R Z3981 u23 23)⟩,⟨(R Z404 u80 80),Z1545,(R u127 (R u119 Z2847 119) 127),Z4105⟩,⟨Z652,(R u98 Z1943 98),Z3328,Z652⟩,⟨(R u18 (R Z900 u2 2) 18),Z2205,Z3878,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1331 82),Z2512,Z4016⟩,⟨Z497,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4132⟩,⟨Z705,Z2021,Z3589,Z705⟩,⟨(R u18 Z983 18),Z2259,Z3916,(R u18 Z983 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1455,(R Z2644 u123 123),(R Z4033 u23 23)⟩,⟨(R Z559 u91 91),Z1781,(R u63 (R u59 Z3031 59) 63),Z4153⟩,⟨(R (R Z771 u80 80) u95 95),Z2057,Z3703,(R (R Z771 u80 80) u95 95)⟩,⟨Z1070,Z2307,Z3938,Z1070⟩⟩,⟨⟨Z344,Z1513,Z2753,Z4050⟩,⟨(R Z614 u80 80),Z1852,(R (R Z3198 u61 61) u64 64),(R Z614 u80 80)⟩,⟨Z788,(R u34 Z2125 34),Z3801,Z788⟩,⟨Z1182,Z2358,Z3960,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
