import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2075695 : Store4 := (node (node (node (node (node (lf 1204359) (lf 53331750412305) (lf 16241279072) (lf 1204359)) (node (lf 10537361547) (lf 1941613) (lf 10537361547) (lf 10537361547)) (node (lf 8633913990596238000266) (lf 139104597278908) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136901614297257) (lf 10201333784) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13624270987) (lf 16443449557) (lf 13624270987) (lf 13624270987)) (node (lf 87971266216078) (lf 1657386792527921232) (lf 87971266216078) (lf 87971266216078)) (node (lf 96768768688294) (lf 3408193) (lf 96768768688294) (lf 96768768688294)) (node (lf 68723839311931) (lf 1335382) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11745222791) (lf 68725987057755) (lf 11745222791) (lf 11745222791)) (node (lf 10773348927599370633250) (lf 112434528969722038816768052) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132503030833297) (lf 3539297) (lf 132503030833297) (lf 132503030833297)) (node (lf 11953940565911115726914) (lf 12483035194) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 954862087250813074) (lf 958565) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416524455) (lf 2039929) (lf 12416524455) (lf 12416524455)) (node (lf 12685058227) (lf 10939924496) (lf 12685058227) (lf 12685058227)) (node (lf 99739700883462732043010058) (lf 737366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)))) (node (node (node (lf 89070240874630) (lf 132505178579089) (lf 15704342630) (lf 89070240874630)) (node (lf 103914386186389) (lf 132507057873101) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 833265998702641304) (lf 100066027552796) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 7453250302387237781643) (lf 1777753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 53330676293657) (lf 132506990739664) (lf 53330676293657) (lf 53330676293657)) (node (lf 1450033) (lf 3178821) (lf 1450033) (lf 1450033)) (node (lf 103916399665309) (lf 11677777966) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638247921714299016) (lf 68725987057741) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482925) (lf 139104933028053) (lf 1482925) (lf 1482925)) (node (lf 102816619602099) (lf 3506545) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876173) (lf 704576) (lf 1876173) (lf 1876173))) (node (node (lf 12282175639) (lf 2007269) (lf 12282175639) (lf 12282175639)) (node (lf 15637881001) (lf 136905641238713) (lf 15637881001) (lf 15637881001)) (node (lf 16443220149) (lf 9664200720) (lf 16443220149) (lf 16443220149)) (node (lf 14027432139) (lf 835670) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 11208417415) (lf 1728595) (lf 16912449638) (lf 11208417415)) (node (lf 8117288054694580748428) (lf 139104396091597) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 3326245) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272303001626) (lf 10469687324) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 95118293082253) (lf 66526963769369) (lf 95118293082253) (lf 95118293082253)) (node (lf 10805780625) (lf 1990771) (lf 10805780625) (lf 10805780625)) (node (lf 62126769446959) (lf 3490127) (lf 62126769446959) (lf 62126769446959)) (node (lf 139100905906333) (lf 12214599734) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 12013707411) (lf 138553297895628) (lf 12013707411) (lf 12013707411)) (node (lf 100617059377319) (lf 9298276040562678857908) (lf 100617059377319) (lf 100617059377319)) (node (lf 133603213631667) (lf 3375485) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973352521) (lf 704579) (lf 5973352521) (lf 5973352521))) (node (node (lf 119307817394327) (lf 136904835670185) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816082665643) (lf 136905573990584) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352135846) (lf 9664462864) (lf 101167352135846) (lf 101167352135846)) (node (lf 14832771277) (lf 16643981398) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1812062219) (lf 14564368595) (lf 1812062219) (lf 1812062219)) (node (lf 1319067) (lf 8855504637150434525356) (lf 1319067) (lf 1319067)) (node (lf 1360113478899417126) (lf 3162419) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103366643761306) (lf 136349911810076) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 9731956871) (lf 1558296054712647754) (lf 9731956871) (lf 9731956871)) (node (lf 1400995) (lf 134156727763122) (lf 1400995) (lf 1400995)) (node (lf 132503030849709) (lf 3375457) (lf 132503030849709) (lf 132503030849709)) (node (lf 1135011022027194524) (lf 12482773050) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 14161240211) (lf 1585320401054597152) (lf 14161240211) (lf 14161240211)) (node (lf 783718705347707014) (lf 942167) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 3825639475) (lf 3539325) (lf 3825639475) (lf 3825639475)) (node (lf 15638143177) (lf 786510) (lf 15638143177) (lf 15638143177))) (node (node (lf 7969822190145161576584) (lf 129758144512202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816082649227) (lf 139104664527037) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515577) (lf 138548129792016) (lf 1515577) (lf 1515577)) (node (lf 1504246261309063182) (lf 16643981402) (lf 1504246261309063182) (lf 1504246261309063182))))) (node (node (node (node (lf 1335431) (lf 62127843434513) (lf 16643981408) (lf 1335431)) (node (lf 12550643867) (lf 68727060930667) (lf 12550643867) (lf 12550643867)) (node (lf 1417261) (lf 139104060407996) (lf 1417261) (lf 1417261)) (node (lf 136901614297241) (lf 10201382936) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476885643) (lf 14564368533) (lf 11476885643) (lf 11476885643)) (node (lf 1318945) (lf 1657386792527921200) (lf 1318945) (lf 1318945)) (node (lf 96768768688270) (lf 3473729) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723570860061) (lf 1335398) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1187857) (lf 53332555816989) (lf 1187857) (lf 1187857)) (node (lf 1417379) (lf 139104933028083) (lf 1417379) (lf 1417379)) (node (lf 132503030800529) (lf 3359083) (lf 132503030800529) (lf 132503030800529)) (node (lf 1679561) (lf 12483084346) (lf 1679561) (lf 1679561))) (node (node (lf 954862087519248530) (lf 1876195) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15637749927) (lf 8121131097) (lf 15637749927) (lf 15637749927)) (node (lf 12148170901) (lf 95667175669776) (lf 12148170901) (lf 12148170901)) (node (lf 15705145547) (lf 786518) (lf 15705145547) (lf 15705145547)))) (node (node (node (lf 11208302727) (lf 132505178546321) (lf 16107044966) (lf 11208302727)) (node (lf 121506572230805) (lf 132507057873069) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685025453) (lf 3514795) (lf 12685025453) (lf 12685025453)) (node (lf 1116994424628740264) (lf 102265050841116) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 86321394720907) (lf 66526963769431) (lf 86321394720907) (lf 86321394720907)) (node (lf 53330676293649) (lf 132506990739632) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416622125) (lf 3293509) (lf 35737416622125) (lf 35737416622125)) (node (lf 139100906021045) (lf 131953073193006) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674638256168252850316) (lf 68725987057693) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1876141) (lf 139104933028021) (lf 1876141) (lf 1876141)) (node (lf 100617462112403) (lf 3309941) (lf 100617462112403) (lf 100617462112403)) (node (lf 1876181) (lf 835648) (lf 1876181) (lf 1876181))) (node (node (lf 100615582834823) (lf 1908841) (lf 100615582834823) (lf 100615582834823)) (node (lf 15637749897) (lf 136905641107641) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 9664315408) (lf 1499191) (lf 1499191)) (node (lf 14832738507) (lf 15704342614) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 84122371432583) (lf 14228807826) (lf 136355683172466) (lf 84122371432583)) (node (lf 8117414157133615939732) (lf 139104396091565) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8707709976289488486540) (lf 3359023) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1414163272302936090) (lf 10469720092) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 1171471) (lf 136903762026649) (lf 1171471) (lf 1171471)) (node (lf 88521223381137) (lf 134706483716275) (lf 88521223381137) (lf 88521223381137)) (node (lf 62125695688721) (lf 3359067) (lf 62125695688721) (lf 62125695688721)) (node (lf 1135011022429913260) (lf 15369420854) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 12013723795) (lf 121510263619740) (lf 12013723795) (lf 12013723795)) (node (lf 96218610196615) (lf 991335) (lf 96218610196615) (lf 96218610196615)) (node (lf 133602945163411) (lf 3391869) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047159881) (lf 835651) (lf 7047159881) (lf 7047159881))) (node (node (lf 6789122479188201341064) (lf 1080992018976014504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96218878664843) (lf 136904768684216) (lf 96218878664843) (lf 96218878664843)) (node (lf 101167352135830) (lf 9664512016) (lf 101167352135830) (lf 101167352135830)) (node (lf 15906513101) (lf 16912449622) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11476770955) (lf 14832804051) (lf 11476770955) (lf 11476770955)) (node (lf 1319063) (lf 9298226494919463764140) (lf 1319063) (lf 1319063)) (node (lf 1360113478899417102) (lf 3359035) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 102816283967642) (lf 138548935098396) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 96216999387271) (lf 1558296054712647706) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466531) (lf 1099011914909499570) (lf 1466531) (lf 1466531)) (node (lf 97318524493969) (lf 3408225) (lf 97318524493969) (lf 97318524493969)) (node (lf 1441187618913452064) (lf 12482887738) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 14161436819) (lf 128658163130530) (lf 14161436819) (lf 14161436819)) (node (lf 819747502366670982) (lf 843863) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7852171315) (lf 3383707) (lf 7852171315) (lf 7852171315)) (node (lf 14564270217) (lf 835662) (lf 14564270217) (lf 14564270217))) (node (node (lf 1269787) (lf 129758144512170) (lf 1269787) (lf 1269787)) (node (lf 129204361715851) (lf 139104664395965) (lf 129204361715851) (lf 129204361715851)) (node (lf 101717107974297) (lf 85772107743256) (lf 101717107974297) (lf 101717107974297)) (node (lf 1504246261309030414) (lf 16912449626) (lf 1504246261309030414) (lf 1504246261309030414))))) (node (node (node (node (lf 1335435) (lf 62128917192777) (lf 16912449632) (lf 1335435)) (node (lf 12550627467) (lf 110016382146554406048989228) (lf 12550627467) (lf 12550627467)) (node (lf 11879686315) (lf 1139544861982818492) (lf 11879686315) (lf 11879686315)) (node (lf 136901614280857) (lf 136349643374616) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 13624369291) (lf 16443482325) (lf 13624369291) (lf 13624369291)) (node (lf 53330676293661) (lf 1657386792527724592) (lf 53330676293661) (lf 53330676293661)) (node (lf 96768768655502) (lf 3506497) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723839311925) (lf 11677466670) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 6493974569610265067656) (lf 68725718605853) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1417385) (lf 136905641320661) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 3309933) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 138550948364346) (lf 1745097) (lf 1745097))) (node (node (lf 10268893331) (lf 1908965) (lf 10268893331) (lf 10268893331)) (node (lf 12416589993) (lf 8121131065) (lf 12416589993) (lf 12416589993)) (node (lf 12685090997) (lf 100065222246416) (lf 12685090997) (lf 12685090997)) (node (lf 13691871370) (lf 827478) (lf 13691871370) (lf 13691871370)))) (node (node (node (lf 10134610055) (lf 131955422757064) (lf 16241279078) (lf 10134610055)) (node (lf 121506572230797) (lf 139104127639725) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906250925) (lf 3547567) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 10469507100) (lf 1531963) (lf 1531963))) (node (node (lf 95117487743115) (lf 53332287348761) (lf 95117487743115) (lf 95117487743115)) (node (lf 10805813401) (lf 132506990543024) (lf 10805813401) (lf 10805813401)) (node (lf 35737416622121) (lf 3162443) (lf 35737416622121) (lf 35737416622121)) (node (lf 139100906021037) (lf 12214337590) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7674638256168252850312) (lf 139103053717661) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1026919682631073954) (lf 9298276040563618513076) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 3342709) (lf 133602945179827) (lf 133602945179827)) (node (lf 125358554317000) (lf 16107044928) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 12282159251) (lf 136905372803273) (lf 12282159251) (lf 12282159251)) (node (lf 1400875) (lf 136905574121688) (lf 1400875) (lf 1400875)) (node (lf 101717107957927) (lf 9664380944) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906480331) (lf 16107044950) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 92919001391241) (lf 1744981) (lf 92919001391241) (lf 92919001391241)) (node (lf 8117414157133615939724) (lf 132507057627309) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1433647) (lf 3506479) (lf 1433647) (lf 1433647)) (node (lf 103366643826858) (lf 10469769244) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43433863553039) (lf 136903761928345) (lf 43433863553039) (lf 43433863553039)) (node (lf 417827) (lf 134156727894226) (lf 417827) (lf 417827)) (node (lf 62126769446929) (lf 3391835) (lf 62126769446929) (lf 62126769446929)) (node (lf 1135011022429913244) (lf 12214648886) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 14161207443) (lf 1585320401323098144) (lf 14161207443) (lf 14161207443)) (node (lf 100616656707719) (lf 991319) (lf 100616656707719) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 3416479) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564335817) (lf 704590) (lf 14564335817) (lf 14564335817))) (node (node (lf 7969714099905612644488) (lf 1630362445917274154) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 129204361732267) (lf 1711436585662906428) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352037526) (lf 131951059927056) (lf 101167352037526) (lf 101167352037526)) (node (lf 15906611405) (lf 786522) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 10403045515) (lf 16443416787) (lf 10403045515) (lf 10403045515)) (node (lf 1269911) (lf 9298240007367613317292) (lf 1269911) (lf 1269911)) (node (lf 1360113478899384334) (lf 3522875) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1548349) (lf 12215148598) (lf 1548349) (lf 1548349))) (node (node (lf 11745239183) (lf 1558296054712582170) (lf 11745239183) (lf 11745239183)) (node (lf 1859747) (lf 133605831098546) (lf 1859747) (lf 1859747)) (node (lf 132503030849705) (lf 3490145) (lf 132503030849705) (lf 132503030849705)) (node (lf 1441187618913386528) (lf 12482953274) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 86321931657363) (lf 133056209641634) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825606697) (lf 843831) (lf 3825606697) (lf 3825606697)) (node (lf 7852204085) (lf 83572547584016) (lf 7852204085) (lf 7852204085)) (node (lf 1663051) (lf 16107044942) (lf 1663051) (lf 1663051))) (node (node (lf 50031738724379) (lf 129758144315562) (lf 50031738724379) (lf 50031738724379)) (node (lf 129205167022219) (lf 139104597410012) (lf 129205167022219) (lf 129205167022219)) (node (lf 136901614297269) (lf 100065759117336) (lf 136901614297269) (lf 136901614297269)) (node (lf 1712209) (lf 835680) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1335443) (lf 62128917192721) (lf 835685) (lf 1335443)) (node (lf 121506840682651) (lf 139104396091627) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992683) (lf 3350935) (lf 12684992683) (lf 12684992683)) (node (lf 136901614182553) (lf 138548666662936) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 13624500363) (lf 16443416725) (lf 13624500363) (lf 13624500363)) (node (lf 35736342700049) (lf 1657386792259289136) (lf 35736342700049) (lf 35736342700049)) (node (lf 96218677297294) (lf 3522881) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723839311901) (lf 11677646894) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7674566190327676371080) (lf 68725987057749) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482921) (lf 136905641320629) (lf 1482921) (lf 1482921)) (node (lf 92487031301390908245950482) (lf 3457393) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745101) (lf 639040) (lf 1745101) (lf 1745101))) (node (node (lf 10268893319) (lf 1941733) (lf 10268893319) (lf 10268893319)) (node (lf 15637815465) (lf 8120901689) (lf 15637815465) (lf 15637815465)) (node (lf 16443187381) (lf 102264245534736) (lf 16443187381) (lf 16443187381)) (node (lf 7315529805) (lf 1876054) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 11208351879) (lf 114912656949392) (lf 16643981414) (lf 11208351879)) (node (lf 6936696433977169445004) (lf 130307900154029) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992653) (lf 3178789) (lf 12684992653) (lf 12684992653)) (node (lf 1414163272303001642) (lf 10469621788) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 95118293049483) (lf 66526426882073) (lf 95118293049483) (lf 95118293049483)) (node (lf 10805813393) (lf 132506722107568) (lf 10805813393) (lf 10805813393)) (node (lf 35737416622097) (lf 3359055) (lf 35737416622097) (lf 35737416622097)) (node (lf 139100905971869) (lf 12214517814) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 3422773267) (lf 139103053652125) (lf 3422773267) (lf 3422773267)) (node (lf 1368103) (lf 9150688575524852891828) (lf 1368103) (lf 1368103)) (node (lf 133603213615283) (lf 3187075) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687948871) (lf 16912449600) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12282159239) (lf 136905372803241) (lf 12282159239) (lf 12282159239)) (node (lf 58827831894059) (lf 136905574121656) (lf 58827831894059) (lf 58827831894059)) (node (lf 100617327796375) (lf 9664413712) (lf 100617327796375) (lf 100617327796375)) (node (lf 13758980237) (lf 16241279062) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 110511187435657) (lf 7852466261) (lf 110511187435657) (lf 110511187435657)) (node (lf 8117414155484147122316) (lf 139104127393965) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 26941189349391) (lf 3522863) (lf 26941189349391) (lf 26941189349391)) (node (lf 103366643826842) (lf 10469818396) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 9731956875) (lf 119311240331416) (lf 9731956875) (lf 9731956875)) (node (lf 1368227) (lf 134156727894194) (lf 1368227) (lf 1368227)) (node (lf 97318524526737) (lf 3318163) (lf 97318524526737) (lf 97318524526737)) (node (lf 1135011022429847708) (lf 136351656640566) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 12013756563) (lf 1585320401323032608) (lf 12013756563) (lf 12013756563)) (node (lf 100617059360903) (lf 942183) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 3506557) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15638077641) (lf 737358) (lf 15638077641) (lf 15638077641))) (node (node (lf 7969822190145161576596) (lf 130307900334251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 129205167038635) (lf 1711436585126035516) (lf 129205167038635) (lf 129205167038635)) (node (lf 100617260679318) (lf 136349106503696) (lf 100617260679318) (lf 100617260679318)) (node (lf 15906480269) (lf 835674) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 11476787339) (lf 14832836821) (lf 11476787339) (lf 11476787339)) (node (lf 1237135) (lf 1974385) (lf 1237135) (lf 1237135)) (node (lf 96218744414351) (lf 3375425) (lf 96218744414351) (lf 96218744414351)) (node (lf 35738222026781) (lf 704547) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11745222795) (lf 1810525) (lf 11745222795) (lf 11745222795)) (node (lf 434221) (lf 2007157) (lf 434221) (lf 434221)) (node (lf 132503030849681) (lf 3514795) (lf 132503030849681) (lf 132503030849681)) (node (lf 1441187618644951072) (lf 12482986042) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 99516339658901) (lf 893029) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879653543) (lf 712759) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 85771570872336) (lf 12416622771) (lf 12416622771)) (node (lf 58829979639883) (lf 16643981390) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10537361555) (lf 129207784521898) (lf 10537361555) (lf 10537361555)) (node (lf 6862972516324592599178) (lf 139104597409980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101717107875993) (lf 10201251864) (lf 101717107875993) (lf 101717107875993)) (node (lf 62128917192783) (lf 16107044960) (lf 62128917192783) (lf 62128917192783))))))
set_option maxRecDepth 65536 in
private def p2075695 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce09981350749 0x4cc1b1813106d1 0xd8e0ea81cc8267 0xc7a1d2c2db07e1) (w 0xc34193441586b6 0x105e1ad8312864f 0x5ca18dc35b0635 0xc4a20cc17701c2)) (q (w 0x7a41b14313882a 0x106e0768198882b 0x107603580d702e9 0xf0a20fc2d50805) (w 0xb541f4442185b6 0xe9420742d385a6 0x2b41c843a585a6 0x8c41f0837f0486))) (q (q (w 0x28c12c82570456 0xc3c1a78318881f 0x9f20a3c0c1028e 0xa2c187c1230042) (w 0xbfa18cc0f50272 0xc7a211c1070212 0x10960dd818f0636 0xcea213c2870551)) (q (w 0x22214c35306aa 0xcfc19e442b8742 0x95c217c325085b 0xcc2219c1bd0863) (w 0xd541904331867e 0xc940de443586a6 0xcca185c33d0616 0x9a417e433386b6)))) (q (q (q (w 0xe74004443784ce 0xc5e1868316873b 0x3321a9c35506a5 0x107c1f1443981c6) (w 0x10ee0c18172883f 0xe861f383a10199 0x10f6133826905fd 0x30606083070621)) (q (w 0x10e2183c2c305e1 0xbc41798269058e 0x9a415b4311816e 0x47420b83388873) (w 0xb64200443f84ae 0x110616f83b08803 0xcba221c2c3056d 0xd5419a432f86b6))) (q (q (w 0x6840cf839a866b 0xf0c0cf839686ab 0x18e0b18062888b 0xfba06cc0b701b1) (w 0xbba0b1c2db05ae 0xaba223c26504d2 0xd1a224c1d503b2 0x9141fa444b8612)) (q (w 0xd0a122c395080a 0x4bc0df434386b6 0x6c00f8044837f 0xe5621a81ba86b7) (w 0x65a14dc2670535 0x6f21fac15f02ca 0x106a189c11b0626 0xc3418e4405833a))))) (q (q (q (q (w 0x2f4131825c861b 0x7c010827e84bb 0xd1c18483228043 0xc7614382fc8613) (w 0xd1e083810b0245 0x63a20dc0df0245 0x894181444d861a 0xca41a7832c889f)) (q (w 0xdd20f0c1c103c2 0x45409883ab025e 0xcb614182f68653 0xe321a7c2830549) (w 0x87c0e641a38346 0xbec0b482d0871b 0xbee0a8819a85a3 0x96a1d5c22105f9))) (q (q (w 0xc2c12a425b84c6 0x114610382588617 0xad219fc33f0691 0x3a41784349844a) (w 0x54415e42ed85da 0x52e0a5817288a7 0x6ea22ac11105f9 0x106c0934457834e)) (q (w 0xcf619f833c8837 0xde01b80b10141 0x5d219fc2db0751 0xbda06ac0d502fe) (w 0x2a40dd83a9886a 0x7f412b44598342 0xcfe19f83a688b7 0x36222ec18105e5)))) (q (q (q (w 0x117e0b881730022 0x5ca230c0e502e9 0x53415b446380aa 0xb0c17e4465858e) (w 0x11a6071827288cf 0xae2235c2bf05e9 0x702236c2c7029a 0x82415641c18656)) (q (w 0x9e401381e48657 0x440b8446f84f6 0x144031447182e6 0x18e05e825a80a3) (w 0xb3a0abc0bb02ad 0x2e407f425b84d2 0x40605c810081ff 0xb3206dc0b701b5))) (q (q (w 0x2ec0aa42cd84d2 0xa66133829882ab 0xa72139c26504e5 0x894168429d84ce) (w 0xb0613082c0859f 0x35212fc25f0509 0x2d40a340d580d6 0x51e19b81c0816b)) (q (w 0x2205bc0b70011 0x2e400440bd817a 0x2ee05d80088173 0x22061c0c30011) (w 0xd8400441c18746 0xe00180cc8013 0x332002c0050199 0x9a41674007800e)))))) (q (q (q (q (q (w 0xa1603182b4819b 0xb3e00280030175 0x6e2168c19f0375 0xc2415241b9820e) (w 0x86c1a44337837a 0xadc10e82bc8693 0xc040888298843b 0x68418481bc8533)) (q (w 0xe8e02a821286c3 0xae2239c05b0425 0x1b40b944758422 0xc9c0dd447782a6) (w 0x11ee1a882f488f3 0xd1223ec00f016d 0xbf212fc25f028e 0xc0a14cc2c90532))) (q (q (w 0x29418542fd82d2 0x93412781cc868b 0x93e10f83aa849b 0x75e15681d70555) (w 0xeae17a842904a9 0x10a60dd842f04a9 0x684217c4790681 0xd160cf834488f3)) (q (w 0x109e0ea81d9084d 0xd3223fc15102e1 0x9b40e640c18182 0x8d411981cc869b) (w 0x87c0f883628467 0x12060d081bc86c7 0x120e165817d05dd 0xc0a242c17d05e1)))) (q (q (q (w 0xa9a243c28d0362 0x68418542a786c2 0x122603d80a086c3 0xbd2242c2c70909) (w 0x3dc0ca4395872a 0x5440cb40f782a2 0xb1c0a782b88917 0x12360188044829f)) (q (w 0xada247c29305fd 0x117a239c2b508e6 0x39c139449182a2 0x124e14481cc84e7) (w 0x73224ac2c90399 0xcf415242998532 0x2d60ac80b4854b 0x51e0a3834b0581))) (q (q (w 0xb020acc1eb0719 0x93c0e640c18182 0x552160c287084e 0x8ac12c415582c2) (w 0x81c1528450867b 0xd2e1208360854b 0x12021b0c07f0739 0xd821c6c2410862)) (q (w 0xea424043618102 0x109e16d83b48753 0xbd207ec0fd0335 0x5760d281bb02ba) (w 0x66a0d2c2430689 0x141ce443182c2 0x114600183b3000e 0xad224bc0a90759))))) (q (q (q (q (w 0x49224cc2210432 0x4e4091449b8076 0x127e10c8212893b 0xe8a250c0ab0759) (w 0x7b40f242198432 0x11421d1c27f04f6 0x15c0ca44518766 0x33c08e40578332)) (q (w 0x7a410744a3862e 0x129e02980ba894b 0x49e05c80b7024d 0x120208cc3170231) (w 0x1bc25344a9825e 0x124a037c17502e2 0x9b415444938892 0x9ec0f6827e8553))) (q (q (w 0x9fe16d83ca83db 0xb6c20544ab8792 0xb741fe44ad87da 0xb741d744af8762) (w 0xb7c1da44b185b6 0x9ea1dac4b107d2 0x2dc09044b18516 0x12ce00280030172)) (q (w 0x48c090801d08f9 0x1c259401d80ae 0x7600e819880af 0xaac15781f30535) (w 0x66c08381968537 0x394070812088fb 0x12d610d82128967 0x9ea12dc44f04b5)))) (q (q (q (w 0x662227c0f5051a 0xb3225bc0f1068e 0x81c1ee425b84b6 0x90c1cd42078402) (w 0xa1c15542cd8482 0xf401f80088737 0x92c1fd40098082 0xbfa020c2cd0726)) (q (w 0xafc23a424b8586 0x1060208244859b 0x492069c0d30935 0x5c4253800d0022) (w 0x7c4129424582ea 0x11a2112c225049a 0xe4e17782f103b2 0x4021eec1ff04ad))) (q (q (w 0x12cc080c125003e 0xfee07280e1018a 0x1d2159c2b304b9 0xbf418e4469802e) (w 0x89418142fd850e 0x77c11e422585fe 0xc7610581cc847b 0xc6c08d80190325)) (q (w 0x6da00cc0ef082e 0xc120dac1b50192 0xe020dbc24d0362 0x100a117c22b045e) (w 0x8be1178385045a 0xfc41f1823106fd 0x7c090422f845e 0x5c40298156803f))))))) (q (q (q (q (q (q (w 0x3ec187405382ea 0x7e00f81248463 0xa6c17782210925 0x9bc14d422185e6) (w 0x66407c84a68537 0x2942194305832e 0x19c1ce430f833e 0x71c11b438580ca)) (q (w 0x1a41c244038386 0xb3e00382ce870b 0xe4a0a3c261028d 0x32c0db4261888e) (w 0xa6e062829a836f 0x73c100803503f5 0x7ee21083bc839f 0xe3a1c9c42d04a9))) (q (q (w 0x52a219c35f0402 0x7a40f2406d80da 0x55c00080d88297 0x99413382aa8003) (w 0x7a6130817482af 0x3fa036c06d000d 0x9e13d8279004e 0x3fe03780d7016d)) (q (w 0x80c1ec406d80da 0x9840b8420386e2 0xa72132c14d058e 0x49a0f6c27b03da) (w 0x3c400e4127800e 0x1400380bc803b 0xb3a078c2630006 0x4fc09143d98292)))) (q (q (q (w 0x6560a8819488eb 0x54423f801102e5 0x96e12d82fe8023 0x36007800d02e9) (w 0x3e0f6810d04f5 0x8ee11d82cd05e9 0x2e2166c4550601 0x83a05cc0070006)) (q (w 0x83e15582af0522 0xbe617782f90555 0x7a22ac2c305dd 0x6f2061c0c301b6) (w 0x4cc1e640db8262 0x5b409041338652 0x7e00f806e82db 0x962194c03d08e9))) (q (q (w 0x74e10282a103a6 0x92412381ff03c1 0xcb41a781d30482 0xc941a9844b085a) (w 0xa0c0de83210646 0x78616e83e883a7 0xe4a07dc0fb0245 0xbd41ca835705ce)) (q (w 0xb941718428840b 0x7841d74205840a 0x4f409c83a083c3 0x19403f80a0848f) (w 0xaf410e821280cb 0xd4c19a823a80ff 0x6bc0d883a0843b 0x92614683a08477))))) (q (q (q (q (w 0xe82150c2cb0741 0x90c18742bd8526 0xb8e161830085bb 0x3a6074839b07f5) (w 0xaf2172c45b0559 0x7d40e640e981d2 0xa6215ec2ad0892 0x71e0e281c70692)) (q (w 0xaf214cc2870559 0xe421542bd843e 0xf8201cc0a1006e 0x4fc15642e78482) (w 0x7f4100828106da 0xf7412b82f707da 0xc94216832106a6 0x5f40c083a0827f))) (q (q (w 0xcb613682f2861f 0xa0c00c81d304e9 0x6f418f834301de 0xd3200cc1a10262) (w 0x74e15682af052a 0x74c13ac2090639 0x3fc01f80fa852b 0x12040bc812908ee)) (q (w 0x6841ea813f0376 0x7841f08241077a 0xb9207dc3f307c6 0x116421682e58502) (w 0x6ec1bf8139064a 0x7840bc8183061e 0xef41f981a107c6 0x8a4242431d874a)))) (q (q (q (w 0x4e409e834b0742 0x4f60f083bd0252 0x5be0b782190575 0xb1c0b7814d02e5) (w 0x48c07983a10622 0xfc09e801f0536 0x18c18e847701fe 0x7841f0824101f6)) (q (w 0x3ee1d283f307c6 0x56c12f80ef031d 0x79c10b8147017e 0xc6c1a982f705ea) (w 0xd2c18f832103a2 0x9040d081bd071a 0x10b417282f6817f 0x4f6190832506a6))) (q (q (w 0x9bc1d0814d08bd 0x51e15682af0516 0xd4c17a815d0181 0x95c0e6833b042a) (w 0x3060fe82090416 0x3bc1ac81450899 0x9bc1f582f708be 0xab415781470502)) (q (w 0x4f40dd80c102f2 0x4bc096812b06da 0x3ec1d380bf0252 0xf941e883e10482) (w 0x6841f1839f07ce 0xe9417083bd07e6 0x30614f81e10562 0x64c0c7804f0169)))))) (q (q (q (q (q (w 0x5041118294809f 0x4c1d0807900e6 0x534040842b01aa 0x1a423b81730072) (w 0xe441bf836d0306 0x28c05280a90156 0xe941f183e70182 0x4fc1ea40b583c2)) (q (w 0x48c07983a08183 0x7c07f800901a2 0x4a409a826508ee 0x3040dd848102f2) (w 0x2d41f683bd0342 0x7841d283e10482 0xf52004c3f307c6 0xe9c098838d03fe))) (q (q (w 0xf8c1de83e10012 0x2605a83ed07e6 0x982060c08101fd 0x64418d835108d6) (w 0x5d401c814500f6 0x1a4173847702e6 0x2ac1bf836d0306 0x2d400480a30152)) (q (w 0xef41f981a107c6 0xfa2004c1e1074a 0x2405ac3ef05ae 0x75c252827c8013) (w 0x3d41458329055a 0x2600483c881f7 0xf403280c10141 0xcc24440c180d2)))) (q (q (q (w 0x105c18d811d0322 0x4ae16983f08067 0xb32096c1d70449 0xc942168257047e) (w 0x6dc1c8819f0376 0xab40eb82e903fa 0xc3c12380e90556 0x7841de817902fa)) (q (w 0x8a41a2839081d3 0x9b4178823f049a 0x91c24182cb05fa 0x7841de83e70252) (w 0x12640a98212826b 0xb0c15b8307056a 0xfa40318163027b 0x9bc036413f83c2))) (q (q (w 0x4d4155823101f6 0x7841f183e7050e 0xfb409580e9027e 0x1b600483c907c6) (w 0x42c0f5823103c9 0x3d413e824b08ce 0x3d413d825d051a 0x3a60f0830f051a)) (q (w 0xc1c22a81d904e5 0xfa414f816301f7 0xb8c0ec824c8257 0xa8209ac30708aa) (w 0x48c068826101ea 0x92413d4125824a 0x344130811f0596 0x47e0928021048a))))) (q (q (q (q (w 0x4961618261003d 0xa7c095811f04ba 0x58a074c0e903c2 0x434085811f8496) (w 0x110c211816c827f 0xc3c09f81630586 0x4fe1f4806303c2 0x78409581250169)) (q (w 0xe94074813f053e 0x1b600483a700da 0xc3c0fe810b0531 0x8a4216830704ae) (w 0x8fc0de830b064a 0x7841258467033a 0x3a61f48163050e 0xbc412b8179085d))) (q (q (w 0xf8416483910486 0xb040e6823b033a 0x7f4104826f044a 0xa641cd81d706da) (w 0xa1c0748129025e 0x123c18740e987ce 0x58c1f382c3026a 0x4960ce819f0722)) (q (w 0x4f40a281790849 0x58c0f083bd0886 0x18c09283bd01de 0xef41f480e907d6) (w 0x119a074c3e303c2 0xc2c151823f0502 0xc1c22a822904d6 0x8fc1ee83d4824b)))) (q (q (q (w 0x494187828d08ce 0x7841f482d707de 0x10b4191844b07da 0xf8c0ce81bd064a) (w 0xe9407483ed0262 0x4ae004806d0792 0xb5c225812507dd 0x58a092c1bd0646)) (q (w 0x4940cf8391026a 0xf8c1de83e7061e 0x47a092c3e903c2 0x4c41f48125051a) (w 0xe9409580e907da 0x47e03683c90012 0x58c16181c708e5 0x47c1f383e900c6))) (q (q (w 0xf2403683a501d2 0x22401c406d8012 0x5fc00a807300ba 0x2d201cc0690476) (w 0xe41d28183026a 0x2ac1c8837f06da 0x1b405180a50152 0xf241f181e107ce)) (q (w 0x88415540098012 0xb5416c84128073 0x46a02ec17302a2 0xc9c18b81bd080a) (w 0xb541bb406d8682 0x1405b81768113 0x2d61ec80070006 0x95c115820107bd)))))))) (q (q (q (q (q (q (q (w 0x6e40cd40e984aa 0x4240cc411b832e 0x49616f8426823f 0x4ae16d82d90819) (w 0xbd200dc01b012d 0xa3c13e40978482 0x5cc0388484826b 0x4ac0c181510236)) (q (w 0xe9405681250132 0x46e0a8840080e3 0x3a412a822b06ed 0xe64219833c81d3) (w 0xdac0ff8374827b 0x76411b413f840e 0x51e17882ef043e 0xbc205cc0050171))) (q (q (w 0x11ca0adc2cb030a 0xc24151415d8586 0x5be0bc81be82db 0x9ea0c2c1a70409) (w 0x47a0c9c0f10172 0x4641a0411f835a 0x4bc01a83128233 0xb2409681d28337)) (q (w 0x47c0cc848f020a 0x90c09e4105835a 0x2dc0b840e981d2 0x4b60018005016f) (w 0x4fc099811904b1 0xbcc1148235041e 0x60c19f80df01c6 0x46412b413d819e)))) (q (q (q (w 0x8fc082813f0266 0x4f41ec811f0606 0x111c19f819901da 0xda2082c0cf0306) (w 0x6f408e83c7006a 0x9641a08327062e 0x8d4107813f0266 0x37c07182f30452)) (q (w 0x4140ce81ad059e 0x5240c18447067e 0x5cc0ba811b019e 0x60c04c809b0162) (w 0x41609280710146 0xb3c0a8811f04b5 0x10da08cc43d032e 0x46e0e481cb04a6))) (q (q (w 0x5ec05a81ad0231 0x46c02e80b582fe 0x1c405680990136 0x95a02ec105024a) (w 0xe441f0824300da 0xd409780ad0132 0xf241ea836d0402 0x12bc19f805d0146)) (q (w 0x1741ea406d8162 0x90c067843e80e3 0x26c1f0810582ea 0xd409780ad0722) (w 0xf8c1e4836d0402 0xcfc03881830146 0x1c6058806d00ba 0x2b41c882e70309))))) (q (q (q (q (w 0x4661e483e30146 0x2d41a084a302e9 0xfcc04c809b081e 0x80401a812f0232) (w 0xf8c1f3806d06da 0xf5403883f10792 0x176058805d067e 0x1b602e81250011)) (q (w 0x26c1c58105077d 0x7ea038c0a3015a 0xb6c208409980ba 0x4bc16d8372816b) (w 0x46616d83f6820b 0xc5419881cf0889 0xd7c1c78035023a 0x1f41c7411b833e))) (q (q (w 0x1f41b7411f87ae 0x64408f803506be 0xc7c20b831b023a 0x41408dc11b037a) (w 0x5d40b980cf028a 0x60c05180ad0136 0xcfc004806d0132 0xff204cc0b100ba)) (q (w 0x264004810585b6 0x8ac0d2409980ba 0xdac09781a4823b 0x2b4058838f07ae) (w 0x47e1ef83bb0456 0xd04038832702dd 0x3a40978201006a 0x2b405883bf06ce)))) (q (q (q (w 0xdba01ac11f0146 0x1c61bb835f023a 0xb541fc82dd0731 0x47c05680710402) (w 0x240368099006a 0xd6058805d067e 0xd409780b10111 0x26402e8009067e)) (q (w 0x2201ac099083e 0xd602e803504fe 0x121c233825d004d 0x4ac1f4405d850e) (w 0x5040c9406d82c6 0x1fa038c2870532 0x460a88011017a 0x142018c0310129))) (q (q (w 0x2c03c80730446 0x146035847102ea 0x732018c1b10061 0x117a03cc233065a) (w 0x60c2238271059e 0x26602f80728113 0xbcc17880890929 0x60c223823302b6)) (q (w 0x2f6167812c8113 0x3a602f81af0125 0x5d4001800b0131 0x2da035c06b01aa) (w 0xac02240b78176 0xa340d8824a8177 0x47608283e281ab 0x1aa08fc2890655)))))) (q (q (q (q (q (w 0x144006800b091a 0x60c14d817501b2 0x89c03b400b82ae 0x60c119807905e2) (w 0x9bc0c382f8801b 0x1de0a8806c80d7 0xe94034818302e6 0x4b60fd8079876a)) (q (w 0xb3c0d8805101b1 0x60c0ba817302c2 0x1ac0ab83b500d2 0x1ae125806c80a3) (w 0x1ac14982910111 0xb6c2058051076a 0x4c409483a500a3 0x1a4005837280d7))) (q (q (w 0x3408f83728017 0x55c1da80690016 0xb6c205800b85b6 0x1ac09781310252) (w 0xcfc096818d0012 0xa12035c3a5006a 0xb0c23b8307093e 0x1c2044c18300da)) (q (w 0x1b41b9814d0412 0xa7c16d805101be 0x224006817302ea 0x1460348183088e) (w 0x2ac08d824d00b9 0x340e180510086 0x5cc06781450112 0x1a40c1844702ea)))) (q (q (q (w 0x982006c18d076a 0x5d4021c06d0586 0x341da80690306 0x5040a180bc801b) (w 0x2fc055800b06e6 0x10441fb840707a6 0x111c16a82d905b6 0x1b40a68477053e)) (q (w 0x2e034818302e6 0x90415f803308f5 0x104413083f70342 0x5cc0a2800b019e) (w 0xed4034818302ea 0xcfc1d282db001a 0x4b40c68009006a 0xf22005c11d00d6))) (q (q (w 0x2c1e5800b05b6 0xb3c003807e8017 0x1a40ba400781e2 0xe1c11683f2801b) (w 0xd608c83e08067 0xe0a028c0b507e5 0x4029405d845a 0xb6c1f5400188be)) (q (w 0xb6c1c840538812 0x8b41c8406b872e 0x454099407186f6 0x19605680648113) (w 0x30a058c0b10181 0x55c01c40b5818a 0x2f60ab82bc8073 0xfda05fc1090171))))) (q (q (q (q (w 0x48203ec39700fa 0x16c23140c18202 0x2ac054835c80b7 0x33e0f581e28187) (w 0x3660e181c504a1 0xdc2077c0ef0335 0x29e0618381014e 0x3ea061c26f08b9)) (q (w 0x23402340e581ca 0x3ee01f849c811b 0x24207ec08501f9 0x12080c02b0102) (w 0x42607c84b70836 0x49a08ac1650601 0x7a001c0050006 0xf8a002c18101a2))) (q (q (w 0x42208cc3c9014a 0x19c21583050352 0x20c01e80a100ca 0xf8c054837f0016) (w 0x241e481190722 0xf2208cc0a307ce 0x4641b683e30156 0x46e12082548233)) (q (w 0x47e17581670315 0x84a093c00b046d 0x8cc183412d80b2 0x4b610d812c825f) (w 0x232059c0b308d1 0xd8c05e4087810e 0x6f421a8096811b 0x4fc10183fe812f)))) (q (q (q (w 0x4ce1a48472817b 0x2e607083f50171 0x15e02b80d10181 0x41c05c80f10871) (w 0x594070815105f6 0x5440b981770916 0x30603b81708173 0x3ea05fc267017d)) (q (w 0x2bc08040e181e6 0x2360ab808c815f 0x21601f80850211 0x3ee0d681ab01e1) (w 0x3bc1ed41018602 0x14c16d83c306e6 0x2c13a80a70012 0xacc16284b10956))) (q (q (w 0xab4083819d0196 0x419f81110216 0x29e062845f0192 0x7e2077c499024d) (w 0xcbc240818f022e 0xd0419c8327061a 0xff41e183db04b2 0x52a084c2db0822)) (q (w 0x4240518091004a 0x77420a82230012 0x12ac077806304fa 0xd8c114833f03fa) (w 0x43c083819d0196 0x44408582ad028a 0x117c0648001036a 0x9b405382f1018a))))))) (q (q (q (q (q (q (w 0x314248806c804b 0x42c1554025804a 0x119a012c0250222 0x6b40008307011a) (w 0x42c06280c9004a 0xb6c0e040018222 0x35c23b80b6804b 0x4083812101c2)) (q (w 0x9f2000c06d0216 0xc6409c82ad0296 0x11ba046c28b01ea 0x3c0914091853a) (w 0xe341b7400f8042 0x861b3836906f2 0x29e0fb81ef04f1 0x3d4007c00f0745))) (q (q (w 0x32e06f84608193 0x35e171811108cd 0x861b8813f0041 0xf12069c13b01a5) (w 0x3be1aa838b034e 0xee207ac1a10751 0x4c246410781de 0xae4095403b8076)) (q (w 0x43e16182ec8213 0x452088c2db0705 0x4bc0a3411582ce 0x6420841178586) (w 0xf4c20383fd0786 0x24256805305b6 0x16402a80b88033 0x1560a8845300fe)))) (q (q (q (w 0x1660aa80cd0571 0xc1404280f90861 0x17602e83fc80ff 0xdfa042c2830549) (w 0x2c0c440b98222 0x43414b801d022e 0x3c407d810105fe 0x2a4255401d84c6)) (q (w 0x2c066c0b90153 0x3e6092811881e3 0x60c03580b106e5 0x12ac05580a501f2) (w 0x334078811905b6 0x4ec09b80028163 0x2402a81e0819b 0x3e615a806c81e3))) (q (q (w 0x1b2080c2b900d9 0xb14036410d8586 0x4960a9806c8223 0x1b2093c31100d9) (w 0x11dc036412b88da 0x4e6239806c825f 0x1b209ec48500d9 0x654036413f8932)) (q (w 0x50e22a806c8283 0x1b20a2c14f00d9 0xb8c03640f781ee 0x536183806c8293) (w 0x1b20a7c46500d9 0x440364151843a 0x54e158806c8023 0x1b2003c00700d9))))) (q (q (q (q (w 0x39403640d581aa 0x55e0ae806c81cb 0x1b2099c13300d9 0x43c03640d781ae) (w 0x45e08b806c821f 0x1b202cc05900d9 0x74036405580aa 0x1b6078806c803b)) (q (w 0xec200dc0230035 0xec2011c37d092e 0xec2052c3ad014a 0xac1c240f18942) (w 0x11e04380470142 0x33416a815b076d 0x2841c2802b008a 0x2ca022c03d0766))) (q (q (w 0xd8c022808b013a 0x784005803d008e 0xd941d9824d002e 0x8c052838901e2) (w 0x3a422840178146 0x4c00a83610062 0x33405d83848063 0x11601e80e90142)) (q (w 0xecc066848d08a1 0x11c08a8098808f 0x1141b0809d01a6 0x28c018800b007a) (w 0xe2200bc3b3002e 0x8c00b8031814a 0x5c0788364802f 0x42c0f8804a802f)))) (q (q (q (w 0x5a40888451039a 0x5541d9810100b2 0x1fc06c84b5011e 0xe7401b80af0056) (w 0x5c05183b306c2 0x2ac1b2803d00ca 0x17c00583ad0762 0x127c08440178062)) (q (w 0x1cc03a811f02be 0x17c00b801300ce 0xf403281e10146 0xeb41d880ab06ca) (w 0x2d2009c0310016 0x4c00180cd0076 0xf403280a30766 0xeb41d880ab06ca))) (q (q (w 0xe72001c0310016 0x34c20d813b06b6 0xf40328003002a 0x2c1d680ab06ca) (w 0xe01880a30762 0x8a009c21101f1 0x4c40b640038006 0x68c1e7401581b6)) (q (w 0x98c09c401781de 0x41a011c1cb04d2 0x8c0e64017802e 0xc601182c08057) (w 0x1a01bc02302b1 0x8c02b40078046 0x8e01181168077 0x472001c2df0005)))))) (q (q (q (q (q (w 0x11605c803d8152 0x2c08c80050005 0x1a40654003808a 0x4640588440808f) (w 0xe0228003008e 0x2c1da80d10019 0x1dc01d400d830e 0x31406380d102e2)) (q (w 0x11609f81568077 0xed2023c10f00c6 0x54256404b8302 0x9ac090833f0956) (w 0x67402581430086 0x93c0a4828104ee 0x3940228003043e 0x3420180470062))) (q (q (w 0x12c0a14015821e 0x43c00a823703b2 0xc60288015801a 0x1dc00880fd00c5) (w 0xff2008c12f00aa 0x22407782db012e 0xcfc02680930956 0x27404f809b0892)) (q (w 0x5c420c80df01a2 0x31406381b30302 0x12aa021c1db03aa 0x2141fe40198032) (w 0x8416d84ad00a6 0xcfc01d81290276 0x8a406280910032 0x31c03080430566)))) (q (q (q (w 0x44411b8251025e 0x6040088009057e 0xed4018800d0806 0x8601a8003002a) (w 0x3bc1d580f50781 0x26c25580930082 0x4a40658281013a 0x75401080390552)) (q (w 0x44411b825100c2 0x8a400182ef057e 0x440d9812f0062 0xed40c0800d0806) (w 0x8606280c7002a 0x12ac25682a70841 0x13419f8089017a 0x5d404f809b003e))) (q (q (w 0x3ac07380e3041a 0x84135827104de 0x60401880110012 0x340018403076a) (w 0x2f419b84ac803f 0x6c02480170112 0x1bc14081f303ea 0x9c0f680a7013e)) (q (w 0xcfc25581750032 0x6cc03080050056 0x5c406081250566 0x49c13880eb01ce) (w 0x31c0c080c305e6 0x540068003018a 0xed400f82ed0222 0x76401b81348007))))) (q (q (q (q (w 0x534211802300c6 0x43406b81330286 0xa40678094800b 0xfc0568081068e) (w 0x3600580f3005e 0xf0c003823d00fa 0x440a783db016e 0x10740298063025e)) (q (w 0x90400181830016 0x4619c833305b6 0x11f40ce807b02a1 0xfa200ac07701ee) (w 0x38c060401780ba 0x13a00cc18108ba 0xc340de81bb01ba 0x16c24f401b864e))) (q (q (w 0x7e09e812b02fa 0x322009c2bf0025 0xb6c00b4021889e 0x502011c37f002f) (w 0x512013c17d017e 0x9c00e83f5025a 0x7609980fb05fe 0xe8406b814d021a)) (q (w 0x7840048019027a 0x541908456804f 0x5cc038806302f2 0x154120809d0106) (w 0x11f41e4811907c2 0x1dc00c813d0742 0x9c019800903c2 0x8a41178023045a)))) (q (q (q (w 0x6400b83e28033 0x6623c811a802f 0x4e11c801305e9 0x1ac25582d10785) (w 0xd0406a82db064e 0x9540bc80630012 0x8fc0a38133003a 0xe9400b810d01ae)) (q (w 0x9f4016814a803b 0x407682ad0226 0x5e400d812906e6 0x640d0834b0952) (w 0x2416d84070786 0xd0419d8327002a 0x5c02882410236 0xcfc145810302d6))) (q (q (w 0xc00f8007011a 0xd4c0094001874a 0xcec0ef81a10666 0x46c1ed83c30672) (w 0x14c02882db0482 0x18c036805500c6 0x600b80010027 0xa0419f823101fd)) (q (w 0xbdc06d8129025e 0x640d0834b02f2 0x5400482db0786 0xd041938241095a) (w 0x14408d833b06a6 0x1c00b8013002e 0x41d28003003e 0x1c00e84ab006a))))))))) (q (q (q (w 0x54c1d28003003e 0x2e401e83b5023a 0xe9400f83b48003 0x140c183b48027) (w 0xc0008013000e 0x4bc0124005874a 0x240008183083a 0x1c07083b5002b)) (q (w 0x400580030026 0x4412b4017874a 0x4dc05e803500a2 0xacc00781230162) (w 0x10ec0f4803f01e6 0x2c0c18069002a 0x4c00380090002 0x10400b83a50006))) (q (w 0x52002c3b5000a 0x7a41598021001a 0x2c0c180690876 0xc00980070002) (w 0xed40028017074a 0x2001c009020a 0x300f2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2075695 : (runProg 5 (evenMask 217) (s2075695,get4 s2075695 0) p2075695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h79 h95 h96 h97 h111 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2075695 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2020,(R Z4138 u112 112),(R u65 Z25 65)⟩,⟨(R u79 Z646 79),Z2753,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1074,(R (R Z3226 u125 125) u128 128),Z1074,Z1074⟩,⟨Z1429,(R Z3931 u112 112),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2157 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2880 u55 55) u64 64),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3615,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1504,(R Z3996 u107 107),Z1504,Z1504⟩⟩,⟨⟨(R u79 Z343 79),Z2332,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2989,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1224,Z3764,Z1224,Z1224⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4056 u112 112),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 (R u18 Z2561 18) 34),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u82 Z998 82),Z3071,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z3899,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1874,(R (R Z4114 u107 107) u109 109),Z1874,Z1874⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2053,(R Z4153 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z703,Z2782,Z703,Z703⟩,⟨(R u82 Z1109 82),Z3335,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1441 u96 96),Z3944,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z244,Z2223,Z244,Z244⟩,⟨Z796,(R (R Z2906 u119 119) u128 128),Z796,Z796⟩,⟨Z1182,Z3632,Z1182,Z1182⟩,⟨Z1532,(R Z4028 u115 115),Z1532,Z1532⟩⟩,⟨⟨Z402,Z2343,Z402,Z402⟩,⟨(R u82 Z910 82),Z3003,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1262,Z3831,Z1262,Z1262⟩,⟨(R u98 Z1740 98),(R (R Z4068 u96 96) u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 (R u82 Z2587 82) 98),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u82 Z1011 82),Z3112,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R Z3903 u96 96),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1932 98),(R (R Z4118 u107 107) u115 115),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2064,(R Z4157 u115 115),(R u65 Z128 65)⟩,⟨Z719,Z2793,Z719,Z719⟩,⟨(R u82 Z1120 82),Z3496,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3950 u107 107),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z287,Z2242,Z287,Z287⟩,⟨(R u79 Z808 79),Z2912,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1191,Z3686,Z1191,Z1191⟩,⟨Z1546,(R Z4041 u112 112),Z1546,Z1546⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2376 u109 109) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z948,Z3017,Z948,Z948⟩,⟨Z1274,Z3873,Z1274,Z1274⟩,⟨(R u34 Z1810 34),(R Z4081 u107 107),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z598,Z2693,Z598,Z598⟩,⟨Z1051,(R (R Z3120 u123 123) u128 128),Z1051,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3909 u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1942 98),(R Z4122 u107 107),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z2145 98),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2802,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3553,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3959,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2297 u47 47) u61 61),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2961 u123 123) u125 125),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,Z3758,Z1212,Z1212⟩,⟨(R Z1552 u96 96),(R Z4050 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2460 u47 47) u64 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z966 u115 115),(R u63 (R u59 Z3030 59) 63),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u18 Z1290 18),Z3879,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1839 98),(R (R Z4105 u103 103) u112 112),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z616,(R (R Z2747 u119 119) u125 125),Z616,Z616⟩,⟨Z1063,Z3221,Z1063,Z1063⟩,⟨Z1394,Z3917,Z1394,Z1394⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z4131 u109 109),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2021,(R Z4139 u112 112),(R u65 Z26 65)⟩,⟨(R u79 Z647 79),Z2755,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1076,(R (R Z3227 u125 125) u128 128),Z1076,Z1076⟩,⟨Z1430,(R Z3934 u115 115),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2158 98),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z777,(R (R Z2881 u55 55) u64 64),Z777,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),Z3617,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1510,(R Z4006 u115 115),Z1510,Z1510⟩⟩,⟨⟨Z353,Z2333,Z353,Z353⟩,⟨(R u82 Z902 82),Z2992,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1227,Z3801,Z1227,Z1227⟩,⟨(R u98 Z1735 98),(R Z4059 u115 115),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 (R u82 Z2577 82) 98),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z1000 82),(R u59 Z3074 59),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),Z3900,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R Z4115 u107 107) u112 112),(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R (R Z1899 u97 97) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2056,(R Z4154 u115 115),(R u65 Z117 65)⟩,⟨Z704,Z2783,Z704,Z704⟩,⟨(R u82 Z1113 82),Z3337,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1442 u96 96),Z3945,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨Z275,Z2229,Z275,Z275⟩,⟨Z797,(R (R Z2907 u119 119) u128 128),Z797,Z797⟩,⟨Z1184,Z3639,Z1184,Z1184⟩,⟨Z1533,Z4030,Z1533,Z1533⟩⟩,⟨⟨Z403,Z2345,Z403,Z403⟩,⟨(R u82 Z912 82),Z3004,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1264,Z3848,Z1264,Z1264⟩,⟨(R u98 Z1742 98),(R (R Z4073 u96 96) u115 115),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z546,Z2647,Z546,Z546⟩,⟨(R u82 Z1012 82),Z3113,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,(R Z3906 u103 103),Z1341,Z1341⟩,⟨(R u98 Z1936 98),(R Z4119 u107 107),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨Z172,(R (R (R Z2112 u97 97) u107 107) u109 109),Z4165,Z172⟩,⟨Z720,Z2794,Z720,Z720⟩,⟨Z1126,Z3536,Z1126,Z1126⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3951 u109 109),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z300,Z2265,Z300,Z300⟩,⟨Z814,Z2947,Z814,Z814⟩,⟨Z1192,Z3733,Z1192,Z1192⟩,⟨(R Z1548 u96 96),Z4043,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2377 u109 109) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z949,(R u63 (R u59 Z3023 59) 63),Z949,Z949⟩,⟨Z1277,Z3874,Z1277,Z1277⟩,⟨(R u34 Z1813 34),(R Z4091 u115 115),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z612,(R Z2696 u115 115),Z612,Z612⟩,⟨Z1052,(R (R Z3122 u123 123) u128 128),Z1052,Z1052⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3912 u115 115),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1943 98),(R Z4123 u107 107),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u98 Z2148 98),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2804,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3589,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3960,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z332,(R (R Z2299 u47 47) u61 61),Z332,Z332⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2962 u123 123),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1214,Z3759,Z1214,Z1214⟩,⟨(R (R Z1629 u31 31) u64 64),(R Z4053 u103 103),(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2537 u97 97) u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z967 u115 115),(R u63 (R u59 Z3035 59) 63),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u18 Z1297 18),Z3881,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1840 98),(R (R Z4108 u103 103) u115 115),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z618,(R (R Z2748 u119 119) u125 125),Z618,Z618⟩,⟨Z1065,Z3222,Z1065,Z1065⟩,⟨Z1423,Z3918,Z1423,Z1423⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4132 u109 109),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2028,(R Z4140 u112 112),(R u65 Z29 65)⟩,⟨(R u79 Z658 79),Z2776,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u82 Z1103 82),(R Z3229 u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1436,Z3938,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2160 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z793,(R (R Z2883 u55 55) u64 64),Z793,Z793⟩,⟨(R (R Z1180 u95 95) u119 119),Z3618,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1513,(R Z4019 u96 96),Z1513,Z1513⟩⟩,⟨⟨Z400,Z2339,Z400,Z400⟩,⟨(R u82 Z906 82),Z2994,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,Z3816,Z1235,Z1235⟩,⟨(R u98 Z1736 98),Z4064,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z539 79),(R u98 (R u82 Z2583 82) 98),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u82 Z1007 82),(R u59 Z3075 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z3901,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z4116 u107 107),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2058 u103 103) u112 112),(R Z4155 u115 115),(R u65 Z125 65)⟩,⟨Z706,Z2788,Z706,Z706⟩,⟨(R u82 Z1115 82),Z3339,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,(R Z3946 u96 96),Z1447,Z1447⟩⟩,⟨⟨Z276,Z2230,Z276,Z276⟩,⟨(R u79 Z804 79),(R (R Z2909 u119 119) u128 128),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1187,Z3661,Z1187,Z1187⟩,⟨Z1535,(R Z4035 u96 96),Z1535,Z1535⟩⟩,⟨⟨Z404,Z2374,Z404,Z404⟩,⟨(R u82 (R Z916 u66 66) 82),Z3013,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,Z3849,Z1265,Z1265⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4075 u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u79 Z550 79),Z2690,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1023,(R (R Z3118 u123 123) u128 128),Z1023,Z1023⟩,⟨Z1369,(R Z3907 u107 107),Z1369,Z1369⟩,⟨(R u98 Z1937 98),(R Z4120 u107 107),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z184,Z2117,Z184,Z184⟩,⟨Z721,Z2795,Z721,Z721⟩,⟨Z1129,Z3542,Z1129,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3952 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z310,Z2269,Z310,Z310⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2959 u123 123) u125 125),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,Z3735,Z1202,Z1202⟩,⟨(R Z1549 u96 96),(R Z4044 u115 115),(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2458 u47 47) u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z951,(R u63 (R u59 Z3024 59) 63),Z951,Z951⟩,⟨Z1282,Z3875,Z1282,Z1282⟩,⟨(R u98 Z1836 98),(R (R Z4103 u103 103) u107 107),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z613,(R (R Z2724 u55 55) u61 61),Z613,Z613⟩,⟨Z1053,(R (R Z3200 u61 61) u64 64),Z1053,Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),Z3914,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1948 98),(R (R Z4124 u109 109) u112 112),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2151 98),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2805,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3596,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,Z3984,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2300 u47 47) u61 61),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2964 u123 123) u125 125),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,Z3762,Z1215,Z1215⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z4054 u107 107),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z486,(R (R Z2538 u97 97) u115 115),Z486,Z486⟩,⟨(R u18 Z981 18),(R u63 (R u59 Z3036 59) 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),Z3895,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1852,(R Z4110 u103 103),Z1852,Z1852⟩⟩,⟨⟨Z628,(R (R Z2750 u119 119) u125 125),Z628,Z628⟩,⟨Z1069,(R (R Z3224 u125 125) u128 128),Z1069,Z1069⟩,⟨Z1424,Z3923,Z1424,Z1424⟩,⟨Z2011,(R (R Z4135 u112 112) u115 115),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2031,(R Z4141 u115 115),(R u65 Z31 65)⟩,⟨Z701,Z2781,Z701,Z701⟩,⟨(R u82 Z1107 82),Z3328,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1440,Z3939,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2163 98),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z794,(R (R Z2884 u55 55) u64 64),Z794,Z794⟩,⟨(R (R Z1181 u95 95) u119 119),Z3619,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1516,(R Z4023 u107 107),Z1516,Z1516⟩⟩,⟨⟨Z401,Z2341,Z401,Z401⟩,⟨(R u82 Z907 82),Z2995,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1259,Z3829,Z1259,Z1259⟩,⟨(R u98 Z1739 98),(R (R Z4067 u96 96) u103 103),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z543 79),(R u98 (R u82 Z2586 82) 98),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u82 Z1009 82),(R u59 Z3081 59),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z3902,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1917 34),(R Z4117 u107 107),(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2059 u103 103) u112 112),(R Z4156 u115 115),(R u65 Z126 65)⟩,⟨Z718,Z2789,Z718,Z718⟩,⟨(R u82 Z1119 82),Z3488,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3949 u103 103),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z281,Z2233,Z281,Z281⟩,⟨(R u79 Z805 79),(R (R Z2910 u119 119) u128 128),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1190,Z3680,Z1190,Z1190⟩,⟨Z1545,(R Z4039 u107 107),Z1545,Z1545⟩⟩,⟨⟨(R u1 Z423 1),Z2375,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z917,Z3015,Z917,Z917⟩,⟨Z1268,Z3866,Z1268,Z1268⟩,⟨Z1763,(R Z4078 u96 96),Z1763,Z1763⟩⟩,⟨⟨(R u79 Z555 79),Z2691,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1038,(R (R Z3119 u123 123) u128 128),Z1038,Z1038⟩,⟨Z1381,(R Z3908 u109 109),Z1381,Z1381⟩,⟨(R u98 Z1938 98),(R Z4121 u107 107),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z2131 34),Z185,Z185⟩,⟨Z722,Z2799,Z722,Z722⟩,⟨Z1132,Z3543,Z1132,Z1132⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3955 u115 115),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2271 u107 107) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2960 u123 123) u125 125),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1211,Z3756,Z1211,Z1211⟩,⟨(R Z1550 u96 96),Z4048,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2459 u47 47) u64 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z960,(R u63 (R u59 Z3029 59) 63),Z960,Z960⟩,⟨Z1286,Z3878,Z1286,Z1286⟩,⟨(R u98 Z1837 98),(R (R Z4104 u103 103) u109 109),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z614,Z2733,Z614,Z614⟩,⟨Z1058,(R (R Z3201 u61 61) u64 64),Z1058,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),Z3916,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1950 98),(R (R Z4127 u109 109) u115 115),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u98 Z2154 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2859,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1167,Z3614,Z1167,Z1167⟩,⟨Z1503,(R Z3995 u107 107),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z340 79),Z2329,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z894 18),Z2965,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1218,Z3763,Z1218,Z1218⟩,⟨(R (R Z1631 u31 31) u64 64),(R Z4055 u109 109),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z497,(R u34 (R u18 Z2560 18) 34),Z497,Z497⟩,⟨(R u82 Z997 82),(R u63 (R u59 Z3037 59) 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z3896,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1866,(R Z4112 u103 103),Z1866,Z1866⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z2752 u119 119) u125 125),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1070,(R (R Z3225 u125 125) u128 128),Z1070,Z1070⟩,⟨Z1428,(R Z3929 u107 107),Z1428,Z1428⟩,⟨Z2019,(R Z4137 u112 112),Z2019,Z2019⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2075695 ok2075695)
