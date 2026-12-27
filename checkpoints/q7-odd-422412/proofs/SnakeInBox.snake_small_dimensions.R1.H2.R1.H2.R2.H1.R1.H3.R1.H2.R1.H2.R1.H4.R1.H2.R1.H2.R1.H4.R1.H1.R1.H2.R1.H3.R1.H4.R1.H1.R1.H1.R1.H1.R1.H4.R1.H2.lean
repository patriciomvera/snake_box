import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1466419) (lf 121510666338460) (lf 131956831289446)) (node (lf 12013756563) (lf 136901614297241) (lf 7315742797) (lf 12013756563)) (node (lf 1286173) (lf 1468229558448218118) (lf 136905573990584) (lf 1286173)) (node (lf 12416524425) (lf 133605361344659) (lf 3187075) (lf 12416524425))) (node (node (lf 11208417415) (lf 133603213598867) (lf 16242229475) (lf 11208417415)) (node (lf 118207768879251) (lf 32438948806682) (lf 62129454063665) (lf 118207768879251)) (node (lf 1812127759) (lf 14564335817) (lf 3326211) (lf 1812127759)) (node (lf 129205167055019) (lf 14832803989) (lf 126454307012636) (lf 129205167055019))) (node (node (lf 13624270987) (lf 16443187381) (lf 62129454243881) (lf 13624270987)) (node (lf 101715094446217) (lf 4362575917) (lf 134706483716307) (lf 101715094446217)) (node (lf 160532187676712) (lf 7315497035) (lf 3162419) (lf 160532187676712)) (node (lf 15906218125) (lf 8120901719) (lf 136351656640566) (lf 15906218125))) (node (node (lf 936836692953890952) (lf 100617327796375) (lf 1117020816129196200) (lf 936836692953890952)) (node (lf 3959644171) (lf 35737953509409) (lf 134706483601589) (lf 3959644171)) (node (lf 127005875298439) (lf 1513271052884082760) (lf 3162451) (lf 127005875298439)) (node (lf 35737416622121) (lf 1794139) (lf 136352327729216) (lf 35737416622121)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 5973352481) (lf 136355146301546)) (node (lf 99516339658901) (lf 106115288604825) (lf 7315497005) (lf 99516339658901)) (node (lf 121508719763613) (lf 117661167575174) (lf 7852499005) (lf 121508719763613)) (node (lf 1400875) (lf 5973385299) (lf 102264782405656) (lf 1400875))) (node (node (lf 11342651529) (lf 1482805) (lf 57181517660230) (lf 11342651529)) (node (lf 118209782145159) (lf 12550824091) (lf 62129386946608) (lf 118209782145159)) (node (lf 1745010702) (lf 1663051) (lf 3178789) (lf 1745010702)) (node (lf 1053937981860438154) (lf 48384350765078) (lf 136349911810076) (lf 1053937981860438154))) (node (node (lf 10537246859) (lf 9002857885867424759956) (lf 13282160193960348811304) (lf 10537246859)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 134156727894194) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 14027432139) (lf 3211577) (lf 12081004712)) (node (lf 26941189316623) (lf 8120901705) (lf 119859250413626) (lf 26941189316623))) (node (node (lf 936845490254872712) (lf 66524279136309) (lf 59930564976683) (lf 936845490254872712)) (node (lf 85232590957988797898440714) (lf 35737886392352) (lf 136355885252788) (lf 85232590957988797898440714)) (node (lf 3288670247) (lf 63227757764691) (lf 3162467) (lf 3288670247)) (node (lf 62126769446953) (lf 120960977617098) (lf 1917034) (lf 62126769446953)))) (node (node (node (lf 4764852231) (lf 11289668611578937106450) (lf 5906235424) (lf 4764852231)) (node (lf 3691192343) (lf 7084382990303170461848) (lf 130307900154029) (lf 3691192343)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 7785381948) (lf 6936696433977169445004)) (node (lf 32438747488267) (lf 7852499029) (lf 126454038577176) (lf 32438747488267))) (node (node (lf 2885804043) (lf 4094107701) (lf 128108608643271) (lf 2885804043)) (node (lf 1253401) (lf 35738222026805) (lf 132506990543024) (lf 1253401)) (node (lf 270361) (lf 129207314784459) (lf 3309861) (lf 270361)) (node (lf 4094042157) (lf 118211661586583) (lf 102266795671606) (lf 4094042157))) (node (node (lf 13758603405) (lf 31339772698647) (lf 132506789404873) (lf 13758603405)) (node (lf 7969822190145161560200) (lf 1581239) (lf 8121131123) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 14832771277) (lf 3178821) (lf 56628540153895)) (node (lf 26391433494542) (lf 119311441764505) (lf 133053390143546) (lf 26391433494542))) (node (node (lf 5570224147) (lf 66524279136297) (lf 58830449360938) (lf 5570224147)) (node (lf 120407060603019) (lf 1679561) (lf 66527500640313) (lf 120407060603019)) (node (lf 7046832169) (lf 12470512451469814947858) (lf 3309929) (lf 7046832169)) (node (lf 16174686383) (lf 1810525) (lf 119861129461846) (lf 16174686383)))) (node (node (node (lf 13355786375) (lf 133603213615283) (lf 194621209362531) (lf 13355786375)) (node (lf 47832446984211) (lf 32439015923739) (lf 1974385) (lf 47832446984211)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 3195139) (lf 8117414155484147122316)) (node (lf 10994736881380184383498) (lf 14832836821) (lf 102265050841116) (lf 10994736881380184383498))) (node (node (lf 10403029131) (lf 12685058227) (lf 127008761233574) (lf 10403029131)) (node (lf 101715631349911) (lf 4094124085) (lf 63779392733266) (lf 101715631349911)) (node (lf 106113677893785) (lf 119860459298954) (lf 3162411) (lf 106113677893785)) (node (lf 15906218155) (lf 118211594469526) (lf 119858981978166) (lf 15906218155))) (node (node (lf 1215997189164187654) (lf 30790016876566) (lf 136905372803273) (lf 1215997189164187654)) (node (lf 3959660571) (lf 1499311) (lf 8121131061) (lf 3959660571)) (node (lf 56628540137479) (lf 15906480269) (lf 3211591) (lf 56628540137479)) (node (lf 792729753094504590) (lf 136903762026649) (lf 126456722931776) (lf 792729753094504590))) (node (node (lf 10403094675) (lf 66524816023577) (lf 129758144315562) (lf 10403094675)) (node (lf 837755303000948874) (lf 1630279) (lf 66527433523256) (lf 837755303000948874)) (node (lf 11342766217) (lf 133605361361107) (lf 3285391) (lf 11342766217)) (node (lf 12953460905) (lf 761885) (lf 131956025983066) (lf 12953460905))))) (node (node (node (node (lf 1138823) (lf 32439284441139) (lf 121510666272924) (lf 133056342933606)) (node (lf 14161240211) (lf 106115288703129) (lf 7315742765) (lf 14161240211)) (node (lf 121506840682651) (lf 127008023060679) (lf 1121530463204868280) (lf 121506840682651)) (node (lf 15637881001) (lf 981902380739747986) (lf 3219847) (lf 15637881001))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 16242262243) (lf 13355901063)) (node (lf 118207768879239) (lf 12685107379) (lf 62129655578704) (lf 118207768879239)) (node (lf 2147696662) (lf 15638077641) (lf 3350935) (lf 2147696662)) (node (lf 129204361715851) (lf 1761367) (lf 128653330300956) (lf 129204361715851))) (node (node (lf 11476885643) (lf 12685058197) (lf 66527500755017) (lf 11476885643)) (node (lf 119307280490633) (lf 4362575901) (lf 134706483716275) (lf 119307280490633)) (node (lf 1417385) (lf 6241787981) (lf 3277107) (lf 1417385)) (node (lf 1433647) (lf 5973401625) (lf 105565599039546) (lf 1433647))) (node (node (lf 936845489046913160) (lf 828762948696850582) (lf 1117024664621220008) (lf 936845489046913160)) (node (lf 6107127819) (lf 35738154893360) (lf 136905641074869) (lf 6107127819)) (node (lf 819750800968704134) (lf 16174948557) (lf 3293523) (lf 819750800968704134)) (node (lf 62125695688745) (lf 50583642456138) (lf 1753174) (lf 62125695688745)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 6174736464) (lf 133057014022256)) (node (lf 117108525703317) (lf 136902151184553) (lf 13429734148749316948012) (lf 117108525703317)) (node (lf 103914386137229) (lf 126457260597382) (lf 7315628093) (lf 103914386137229)) (node (lf 32438747504683) (lf 6241820755) (lf 105563317338136) (lf 32438747504683))) (node (node (lf 13490135177) (lf 3825639475) (lf 57181517660198) (lf 13490135177)) (node (lf 819738705199775878) (lf 12550758555) (lf 132507057856689) (lf 819738705199775878)) (node (lf 1318945) (lf 58829979623499) (lf 3195173) (lf 1318945)) (node (lf 3288703019) (lf 48384350666774) (lf 1425454) (lf 3288703019))) (node (node (lf 95118293049483) (lf 1499191) (lf 13282196222757367775272) (lf 95118293049483)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 134156727763122) (lf 7969714099905612644488)) (node (lf 1368103) (lf 14832738507) (lf 3277113) (lf 1368103)) (node (lf 25841409253391) (lf 5973286937) (lf 126456320278586) (lf 25841409253391))) (node (node (lf 1204243) (lf 35737953558569) (lf 58830516477995) (lf 1204243)) (node (lf 102814874558611) (lf 12953526449) (lf 2039929) (lf 102814874558611)) (node (lf 3825541159) (lf 63228026216531) (lf 3309923) (lf 3825541159)) (node (lf 11216124835161333661736) (lf 120960977617050) (lf 1966192) (lf 11216124835161333661736)))) (node (node (node (lf 2617434119) (lf 11289920813158069854226) (lf 1859683) (lf 2617434119)) (node (lf 5838675991) (lf 1531963) (lf 132507057627309) (lf 5838675991)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 7248511036) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 14564368595) (lf 133051108442136) (lf 58827831894059))) (node (node (lf 5033287691) (lf 7852204085) (lf 127558852821190) (lf 5033287691)) (node (lf 84122774184073) (lf 35738222026797) (lf 132506722107568) (lf 84122774184073)) (node (lf 532513) (lf 120410282221707) (lf 3326245) (lf 532513)) (node (lf 7315267629) (lf 118761685926086) (lf 105565330604086) (lf 7315267629))) (node (node (lf 1171471) (lf 30239992635415) (lf 132506789404841) (lf 1171471)) (node (lf 1269787) (lf 1581231) (lf 66528306159701) (lf 1269787)) (node (lf 30239724199943) (lf 15906513101) (lf 3260741) (lf 30239724199943)) (node (lf 25841342136334) (lf 136903762043081) (lf 136351925076026) (lf 25841342136334))) (node (node (lf 3422773267) (lf 66524279136281) (lf 130307900334283) (lf 3422773267)) (node (lf 120409073885339) (lf 1745097) (lf 66528238960728) (lf 120409073885339)) (node (lf 7046897705) (lf 12470512453668838203410) (lf 3342697) (lf 7046897705)) (node (lf 12953460909) (lf 761947) (lf 131955757547606) (lf 12953460909)))) (node (node (node (lf 10134610055) (lf 133602810945683) (lf 194621209395299) (lf 10134610055)) (node (lf 3691175943) (lf 32989308665898) (lf 62129722695761) (lf 3691175943)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3227907) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 16443449557) (lf 105563585773596) (lf 102815948431499))) (node (node (lf 11476770955) (lf 12148170901) (lf 1908841) (lf 11476770955)) (node (lf 101715094462601) (lf 4094124077) (lf 63779392733234) (lf 101715094462601)) (node (lf 12953329821) (lf 128656552321162) (lf 3244331) (lf 12953329821)) (node (lf 12685025453) (lf 1777753) (lf 126456051843126) (lf 12685025453))) (node (node (lf 11745222795) (lf 30239925518358) (lf 136905372803241) (lf 11745222795)) (node (lf 6107144219) (lf 105565600006318) (lf 13724918087124272185396) (lf 6107144219)) (node (lf 10847144907794660253702) (lf 1712209) (lf 3342663) (lf 10847144907794660253702)) (node (lf 1450033) (lf 136903761928345) (lf 128655746220096) (lf 1450033))) (node (node (lf 10403111059) (lf 94300641436780481642561560) (lf 129207784521898) (lf 10403111059)) (node (lf 981886983818403986) (lf 56629748359175) (lf 136905641238745) (lf 981886983818403986)) (node (lf 15637749927) (lf 133605361377491) (lf 3309941) (lf 15637749927)) (node (lf 16174686377) (lf 121510733455517) (lf 133055537627226) (lf 16174686377))))) (node (node (node (node (lf 1204359) (lf 63225610018867) (lf 121510263619740) (lf 136354877866086)) (node (lf 14161436819) (lf 136902151184565) (lf 7584194637) (lf 14161436819)) (node (lf 103914386186389) (lf 118210990497927) (lf 136904768684216) (lf 103914386186389)) (node (lf 15637749897) (lf 1089988771796639890) (lf 85772107743256) (lf 15637749897))) (node (node (lf 13356032135) (lf 1089971177462849682) (lf 1892455) (lf 13356032135)) (node (lf 118209782161559) (lf 12685107371) (lf 62129655578672) (lf 118209782161559)) (node (lf 2147696654) (lf 15638143177) (lf 3244303) (lf 2147696654)) (node (lf 129205167022219) (lf 48934106587159) (lf 131951865233436) (lf 129205167022219))) (node (node (lf 13624369291) (lf 16443220149) (lf 66527500754985) (lf 13624369291)) (node (lf 119309428007061) (lf 106115557187741) (lf 133605898215603) (lf 119309428007061)) (node (lf 1482921) (lf 7315529805) (lf 3309875) (lf 1482921)) (node (lf 26941189349415) (lf 8120901717) (lf 1523770) (lf 26941189349415))) (node (node (lf 936845490254889100) (lf 1515577) (lf 1925227) (lf 936845490254889100)) (node (lf 6107389979) (lf 35738154893344) (lf 136355885498580) (lf 6107389979)) (node (lf 1035923583082487942) (lf 16174948553) (lf 3342675) (lf 1035923583082487942)) (node (lf 62126769446959) (lf 50583642456090) (lf 1785946) (lf 62126769446959)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 6174736416) (lf 136355548954736)) (node (lf 954862087519248530) (lf 136902151184537) (lf 132507057873101) (lf 954862087519248530)) (node (lf 121508719730837) (lf 1646665) (lf 7785513052) (lf 121508719730837)) (node (lf 58827026571307) (lf 7852433491) (lf 1245208) (lf 58827026571307))) (node (node (lf 1138699) (lf 4094074931) (lf 57181517430822) (lf 1138699)) (node (lf 963853893275631750) (lf 846779546229620890) (lf 132506990739664) (lf 963853893275631750)) (node (lf 4362346525) (lf 58829979607051) (lf 3227941) (lf 4362346525)) (node (lf 4094009387) (lf 47834259308566) (lf 131953073193006) (lf 4094009387))) (node (node (lf 112710479093899) (lf 31339772796967) (lf 13282196226605859799080) (lf 112710479093899)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 133605831098546) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 15906480331) (lf 3309881) (lf 30239724216359)) (node (lf 26391433527334) (lf 8120901657) (lf 128655343566906) (lf 26391433527334))) (node (node (lf 1812127763) (lf 35737953558553) (lf 59380809351242) (lf 1812127763)) (node (lf 120407060603027) (lf 869298094524989600) (lf 66528306077785) (lf 120407060603027)) (node (lf 7046766631) (lf 63227757748243) (lf 3342691) (lf 7046766631)) (node (lf 132503030849709) (lf 120960977551514) (lf 1982578) (lf 132503030849709)))) (node (node (node (lf 10134560903) (lf 11289920815357093109778) (lf 63229100089443) (lf 10134560903)) (node (lf 3691175955) (lf 33539064487963) (lf 130307833036972) (lf 3691175955)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 3162371) (lf 8117414157133615939732)) (node (lf 58827026554891) (lf 14832804051) (lf 136349643374616) (lf 58827026554891))) (node (node (lf 2885902347) (lf 7852236853) (lf 127558852821158) (lf 2885902347)) (node (lf 101715094462613) (lf 35738222026781) (lf 1990771) (lf 101715094462613)) (node (lf 4362346521) (lf 129206375243915) (lf 3211559) (lf 4362346521)) (node (lf 7315365933) (lf 118761685926038) (lf 1490998) (lf 7315365933))) (node (node (lf 3154239499) (lf 30790016974886) (lf 136904835915977) (lf 3154239499)) (node (lf 1946378259) (lf 1532087) (lf 7852679221) (lf 1946378259)) (node (lf 56628540203047) (lf 15906611405) (lf 3293509) (lf 56628540203047)) (node (lf 11879702699) (lf 119311441666201) (lf 1572928) (lf 11879702699))) (node (node (lf 5570256915) (lf 66524816023605) (lf 129758144512202) (lf 5570256915)) (node (lf 120409073868947) (lf 1745101) (lf 66528238960696) (lf 120409073868947)) (node (lf 11879653543) (lf 120410953392339) (lf 3244397) (lf 11879653543)) (node (lf 132504104607917) (lf 761941) (lf 126458467762266) (lf 132504104607917)))) (node (node (node (lf 11208351879) (lf 133603213631667) (lf 133606435250403) (lf 11208351879)) (node (lf 5838659591) (lf 32989308665882) (lf 62129722695729) (lf 5838659591)) (node (lf 2214813719) (lf 14564270279) (lf 3285391) (lf 2214813719)) (node (lf 129205167038635) (lf 14564368533) (lf 1277980) (lf 129205167038635))) (node (node (lf 10403045515) (lf 16443154611) (lf 66528037642343) (lf 10403045515)) (node (lf 119307280507017) (lf 4094124061) (lf 63779392602162) (lf 119307280507017)) (node (lf 12953329817) (lf 1679437) (lf 3309867) (lf 12953329817)) (node (lf 15906250925) (lf 5973401685) (lf 128655075131446) (lf 15906250925))) (node (node (lf 11879424137) (lf 101717107957911) (lf 132506789159081) (lf 11879424137)) (node (lf 3959644179) (lf 1581121) (lf 136905641320661) (lf 3959644179)) (node (lf 127005875314855) (lf 7583965261) (lf 3244363) (lf 127005875314855)) (node (lf 35737416622125) (lf 1117012018962530504) (lf 131954281152576) (lf 35737416622125))) (node (node (lf 12013723795) (lf 136901614297269) (lf 1941613) (lf 12013723795)) (node (lf 981886983818403978) (lf 56630687883271) (lf 136905574121688) (lf 981886983818403978)) (node (lf 12416589993) (lf 120410953375891) (lf 3342709) (lf 12416589993)) (node (lf 16174817457) (lf 121510733389981) (lf 136354072559706) (lf 16174817457))))) (node (node (node (node (lf 1204363) (lf 63225878454323) (lf 6241853473) (lf 131957099724906)) (node (lf 86321931657363) (lf 136901614280857) (lf 7584194605) (lf 86321931657363)) (node (lf 103914386186381) (lf 127008023044231) (lf 7852630077) (lf 103914386186381)) (node (lf 8560118009301034123400) (lf 1089990970819895442) (lf 100065759117336) (lf 8560118009301034123400))) (node (node (lf 10268778631) (lf 1089973376620322962) (lf 57731273482311) (lf 10268778631)) (node (lf 118209782145171) (lf 12550824107) (lf 62129655382064) (lf 118209782145171)) (node (lf 2147663886) (lf 15638012041) (lf 3326235) (lf 2147663886)) (node (lf 837765199746654346) (lf 48384350765126) (lf 133051376877596) (lf 837765199746654346))) (node (node (lf 13624500363) (lf 16443154581) (lf 66528037642281) (lf 13624500363)) (node (lf 119309428007049) (lf 103916399665309) (lf 134156727894226) (lf 119309428007049)) (node (lf 1482925) (lf 7315628109) (lf 3178809) (lf 1482925)) (node (lf 26941189349391) (lf 5973385241) (lf 117660227125306) (lf 26941189349391))) (node (node (lf 936845490254889096) (lf 35737953558581) (lf 59930565173323) (lf 936845490254889096)) (node (lf 50031738707987) (lf 35738154827808) (lf 134706416484532) (lf 50031738707987)) (node (lf 1384489) (lf 1728595) (lf 3318163) (lf 1384489)) (node (lf 62126769446957) (lf 50583642390554) (lf 1884262) (lf 62126769446957)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 6174670880) (lf 136355683172466)) (node (lf 1237015) (lf 136901614182553) (lf 132507057873069) (lf 1237015)) (node (lf 121508719730829) (lf 5436416071) (lf 7785513020) (lf 121508719730829)) (node (lf 58827831877675) (lf 7852466261) (lf 119856968712216) (lf 58827831877675))) (node (node (lf 1812062219) (lf 7852171315) (lf 56631426072614) (lf 1812062219)) (node (lf 963870385950048390) (lf 1548349) (lf 132506990739632) (lf 963870385950048390)) (node (lf 270365) (lf 1486246156249423882) (lf 3260709) (lf 270365)) (node (lf 7315234859) (lf 119311441748167) (lf 136351119769646) (lf 7315234859))) (node (node (lf 11611119757) (lf 31339772796951) (lf 136905372803303) (lf 11611119757)) (node (lf 7969822190145161576584) (lf 1581243) (lf 2007157) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 13758980237) (lf 3350935) (lf 56628003282983)) (node (lf 26391433527310) (lf 136903762043093) (lf 131953878499386) (lf 26391433527310))) (node (node (lf 3422740499) (lf 66524816023607) (lf 59380809351210) (lf 3422740499)) (node (lf 102814874558603) (lf 178126521466952) (lf 66528305946681) (lf 102814874558603)) (node (lf 3825606697) (lf 12470404365078758055954) (lf 3178857) (lf 3825606697)) (node (lf 132503030849705) (lf 120410617757850) (lf 2031736) (lf 132503030849705)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 194620672491619) (lf 11208302727)) (node (lf 5838659603) (lf 33539064422427) (lf 131957301805228) (lf 5838659603)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 3187075) (lf 8117414157133615939724)) (node (lf 10994736874783114616842) (lf 16443416787) (lf 100066027552796) (lf 10994736874783114616842))) (node (node (lf 5033385995) (lf 12416622771) (lf 127558852591782) (lf 5033385995)) (node (lf 119307280507029) (lf 4362575931) (lf 64329148555315) (lf 119307280507029)) (node (lf 10805813401) (lf 129207314768011) (lf 3309863) (lf 10805813401)) (node (lf 11879686315) (lf 118761685827734) (lf 117659958689846) (lf 11879686315))) (node (node (lf 3154239495) (lf 30790016974870) (lf 136904835915945) (lf 3154239495)) (node (lf 1946378251) (lf 1532079) (lf 8121131093) (lf 1946378251)) (node (lf 56628003266567) (lf 14832738445) (lf 3342661) (lf 56628003266567)) (node (lf 11745452199) (lf 136903762043033) (lf 119859653066816) (lf 11745452199))) (node (node (lf 5570453523) (lf 66524816023593) (lf 129758144512170) (lf 5570453523)) (node (lf 120409073868939) (lf 14228750536) (lf 66528238829624) (lf 120409073868939)) (node (lf 12416524455) (lf 133605092925651) (lf 3309933) (lf 12416524455)) (node (lf 16174686381) (lf 761933) (lf 128657491050586) (lf 16174686381)))) (node (node (node (lf 13355835527) (lf 133602945163411) (lf 15705358563) (lf 13355835527)) (node (lf 5838921751) (lf 32989308600346) (lf 62129722499121) (lf 5838921751)) (node (lf 2214813711) (lf 15638012103) (lf 3293443) (lf 2214813711)) (node (lf 129204227498123) (lf 16443482325) (lf 119857237147676) (lf 129204227498123))) (node (node (lf 11476787339) (lf 12416622741) (lf 62129454243913) (lf 11476787339)) (node (lf 119309428007063) (lf 4362575925) (lf 63228495937586) (lf 119309428007063)) (node (lf 368681) (lf 5436448843) (lf 3178801) (lf 368681)) (node (lf 15906349229) (lf 5973401673) (lf 131953610063926) (lf 15906349229))) (node (node (lf 792721504878035080) (lf 12416639143) (lf 1080992019110232232) (lf 792721504878035080)) (node (lf 6107127827) (lf 35738222010401) (lf 136905641320629) (lf 6107127827)) (node (lf 127005338427527) (lf 7583965257) (lf 3260753) (lf 127005338427527)) (node (lf 62125695688749) (lf 1117012018828214424) (lf 133053792796736) (lf 62125695688749))) (node (node (lf 14161207443) (lf 136901614297257) (lf 7584194667) (lf 14161207443)) (node (lf 981886983751221386) (lf 1468220762355195910) (lf 136905574121656) (lf 981886983751221386)) (node (lf 15637815465) (lf 133605092909203) (lf 3252619) (lf 15637815465)) (node (lf 8855301943827497320616) (lf 121510666338508) (lf 128658296356966) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba308c32105ed 0x17042d7861382aa 0x39409146158c0a 0x186620e84328c2f) (w 0x13ca30dc3d505ed 0x3942e5461d887a 0x5ec231461f8bea 0x188e1a486108c43)) (q (w 0xba2312c1550399 0x28c1db462783ca 0x18ae07281248c53 0x12a2316c193039d) (w 0x884004462f89e2 0x14a42c085408c63 0x952109c1410426 0xadc171454184de))) (q (q (w 0xc6c19083b685c7 0x18d618d830a8c67 0x141231bc2370445 0x3c4004463987ae) (w 0x18f62e4863b81da 0x3ac31fc0ef0011 0x155a31ec63d0c83 0x190e29982ef0a46)) (q (w 0xeca30dc3d10c35 0x1c07d464586f6 0x80414e40fb81fa 0x16dc1e085c081fb) (w 0x191e1eb85008b6f 0x5042a485830a55 0x85428e85428a57 0x1544177451d8a5e)))) (q (q (q (w 0x50429185328a5f 0x14ce1be83b48a47 0x11da0d0c1a108f1 0x4340464549883a) (w 0x10b2046c2430742 0x5ec2594243887a 0xc9425943a182ea 0x64c14f46498642)) (q (w 0x17d2326c2bd0c97 0x1452327c5b902aa 0x429486518b02 0x6340ca86538282) (w 0x195e0c981d28cab 0x145628b85150001 0x165228bc4d10979 0x143232cc26d04de))) (q (q (w 0xadc2ea465b87e2 0x10c022847a8cbb 0xfc020847a8cbf 0x1986105829c807f) (w 0x1582331c15504a9 0x11fc28945618b02 0x9ce13985e08ccb 0x129a333c37b07dd)) (q (w 0xaf42cd466988fe 0x19b61cc82f68cd7 0x12b4258817f08c1 0x19c61ca82f68cdf) (w 0x13f4282824109cd 0x14040c1845e8ce7 0x19442a8467589fa 0x194a2a8c2ef0002))))) (q (q (q (q (w 0x442328c2030412 0x502025c04b059a 0xbd420146438c86 0xdec1da44018802) (w 0x18a630d86288807 0xfac33bc39f098d 0x60c280467986f2 0xc741da418389fa)) (q (w 0x14740a0467b8772 0xfbc1a583ea8a3b 0x87610e84cc8cfb 0xf8a33fc4d109ed) (w 0x11419d468187e6 0xb9219dc3eb07d2 0xd5424a46838586 0x1a1e22784b28d0b))) (q (q (w 0x12cc25681bd0d09 0x1a2606c81228d0b 0x128a345c3f307cd 0x13a2346c43f06be) (w 0x1a3e26384cd047a 0x1032348c09f0245 0xfc4206469387e6 0x1a5e1fc840c8d2b)) (q (w 0x3222abc55705dd 0x27c1d54699804e 0x1a7618583b28d37 0x8e1d980230769) (w 0x1a7234fc1350819 0x9fc282469d8046 0x10d40bb850484ff 0x57421a46a188ae)))) (q (q (q (w 0x85c26446a388ae 0x4ac03446a589be 0x10d401283088d4f 0x10e2355c4330d53) (w 0x13f2310c4330c42 0x133c28846ad889e 0x137c10b84ca8d5f 0xf9e07283e68d63)) (q (w 0xfa22aac55505dd 0x5b422646b38662 0x1a720b6c429085e 0xf6428046b5879e) (w 0x1ae607b83ee8d6f 0xce235dc09f04ad 0x1af623b8475008e 0xba235fc44f0959))) (q (q (w 0x147c00046c184da 0x148629080008a3f 0x228cc5190001 0x14a40a040018a36) (w 0x14a629681408a37 0xbba0a0c5310281 0x16042b442ef8aa6 0x14c62c085388a5b)) (q (w 0x228cc5830a31 0x15fc29440018afe 0x14e62bc855e8a53 0x158a177c57905dd) (w 0x159c28f45538ace 0x15562b385548a3f 0x1482293c54f0a4d 0x118425945218a9e)))))) (q (q (q (q (q (w 0x118624a81bd0286 0xb9212ec25d0c6d 0xd54258454f856a 0x158e18a86428abf) (w 0x159e22184450c85 0x19da2b4c51f0a89 0xe5c2664579872a 0x6f424a457f8992)) (q (w 0x14822c0c4ad0966 0x25e093809d012e 0x1ab22c1c2c10a45 0x2141c1467789ba) (w 0x1b161b384ca8d87 0x1a12363c18f0c85 0x76c1734685889e 0x1b2e22784b30d93))) (q (q (w 0x125a366c3070771 0x1b4623d86cf8372 0x6d424585550aed 0x121c24286428aef) (w 0x1b5622786aa8da7 0xb9236bc3670769 0x11fc28646d9826a 0x122e2ba848a8db7)) (q (w 0x15d618184510865 0x10ca36ec4170975 0x10742ba46df8606 0x1b8e20e868e8dc3) (w 0xdca372c41d08e9 0x1b9e1d383ab00e2 0x1ba6246833108e9 0x182375c2cb0291)))) (q (q (q (w 0x2a4366434f869e 0x1bb629185728d9b 0x10d2377c0f10ccd 0x13a2378c439063e) (w 0xd2c35e4245848a 0xeda379c41d0dca 0xadc17346f5860e 0x1be627785108def)) (q (w 0x160237dc4850945 0x12f237ec2f108a2 0xfec17b46ff86ce 0xd54367470187fa) (w 0x103a367c47508f6 0x65a365c6cb06b6 0x12f20cbc5290a76 0x940b14703841e))) (q (q (w 0x97c012c4350866 0x97e21a86a10a0a 0x1c1624683630959 0x19cc383c45905ed) (w 0xf4c1e782f68e13 0x1b7e22a86de8e17 0x1c36219831d0d55 0xf6e1ed83d905ed)) (q (w 0x113c356839f0ce5 0xe641a886108e1f 0xbcc22c86728c23 0x1c4614685048ce7) (w 0xfaa389c2b705c9 0x113c12f471581da 0x99410082628e2f 0x13f421d842c8e33))))) (q (q (q (q (w 0x1c7606981228e37 0x1b2a38fc3810999 0xc8437e46cb856e 0x1bf61a882f68643) (w 0x1c8626f82190995 0x17a391c3670d39 0x1b0c2644725809e 0x107436f46c3898e)) (q (w 0x1c9e24682f68dbf 0x1402394c1b9034d 0x994281472b89c6 0x1c041f6472d899e) (w 0x135410284ba8e5f 0x1cce26885108e63 0x1cd60f381e90a45 0x54622281510855))) (q (q (w 0x84a222c09f024d 0x15ec26d47378456 0xd2c336457b8aaa 0x8d41c7857a8cdb) (w 0xdfc05383b4846b 0x1cee26e84c68e73 0x8d4286473d86ee 0x5f425942358a26)) (q (w 0x11861a684608e7f 0x19ba11cc2390445 0xd2c338446188c2 0xe061c087148ce3) (w 0x1c5622b828f0a09 0x104427c84a105d1 0x1d061cd84e68943 0x1d0e26c84d70da5)))) (q (q (q (w 0x22310c41d0c41 0x170203fc02100fe 0xf342e0474584f2 0x37407085208e8f) (w 0x9d415f82e48e93 0x1d3611985108e97 0x146a3a7c2bf05ca 0x147a3a8c1dd03c2)) (q (w 0x502071c0df01c6 0x131a3a9c1dd03c2 0x10741c9c39b0726 0x1d5e16686ea8eab) (w 0x1e608b80790235 0x1b46372841d0da1 0x1c343acc32505ed 0x13223adc41d0eaa))) (q (q (w 0x52210cc21909be 0x140a3aec2830512 0x1fc1db475f899e 0xe641f547618766) (w 0x1f4004476385ee 0xfb41ca86fc8ecb 0x8f411146fd87de 0x143a3b3c4cd098e)) (q (w 0xc7418547698906 0x1332185c3b9076a 0x8f4266476b86f6 0x194a11ec37b098e) (w 0x88c266476d835a 0x1d8a11ec37b047a 0x5ec0b147638cfa 0x11d20bdc4330872))))))) (q (q (q (q (q (q (w 0x1d8a394c47b0e52 0xbda3b1c3b50cf6 0x53c329476f8606 0x105425c477182ae) (w 0x1dd6298851a8ee7 0x1b023bbc20b04a9 0xc7c1db477983ca 0x7c21c477b864a)) (q (w 0xc0c1db401d803a 0x1dfe3bd82f68efb 0xa6a3c0c44f0869 0x1c9a15cc2030572) (w 0x105425d46498c92 0x18dc3ac84fe8e4f 0x5f425984968eb3 0xc9427f82910286))) (q (q (w 0x11ec1ed82f70c46 0xa9c10c82cf08ee 0x132426380850eb2 0xd3423d46238726) (w 0xebc184475988ee 0x1e0e00181a302f6 0x740ea801900c5 0x69c004815f0872)) (q (w 0x2141538223028e 0xd64246845f0f06 0x88c0a282f106a6 0xd660428759054e) (w 0x75c258843908bd 0x1b0c0d383af03aa 0x11d419883350692 0x5140a384ff06b2)))) (q (q (q (w 0x1d6415382230c6e 0x131c042862305e2 0xea20eac3930992 0x1440344359813e) (w 0x188e33185aa88bf 0x1672361c1310b1d 0x11da3c1c5c501b2 0xc240bd4785891e)) (q (w 0xde416b83390006 0x1e1433a82f70e7a 0x18dc0ce847b0eb2 0x60c28082370292) (w 0x1324263808503aa 0x16fc35d85f28613 0x16ac13282e903ca 0xb5c16785d50d4e))) (q (q (w 0x131c04286370402 0x2e403443398992 0xc9c167877b0522 0xc9c19183390646) (w 0x11dc0e081bd0612 0x52431b819d0f0a 0x13f40c18501046e 0x1324263808503aa)) (q (w 0x7060f285d4810b 0xadc14d41d5894a 0xc261a98494846f 0x10e2191c4af0966) (w 0x107421a4327883a 0x125617c84388673 0x16121c1c3950705 0x163a2c2c5a9079a))))) (q (q (q (q (w 0x10622f9c5fd079a 0xdfc18546378ada 0xfcc1fc859e8ceb 0x1cf626885ec8d4f) (w 0x1b123bdc4150b75 0x8c05546c5899e 0xd0c2b14787876a 0x128c0d8816f0462)) (q (w 0x158e252850f0a1a 0x7943c4c43d0949 0x10cc18d83a08f17 0x32a22ec45d086a) (w 0x12ba3c6c13d0056 0x11407c478f889e 0x1e4e1b282f68f23 0x128a3cac0f307d5))) (q (q (w 0x64c23744a388fe 0xc9418e86188f2f 0x6160c28062863b 0x1e6626482170109) (w 0x5e60ba817900c5 0x10ba360c1350d81 0xf0c2f1479b882a 0xc7c34e479d8b1a)) (q (w 0xe6c324479f8766 0x1926282832309fe 0xbda191c45b0645 0x7e40a444e389c6) (w 0xb442da47a183e6 0xc8e0a183228f47 0x166000852500b1 0x13a62bf84e90991)))) (q (q (q (w 0x3e6001800501f1 0x1aa2292c3f107d5 0x10aa354c619083a 0x1bc423147a5882a) (w 0x11c0d347a7886a 0x69a3d4c47708ea 0x15243728047036e 0x1bb6376844a8a93)) (q (w 0x1eae23b8759092d 0x180e301843d0c1d 0x182a1cbc39709cd 0xdec26344e789a2) (w 0x1eb61bd80228c1f 0x35606b80d50a41 0x140206bc3370d71 0x1cd42ab46af8d5e))) (q (q (w 0x14961b385248f5f 0x1b161f286c50a21 0x95a3a0c7410a09 0x11c33347b18416) (w 0x5542da47b38086 0x3642cf47b58bce 0x1ede22780248b3f 0x16f22cfc0e50b3d)) (q (w 0x16423dcc5b10326 0x18123ddc1550122 0x1d8a3dec5c102aa 0xc94322476386f6) (w 0x10c43cf431f863e 0xbdc33685790c8a 0xfac33e8667063e 0x27c12c431f86f6)))))) (q (q (q (q (q (w 0x734018876c864b 0x994176466d83a2 0x1efe3b283b48f3f 0x96a3e0c1e505cd) (w 0x8cc0a047c38412 0x28c00447c582d6 0x2aa3e4c0a10f8f 0x1c001828704fa)) (q (w 0xe6e1cd84e484fb 0x454088805107fd 0x1f3618c84488f97 0x1e5a0bec17d03fd) (w 0x1c11141ff88fe 0x1f4613782e88f9f 0x1b623e9c3f50aa9 0xafc2c146d984f2))) (q (q (w 0x1bee1ae86fa8b07 0x6623eac7350af9 0xfd42ab47d78062 0x1f5426d47d987ee) (w 0x1f5c0e847d58466 0xfdc3e947d7839a 0x1f6e2b584188fa7 0x1f7613882690a45)) (q (w 0x1b4a3efc0490221 0x14523f0c3c50792 0x113c27f47e381c2 0x122e294848a8fcb) (w 0xb92294c47f08dd 0xcc423c47e78266 0x93c09147e9891a 0xa1428047eb853a)))) (q (q (q (w 0x26c28a47ed89be 0x7660c481d88fdf 0x1eba3f8c087015d 0x133c37f47af86ba) (w 0xe761ce811a8dff 0x11323f9c1e50ded 0x1136215842f0626 0x952255c4ab0049)) (q (w 0x146c3fac271029a 0x37410482a08fef 0x74c090825a8ff3 0x54c0a686528ff7) (w 0xa6c07082bb0ff6 0x1fe615c87f90542 0x146c3f1c0dd0fc5 0x15b43e286dc8ffb))) (q (q (w 0x2543f746dd8a3e 0x15cc20d844c8fdf 0x8bc28847ff8ada 0x200e0c9829a9003) (w 0x201602b80550a3d 0x129c25283170895 0x1b120d8c1b1036a 0x1d4a0dac3f301ca)) (q (w 0x3f40da444b8fa6 0x124c38341b581ca 0x1e4a403c4b10966 0x201e403879386c6) (w 0x20260fd81f70291 0xa7c14d80730e6d 0x1b2615b86c88e6f 0x12ca405c04f00c9))))) (q (q (q (q (w 0x11321b2c45106ca 0x203e291880d8ae6 0x12ba408c8050ea5 0x13442d346498c92) (w 0x165e13785968b4f 0x159210ac5690429 0x1d41b980e90a4e 0x856039821481d3)) (q (w 0x11e2293c03b0231 0xb0c2ce44918922 0x6fc0dd878e8ad3 0x12460ce84908377) (w 0x161a409c3f30a21 0x162a3a2c6590e8a 0x1402139c65904e6 0x3542ab4815850e))) (q (q (w 0xe961d283e481ab 0x52240bc15503a1 0xe94091481983f6 0x9dc2c143a5881a) (w 0xe9607283a49037 0x18aa373c30f0dcd 0xadc37b829f038e 0x113c282462b81ca)) (q (w 0x17c404f85b8903b 0x14441a285768be3 0x7dc40545778a1a 0x207e09982e89017) (w 0x1f62410c04f022d 0x3942d848238b06 0xfec0458112904b 0x20a618b857a904f)))) (q (q (q (w 0x1402415c1e50fa1 0x17aa416c28709be 0x16a2417c5e908fe 0x9bc2f745978b2e) (w 0x22c06648318b6a 0x14ac13d483387b2 0x8043ee82568a57 0x20d6097859a8fbb)) (q (w 0x6de0bf81b70291 0x1e9a3d2c1550f49 0x64c30347a782c6 0x4bc34448378b9e) (w 0xdc62b083708d13 0x162a41cc7830245 0x17ba41dc1330262 0x174a41ec58d079a))) (q (q (w 0x174a41fc5fd01ca 0x1672420c589079a 0x20f4206484387f2 0x4ec0f982ec907b) (w 0x143424d84f2908b 0x211616688448937 0x161642086890b09 0xffa344c34d0961)) (q (w 0x19fc305484786a2 0x74c01a81249093 0x2124306484b80aa 0x21360d2847a9093) (w 0x213e2e280e50bc9 0x102a428c1df0281 0x36c2e4449b8936 0x5fc21a48538b32)))))))) (q (q (q (q (q (q (q (w 0x19942fc417f82ba 0x215e268861c90ab 0x131a09fc13f0361 0x7dc40341b1883a) (w 0x6e60dc814883ef 0xfac1f4821f0f21 0x6fc3d54807899a 0x171e1e085c6837f)) (q (w 0x216627c867f0c05 0x144c28783f90b4d 0x212642c88488b4f 0x158a42cc6970b31) (w 0xdec1f445638da6 0xaf406c829c90b7 0x1b5e1dd86d6857b 0xdec40385790d1d))) (q (q (w 0x171e2e385d2900f 0x173c2e588570ba1 0x217e053853290bb 0x17642ee88570bbd) (w 0x163415b86d890af 0xb5416885d50b8a 0x160c3a982e690c3 0x218e20687d90fa6)) (q (w 0x219627984430266 0x121439985830aad 0x12a42538603088e 0x1026203840903ca) (w 0x2192242c1330fe5 0x9d4242860109ce 0x217442b884904ee 0x121616a82d10b56)))) (q (q (q (w 0x12f427a814b0e31 0x177c21e824309a2 0x1b4c25246038bb2 0x189c278827704ea) (w 0x1c660f283c9078a 0xf241e286030812 0x1ccc103844a8813 0xadc25e813305ce)) (q (w 0x17742e784e70c16 0xed417c83670812 0xf242f180a5076e 0x16ac24283bb0782) (w 0x102616a886105a2 0x134417282b70ba1 0xb64204448589de 0x142c3c585ca8813))) (q (q (w 0x17543e0840d0fe6 0xd7c3a144e785a2 0x10f430e87890952 0x175409984e68953) (w 0xb6416a85ab05a2 0xcdc078872e89cf 0x1cdc004830d106e 0x7840ee838110c6)) (q (w 0xb941f885a50bf2 0x1a5c34986f70e96 0x173c15b84b5081a 0xc3612585ab0266) (w 0x4dc02d804900c9 0x17e40ed83810012 0x1bdc1f8835b0b4a 0x103420886970d26))))) (q (q (q (q (w 0x17742e7830d0266 0xb5443082d109ce 0x39c28a405b8812 0x90c1f2852f02ae) (w 0x10f401683f30df6 0x17642e180090bae 0xb40998718805b 0x1ce41e483c50b56)) (q (w 0xdec1db82f906ce 0xf042f180a5076a 0xb54204805b0776 0xb616c82d110c2) (w 0x6cc1a0814f0c85 0x1364289842d05c6 0x1a0440984ed09de 0x18041e483c50b56))) (q (q (w 0xb641f985cf056e 0xbe401685dd0bf2 0xed41db836706f6 0xeec1e085e3014a) (w 0x218416a840900b6 0x294299402d85a2 0xf041e685e30b16 0x4dc064405b8776)) (q (w 0xed42f14065810e 0x22073c3bb0782 0x2942c2414f80f6 0x185c2f94157811e) (w 0x90e04780a51082 0x442186c08f0245 0x4cc41a4341826e 0x102609985d48703)))) (q (q (q (w 0x16ba273c1330bb1 0xb542e9860d0fe6 0xb6401682d10bc2 0x46611d811889db) (w 0xf9211dc21f0e3d 0x23c285c40d0dae 0x4cc27645338246 0xb6168802d0bc2)) (q (w 0x13cc13b844310c5 0x13b6268867f0e96 0x178c2c2c3c10d25 0xb9c40d82e88b4b) (w 0xcac2ab85550ea6 0x17342d7c74b0d02 0x39428545f38b86 0xd9c2f983f30a17))) (q (q (w 0xf141e4824301ce 0x16942d582d10d26 0xba22d2c2d905aa 0x15dc2aa84ef0ea6) (w 0x1d2c340840f067e 0xd9c1e483c507e6 0x1a4c2e3824301ce 0xb423284990b86)) (q (w 0x142a2aac2d10b56 0xf042f183f30486 0xb542d285550d26 0x6cc2b3424385b2) (w 0x1bdc3a584f30a1e 0xd0c1fa84d1056e 0x112a285c411081a 0x1bdc3a587330792)))))) (q (q (q (q (q (w 0x190a2aac2b709da 0xf141e483f704ee 0x1ccc172850f0366 0xadc37b850b0e96) (w 0x17d416885d709a2 0xb5412185c90bf6 0x218c2a986e68a17 0xfd43a581e10ea6)) (q (w 0xf04208840d0dee 0x190c187842c8aa7 0xb642d545778ace 0x1cdc0e285768b4b) (w 0xfd417281dd03c2 0xd0c15b86f70e96 0x175c125840d0822 0x15de2fa84b505a2))) (q (q (w 0x1d4c27787d30a21 0xadc37b874b05ca 0x16ac2bb84ef8792 0xb6416885c90bae) (w 0x90e16a82430a16 0x178c2bbc37d0011 0x109c2ed83a7066e 0xfb41b384b9082a)) (q (w 0x103427983f107d6 0x11f432d442789a2 0x176c19b847507da 0x39c1b384b9082a) (w 0x178c2c58009014a 0x109c1e083cd00b6 0x17642ef84d10842 0xe14179846080b7)))) (q (q (q (w 0x13da1c2c41106b6 0x103413c86d90a12 0x16442aa859284f3 0x9e605282790b12) (w 0xdd413c877f0b01 0x16c0038333070a 0x10441ad802d0486 0x9e616882d50b56)) (q (w 0x172c37b874b0895 0x13b42a985d0870b 0x178c1d3830f070a 0x9e42bb8411081a) (w 0xfc41f583ed06ce 0x16c2d583e1081a 0x9e612182d105aa 0xc3c1c284ed0bd9))) (q (q (w 0xfc41f58367074e 0x16ac2f1840d0822 0x109e19b8008879b 0x1a541f583ed06fa) (w 0xb5402d8279079a 0x173213cc2d10486 0xadc2e585d10ee6 0x17321e6c4850a22)) (q (w 0x112e25c84150aaa 0xe12230c4ef0ba1 0x12141e684610896 0xadc42043858792) (w 0x39c1f880a50e66 0x11841c2836707d6 0xfba1e6c3c10bc6 0xf042f1885f084e))))) (q (q (q (q (w 0x121428644278776 0x11d41f6847d07e2 0x217c1e68009066e 0x9e41dd83c10bc6) (w 0xb5402d85ab0842 0x16e16c82d10486 0x17120b2c3a102c9 0x178c1f085d50aa6)) (q (w 0xdec16a82d90b56 0x16c25a82d107d6 0xfec34742798486 0xed42138157083e) (w 0xeec1e085e306f6 0x90c02d82d5081a 0x2202dc27907e2 0x166a07ac0f501ee))) (q (q (w 0x1a5c2d1415787f2 0x55c15b829f0326 0x9e62d28859081a 0x9e21d0c0d301e2) (w 0x34c1d0800901da 0x19342cd427981ea 0x16941c285c30bb6 0x34c18680e706ce)) (q (w 0x217c00480f105a2 0x9e41dd83c10bc6 0x16c168850b01ea 0x84e0d5821281eb) (w 0x8ac13b848b0b4d 0xb9c14e82e50356 0x55c1a182b7053e 0x1194206841110b2)))) (q (q (q (w 0x197c069800901da 0x217c00441578842 0x55c1dd83c10bc6 0x3d416a850b0cbe) (w 0x16c016849905a2 0x59413140f58842 0x20404184cc82af 0xf041d0800882cb)) (q (w 0x16c12182d50bc6 0x3c4403426385a2 0x98c1bd821d0012 0x3d420f824302ca) (w 0x9940ab421d80b6 0x55e20884f706b6 0xf04131c8430819 0xe6434e42798bc6))) (q (q (w 0xfa420282f3061b 0x11e4246827906f6 0x24022804301e2 0x3d410e802d00b6) (w 0x133c0ab40458486 0x1ec04184cb01ce 0x16c01680450102 0xb4420482d901ea)) (q (w 0x116199872e805b 0x159a02dc57907fd 0x135c205868b067e 0xfcc27b84f909b2) (w 0x39e15b81b480f7 0x133207ac0a70ec5 0xfa20abc21f06fe 0x17120dac33b0666))))))) (q (q (q (q (q (q (w 0x1b3a10ec59d057a 0x87e2bc868f0ce2 0xcea121c1550a81 0x180213cc2f506f2) (w 0x90e2d685bf0486 0x1c3215ec76f0c89 0x5d41914333889e 0x5d63db844f086a)) (q (w 0x17da139c2730b65 0x6c1db432390aa 0x3941f2401b803e 0xe1609985da803f) (w 0xc8a1d0c1330bad 0x1b12191c5d7056e 0xbcc1ff40fd81fa 0x137c35643cd85e2))) (q (q (w 0xfc407280fc87f3 0x18ac2d24427856e 0x103437c87e6886b 0x11860aa81d28897) (w 0x109e2ea84270bc9 0x1bcc20e835500b5 0xfc4391801e80b7 0x1aba242c05b079a)) (q (w 0xd442af44d984ca 0x1a1433b884689db 0x142616985aa89df 0x132c10082a10326) (w 0x13b41ff8395073e 0x142e07285e903fa 0xd543374427884e 0x1214213455586a2)))) (q (q (q (w 0x15562aa83fe884f 0x9fa213c4270bc9 0x197407e427f88b6 0xfc419183f101ca) (w 0x1e5c2844323884e 0x7c1b384c70826 0x20bc2f4850d099e 0x1794191842707e2)) (q (w 0x972191c5e5090a 0x10c4263425d80fa 0x12161d9842789fa 0x17521d0c3a10819) (w 0xeec1f883a101ce 0x1fbc3ee40e78646 0xd7c29785570996 0x133c26b832d06ce))) (q (q (w 0x126c1f3801f0816 0x142c07e85eb0576 0x17bc2f485b501ca 0xe6416883ff067a) (w 0xfc419183bb01ce 0x4c4206401f8bca 0xf5c1dd83f10b1a 0x7e191801f065b)) (q (w 0x76c0fe84a90bd5 0x1ec132827105da 0x39407e82af0576 0x17942f785e70b6a) (w 0xeec1ef82d10272 0x10041e6805b065a 0x7c1f883230732 0xc14314401f81ce))))) (q (q (q (q (w 0x1d9c03e84cc80f7 0x7c41b240e7876a 0xe6434283de81fb 0x7c2e24305879a) (w 0xdc2196c2d70647 0x14cc2d7875101be 0x1f441e283c9057e 0x20c42da840d0fce)) (q (w 0x12d41d185ef0bd2 0xfc419680df8b56 0xdc619182d50baa 0xf5c1ff83510609) (w 0x17941b884ef0732 0xdc609985c2860b 0x1552182c4090609 0xc1420f8579079a))) (q (q (w 0x37e06f85d48743 0x15e41ff81f109d9 0x8521d1c305083e 0x10bc23087fb0022) (w 0xd9c340846708d2 0xc5411a874f0d3a 0x14cc206840f0776 0x179c2da87b51096)) (q (w 0x13ac25a85d50bd2 0xf3400f83f10b56 0x15e41d083ff067a 0x10241d18305083e) (w 0xc162f2832305aa 0xc1418ac2cf0645 0xe8616b85c4860b 0xe841f8840901bd)))) (q (q (q (w 0x7c2e282d5003e 0xe8601480d081bf 0x57e183815f0871 0x1c07581a90559) (w 0x3ae0a487150f0e 0x2d4050863f0221 0x3ac0a182910172 0xe7c26183ff06ae)) (q (w 0xb5421884850a0a 0x1c841da80230766 0x7c200832d0b8a 0x4d43bc40b981be) (w 0x17542f585b50b1a 0xf5c16a85ab01d7 0x40e0818060826b 0xcb42e281350171))) (q (q (w 0x2e600f830501be 0x10c40a4827d076d 0x9f627e81830a02 0x9f4075c3d701d5) (w 0x2415685ab0336 0xa420cdc2d50c82 0x6a40c18501028e 0x28c00a8103055a)) (q (w 0x3ac00186f50036 0xd5c0cd82d50b56 0x131426083ff06a2 0x171405c837f072a) (w 0xc1420080df065a 0xd440344015803e 0xe7c0be818107fe 0x2e622b81830a0a)))))) (q (q (q (q (q (w 0x13fc1d78177086d 0xa8c28884cf0996 0x43c05c8457055e 0xb2416381490212) (w 0xc1420085c5002a 0xcb406f83f1003e 0x97c21d81d4802b 0x4d42d585eb105e)) (q (w 0x37c19680150b8a 0xc542f28305003e 0x17ac3c585e6802b 0x16ac2ea85ef105e) (w 0xb3c1828015065a 0x103205cc01f0b8a 0x179c34682350812 0xffc19e882f0bd6))) (q (q (w 0x2e4275841f0af2 0xfc425a8305002a 0x5600f85c5059e 0x68205cc3950619) (w 0x155206fc3550696 0x5402d83cd0172 0x95c3dd825481d7 0x161c3a3869e8207)) (q (w 0x198a081c7450206 0x40c2ec85b304e6 0x180427384a08207 0x16ac12a86230f7a) (w 0xafc40041098776 0x2002081c103042a 0x43e01b8215045a 0x9bc12b811d0c4d)))) (q (q (q (w 0xbe430a810f0486 0x2c08187c9076e 0xf8c1f28009006e 0x12d434e836706fe) (w 0x852081c5b50b56 0xf9400480370016 0x132c1b3837f07c6 0x42425a84cf045e)) (q (w 0xeec2f7826f09ee 0x104c0d282a70206 0xfc42da821f08f2 0xffc1aa834b0baa) (w 0xf34191801f0172 0xcb4075801500b6 0xc8c16a8323059e 0x1f2c09582e8803f))) (q (q (w 0xde2ea8265047e 0x14041dd81330819 0x52426f85d5006e 0x76c22d82a50556) (w 0x13b4256849108f2 0xd2c1aa835107e2 0x7940e6403787fe 0x17ac081c7b501d7)) (q (w 0x18040aa85be8213 0x62408485d4821f 0xdc2d584790213 0xd2c1aa801f0802) (w 0x2e41ff832301be 0xc5400a83cd00b6 0x5416a8322802b 0x1cf42f740158bca))))) (q (q (q (q (w 0x1f942278740803f 0x16e142872a806f 0x1ab440e8241072d 0x103c1a384a681bf) (w 0x1d42a8411d86ba 0x5ac0e641358716 0x4c0b5876c82ef 0x7440e7806d006a)) (q (w 0x1b61188127024a 0x5f635f81bd0d0d 0xb9a0c0c1730dd9 0x342036c2e900da) (w 0x1a20c1c1130c22 0x1a2065c0cb0c22 0x118a061c1130186 0x64c1504113828a))) (q (q (w 0x6863a282728337 0x34406780210fe1 0xa3c0148639030e 0x61e22d827f03f6) (w 0x6a623a83490d79 0x6f6355831b0865 0xba20eac8310ba9 0x15cc3e6421f8c5e)) (q (w 0x8be2c1867f09ea 0x12ca11ac2d70b55 0x1c34350423f88a6 0x97e23f850e8487) (w 0x1472139c06f0a39 0x7dc0a4422d845a 0xef41df855684fb 0xa8e15b851284ff)))) (q (q (q (w 0xfaa152c4d10a19 0x153a153c3e90f22 0x9bc2e1412d825a 0x3942e742c78ba6) (w 0xd1c24542c98bf2 0xa8610582a085af 0xeac1d6838906e5 0x143c1c884da860b)) (q (w 0xb5a186c2b70546 0xd2434443158366 0xcb61a4834e8647 0xea219ec13d00d1) (w 0x19a21a3c40d0a4a 0xf6c056434f83ca 0x7042f540ad8e16 0x17ac3e085d48383))) (q (q (w 0xd5e1f983a486ab 0x19dc3f283d90521 0x50c0a381f709ba 0x60618b81808523) (w 0xbb21b9c3c10819 0x1e121d1c1f90512 0x4f41d143a5833a 0x1ee178807a8747)) (q (w 0x61a05cc2f30171 0x13ac0164187826e 0xde0a38036805b 0xc221e6c3d70f59) (w 0xa463c786870522 0x1da2184c4c10765 0x124c25843d98576 0xf8e12e84ca87bf))))))))) (q (q (q (q (q (q (q (q (w 0x1af21f3c4dd084d 0x6dc25643e9892e 0x1d6424681a90962 0x163c04885b8836f) (w 0x3ec01c811a87ff 0x1f3c0d340fb81fe 0xdfc11084cc834f 0x100601e80fe8443)) (q (w 0xe0210ac22b0429 0x16c2213c12b022e 0x99c39a42c7858e 0x10e613787128867) (w 0x1662032c0a100c9 0x452231c2b70586 0xfcc2f240fb81f6 0x11a6028811688cf))) (q (q (w 0x6e623a81b908f5 0x1e6223cc3370ddd 0x53c1f5447b89be 0xdec0118337076a) (w 0x11ec0dc402390b6 0xd40d58196829f 0xbb2242c29d0536 0x167c429448b8506)) (q (w 0x167415a85d48923 0x125e41285b88927 0x19d224dc6670029 0x12d43394005800a) (w 0x26604c87c28953 0xcfe19f834508d9 0x11b60b9816b0855 0x12b63c783530d0d)))) (q (q (q (w 0x1bc2261c41d02c9 0x1074181831d0ec2 0x15fc1c987be8607 0x1ba40db439386ee) (w 0x173420a85ca836f 0x135e3bd85bc898b 0x662277c1930c49 0x52c12d44fd8a7a)) (q (w 0x1d5418e82f68a17 0x14761e08410863b 0xa8a161c2c30b41 0x149637b840f093e) (w 0x87e0f2821f0821 0x9d413b84f10ac5 0x6fe0df847689e3 0x18b431288050fb5))) (q (q (w 0x118420c452f8326 0x146c0a0852d100a 0x7fc29781df03c6 0xc242ba41ff8326) (w 0x1b7c2c082f70636 0x1c2c33b86ad05ee 0x1412184c44f095a 0x1a7218dc45b0e7e)) (q (w 0xf3e17983cf06ee 0x46611182390231 0xeca11cc3e30a05 0xf8e38582f707ce) (w 0x39e1d9843101cd 0x132c218807d0771 0x10c411044c7898e 0x131c27d83b301ce))))) (q (q (q (q (w 0xece1f9840e81cf 0x12dc186c57d0619 0xae423782370e6a 0x131e15b825f08fe) (w 0x1292186c7350619 0x8dc26384b71052 0x97c1c882b908de 0x11fc1518343056e)) (q (w 0x131c18b86c6898f 0x19a4252826b0686 0xadc12f839105c6 0x1042171c47f0546) (w 0x30a18bc49f0fc2 0x8cc17240c3826e 0x127e39a858304be 0x48c172829504ad))) (q (q (w 0x131e268825e852b 0x136615b84d90e25 0x17b212ec25d0a09 0x64c3fc4327864e) (w 0x80c10481fe8a07 0xaf20ffc5030416 0xff61fe83fb0e16 0x8a296c76b0bd9)) (q (w 0x13342f6452f863a 0x14f6328829a899b 0x153e167841d0f51 0x16e3f6805b0e11) (w 0x522002c0050bd9 0x17121fcc17d07f2 0x6c22a8c5e50c56 0x12120d8c6e309c2)))) (q (q (q (w 0x13860b7820b04ce 0xa8410581cb04b5 0x157e098858c8aab 0x33223dc41d08f5) (w 0x178c2c6808907ae 0x158e047809f0122 0x15cc28d813f0535 0x1f8c0b581550396)) (q (w 0x15543d8825b0e92 0x8a402b85eb0ac6 0x16d4105828509d6 0x4fe16882cf0b8a) (w 0x16d42e2820b0439 0x4fe16882cf027e 0xf1c1e5811d01a9 0x163404886970246))) (q (q (w 0x4f402b85eb0b3a 0x16d409f812b0276 0x3560ed82d103fa 0x17b209fc37b0bd9) (w 0x86c2f64217842e 0xa1626f85ec8437 0x17b21bdc4c90bd9 0x10742f643c78996)) (q (w 0x107625a84e48797 0x108a264c6310bd9 0x13042f64423896a 0x89625a82248983) (w 0x17b21c3c4b5070d 0xde42f6437786ee 0xdfe1bf85ec86f3 0x17b2113c4b5044d)))))) (q (q (q (q (q (w 0x199c2f644cb89ba 0x108625a842089bb 0x17b226fc6790bd9 0x1ac42f644e58d1e) (w 0x15de37185ec8ac7 0x17b22bcc6770bd9 0x18642f645878dc2 0x15fe2bf85ec8b17)) (q (w 0x17b22c7c4b50e1d 0x1b942f645918dbe 0x166632285ec8b27 0x17b22cdc6210bd9) (w 0x2142f6423d847a 0x167e36885ec810b 0x17b210cc2190bd9 0x13a42f645a18eb6))) (q (q (w 0x168e35485ec89d3 0x17b22d3c7ad0bd9 0x1d9c2f645ad8c1e 0x16c63d985ec8b5f) (w 0x17b218fc31f0bd9 0x15242f645c78ec6 0x174635285ec8a93 0x17b20abc1570bd9)) (q (w 0x3d42f6423b8476 0x5960b285ec81eb 0x17b200ac0150bd9 0x216c2f6427984f2) (w 0xaf615e85ec8bbf 0x37a00fc4b5003d 0x12d401b40df896a 0x17ce3f685ec806f)))) (q (q (q (w 0x17b21cbc4b5072d 0xa442f643398672 0xe6e25a839a8523 0x17b21e6c3cd0bd9) (w 0x1cec2f643e787ce 0x8e01185ec896b 0x17b224dc49b0bd9 0x8842f6447988f2)) (q (w 0x53e0a785ec8443 0x17b2181c3030bd9 0xc742f644c38986 0xf8e1f185ec863b) (w 0x17b211cc2390bd9 0x100c2f643938726 0xc2618485ec8807 0x17b21e7c3cf0bd9))) (q (q (w 0xff42f640e781ce 0x14be29785ec87fb 0x17b22a7c54f0bd9 0x20b42f643f987f2) (w 0x6c60d885ec8bef 0xb9223dc47b0bd9 0x10c29345ed84da 0x17ee20a846e8a4f)) (q (w 0x45a25bc4b70a1d 0x129207fc07901fe 0x1eba0c0c4a70302 0x1e942d944a786be) (w 0x13da2d9c5d90bb6 0x1e821e3c3c7099e 0x1d7417646038596 0x183e0f0880e8c17))))) (q (q (q (q (w 0x4a2244c4890a25 0x1f42e345138aaa 0x1f611e852d02ca 0xbda0b2c1f10959) (w 0x52211ec3dd095a 0x7b440e86ad0482 0x9bc17243dd83de 0x1b5419984a88aab)) (q (w 0x1856231866a8667 0x66230cc47f0bf5 0xf042504621835e 0x1fcc2d244a184de) (w 0x185423185c28c47 0x7e437580fa88c7 0x2114030805f06a2 0x3bc078803d009a))) (q (q (w 0xcf2030c61b0272 0xb2c166814903f2 0x13403081110306 0x2dc05f80bd0c36) (w 0xc0558139015e 0xa4055404d85a2 0x52030c2d10006 0x1d5c3ef40b7870e)) (q (w 0xc055813900c2 0x12c3ae406185a2 0x2ac09c806101a2 0x12e02682d10006) (w 0x2d442283a30291 0xc055804b0112 0x213c094406185a2 0x14c02083ed058a)))) (q (q (q (w 0x43408581f900be 0x12c05980610eae 0xc0558139011e 0x1d741d0404185a2) (w 0x4e41668757020a 0x2ec175805e8097 0x142406a812880c3 0x89c124839f083a)) (q (w 0x52404480fb002a 0x4e403082ed108a 0xe8c01c803d01a6 0x10407880ef0096) (w 0xc05780ab009a 0x18e201cc08f05a2 0xe43e3403d88b6 0x12e0fa83de8083))) (q (q (w 0x12340fe83630961 0xb9c1c887d4809b 0x18612f866505ca 0x452055c25105d1) (w 0x1bda057c70101da 0x2ce15b871309c2 0x16b417b839f0a5d 0x2ee1e585870dd2)) (q (w 0xf2c0a282170049 0x6e40ae8222817b 0x2f61e58339017a 0xbda05fc451086d) (w 0x2e41f540d18662 0xbc10a40ed86ea 0x1a44222825b064a 0x43622b833881df))))))) (q (q (q (q (q (q (w 0x45617b831d0ef9 0x175c2dc826f09f1 0x153a09cc6930bfa 0xcb2025c48d0096) (w 0x6a402581390256 0xf2c2cd848d0b26 0x212025c58b0876 0x5c09f804b09f6)) (q (w 0x162c19383b902c2 0x57c18183bb063a 0xc37a8307003a 0xe4c2bb40038796) (w 0x5e1e5800706fe 0x7611181130179 0x7427481450f4d 0xbc43ac834d0346))) (q (q (w 0xf2c2d78377022a 0x7600180170012 0xc7408a83770769 0xd34426801c8097) (w 0x12c1e5848d0012 0x61200ec003002e 0x13a40a480bd02fe 0xd5205ec3cb007e)) (q (w 0x109c293811388c6 0x85c1bd8245048e 0x123400e82d1017a 0xd4c01d849b0b56) (w 0x68c0cf81a50b26 0x5c0048043008e 0x12c3ac82f50006 0x17440a440178796)))) (q (q (q (w 0x43200ec3cb0d46 0xf2c01f814902f2 0x4641c08112807f 0xfc2f9828506f6) (w 0x740bd85af075e 0x11d42d5848d06a6 0x68c0cf81a50936 0x1c32f803b066a)) (q (w 0xf2c02587590006 0x50c0d3401d802e 0xce410d81d702c6 0x8840ab80e7099a) (w 0x5c00e800906fe 0xf2c02587590006 0x17ac0ea8626802f 0x724077401d85ba))) (q (q (w 0x27c09382e900ae 0x10a418884f28077 0xc1c193403f8886 0x1772001c0030042) (w 0x5bc39b40218266 0x1122021c2e705ca 0x56428f40478ae6 0x27c35d825b0f8a)) (q (w 0x195c40881cc8097 0x9b404887b0817b 0x43620a860681cf 0xed2089c2af0535) (w 0x43c12c41158142 0x1012087c5bf0b56 0x1c01c40b98172 0x2de05b83828073))))) (q (q (q (q (w 0x73a08cc74f0ea5 0x50e1738139852e 0x83412d4145824a 0x57609f83ea82af) (w 0x4d618783430269 0xba416082770a35 0xa720b1c74b05ce 0x15220bcc29b006a)) (q (w 0x16ba0bfc3cb0956 0x1c2c35641838796 0xdc3244185895a 0x1c2c40e4037889e) (w 0x9040c2419f895a 0x7c42d5419f833e 0x69622d81488347 0x194a0d3c1fb047d))) (q (q (w 0xa2c17641a98322 0x62c0d441d783f2 0x62c0c886508353 0x5020fac29d053e) (w 0xf2c01241fb900a 0x85e28c8558804b 0x102a10dc5130b89 0xd6c1a486fd08ce)) (q (w 0x30c1dd83d50c36 0x414067808d0216 0xa2403280410192 0x157c0fc83a30052) (w 0x18cc17b40298256 0x2d402f806700a2 0xbb407d808b0182 0x46c062801a80cf)))) (q (q (q (w 0x1d5a00dc04f0012 0xa40a4408d8052 0x4ac04682ed0506 0x1c0400d40b58abe) (w 0x24013807b0e4a 0x30431980688037 0x3c408b81110e02 0x2d4027801b0072)) (q (w 0x4ac04682ed0abe 0x2bc1ea878c8037 0x23400d80a1010e 0xed200dc12b0abe) (w 0xd040658083018e 0x21c0a4804f01fe 0x2da034c0070142 0x1ee07d83b5072a))) (q (q (w 0x186c063861108bd 0x52203dc0fb00f6 0x2dc03384011042 0x1ec04580c5076a) (w 0x104176828300d2 0x157c176828300d2 0x1d5c00d80290256 0x1a6200dc2cf0052)) (q (w 0xe6c00a40298146 0x1e408880810492 0xac02e83d7015e 0x2240508065019a) (w 0x89c1cd82488083 0x46c1eb80f1002a 0xe402480cd0222 0x22401480410012)))))) (q (q (q (q (q (w 0xb3c3d082d10506 0x180c00d812b0abe 0x4bc2ce40158036 0x107c2724015802a) (w 0x5600a84088037 0x1ec2014c67b05ed 0x1201cc66105be 0x89415640418142)) (q (w 0x1760f2806c8093 0x152c15d848905dd 0x1d32032c27b0a56 0xea2032c0650462) (w 0x1042033c369077a 0x1f6413f83ab061e 0x34c1a3406987ee 0x3c008879a80db))) (q (q (w 0x1ee105825a80f3 0x20640e82410d59 0x16aa041c16f02ed 0xadc2f6408783da) (w 0x103409a84108113 0x48c093802f0022 0x12d2045c3ab0752 0x76c343408d86f2)) (q (w 0xe641ce40a186b6 0x13c0fb81bb0af2 0x56c28f8536815f 0x1ee04f807a816b) (w 0x18205bc7f30165 0xf042f740c1856e 0x14842b640c38116 0x1d42063c41b018b)))) (q (q (q (w 0x10e42da40c98e96 0x32e2ea85c50bde 0x3362e982c70cfd 0xb9207dc4350ba9) (w 0x171415b80fb03aa 0x3ee20485e50baa 0x1e4a07fc5510b49 0x4dc027880b104e)) (q (w 0x4160e3829e809f 0x15c3f180c90ded 0x1ccc16b850e8193 0x77415b84d10e96) (w 0x42e064814303c2 0x49415b81050ded 0x17bc16c85ab0216 0x32c24c84650b8a))) (q (q (w 0x1c42698702820b 0x1f8c28a85570246 0x154159851b0a46 0x9dc1ae835f00ae) (w 0x87c02e87c104ea 0x2cc2da410b8c4e 0x17bc08585ab05b2 0x171408284650bd6)) (q (w 0xf842a985ee820b 0x1c4c0ea810b8b4a 0x171407d80bb0bc6 0xce432f831e8223) (w 0xc29682610eca 0x178a08bc3cb002e 0x171408b810b8216 0x178a08bc10501f6))))) (q (q (q (q (w 0x45c2da807d0942 0xf2c2f781110bd6 0x4462ea80fb020a 0x137c1bc84c30305) (w 0x4cc08841178796 0x4c09341118baa 0x83c06487e3017a 0x1d2c11b829f0ea2)) (q (w 0x17a40c982b70dee 0x4442e285ef0b4a 0x4e2ea81330196 0x36415a87eb0259) (w 0xfc4069815c817b 0x15ea064c40d0246 0x103c1518511068a 0xf64291411b856e))) (q (q (w 0x46c1fb80690af6 0x99c1a383bf077a 0x48c14a80d304d6 0x192c2d5411b813e) (w 0x17a43c1849305b2 0x20f2088c5c50222 0x171c0ae80a507e2 0x4fc36681110c76)) (q (w 0x16aa052c01301f6 0x3ec1f082d90aa6 0x2942f185c50026 0x4e06581330bde) (w 0x4a052c5c70bc5 0x1b409140138266 0x4e00985d480db 0x1d4207dc29904b5)))) (q (q (q (w 0x4940a181118fc6 0x4d63f985ea825b 0xc520a1c1d90b55 0x1d2c288850f04ee) (w 0x5de15b87130dee 0xf141e484f109e9 0x172c21e84d10c3a 0x17aa0ddc5d30b9e)) (q (w 0x12041b041d98c46 0x14e43e982a5081e 0x103a0f6c5430a8a 0x208c1e28567067e) (w 0x54406684f50582 0x844125826f0aaa 0xfc25d807703da 0x134425c84990e96))) (q (q (w 0x17342e584c50376 0x120c23740778ba6 0x1ff432540cd831e 0x6cc0bb82d90b56) (w 0xb9413a82770a1e 0x1264016800b0dee 0xfc321400b856e 0x9dc1ec84d70b76)) (q (w 0xfdc1fa826f04ea 0xadc22582e502ee 0x17bc268800b09a2 0x4c08280770932) (w 0x11fc34687d88017 0x18243068665093e 0xc5c30341778c0a 0x190c20a803e8377)))))))) (q (q (q (q (q (q (q (w 0x6cc0dd84c70c02 0x112c28783f707ea 0x5bc0bb84d10e96 0x2c15b86f70e26) (w 0x2e082801300ee 0xfe0c781b308dd 0x175203bc1db0285 0x2a4016400b8016)) (q (w 0x27c052402d8b8e 0x6d400440a5811e 0x17043f582e4820b 0x32e07f80ca8287) (w 0x58a07fc3f30a65 0x15440285150ea6 0xcdc00d41638e96 0xb42d4800907f6))) (q (q (w 0x171c26e815d0152 0x42c069813f01ea 0x32c005801301b2 0x1bc109401b8b8a) (w 0xa7c0b7802d84ea 0x1bdc1728123053a 0x6c15b824b0bde 0x171a00dc00b0b8a)) (q (w 0x165c06984790f92 0x1f405e87eb083e 0x36615b82e50b6a 0xd9c3ec830f074d) (w 0xfc409083eb012e 0x16dc1b9851d068e 0x34c07085ef0872 0xb940d080d90bc6)))) (q (q (q (w 0x32c00d85c5056e 0x48a009c0130016 0x1fac14e829f005a 0xb940b780130286) (w 0x6c2e282b70dee 0x1fa405c400b8016 0x1c2d88479054e 0x2c2ea4013827e)) (q (w 0x202005c5d50266 0x69c24681490e16 0x179200dc17d0d7e 0x522016c3bb0d26) (w 0xc7435e86a1091e 0x20623d83cb036e 0x13fa05cc31b07f1 0x1712065c285050e))) (q (q (w 0xba206cc5eb0c46 0xecc2e440f583d2 0x50e1d985e48217 0x1dc207ac26b01e9) (w 0x120bbc0e101ba 0x39407f4005814e 0x1c4c21d872c814f 0x5f615b84a304be)) (q (w 0x27c0c7c0ff0bc5 0x179442785b50c2e 0xd5c2f141a78b8a 0x6d62f285c5014e) (w 0x61438583970769 0x13043564185895a 0x76c13280368377 0x2c0f4c6f70e26))))) (q (q (q (q (w 0x17140ec81ed8b8a 0xbcc1e982bc83ef 0xde41f341f985e2 0x58419386f105ee) (w 0xcc419b831d0012 0x1a8c11d85d10372 0x3c402241618796 0xbdc36484ac808b)) (q (w 0xcec0dd871681e3 0x9e407882f10642 0x58416c86cb07e2 0x6e406085ea8373) (w 0x17140fb81610bd2 0x5860da800b09d6 0x3b438584a905ed 0x1ad2076c4210dd2))) (q (q (w 0xf4c25441b986ea 0x195c10381768377 0x3b415b85e91006 0x51409281dd01a6) (w 0x179c16c85ab0b8a 0x81c08840ed8016 0x1bdc0e38237053e 0x3b4088c057056e)) (q (w 0x3b62e282d90b56 0x1e4c3c281a50965 0xa6c41985e90312 0xac414081371006) (w 0x4b42c68229040e 0x27404981db0f06 0x49c0a28125011e 0x16ac088800b0b8a)))) (q (q (q (w 0x6d407685e305b2 0x17140ec85c50842 0x2b412e409382c2 0x171c18f867d0152) (w 0x4c20f409d827e 0x274054852d0012 0x18a002c0050b8e 0x3e400c80511012)) (q (w 0x14c18583b90052 0x1e4c0918125011e 0x158c1e7800501a6 0x1600580d9027e) (w 0x71c0e280970ffd 0x77402181930322 0x16ac15b86f703c2 0x92c275849905b2))) (q (q (w 0x24c00285e30b8a 0x2c0b085e7036a 0x191a002c5c503b2 0x12ec2c68265099e) (w 0x105410580e70e26 0x1ba42f485e70b6a 0x6ec0dc85c505ee 0x1ed403b40138842)) (q (w 0x1bdc11b80530296 0x16d4105844500f6 0x7b400985e30b8a 0x4e00281b50016) (w 0x16d200cc45505ed 0x129c0be4043800a 0xfd42c6826707ae 0x2dc29286f70e26)))))) (q (q (q (q (q (w 0x10c2e285eb01ce 0x162021c00b0026 0x1ec09a80dd001e 0x1114348802f0b8a) (w 0x1402185e30b6a 0x59416d40438026 0x1460fc813f07c6 0xaf4031c71d0cf9)) (q (w 0x23c21882390996 0x1f409f84030b32 0x19f4048871c80ef 0x1dc1eb870b0b12) (w 0x17a203bc5b5027e 0x14403b85eb0182 0x6d4275807d0796 0x1460058043000a))) (q (q (w 0x7c407e85a30521 0x1416d8077889e 0x24e028800b0086 0x1bdc292843300d1) (w 0x27c2e285eb052a 0x1442f180930b6a 0x5ac05a4051800a 0x24e422814880d3)) (q (w 0xeec1eb869307fd 0x27616881a6812f 0x140414680a707fd 0xed41b384bd099e) (w 0x25e04782d1012e 0xed41db83750edd 0x186c31d867c814f 0xd9c20983b502be)))) (q (q (q (w 0x7c10e85170976 0x2a62e2820b0bde 0x12ec20b81910189 0x82c00f85030ff2) (w 0x163405485ab003f 0x25404d80910bc6 0x274212808f013e 0x7c0ad40a98b8a)) (q (w 0x9c400785190a6a 0x95c12d802f01ba 0x82c05481270246 0x7e21285ef0b8a) (w 0xeec183863b04c5 0x4fc2e384030772 0x7c047809f0bc6 0xf0403640a9813a))) (q (q (w 0xeec1fd82bc815b 0x4fc064815d0cfa 0x34c3c180ad0bc6 0x7c05485ef0246) (w 0x1bfc1da401f813a 0x2a614683d70c8e 0x1ec406e806904b5 0x2a42c640698416)) (q (w 0x23c04f80910bc6 0x522054c5c50416 0xabc17681d701aa 0x72c422813b0536) (w 0x1e0c132800f00d2 0x48c3d8825b005e 0x171410580a9024e 0x100a007c01f084a))))) (q (q (q (q (w 0x2442f1858d07ae 0xf8a034c08f013e 0x18e09f81f900c6 0x17cc38a828d0125) (w 0x1b441c83bb0f3a 0x3c03480630bc6 0xb442da809d003e 0x7e26586b6801f)) (q (w 0x64c23885210c6d 0x114422e802480c7 0x11617880448127 0x1c4204ec61b014d) (w 0x18b42f440b587ae 0x3160d481ce816f 0x76c0e2811305d9 0x105c11984ba8193))) (q (q (w 0x15b4064862d018a 0x1ec0a9814d0e92 0x95c08f80dd04ca 0x4ac212820b0436) (w 0x178c16885b5013e 0x14242e2800f002a 0x1d240c586dc818b 0x200c0bc829b01ba)) (q (w 0x3660a9820b0cc2 0x364289811f0271 0x122c36140c98192 0x4ac07281490eae) (w 0x99409580c881b3 0x1ec105809f04ae 0xb442da80150bc6 0x1c94083860a8193)))) (q (q (q (w 0x17aa013c02700be 0x16d42d585e903fe 0x1fc067405f85a2 0x9641008265099a) (w 0x1bc4015814b04b6 0xcdc19885a105ee 0x114394402b8796 0x16742c6802b0b3e)) (q (w 0x27c095812f0262 0x16d400a85e30796 0x31402f800f022e 0x1c0c1402b85a2) (w 0xf9419483670e52 0x17941e584670d16 0x17c168884f000f 0xae169802b018a))) (q (q (w 0x13b417c80bf05ed 0xfbc1f6830506f2 0x18c3a483290aca 0x195c0ed814b02a6) (w 0x47c07080dd016e 0x17a404f842501a6 0x1161f080150bc6 0xca439780270c75)) (q (w 0xd94031859d0b1a 0x824097813103fa 0x66c029805700aa 0x4ac21280450252) (w 0xac06285ab013e 0x16d400a85e30bd2 0xfa013c2d1001e 0x14fc2b681eb0832))))))) (q (q (q (q (q (q (w 0x5a40a987e30e92 0x47c05b803f8cae 0xd9c1e340458bd2 0xa3413f85ef06b2) (w 0xbb42c6832b04ca 0x4c40fe80630a42 0xabc10082090bca 0x192c0cd805700aa)) (q (w 0x17a401380450252 0x27c095842505ba 0x542f182d10b6a 0xac24c80c5001e) (w 0xf2c04940278b56 0x45c37482f6808b 0x123c35e405f8796 0x1c24880d9009a))) (q (q (w 0x17c2d1845302fe 0xb4401383cb008a 0xac062800f002a 0x14a2003c5c505a6) (w 0x135c2de85bf0f72 0x9e1058502801f 0x55403d400f801e 0x542f185b50192)) (q (w 0xb44007402b85a2 0x9ea007c5e9000e 0xae42a6805f8786 0x20141a380ad0106) (w 0xb4416e81ff021e 0x34c04f85e90326 0x16ac222869101ba 0x78c0ef865080c7)))) (q (q (q (w 0x178c03187a280ff 0x107c2d5800f00fa 0x1802031c00705a2 0x64c230809383fe) (w 0x76c3cf8258816f 0x24c05fc4ef02aa 0x2dc08f864b055e 0x27c16885b50256)) (q (w 0x178c03180938b6a 0x1c20f82d100fa 0x3e2d5800f0bd2 0x125c2dc8357031d) (w 0xb22031c2d1001e 0x3fc2fc40b783fe 0x2dc34885e303fe 0x3c2d585e900c6))) (q (q (w 0x5404985e2801f 0x1c16885ab001e 0xdba007c2d30bd2 0x18e25f84bb071a) (w 0x25a049c0ff0be9 0x3fc2f240978416 0x3163da825a816f 0x5bc32982690bdd)) (q (w 0x118440b87770316 0x1594031841702aa 0x4843a480a90ada 0xf8423280e101ba) (w 0x3c062809f0136 0x1c16985ab0416 0x3542f740c985a2 0x146c0f987f50292))))) (q (q (q (q (w 0xe8c132823105da 0x62c3f78777027a 0x1ed42c68055055e 0x32409286610542) (w 0x16ac16880c50122 0x326105800705a6 0x205c0ed81bf05d9 0xffc0c48265027a)) (q (w 0x96c3fd87770242 0xb44072861f0c9e 0x82c00384210b56 0x3563fb85ee819f) (w 0x17f408e832f0d15 0x1fd40d440d98c1a 0x1574118809701b2 0x72c0e380010eee))) (q (q (w 0x25404d80550bc6 0x49434886610542 0x82c06480cf0246 0xb4c2d5800f08ca) (w 0xa6403f8624812f 0x3142f385eb00ff 0x384052812700ae 0x186c2c640c981a6)) (q (w 0xeec20683f10d66 0x2442f18403027e 0x3240918691011e 0x20fc21d80b48193) (w 0x1ff420d82690856 0x62c0f1856d04aa 0x118440b87490532 0x48404d85f107fe)))) (q (q (q (w 0xb44003864f0c3e 0x15c03f40b581ca 0x193c05a812704b6 0x394070861f0592) (w 0x178a03fc00705a2 0x32403f8691016e 0x3c23282d1012e 0x1e8c00382d30b56)) (q (w 0xb4c01585aa80ff 0x25e00385e68057 0x2d60aa80fb08c1 0x178c04f811f012e) (w 0x5416985ab0b6a 0x9ea04bc2d100fe 0x1534215846d087a 0x2641018805018e))) (q (q (w 0x179c3da825b04b2 0x15c16882dd0bd6 0x25c04f812900aa 0x4c401582d30b56) (w 0x178c003800f08ca 0xb4403f85b5002a 0x27c08f80b4801f 0x17d203fc0150bc6)) (q (w 0x34c09080a508c2 0x2b42a3805e812f 0x1f8c0b785e300da 0x13bc03e820304b2) (w 0x179c42780c50f6a 0x49c02b82d105ba 0x64c01380e5012e 0x1f405b405f800e)))))) (q (q (q (q (w 0x9c02f86910bc6 0x16ac003841f05a2 0x9e2f482d30f46 0xdbc1c4838b0819) (w 0x5bc0a08233097a 0x118440b87770316 0x1594031841702aa 0x4843a4851f0ada)) (q (w 0x384072820b0136 0x3142d5405f81ba 0x18c04f805e80c7 0x17e10585ab08ca) (w 0x72c3bb823101a9 0x6440c581250fde 0x16ac10582a10cc2 0x9c169805f0152))) (q (q (w 0x17c09182d1000e 0x1c169802705a2 0x504134844c80bf 0x62c2b7825508da) (w 0x1fbc28f80c70532 0x29432785f5012e 0x25406980e501c2 0x1a405b40638136)) (q (w 0x19ba04bc09f0bc6 0xfc41ad85df08e6 0xeec33d840d0822 0x2a603e8403027e) (w 0x10bc17c802d076d 0x25c054809302aa 0xb440928055018e 0x26c04a808f08ca)))) (q (q (w 0x16ac003809f0bc6 0x126400382d100c6 0x12ba016c5ab08ca 0x137418f847303fa) (w 0x34c42782d100fa 0x16c027814880c7 0xeec3ce8187009a 0x178c1a388390186)) (q (w 0x34c427812700a6 0xb4c02f802d00c6 0xb4091800f004e 0xb4c013800f00be) (w 0xac013c2d10b6a 0x57 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,1058472920454586482),(2,864793395317973024),(3,15503728826),(5,16644571322),(7,131954348867643),(9,8892195436918758449184),(10,1761313),(11,1058472920454709362),(12,1121524415823773900),(13,9187564045425673167056),(14,9150666024530427109408),(15,1121513417552896114),(16,131954281152545),(17,8670960626972531286130),(18,71032952232041246404968562),(19,106115354812448),(20,968390482211733654),(21,106115355271227),(27,9187564043223495475315),(28,34759015656392787813941270),(29,282276625491981290012196331552),(30,9187564034427402395801),(31,155187370678359314865252504585850755178510),(32,1035946122064060530),(33,864793390754570272),(34,72846451641938078321721458),(35,15053047625036465766440),(36,465521978768795551508016021619),(37,289709102242615255323354742794),(40,1040437079521632288),(44,207175479470407686),(46,508942495175147534),(48,36271980955053267146473504),(50,2434116958795527792160894007705624),(51,63227757764630),(52,1121516711389356055),(54,986336702744494102),(59,616566985868110796246941556850),(60,517972787932028935),(61,517961789863288870),(62,8338914727845095194738),(63,3800295021801906642971),(64,9187564045425673191538),(65,31339235852329),(66,9187577556224219463794),(67,132503030833198),(68,292766415063351321),(69,48384350355478),(70,1121520566727778418),(76,391845606865551379),(78,8523382168583398432918),(80,1121528813869211697),(82,986372988440338455),(83,8523382169133892862102),(85,2398324453952643661847),(87,75264524642080826546430066),(89,34760528316430630261211168),(91,119861196095514),(92,9187564043225643221106),(93,8892389116448727556210),(94,292766415063351325),(95,3914970567320524546525323304755222),(96,36271980955053267146465312),(98,8486321959278500765718),(99,4206335084793312657414),(100,39881606809322947804690952440456273952),(101,1121523862712033394),(102,58830449238061),(104,1058466323184050376),(107,1058466323049701515),(111,9187564043225643245683),(113,222657211752454),(116,282277532887434866873424109578),(117,508942495175229478),(119,282276625233713352284232138758),(120,616566985868101793437880639520),(122,508942495712092192),(127,118203607154714),(129,8486321991165344604202),(130,8634067138824708964486),(132,8855473088860211470383),(133,981886978717335584),(134,8855491060922825105507),(138,972895731106128019),(140,14905383578460452413472),(141,4442144843267478168208034813632544),(159,120410953375858),(160,222104838832168),(161,14630387744),(167,9187537018878160076914),(168,544992186337779753),(171,517944196267687955),(174,990912328974418034),(177,36572404331758890657112070),(182,108807751488354105707528262),(186,75264524655623515695136942),(189,8523413684433464967302),(192,297139765567851497672801648684),(194,616566985868115293249096302707),(203,32038452888361113923944458),(207,9187564043225575891120),(208,1116998272919207993),(209,16174686254),(216,9150643533480057020530),(218,14631256096),(219,1085496717980836020),(222,1044962122311319761),(223,1080993118353334442),(224,131954280636463),(234,136352328237113),(244,75264524642048934333079584),(250,18136064257743956060880902),(252,9187519000632232583282),(253,1918673077040220094479),(266,34456525938062699905761286),(267,179771359182854),(268,1121520564580032626),(272,1017931725836279922),(278,34456636623030742931537938),(279,2454458798891716173517393928585256),(282,1531950),(283,35738087735338),(286,72846304004942242701181104),(289,9187523510829668024489),(303,63779258589244),(305,10469703712),(313,34456525915544702910005271),(318,1121528812594954408),(322,136905640812658),(328,616566985978867821882864173170),(348,32439284441130),(350,69823546729544850863652978),(353,1035913683047817277),(356,1080983769819512859),(369,297139765530791377438882824240),(388,9187564043225575850098),(390,297140067983800868063471370289),(399,1049459124130234482),(400,1085496168560664777),(401,132504910127280),(402,47832514355238),(409,9187564043226314358899),(412,1058473471284396146),(419,8080367507011749019670),(423,508965587134193711),(440,105565598990369),(441,66526628208672),(450,128655746220065),(459,134704335847539),(466,1085496717980688557),(485,129208120270962),(486,9187464955233519591538),(487,1121522765482598514),(493,136903761952921),(494,9187564043225642967215),(497,75264155635162102235725938),(500,8855495625552462184620),(510,75264155662188648540119154),(513,986407080079573106),(516,1572897),(528,15436898419),(529,15705333875),(546,47832447057934),(550,108807751488354105707266086),(560,463901001343385614),(563,1785949),(564,8117490733720645378202),(566,56631425966121),(578,262461424392744853085664690216),(586,127008760971335),(593,62129588469840),(596,1121528812863561843),(598,1121528813870227632),(603,517973337419776051),(611,544998784414605372),(612,842271545871089778),(613,136905641074802),(614,124258908258418),(619,8634112154473641828406),(620,9187451376808766169120),(623,1017933926604423282),(625,1121531011081502901),(627,126456722931745),(638,14905446625006609326090),(645,91812912316438),(650,213856219643910),(653,213308745809960),(655,222652312666118),(656,224851335921670),(658,508957339790303264),(661,36270136028414079079350296),(662,1017933926738837618),(664,3186987),(670,148570638399424978352305422342),(672,544971292731129894),(682,544971293066715168),(688,3187027),(692,10469515325),(698,1085494518957662409),(700,9187564043225643262066),(703,124259109585010),(704,1085496168627699916),(705,224854490456104),(706,66526561099808),(711,9187564043225978830963),(712,9187537021627811831922),(716,986407080079966322),(721,8671014676764995158130),(723,986407080079450226),(726,1099002568590942322),(729,579425458704555252495883436079),(731,1117010367546597430),(739,986406526230118514),(763,1121515066619011186),(765,517973337956999210),(775,19940691821694616254324426744403427366),(777,463924642386993199),(780,517976086736068650),(784,10994750418568285085706),(786,463901001410535466),(787,508942495779250208),(794,126457864577158),(796,1121523864993988761),(798,707150362641645626),(805,481918149437284378),(809,1918659564040838266886),(810,32340684347767820887670790),(812,1116976274834137143),(818,62129588371516),(822,151044402599570505968350543878),(830,120410617782426),(831,66528171720760),(832,6107578442),(833,35737886261277),(835,1121528813870252208),(840,47832447057946),(841,6107627552),(845,48384350666807),(851,14631010397),(854,1121530463808970968),(860,986403780672577675),(861,47832514355250),(864,35737819283481),(871,1080993118353596618),(873,4169455099202062680104),(877,63779258589276),(884,1085496717980950733),(891,35738087718944),(896,121510733349021),(898,132506923630797),(899,1121528814004502732),(901,136903762043084),(905,35738087784480),(906,1121523315305160857),(909,9187577545770603692070),(915,522480785875066930),(919,986399382491603098),(920,63228495716405),(936,1747432393037717551),(937,1819489987075645487),(940,129207784546474),(943,1121523865061097589),(954,164380478373928),(960,1121528813870399654),(969,16174973137),(970,990912328639144093),(973,517972787932479526),(978,4243233079294842822703),(981,1080993118353195178),(986,126456051392551),(992,508942496047685664),(1000,544971292731113504),(1003,90068884532268669761585190),(1010,1121530463808970936),(1012,1085496717511073962),(1013,2213875032562933694490),(1015,213858702778378),(1017,508942495980576800),(1026,222654258888719),(1030,123314861323729655803740198),(1031,297139463151911136130586968102),(1034,1121530462130839705),(1035,463901001410535438),(1036,132503232192684),(1038,1121528813870317752),(1039,4362534960),(1041,418874352126631976),(1045,4464621008333423632416),(1047,16108044397),(1051,8855491099955487432747),(1053,12886147105),(1057,1278045),(1064,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x47c03f803f039d 0xb440c985b505ba 0xabc05f85e6805b 0xb4c2d5802d0c96) (w 0x4ac00784990bd2 0x542f1809f000e 0xac01382d10b6a 0x16d403f85e6805b)) (q (w 0x1c16985ab05a2 0xabc0fa403f804e 0x31c132846d05da 0x1ed40fe809904b2) (w 0x15c02a82d10bce 0x178c04f812b0252 0xfc16885b5002a 0xb423282d30b56))) (q (q (w 0x9c00780070056 0x85c17f40078b8a 0x3e04f809b012a 0x9e10682050ca9) (w 0xae093825b00ae 0x15c12d821504b1 0x13f2016c02f02aa 0x205c01a81ab0a3e)) (q (w 0x25404d812108c2 0x48c0168126806b 0x16dc1ad80b8805b 0xfe206840f0776) (w 0x1c9a026c37d0229 0x13e2f385ef09a2 0x16aa029c07d0bc5 0x70c16d405b83de)))) (q (q (q (w 0x18e0e1817a80bf 0x16aa03fc1c302e9 0x70c012409387ba 0x1160e18044804b) (w 0x178a03bc0770b55 0x1c0054097802a 0x12f421d875e8133 0xed417c8367085a)) (q (w 0x2a612d808f076e 0x10c056c0070ba9 0x1c2044043800e 0x10b205fc043016b) (w 0x16424e85e70022 0x49c13386f7061a 0xadc38987eb01c2 0x824127824d0bd6))) (q (q (w 0x1bdc0b78267090a 0x13ac23282b70e26 0x171405680bf0132 0x171406481b48023) (w 0x2d405f824b0022 0x7c38385048023 0x4c2e1401f87b6 0x2cc2ea4013800e)) (q (w 0x44003801308ca 0xefc0b580648027 0x1ec35d8067080e 0x2c404b809f0d36) (w 0x4a02cc20b1076 0x1cba009c0070812 0x34c00f82f10662 0x48c2c682650b3a))))) (q (q (q (q (w 0x1a40448713017a 0x2b42e280990022 0x1c20481b50026 0x4e003805e8023) (w 0xdc2008c0110496 0x115c121401f800e 0x1960f284a480bf 0x1a1a033c3db1029)) (q (w 0x1a4c1ad83bb0126 0x1752034c5c90216 0x46003801100a2 0x42028c00700a1) (w 0x132008c0070812 0x38401c404d87ae 0x1aec0b5804b0a56 0x82c04b809f00f6))) (q (q (w 0x12ec26880cd09aa 0x82c20a84bf06da 0x7c41d80b1012e 0x1c021838509ce) (w 0x43430040398022 0x2b402880388087 0x52c24a80588097 0x1c005807b09d6)) (q (w 0x2e00880970846 0x17a401084c70bdd 0x12c00f82b70022 0xb8435d4059800e) (w 0x25c12f84d505c6 0x13ac010820b056e 0x1c2f4800b00b2 0x12c00f80390022)))) (q (q (q (w 0x12e16081808017 0xe3c26d405988fe 0x128a03dc6db081a 0x208c1af84110632) (w 0xafc2c1857d00f6 0x170c04c84eb00c2 0x170c00580f5000e 0x442e685cf000e)) (q (w 0x1f04133804a80c3 0x12e41581e50c4e 0x10b200fc01f00c1 0x12742ff815905f6) (w 0xfd40cb853d0da6 0x14940f3830d0182 0x9ac13382b70dee 0x46c02940618e26))) (q (q (w 0x38403086070592 0x92c15b87130fd6 0x264275801f0016 0x144008841f015a) (w 0x824402400b815a 0xae423082370ea6 0x1fcc30088370dee 0x4400580ad003e)) (q (w 0x2e05a80ad00a2 0x7e0c681dd0c49 0x14620880a105d1 0xb9417482bf0c1d) (w 0x186135880e80a7 0x96415f81e104e5 0x1ee17282e904aa 0x11641f6832305ed)))))) (q (q (q (q (q (w 0xeec26c850507e2 0x137c05285e30116 0x107c12581b500fa 0x1bdc0ed80390016) (w 0xadc3f580d304ca 0x2642e280110e26 0xe60038409015a 0xda023c583008d)) (q (w 0x207201bc2650346 0x6f203ec2650776 0x23c34384ad014e 0xba412c83bb03b6) (w 0x52c22780ad00a2 0x2c00884230f02 0x1a401b80990072 0x7a401c80990016))) (q (q (w 0x26401c800b015a 0xdc00a8332806f 0x26401c80110846 0x76c14840378016) (w 0x2c125800705d2 0x4405680990072 0x21c02d814880a3 0x132c1428639047a)) (q (w 0x20743f285890642 0x44028826504da 0x2c01c8099089e 0x2b2028c037015a) (w 0x3c202dc0510e26 0x20743f283210996 0x44028805b04ca 0x2b401c800b0132)))) (q (q (q (w 0x5403b4011806e 0x92c00380370022 0x4c04c800b0072 0x8c402c400b8496) (w 0x2e00585b48023 0x1c00580050159 0x1e1498005816a 0x12005c2350009)) (q (w 0x13240024013833a 0xde07b8004802b 0x1201cc0f30009 0x1c0cc4051855a) (w 0x16e16a800480b3 0x12034c2a90009 0xb3c00240778556 0x226003863c810f))) (q (q (w 0x12049c6b90009 0x1e5400240998432 0x2b606b80048143 0x3a2058c0070fad) (w 0xe9400240b3800e 0x2f61108004816b 0x3ba05fc0070c41 0x1c01d40c1800e)) (q (w 0x1602480048077 0x8b201ac0070069 0x1c0164049800e 0x1e003807a805b) (w 0x1bc03884d7097d 0x15bc0b6406f812a 0x12e2038c7ef001e 0x34091407b86d6))))) (q (q (q (q (w 0x1a4401f400d824a 0x742ea403f8bc6 0x492061c00b003b 0x19b2063c127006a) (w 0x6240e5800500d6 0x6b43ba80b0800b 0x6bc3ba80be80d7 0x2fe33682e68163)) (q (w 0x17402b80050205 0x189c07a82af04ce 0x16d42ea81e50f82 0x1762988058800b) (w 0x11040ca800f0055 0x18643cd802b887e 0x17642ed85b302aa 0x33600885fe8193))) (q (q (w 0x33e102826704a9 0x181c00f806100a5 0x142f5401f8086 0x2142002c0870016) (w 0x11840e68083100a 0x6fc028404382aa 0x83410280430312 0x554192825b0402)) (q (w 0x4cc04f84210bb2 0x8400585b5012e 0x96c17e80268087 0x55430c879b0882) (w 0x4cc2ec85db0b66 0x16d404b800b013e 0x21c00280210086 0x26c0f08654800b)))) (q (q (q (w 0x49c40b80c700de 0xa3c01e4021819e 0x1d443f78258804f 0x17540ea80cf0fa2) (w 0x21c0aa803d80aa 0x17bc0058465018e 0x11e18c80468087 0x9bc2aa8167045d)) (q (w 0x18142ec814909a2 0x1405a84990086 0x13da021c0870842 0x9bc2aa84f5008e) (w 0x10e02185b4808f 0x14e102826904a9 0x105428f81510281 0x1bc04d8195031a))) (q (q (w 0x14c0938461018e 0x6cc0fd406182aa 0x54432a85fb039a 0x17a40278415041a) (w 0x554029806100ae 0x1484406404f8016 0x1bc04d8171032a 0x10ac093881708c2)) (q (w 0x13c2f7406182aa 0x1584071836e809f 0xc64224856f0ae2 0x19fc27a84bd0712) (w 0x13440a6825104a6 0x5c427a406f8136 0x7440e9865504e2 0x179a029c06f00a6))))))) (q (q (q (q (q (q (w 0xcc329404f809e 0x17ec23880790906 0x13c2da403388c2 0x1c2c05440438086) (w 0x96c132809f0bc6 0x1be005815504aa 0xc4c17f81730649 0x554309842b089a)) (q (w 0xe5c17c871a80f3 0x178c38583b5076e 0x2c0aa808f013e 0x9ac3a880be8107) (w 0x15c04385150baa 0x83423280c700aa 0x20c12c806f040a 0x6dc2f3800b02aa))) (q (q (w 0x20e21080050086 0x186063841500c1 0x8ac23686550065 0x48c12c825b00e6) (w 0x1e943cd831300e2 0x15c02a85e9082a 0x13ac24c815500c2 0x10c04185e70016)) (q (w 0x1022002c5b5000a 0x160028033810e 0x108408481470f55 0x10e043800b000a) (w 0x3aa02ec05d0a35 0x1f04313826b00d6 0xc4c007406b83ca 0x1e6c01587a4801f)))) (q (q (q (w 0x15402e402b82aa 0x3ac01081ad0056 0x3243e0862704d6 0x7c2ee402182aa) (w 0x55400e84eb0042 0x9bc066401d8452 0x17640f287c10c4e 0x16d4043801d0c02)) (q (w 0x76002800b0086 0xf6c03384a909c5 0x15cc25b8078803f 0x14429082af0ab6) (w 0x11f40378201041a 0x18940c484770eb2 0x31c02a80570842 0x86275800b08ca))) (q (q (w 0x20143f7820d0189 0x842ea87530ea2 0x7424c80050452 0x179c0638055010e) (w 0x55a010c00b08ca 0xf42f7402b812a 0x21c23280c70042 0x16d400585e702aa)) (q (w 0x6b417385da8043 0x1e420a8059010e 0x148429d855b0ae6 0x126401580570002) (w 0x205c01884eb02aa 0x13c00585e70c4a 0x194a000c01d0042 0x1542ea81e103ba))))) (q (q (q (q (w 0x8a4015806100ae 0x404381550932 0x74002804f09d6 0x16d400585e70042) (w 0x134402340018066 0x7c03b8758800b 0x17542c681630bde 0x2440068465018e)) (q (w 0x34c0058123012a 0x58c01385ee803b 0x742ea858d0292 0x27c04880950bc6) (w 0x179c0638123001a 0x119400080d30016 0x16d421080b5010e 0x3d415f80b0803b))) (q (q (w 0x18043e0804b0206 0x19b200fc4650bb2 0x33c3e081e501ea 0x7c0aa85d50bd6) (w 0x34092809500aa 0x21c00080d30246 0x362da800b003a 0x17a43d2800f0f35)) (q (w 0x15409185e702aa 0x4069800d024a 0x19b2000c5b50016 0x1f0407a80ab04ce) (w 0x17542f581c10c4e 0x3602b8123012a 0x17bc01e81c90fa1 0x72412c400f8baa)))) (q (q (q (w 0x7e05581d0803b 0x178a010c0870ba9 0x7942f5402b888a 0xc60058127003e) (w 0x15ac3a984170e61 0xc4010403d81c6 0x76c0cf81848063 0x2c093808f003e)) (q (w 0x994341859c8087 0x163c06f881d0142 0x1754021802a808f 0x94c25f4043810e) (w 0x104c0c4836703a6 0x13e37487e90cfa 0xeec32c867f0b29 0x2c02780a7013a))) (q (q (w 0xf42fe404f811e 0x34c02781e1000a 0x24404d8125003e 0x1194212800b024e) (w 0x84021802b0932 0x12f2015c0310002 0x1ac402824d00ea 0x9ac13385070282)) (q (w 0x12c31387c1090e 0x175421285eb001a 0xd6c0238142801b 0x21c2ea801b0e16) (w 0x6e000844f0e0a 0x1792018c3bb0115 0x1ab402384cf00f6 0xccc04f84130062)))))) (q (q (q (q (q (w 0x342ea801b0bc6 0x2c232802b010e 0x21c007400d8002 0xac005800d001f) (w 0x20bc0258020801b 0x2c00084250bd6 0x1344029401b801a 0x26c04a85e10bb6)) (q (w 0x4dc38084688043 0xb9434182af0b52 0x94432a81d28057 0xac04e403184ce) (w 0xafc3a980e30bfa 0x18242ca803105ca 0x26c0488095011e 0x7c0f0812501a6))) (q (q (w 0x784002800b024e 0x2c0938425003e 0x140438020800b 0x49403f8499084a) (w 0x178c2ba81270016 0x1fc0078423088a 0x2c21180010036 0xdca000c5b5001a)) (q (w 0xd7c00884471046 0xd3c31387c100ca 0x2002c47f03ca 0x16d2000c03300b6) (w 0x342006c58d04da 0x17c012814f08aa 0x179c048802c801f 0x2c000858d0b6a)))) (q (q (q (w 0xa403b87e88037 0x6a00fc13f0b8e 0xec2da401b9076 0x178c006800b0002) (w 0x163436085b4801b 0x1c0e481268043 0x6842c685b50122 0x7940ee85eb0612)) (q (w 0x2c000802103b6 0x20ec00685d51076 0x1e02d801b0baa 0x52417884570b45) (w 0xf2c04c801307d2 0x4e01a80fe801b 0x4005802d0bcd 0x1e04380068037))) (q (q (w 0x86000802d0015 0x7e409f867d07c5 0xd2c36740298002 0xf5c01180bb057a) (w 0x41e5808d000e 0x16c005808d001e 0x15fa007c0010796 0xbda011c4df00d2)) (q (w 0x8c00586e9008a 0x3c06180010796 0x2b4004400f80b6 0x1c1e6813f009a) (w 0x3c00d40238002 0x16d401185e3013e 0x75440f402380b6 0x17ac00585d503ca))))) (q (q (q (q (w 0xf4400f40238046 0x2b400485a70146 0x1c000813f0082 0x178c04f801a803f) (w 0x3c011801f0057 0x53a007c05b0b6a 0x1c5417b8009066a 0xf5c2c88003017a)) (q (w 0x7e00083cb000e 0x17c3ac80190049 0x132c00f800b001a 0x3c00083cb010a) (w 0x6c01a80b6801b 0x662da800b0bce 0x119400c802b0b69 0x36061800d001e))) (q (q (w 0x18142fe80130041 0x16c00640138016 0x660008080801b 0x9c1e785f704f9) (w 0x64000800707ae 0x64015800f001a 0x662da800f001a 0x804229850b0671)) (q (w 0xec40d884cd0292 0x5c001808f00c6 0x41e580b50016 0x17942c285ee8007) (w 0x3400780030bc6 0x1502001c5b50032 0x7842f381550092 0x1f44172809503ba)))) (q (q (q (w 0x1194009826f0036 0x16d401580010016 0x64001800f0baa 0x22001c40900b6) (w 0xf340268029006e 0x572004c001000e 0x3601c800107fa 0x17a42b488430cc9)) (q (w 0x1f4036400f8bd6 0x27c000800b0076 0x2600780090bc6 0x7242ad858305cd) (w 0x15c1d680c10602 0xef4135802f0166 0xec0918127077e 0x10941f08001068e))) (q (q (w 0x29400580390202 0x342f180010072 0xd2c20240098012 0x14b400a81050126) (w 0x1c1e6813f009a 0x1f02006c001011a 0x27c01086010586 0x2c20f800d0bc6)) (q (w 0x20bc286400f8012 0x16b40ae84cf07e2 0x1802009c001083e 0x178c01085ff000a) (w 0x3c01c80a50026 0x1600480010016 0x19f431a831f0b01 0x4fc2cc800d0112)))))))) (q (q (q (q (w 0xf8400383cd07ae 0x140158001083e 0x1600185d50012 0xa4409b80af1031) (w 0x1c000844f0196 0x1600285b48013 0x189c3e080110bd1 0x109427585eb03ca)) (q (w 0x362ea80030016 0xf5c2bc87930171 0xfa007c001000e 0x42ce85e501b6) (w 0x14006800f0d4e 0x26001800d0012 0x1a04090846b03a5 0x17a405b87b5085e))) (q (q (w 0xbe41b385e70bca 0x6c04783b7076a 0xc005800707ae 0x2401580050012) (w 0x743e840038b6a 0x1609385ef03aa 0x100c01c83bb04c5 0x1754002808f014a)) (q (w 0x600580030002 0x2c003c0050ba9 0xc00085e3013e 0x38c08c40018b6a) (w 0x26c09285e508ce 0x48405b40098fa2 0x175400285ef0012 0x600080030016)))) (w 0x42f1809f000d 0x16c2da80030016 0x870812 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1235,(R (R Z2378 u112 112) u126 126),Z4154⟩,⟨(R u65 Z449 65),Z1430,(R u62 Z2761 62),(R u65 Z449 65)⟩,⟨Z671,(R (R Z1769 u33 33) u39 39),(R (R Z3120 u123 123) u128 128),Z671⟩,⟨(R u82 Z1010 82),Z2109,Z3866,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z128 65)⟩,⟨Z542,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2878,Z542⟩,⟨(R u15 Z735 15),(R u98 Z1836 98),Z3327,(R u15 Z735 15)⟩,⟨Z1064,(R u98 Z2161 98),Z3955,Z1064⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2654,(R u65 Z233 65)⟩,⟨Z605,(R u62 Z1515 62),Z2946,Z605⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z3553,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u48 Z2229 48),Z4048,(R u82 Z1121 82)⟩⟩,⟨⟨(R u72 Z401 72),Z1381,(R Z2697 u114 114),(R u72 Z401 72)⟩,⟨(R u15 Z632 15),Z1623,Z3001,(R u15 Z632 15)⟩,⟨Z963,(R (R Z2034 u8 8) u39 39),Z3697,Z963⟩,⟨Z1187,Z2276,Z4077,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,(R u48 Z2453 48),Z4160⟩,⟨Z497,Z1437,(R u62 Z2773 62),Z497⟩,⟨Z713,(R (R Z1794 u97 97) u103 103),(R u62 Z3196 62),Z713⟩,⟨Z1023,(R u34 Z2119 34),Z3924,Z1023⟩⟩,⟨⟨(R u72 Z184 72),Z1288,(R (R (R Z2615 u55 55) u59 59) u179 179),(R u72 Z184 72)⟩,⟨Z558,(R u95 Z1485 95),(R (R (R Z2884 u55 55) u64 64) u184 184),Z558⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1852,Z3488,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3959,(R Z1072 u81 81)⟩⟩,⟨⟨(R u72 Z275 72),Z1337,(R Z2670 u50 50),(R u72 Z275 72)⟩,⟨Z612,Z1534,(R (R Z2960 u123 123) u125 125),Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),Z3582,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1135,(R u48 Z2240 48),Z4055,Z1135⟩⟩,⟨⟨(R u72 Z405 72),Z1398,Z2710,(R u72 Z405 72)⟩,⟨Z643,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z3017 u114 114) u126 126),Z643⟩,⟨(R u18 Z971 18),Z2067,Z3765,(R u18 Z971 18)⟩,⟨Z1200,(R (R Z2323 u111 111) u125 125),(R (R Z4109 u39 39) u103 103),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1256 u17 17),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u1 Z101 1)⟩,⟨(R u15 Z518 15),Z1441,Z2789,(R u15 Z518 15)⟩,⟨Z718,(R u34 Z1801 34),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z718⟩,⟨Z1037,(R u34 Z2134 34),Z3934,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),Z2623,(R u1 Z206 1)⟩,⟨Z565,Z1501,(R (R Z2909 u119 119) u128 128),Z565⟩,⟨(R u48 (R u15 Z784 15) 48),Z1886,Z3495,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u18 Z1087 18),Z2211,Z4034,(R u18 Z1087 18)⟩⟩,⟨⟨(R u72 Z288 72),Z1349,Z2679,(R u72 Z288 72)⟩,⟨Z617,(R u127 (R u95 Z1586 95) 127),(R u62 Z2966 62),Z617⟩,⟨Z926,(R u98 Z1942 98),Z3632,Z926⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2253,Z4062,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z421 1),Z1403,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u1 Z421 1)⟩,⟨Z653,(R u98 Z1735 98),Z3091,Z653⟩,⟨(R u18 Z983 18),(R Z2088 u33 33),Z3799,(R u18 Z983 18)⟩,⟨(R u72 Z1218 72),Z2329,Z4114,(R u72 Z1218 72)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1268,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u65 Z118 65)⟩,⟨Z528,Z1464,Z2859,Z528⟩,⟨Z722,(R u34 Z1813 34),Z3319,Z722⟩,⟨(R Z1048 u17 17),(R u98 Z2154 98),Z3945,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),(R u65 Z225 65)⟩,⟨Z597,(R u62 Z1507 62),(R (R (R Z2933 u59 59) u61 61) u185 185),Z597⟩,⟨Z815,(R (R Z1900 u97 97) u103 103),Z3517,Z815⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z4040,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2690,(R (R Z323 u8 8) u39 39)⟩,⟨(R u15 Z621 15),(R u127 (R u95 Z1597 95) 127),(R u62 Z2978 62),(R u15 Z621 15)⟩,⟨Z937,(R u98 Z1950 98),Z3644,Z937⟩,⟨(R Z1178 u119 119),Z2265,Z4073,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z437 65),Z1413,(R (R Z2750 u119 119) u125 125),(R u65 Z437 65)⟩,⟨(R Z665 u79 79),Z1746,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z665 u79 79)⟩,⟨(R u82 Z999 82),Z2096,Z3823,(R u82 Z999 82)⟩,⟨(R u72 Z1225 72),(R u62 (R u48 Z2345 48) 62),Z4129,(R u72 Z1225 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1236,(R (R Z2379 u112 112) u126 126),Z4155⟩,⟨(R u65 Z450 65),Z1432,(R u62 Z2762 62),(R u65 Z450 65)⟩,⟨Z701,Z1780,(R Z3121 u123 123),Z701⟩,⟨(R u82 Z1011 82),(R Z2112 u97 97),Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z129 65)⟩,⟨Z547,(R u95 Z1474 95),(R (R (R Z2880 u55 55) u64 64) u184 184),Z547⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1837 98),Z3328,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,Z2170,Z3956,Z1065⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2655,(R u65 Z237 65)⟩,⟨Z606,(R u62 Z1516 62),Z2947,Z606⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3559,(R u82 Z906 82)⟩,⟨Z1129,(R u48 Z2230 48),Z4050,Z1129⟩⟩,⟨⟨(R u72 Z402 72),(R Z1391 u123 123),(R Z2699 u114 114),(R u72 Z402 72)⟩,⟨(R u15 Z633 15),(R (R (R Z1628 u31 31) u64 64) u160 160),Z3007,(R u15 Z633 15)⟩,⟨(R Z964 u81 81),(R u72 Z2053 72),Z3704,(R Z964 u81 81)⟩,⟨Z1189,(R (R (R Z2297 u47 47) u61 61) u173 173),(R (R Z4103 u39 39) u103 103),Z1189⟩⟩⟩,⟨⟨⟨Z88,Z1248,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4162⟩,⟨Z498,Z1438,(R Z2776 u50 50),Z498⟩,⟨Z714,(R (R Z1795 u97 97) u103 103),(R u62 Z3197 62),Z714⟩,⟨Z1025,(R u34 Z2122 34),Z3925,Z1025⟩⟩,⟨⟨(R u72 Z185 72),(R u18 Z1290 18),(R (R (R Z2616 u55 55) u59 59) u179 179),(R u72 Z185 72)⟩,⟨(R Z559 u79 79),(R u95 Z1487 95),Z2898,(R Z559 u79 79)⟩,⟨Z777,Z1860,Z3489,Z777⟩,⟨(R u18 Z1077 18),(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z4022 u39 39) u103 103),(R u18 Z1077 18)⟩⟩,⟨⟨Z281,Z1341,(R Z2671 u50 50),Z281⟩,⟨Z613,Z1538,(R (R Z2961 u123 123) u125 125),Z613⟩,⟨Z917,(R u98 Z1936 98),Z3585,Z917⟩,⟨Z1141,(R u48 Z2241 48),Z4059,Z1141⟩⟩,⟨⟨Z406,Z1399,Z2719,Z406⟩,⟨Z650,(R u95 Z1637 95),Z3071,Z650⟩,⟨(R u18 Z972 18),Z2076,Z3773,(R u18 Z972 18)⟩,⟨(R Z1208 u8 8),(R (R Z2325 u111 111) u125 125),(R (R Z4110 u39 39) u103 103),(R Z1208 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1259 u17 17),Z2488,(R u1 Z102 1)⟩,⟨(R u15 Z519 15),Z1447,Z2795,(R u15 Z519 15)⟩,⟨Z719,(R u34 Z1802 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z719⟩,⟨Z1038,(R u98 Z2145 98),Z3937,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R (R Z2641 u119 119) u123 123),(R u1 Z207 1)⟩,⟨Z593,Z1502,(R (R Z2910 u119 119) u128 128),Z593⟩,⟨(R u48 (R u15 Z787 15) 48),Z1887,Z3496,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z4035,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1355,Z2680,Z300⟩,⟨Z618,(R u127 (R u95 Z1588 95) 127),Z2968,Z618⟩,⟨Z934,(R u98 Z1943 98),Z3637,Z934⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2257,Z4063,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z423 1),Z1404,Z2732,(R u1 Z423 1)⟩,⟨Z654,(R u98 Z1736 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z654⟩,⟨(R u18 Z985 18),(R Z2089 u33 33),Z3800,(R u18 Z985 18)⟩,⟨(R u72 Z1222 72),(R u62 (R u48 Z2332 48) 62),Z4120,(R u72 Z1222 72)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1271,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z125 65)⟩,⟨(R u15 Z529 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2871,(R u15 Z529 15)⟩,⟨Z723,(R u98 Z1826 98),Z3321,Z723⟩,⟨Z1057,(R u98 Z2157 98),Z3946,Z1057⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1322 82),Z2647,(R u65 Z226 65)⟩,⟨Z599,(R u62 Z1509 62),(R (R (R Z2934 u59 59) u61 61) u185 185),Z599⟩,⟨(R u72 Z817 72),(R (R Z1901 u97 97) u103 103),Z3521,(R u72 Z817 72)⟩,⟨(R u82 Z1113 82),Z2223,Z4044,(R u82 Z1113 82)⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2691,(R u72 Z329 72)⟩,⟨(R u15 Z622 15),(R u95 (R Z1600 u79 79) 95),(R Z2989 u50 50),(R u15 Z622 15)⟩,⟨(R Z940 u17 17),Z2011,Z3651,(R Z940 u17 17)⟩,⟨Z1182,Z2269,Z4074,Z1182⟩⟩,⟨⟨(R u65 Z443 65),Z1420,(R (R Z2752 u119 119) u125 125),(R u65 Z443 65)⟩,⟨(R Z667 u79 79),Z1756,Z3111,(R Z667 u79 79)⟩,⟨(R u82 Z1000 82),Z2102,Z3848,(R u82 Z1000 82)⟩,⟨(R u72 Z1227 72),Z2362,Z4130,(R u72 Z1227 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1239,(R (R Z2381 u112 112) u126 126),Z4156⟩,⟨(R u65 Z452 65),Z1433,(R u62 Z2767 62),(R u65 Z452 65)⟩,⟨Z703,Z1781,(R (R Z3122 u123 123) u128 128),Z703⟩,⟨(R u82 Z1012 82),(R Z2114 u97 97),Z3918,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u81 81),Z2594,(R u65 Z130 65)⟩,⟨Z548,(R u95 Z1475 95),(R (R (R Z2881 u55 55) u64 64) u184 184),Z548⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1839 98),Z3385,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2174,Z3957,Z1069⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2656,(R u65 Z238 65)⟩,⟨Z607,Z1529,Z2958,Z607⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3560,(R u82 Z907 82)⟩,⟨Z1130,(R u48 Z2235 48),(R (R Z4053 u39 39) u103 103),Z1130⟩⟩,⟨⟨(R u72 Z403 72),Z1394,Z2700,(R u72 Z403 72)⟩,⟨(R u15 Z634 15),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z3012 u114 114) u126 126),(R u15 Z634 15)⟩,⟨(R Z966 u81 81),(R u72 Z2056 72),Z3706,(R Z966 u81 81)⟩,⟨Z1191,(R (R (R Z2299 u47 47) u61 61) u173 173),(R (R Z4104 u39 39) u103 103),Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4163⟩,⟨(R Z510 u66 66),Z1439,Z2782,(R Z510 u66 66)⟩,⟨Z716,Z1799,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z716⟩,⟨Z1027,(R u34 Z2125 34),(R (R Z3928 u39 39) u103 103),Z1027⟩⟩,⟨⟨Z194,(R u18 Z1293 18),(R (R (R Z2619 u55 55) u59 59) u179 179),Z194⟩,⟨(R Z560 u79 79),(R Z1498 u125 125),(R (R Z2906 u119 119) u128 128),(R Z560 u79 79)⟩,⟨(R u15 Z780 15),Z1872,Z3491,(R u15 Z780 15)⟩,⟨(R u18 Z1081 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4030,(R u18 Z1081 18)⟩⟩,⟨⟨Z282,Z1343,(R Z2673 u50 50),Z282⟩,⟨Z614,Z1540,(R (R Z2964 u123 123) u125 125),Z614⟩,⟨Z922,(R u98 Z1937 98),Z3586,Z922⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 Z2242 48),Z4060,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,(R (R (R Z2721 u55 55) u61 61) u181 181),(R u1 Z417 1)⟩,⟨Z651,(R Z1658 u128 128),Z3085,Z651⟩,⟨(R u18 Z974 18),Z2080,Z3774,(R u18 Z974 18)⟩,⟨Z1212,(R (R Z2326 u111 111) u125 125),(R (R Z4111 u39 39) u103 103),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1260 u17 17),Z2499,(R u65 Z116 65)⟩,⟨(R u15 Z524 15),Z1453,(R (R Z2804 u114 114) u126 126),(R u15 Z524 15)⟩,⟨Z720,(R u34 Z1810 34),Z3317,Z720⟩,⟨Z1039,(R u98 Z2148 98),Z3938,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),(R u1 Z211 1)⟩,⟨Z594,Z1503,Z2912,Z594⟩,⟨(R u48 Z796 48),Z1888,Z3500,(R u48 Z796 48)⟩,⟨(R u18 Z1094 18),(R (R Z2219 u111 111) u123 123),(R (R Z4038 u39 39) u103 103),(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2681,(R u15 Z314 15)⟩,⟨(R u15 Z619 15),(R u127 (R u95 Z1592 95) 127),(R u62 Z2972 62),(R u15 Z619 15)⟩,⟨Z935,(R u98 Z1948 98),Z3639,Z935⟩,⟨(R u95 Z1157 95),Z2258,(R (R Z4067 u39 39) u103 103),(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z424 1),Z1407,(R (R Z2747 u119 119) u125 125),(R u1 Z424 1)⟩,⟨Z663,(R u98 Z1739 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z663⟩,⟨(R u82 Z997 82),Z2091,Z3813,(R u82 Z997 82)⟩,⟨Z1223,(R u62 (R u48 Z2341 48) 62),Z4127,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1274,Z2525,(R u65 Z126 65)⟩,⟨(R u15 Z530 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2872,(R u15 Z530 15)⟩,⟨(R u15 Z725 15),(R u98 Z1827 98),Z3324,(R u15 Z725 15)⟩,⟨Z1058,(R u98 Z2158 98),(R (R Z3949 u39 39) u103 103),Z1058⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2652,(R u65 Z231 65)⟩,⟨Z600,(R u62 Z1510 62),(R (R (R Z2935 u59 59) u61 61) u185 185),Z600⟩,⟨(R u72 Z820 72),Z1905,Z3524,(R u72 Z820 72)⟩,⟨(R u82 Z1115 82),(R u48 Z2224 48),Z4045,(R u82 Z1115 82)⟩⟩,⟨⟨(R u72 Z391 72),Z1370,Z2692,(R u72 Z391 72)⟩,⟨(R u15 Z630 15),Z1606,Z2994,(R u15 Z630 15)⟩,⟨Z952,(R u48 Z2025 48),Z3665,Z952⟩,⟨Z1184,(R Z2270 u112 112),Z4075,Z1184⟩⟩,⟨⟨(R u65 Z446 65),Z1424,Z2753,(R u65 Z446 65)⟩,⟨(R Z668 u79 79),Z1766,(R (R Z3118 u123 123) u128 128),(R Z668 u79 79)⟩,⟨(R u82 Z1007 82),Z2103,Z3849,(R u82 Z1007 82)⟩,⟨(R u72 Z1228 72),Z2364,Z4131,(R u72 Z1228 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1242,(R u48 Z2448 48),Z4158⟩,⟨Z486,Z1436,(R u62 Z2768 62),Z486⟩,⟨Z705,Z1792,(R u62 Z3195 62),Z705⟩,⟨Z1021,(R Z2115 u97 97),Z3923,Z1021⟩⟩,⟨⟨(R u72 Z172 72),(R Z1287 u81 81),Z2597,(R u72 Z172 72)⟩,⟨Z554,(R u95 Z1484 95),(R (R (R Z2883 u55 55) u64 64) u184 184),Z554⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1841 98),Z3449,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3958,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),Z2665,(R u65 Z239 65)⟩,⟨Z611,Z1532,(R (R Z2959 u123 123) u125 125),Z611⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3581,(R u82 Z910 82)⟩,⟨Z1132,(R u48 Z2236 48),Z4054,Z1132⟩⟩,⟨⟨(R u72 Z404 72),Z1395,Z2706,(R u72 Z404 72)⟩,⟨Z637,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z3016 u114 114) u126 126),Z637⟩,⟨Z970,Z2064,Z3756,Z970⟩,⟨Z1197,(R (R (R Z2300 u47 47) u61 61) u173 173),(R (R Z4108 u39 39) u103 103),Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z4165⟩,⟨Z512,Z1440,Z2783,Z512⟩,⟨Z717,(R u34 Z1800 34),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z717⟩,⟨Z1032,(R u34 Z2131 34),Z3930,Z1032⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u1 Z205 1)⟩,⟨(R Z564 u79 79),Z1500,(R (R Z2907 u119 119) u128 128),(R Z564 u79 79)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z1875 u33 33) u39 39),Z3493,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1083 18),Z2198,Z4032,(R u18 Z1083 18)⟩⟩,⟨⟨(R u72 Z287 72),Z1344,Z2678,(R u72 Z287 72)⟩,⟨Z616,(R u127 (R u95 Z1583 95) 127),Z2965,Z616⟩,⟨Z924,(R u98 Z1938 98),Z3613,Z924⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2252,Z4061,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z420 1),Z1401,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z420 1)⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3087,Z652⟩,⟨(R u18 Z981 18),(R Z2086 u33 33),Z3793,(R u18 Z981 18)⟩,⟨Z1215,(R (R Z2328 u111 111) u125 125),(R (R Z4112 u39 39) u103 103),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z117 65)⟩,⟨(R u15 Z525 15),Z1455,(R (R Z2805 u114 114) u126 126),(R u15 Z525 15)⟩,⟨Z721,(R u34 Z1811 34),Z3318,Z721⟩,⟨(R Z1046 u17 17),(R u98 Z2151 98),Z3944,(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),(R u1 Z212 1)⟩,⟨Z595,(R u62 Z1504 62),Z2921,Z595⟩,⟨(R u72 Z814 72),Z1898,Z3505,(R u72 Z814 72)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z4039,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2682,(R u15 Z317 15)⟩,⟨(R u15 Z620 15),(R u127 (R u95 Z1594 95) 127),(R u62 Z2977 62),(R u15 Z620 15)⟩,⟨Z936,(R u98 Z1949 98),Z3641,Z936⟩,⟨(R u95 Z1166 95),Z2259,Z4069,(R u95 Z1166 95)⟩⟩,⟨⟨(R u1 Z426 1),Z1412,(R (R Z2748 u119 119) u125 125),(R u1 Z426 1)⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z3094 u59 59) u64 64) u188 188),Z664⟩,⟨(R u82 Z998 82),Z2093,Z3816,(R u82 Z998 82)⟩,⟨(R u72 Z1224 72),(R u62 (R u48 Z2343 48) 62),Z4128,(R u72 Z1224 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1277,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z127 65)⟩,⟨(R u15 Z531 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2875,(R u15 Z531 15)⟩,⟨(R u15 Z726 15),(R u98 Z1828 98),Z3325,(R u15 Z726 15)⟩,⟨Z1059,(R u98 Z2160 98),Z3951,Z1059⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2653,(R u65 Z232 65)⟩,⟨Z601,(R u62 Z1513 62),(R (R (R Z2938 u59 59) u61 61) u185 185),Z601⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),Z3545,(R u18 Z890 18)⟩,⟨(R u82 Z1120 82),(R u48 Z2228 48),Z4046,(R u82 Z1120 82)⟩⟩,⟨⟨(R u72 Z400 72),(R u95 Z1372 95),(R Z2696 u114 114),(R u72 Z400 72)⟩,⟨(R u15 Z631 15),Z1618,Z2995,(R u15 Z631 15)⟩,⟨Z962,(R u48 Z2028 48),Z3692,Z962⟩,⟨Z1186,(R Z2275 u112 112),Z4076,Z1186⟩⟩,⟨⟨(R u65 Z447 65),Z1429,(R u62 Z2755 62),(R u65 Z447 65)⟩,⟨(R Z670 u79 79),(R (R Z1768 u33 33) u39 39),(R (R Z3119 u123 123) u128 128),(R Z670 u79 79)⟩,⟨(R u82 Z1009 82),Z2106,Z3854,(R u82 Z1009 82)⟩,⟨Z1230,(R (R Z2376 u112 112) u126 126),Z4153,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
