import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16376553682) (lf 141838208024582) (lf 141838208024582)) (node (lf 53330676293649) (lf 3195205) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979639883) (lf 119857237147676) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150593986187708924056) (lf 133055269191766) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 118209782161559) (lf 712759) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499286) (lf 3490145) (lf 1499286) (lf 1499286)) (node (lf 53331750412361) (lf 136350046027806) (lf 53331750412361) (lf 53331750412361)) (node (lf 123709890978005) (lf 136354877866086) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 102815008792731) (lf 2072769) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 3187075) (lf 35738222026797) (lf 35738222026797)) (node (lf 133605092925651) (lf 113261912113206) (lf 133605092925651) (lf 133605092925651)) (lf 1585320401323032608)) (node (node (lf 18144022470681) (lf 3408159) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 136349106503696) (lf 1630279) (lf 1630279)) (node (lf 5839052823) (lf 113262583201856) (lf 5839052823) (lf 5839052823)) (lf 15839617226))) (node (node (node (lf 1695889) (lf 139104933028083) (lf 1695889) (lf 1695889)) (node (lf 7046897705) (lf 3457359) (lf 7046897705) (lf 7046897705)) (node (lf 14832738507) (lf 136349911810076) (lf 14832738507) (lf 14832738507)) (node (lf 1558296054712647706) (lf 128657491050586) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 1253401) (lf 16712114393) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 3342697) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573325) (lf 1687630) (lf 123709085573325) (lf 123709085573325)) (node (lf 123709890863261) (lf 138554169589866) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 119857371906203) (lf 1974497) (lf 119857371906203) (lf 119857371906203)) (node (lf 68723839311901) (lf 3416479) (lf 68723839311901) (lf 68723839311901)) (node (lf 5973385299) (lf 126456051843126) (lf 5973385299) (lf 5973385299)) (lf 1013430876934635680)) (node (node (lf 18144022437905) (lf 3309861) (lf 18144022437905) (lf 18144022437905)) (node (lf 117661570236615) (lf 105563317338136) (lf 117661570236615) (lf 117661570236615)) (node (lf 118761685827734) (lf 128655746220096) (lf 118761685827734) (lf 118761685827734)) (lf 68726792478797))) (node (node (node (lf 14228324501) (lf 991335) (lf 14228324501) (lf 14228324501)) (node (lf 7852204085) (lf 3391835) (lf 7852204085) (lf 7852204085)) (node (lf 1504246261309063238) (lf 113260301500446) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 120410617757850) (lf 126458870415456) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1269787) (lf 1711436585662906428) (lf 1269787) (lf 1269787)) (node (lf 136352328261784) (lf 3408241) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709085573265) (lf 1884262) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298167940976811344076) (lf 138555109113976) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 121508719730843) (lf 3293443) (lf 121508719730843) (lf 121508719730843)) (node (lf 175926223011872) (lf 3383707) (lf 175926223011872) (lf 175926223011872)) (node (lf 16443416787) (lf 138550679928886) (lf 16443416787) (lf 16443416787)) (lf 1900775)) (node (node (lf 53328528793617) (lf 3522875) (lf 53328528793617) (lf 53328528793617)) (node (lf 7047159881) (lf 128653061865496) (lf 7047159881) (lf 7047159881)) (node (lf 53332287234073) (lf 123159127523406) (lf 53332287234073) (lf 53332287234073)) (lf 202317723697256))) (node (node (node (lf 30238650327047) (lf 942167) (lf 30238650327047) (lf 30238650327047)) (node (lf 3691405335) (lf 3318163) (lf 3691405335) (lf 3691405335)) (node (lf 14027448519) (lf 126454441230366) (lf 14027448519) (lf 14027448519)) (node (lf 68725987057755) (lf 138553498501216) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 32437673615371) (lf 16980484317) (lf 32437673615371) (lf 32437673615371)) (node (lf 1540283) (lf 3539313) (lf 1540283) (lf 1540283)) (node (lf 8855378520966094717072) (lf 2031736) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9298154428528259072156)) (node (node (lf 157232310509594) (lf 3514795) (lf 157232310509594) (lf 157232310509594)) (node (lf 1679561) (lf 1179664) (lf 1679561) (lf 1679561)) (node (lf 16443482325) (lf 126456320278586) (lf 16443482325) (lf 16443482325)) (lf 13282196222757367775272)) (node (node (lf 35736342732817) (lf 3473729) (lf 35736342732817) (lf 35736342732817)) (node (lf 14564335817) (lf 86871887822876) (lf 14564335817) (lf 14564335817)) (node (lf 123709622509769) (lf 136353267253326) (lf 123709622509769) (lf 123709622509769)) (lf 1990771)))) (node (node (node (node (lf 13422952585) (lf 1990866) (lf 13422952585) (lf 13422952585)) (node (lf 106113677893785) (lf 3293509) (lf 106113677893785) (lf 106113677893785)) (node (lf 119860593524939) (lf 123155772080156) (lf 119860593524939) (lf 119860593524939)) (node (lf 51133398212635) (lf 136353804124246) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 118209782210711) (lf 13798705061769037660214) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 3514795) (lf 1515577) (lf 1515577)) (node (lf 62128917192783) (lf 1490998) (lf 62128917192783) (lf 62128917192783)) (node (lf 123709890977997) (lf 138553901154406) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 120407194837147) (lf 2040049) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 3219847) (lf 35738222026781) (lf 35738222026781)) (node (lf 133605361377491) (lf 117659958689846) (lf 133605361377491) (lf 133605361377491)) (lf 1585320401054597152)) (node (node (lf 18144022470673) (lf 3473695) (lf 18144022470673) (lf 18144022470673)) (node (lf 118211393167559) (lf 85772107743256) (lf 118211393167559) (lf 118211393167559)) (node (lf 118211661586583) (lf 119859653066816) (lf 118211661586583) (lf 118211661586583)) (lf 1933547))) (node (node (node (lf 1695903) (lf 139104664576213) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 3539279) (lf 7315365933) (lf 7315365933)) (node (lf 15906480331) (lf 1294366) (lf 15906480331) (lf 15906480331)) (node (lf 1558296054712582170) (lf 131956025983066) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 48932092846103) (lf 16712114361) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023577) (lf 3359083) (lf 66524816023577) (lf 66524816023577)) (node (lf 114912858316945) (lf 1753174) (lf 114912858316945) (lf 114912858316945)) (node (lf 139103322218653) (lf 136355548954736) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 119859250954395) (lf 1974465) (lf 119859250954395) (lf 119859250954395)) (node (lf 138551351550108) (lf 3473789) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852466261) (lf 128655075131446) (lf 7852466261) (lf 7852466261)) (lf 1892455)) (node (node (lf 35736342749209) (lf 3326245) (lf 35736342749209) (lf 35736342749209)) (node (lf 126457663258823) (lf 113259898847256) (lf 126457663258823) (lf 126457663258823)) (node (lf 118211594469526) (lf 131954281152576) (lf 118211594469526) (lf 118211594469526)) (lf 138554573168874))) (node (node (node (lf 1237015) (lf 991319) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 3473755) (lf 1499191) (lf 1499191)) (node (lf 183623811194954) (lf 117658348077086) (lf 183623811194954) (lf 183623811194954)) (node (lf 1810525) (lf 128657893703776) (lf 1810525) (lf 1810525))) (node (node (lf 32437673631771) (lf 1711436585126035516) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 3457393) (lf 1531963) (lf 1531963)) (node (lf 123709085556881) (lf 1917034) (lf 123709085556881) (lf 123709085556881)) (lf 8265136760400524181660)) (node (node (lf 8117288054694580748428) (lf 3326211) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222979104) (lf 83572547584016) (lf 175926222979104) (lf 175926222979104)) (node (lf 14295916693) (lf 113262180548666) (lf 14295916693) (lf 14295916693)) (lf 15571148998)) (node (node (lf 53330676293663) (lf 3350935) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399367) (lf 131951596797976) (lf 14027399367) (lf 14027399367)) (node (lf 66526963769369) (lf 126457662455886) (lf 66526963769369) (lf 66526963769369)) (lf 202317723697232))) (node (node (node (lf 47832447049751) (lf 942135) (lf 47832447049751) (lf 47832447049751)) (node (lf 1507511) (lf 3375457) (lf 1507511) (lf 1507511)) (node (lf 13893198023) (lf 128653464518686) (lf 13893198023) (lf 13893198023)) (node (lf 53332555816989) (lf 128658296356966) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 50029859659787) (lf 2072825) (lf 50029859659787) (lf 50029859659787)) (node (lf 12617998490) (lf 3309941) (lf 12617998490) (lf 12617998490)) (node (lf 1728595) (lf 2064508) (lf 1728595) (lf 1728595)) (lf 1843297)) (node (node (lf 157232310509590) (lf 3547567) (lf 157232310509590) (lf 157232310509590)) (node (lf 1745097) (lf 105562780467216) (lf 1745097) (lf 1745097)) (node (lf 1761367) (lf 128655343566906) (lf 1761367) (lf 1761367)) (lf 136355549880520)) (node (node (lf 53330676293661) (lf 3506497) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399305) (lf 1277980) (lf 14027399305) (lf 14027399305)) (node (lf 123709622509721) (lf 138552290541646) (lf 123709622509721) (lf 123709622509721)) (lf 64329148424243)))) (node (node (node (node (lf 112710479126669) (lf 2007157) (lf 112710479126669) (lf 112710479126669)) (node (lf 368681) (lf 3342661) (lf 368681) (lf 368681)) (node (lf 128656686547147) (lf 128653330300956) (lf 128656686547147) (lf 128656686547147)) (node (lf 1558296054712647754) (lf 123159932829786) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 117658348617879) (lf 2039929) (lf 117658348617879) (lf 117658348617879)) (node (lf 35737953558569) (lf 3539297) (lf 35737953558569) (lf 35737953558569)) (node (lf 62127843434513) (lf 1523770) (lf 62127843434513) (lf 62127843434513)) (node (lf 123709890977949) (lf 131957099724906) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 120409073885339) (lf 2040033) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 3375485) (lf 68723839311931) (lf 68723839311931)) (node (lf 119861130461395) (lf 119858981978166) (lf 119861130461395) (lf 119861130461395)) (lf 12986944727638820388896)) (node (node (lf 35736342749213) (lf 3490079) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023060679) (lf 86871619387416) (lf 127008023060679) (lf 127008023060679)) (node (lf 118761685926086) (lf 123158187999296) (lf 118761685926086) (lf 118761685926086)) (lf 1925322))) (node (node (node (lf 14026940553) (lf 138555110105300) (lf 14026940553) (lf 14026940553)) (node (lf 7852171315) (lf 3162451) (lf 7852171315) (lf 7852171315)) (node (lf 15906611405) (lf 100066161770526) (lf 15906611405) (lf 15906611405)) (node (lf 120960977617098) (lf 136354072559706) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 7969714099905612644488) (lf 16712016057) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136901614297241) (lf 3506539) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709085573321) (lf 1785946) (lf 123709085573321) (lf 123709085573321)) (node (lf 139103053717661) (lf 138554572243056) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 119859250970779) (lf 1843393) (lf 119859250970779) (lf 119859250970779)) (node (lf 175926223011896) (lf 3506557) (lf 175926223011896) (lf 175926223011896)) (node (lf 14564368595) (lf 131953610063926) (lf 14564368595) (lf 14564368595)) (lf 7047274595)) (node (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (node (lf 5973286983) (lf 119856968712216) (lf 5973286983) (lf 5973286983)) (node (lf 1777753) (lf 136352327729216) (lf 1777753) (lf 1777753)) (lf 138554573168844))) (node (node (node (lf 17044108140563) (lf 991287) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655859) (lf 3490139) (lf 3825655859) (lf 3825655859)) (node (lf 183623811194950) (lf 119857371365406) (lf 183623811194950) (lf 183623811194950)) (node (lf 53332555817045) (lf 131956428636256) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 50031738724379) (lf 16980549853) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064422427) (lf 3482023) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709085524113) (lf 1966192) (lf 123709085524113) (lf 123709085524113)) (lf 9298167940976811344028)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 85771570872336) (lf 1581241) (lf 1581241)) (node (lf 14832836821) (lf 119859250413626) (lf 14832836821) (lf 14832836821)) (lf 1892550)) (node (node (lf 18143888220177) (lf 3375425) (lf 18143888220177) (lf 18143888220177)) (node (lf 14564270279) (lf 136349643374616) (lf 14564270279) (lf 14564270279)) (node (lf 123709622509781) (lf 128656685744206) (lf 123709622509781) (lf 123709622509781)) (lf 202317723664464))) (node (node (node (lf 100615985504407) (lf 843863) (lf 100615985504407) (lf 100615985504407)) (node (lf 12349530262) (lf 3408225) (lf 12349530262) (lf 12349530262)) (node (lf 114363102478534) (lf 131951999451166) (lf 114363102478534) (lf 114363102478534)) (node (lf 68725987057749) (lf 131956831289446) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 50031738740763) (lf 2072817) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532058) (lf 3162487) (lf 1532058) (lf 1532058)) (node (lf 12470512451469814947858) (lf 102266795671606) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1585320401323098192)) (node (node (lf 87971601793174) (lf 3383707) (lf 87971601793174) (lf 87971601793174)) (node (lf 1745101) (lf 123154966773776) (lf 1745101) (lf 1745101)) (node (lf 5973401671) (lf 131953878499386) (lf 5973401671) (lf 5973401671)) (lf 1630362445917470794)) (node (node (lf 35736342700049) (lf 3522881) (lf 35736342700049) (lf 35736342700049)) (node (lf 15638143177) (lf 100066027552796) (lf 15638143177) (lf 15638143177)) (node (lf 119311441666201) (lf 126458199326806) (lf 119311441666201) (lf 119311441666201)) (lf 16376553682)))) (node (node (node (node (lf 1302673) (lf 13724918087124272185396) (lf 1302673) (lf 1302673)) (node (lf 160532187676712) (lf 3359055) (lf 160532187676712) (lf 160532187676712)) (node (lf 128657491853515) (lf 131951865233436) (lf 128657491853515) (lf 128657491853515)) (node (lf 12765561280206010400794) (lf 126458467762266) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 117659959279767) (lf 8120901689) (lf 117659959279767) (lf 117659959279767)) (node (lf 35737953558553) (lf 3309929) (lf 35737953558553) (lf 35737953558553)) (node (lf 62128917192721) (lf 1572928) (lf 62128917192721) (lf 62128917192721)) (node (lf 123709890928797) (lf 136355146301546) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 120409073901723) (lf 2040001) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 3391869) (lf 68723839311925) (lf 68723839311925)) (node (lf 133055538430163) (lf 123157516910646) (lf 133055538430163) (lf 133055538430163)) (lf 15101305049)) (node (node (lf 53328528793629) (lf 3522847) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023109831) (lf 1245208) (lf 127008023109831) (lf 127008023109831)) (node (lf 118761685926038) (lf 126456722931776) (lf 118761685926038) (lf 118761685926038)) (lf 68727060930667))) (node (node (node (lf 3422740499) (lf 991347) (lf 3422740499) (lf 3422740499)) (node (lf 4094107701) (lf 3359067) (lf 4094107701) (lf 4094107701)) (node (lf 8707854109071898132620) (lf 105563719991326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 120960977617050) (lf 138553095848026) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 7969822190145161576584) (lf 16711884985) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136352328261814) (lf 3375473) (lf 136352328261814) (lf 136352328261814)) (node (lf 114912858284177) (lf 1835104) (lf 114912858284177) (lf 114912858284177)) (node (lf 139103053652125) (lf 136355683172466) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 103914386186381) (lf 1135043461647171776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187618913452064) (lf 3539325) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 14832804051) (lf 136351656640566) (lf 14832804051) (lf 14832804051)) (lf 15571148998)) (node (node (lf 35736342749201) (lf 3391803) (lf 35736342749201) (lf 35736342749201)) (node (lf 7047094345) (lf 123155503644696) (lf 7047094345) (lf 7047094345)) (node (lf 53332287332377) (lf 119860592590926) (lf 53332287332377) (lf 53332287332377)) (lf 1657386792527921232))) (node (node (node (lf 17044108140551) (lf 942183) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655831) (lf 3539291) (lf 3825655831) (lf 3825655831)) (node (lf 183623744045126) (lf 123155906297886) (lf 183623744045126) (lf 183623744045126)) (node (lf 53332555817037) (lf 136354475212896) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 50029859659795) (lf 16980549821) (lf 50029859659795) (lf 50029859659795)) (node (lf 1414163272303001626) (lf 3506545) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 132506252353681) (lf 1982578) (lf 132506252353681) (lf 132506252353681)) (lf 9298167940976811278492)) (node (node (lf 1288047087694594070) (lf 3482023) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 178126521466952) (lf 86871082516496) (lf 178126521466952) (lf 178126521466952)) (node (lf 16443449557) (lf 123157785346106) (lf 16443449557) (lf 16443449557)) (lf 1908841)) (node (node (lf 35736342732825) (lf 3408193) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 138548666662936) (lf 15638012103) (lf 15638012103)) (node (lf 119311441764505) (lf 131955220676686) (lf 119311441764505) (lf 119311441764505)) (lf 1974509))) (node (node (node (lf 118208171548823) (lf 843831) (lf 118208171548823) (lf 118208171548823)) (node (lf 12349530262) (lf 3473761) (lf 12349530262) (lf 12349530262)) (node (lf 53331750412365) (lf 133051511095326) (lf 53331750412365) (lf 53331750412365)) (node (lf 68725987057741) (lf 133056342933606) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 50031738707987) (lf 2072801) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 3211639) (lf 1548349) (lf 1548349)) (node (lf 120410953392339) (lf 105565330604086) (lf 120410953392339) (lf 120410953392339)) (lf 1585320401323098144)) (node (node (lf 1318945) (lf 3359007) (lf 1318945) (lf 1318945)) (node (lf 14228750536) (lf 126453501706256) (lf 14228750536) (lf 14228750536)) (node (lf 5973401623) (lf 138550948364346) (lf 5973401623) (lf 5973401623)) (lf 1630362445917274154)) (node (node (lf 53330676293657) (lf 3178821) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 105563585773596) (lf 1663051) (lf 1663051)) (node (lf 136903762043033) (lf 131955757547606) (lf 136903762043033) (lf 136903762043033)) (lf 1999091)))))
set_option maxRecDepth 65536 in
private def p2457765 : Prog := (q (q (q (q (q (q (q (q (w 0x4421d9c14302c9 0xe5c1bc83b58246 0x8741c143b78756 0xd3e10f834e8707) (w 0x9d412fc2d104bd 0xe540b982f28773 0xf402b43bb8756 0xe441088396877b)) (q (w 0x9f612d827c877f 0x994069825904f5 0x99601e835684b3 0x70a0bec17d01bd) (w 0x97c14d43c180e6 0xd3e108834e8787 0xd3c1d082150691 0x9b6168826c869f))) (q (q (w 0x2721e2c23b069d 0x8541a543c78146 0x4ac09780de8793 0x99e12d8266825f) (w 0xd9a1e5c0130139 0x84c1be43cd8422 0xe0c1d043cf8422 0xf402c4383879e)) (q (w 0x1bc16e43cf80e6 0x3e40b443d180e6 0x9b413a40f381e6 0xb1c164829c81f3) (w 0xf5600f805c87a7 0x9ec1ebc2a30541 0xa221edc1c107b3 0xf0c0e04289856a)))) (q (q (q (w 0xb1c1648276856b 0xf7e168828e87bb 0xb2413743e18536 0xc94022832c84df) (w 0xf961ef82c487c7 0x37a0bec17702f9 0x8541a041298252 0xb2416343e786f2)) (q (w 0xfa613f80d6858f 0xc4e18982130641 0xc3618682150641 0x956043825504d5) (w 0xdb2135c3d901a1 0xe5a1f5c33f042a 0x7fa1cbc347042a 0xb4414343ed8412))) (q (q (w 0x4541f7c29b050f 0xfce164829087e3 0x16a1fac28904c5 0x85c1c043f784b2) (w 0x95c1594381843a 0xaae16882aa87f3 0x63c0c881090209 0x3e607c80b685a3)) (q (w 0x9c2158c2c70561 0x95c13c425b84b6 0xb0414642578566 0x79c119427184fe) (w 0x59c07a80ea84f3 0x38c0b4416b82d6 0x79c0f9427f82f2 0xace0d180de851b))))) (q (q (q (q (w 0xfee0ba817901bd 0x4a2159c1a10565 0xb141194129825a 0x9ac0df412d84ba) (w 0x6d406e81b684bb 0x6de15182b6836b 0x63a0acc15903f9 0xb24130426b834a)) (q (w 0x416082818c856f 0xa3a064c0c9019d 0x6f2096c185025a 0xa3e091811307de) (w 0xa420eec1e703b9 0x62c1de8291856e 0xf0c0e142b7807a 0x15a1e1c0590593))) (q (q (w 0x6640c543fd8066 0x6241f081be87ff 0x6de0db82a08803 0x7ba150c2c900ad) (w 0xa1406b42c98246 0x100e1ee8232850b 0x62a202c29b0379 0xa0c06b4407807a)) (q (w 0x44c1f781c08507 0x9c613880d687df 0xa521f8c3f10385 0x40c0f042958546) (w 0xa8e07381648207 0x2128c2510001 0x9a4043400184a6 0x35e14080d6810f)))) (q (q (q (w 0x88a129c2bf0445 0x35a111c2c1057a 0xa6412840d78586 0x9a614c828284a3) (w 0x77a000c2730001 0x53c0ac40b5816a 0x7fc0a8820282b3 0x77e1fa805882a3)) (q (w 0x41c08e4273822e 0x47609d8200820f 0x4b20efc1df0225 0x45a096c1e70202) (w 0x4c0b441178512 0x7be0f381ee8503 0x61209ec2710279 0xf5c0de42718202))) (q (q (w 0xa6600f81668507 0xaf60d681af01bd 0x59215fc07f019d 0xed40c280e10276) (w 0xb0e0a381648583 0x5a21fac01f02d1 0x5040fe440981ca 0x840b4420b8416)) (q (w 0x95612a82a88817 0x6fa154c0e502c9 0xf640df43d387a6 0x3dc0e843d9819e) (w 0x42408140f783aa 0xad402b410383c2 0x36c07282c28213 0xad606280ce83c3)))))) (q (q (q (q (q (w 0x73a161c0c501a1 0x31412e440d83ae 0xa1c1ef82c084bb 0xf5c15642c18536) (w 0x7be09181ee855b 0x81a207c0db0365 0x41a103c2690576 0x6dc0fa410781c6)) (q (w 0xaee0be83f484d3 0x70a1fac19904b9 0xb0a0aec11502ba 0xb0a208c19907b6) (w 0x95c14644038806 0x5cc05583d884af 0x33c048823087b3 0xec1284091818e))) (q (q (w 0xf840c34037806e 0x69c06f403b8382 0x5340fe40c78352 0x50c101415782ae) (w 0x7f612b82c2830f 0x37a128c0e703a9 0x6dc0e2425781ca 0x3cc08341c5851a)) (q (w 0x42c0f240f381b2 0x1c416d410783c6 0x78a038c365061e 0x2f2085c10703da) (w 0x54410641e5808e 0x3dc074420d83fe 0x104e07081d481d3 0x44220ac14f0289)))) (q (q (q (w 0x40408941118202 0x106600382d8882f 0x61407081170525 0x106e01180a0822f) (w 0x37a08ec2050239 0x70209ac133026a 0x4040c5441d8246 0x3f407a81ce8317)) (q (w 0x36c06e8138839f 0x4e608083a881bb 0xf4416b8081062d 0xd34091834087a3) (w 0x1c61e88070883f 0x5a21e8c07f07b1 0x3dc0ed40eb81d6 0x9540ec40f783a2))) (q (q (w 0xb74092837083b7 0x3a607481d4824b 0xfea04ec0210139 0x5c00042558352) (w 0x9e4158828c8003 0x62408e8230802f 0xac61078320823b 0xc021ecc023013d)) (q (w 0x4041c240338066 0xf4019442186e2 0xade08082b68067 0x108e01a803d05f1) (w 0x8ae106822b03fd 0x78e0f181f70215 0x3607d800d0005 0x26a07dc23b03c5))))) (q (q (q (q (w 0x8140ff41f78146 0x22604481da884b 0x2f20edc22d0135 0x5440a2422d808a) (w 0xfcc08e41458406 0x664084411d858e 0x25405b43f3807a 0x3bc0ec4095819e)) (q (w 0x3be04581f303e2 0x7660cc803d0239 0x7420f8c101080d 0x664118442783ae) (w 0x88410e83488853 0x10740db82c88857 0x48c134841c836f 0xb2608083fe84d3))) (q (q (w 0xbf617e82150611 0x97c13782750129 0x79c1bb409584c2 0x87c1a1426f86ea) (w 0xe7a1a1c42b06fa 0xdd61c0837d0432 0xdde19082110631 0xcda033c06705fd)) (q (w 0xd221bec3230436 0xd121a4c21b042e 0xec21c0c38d042a 0xdaa1d8c351042a) (w 0xba2179c2f300fe 0xb92036c07300da 0xeaa1ffc07300fe 0xde2215c34d042a)))) (q (q (q (w 0xcaa0b9c2eb02e6 0x48c1dd442d8426 0x6ec0df81c102e6 0xdec137823282e7) (w 0x83c108839e8777 0xe8410b83ae873f 0x39c0b4439f873e 0xa06072828081cf)) (q (w 0xdfa1d0c2790715 0xe9a1bfc39d043a 0x2c18543af8422 0x10c600f82e6885f) (w 0x3ba219c0230615 0x10b419c4085810a 0xaa615480de81df 0x66c20e83e10315))) (q (q (w 0xd40c5419b806a 0x35606a809a885b 0x10d603683ff061d 0x10de19380810831) (w 0xcaa21cc0210141 0x19c187443b8042 0x10f621c82e680cf 0x2c221fc2110661)) (q (w 0xa621e809b0052 0x19c03d807305f1 0xd84039831080cf 0xd9c0398318887b) (w 0xc9c039830a8633 0xf4606183d08883 0x3aa21fc43f0671 0x3ae0a380db029a))))))) (q (q (q (q (q (q (w 0x5aa221c211070d 0x1fc16940eb81d6 0x5640d840818102 0x111606281d882d7) (w 0xf1e13d83c7019d 0x26c050801d0161 0x2c603c82d2803b 0x111e03b807d05a9)) (q (w 0xb62058c0b105c5 0x95c1d9444980fa 0x2c622380b084af 0xb521c4c3a10711) (w 0x62216ac06f00ca 0x8441b943a1807a 0xa441d0437986f2 0x10f41b84291877a))) (q (q (w 0xe4c03983688767 0x3140928016887b 0x5e1b283950726 0xeec167827d0585) (w 0x9e2092c361018a 0xc5c062840707ca 0xe541c283930842 0xa541e343e586ca)) (q (w 0x10f418d42958026 0xb1413c842a8843 0x184187443d87be 0xb8a030c2ff05d2) (w 0x48c0e242e380d6 0xe220e2c3f506d6 0xb321c4c363018a 0xe2409182838506)))) (q (q (q (w 0xecc09243f58716 0xb0c1b4412586f6 0x6fc152827d038a 0x48c14182788767) (w 0xa0e0628073063a 0x48c20383e10379 0x404141836b061e 0x6ec1fa83b30842)) (q (w 0xa0e1e483a68377 0xece1c581f10639 0xf7c08080b50315 0x5640dc40b58556) (w 0x6c20acc103021a 0x83206dc0d901b6 0x1f416e41b18486 0x1c040c08105de))) (q (q (w 0xb7610f83a28557 0x5ae081810d02d5 0x62a08ec11d04ed 0xe4c1cb82b7052a) (w 0xf341b643a3807a 0xf3610f83448793 0xf861b080c50775 0x8c2203c1b101ed)) (q (w 0x3141e44421884a 0xe841ef82c50842 0x761a7801d06ee 0x64c20382030276) (w 0xff405183ca880f 0x32618080650192 0xbb403580ab0569 0x31c07281690042))))) (q (q (q (q (w 0xe1c20d83150192 0x9f413383810422 0xd8c1c4838d059e 0x2ae0d88193080e) (w 0x59414380e10221 0x4b413c813b058a 0x10ac14180c98246 0x10f40f842cf872e)) (q (w 0x93a0f8c30d0506 0x934055c1b10156 0x93e06a83e6849b 0x79c05a82af0519) (w 0x10ac141828d8246 0x93c06a82cf072e 0x2ac0d88193049a 0x93406a8380849b))) (q (q (w 0x5660ac80ab8156 0x5640d481ed0205 0x10720acc1b10156 0x5640b541ed853a) (w 0x56612280ab8156 0xec0a58121040d 0x4ec21b8101038a 0x7a410283950402)) (q (w 0x8cc1188279011a 0xf7c12d82c5016e 0xccc0fc818b052e 0x236090813c8077) (w 0xf7c1eb81850382 0x52c161827504f6 0x8c40f48101038a 0x47c04641218466)))) (q (q (q (w 0xf5c0c281c10292 0x48416282cd07be 0xbca046c101038a 0xe54046805f07aa) (w 0x4ec101412182b6 0x4860fc8121025a 0xe4c09184370821 0xc401f8121074a)) (q (w 0x3241b2403b8076 0xca401d836b06d2 0xda414683648077 0xfe062836106d6) (w 0x2da01dc2250076 0xef4046825b001e 0x1114039829704c2 0x7e418e83b3007a))) (q (q (w 0x3e0ad80c906d6 0x1cc046c11d0585 0x3261b4831b007a 0x4440f780e10819) (w 0xb14165828707f2 0x322088c2790246 0xec1f28125001e 0x64c0ac816b007e)) (q (w 0xd02007c0ab0362 0xd2a01dc373043e 0x272064c39b043e 0x87c1a6411d815a) (w 0x91c0074121873a 0x3e19d832d0156 0x3a055c06505c5 0x6ec1f24125838e)))))) (q (q (q (q (q (w 0x4f610a8338825b 0x52e01481498646 0xf4a0acc0290701 0xd8417583e100fe) (w 0xfd41c2418586e2 0x5e00380168363 0x6ee0e2811105e5 0x9f41b480a7057d)) (q (w 0xbc409181bd054a 0xc8c00b81bb074a 0x6c401f822f07b2 0x5fc1218185025a) (w 0x5b40c9816b0296 0xe3200bc125001e 0x4ec00e803f8886 0x7600b81930406))) (q (q (w 0xc6a053c22f0135 0x26c191412d84e2 0x52e1c8822f043e 0x5b40c982ab04b9) (w 0x29c19f418582fe 0x6141b3800f043e 0x49400b801d0296 0x1ac04640a7801e)) (q (w 0xc5c17780c5007a 0x5fc0c9838506ca 0x64c0b6825c811b 0xcfc117809e8297) (w 0xd9c1de821f0026 0x99c0a58363061e 0x23421a81bf054a 0x5c00e817f014e)))) (q (q (q (w 0x3c092816d0326 0x91c06a8396802f 0x2360c58332803b 0x6f4091824b0855) (w 0xf9c04683df0536 0x174018838101aa 0x20e04180d5003e 0x5a046c24f002d)) (q (w 0x2d420240a78496 0xa0c0f881e70246 0x35404680a70856 0x36c0aa81810106) (w 0x4940da8017003a 0xe040c9800f02da 0x5c123801701aa 0xdbc091838a802f))) (q (q (w 0x4940b58016803b 0x20e1d983a4802f 0xe1a046c10103b9 0xa41d840a7879a) (w 0xa3c1d640b5802e 0xdec1d481010486 0x5ac0c9816d071e 0x4940078399016a)) (q (w 0x3541d8400f802e 0x3c123800f002e 0xdbc1488310801f 0x2d61d7839a802f) (w 0xa0a06dc23f001d 0xf7c1c082fd085a 0xfac03d82fc824b 0x45c0b4414b872e))))) (q (q (q (q (w 0xd3c05a80230202 0x3a011c03f0326 0x66c1cb403f847a 0x45e21582fd0506) (w 0xda417f819b06d5 0x404160841c82d7 0x5fe2158283072e 0xde20c2c03f01ed)) (q (w 0x614101813b0046 0xc5c06183a28047 0xbc20c2c3650606 0x62c18283a707a2) (w 0x66e0b9829b07be 0xeac0618227019d 0x9f414d841d060e 0x624200829707be))) (q (q (w 0x66c01081670276 0x108c08b818502d6 0xc0c0328316822f 0xca2033c06706ca) (w 0xe0208bc067022e 0x4241eb8013078e 0x30c0198123083a 0xc041c283150716)) (q (w 0x19c08b836f06c6 0x8c06d8193007e 0xaf414082b68067 0x64c1b88393062e) (w 0x5c14082bc822f 0xe8409640178326 0x8420480de825b 0x4b41ef829b02e6)))) (q (q (q (w 0x4ec08b801702fe 0x3c0d781ad0552 0xed41ce40178326 0x3841db82110722) (w 0x4c14981690512 0xf408082b70316 0x5c1bc8377016a 0x102c17740178326)) (q (w 0xc5c15e806b01ca 0xfaa05ac39706ca 0x5a4010830d00e6 0x2d421a82bd01ca) (w 0xf2403983be816b 0x5c05a807386ee 0xcc01180db001e 0x40a00bc159007e))) (q (q (w 0x5e00b800f0472 0x40c086820b0365 0xce06c840e8047 0x5a01fc21f068d) (w 0x3c120800f0476 0x6fc092829a802f 0x33205ac14b07ce 0x27c14b80a304fa)) (q (w 0xd406180210316 0xd9418183970302 0x64c019839306e2 0xd600b81c702aa) (w 0x2d204fc3d7078d 0x64c01a816d0052 0x71c0118017038e 0xd12011c017001e)))))))) (q (q (q (q (q (q (q (w 0x33c05180a9013a 0x30c0df82a504fa 0xd8c1c2830100f6 0xcc0c08023071a) (w 0x5540b68193038e 0x74c21f4023802e 0x5540c080fd01ea 0x6bc0d5801702fa)) (q (w 0x3c120800f0046 0x5c11d800e802f 0xb9403b82f8801f 0xd4200bc0610156) (w 0x914106402385ba 0xfc1c84033836a 0x2e402880bc806b 0x18610f833c807f))) (q (q (w 0x3c019803f0649 0xce0308358801f 0xfe17c807905ad 0x3e007823503fd) (w 0x78201fc2d5007d 0xb6a030c0c704aa 0x694030407b80d2 0x5bc0b8828480c3)) (q (w 0x2a6056809a813b 0x702046c2ad0119 0x96402c40ab8326 0x30e09181c2816b) (w 0x3361b680650611 0xc5c035806d06c9 0x10a2036c43505de 0x8aa067c3a103f6)))) (q (q (q (w 0x2e404d81ff046e 0x4c409f810481b3 0x18c16d40db826a 0xfe01f82ff061e) (w 0xe3a031c1990221 0x6641bd40e18272 0x31420140e586de 0x3f6091835c81eb)) (q (w 0xc4a081c2450619 0x9141bb4105848a 0x68c0d0817904ae 0x414217800f0566) (w 0x41612282b1063e 0x4360a0817702cd 0x4460ab81cf01bd 0xc82016c14d0059))) (q (q (w 0xef208bc2f500d6 0xb2092c2b50772 0x10e400b402d82a6 0x84c066412d81aa) (w 0x3e415a40cd848a 0x4e6121834e81f3 0x25209dc2430279 0x25c07c4095818a)) (q (w 0x31404a83bd0132 0x3e60c383368133 0xcc209fc1ff066d 0x8ec085414b843e) (w 0xca409181fc829b 0xc9c19a83330676 0x9141238251065e 0x52c09d813d029a))))) (q (q (q (q (w 0x4f411d82210656 0x3fc0c983ee8277 0x6320a9c191031e 0x97c07f829b0156) (w 0x54c018805903be 0x3fe06a83268157 0xfa20a9c203066d 0xffa0aac195032e)) (q (w 0x20604082ef000e 0xcaa0abc1d9066d 0x19c187812d019a 0x56612283ea819b) (w 0x5ae03380cd819a 0x914189812d0619 0x19603282fa825b 0x19c0668067025a))) (q (q (w 0x20604082e880cf 0x33616b806b05a5 0x33403e806f05c9 0xf406280b6819b) (w 0x4b60a18336816f 0xcda0a1c1f9028d 0x50419b41478412 0x5460a883368283)) (q (w 0xcda0b6c3ed066d 0x51419b416f841a 0x5ce0fc837c828b 0xe7a0bbc1f906e9) (w 0x7e4075417983f2 0x3e007833681d7 0xcda06cc0d9066d 0x43419b41118222)))) (q (q (q (w 0x1860fc8060821b 0x52612380d50291 0x2e406581470279 0x52420d813f0646) (w 0x87c19141478082 0x15419880eb0866 0x11e0a380470016 0x11c075c23b01ed)) (q (w 0x1040a480cb047a 0x4b416840418172 0x11c031832c808f 0xcd40f180bf0666) (w 0x90c19d80bb065e 0xcc4194823b048a 0x87c10d813d0016 0x106c19140418082))) (q (q (w 0x86419540418082 0x97c13a82c2808f 0x15e009805680c7 0xa6205dc437065d) (w 0x110419740bf82f6 0x26c05183f6827b 0x33403d82e6828f 0x1ec0a3832680f7)) (q (w 0x8421780d50026 0xcc203dc0250012 0x1ec21d8147843a 0x2a4077407b83aa) (w 0x9603d8163004a 0x52c1914027804e 0x9c128802500f7 0x884195400b8016)))))) (q (q (q (q (q (w 0xcac1108322804b 0x3be0a1800e804f 0x39e151800b01cd 0x5ba075c0eb03c5) (w 0x20a5c23f048a 0x1a41874001802a 0x5606682e905b6 0x1a606f81110811)) (q (w 0x444034814102cd 0xa2c0ae4069820e 0x6641ed82b4819b 0x3be0778414820f) (w 0xd0a001c0030059 0x2aa016c34901f2 0x79c0db40ab8246 0x23c07880888223))) (q (q (w 0xa6c06880d30186 0xac069408984ea 0xae13e826700b6 0x7d40f9808b0111) (w 0x16412f827501a2 0xae408981c10306 0x48c015828b054a 0x22e10a82e08057)) (q (w 0x23e08d8119021d 0x2c416d807505fd 0x2c618c839080eb 0x36a061c1490279) (w 0x72409981370216 0xb64173817b047e 0xc9c185806f00d6 0x30c0d2814900be)))) (q (q (q (w 0x1ac0a4806680d7 0xbec03b832680cf 0x17400f82e704d6 0x1062035c14900be) (w 0x10c19382fb00f2 0x5ca021c14900d6 0x10e021812d0836 0x10c035c1490175)) (q (w 0xc06f404380ce 0x17c15d816701c6 0xb9a001c17d003e 0x53c05f806780ea) (w 0xc9a03ac1490372 0xc07740778292 0x1dc22482e7017e 0xfec0e48075034e))) (q (q (w 0xc9a001c05f047e 0x7240bd82e70892 0x1d60a4805f0352 0x172033c14900cd) (w 0x17c033801f0096 0x7c03a8002803f 0xbc12280ae8007 0xb9c218817b001a)) (q (w 0x106c19382d900fa 0x10c001805f0292 0xa2001c00700d6 0x4d2003c149048a) (w 0x1c0b9400d82a2 0x9140454007801a 0xc081800700de 0x52404981590126))))) (q (q (q (q (w 0x59c0a1814a801b 0x37400683230042 0x1c00a817b0492 0x30c00180430292) (w 0x8403d40078006 0x5f4073812f021a 0xc038806d0256 0x2c410b8149000e)) (q (w 0x1c4095817d01ce 0x524001800700da 0xc8c010810c801b 0x1bc16f821f042e) (w 0x54094817b01ce 0x1c09880030292 0x5ec0738377001a 0x5240988015048a))) (q (q (w 0xf2400680070006 0x540bd80e7048a 0x524003800d0262 0x2c0b240078006) (w 0x724063827f01c6 0x54038803f02f6 0x5aa006c14900be 0x5ec09e401f80ca)) (q (w 0xc004800c8053 0x45c1b6400d800e 0x1340088052805f 0x7240ba83fb000a) (w 0x1c0218179001e 0x1b400a801700be 0x160a48003001a 0x46001814900e5)))) (q (q (q (w 0x3c008817b0391 0x17c006800502f2 0x4f2002c0070086 0x140a48003048a) (w 0x18400f8104800b 0x52402f81c9001e 0x39c00380030086 0xc0a4813d000a)) (q (w 0x1600181490052 0x914017820f0295 0x524001800500da 0xce4107816e8007) (w 0x30c002c23f048a 0xc92001c0030082 0xc19180078276 0x3e020800d8836))) (q (q (w 0x332008c2650709 0x5612f82670536 0x5e0af816107e1 0xd6a00fc23d02dd) (w 0x282014c3570592 0x7dc092402f8026 0x1a4195402f805e 0xe6200dc0130036)) (q (w 0xbc1d4403f805e 0x10e017837a8083 0x304091808903e9 0x97c1fc827501a2) (w 0x12e0e583bd04c6 0x13601e810103bd 0x702029c20f0671 0x7a02ec11f033e))))))) (q (q (q (q (q (q (w 0x16a00fc0f700a6 0x33c05b40198032 0x9dc13683df058e 0x10fa029c0c504ea) (w 0x18c02c401f803e 0x3e41c14059807a 0x186121801e80bf 0xd72031c23b003d)) (q (w 0x19609183ad005e 0x394062805301a1 0x194029c35306f6 0xfc1c24065803a) (w 0x75c0fa403f86ae 0x70414f83f903a2 0xd541af835d0332 0x1ae01783ac80cf))) (q (q (w 0x47417b406f8716 0x89401783c30056 0x16a015c03d0396 0x282000c0390002) (w 0xbb404e800100ae 0xf5c1e0805d023a 0x34413a827b04be 0x1bc015838f018a)) (q (w 0x14c1b7400180ce 0xac00080468057 0x18c0b9803f00ca 0xd4a000c061003e) (w 0x48c021402b81fa 0xe600e802b00d6 0xd740cc842704d1 0x552021c35f06a6)))) (q (q (q (w 0xa8408482f702e2 0xf4009802107e6 0x1a402680408043 0x24c0e582230042) (w 0x57c1e1402182b6 0xdec010804b0656 0x10c035803d005e 0x452010c01f044a)) (q (w 0x94a017c0d701da 0x1740ce802f019a 0xa1c1eb83c10382 0x34413a827b04fa) (w 0xd541b7838f018a 0x24c01f80390042 0x411d81cb044a 0xf3a010c01f00c2))) (q (q (w 0xf409183ad012a 0xeec1ee82b4805f 0x2541de801b012e 0x3941bd80c5007a) (w 0x107c00e802b005e 0xbe05280d2803b 0xa9c043808501a1 0x42201bc091006e)) (q (w 0x6401b80290036 0xf7c1fc82c7005e 0xa7c14e827d04ce 0x6640e082a50536) (w 0xd7c1a9835d067a 0x25c1f940198396 0x64191833b020e 0xcb411d801d044a))))) (q (q (q (q (w 0x8400f80610002 0xe6404c83468003 0x41ab83850022 0x600f823b0042) (w 0x10741f98013013d 0x53400f40118246 0x734046401380c2 0xd7c0cc81110382)) (q (w 0xd74015835b0476 0x77a00cc35906a6 0xf407083ad0246 0x20c14a82b68037) (w 0x6640088055074a 0x6411d801b018a 0x39413780f48023 0x64008823b06f6))) (q (q (w 0x18400f80010026 0x1641cc4011865a 0xe141ab801f0476 0x41a440118022) (w 0x55c0f640138022 0x48401180c50332 0x29c019823b0076 0x400f801300c2)) (q (w 0x400880350022 0x7440ed801e8003 0x90c05583348023 0x85c1984013825a) (w 0x200dc0110033 0x600f801b0026 0x48c00b801500b5 0x44000832b06fe)))) (q (q (q (w 0xcbc194801f0486 0x4600180248003 0x4400340138646 0x7f2008c323000f) (w 0xcbc16c8327024e 0x53419983250676 0x2411d8149066a 0x2ec09e4009803e)) (q (w 0x2600280090292 0x2200ac0190295 0x3fc008400980c2 0x24000830a802f) (w 0x600680170022 0x3a400081470655 0x600280090002 0x20407f807f065d))) (q (q (w 0x1c19181490152 0x6000801f048a 0x11400040058166 0x2605c8000800f) (w 0xf8a006c0bd0001 0x8b40004005800a 0x5e06c80008023 0xd0a000c1e50001)) (q (w 0x5e402f40038006 0x7606580088037 0x6c008801902da 0xd3a008c02d01aa) (w 0x23c06f401b81f6 0x2c0f5816901e6 0x544028804f0452 0x12409f8153028a)))))) (q (q (q (w 0x6c005c00d0012 0xf141a780110692 0xa6c14384168043 0x29c09181990382) (w 0x48401d80c90046 0x441e280210036 0xe09c80350006 0xe0018019002d)) (q (w 0x3c0a2800f02ed 0x600a80030002 0xccc080841304e5 0x400283290616) (w 0x1c00540038062 0x91c11d80090196 0x40b980eb003e 0xc00e4005801a))) (q (q (w 0x3ac00f82470476 0x4c002800d0002 0xc2a000c01f0486 0x9140364003816a) (w 0x28c07f80d50006 0x26c0068031015a 0x11a000c001003e 0x9a001c001001e)) (w 0x5a000c001001e 0x10006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457765 : (runProg 5 (evenMask 217) (s2457765,get4 s2457765 0) p2457765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h67 h69 h73 h95 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u87 := (R u81 (R Z3982 u23 23) 81)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u88 := (R (R (R u87 (R (R Z1177 u83 83) u85 85) 87) u95 95) u119 119)
  have u71 := (R (R (R u87 (R (R Z1181 u83 83) u85 85) 87) u95 95) u119 119)
  have u24 := (R u88 Z1182 88)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z2961 u89 89) u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z797,Z3633,Z797,Z797⟩,⟨Z1866,Z3951,Z1866,Z1866⟩,⟨Z2275,Z4121,Z2275,Z2275⟩⟩,⟨⟨Z548,(R u63 (R u59 Z3037 59) 63),Z548,Z548⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z3762,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z2016,Z3979,Z2016,Z2016⟩,⟨Z2356,Z4156,Z2356,Z2356⟩⟩,⟨⟨Z647,(R u128 (R u127 Z3294 127) 128),Z647,Z647⟩,⟨Z1502,Z3866,Z1502,Z1502⟩,⟨Z2093,Z4038,Z2093,Z2093⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z778,Z3462,Z778,Z778⟩,⟨Z1746,Z3916,Z1746,Z1746⟩,⟨(R u59 Z2190 59),Z4067,(R u59 Z2190 59),(R u59 Z2190 59)⟩,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u87 (R u71 Z336 71) 87),Z2992,(R u87 (R u71 Z336 71) 87),(R u87 (R u71 Z336 71) 87)⟩,⟨(R u18 Z985 18),Z3684,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u98 Z1936 98),Z3959,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4128,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z565,(R u128 Z3109 128),Z565,Z565⟩,⟨Z1401,Z3800,Z1401,Z1401⟩,⟨Z2039,(R u81 Z3994 81),Z2039,Z2039⟩,⟨Z2370,Z4161,Z2370,Z2370⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u128 (R u127 Z3298 127) 128),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1516,Z3875,Z1516,Z1516⟩,⟨(R u34 Z2119 34),Z4044,(R u34 Z2119 34),(R u34 Z2119 34)⟩,(R Z2483 u111 111)⟩,⟨⟨Z782,Z3495,Z782,Z782⟩,⟨(R (R Z1794 u67 67) u97 97),Z3925,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4074,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩,Z2761⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u63 (R u59 Z3023 59) 63),(R (R (R Z509 u66 66) u73 73) u90 90),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨(R u18 Z1303 18),Z3735,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3969,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,⟨(R (R Z2328 u111 111) u125 125),Z4135,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨Z618,(R (R Z3200 u61 61) u64 64),Z618,Z618⟩,⟨(R (R Z1446 u84 84) u90 90),Z3827,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2046,(R u81 Z4006 81),Z2046,Z2046⟩,⟨Z2376,Z4167,Z2376,Z2376⟩⟩,⟨⟨Z707,Z3325,Z707,Z707⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z3881,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩,⟨(R u98 Z2151 98),Z4049,(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123)⟩,⟨⟨Z786,Z3596,Z786,Z786⟩,⟨(R u34 Z1813 34),Z3935,(R u34 Z1813 34),(R u34 Z1813 34)⟩,⟨Z2241,Z4105,Z2241,Z2241⟩,(R (R (R Z2881 u24 24) u55 55) u64 64)⟩⟩,⟨⟨⟨Z529,(R u63 (R u59 Z3030 59) 63),Z529,Z529⟩,⟨(R u59 Z1357 59),Z3756,(R u59 Z1357 59),(R u59 Z1357 59)⟩,⟨(R u71 Z1991 71),Z3975,(R u71 Z1991 71),(R u71 Z1991 71)⟩,⟨Z2332,Z4140,Z2332,Z2332⟩⟩,⟨⟨Z632,(R u128 Z3217 128),Z632,Z632⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3832,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨Z2060,(R u81 Z4014 81),Z2060,Z2060⟩,Z2380⟩,⟨⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z3337,(R (R (R Z748 u7 7) u31 31) u47 47),(R (R (R Z748 u7 7) u31 31) u47 47)⟩,⟨(R u98 Z1735 98),(R u81 Z3899 81),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u98 Z2160 98),Z4059,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z2671 u50 50)⟩,⟨⟨Z791,Z3617,Z791,Z791⟩,⟨(R u98 Z1836 98),Z3940,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2254,Z4112,Z2254,Z2254⟩,Z2912⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z815,Z3639,Z815,Z815⟩,⟨(R (R Z1900 u69 69) u97 97),Z3952,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,⟨Z2285,Z4122,Z2285,Z2285⟩⟩,⟨⟨Z557,(R u59 Z3042 59),Z557,Z557⟩,⟨Z1394,Z3763,Z1394,Z1394⟩,⟨Z2019,(R u81 Z3984 81),Z2019,Z2019⟩,⟨Z2357,Z4157,Z2357,Z2357⟩⟩,⟨⟨Z648,(R u128 (R u127 Z3295 127) 128),Z648,Z648⟩,⟨Z1503,Z3868,Z1503,Z1503⟩,⟨Z2102,Z4039,Z2102,Z2102⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z779,Z3464,Z779,Z779⟩,⟨Z1777,Z3918,Z1777,Z1777⟩,⟨Z2211,Z4069,Z2211,Z2211⟩,(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u87 (R u71 Z346 71) 87),Z2997,(R u87 (R u71 Z346 71) 87),(R u87 (R u71 Z346 71) 87)⟩,⟨(R u18 Z1094 18),Z3688,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u98 Z1937 98),(R u81 Z3962 81),(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4129,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z575,(R u128 Z3110 128),Z575,Z575⟩,⟨Z1413,Z3801,Z1413,Z1413⟩,⟨Z2041,(R u81 Z3996 81),Z2041,Z2041⟩,⟨Z2371,Z4163,Z2371,Z2371⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u128 (R u127 Z3299 127) 128),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3877,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u34 Z2131 34),Z4045,(R u34 Z2131 34),(R u34 Z2131 34)⟩,Z2594⟩,⟨⟨Z783,Z3496,Z783,Z783⟩,⟨(R (R Z1795 u67 67) u97 97),Z3928,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4075,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨⟨Z512,(R u63 (R u59 Z3024 59) 63),Z512,Z512⟩,⟨Z1341,Z3738,Z1341,Z1341⟩,⟨(R (R (R Z1982 u7 7) u47 47) u55 55),Z3970,(R (R (R Z1982 u7 7) u47 47) u55 55),(R (R (R Z1982 u7 7) u47 47) u55 55)⟩,⟨Z2329,Z4136,Z2329,Z2329⟩⟩,⟨⟨Z621,(R (R Z3201 u61 61) u64 64),Z621,Z621⟩,⟨Z1447,Z3829,Z1447,Z1447⟩,⟨Z2052,(R u81 Z4008 81),Z2052,Z2052⟩,Z2377⟩,⟨⟨Z719,Z3327,Z719,Z719⟩,⟨(R (R (R Z1631 u24 24) u31 31) u64 64),Z3895,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R (R Z1631 u24 24) u31 31) u64 64)⟩,⟨(R u98 Z2152 98),Z4053,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R (R (R Z2645 u83 83) u119 119) u123 123)⟩,⟨⟨Z787,Z3613,Z787,Z787⟩,⟨(R u98 Z1826 98),Z3936,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2242,Z4108,Z2242,Z2242⟩,(R (R (R Z2883 u24 24) u55 55) u64 64)⟩⟩,⟨⟨⟨Z531,(R u63 (R u59 Z3031 59) 63),Z531,Z531⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),Z3758,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R u71 Z1997 71),Z3976,(R u71 Z1997 71),(R u71 Z1997 71)⟩,⟨Z2333,Z4153,Z2333,Z2333⟩⟩,⟨⟨Z633,(R u128 (R u127 Z3291 127) 128),Z633,Z633⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),Z3848,(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨Z2064,(R u81 Z4016 81),Z2064,Z2064⟩,Z2435⟩,⟨⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z3339,(R (R (R Z749 u7 7) u31 31) u47 47),(R (R (R Z749 u7 7) u31 31) u47 47)⟩,⟨(R u98 Z1736 98),Z3903,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2170,Z4060,Z2170,Z2170⟩,(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z793,Z3618,Z793,Z793⟩,⟨(R u98 Z1838 98),(R u81 Z3942 81),(R u98 Z1838 98),(R u98 Z1838 98)⟩,⟨Z2256,Z4113,Z2256,Z2256⟩,Z2922⟩⟩⟩,⟨⟨⟨⟨Z288,Z2965,Z288,Z288⟩,⟨(R u18 Z890 18),Z3641,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3956,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4124,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3071,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1399,Z3764,Z1399,Z1399⟩,⟨Z2021,(R u81 Z3986 81),Z2021,Z2021⟩,⟨Z2359,Z4158,Z2359,Z2359⟩⟩,⟨⟨Z654,(R u128 (R u127 Z3296 127) 128),Z654,Z654⟩,⟨Z1504,Z3873,Z1504,Z1504⟩,⟨(R (R Z2112 u73 73) u97 97),Z4040,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,(R Z2461 u64 64)⟩,⟨⟨Z780,Z3465,Z780,Z780⟩,⟨Z1780,Z3919,Z1780,Z1780⟩,⟨(R (R Z2217 u111 111) u123 123),Z4070,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩,(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u71 Z386 71),(R (R Z3017 u90 90) u114 114),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u18 Z1297 18),Z3697,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1948 98),Z3964,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨(R (R Z2323 u111 111) u125 125),Z4131,(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨Z613,(R u128 Z3115 128),Z613,Z613⟩,⟨Z1430,Z3808,Z1430,Z1430⟩,⟨Z2042,(R u81 Z3998 81),Z2042,Z2042⟩,⟨Z2374,Z4164,Z2374,Z2374⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u128 (R u127 Z3300 127) 128),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z3878,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u98 Z2145 98),Z4046,(R u98 Z2145 98),(R u98 Z2145 98)⟩,(R u59 Z2596 59)⟩,⟨⟨Z784,Z3589,Z784,Z784⟩,⟨(R u34 Z1801 34),Z3930,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2223,Z4077,Z2223,Z2223⟩,(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨⟨Z513,(R u63 (R u59 Z3025 59) 63),Z513,Z513⟩,⟨(R u59 Z1345 59),Z3739,(R u59 Z1345 59),(R u59 Z1345 59)⟩,⟨(R (R (R Z1983 u7 7) u47 47) u55 55),Z3971,(R (R (R Z1983 u7 7) u47 47) u55 55),(R (R (R Z1983 u7 7) u47 47) u55 55)⟩,⟨Z2330,Z4137,Z2330,Z2330⟩⟩,⟨⟨Z628,(R u128 Z3215 128),Z628,Z628⟩,⟨Z1455,Z3830,Z1455,Z1455⟩,⟨Z2055,(R u81 Z4010 81),Z2055,Z2055⟩,Z2378⟩,⟨⟨Z724,Z3328,Z724,Z724⟩,⟨(R u128 (R u88 Z1650 88) 128),Z3896,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R u98 Z2154 98),Z4055,(R u98 Z2154 98),(R u98 Z2154 98)⟩,(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123)⟩,⟨⟨Z788,Z3614,Z788,Z788⟩,⟨(R u98 Z1827 98),Z3938,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2250,Z4109,Z2250,Z2250⟩,(R (R (R Z2884 u24 24) u55 55) u64 64)⟩⟩,⟨⟨⟨Z544,(R u63 (R u59 Z3035 59) 63),Z544,Z544⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3759,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3977,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,⟨Z2341,Z4154,Z2341,Z2341⟩⟩,⟨⟨Z634,(R u128 (R u127 Z3292 127) 128),Z634,Z634⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3850,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R Z2088 u33 33),Z4034,(R Z2088 u33 33),(R Z2088 u33 33)⟩,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3341,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u98 Z1739 98),Z3909,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u59 Z2178 59),Z4061,(R u59 Z2178 59),(R u59 Z2178 59)⟩,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z794,Z3619,Z794,Z794⟩,⟨(R u98 Z1839 98),Z3944,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2258,Z4118,Z2258,Z2258⟩,(R (R (R Z2959 u113 113) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u87 (R u71 Z334 71) 87),(R Z2989 u50 50),(R u87 (R u71 Z334 71) 87),(R u87 (R u71 Z334 71) 87)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3680,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3957,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩,⟨(R Z2298 u47 47),Z4127,(R Z2298 u47 47),(R Z2298 u47 47)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u59 Z3081 59),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1400,Z3799,Z1400,Z1400⟩,⟨Z2031,(R u81 Z3988 81),Z2031,Z2031⟩,⟨Z2368,Z4160,Z2368,Z2368⟩⟩,⟨⟨Z660,(R u128 (R u127 Z3297 127) 128),Z660,Z660⟩,⟨Z1513,Z3874,Z1513,Z1513⟩,⟨(R (R Z2115 u73 73) u97 97),Z4041,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩,(R u128 Z2473 128)⟩,⟨⟨Z781,Z3467,Z781,Z781⟩,⟨Z1789,(R u81 Z3921 81),Z1789,Z1789⟩,⟨(R (R Z2219 u111 111) u123 123),Z4073,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩,Z2755⟩⟩,⟨⟨⟨(R u1 Z420 1),(R u63 (R u59 Z3019 59) 63),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u18 Z1299 18),Z3733,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1955,Z3966,Z1955,Z1955⟩,⟨(R (R Z2325 u111 111) u125 125),Z4132,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨Z616,(R u128 Z3116 128),Z616,Z616⟩,⟨(R (R Z1442 u84 84) u90 90),Z3826,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2044,(R u81 Z4000 81),Z2044,Z2044⟩,⟨Z2375,Z4165,Z2375,Z2375⟩⟩,⟨⟨Z705,(R u128 Z3316 128),Z705,Z705⟩,⟨(R (R Z1629 u31 31) u64 64),Z3879,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨(R u98 Z2148 98),Z4048,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z785,Z3591,Z785,Z785⟩,⟨(R u34 Z1811 34),Z3931,(R u34 Z1811 34),(R u34 Z1811 34)⟩,⟨Z2236,Z4104,Z2236,Z2236⟩,(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨⟨Z517,(R u63 (R u59 Z3029 59) 63),Z517,Z517⟩,⟨(R u59 Z1351 59),Z3741,(R u59 Z1351 59),(R u59 Z1351 59)⟩,⟨(R (R (R Z1984 u7 7) u47 47) u55 55),Z3972,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R (R Z1984 u7 7) u47 47) u55 55)⟩,⟨Z2331,Z4139,Z2331,Z2331⟩⟩,⟨⟨Z631,(R u128 Z3216 128),Z631,Z631⟩,⟨(R (R Z1470 u31 31) u61 61),Z3831,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2057,(R u81 Z4012 81),Z2057,Z2057⟩,Z2379⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3335,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3897,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u98 Z2157 98),Z4056,(R u98 Z2157 98),(R u98 Z2157 98)⟩,Z2647⟩,⟨⟨Z789,Z3615,Z789,Z789⟩,⟨(R u98 Z1828 98),Z3939,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2253,Z4110,Z2253,Z2253⟩,(R u128 (R u88 Z2900 88) 128)⟩⟩,⟨⟨⟨Z545,(R u63 (R u59 Z3036 59) 63),Z545,Z545⟩,⟨(R (R (R Z1392 u83 83) u95 95) u123 123),Z3761,(R (R (R Z1392 u83 83) u95 95) u123 123),(R (R (R Z1392 u83 83) u95 95) u123 123)⟩,⟨Z2013,Z3978,Z2013,Z2013⟩,⟨Z2343,Z4155,Z2343,Z2343⟩⟩,⟨⟨Z637,(R u128 (R u127 Z3293 127) 128),Z637,Z637⟩,⟨Z1500,Z3852,Z1500,Z1500⟩,⟨Z2091,Z4035,Z2091,Z2091⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z777,Z3460,Z777,Z777⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3912,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u59 Z2180 59),Z4064,(R u59 Z2180 59),(R u59 Z2180 59)⟩,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z796,Z3632,Z796,Z796⟩,⟨Z1852,Z3946,Z1852,Z1852⟩,⟨Z2259,Z4120,Z2259,Z2259⟩,(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457765 ok2457765)
