import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132504104607889) (lf 1089988771796639890) (lf 3449251)) (node (lf 82209907429036952849072140) (lf 66524816023593) (lf 16980353243) (lf 3457359)) (node (lf 8117414157133615890572) (lf 11806492703664302850080) (lf 1080992019110232232) (lf 3441023)) (node (lf 10994736874783114616842) (lf 6241755211) (lf 133605831098546) (lf 136351925076026))) (node (node (lf 11208417415) (lf 133603213631667) (lf 52232641470487) (lf 3195173)) (node (lf 12013723795) (lf 12685107379) (lf 6376087631) (lf 3514795)) (node (lf 1417385) (lf 56630687883271) (lf 1062978719843958954) (lf 1245208)) (node (lf 90673421238059478307651596) (lf 52232104534087) (lf 139104933028053) (lf 133055269191766))) (node (node (lf 5033517067) (lf 16443154611) (lf 16711868617) (lf 3506479)) (node (lf 118209782145171) (lf 33539064438813) (lf 1892455) (lf 3244397)) (node (lf 127005875314855) (lf 7047028807) (lf 139104396091565) (lf 136349911810076)) (node (lf 1360113478899417102) (lf 62127843434513) (lf 136905574121656) (lf 138554706460786))) (node (node (lf 918828892453707914) (lf 12282388631) (lf 12765570287405265141786) (lf 3522875)) (node (lf 120407060603027) (lf 139100905906333) (lf 62129454243913) (lf 3375481)) (node (lf 12416524455) (lf 12175328513094859710474) (lf 132506990543024) (lf 131953073193006)) (node (lf 35737416622097) (lf 8855378520966094717072) (lf 25636634718) (lf 35737416622097)))) (node (node (node (lf 9799024774) (lf 63225610018867) (lf 7852499029) (lf 3383707)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 139103053766861) (lf 3408215)) (node (lf 35736342732817) (lf 12953526449) (lf 59930564976683) (lf 1179664)) (node (lf 129204227498123) (lf 7315628109) (lf 66528306159669) (lf 119859653066816))) (node (node (lf 13745036271623) (lf 1089973376620331187) (lf 1540282755446259734) (lf 3326245)) (node (lf 14161436819) (lf 103916399648923) (lf 14832771233) (lf 3359079)) (node (lf 1368103) (lf 113812943986823) (lf 68726792478765) (lf 119856968712216)) (node (lf 15906218155) (lf 12322848423588720590862) (lf 1117027414004367540) (lf 131956025983066))) (node (node (lf 13624254603) (lf 1499191) (lf 1745049) (lf 3309875)) (node (lf 963870386017198214) (lf 68723839311925) (lf 1612345848116297766) (lf 3441009)) (node (lf 127005875298439) (lf 15638012103) (lf 1135037413930401964) (lf 1523770)) (node (lf 97318524510351) (lf 132505178595529) (lf 14020102025498824900668) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 35737953558581) (lf 990912328639266970) (lf 3440961)) (node (lf 120409073868939) (lf 1581231) (lf 66528037642281) (lf 3473785)) (node (lf 12416524425) (lf 129207314784459) (lf 64329148555315) (lf 119858981978166)) (node (lf 62125695672337) (lf 63228026216531) (lf 8658034801) (lf 62125695672337)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 14295916693) (lf 3244315)) (node (lf 1204243) (lf 1531963) (lf 14832803997) (lf 3539287)) (node (lf 10805813393) (lf 178126521466952) (lf 1630361895557480490) (lf 105562780467216)) (node (lf 837765199746654346) (lf 13758980237) (lf 13724918087124272185396) (lf 136352327729216))) (node (node (lf 900803498022609030) (lf 1482805) (lf 14430036119) (lf 3162411)) (node (lf 1237015) (lf 846779546229620890) (lf 63229100089443) (lf 3342697)) (node (lf 30239724199943) (lf 118211393151111) (lf 13429788193594314162220) (lf 100066027552796)) (node (lf 15906349229) (lf 114363102478534) (lf 66528306077753) (lf 136354877866086))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 2039961) (lf 3424567)) (node (lf 12416393353) (lf 103916399665309) (lf 128108608643239) (lf 3359091)) (node (lf 1035927981128999046) (lf 1908937) (lf 13577380161132188991568) (lf 1785946)) (node (lf 11745452199) (lf 132505178595473) (lf 139104664527037) (lf 11745452199))) (node (node (lf 113809185431687) (lf 35737953558553) (lf 120410617757850) (lf 3178821)) (node (lf 51129237069845) (lf 105565600006318) (lf 132506789404873) (lf 3375485)) (node (lf 32438747504683) (lf 120410416439435) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 132503030849705) (lf 118211795902611) (lf 3187075) (lf 132503030849705)))) (node (node (node (lf 13355786375) (lf 11289920815357093109778) (lf 16443482325) (lf 3244321)) (node (lf 5570256915) (lf 1414163272303001642) (lf 139103053717661) (lf 3473755)) (node (lf 12953329809) (lf 14228750536) (lf 129758144512202) (lf 131951059927056)) (node (lf 7315234859) (lf 15906480269) (lf 136905641320629) (lf 128656685744206))) (node (node (lf 1812062219) (lf 93091568025198314593337364) (lf 14430150809) (lf 3359023)) (node (lf 47832446984211) (lf 35738222026781) (lf 133606435250403) (lf 3457387)) (node (lf 10847144907794660253702) (lf 963883583378350214) (lf 139104127639757) (lf 119857237147676)) (node (lf 26941189349391) (lf 113813011087502) (lf 1693423836756607032) (lf 136355146301546))) (node (node (lf 24740957921293) (lf 12416639155) (lf 51133398278171) (lf 3391803)) (node (lf 32437539397643) (lf 139101174472885) (lf 127558852591782) (lf 3277173)) (node (lf 3825606697) (lf 58829174317131) (lf 132507057856689) (lf 1982578)) (node (lf 1450033) (lf 16174948553) (lf 139104597278908) (lf 1450033))) (node (node (lf 783705509597364358) (lf 66524279136281) (lf 68725718556701) (lf 3342661)) (node (lf 88521223397517) (lf 35737953509409) (lf 136905372803273) (lf 3539325)) (node (lf 58827831894059) (lf 1053955576194228362) (lf 133605898215603) (lf 119859250413626)) (node (lf 132503030833297) (lf 120410953375891) (lf 3293443) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 7084346957107568115856) (lf 1089990970819895442) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 66524816023577) (lf 14832853149) (lf 3490127)) (node (lf 1318945) (lf 12953559225) (lf 1117020816129196200) (lf 3473791)) (node (lf 10994736881380184383498) (lf 7315497035) (lf 2007157) (lf 138550948364346))) (node (node (lf 13355901063) (lf 133602945163411) (lf 47834326425623) (lf 3227941)) (node (lf 14161207443) (lf 12685107371) (lf 6376054863) (lf 3162467)) (node (lf 1482921) (lf 12027664488512367419398) (lf 129207784521898) (lf 100065759117336)) (node (lf 11879686315) (lf 43435743043599) (lf 139104933028021) (lf 138552827412566))) (node (node (lf 9597722763) (lf 16443220149) (lf 14430052505) (lf 3522863)) (node (lf 118209782145159) (lf 68723570860077) (lf 57731273482279) (lf 3342701)) (node (lf 127004935774343) (lf 7047094345) (lf 132507057627309) (lf 138548935098396)) (node (lf 1360113478899384334) (lf 14027448525) (lf 2072701) (lf 138555109113976))) (node (node (lf 1171471) (lf 12282290327) (lf 121510733439179) (lf 3350935)) (node (lf 120407060603019) (lf 7084401006900703232156) (lf 62129454243881) (lf 3408249)) (node (lf 15637749927) (lf 120410416455883) (lf 132506722107568) (lf 102266795671606)) (node (lf 62126769446959) (lf 1728595) (lf 8658067577) (lf 62126769446959)))) (node (node (node (lf 1543626759) (lf 63225475784723) (lf 1745107) (lf 3490065)) (node (lf 7674638256168252850316) (lf 136902151184553) (lf 121510733389981) (lf 3424599)) (node (lf 35736342700049) (lf 12953526433) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 129205167055019) (lf 14027432139) (lf 68727329415221) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 3162407)) (node (lf 15944596496403) (lf 12550824107) (lf 1712289) (lf 3424615)) (node (lf 30239724216359) (lf 127008023060679) (lf 68727060930637) (lf 136349643374616)) (node (lf 12685025453) (lf 12322848423038629232654) (lf 1135041812513849524) (lf 136354072559706))) (node (node (lf 10403045515) (lf 31339772796967) (lf 16711852185) (lf 3391797)) (node (lf 1253401) (lf 68723839311917) (lf 1612345848116068390) (lf 3457393)) (node (lf 819750800968704134) (lf 13490512009) (lf 1135039063399170220) (lf 1572928)) (node (lf 11879702695) (lf 114912858284177) (lf 14020102025498824769596) (lf 11879702695))) (node (node (lf 43433863536651) (lf 31339772813337) (lf 120960977617050) (lf 3473729)) (node (lf 837755303000948874) (lf 1532087) (lf 13282196222757367775272) (lf 3539321)) (node (lf 15637881001) (lf 120410282221707) (lf 64329148424243) (lf 126456051843126)) (node (lf 62126769446953) (lf 63227757748243) (lf 8658034753) (lf 62126769446953)))) (node (node (node (lf 4764917767) (lf 63225878437907) (lf 1810645) (lf 3490077)) (node (lf 3422740499) (lf 33539064487979) (lf 16980353229) (lf 3359067)) (node (lf 12953329821) (lf 1679561) (lf 130307900334283) (lf 113259361976336)) (node (lf 1417261) (lf 14832771277) (lf 13724936103172250435636) (lf 138551351017536))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 118211594469526) (lf 3244331)) (node (lf 30238247673875) (lf 1548349) (lf 194620672491619) (lf 3359083)) (node (lf 56628540203047) (lf 127007486173319) (lf 139104396091627) (lf 102265050841116)) (node (lf 15906218125) (lf 936862535504150670) (lf 70926621024313) (lf 138553901154406))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 16711753881) (lf 3506487)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 127558852821190) (lf 3391859)) (node (lf 1384489) (lf 1646729) (lf 13577380161132188991536) (lf 1884262)) (node (lf 11745452175) (lf 16174948557) (lf 139104127525053) (lf 11745452175))) (node (node (lf 113811198713999) (lf 66524816023607) (lf 1810525) (lf 3195205)) (node (lf 51131384569877) (lf 1581121) (lf 132506789404841) (lf 3391869)) (node (lf 58827026571307) (lf 129206509461643) (lf 1666395641519685682) (lf 138550679928886)) (node (lf 132504104607919) (lf 133605361361107) (lf 3195139) (lf 132504104607919)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 16443416725) (lf 3293473)) (node (lf 82814444134824463330082835) (lf 1414163272303001626) (lf 139103053652125) (lf 3490139)) (node (lf 864779649611399312) (lf 1630279) (lf 129758144512170) (lf 133050571571216)) (node (lf 4094042157) (lf 8707854109071898132620) (lf 139104664576213) (lf 136353267253326))) (node (node (lf 2885804043) (lf 12416622771) (lf 1761481) (lf 3408175)) (node (lf 47832446984199) (lf 68723839311931) (lf 15705358563) (lf 3506539)) (node (lf 10847144912192706764806) (lf 1035941177416278150) (lf 139104127639725) (lf 126454307012636)) (node (lf 26941189316623) (lf 1712209) (lf 1693423836756508728) (lf 138554169589866))) (node (node (lf 42333143965709) (lf 12416639143) (lf 12765570287955625001034) (lf 3440955)) (node (lf 50029725442059) (lf 139101174472877) (lf 127008761233574) (lf 3309941)) (node (lf 7046832169) (lf 58829979639883) (lf 132506789224625) (lf 2031736)) (node (lf 35737416622125) (lf 14027399313) (lf 139104060407996) (lf 35737416622125))) (node (node (lf 927837190414786698) (lf 35737953542169) (lf 68725718491165) (lf 3211591)) (node (lf 103914654638235) (lf 11806492703664571351088) (lf 136905372803241) (lf 3359103)) (node (lf 58827026554891) (lf 1053962173263995018) (lf 134156727894226) (lf 126456320278586)) (node (lf 106114751733905) (lf 133605092909203) (lf 3326211) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 6241820755) (lf 3514795)) (node (lf 97317584773263) (lf 136901614297269) (lf 139103053766869) (lf 3539279)) (node (lf 18143888220177) (lf 12953559217) (lf 1117024664621220008) (lf 3506559)) (node (lf 129204361732267) (lf 6241787981) (lf 68727597867123) (lf 113262583201856))) (node (node (lf 13356032135) (lf 133603213598867) (lf 1540282755446358086) (lf 3260709)) (node (lf 12013756563) (lf 12685107355) (lf 1810641) (lf 3309923)) (node (lf 1482925) (lf 118211393167559) (lf 1941613) (lf 102264782405656)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 139104664330421) (lf 126458467762266))) (node (node (lf 10403029131) (lf 16443154581) (lf 16711868569) (lf 3162419)) (node (lf 963853893275631750) (lf 68723570860061) (lf 57731273252903) (lf 3285391)) (node (lf 127005875364007) (lf 14027399367) (lf 139104127393965) (lf 1425454)) (node (lf 1360112928808026126) (lf 132505178595533) (lf 68727329366077) (lf 1360112928808026126))) (node (node (lf 25839664226311) (lf 828762948696850582) (lf 120410684874907) (lf 3375425)) (node (lf 120409073885339) (lf 1581243) (lf 66527500754985) (lf 3424633)) (node (lf 12416589993) (lf 129206509478091) (lf 1085497268139327664) (lf 105565330604086)) (node (lf 62125695688721) (lf 63227757764691) (lf 8658067569) (lf 62125695688721)))) (node (node (node (lf 2617368583) (lf 32439284424723) (lf 14832804051) (lf 3522835)) (node (lf 7674638256168252850312) (lf 7084382990303170461848) (lf 139103053766813) (lf 3473751)) (node (lf 1297054836503805968) (lf 12953460897) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 129204361715851) (lf 14832738507) (lf 68727597867093) (lf 128655746220096))) (node (node (lf 40133852274697) (lf 1089973376486105234) (lf 14430134471) (lf 3211559)) (node (lf 29139004497941) (lf 12550824091) (lf 14765654176) (lf 3457383)) (node (lf 56628003282983) (lf 127007083520135) (lf 68727060930605) (lf 138548666662936)) (node (lf 11879686285) (lf 114912858300615) (lf 1135043461982617780) (lf 128658296356966))) (node (node (lf 11476787339) (lf 31339772796951) (lf 2040009) (lf 3359031)) (node (lf 10330428900450345598996) (lf 68723839311901) (lf 1612345298024710182) (lf 3482023)) (node (lf 1035927981531660455) (lf 1712329) (lf 1974385) (lf 1687630)) (node (lf 97318524477583) (lf 16174948559) (lf 14020102025498287898684) (lf 97318524477583))) (node (node (lf 43433863536647) (lf 66524279136309) (lf 120960977551514) (lf 3522881)) (node (lf 981886983751221386) (lf 1532079) (lf 13282196226605859799080) (lf 3187075)) (node (lf 8560118009301034123400) (lf 129206375243915) (lf 63228563054643) (lf 128655075131446)) (node (lf 62126769446929) (lf 120410953392339) (lf 8657969217) (lf 62126769446929)))) (node (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 2007253) (lf 3522845)) (node (lf 5570224147) (lf 33539064487963) (lf 14832738461) (lf 3391835)) (node (lf 10805780625) (lf 1745097) (lf 130307900334251) (lf 119856431841296)) (node (lf 3288703019) (lf 15906513101) (lf 139104933028083) (lf 119860592590926))) (node (node (lf 900812294652559497) (lf 4094107701) (lf 1761493) (lf 3309867)) (node (lf 30238247673863) (lf 35738222026805) (lf 194621209362531) (lf 3391851)) (node (lf 56628003266567) (lf 127008023044231) (lf 132507057873101) (lf 105563585773596)) (node (lf 1433647) (lf 114363102478478) (lf 1693423836756607080) (lf 131957099724906))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 1117010369560772760) (lf 3522871)) (node (lf 1269787) (lf 139100906021037) (lf 127558852821158) (lf 3424627)) (node (lf 3288670247) (lf 15638012041) (lf 13577380161132188794928) (lf 1917034)) (node (lf 11745419407) (lf 14027432081) (lf 139104597410012) (lf 11745419407))) (node (node (lf 113811198697611) (lf 31339772715033) (lf 68725718605909) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 136904835915977) (lf 3416479)) (node (lf 58827831877675) (lf 129207314768011) (lf 1666395090623021106) (lf 105565599039546)) (node (lf 132503030849681) (lf 133604958691475) (lf 3227907) (lf 132503030849681)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 1761367) (lf 3326241)) (node (lf 14161191059) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3539291)) (node (lf 368681) (lf 56630687948871) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 7315267629) (lf 1695823) (lf 139104664576181) (lf 138552290541646))) (node (node (lf 5033287691) (lf 12685058227) (lf 2040023) (lf 3440943)) (node (lf 118207768879251) (lf 33539064504349) (lf 16242229475) (lf 3539307)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 130307900154029) (lf 128653330300956)) (node (lf 25841409253391) (lf 62127843434573) (lf 16712114409) (lf 136355548954736))) (node (node (lf 774704907479523466) (lf 12416639127) (lf 12765570287955625000986) (lf 3473723)) (node (lf 50031738724379) (lf 139101174472861) (lf 1908841) (lf 3342709)) (node (lf 7046897705) (lf 58829174300683) (lf 132506990739664) (lf 2064508)) (node (lf 35737416622121) (lf 132505178546321) (lf 1139544861982818492) (lf 35737416622121))) (node (node (lf 927837190414786694) (lf 66524816023605) (lf 14832853205) (lf 3342667)) (node (lf 8117414157133615939732) (lf 11806492703664571351072) (lf 132506789159081) (lf 3383707)) (node (lf 58827831861259) (lf 1679437) (lf 134156727894194) (lf 128655343566906)) (node (lf 132504104607913) (lf 133605361344659) (lf 3350935) (lf 132504104607913))))) (node (node (node (node (lf 1204363) (lf 32439284441139) (lf 7852433491) (lf 3547567)) (node (lf 97317584773261) (lf 136901614297257) (lf 121510733455517) (lf 3359063)) (node (lf 35736342732825) (lf 12953559201) (lf 1925227) (lf 3539327)) (node (lf 129205167038635) (lf 7315529805) (lf 66528306159701) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 1540282755446358038) (lf 3309861)) (node (lf 14161240211) (lf 103916399648939) (lf 1810593) (lf 3342691)) (node (lf 12081004712) (lf 127007486189767) (lf 68727060930667) (lf 105563317338136)) (node (lf 11611234445) (lf 12322848423588720623630) (lf 1135043461982863540) (lf 128657491050586))) (node (node (lf 11476770955) (lf 9002857885867424759956) (lf 2040021) (lf 3277107)) (node (lf 963870386017198226) (lf 35738221977629) (lf 1612345848116297798) (lf 3375473)) (node (lf 127005338427527) (lf 1646791) (lf 1080994218401956012) (lf 1490998)) (node (lf 11879702699) (lf 14027448521) (lf 14020102025498824900700) (lf 11879702699))) (node (node (lf 43431850270727) (lf 1515577) (lf 120960977617098) (lf 3408193)) (node (lf 120409073868947) (lf 1581239) (lf 66528037642313) (lf 3449251)) (node (lf 15637815465) (lf 113813212455051) (lf 1990771) (lf 113261912113206)) (node (lf 62126769446957) (lf 63227623530515) (lf 8658067521) (lf 62126769446957)))) (node (node (node (lf 4764852231) (lf 63225878470707) (lf 16443416787) (lf 3490073)) (node (lf 7674638256168252833928) (lf 9150449853405299277976) (lf 16980353237) (lf 3490135)) (node (lf 10805813401) (lf 869298094524989600) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 129205167022219) (lf 15906480331) (lf 68727597867061) (lf 131954281152576))) (node (node (lf 110512261177481) (lf 1089973376620322962) (lf 14430134423) (lf 3309863)) (node (lf 954862087250813074) (lf 12550758555) (lf 1859683) (lf 3539303)) (node (lf 56628540153895) (lf 127008023109831) (lf 13429788191944845393964) (lf 1277980)) (node (lf 15906250925) (lf 113813078204559) (lf 2039929) (lf 131956831289446))) (node (node (lf 13624270987) (lf 31339772698647) (lf 1646745) (lf 3408183)) (node (lf 10330428900450345598984) (lf 139101174472891) (lf 128108608643271) (lf 3539313)) (node (lf 1035923583082487942) (lf 15638077641) (lf 62129722695729) (lf 1753174)) (node (lf 11879702671) (lf 14027448465) (lf 139104664527069) (lf 11879702671))) (node (node (lf 113809185431691) (lf 35737953558569) (lf 990912328639266970) (lf 3547567)) (node (lf 1286173) (lf 1499311) (lf 136905372803303) (lf 3219847)) (node (lf 1400875) (lf 129207314800843) (lf 1666395641519816786) (lf 131953610063926)) (node (lf 132503030849709) (lf 133605092925651) (lf 3162371) (lf 132503030849709)))) (node (node (node (lf 11208302727) (lf 11289920813158069854226) (lf 1745045) (lf 3178785)) (node (lf 3422773267) (lf 33539064422427) (lf 16980353181) (lf 3440987)) (node (lf 12953329817) (lf 1745101) (lf 130307900137643) (lf 128652524994576)) (node (lf 4094009387) (lf 15906611405) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 1138699) (lf 7852204085) (lf 16711868629) (lf 3457325)) (node (lf 47832447000599) (lf 35738222026797) (lf 194621209395299) (lf 3441003)) (node (lf 56628540137479) (lf 1035945575865450695) (lf 132507057873069) (lf 113260167282716)) (node (lf 26941189349415) (lf 114363102445710) (lf 13872528070710125199416) (lf 133056611369066))) (node (node (lf 15944059559947) (lf 1396146124410372118) (lf 1794139) (lf 3359035)) (node (lf 32437539397651) (lf 139100906021021) (lf 1044962122311188646) (lf 3539315)) (node (lf 3825541159) (lf 1663051) (lf 13577380161131920359472) (lf 1966192)) (node (lf 792729753094504590) (lf 132505178579089) (lf 139104597409980) (lf 792729753094504590))) (node (node (lf 113811198697607) (lf 66524279136297) (lf 68725718605853) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 35738222010401) (lf 136904835915945) (lf 3441021)) (node (lf 32438747488267) (lf 981897982156300426) (lf 134706483585203) (lf 113262180548666)) (node (lf 132504104607917) (lf 133605361377491) (lf 3285391) (lf 132504104607917)))) (node (node (node (lf 13355835527) (lf 133602810945683) (lf 52232641470535) (lf 3178789)) (node (lf 10403111059) (lf 1414162721943142426) (lf 6376087639) (lf 3318163)) (node (lf 160532187676712) (lf 56630151012359) (lf 129758144315562) (lf 85772107743256)) (node (lf 7315365933) (lf 44535523139655) (lf 134706483601589) (lf 119861129461846))) (node (node (lf 2885902347) (lf 12148170901) (lf 1761433) (lf 3457327)) (node (lf 118209782161559) (lf 68723570860085) (lf 16242262243) (lf 3178861)) (node (lf 100616656707719) (lf 5436416071) (lf 139104396091597) (lf 131951865233436)) (node (lf 1360113478899417126) (lf 62127843434569) (lf 16712016057) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 12282388647) (lf 12765570287955624935450) (lf 3506491)) (node (lf 10404368996933625331722) (lf 139100905971869) (lf 66528037642343) (lf 3252619)) (node (lf 11879653543) (lf 58829979607051) (lf 132506990739632) (lf 105564793733166)) (node (lf 62125695688745) (lf 16174948497) (lf 1056863) (lf 62125695688745))) (node (node (lf 1187857) (lf 35737953443865) (lf 14832853197) (lf 3359055)) (node (lf 8117414155484147122316) (lf 11806492703664571285536) (lf 1117024664621465800) (lf 3408255)) (node (lf 10994520702001000833034) (lf 5436448843) (lf 134156727763122) (lf 131953878499386)) (node (lf 132503030800529) (lf 981902380739747986) (lf 3416479) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e0f281ed0ebd 0x1d7c38581e30e21 0x1d7e1a683188e17 0x1f161dc83450769) (w 0x1aa23e3c70b0aad 0x1b9c31e46a98dfa 0x19923e5c6ab0f93 0x181c33647cd8dfa)) (q (w 0x1f3e37386e48cdb 0xc042db87d18cd2 0x1b9437386c88fa7 0x1f560f683008dcb) (w 0x223ebc4b909a5 0x110c18c47d987f6 0x1f6e37e86388887 0x17823eec4df0b69))) (q (q (w 0x1b823efc6090df6 0x1bf437d47e18dfa 0x1f9635486e08fc7 0x1f9e26f87dd098e) (w 0x189a32bc6fd0cad 0xc4408f86770d3e 0x1ab630186ac8fd3 0x88c00447eb899a)) (q (w 0x1f8e3f186e08fdb 0x193231cc7cd0c71 0xdbc23347e18fc2 0x1fc60b185048fdf) (w 0xedc3afc38b0ebd 0x1fd637e86c68fe7 0xd9c18c47f78df6 0x188c36f86c08ff3)))) (q (q (q (w 0x182a3fdc11f0a5e 0x4cc0df460b8d42 0x1ffe3ed86c68ffb 0x1782400c1e30601) (w 0x62c3a448038e0a 0x1fcc1dc48058e8a 0x1f1e26f87c68fe7 0x1d24403c1790381)) (q (w 0x89400448098e8a 0x20361e783b69017 0x187c322c6ed0c89 0x94210bc11f042e) (w 0xaec17d480f84e6 0x77c27485529023 0x16ec37285529027 0x205e29384df102b))) (q (q (w 0xf1418c48198bc6 0x89a40dc3450676 0x6a42eb481d8476 0x195c332481f834a) (w 0x208e299855c9043 0x11ac256840b0ebd 0x16542bf482588da 0x20a61748744904f)) (q (w 0x1a0a340c6cd0d01 0x190632086838d42 0x199a415c6010ca1 0x1d42416c6f30dea) (w 0x1bf4349482f893e 0x20c6302865e8d27 0x1a6a419c6f50cb1 0x1a4c37848319062))))) (q (q (q (q (w 0x20de1e38318906b 0x20da41cc32f0761 0x1c042f0483788fe 0x124c1e184ac8e03) (w 0x20ee22784490632 0x20f6249848f0631 0x20fe244836308d9 0x2221cc4390885)) (q (w 0x21061ba844387fa 0x18fa421c4811049 0x19ac0e188458c06 0x21263ed86f0908f) (w 0x1d3a425c3c30631 0x1932426c74d0946 0x1f442dc484f8dfa 0x214e427866490a3))) (q (q (w 0x119a302c6050ca5 0x215624084ad0ebe 0x1a1a345c6e70d15 0x215e37086878dfa) (w 0x178431f86cd0e05 0x190a42cc1c30c7f 0x216e0e186438c0e 0x1d4a42ec4890631)) (q (w 0x1bd4379485f899a 0x8642fb864690c3 0x17f431445f78c4a 0x62c28f45fd823e) (w 0xa6c419864e8c53 0x16542be464784ae 0x219625c851a90c7 0x1a52433c3d91079)))) (q (q (q (w 0x1a2634488698dea 0x21ae2f385e30f21 0x21b63a585eb0eb5 0x1942437c6ad0d19) (w 0x1f260e186518f92 0xedc1d8804f00f1 0xec41c6831890e3 0x1d3a439c3c3095a)) (q (w 0xdc4233482f905e 0x21de0a284d890eb 0x21e615d82b90e85 0x178417f87cd0df5) (w 0x1f3626f84ca8df7 0x1d6443dc4b10ea9 0x206e40d856290fb 0x21fe0af81630ac5))) (q (q (w 0x15842af834f0a05 0x1c1635087049103 0x220e1a683510ac5 0x12fa442c6030d95) (w 0x147a443c0530a3e 0x1aca444c1a50362 0x2236370888b8dfa 0xa72447c333076d)) (q (w 0xc02448c2c502f2 0x211c180489383c2 0x154a423c5df03c2 0x1b9c36a48958ffe) (w 0x1aca44cc65b112f 0x226e2a986b38fea 0x152237ec6fd0da1 0x158c2af889d872a)))))) (q (q (q (q (q (w 0x22862818562913f 0x211a451c1650405 0x22963a287090266 0x193a453c3ed0631) (w 0x22ae36988a98dea 0x49a456c6e10b75 0x19440e248af8346 0x22ce37685ee9163)) (q (w 0x22d608f80010c3e 0x1d6a45bc17302f6 0x1bd436948b98b0a 0x22ee37e86e08da7) (w 0x22ae2b888ab04a5 0x1b4430486e10b71 0x16e245ec5df0da3 0x15cc21082530fc2))) (q (q (w 0x712210c5df117a 0x22e43ae48bd82f2 0x70431c82fe9173 0x17c42f780008c73) (w 0x17c61a2833c8bdf 0x814304864d04a5 0x16142b946098dc2 0x9543f085ba8c9b)) (q (w 0xee42f883b4917f 0x230637a863a8be3 0x9cc39546598cb2 0x208414e48c384e2) (w 0x231e2938756918b 0xa7a464c3c90631 0x181c33048cb841e 0x198609984cc8c0f)))) (q (q (q (w 0x148a466c6570de1 0xee2467c05100a6 0x13c29148d186de 0x161421048d3809a) (w 0x235e139830091ab 0x146a46cc4df0b75 0x1fd433f48db8a66 0x180e301866a8cff)) (q (w 0x1b2a3fac5830ba9 0x1b2e18086038c06 0x23762c182b30bb1 0x1d2a46fc5330ba9) (w 0x238e3ad88e184e6 0x119c242c48510b9 0x239620a85a890bb 0x1fd62b785250fe9))) (q (q (w 0x11aa473c5830bb1 0x1b3435c40e781ce 0x1752474c65d0d73 0x16a2475c5db0486) (w 0x23b62ed85d50486 0x143a477c20f0535 0x23a414e48f182f2 0x23ce37a86b491d3)) (q (w 0x160c2eb48f58c9e 0x23e611e822691ef 0xeda47dc40f0801 0x12c428848fd8792) (w 0xacc29285da91ff 0x1b5437386b69203 0x240e30382988dab 0x702482c4f10ab9))))) (q (q (q (q (w 0x230435a47ff8ffe 0x241e09982509183 0x20da484c4190bb5 0x177c3ea483788fa) (w 0x1d840f087188fab 0x1d860da81e30e33 0x236238cc70b0e31 0x149c2e6490b8bbe)) (q (w 0x243e13c8790921b 0x10cc19284350631 0x14441d084cc9223 0x17fc30086b50d56) (w 0x5e40e2863b0c7a 0xfdc23845ff8962 0x1ad629385548c03 0x70a355c6e70d55))) (q (q (w 0xcbc1dc46e7912a 0x244e23f8318912b 0x10ca48ac2c50e69 0xc62010c021004a) (w 0xe4c1a689178826 0x246e19283b09233 0x15742b081670a05 0x247e20a8318923b)) (q (w 0x248621a843b0631 0x6fa491c3310865 0x113418c46518ca2 0x249e1a38318924b) (w 0xa3a34ac8a90d29 0x22ec2b9428f8242 0xc62454c5850b72 0x11f44894929881a)))) (q (q (q (w 0x216e42d86ea9227 0x24ae3c584b10f19 0xa323fac7f50a15 0xf1c425492d8476) (w 0x70442485cc9097 0x21262ef81790a4e 0xec2497c8450381 0x216c4854931879a)) (q (w 0x22cc338485b8266 0x22d2338c3110002 0x216a459c207041a 0xf6418c485b83ca) (w 0xc4c18b84549267 0x24de1a684ac926b 0x95a49cc4150ba9 0xbc18c46518ca2))) (q (q (w 0x24ee20c857a805f 0xec249ec3f308d6 0x12042ec493f86de 0x250e1a384329283) (w 0x222fbc5f7023d 0x11aa4a2c0c10186 0x3aa4a3c471071a 0x1602154c0a50552)) (q (w 0xf5425649498442 0x1f8c2dc494b8232 0x25362c287e38bc2 0x116c4a7c8690dfd) (w 0x1a5412949518bc2 0x1a561f4820f08ba 0x11ac233805306f1 0x179c16682fc92a7))))))) (q (q (q (q (q (q (w 0x17ac42882fc92ab 0x255e1cb854890a3 0x142a4acc1fd0abd 0xd2c019495b8a4e) (w 0x13bc2b140338032 0x113c224831892bb 0x76426e856292bf 0xa0c18085bb12c3)) (q (w 0x2596223892492c7 0x255a499c3d31265 0x259e2b1855d035e 0x1d7c18c83950a39) (w 0xcbc219451d869a 0xedc00e887092d3 0x14c02583b492d7 0x17ec331867c92db))) (q (q (w 0x14621b0c00106c2 0x25be1b2867d8a72 0x25c6093853b0b59 0x49a302c6050d1d) (w 0x13cc26a49738a6e 0x1784382868e92eb 0x25de37f85e08e0b 0x1bfa4bcc1a90321)) (q (w 0x1784379c6f30dea 0xc424bdc5c70dff 0x1bc42e446798cf2 0x152c0a1897492fb) (w 0x20b42e64975824e 0x25fe08b883a905b 0x26062a581a90a45 0x1732347c6a10d1d)))) (q (q (q (w 0x202a379c5e10de6 0x181c3834983831e 0x261e2f0829f130b 0x1c1c32ac66f0ca9) (w 0x9e44c4c5e104a6 0xeec2a8498b816e 0x1bce16286f2931b 0x263e1da801f0761)) (q (w 0x263a4c8c2c50535 0x263c19e4993879a 0x260c0c849958762 0x1fde3fb85e0932f) (w 0x131a4ccc287024d 0x50426a499b89be 0x19d4188499d89ee 0x135401283388ceb))) (q (q (w 0xccc26d499f89a6 0x134c3f884da9343 0xa9e15382268fe3 0x26524d1c5950ba9) (w 0xc6442589a586ca 0xda423f8466934f 0x26ae0b185009353 0x26b62cc821b0afd)) (q (w 0x15ea33bc6770621 0x9042d649af895e 0x1a6a4d8c57b0b02 0x26142f0469b8d42) (w 0x146402a8376930b 0x261414d49b38a36 0x26d624785d4930b 0x7dc09349b78b36))))) (q (q (q (q (w 0x17844a7845c9373 0x26ee20984ac929f 0x17524dec47d0fdd 0xc741d249bf907a) (w 0x10f42de899e9383 0x2716277855c9387 0xc024e3c28310a1 0xbcc38c49c984e2)) (q (w 0x1f762f487dc8e33 0x1f9a409c5e91025 0xc4c43947e78bd2 0x272e177874490e7) (w 0x22fcc5f90001 0x17cc00045fb8bf6 0x62fa80008be7 0x47a04dc60d0135))) (q (q (w 0x188408f45f58c3e 0x187e311811e8c1b 0x47a310c625023d 0x18dc0d0411f8c4e) (w 0x8e632582388343 0x1782188c6730621 0x1c0c2f046238e0e 0x8e637a82388bc3)) (q (w 0x183a0d0c6cd0341 0x1a84309460f8d42 0x185633786148c27 0x1a8a04dc66f0135) (w 0x1bb431546258dda 0x18ae37686308c4f 0x18322f9c6ef0be5 0x1bbc188460d8dde)))) (q (q (q (w 0x636f80008623 0x19d230fc6df0c3d 0x1b1431046318dbe 0x186e34f861a8c43) (w 0x19da2fcc69f0bf1 0x198c30e46378d3e 0x17ee33185fa8c3b 0x1f1a325c5e71021)) (q (w 0x14444346638bd2 0x19ce24f86948cdf 0xec233ac86f098d 0x166409346778636) (w 0x1a7e0a482268d2b 0x2a4004833507fd 0x1a8e1ad89c08d43 0x15240d781211141))) (q (q (w 0x2642366c91d0d8b 0x6ac09346df81ba 0x1bbe15c82fc8ddb 0x199237ac3970ac1) (w 0x1fdc2aa47038fbe 0x1f1e30185548e0f 0x1922408c1fd024d 0x215c21346498bf2)) (q (w 0x7dc40848578b72 0x21be1b189949023 0x24ea443c53f1239 0x103c2c048a1881a) (w 0x13c1bd493b8afa 0x27061db83b11323 0x15742b181af0a91 0x273e0d88546939b)))))) (q (q (q (q (q (w 0x26d64da89d18bb2 0x117a4e9c2cb0bf9 0x11dc06e85cd106a 0x180c17f4835858a) (w 0xccc00449d58576 0x26be1f189ae93af 0x256a051c0a307fd 0x2a41ff49d9895e)) (q (w 0x17ee2fd86a693b7 0xf544eec1110959 0x1f1c17f49df892a 0x278638183008f8f) (w 0x278e18087d10b75 0x15842ae81d909ba 0x279e1f1857e93cb 0x176a0bac1750fd1))) (q (q (w 0x149c38349e9859e 0x13cc0d582028e0f 0x14fc2ae85610bb6 0x27b61f1846a93d7) (w 0xe2c23349ef81aa 0x27ce1fd843293e3 0xbf24fac3350865 0x2dc42b49f78cda)) (q (w 0x27e638182fc90af 0x13c001833d076d 0x27f64ca89fb86f6 0x172c36f856b08b9) (w 0x280616b85d893ff 0x1462501c1a90a95 0x9e442b4a059302 0x281e29989b290af)))) (q (q (q (w 0x256a504c36f08d9 0x161425887dd111a 0x282e4c78008911b 0x1fa2506c3bb0959) (w 0x1fc2507c52d0a56 0xaec4284a11897e 0x1fdc2a84a138506 0x27464e885d4942b)) (q (w 0x16842ea4a178b42 0x28161b78a049433 0x27fe23b80dd13fd 0x10ca50dc2430bb5) (w 0xe3428c4a1d803e 0x25461ad8950943f 0x126e24c849b0631 0x24e2510c5fd0d85))) (q (q (w 0x7e40934a238826 0x288c4764a2583fe 0x28a629385c6944f 0x28ae19584f109a5) (w 0x28b61a483450ab9 0x28be2b0834f0abd 0x15ea518c4b90a31 0x15f2519c59b07de)) (q (w 0x93410a4a358b3a 0x14d41b48518842b 0x28de06189f4849b 0xe061c483810a15) (w 0x13621c4c5fd0d61 0xcac278894304c6 0x28ee45089b09473 0x1352514c5851451))))) (q (q (q (q (w 0x26ca51ec4db0692 0x28fe25c8a31071a 0x29061a683511045 0x1002521c6650601) (w 0x26a4522c46d014e 0x291e18b847f06d2 0x2732524c9330959 0xa043254a4b86a2)) (q (w 0xaec37d4a4d83d6 0xddc00383fe949f 0x294e18e842494a3 0x283c14081eb05f5) (w 0x17342e5858f0b1a 0x295e21a8a4894ab 0x296618984f11399 0x1c053837908d9))) (q (q (w 0x49a52dc9530802 0x121c18c4a5d85aa 0xe5c50144878916 0x602245c5190a46) (w 0x52a30fc61f0c66 0x14fc2ea4633804a 0xf8c1ab87f49407 0x134a3fac46b08da)) (q (w 0x1572319c4d50c66 0x119a52fc53507ae 0x14d428c4a6187c6 0x299627c831894c7) (w 0x299e22084370631 0x148c29e80510321 0x13d42694a698a32 0x134c1a3899e94d7)))) (q (q (q (w 0x114c225831894db 0x29c629a855c94df 0x176a522ca4508cd 0xc62444c53b1112) (w 0xaec17e4a738a72 0x29de070846a94eb 0x170253cc2bb05fd 0x19f253dc5a3050a)) (q (w 0x18ac0bf467d86d2 0x27542ab417f8bea 0x29f6257851a93ab 0x294a53fc9331045) (w 0x24cc5384a5387d2 0x294e3828a5294e3 0x1592540c3fd0b01 0xd3452c4a8383f2))) (q (q (w 0x2a1e0d885d8950b 0x119a544c2ad044d 0x268a545c397071e 0x2a2c5334a8d8912) (w 0xe4c18c4a8f87ee 0x2a4e35684c69523 0x2a365338a8f1519 0x268a547c5410bad)) (q (w 0x15f254ac3190a7e 0x17d24edc57b13b6 0x19da54bc4b70c4a 0xb144ff467786ae) (w 0x109433b845a93ff 0x2912349c6870d26 0x2a66502848b062e 0x2a6e3f7840b1489)))))))) (q (q (q (q (q (q (q (w 0x134a54ec5350631 0xd1c4ca4a9f865e 0x102c3f74aa18762 0x2a961b18a449547) (w 0x1fba553c3650631 0xc62554c419081e 0xc5c5524a17942e 0x121450c83189557)) (q (w 0x2a661b78a989433 0x15c2556c48708d9 0x23b22c5c58b0412 0xed2557c3190a72) (w 0xdcc2918ab1809a 0x2a8e2098aa29567 0x298a55ac3270761 0x16142e54a6386ca))) (q (q (w 0xc46188867a956f 0x19ee16d82d9024d 0x2ae60f381eb0bf9 0x1396272812f0991) (w 0x176255dc24b0b6d 0xfa43494abd85ba 0x85e11982168d27 0xc6255fc3570769)) (q (w 0xc6c2634ac187ea 0x18dc36d85909587 0x1b6e1c689168c6f 0x11aa562c4dd09b1) (w 0x165c2bd4ac7814a 0xe3c2ae4ac987de 0xf1427788391597 0x2b3e1b283b0959b)))) (q (q (q (w 0x246a464c3c51191 0xc4c4d24ad18792 0x29045118318934b 0x26441db4ad38a66) (w 0x27024c8c32f1072 0x2b5e1898ad5864a 0x2732362c38f0d89 0x1b1448e4acb9596)) (q (w 0x256627989588d8b 0xee2494c38d1251 0x5f42884ad98666 0x26860a489a082fb) (w 0x136253bc3fd14ed 0x1fc256dc1490666 0x23b256ec4d306a2 0x49a56fc3170a7e))) (q (q (w 0xc9c5354ae18a82 0x2b8e0af814a94d7 0x273a572c3950631 0x2b9e2ec85d5072a) (w 0xa1e27b82870b81 0x109a574c329076d 0xfa42124aeb87d2 0x2bbe2c2885095db)) (q (w 0x2aba578c8310539 0xd1c4e04aaf907a 0xd1c52089c095e7 0x113441e4af58626) (w 0x176257cc4ad15ef 0x16742eb4afb8b3a 0x1aee34186ba95fb 0x95257fc6070539))))) (q (q (q (q (w 0xe5c2ae4b018caa 0x2dc3394b038632 0x2c161e189648ce7 0x14fc2ea85bd0ab9) (w 0x2c260d785d6960f 0x11722d5c4150b55 0x12e43f84b0b81ba 0x17d43158182961b)) (q (w 0x2c461fe8470961f 0x1dca589c2830ee1 0xb142e64773859a 0x139c2748a0e962b) (w 0x180e30186b4962f 0x2c660ed81dd0be9 0x231615d88c514f1 0x2c6e24a84910631))) (q (q (w 0x9ee15a827b05f9 0x2c760ed81dd023d 0x125424987730e61 0x740e68ae28ee7) (w 0x1054205857a839b 0xee258fc4b915c7 0x102c1ff4b2180ea 0x2c9611e85d89647)) (q (w 0x119a593c36f1535 0x2592594c46d014e 0x2bba595c44714e2 0x2cbe1418b2d8576) (w 0x12b2051c40b0145 0x277c4af4b31879e 0x78c26f89e29667 0x16ec3f284ca93c7)))) (q (q (q (w 0x28c425c8980966b 0x2cde1a883189303 0x2ce610e85990af9 0x15824d7c9af12b5) (w 0x7940e04b3b8356 0x2cfe06e8890967b 0x27e04f804b0011 0x1d125a0c1331051)) (q (w 0xbac3a34b4385da 0x3440b48034968b 0x5a6162872e81a3 0x23344864b4781c2) (w 0xeda5a4c2c51122 0x11aa5a5c33100e2 0x104c2354b4d890a 0x4a40e14b4f8632))) (q (q (w 0x2d4e2c0875896a3 0x1fd647986d30fe9 0x22aa5aaca4b0d89 0x12c23448ab841e) (w 0xdc41d883b91232 0x1d403b800896af 0x2d6e1e483b096b3 0x75a5aec1330e8d)) (q (w 0xb8c09081ab02a2 0x2d7e1a683b682a3 0x22025b0c2e50e95 0x1d2a5b1c12103de) (w 0x6dc2864b6590a2 0x1ad40bc87fe96cf 0x11b42068a908fff 0xd1c19d4a9188e2)))))) (q (q (q (q (q (w 0xfdc2c0433b8866 0x15ec120858096d3 0x65c45a4b6b87ee 0x2dac113858096db) (w 0x251c5a74b6f87ee 0x7b43018a78969f 0x136c0b1814a8c07 0x42417f4b7189a6)) (q (w 0x102c4914b738572 0x2dde32c829896eb 0x25e629189790a31 0x7045bcc8c10a1d) (w 0x2df61a884d896f7 0x136a4a1c943169d 0xd145484b7f865e 0x2dc25c0c3b9076a))) (q (q (w 0xdbc2914b83865e 0x4d409688b4970b 0x2e1e258856e826b 0x147a5c4c20f0ae5) (w 0x18ac2fa4b8b8a4a 0xc4618883228c57 0x15ca191c7e51215 0x190c0df45738da6)) (q (w 0x2e3610782508fcb 0x1fca4e4c1e31391 0x7125c7c40b085a 0x7c26d4b7796ee) (w 0xcac5a74b91803a 0xd3456a4b4f8866 0x78453c4ad58626 0x2e2e0b78b8a9727)))) (q (q (q (w 0x2e56200840d08d9 0x23f246ac20f11a9 0x13bc26a48fd8652 0x81c15f8298972f) (w 0x2df61938b7c857f 0x2a725ccc3271079 0x2c142564a9d9106 0x2e7625887a69737)) (q (w 0x242a19ec3470679 0x177c14183010fa2 0x15c02c88b4973f 0x2e86258857080af) (w 0x276a5d1c4f90ab9 0x148c2ec846314ce 0x15ec2be82ab0542 0x2cdc2e044638b2a))) (q (q (w 0x2a42318b37903a 0x118e2ca857d0af6 0xe3411e82a70a41 0xa9e29c85d50bae) (w 0x2a41538ae308c5 0xa9e2ca857d0af6 0x4840b285630a95 0x1d7c1a885c1051a)) (q (w 0x146c2918a6f0632 0x2cdc1558b3905ca 0x15f42bd80a9054e 0xe3c291446395c6) (w 0x27543ae45218a36 0x1c242f683c103da 0x1e740f688c493ab 0x27562f689d50e26))))) (q (q (q (q (w 0x27543c985e5130d 0x35408187570e92 0x21342368089095a 0x136c19a86a10066) (w 0x6444c78b91028e 0x48c0b782050012 0x2a41558227024a 0x2dc421683388067)) (q (w 0x2756001818d1566 0x2074019810f01a5 0x71c00c8023047e 0x136c350846d01d6) (w 0x4940c88009028e 0xba405482ab044e 0x14d428089d50322 0xe5c1ca838f0732))) (q (q (w 0x89c09281230626 0x137405485210556 0x158426d85008047 0x64421681c703a2) (w 0xda41b6838b13b6 0x4942e080230a32 0xaac113881d0246 0xa9c23183130a42)) (q (w 0x2b8c2be857b0152 0xce03487088047 0x10f442640d38e9a 0x7460f1874a838f) (w 0x11b2231c3c10aad 0x1d12280c36908fe 0x14dc28d4907920e 0x2e962f28550966f)))) (q (q (q (w 0x11b42a5831713b5 0x154028848b0a32 0x240e4818622974f 0x17e431a4ba98576) (w 0x2eb618e87529757 0x1e1a5d7c4b909b5 0x136a5d8c78b063a 0x24242d44bb38636)) (q (w 0x2a1e54385d49213 0x146a5b1c54116c5 0x2ede0c28bb58a76 0x140a2d3c9090b4d) (w 0x24cc2b1450386a2 0x2ee6299855e9213 0x17f425ac6a70969 0x11c44a383789777))) (q (q (w 0x3461a980d086f3 0x49a1a9c3f10631 0x16542eb43f18512 0x2efe258876a977b) (w 0x279a5e0c3970a8d 0xc5424e49e78b06 0x2f1649b8bc38626 0x2f062eb8bc10bb1)) (q (w 0xc625e3c9a30eb1 0x49a5e4c3d507b6 0xd444d54bcb8352 0x137c2a949ab8b82) (w 0x8525e7c1e3179b 0x1d6210ac2330126 0x10cc4264bd19462 0x14cc50d88de97a7))))))) (q (q (q (q (q (q (w 0x2f5641e85da9437 0x2cea5ebc4ef0abd 0x24e44994b3b8a82 0x24e62a083d9107a) (w 0x2c1a5ecc05301d5 0x175a5edc96507a6 0x20f45014bdd8a66 0x15ec3ac4bdf92ca)) (q (w 0x13e42de8bde97c3 0x157429f896497bf 0x17025efcbdf1232 0x2f7c5ed428b8516) (w 0x2f7e1ad875097b7 0x117a5f1c87d0ea5 0xf7418c4be586b6 0x2fa6072846a97cf))) (q (q (w 0x28562f285271429 0x2a45f5ca671645 0x144e289838f0afa 0x16fc0b583510a09) (w 0x16fe0bc850c82d7 0x2fb61a883470fad 0x9e45f7c43f0e41 0x2411187470fc6)) (q (w 0x28c43a8836d0942 0x26c42f485390cfa 0x15ec2c18b1f0eb6 0x25e25f8c4b90b02) (w 0x50409e8227000e 0x16644c1812717e7 0x2fd625c857b0b02 0x2a42bb8ba70011)))) (q (q (q (w 0x27564ea80088aef 0xff441787050849 0x1664093814113aa 0x2fd41f185770afa) (w 0xe543a784b90a42 0x14e43ae85e50a7a 0x2c7c18c83651462 0x15dc2be47058eae)) (q (w 0x1c1426a45778af6 0x28c429c85770b7a 0x2c7c18c8a6306ca 0xccc197831b0972) (w 0xd945604577864e 0x6a40c48a310012 0x15de19383330aee 0xdcc18c83f50011))) (q (q (w 0x12e42bb85230a42 0x13521fac3270666 0x2fd4093857789ee 0x14841b28a310a7a) (w 0x15ec2cb85990632 0xc9c19984b907ea 0x14f6343842487eb 0x1cbc23b85c70de2)) (q (w 0x29c3a8882f01fe 0x1a1e1f1874f07fa 0x1a1a382cab30011 0x276c2c185ad0486) (w 0x26c438283fd013a 0xe641ca85390eba 0x28c42f48525072e 0xc5c53183650eae))))) (q (q (q (q (w 0x3fa343c75b0972 0x1352382c72f0566 0x260c09384f317e6 0x28c429189810352) (w 0x3fc39749d58972 0x152c41a81b30362 0xc62560c75d0a4a 0xc9c1fa8687163e)) (q (w 0xfd618d832f0666 0x1d3422b8bf106ed 0x2d3c3a8445787ea 0x13cc19c875708ae) (w 0x64409e84d5147a 0x1541fa84b9024e 0x176c18b89b088af 0xce45a78a3f06ee))) (q (q (w 0x6940c286330692 0x29405084570242 0x14054821f0446 0x15428b83f50972) (w 0x176c376856088af 0xbbc0c8468789e6 0x1a1c28286ed8242 0x26c44ed859d044e)) (q (w 0xddc18b838b0d42 0xcd44cf8517147e 0x15422b8009065a 0x5a2343c4b907ea) (w 0x20cc06a829901fe 0x69c0d28977130e 0x1d742f186ed024e 0x167c20d859b044e)))) (q (q (q (w 0xc6445083f30af6 0xcb4426868706d2 0x1d2422b8009066a 0x5bc3ad83f50972) (w 0x5a6155820500aa 0xaae19c800507fd 0xaaa22bc3350fb1 0x26ca343c31906d2)) (q (w 0x1a1c189832d0886 0x5a42c0893b08ae 0xfd425c851700aa 0x110e4208a5082d3) (w 0xeac350c6410385 0x22417280330e16 0x1c4698049044e 0x2b1c00446ed86ae))) (q (q (w 0x4f43a286ed06ee 0x1d5c093815f0282 0x904299853b0b9e 0x110c2bd85811362) (w 0xd2c51e884d0252 0xc541a2832b065a 0x146c1fa874d0636 0xd1625c81690a42)) (q (w 0x2940508b4f0671 0x2cdc282434b800a 0xcd44ba899f0242 0x167c2cd834b0012) (w 0xfd41ba83f30af6 0xd1418c893b0a36 0xd2e25c81690a42 0x171c2e484770e09)))))) (q (q (q (q (q (w 0x106c2f187df0de2 0x28cc2bd875d0b06 0x124029833907de 0x1d441bb84a10006) (w 0xd1418c88a10696 0x5a428d85210a4a 0x1d6c1fa874d0972 0x15ec2cf89d48093)) (q (w 0xc5c49d83ef1466 0x10b44d841698972 0xce40b483190a72 0x12451883f50006) (w 0x29cc4d843458972 0x12e419a845702d2 0x26c20b4c0491462 0x12e418c82ab0a72))) (q (q (w 0xfd41a28169163e 0x25d2155c0491462 0xfcc2bd859f0b36 0x14f43634345862e) (w 0x22438483c10aa2 0x26c42f4816707c6 0xe5429c87570a0a 0xd1418c824d0732)) (q (w 0xce426e8b910032 0xc6c3a7884d133e 0x14943ad83f50e9a 0x1242918a310352) (w 0x5a21a2c2ab0972 0xaac1a2860100a2 0xd1c25c80490a46 0x28c427b8bca8093)))) (q (q (q (w 0xc64343899f0a42 0xfd425c8457068e 0x5a602485990b2e 0x1354012813d132d) (w 0x12425c812709ee 0x18cc01287ec8557 0x4840c285bd09aa 0x165c18c85210556)) (q (w 0x12e42c080490b32 0x8a012c169068e 0x5a625c857d0436 0xbbc4bc8b1f0d0d) (w 0x15ec2be80a9044e 0x88401142ab8972 0x2419681690556 0x15ec2be84570152))) (q (q (w 0x1241fa84b9004a 0x14ec40f8864804b 0x15f410d899d024e 0x5a625c8595054e) (w 0x148c1ba85130af5 0x12401281890a36 0x165c49342ab8972 0x49c0c485210556)) (q (w 0x124012821b133a 0x148449342ab8972 0x165c2cc82271306 0x9400380030972) (w 0xaac01182ab0092 0x110a155c0490972 0x148c29083190656 0x1604012800307ea))))) (q (q (q (q (w 0xcb625c82ab1276 0xfd44c083131385 0x5a4012832d00aa 0x12e402482ab0afa) (w 0xd2e4418318868b 0x13540af8a9d0689 0x624518812709ee 0x24ec2cc832d00aa)) (q (w 0x12401282ab0afa 0x13c418c40258972 0xc4c4c040498a6a 0xaae2ce80490a0a) (w 0x86c2be893b0b32 0x6245188b71024e 0x58c0018055031a 0x943eb84b909b6))) (q (q (w 0x2a40a380088313 0x2ce42bd857d0322 0x51c0c8432d8b32 0x15f4054821d0012) (w 0x167c15543458af6 0x145c093832d068a 0x12e426d81630352 0x6a60c480250fae)) (q (w 0xaae0a282eb0321 0x8643228b19037d 0x195412a82510126 0x9cc2db86eb0c86) (w 0x64414882e50e96 0x1f5c26e85670e8a 0x160c118816f0252 0x1d1c3ad875d0bc6)))) (q (q (q (w 0xcb41a2859d0556 0x9426d8189024a 0x43c07e43f58972 0x116c06e84730e5e) (w 0x45c3a5441b88c2 0x115e3e785b48887 0x215c390841b0d2e 0x29c3a8874f105e)) (q (w 0x2014004884107f6 0x1d1c1fa81b5028e 0x1d741f185e30556 0x90c122859d1362) (w 0xd143ad85830b3e 0x12e426d8125065a 0x62401287d709ba 0x51e0d48a3106ae))) (q (q (w 0x2a4121c69f0011 0x24ec2de85ac848b 0x61c0c482450afa 0x58c0a381270b86) (w 0x943eb84b909b6 0x141118b70848b 0x176a121c4db0486 0x200c34d845b08e6)) (q (w 0x28c41ab87570bd2 0x1d6c1f181a50352 0x1d742ca83fb105e 0xff43a8857d048a) (w 0x6240c282430b02 0x58c0a38127030e 0x943eb84b909b6 0xcb649c85608557))))))))) (q (q (q (q (q (q (q (q (w 0x1d34390897f0e95 0x16dc231827904e6 0x18f43ed87cf0d8e 0x1d1c38481e5037e) (w 0x245c881490112 0xaac2f4834f06aa 0x1d6c19687570a0a 0x160c122875d0b2a)) (q (w 0x1d14121857d0b02 0x68c0d38185030e 0x6240d48147024e 0x58c09484dd02de) (w 0x943eb84b909b6 0x5a42998adc828f 0x12e40a3851b004a 0x514176822682d3))) (q (q (w 0x7943734185824a 0xdcc044870901a6 0x1f5c26e824311a6 0x148c01284db0252) (w 0x12e40a3851b0a4a 0x9dc31541898e8a 0x94401d818304da 0x190c32a81bf0386)) (q (w 0x1c240f285530d9e 0x1d1c5b88b910112 0x1d140c482910442 0x16b42be8205030a) (w 0x141418a834f06aa 0x4a426e85070eb6 0x943eb84db02c6 0x1d743ab85e50a4a)))) (q (q (q (w 0x6cc0d78193024a 0x146c0b485210a96 0x8a0c4c4b9028e 0x1f5c27a83190b2e) (w 0x12e40a38521004a 0x90c0298ac0834f 0x1d440d382210e92 0x6141f98411105e)) (q (w 0x228449d8ac90af6 0x62427a83190b2e 0x1d5c2a585e5024a 0x146c01284db0fae) (w 0x51c29183570a42 0x5a60b4875d0972 0x1f5c0b48b1f0091 0x12e40a3851b004a))) (q (q (w 0x49c10f893a82d3 0x136c0b18b370092 0x51c28d80250fae 0x2c320c2c1690972) (w 0xc620c4c3150b2e 0x6244d881a789ea 0x87c2bd81270a76 0x1f5c26d81630152)) (q (w 0x51c290851b004a 0x5a60c281690972 0x25c4092859d0a95 0x15f449d831909ea) (w 0x146c290818502d2 0x1f5c26d8163028e 0x2592012c4b9004a 0x1fa20a3c44d10de))))) (q (q (q (q (w 0x22015c02d0056 0x1cc1da402d9652 0x1fac2f04163879e 0xc5c1f041698962) (w 0xc4c4af4185862a 0xf341ef80d28313 0x6ce01287588353 0x227c2e084151539)) (q (w 0x91627d889e8487 0x176a155c2eb0e91 0x10d442543458a72 0xc621aac4ad069f) (w 0xe5448f43f58b4a 0xd3448c8bd50bb2 0x106e21d89128823 0x1d1a051c42f0145))) (q (q (w 0x179c53c451385ce 0x167e2f286b48a7b 0x2ada300c3c91745 0x179448646878bc6) (w 0x1a7e24f8aea8d2f 0x2bd2351c4a10d45 0x17a45e746b5869a 0x1b9e18b88728d9f)) (q (w 0x2d22376c4a114a5 0x17b430147058bca 0x91609082448c07 0x21ba3ebc5e31299) (w 0x17ac4f247d98626 0x1fae2f589628fd3 0x1ee03d800300f9 0x1f606380050191)))) (q (q (q (w 0x28a2063c49f15d9 0x179c46240c98bd2 0x20162f38b928fdb 0x254240fc5ed1391) (w 0x179c52748418942 0x21be2f38ba890cb 0x1ffa439c5ed13c5 0x127c34947ff8bca)) (q (w 0x1a4e15c86fa893f 0x3aa462c01b1439 0x1322486c003000a 0xdbc5c0491f8962) (w 0x253618e84ca9273 0x25463ce831d0f65 0xf044b1c1190e11 0x25d636d84ac92e3))) (q (q (w 0x6424c0c03d0bf1 0x260e28d851900aa 0x13aa033c0670105 0x125c2ec40838712) (w 0x31e063875089d7 0x152a4cbc2c50d0d 0x17c24cfc51b0a42 0x14424e1c00306e6)) (q (w 0x150419649c986b6 0x15042d38a8e865b 0x278e24a892093ab 0x5fa4f2c4b10ea5) (w 0x12ac550417f832e 0x28a626f85b6943b 0x15a527c07715b1 0x3dc07a80ab015a)))))) (q (q (q (q (q (w 0x29461fb857a81eb 0x175a04fc01b013d 0xd1c48b45a78b4e 0x2f8c2b849178866) (w 0x29ce21e874e94a7 0x1c2252ec2d314b9 0x1bfc3434a7983ca 0x279c2e54a8f8bc6)) (q (w 0x1f7c34d86f108ba 0xf342b1445d9006 0x2a7618e874c93cf 0x1d6455bc0250ea9) (w 0x178c58b85b49583 0x9e405b88be958f 0x2b261078252917f 0xa2e2e0828b07e1))) (q (q (w 0x1d9a1f8c2851331 0x2f523cbc7970266 0x2de440349998a7e 0x1b542b84ad982f2) (w 0x1b5610784b10b7e 0x1702575c4ef0c65 0x23d41284aed8b2a 0x83c25881330b7e)) (q (w 0x3f4022805e95eb 0x374397405f8202 0x406250874c81fb 0x19060e08641074d) (w 0x158a3f2c7e50c45 0xfdc4a14b0d87a2 0x2ce62f285e09287 0x70c0df803b16d9)))) (q (q (q (w 0x78c36586ce9693 0x1b3e10e8a348d97 0xbfa5a7c1871769 0x83412b4b6d83c6) (w 0xa6c01f818096f3 0xfa45c441818532 0x1d84385878e9713 0x192c2f3882c9727)) (q (w 0x2e8e29385be905b 0x15fa4f0c27313c1 0x105422a42218442 0x2ea618e83a8974f) (w 0x117a147c125051d 0xb244e94af195e2 0x2ed655c86dc93a7 0x16425e5c03b0305))) (q (q (w 0x70a5dac237176a 0x2eea5e5c1bf1796 0x20a5ddc5850b1e 0x3409d408382ba) (w 0x4e209dc1bf0382 0x9b42fe4bcf8022 0x16c42e44be384ee 0x3945044bf18aa6)) (q (w 0x16dc2e285529413 0x17d4313813a97e7 0x2fd61fe80e68277 0x14325fbc071111d) (w 0x57c3194bf98d72 0x2ff61dd898e97f7 0xed25ffc36f131d 0x1702600c06f06e2))))) (q (q (q (q (w 0x4f42bb4c0389de 0x30161ef85608aef 0x147a57fcaff0c45 0x302629a8c0786ca) (w 0x20ba605c10305fd 0x1572606c84d06de 0x202607c91d0692 0x142422f405780ae)) (q (w 0x111c49940818b9a 0x304e1e187d89823 0x2a9618b847f1549 0x2ee260ac3c312bd) (w 0x28bc2424bb989e6 0xd161a28318982f 0x12b260cc39512bd 0x101c2c94c1b8822))) (q (q (w 0x164e31385f4880f 0x2422313c481105d 0x111c5244c1d89f2 0x12b42248bc8983f) (w 0x308e2ca85d89843 0x13b2612c2c10be9 0x309e26484cd0682 0x220c614c3970631)) (q (w 0x4ac1284c2b8ac2 0x11fc4b2427784ee 0x44c2418b9a985b 0x240e0bc8902985f) (w 0x12b424ac49512c9 0x30ce2d088c89863 0x101e2b884070ae9 0x17f431286dd0966)))) (q (q (q (w 0x12e415346258bea 0x12cc2c48570854f 0x6fa352c6a5023e 0x2a41134c3582e2) (w 0x30e62cd85d8986f 0x277261dc5330ac1 0x46459849dd87be 0x30fe2098c2a987b)) (q (w 0x12042568c19144d 0x234c0288b809833 0x6bc28f4c418a46 0x150c5324c438346) (w 0x2f9a532c5610ac6 0x85a5f3ca6507ae 0x85e14e8299012e 0x2f52622c4b10ae9))) (q (q (w 0x86c51a4c47945e 0xacc23985d89893 0x288651085309897 0x313627883dd0ac5) (w 0x17f410986dd080d 0x1ac46134c4f826a 0x78c4324c518bfa 0x30ae4dd8c2a98a7)) (q (w 0x13f418c4c55895a 0x23c61ad88f098af 0x1adc33687cf0fd5 0xf6c41e4c598d7a) (w 0x308608a8c2087b7 0x5e440386590539 0x90e121855e8cb3 0x235a10cc6490431))))))) (q (q (q (q (q (q (w 0x15fc3ac455f83c2 0x235e2798b0c8c93 0x86262dcaef0eb1 0xc743304097812e) (w 0x6c40d58bd68433 0x2f9e0fc8be698bb 0x158a62fc4f709b1 0x31861e884fb03fe)) (q (w 0x1c8e4618b130e45 0x230e461890f0e4d 0x1bea487c0b70e41 0x16544ed4b1383c6) (w 0x301e29c8c0698c7 0x155a632caa70a31 0x4cc42c4c678fee 0x4cc18e816890b3))) (q (q (w 0x784034863898d3 0x1c74139870c98d7 0x1c3617f82fd03c2 0x1efa636c3750a3d) (w 0x1d62637c73f059a 0x1a845d44c718b2a 0x8144c246a18266 0x1e5406e873698e7)) (q (w 0x1d1c13989f898eb 0x90409349f98eb6 0x1d0416687c298ef 0xc00280ec98f3) (w 0x18de1a1863681db 0x31ee2f581e313c1 0x95a0ffc1ff11ad 0x17b458948b19162)))) (q (q (q (w 0x2c4e107898491af 0x1d4a63ec4d90ea5 0x32061288c7f8266 0x176a4a6c1331299) (w 0xfa42ba448d891a 0x24ec3ac4c83841e 0xcb60d5832c9277 0x3192642c5991805)) (q (w 0xeca643c3190a72 0x16642e04c8980c6 0x11be1f1846e9917 0x22ba5d9c1291765) (w 0x4cc48f4c8d82ce 0x83c45c8570991f 0x324e27b867a9923 0x70c53cca790ead))) (q (q (w 0x20243aa4c958c86 0x1dfc0bc87b4992f 0x1d743ff87569933 0x5e45bb4c9b8e92) (w 0x327609484d896ef 0x136264fc53312b1 0xdbc4bc4ca18636 0x231e46387549947)) (q (w 0x270a652c5331305 0xe3c2b048d391a6 0x2b72653c9911072 0x5e43dd4ca9865e) (w 0x63c2914cab8f06 0x22b63ef88ac831f 0x15ea584cb091781 0x26aa656c5950146))))) (q (q (q (q (w 0x137c45649ab8b2a 0x32c619787f2995f 0x16a42a2840f12a5 0x1d622d4c5d90bb6) (w 0x13cc44f4cb387ee 0x118a44fc12103fa 0x319a3fbc1e50fee 0x149c4bd4c6789be)) (q (w 0x5040b384d4996b 0xda42458a448283 0x6d45c94cb7862e 0x2ea62518ba89727) (w 0x2f32400c5ed1001 0x123c4da4bcd8bd2 0x275609289d4936b 0x1b2a60ec3151839))) (q (q (w 0x128c63446cb8bda 0x3d608280f48947 0x2f9252ac5ed14a9 0x166c4da44a18942) (w 0x20b615d882c936b 0x27822afc5eb0abd 0x179438349e18bd6 0x2f961268cb68e0f)) (q (w 0x12142ec8adf07e9 0x2a7654e875298d3 0x11ac233822317b1 0x26ec22a4cb78b02) (w 0x12b43af8a449973 0x292265ec9131977 0x12045134cbf8892 0x2bce5798cb89983)))) (q (q (q (w 0x2bca661c3c11751 0xf043ff4935926a 0x1c1606e87048fff 0x2bce39d80dd0f49) (w 0x1f72662c4810959 0x1d62372cbcd0dca 0x1b22663c75d0b0a 0x332626f846308ae)) (q (w 0x171a2c3c5870621 0xed2665c58d08f2 0x24820e4c51f0392 0x333e1fb8ccd9352) (w 0x119a3ffc1e50ffd 0xf0464d4cd187ee 0x1d5453c87090e9a 0x11dc3824c9b81a6))) (q (q (w 0x1d243aa872f0ea2 0xf561ea89208e0b 0x1c163ae87050ead 0x25aa64dcc9b0ead) (w 0x334e1978b7f079a 0x32da4cbc477132d 0x32da51dc3f71476 0x1d3265bc3f70902)) (q (w 0x1d6c3a987091992 0x4143844cc98eae 0x1d4266ac7210e5e 0xa0c4394cd781fa) (w 0x336e0e881be99b3 0x270a66ec36f1651 0x38c55649c380de 0x337e173874a955b)))))) (q (q (q (q (q (w 0x338643982830e41 0x2a02671c3ef0afd 0xdbc2f84a818446 0x339e381889299cb) (w 0x311202ac0551561 0x10e43904ab187d2 0x311644383188873 0x14cc6074ad595aa)) (q (w 0x236c0d289d4981f 0xe3c48e4ce9994a 0x33ae4e083b10626 0x33b646d81a51949) (w 0x305a368c2830da1 0x23fc3dd4c178ba6 0x1f063d987c11956 0x1e1247fc2411649))) (q (q (w 0x23241d847859762 0x14c02585f0964b 0x29405385809763 0x1d54250874c814f) (w 0x33c625d89b099df 0x2592600c3d11801 0xfcc4254cf3954a 0xdbc3f7898f19eb)) (q (w 0x1d743f681790eaa 0x1d2c0f08cf31846 0x4443848103185e 0x2e6a3f6c4831736) (w 0x1d1424187ed01f6 0xbbc06a8749121a 0x1fb621e82eb109a 0x1fb63f682eb01d9)))) (q (q (q (w 0x2592617c36312c9 0x33de4268cf39826 0x2a461b78a91127d 0x177c5d185271135) (w 0x189c41f8a169137 0x2a443aa889b0eba 0x12bc3ab82ab03c6 0x1d2c26e84f509de)) (q (w 0xccc17384d909b6 0x1d143f68cf70292 0x20bc21e884d05de 0x406080875089eb) (w 0x1c8227ac43d09e9 0x1fb6081810f173e 0x20fe2568ae31095 0x1c8429282831029))) (q (q (w 0x199c60548159982 0x1cbc3fa88250572 0x1c823fac5df121a 0x1f3c4af8a918fd6) (w 0x1af435b81030cda 0x120c08984ac9747 0x212c57483189817 0x20fc3f6890c95d3)) (q (w 0x104241fc47d127a 0x1fb42568cc1139e 0x21f444d875d0fea 0x2ba423e883f0eb2) (w 0x12ec609875309be 0x78c3aa875b109a 0x26d43ae47f58eae 0x13741e1884b1136))))) (q (q (q (q (w 0x136444784af097e 0x1fd40a4833309b6 0x213427a875703c6 0xaac17787450e96) (w 0x143a3fac75505ce 0xc6429289bb1746 0xd5c1b1888f123a 0x1fd44c983cd11fa)) (q (w 0x1d2c27a875b109a 0xbbc3a2875502f2 0x28323fac2e70556 0x198e3a586630fda) (w 0x14442ab835717f9 0x2e4426c84af09ba 0x742ef86630ea6 0x2a4200fc01f00e2))) (q (q (w 0xd8c256895f0206 0x7c3ab8993079a 0x1b1c5b9872f0906 0x1f6c47987cf0cca) (w 0x78464b863b0c7a 0x1fd403180710e12 0x21342ef875502f2 0x1d143a584f50eb6)) (q (w 0x7e17382ab05de 0x263c331caa31095 0x7e426801f06de 0x2e7c3f6c95f0e41) (w 0x7a3fac74b0206 0x3ec486401f85d6 0xde454585db10aa 0x10ec49089130b5a)))) (q (q (q (w 0x29444918949086a 0x13d400183f716d6 0x263a41fc01f0186 0x212c18c885586c6) (w 0x7c061843b16ea 0x1d2c3b08cc89247 0xbbc2ef874505ce 0x44407d89410b06)) (q (w 0xe3c256846d121a 0x248418b88ed072a 0x7c27a84811246 0x1d5a3b0c4bb107e) (w 0xf5464d493d99c2 0x10fc49e8103095a 0x1d2c4a58c9a87ab 0x1d4c27a875b07aa))) (q (q (w 0x248423f82ef0e8a 0xf5600f87611246 0x1d143ae8a79102d 0x1d862ef87570eaa) (w 0x24821eac2eb07a9 0x7c4c9881786c6 0x16140bc87b69247 0x6fc3e085b90e92)) (q (w 0x19a43ed888b0f9e 0x15940ec83010cca 0xf4c2ef8357071e 0x1c3c2ff87128f6f) (w 0x34c423871b0e2e 0x1edc236890d0222 0x11fc52481030ea6 0xb3457745ff862e)))))))) (q (q (q (q (q (q (q (w 0x1c4e3ac875d0e5e 0xd413281230459 0x30c002802701a2 0x4fc28185fe81a3) (w 0x44403d80d10252 0x11b4141842d121a 0x2474362874b1516 0x1d6c3a282e705d6)) (q (w 0x2b7c52483d30626 0x1c8427a84bb107e 0x248423f8317087e 0xbbc1ea8923003e) (w 0xfdc25f84da81a3 0x3440a48a37066a 0xda453440d1803e 0x333c25e89210a02))) (q (q (w 0xbbc175801f01a2 0x994175822c827f 0x48e282816b0246 0x158428f8c430321) (w 0x12449982eb05de 0x10ec49083690246 0x28dc19a84d907da 0x344667813f0292)) (q (w 0x14001801f0186 0x126417801f89ea 0x1d2c3a281031279 0xc6417382ef0dce) (w 0x10ec3a984f50eb6 0x4041988b75087e 0x34602480c3003e 0x48e1898539137d)))) (q (q (q (w 0xf4c080833119d5 0x12400f84f51242 0x2b3c490413f81a2 0x7c0808331079a) (w 0x346068813f0092 0x15e426c816b04c9 0x524061810116fe 0x7c21a8403066a)) (q (w 0x1240688a37000a 0x2fdc4518ca6827f 0xa3c08084b91266 0x15e417382ef04ca) (w 0x10d4201813f09b6 0x52451b8335087e 0x7c02480c301a2 0x212200fc00509ea))) (q (q (w 0xcf41d9404990f2 0x11b41f9804b1096 0x1d72061c37110ea 0x120424180630092) (w 0xdc406185f108e6 0xaac3ab800903c6 0xb9c177874b0e8a 0x12ec540801f0eaa)) (q (w 0x27c5884049909a 0x27e00f836f0012 0x304c00f895f0189 0x7c672809f000e) (w 0x20dc550409f8092 0xdbc00f80091652 0x20b415540c38092 0x1d2c5c9826504ce))))) (q (q (q (q (w 0x1d7409082e7029e 0x11cc24085250a96 0x11c4236851f0af2 0x234c4e1804d0e8a) (w 0x27c06180751762 0x7c672836f1826 0xc62024c84d0092 0x251c490404d8882)) (q (w 0x13451d409f87ee 0x119c65b847f08fa 0x2404f805301c6 0xfdc00f8a811292) (w 0x13466684ba809b 0x5b2024c04907ee 0x1514372812703b2 0x1bc1cd80310a4a))) (q (q (w 0x15ec1d985830086 0x248405184ff06ce 0x28cc425843b0862 0x3124431875b195a) (w 0x240808753017e 0x20bc3ab801f0182 0x98c12e82610092 0x10c442583b08063)) (q (w 0x166c671409f886a 0x12ec1b9809e817f 0x240808031013f 0x124417801f0182) (w 0x30e02783b68063 0xc441e83250762 0x40413080bf1096 0x20bc00f80c10012)))) (q (q (q (w 0x28c4d840318092 0x26c2051c43d086a 0x28c41740c5887a 0xbea018c0310092) (w 0x19b436386e117e6 0xc2051c6af0d52 0x3040048101013e 0xc6024882f003e)) (q (w 0x12bc18d87e70eb5 0x1604219843d0b06 0x27e11183fb0afe 0xd9c068c42d0761) (w 0x2421d83ef0632 0xc43a98757013e 0x4fe00f8049105e 0xbbc3a58cd90e89))) (q (q (w 0x12b40a7c10305ce 0x16b43ad8721107a 0x86c21e843f086a 0x10ec09f85810af6) (w 0x12441787530eae 0x212c1f78910827f 0x40c66c422d8786 0x97617384ad0e96)) (q (w 0x10fc1cb875b0e42 0x1d142168911087a 0xec41da851f00ea 0x4fc25d837300aa) (w 0x1d4c00f809f0012 0x20bc018822d0eae 0xc602481010092 0x1d4c3ac888d0ead)))))) (q (q (q (q (q (w 0x27e44687a08093 0x1b8420f86fd170d 0x21f445c87dd0fce 0x205209fc75b0eb2) (w 0x226c3ae87f51832 0x2a942ef875b09be 0x1d2c0f1882f109a 0xaac43e89650e8a)) (q (w 0x213455282e705de 0x1d5c3a9882f0062 0x189c594422d8eaa 0x24116836f1532) (w 0x20bc01884bd003e 0x23ec4e8422d909a 0x2134552862710ea 0x1d52131c007105e))) (q (q (w 0x2e54238413f827e 0x1c1b88bb1051f 0x7c1168031105e 0x7c004422d909a) (w 0xcec1b189108663 0xcc406083f91652 0xf56116801f0902 0xd4e21d83531221)) (q (w 0x23b429282830d95 0xb9c3a582ef0e8a 0x1d5c3a980310eb6 0x1c842568103062e) (w 0x20f41a983c3087e 0x8b408080c10876 0x7c1ea8009087a 0x115c37b43d5845a)))) (q (q (q (w 0xd4a1f7c4df0bbe 0x106c594440386c6 0x3041fc833b0806 0xcc6116801f0662) (w 0x1d1414181e31031 0x1c8417382ef0e96 0x1d5c3a9822d087e 0xf561ea87550eba)) (q (w 0x8b41ea843d0eb5 0xbac177897887ab 0x24060835306ca 0x7c1ea83310202) (w 0x3061168031097a 0xfb4025884b0769 0xdc4198c87508da 0x2a2c51343d58902))) (q (q (w 0x100e240842f1242 0x151c09281b10b51 0x12044a983ed11da 0xf540e38402883f) (w 0x10c6018822d0182 0x10fc256814f0e41 0x1d6c20f88ed072a 0xfb43ab87530902)) (q (w 0xf5400f84310676 0x71c11680310182 0x53e060822d07aa 0x3041b883310459) (w 0x212c48d8318838f 0xfbc0644331845a 0x3041b883308193 0x71e0e3847d08fe))))) (q (q (q (q (w 0x2484198c36b08cd 0x21f44ad43d5885e 0x149c2a886c71116 0xf8c5c343ef8bbe) (w 0xd5c36384670dfa 0x137c2c283ef0aa2 0x1d643aa85270bbe 0x3041ea822c87df)) (q (w 0x2e1c45d87dc87ab 0x107e21e875b0b0a 0x7c1ea833b07c6 0x53c3ae8757045a) (w 0x1d4c3aa80310eb2 0x1614064414f838e 0x8b420d814e8193 0x71e467846c829f))) (q (q (w 0xdd401884bd0902 0x71a19dc0c1029e 0x53c0188375097a 0xdd419d848b0182) (w 0x30401884bd029e 0x1c84425825c829f 0x1d5c3a9843f086a 0x8b408082ef0e8a)) (q (w 0x20f40e3c14f0eb6 0x32212ec22d0876 0x9740e3875d08e6 0x1d643ab87530eb6) (w 0x8b421e87550062 0x71c1a78ab2838f 0x8b4060814f0202 0x2632018c031097a)))) (q (q (q (w 0xd5c3748aa1110a 0x149c2ef888d0fba 0x1acc2a840c189be 0x25020a7c5df0a16) (w 0x289c09281b111ca 0x2c9c2a341c78902 0x2a942408a27038e 0xc5c1c78a44845b)) (q (w 0x241b88aa084bb 0x20bc01883cd003e 0x21f462c85be8677 0x1d143a582ab0e42) (w 0x12b408182ef05ce 0x1d541e6882f0902 0x12ec5408a270a4a 0x25944af8ad30eb6))) (q (q (w 0xf343ec87530902 0xcee19d882f0062 0x259450e8c0d16a9 0xdd641783cd0fb2) (w 0x292a1eac0310676 0x12b45508913181a 0x10c641783cd0fb2 0xcee018833b07aa)) (q (w 0x10f421a843b1889 0x10b423343d5879a 0x129c36284339262 0xf541e6843d0876) (w 0xdbc25384328883 0x12b2219c0310882 0xcec1e684330836 0xf5401844338062))))))) (q (q (q (q (q (q (w 0x31462d44418676 0x33ac256842d0206 0xa0c29a83970976 0x24843ad8721123a) (w 0x10f421f84350876 0x1b3222bc75d079a 0x33ac192891d072e 0xaac15d845689eb)) (q (w 0x1d2c21984410eba 0xcee19d803105ce 0x2b2a219c0ff0235 0x2a841b786c506a2) (w 0x115e19d884c8883 0x13fe1b580e908d9 0xf8c3a586d1170d 0x14162ef8a8b05ce))) (q (q (w 0x14122a2c2830e25 0x1d5402687590b0a 0x24743ae85350976 0x10ec4908721188a) (w 0x10f43ad843f086a 0x115c08087530062 0x248422b404d8676 0xc6018804d07a6)) (q (w 0x1d243ac8b2f0e41 0x25b4236404d8e96 0xae4474433b86e2 0x11ac397851101aa) (w 0x2a041fe8a77095e 0xc4012875502f2 0x115e4178b2906ae 0x115c026822d0eb9)))) (q (q (q (w 0x24594836312be 0x1d2c3a282ab0676 0x7c3ad82e705de 0x40c417884d05d6) (w 0x21e43a44505895a 0xd8c19d802c8a8f 0x20bc00f850512ca 0x2b64155402d909a)) (q (w 0xb9c3a2874b03c6 0x18c3ab852705de 0xec41db875506ae 0x1d7418c8327127e) (w 0xb4240847f08fa 0xb6018884d105e 0x289c2928c590a1d 0x5e402687210eba))) (q (q (w 0xd8c22b875512be 0x2ca41558357181a 0xcec3a587450012 0x7c3ad82e705de) (w 0x40c426882f05d6 0x1e2026c02d095a 0xed404282ef0676 0x13bc4b2838f0ac6)) (q (w 0x7c256804d138a 0xb4018884d105e 0xc9c6068b5a809b 0x11fc23e8319150a) (w 0x20bc016804d0902 0x27ca016c031109a 0x13625f8009128a 0x514653808519a5))))) (q (q (q (q (w 0x1343f88a5716fe 0x248436d8363159e 0xedc027843d0876 0xc400f8839065e) (w 0xfe4073404f805a 0x28420a2c4ff0012 0x271a22bc3f7085a 0x176c3a585830566)) (q (w 0x13fe54582e70baa 0x151444589d91361 0x2440080e10cca 0xbbc1ab836b0e8a) (w 0x13fc3ae846b08ce 0x7c49084ad0206 0x1c843ad8283086a 0xb9c3a5802d087e))) (q (q (w 0x1d5c018875508ae 0x1512282c02d0876 0x24557874b01c6 0x26a459483f705ce) (w 0x1c8428283690a02 0x10d421d89210206 0x1d6c01684ad087e 0xcc44a94505803e)) (q (w 0xb420d85048663 0x13c080802d087a 0x1d2c50987488a0b 0x1d742c282e705d6) (w 0x10f43ad875915be 0x1c844908a570206 0x15160168505087e 0x26c456584cf0099)))) (q (q (q (w 0x26a427f84670662 0x2484390854507ee 0x1d6c081843f086a 0xc4016843d14ae) (w 0x7c02781010a0a 0xb402781010836 0xf4c490884c805b 0x289a026c02d079a)) (q (w 0x13e21e8921072a 0x1614509810b0e11 0x10d43ad87211792 0x2134016843d087e) (w 0x1d24173874b0eb2 0x13c3ae44ff85d6 0x213401684ff0a0b 0x119c1c5892089ff))) (q (q (w 0x213401684ff07ee 0x13fe01684a50202 0x15163a5853d0e91 0x152e016834f09fd) (w 0x19ba2bcc10b0fd9 0x2ca423680090a4a 0x22146068a050aaa 0x1514301866b0eaa)) (q (w 0x1d243a587090af2 0xbbc17582e70e16 0x152c41787570eba 0x1341dd801f0bbe) (w 0xb427f83c3079e 0x16a6252802c8a8b 0x1fc400483ad1651 0x7c25f8a1704c6)))))) (q (q (q (q (q (w 0xf0c1e38031009a 0x152c417802d09fe 0x1f1a131c5a90a8a 0x25042ea82b30a4a) (w 0x1c242bc82631552 0xbbc173870b0e96 0x152c41787571096 0xeec2ef85a90a8a)) (q (w 0x13fc1e183cf009a 0x29e42cf4263805a 0x222c43b86c70e8a 0x12bc0a7850b09ba) (w 0xd5c1d685271502 0x1d544da80090eba 0xfcc4de887508ce 0x20bc3ab884b106e))) (q (q (w 0xf3c1e182630a96 0xc400f804d09fe 0x1cc200fc02d0776 0x11a416280d51196) (w 0x1584292838f0b92 0x181c430880703b2 0x16d437586e30c86 0x18cc069817909ba)) (q (w 0x44c00f85df0e8a 0x1c84509874b0232 0x1d6c2c28103087e 0xb6256884d087a) (w 0xb2018c01f0e8d 0x1d2c1f182e9113e 0x24841078a130c9a 0x1bf43aa84ad0206)))) (q (q (q (w 0x1d742c285b90dc2 0xc421f872104f2 0x213421e875b0bbe 0x156400b8088805b) (w 0x134c26d87090732 0xcd45c888930fd2 0xb940a287450e96 0x19b4016874905da)) (q (w 0x1d742c285b90dd6 0x24843ac85df15be 0x1c8413c84ad0206 0x213421e875b087e) (w 0x1d2200bc4bf0062 0xcc40a28009168e 0x1fc422b8335128e 0x21842e489210876))) (q (q (w 0x1c8413c85b90dc6 0x149c018884d087e 0x16142ef87570eaa 0x1d2a016c75d0eb6) (w 0x115c545404d8232 0x12fc00b802d11da 0x248421d84350eb2 0x2b7200bc84d087a)) (q (w 0x1bf42b784af049a 0x10b42c285b90dc2 0x2abc4d4875d07c6 0x10d43ac85df002e) (w 0x1c8413c89210876 0x213421e875b087e 0x1b1423340178062 0x1b8437e8b8707c6))))) (q (q (q (q (w 0x2b7c3ae85850b72 0x9e4490843b0bbe 0x10f43ad843f0e42 0x1d643aa8031109a) (w 0x1014188402d8ea6 0x107c446833f073e 0xdf420e83ef0192 0x13244cd80151242)) (q (w 0x9e448586e10d52 0xc4426843f0e42 0x1d643aa84b109be 0xe8419f85868113) (w 0xf8c2858551170e 0x100c4768bd30a4a 0xc6c00a80890eba 0x1bf4442899b0992))) (q (q (w 0x1b8437486a91116 0xb43ab84df1216 0x1d642ef87550962 0x24841be8435083a) (w 0x1d6c21f872104f2 0x1d4c018884d087a 0xabc2904015802e 0x1bf4326820f0e92)) (q (w 0xf8c3ab890b0dc2 0x26a4280824d0eba 0x1d4c25e8015155e 0x24843908279002e) (w 0x1d6421f84350876 0x213421e875b0062 0xf8c454875c802b 0xe5413c8467144e)))) (q (q (q (w 0x24843ad87210ebe 0x177c21e843f086a 0x5e0188759109a 0x1d4a016c9f112a5) (w 0x10f420f842d15ba 0x1d643ab83e3109a 0xfb449984bf0eaa 0x141400a884d005a)) (q (w 0x2cf2044c015109a 0x1bac3a2864301a6 0x1d242dc816f0316 0x9e43ab87090a3e) (w 0x2f241ca820f0b0a 0x1d7c3ad87211266 0x10fc21a8921002e 0x1d6442685df087a))) (q (q (w 0x5e04480150062 0x9e413984430e41 0x14120a2c0310113 0x564268015002e) (w 0x7c3a3808911a9 0x205c0688466802f 0x2e444474089802a 0x2425f837501a3)) (q (w 0x34625f80d0829f 0x3443a9813f013d 0x1d6c004814f0eae 0x1d543ae8aa512ca) (w 0x5443a84ad0112 0x1d6204fc46706ae 0x5e3a78749002e 0x12b400b80e7013d)))))))))) (q (w 0x2a944b2875b0eba 0x2b7200bc089002a 0x12204fc34714b2 0x11541ab809f0882) (w 0x257c00b840b148a 0x5455289650eb6 0x2243aa84bf0eba 0x2f)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(10,1089992070801244255),(11,76171255913816587211767903),(15,1499231),(16,118211594215559),(17,9187577560622870315190),(18,16309379303),(21,25390246351217788077613065),(22,8634067138824709480654),(23,954875282531164297),(24,778294),(25,79170139185167),(36,73148867559737087547498570),(38,10805715008),(39,1139543761397407953),(42,114363102224523),(43,370240508544743051130977787889309098033158),(47,544755279439118145865691332752),(51,673463562802440916150167601159),(61,113261375783055),(62,117659959230615),(64,517286689427102108695301729244003095109658),(65,36271648864101102483046444),(68,8929215044004397842527),(75,34456525915544701768908806),(77,130869245464505973024653331),(81,7281701998144403223534373668585520),(83,133605830647955),(95,1139544310817661106),(96,313095338614918942425908144445614937923679),(97,936862535571259531),(98,9298253512118309126354),(99,1540350927046369350),(100,309521584070648513799190732892),(105,113259361722383),(115,990912328639144083),(118,119859250946183),(122,5760432126539666074735619711574022),(126,85768014356507),(128,14631419999),(143,222104838832168),(145,139104597401805),(154,31131758528153741401669642),(157,6125540256393235927987932551790632),(159,623996742129925801675538030679),(160,1040455771018895529),(162,88518806986809),(163,9187514497032538161359),(168,313091682872998208164800610350533086134406),(177,113813010899089),(180,38689869460746878073749542),(181,16108036281),(186,264944558653512676857186967592),(190,13355924648406880313355),(191,18438258805648117498970122),(192,777516413555760094553181634604),(194,1080981022584717456),(196,1646745),(199,1058470170803527819),(208,128452353101016640017219596),(211,1121524415823773900),(212,132505177284623),(217,15772475506),(227,1139547061408719021),(228,71335294263840300300902575),(230,100067437764751),(232,105560699969583),(255,1085494517682217105),(266,1378133375638200343),(267,6368958884011645846577117779017768),(268,108202661326189092844003375),(272,1099011913835569335),(278,76473708765688921155354831),(284,126034796609696959604080660),(289,76171514199765411257778348),(290,9298280541963685331113),(294,1085496717980950733),(302,8929291605748087439565),(315,11437526291494759424041),(317,96718788228419618550841369),(323,1121530463137489065),(325,1121530463204679852),(327,8929210537655118545042),(339,9335174031210683621558),(340,851278746333962378),(341,1499194),(351,11585118260682304167978),(401,13245307242607689850936),(406,139104395698349),(413,990912328505090187),(414,126458200121478),(418,9335110968169972957372),(421,132505379897520),(423,14430118095),(425,968387733029568659),(426,120960709157024),(432,32039412254177976394006534),(444,8634062630277010899082),(448,1630361895557636173),(452,198465338834984),(490,1139543212312682703),(493,139103053684881),(504,136901614297260),(506,1139545409590984885),(515,921139219441970303187357696050),(520,16980254908),(525,14832853207),(528,299616552599009877521965965362),(536,76171219002310741942599775),(537,4462605538603907146411177665495180),(540,14430076952),(544,623996742093014357411175727311),(558,4929066279031579845472555744329754),(561,111225898279992691517685777),(567,990912328102002771),(578,139103053766856),(579,121510733349021),(581,9298240006267967611082),(582,1139540462795194525),(586,16711917725),(589,139103053611165),(591,124829265653053476420935767),(592,12765628834750780792858),(593,316947410622438421332469669935),(602,224308023312483),(626,13208413748962376736809),(629,139104597016733),(634,41875712501564385193233498910488133839),(641,136355080093864),(649,1581110),(654,1058470171474796714),(656,129207784546474),(670,11806479192865622065184),(675,1135009371148263485),(687,96718529974000387191210001),(697,1878064824006098994),(699,1121523315976298665),(709,13651153627726985224245),(713,162181455118376),(719,13577366650333239574576),(723,9335169527061367193780),(725,138554908754100),(735,13355929156955920621615),(752,28455207006),(759,213856219643910),(760,8486466158039661658246),(761,216055242899462),(762,213308745809960),(763,34456525915544702910005266),(764,222652312666118),(765,195164521971718),(766,224853617901608),(768,1121528814205788361),(770,2810167),(771,3547451),(772,1697955469567909910),(773,3514641),(774,216057524879400),(775,3514649),(777,3514653),(778,3547421),(781,3318049),(782,3350817),(783,32038452888361113923944458),(784,220455571390504),(785,28992077918),(786,61479310120983581885907971940762877992),(788,1062978718233223343),(789,164380478373928),(792,218258695880776),(793,8560329705972183711912),(795,297140974715045566830726447156),(796,316932297315451575566866841614),(799,20335034462),(800,232756908816962640674497576974),(801,3547439),(802,3186995),(803,18136064257745605194104854),(804,134154512908402),(805,11806479192865622130736),(806,13651153631026661179442),(808,16624574910307145563291670),(810,3547447),(811,3383611),(812,32340979549718945017839630),(816,13208332681418425950255),(817,129207314817231),(822,3547457),(824,3099395317538511470598),(825,2332704912893443004169322554933273),(826,1544791853705740358),(827,114363101438023),(828,224306009833544),(829,139101174472872),(830,1139539913509396685),(831,3023183),(832,3481935),(833,3514703),(835,14020088512500852293692),(836,2842967),(837,3449175),(839,3514711),(841,38689094508320405579890717),(842,1121531013698519208),(843,14020088508102268911676),(845,3514715),(847,1540294300586926102),(848,2089320948200596116642836349575182),(849,100949254004974105169363023),(850,8195009592078595304595239553302568),(852,3383655),(853,3449191),(854,3481959),(858,1139543211507310793),(860,3481963),(861,2974031),(869,299615645646426766220542205984),(871,1139544311555645621),(873,3416435),(874,287236849716500806075570118703),(877,14832722120),(879,11585118278274758623261),(883,113813212414112),(886,4722884453457749270607),(887,96718788228419618752167965),(889,38690238400127003955519517),(890,1085489020191482032),(893,4722789856972772868128),(894,3383667),(895,25569525854),(896,28186771550),(897,21542994014),(898,76171182126839190646915119),(899,4612194984015461744688),(901,864786795631353905),(902,6490985146439458115534816635379744),(908,1080959577744744497),(913,1116992773347090489),(943,14228791499),(944,5111761502067658492344990255800376),(953,8154384218563153469494),(962,8486466157489234174016),(971,8486430115490425069607),(994,113813011112078),(996,1400645875545718798),(997,2941231),(998,13208413754460270542886),(999,3449209),(1000,3088705),(1001,316949224343213728106459562016),(1002,96718234961208694821617681),(1003,563016481593081912),(1004,8486488679886492393677),(1005,3383599),(1006,1693419988130340967),(1007,27717009502),(1008,3088695),(1009,576527280542302264),(1010,4722789847626051567654),(1011,4464634545523806453830),(1012,72846488431799445993488416),(1013,931027632500442595833430671385),(1014,1671192),(1015,1058466873409683663),(1017,116562125701262),(1019,38689795660254835544285201),(1020,954876934080757899),(1021,37480722275684918531293224),(1022,11142297321521979711530),(1023,309519165923708230582120095758),(1024,11806425149669892284448),(1025,28723642462),(1026,96718677547955175890878481),(1027,11142315338119512449038),(1028,11142671185715952746510),(1029,1094477525801844870),(1030,113812742217870),(1031,11437526296992653131814),(1032,132504104632497),(1033,13577348635934796931113),(1035,120410953343179),(1036,37783396483988588098682928),(1037,72846340956976084891861126),(1038,837771247731761298),(1039,96718234826095207838384153),(1040,2629947),(1041,1139543212648366288),(1042,120960977207450),(1043,1139547611231568050),(1044,1581102),(1045,3449143),(1047,14631485535),(1048,2842939),(1049,3416379),(1050,316950432973840415854866948125),(1051,121510733422799),(1052,1040449725382910154),(1053,139102113759385),(1054,16980353224),(1056,4722848418613416312911),(1057,139102919065754),(1058,3481903),(1061,14228791503),(1062,14362984543),(1063,3383607),(1064,4464634519132641361952),(1065,2629943),(1066,986402681496641671),(1067,316949224343168704206558650393),(1068,38689426680315922522431502),(1069,2454451367624075605922269527941134),(1070,1139531116342493384),(1071,1612415117013073958),(1072,3416445),(1073,1139547611231699122),(1074,4612109392530448449568),(1075,139104395960529),(1076,3416411),(1077,136352327803005),(1078,16644571265),(1079,4612109392530448465962),(1080,7674777888649368436870),(1081,36574175471409690399072288),(1082,990912328639307915),(1085,128650578813027),(1086,133056611278947),(1087,132505111175335),(1088,9150670557827942449320),(1089,16174882992),(1090,3481969),(1091,76473708761179823231574216),(1092,1139539913106604205),(1093,3383659),(1095,1040445877024571527),(1096,94905289007684416478355482),(1098,1040449725315760270),(1099,3449203),(1100,3039547),(1102,1135037413930442924),(1103,9298244509318174482601),(1104,133605831188693),(1106,3529495828900049872501464530944014),(1107,986406530055766216),(1109,35063091961346402097225750),(1110,576527279736995896),(1111,98967926169768),(1112,16624574905800796888285198),(1113,17833685210871661313736710),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,138555109056627),(1118,11142315338119445266446),(1119,38690090808156164995727385),(1120,2973999),(1121,1116998270905163831),(1122,118211594018951),(1123,131957099831405),(1124,132505379938511),(1126,3121467),(1127,129207784136843),(1128,1058466322848465038),(1129,8671005666816961405067),(1131,4169387534761486311456),(1132,13872528070709923864632),(1133,1139543212648317098),(1134,139102985822269),(1135,1139544862318485724),(1136,105561236906039),(1137,136352327213111),(1138,136355885498548),(1139,139102986403957),(1141,139104060407989),(1143,11585073225236054728730),(1144,109411771653779054783848495),(1145,3416427),(1146,2974007),(1147,139104060145781),(1148,851282596369686674),(1149,1103514963975757970),(1150,1085481323139809415),(1151,139102986346675),(1152,139102985756733),(1153,38689574254271261716135983),(1154,1085497268072218825),(1155,11437765008663691845682),(1156,132506722140336),(1157,13872496541113814605880),(1158,102265051635847),(1159,83568722632727),(1161,14832853192),(1162,7084252354570109820987),(1163,995413729243398294),(1164,1810641),(1165,968388282987135177),(1166,9150670557827942711496),(1167,13208386729564038815782),(1168,1761484),(1170,16711844044),(1171,14228750535),(1172,121510196502728),(1173,8634112159971199967296),(1174,7084382990303103352984),(1175,1914056233065988110),(1176,132505044336838),(1177,16174973137),(1178,614088989689740372977409851544),(1179,14765596832),(1180,1058466322848104590),(1181,124259109585010),(1183,1058466322915647686),(1184,139104597270716),(1185,1094495120403939478),(1189,120960037953681),(1190,108202698242195238399959087),(1191,4722789871818260496410),(1192,9298194954321929101383),(1193,8634067138824709456076),(1194,11806479192865420607517),(1195,1135037413930541228),(1196,1085497268072095913),(1197,13356005721448725102666),(1198,1121528813870252208),(1199,1671321),(1200,132505110650929),(1201,12953329680),(1202,2040012),(1203,9298244509318241820880),(1204,1040449725517127830),(1205,7674777888649368625296),(1206,114363102093451),(1207,1139539913509298381),(1208,869283246352506959),(1209,1085497818096238760),(1210,114362834026656),(1211,27918336094),(1212,8670987639222433071242),(1213,4722929496601989464156),(1214,15200693646216236204092),(1215,139102114029721),(1216,1823999081979174918),(1217,8707921672960638042284),(1218,4722789854223926706202),(1219,4722789853673566847002),(1220,4722789852024635015190),(1221,38690090763120168722120729),(1223,114363102478471),(1224,70730683825120790760251596),(1225,132505044336775),(1226,8486466158589753508040),(1227,114852565094406981922807837),(1228,1139543210634838204),(1229,13208413754460270772294),(1230,1121523315976364201),(1231,9298240006267967209642),(1232,1040455772629557383),(1233,1139547611231781084),(1234,8671005660219488985293),(1235,8671005660219757420744),(1236,129207314825421),(1237,76473745663680668939780263),(1238,1121529911972389045),(1239,896342341883292443312474710090),(1240,9298276039463033012434),(1241,8707921672962785788108),(1242,9335147007963584700620),(1243,139104530301141),(1244,1085473625149415592),(1245,14295892128),(1246,1058466323251216591),(1247,139104597409992),(1248,8634058125577939419334),(1250,1121528814205984976),(1252,13355924648408021327914),(1253,1499182),(1254,9298244509318241714380),(1256,9335151511563212128460),(1257,1842040971433844776),(1258,9335169527061702738093),(1259,1040445326731919498),(1261,9003105606939157643476),(1262,132505916383377),(1263,13758603409),(1264,4464535439940503601184),(1265,14832820381),(1266,126451555590243),(1267,132506722099376),(1268,1139540462862344379),(1269,5132046386646391757549858316468368),(1270,120960977158227),(1271,120960976576539),(1274,1040449725516660871),(1275,15975456864322930016288),(1276,74960116007462272821067808),(1277,4746653365566915466453483746058440),(1278,579425459663930110651060027592),(1279,63145348290971402350547985950191345693),(1280,1139544860908806301),(1281,1139544862318362829),(1283,76473450479738995181469900),(1284,8670960626971927077021),(1285,936862535503724682),(1287,37783101318056363772248104),(1290,4612194984016132948048),(1291,76473745650166570851860680),(1292,9335174027361318961352),(1293,1139543212648267957),(1295,1062978719844114637),(1296,37480832969660159670714408),(1297,16980476117),(1298,132503232192657),(1299,1139547061408858332),(1300,113643749955257346237980728),(1301,1085494518957662409),(1302,132506990485703),(1303,132506990485680),(1304,1094504467595583690),(1305,1139544311555875029),(1306,1139544311555596466),(1308,8892371093253520957623),(1310,127008761258150),(1311,73450951463264434129682638),(1312,139104396075209),(1313,15200693613226860347424),(1314,8929215044004330766538),(1315,1090000317138518221),(1316,132505916833952),(1318,96718677800186443045756969),(1319,1040445326933483655),(1320,1099011914909573335),(1321,111834567592453638510764082),(1322,7708107968796173888456230609363004),(1323,132505916858528),(1325,599233709292125307270466224332),(1326,139100906021032),(1327,1085496718383489169),(1328,120960977551443),(1329,1085496717980852429),(1330,9187564032779745624237),(1331,16711868620),(1333,1121523315976560841),(1334,1044962122311319758),(1335,16711778457),(1336,1085496718383546573),(1337,2039894),(1338,96718788498638895130804256),(1340,131951059410991),(1341,1139547610493149365),(1342,129758144053347),(1343,1139543212648366292),(1345,8892393620597372199057),(1346,1135039612953878729),(1347,139104597278893),(1348,819754100241686674),(1349,130306826453197),(1350,1139547611231641815),(1351,4612231017210527318076),(1353,1914087023150121030),(1354,76473745663681218024734920),(1355,4206335084795594637352),(1357,73148683047312037466726602),(1358,126457662332999),(1359,1044962122311327951),(1360,1035945575999725770),(1361,129207314849999),(1362,1089991520709894349),(1363,1058462474557808840),(1364,1103511116020621519),(1365,8929215044004330725581),(1366,986399382491603083),(1367,9335169527061300281544),(1368,111829881547431942942285874),(1369,1058470171206344843),(1370,1040445877025063113),(1371,16309346410),(1372,1842034374364004401),(1373,930969599633468175430514532391),(1374,1139544860908855453),(1375,114363101986891),(1376,15503081578),(1377,1612398074985767010),(1378,127006881923177),(1379,930968692939103469410059976756),(1380,11437499272096421175318),(1381,9298244509318241714379),(1382,9187564043225576104141),(1383,1058460275534569670),(1384,1085485721589465289),(1385,139104396075212),(1386,42041866001037499677332962344672297167),(1387,8634058129426297249993),(1389,1044962121035997319),(1390,1117024664487215302),(1391,9335169527061703000269),(1392,1139543212782157992),(1393,16309305557),(1394,130306356682952),(1395,9335151511563212128465),(1396,954876934147391623),(1397,75264524642109965081100456),(1398,1139547611231748280),(1400,232760536037143348928926007322),(1401,8486484144393913065499),(1402,284758853980834193189330411567),(1403,16980582621),(1404,139104932724896),(1405,1139544311153000629),(1406,1139544312226742453),(1407,4722789854223926640666),(1408,1950089428668301334),(1409,8892375600151817486536),(1410,16711819471),(1411,9335174030110165172429),(1412,9335151511563211866289),(1413,104575551798932480008347677),(1414,1085495067438088337),(1415,32038674276311596202786826),(1417,38689869402176441069002778),(1418,114852675792881974466011165),(1419,37783396483989687744757812),(1420,1747432393037717551),(1421,14832697501),(1422,1819489987075645487),(1423,133606435250389),(1424,932356186829086859),(1425,119861130453138),(1426,1085484072322023622),(1428,120960977551507),(1429,136905372819688),(1430,37783396492972694656450592),(1432,120960171901073),(1433,10537345169),(1434,38690090808164962095530022),(1435,1085496717980573866),(1436,233104854622302),(1437,1139543210836074669),(1439,94905289007702009469853725),(1440,106109784743975),(1441,1531950),(1442,1531958),(1444,6125438744705404038538038238920710),(1445,968388282986668167),(1446,1139531116342476954),(1447,1139539913509134509),(1448,1360178899908419598),(1449,124258908258418),(1451,986403781008212107),(1452,113811198722191),(1454,100062470725671),(1455,113812943978638),(1456,1531968),(1457,9335169526511208620205),(1458,7084094723635081052192),(1459,109411771653782901061181479),(1460,1094498968963571890),(1462,96718788444595699669393440),(1463,73450582456316567458594962),(1464,8523413684433464967302),(1467,32340979549720044529565710),(1468,11437247068317056942099),(1469,32644945066119525420056590),(1470,127007486189734),(1471,1040455773166624934),(1472,986402131404865678),(1473,69823804979453883109982342),(1474,1058470171944542378),(1476,111829918476942290041921591),(1477,129206173147179),(1478,11437499272096421175334),(1479,118211661652110),(1480,127008760782983),(1481,1080969473349263407),(1483,1121528813870399654),(1484,1139537714150498503),(1485,136903963304096),(1486,8634058074443668545626),(1488,13651113095330943262770),(1490,13577366650333306880080),(1491,1117027412125221016),(1492,12322888959833724805134),(1493,164378196393990),(1494,126449676312647),(1495,1094503917571063974),(1497,127008760193063),(1498,297140974715081595626671513649),(1499,1139539913509036205),(1500,9335137998015349260457),(1501,37783396502000237560561704),(1502,1139547611231781052),(1503,8486321992267675230262),(1504,9335151511563211866284),(1505,1135028616763613340),(1506,1135026966354985116),(1507,1139547610761887858),(1508,14228791441),(1509,747805852612901954708832616486),(1510,13577348635934797389872),(1511,10847144907794660253719),(1512,1062978720179503218),(1514,139104060244156),(1515,1121528814205984944),(1516,914332989407846546),(1517,16980582641),(1518,1139544862318485692),(1519,119853948723275),(1520,134155586912370),(1521,1842038771873669164),(1522,76171255918323485374070989),(1523,1121528812594897041),(1524,990912328639144093),(1525,1121516168144322706),(1526,133606435250377),(1527,1761304),(1528,63145794043468081231188187460934246448),(1530,1094495670428459155),(1531,1040445877024596103),(1532,1914089222441812010),(1533,70126220951324129169359015),(1535,1058466322915647623),(1536,1085487920612253835),(1537,1121530463808970936),(1538,132506990280849),(1539,1139539912234213546),(1540,1085496716705767594),(1541,120410483466397),(1542,129206979223647),(1543,76473708761182573487063239),(1544,16712081617),(1545,1035948325181448397),(1546,14027448473),(1547,9335137990317962666160),(1548,9335169527060226113689),(1549,139102986404000),(1550,136905372541104),(1551,136905372696736),(1552,14765203601),(1553,1139547611231649980),(1554,14314948153214964662301),(1555,891425031574052344718489354278),(1556,130306960687304),(1557,1085489020191244448),(1558,16711917787),(1559,136903896195275),(1560,136903157612701),(1561,9335174032310597722319),(1562,11142099159290017587238),(1563,950361788171845811),(1564,1139544311153205436),(1565,1139543212648169648),(1566,120960172171409),(1567,132505983910064),(1568,8670987648569691422859),(1569,129206173704365),(1570,76473708761179823500034248),(1571,1139543212715114672),(1573,139104596238397),(1574,1085494517279621265),(1575,33798608172834084745915700856586253414964740284426),(1576,7261399777570449922909246547361830),(1577,37783101250491923128770592),(1578,132505111232672),(1579,1085495617529675945),(1582,1121528813870096557),(1583,1121523314097201318),(1584,1121528812259319953),(1585,76473745663672971553325268),(1586,8707921672962383143112),(1587,38690090848697360352673840),(1588,626472622208528145703354466485),(1589,316936528740341710701602275345),(1590,1062978719373934731),(1591,9298239962829606625341),(1592,139104933027954),(1593,6604510890821396422682),(1594,8043708243427744768027),(1595,134702188298408),(1596,9298275991627162460221),(1597,36574175430877293685628960),(1598,127556637737062),(1599,126447528566823),(1600,11438017184404234190895),(1601,111829881506892948957519927),(1602,9187573055923462537397),(1603,9335110971468507898056),(1604,936862535504150543),(1605,1121529913448792245),(1606,128105185681579),(1607,108203104088588605979025455),(1608,111834936590322284357967927),(1609,9335174025712856735933),(1610,15975961310911032246286),(1611,11142887365099632590862),(1612,8855491099955487432747),(1614,127558852591655),(1615,9335137998015349399721),(1616,127558852329543),(1617,71032730817082911062605962),(1618,76473450479738993033724076),(1619,596757829619378413292138127536),(1620,9150666051479267893455),(1621,9298212957725321977899),(1623,4722911480553876996152),(1624,1040449725651345550),(1625,120410953375858),(1626,38690238436166247341867100),(1628,9150548945242827260056),(1629,8929215044004330766496),(1630,8929210537655790010528),(1631,132505916407961),(1633,100949475365900790123339790),(1634,139102919458976),(1635,138554706436213),(1637,114852675792889122365546525),(1639,133606435152087),(1640,1094495670428688586),(1642,85772108693537),(1643,119857236893723),(1645,11142698173774585741350),(1646,1058466873409659027),(1647,1499200),(1651,38689094508318756245340177),(1652,626472622208528154501192302766),(1653,614091105900292572028834799814),(1654,76473450479738993235148974),(1655,12766200854575686836250),(1656,76171477315285565692346578),(1657,1121522765751042255),(1658,1094495120135954639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e00a8c0d1535 0x31a416f82d31219 0x135c27884f3024e 0x3464478333003a) (w 0x1d6443e85831155 0x3ec48788c31282 0x24343a787490226 0x1054574414f8062)) (q (w 0xa9408d894100e2 0x1d4c0a782e517d2 0x71c25f895f01a2 0x27c00b822d095a) (w 0x540448aa512ca 0xacc47740d188d6 0x160c32785d91066 0x83c13c842104a6))) (q (q (w 0x1d2448787590e42 0x34400480e70e9e 0x257c018846b01aa 0x27c00b833b0eb6) (w 0x540448aa512ca 0x2140e7887081a3 0x141a38883076e 0x344205840108aa)) (q (w 0x27c00b822d095a 0x224552895f12ca 0x541a78017802a 0x4fc06087a08113) (w 0x119c1d68add0ea6 0x212c1e687570816 0x331c3ae8015002e 0x2243aa84bf0eb6)))) (q (q (q (w 0x543318016813f 0x5400b8b05013e 0x23bc44c8574813f 0x233c3ac84af041e) (w 0x354018874901d6 0x176415980fb054a 0x306594846d07c6 0x5c04483cd0459)) (q (w 0x1fba068c09f002a 0x285c2d08c0d0182 0x212c04f80d11736 0xf341e383c30112) (w 0x158200ac015002e 0x32c44c8838f039a 0x5fa00bc83916fe 0x172428580410266))) (q (q (w 0x14341078209099a 0x2e8418d852509ca 0x1d4c675891d0962 0x222c37e8861002e) (w 0x16e437086e30d52 0x10d421d872104f2 0x20bc00f85df087e 0x1d6c2c280310202)) (q (w 0x12fc00a87550eb2 0x12433b87e68113 0x12c43ab85850202 0x22465487590ea6) (w 0x1d543ad8101105e 0x2e82024c4bf002a 0x1bf43e784c91576 0x154436386c90d52))))) (q (q (q (q (w 0x149c3a984df0962 0xeec1e687571952 0x177c3aa84bf0092 0x16140188101105e) (w 0x12600a87590eb6 0x2482044c3651241 0x22441c891d0a6a 0x22441c409f8876)) (q (w 0x3460e985228183 0x1f340998745076a 0xec4370831b0d52 0xc441780890fba) (w 0x3043a984bd0202 0x404417809f0eae 0x1243ac875b0b0a 0x20ba024c0150eba))) (q (q (w 0x2e343a440e79242 0x53e1e180e6827f 0x12600a81010092 0x1d220bfc1ed0e11) (w 0x1220c5c74505da 0x12600a882f087a 0x5e25f80171951 0x27041d8838f144d)) (q (w 0x1b84354899b0636 0x12c41ea87571216 0x10d40a280170ea6 0x1d64417801f095a) (w 0x1d6c3aa80490202 0x54417843d002a 0x54080882f069e 0x10d421d8aae802f)))) (q (q (q (w 0x20bc0248017087a 0xc343a54015802a 0x5e08185610fd2 0x94c00480b113e9) (w 0x160c2bf8205014a 0x1adc32a87cf0b72 0x1c8413c85df0d7a 0x295a024c031087e)) (q (w 0x1244ad8757002e 0xd5c21f872104f2 0xfdc235846700a6 0x12bc25d8031002a) (w 0x254c18b8a8b1362 0xfdc3aa875b0eba 0xfdc2338817002a 0x205c0164049802a))) (q (q (w 0x541fb84670092 0x1b84445850a8093 0x137457185bb095e 0x2a2c1ab8acb0632) (w 0x71e29285df08ce 0xff418c88550011 0x2a1400b81c707e6 0xcec25681450eaa)) (q (w 0xbc20e3c015109a 0x25ac004811917ea 0x2df43f981d5003a 0xcec00f8455068e) (w 0x94a0e6c015109a 0x1af43a78655121e 0x12bc2bf850b040a 0x257c0e68ae3082a)))))) (q (q (q (q (q (w 0x54233835706c6 0x1d6c0a28031109a 0x2442a895e83a7 0x74c1f983fd039a) (w 0xcec0e387570a4e 0x1d6c3aa884d002a 0x71e25680490eba 0x40c53c86cb0099)) (q (w 0x1d2a026c757028a 0xbb4174874914ea 0x1bac336804d0e8a 0x1d5c29388191216) (w 0x5140e387530882 0x21342ef84ad0206 0x1243ae875b0eaa 0xcec5948a0a809b))) (q (q (w 0x23d428541c7909a 0x134c09484af04aa 0x7561a8834716fa 0x17a116c90f0e9d) (w 0x3ac1138125047a 0x7c2bf80a5055a 0x10544128875002a 0x212c25583f3082e)) (q (w 0x5402683cf0786 0x1442024c049109a 0x12bc3a4874502f2 0x2da444589e905d2) (w 0x214415486e10e96 0x160c15980fb0b72 0x17542ed8103028a 0x254c0168a8b095a)))) (q (q (q (w 0x1242ef87550eb6 0x11ac233805306ae 0x119c40b801507ee 0x74a016c01507ee) (w 0x73400b83f30a4a 0x1d6c2568145002a 0x18c452874a809b 0x1fcc1868085039e)) (q (w 0x2b8c18c83471106 0x257c02687530976 0x213400a81c706c6 0x51408187550062) (w 0x136016875b095a 0x11ac2c080a71511 0x216c3a2401f803e 0x2403880770e12))) (q (q (w 0x1d4c25d801f07fa 0xc43f981cd00c6 0x257c1b88757028a 0xc641a389d10b3a) (w 0x12b40e38363136a 0x134016884d0eb6 0x212a00fc049002a 0x1361e683c3136a)) (q (w 0x124016884d003e 0x30bc0e3401f802a 0x2c1400f843d109a 0x7e00f843d109a) (w 0xb600f8ccf0029 0x30343f78cf5038d 0x5400f802d109a 0x20e41c78016803f))))) (q (q (q (q (w 0x33ac21680c4802f 0x10f400b84bb07aa 0x5e2568921086a 0x9541fd80b112d1) (w 0x1364094801d0012 0x19543e785bb09ba 0xcbc2ef86bd0d6e 0xacc1838b64803b)) (q (w 0xb62ea85db0b06 0x12bc00e895b0eba 0x2b741ab838f06ce 0x40441c832f1962) (w 0x9e44908435002a 0x10f43ad843f0e42 0x12b40818031105e 0x1c2200ec01f0eae))) (q (q (w 0xba40b1874b0faa 0xc6c3e681330e8a 0x1bac33681010762 0x9e448586e10d52) (w 0x10f43ad843f0e42 0x12600f8031105e 0x245a580770ec1 0x10d44d883fb171e)) (q (w 0x1d4c25d804906ce 0x5c3ab8755003a 0xc421f872104f2 0x40c00a843d0eb6) (w 0x4044178921095a 0x1241c7802d003e 0x1d5c25681031242 0x9e400b801d0ea6)))) (q (q (q (w 0x1d6c018843f0e42 0x544178101087a 0x4041a7801f0eaa 0x34200ac01f105e) (w 0x4cc4cd8745095e 0x137c3708b350d52 0x9e43a9831b1216 0x1c8441c83b50762)) (q (w 0xc42ef843f0112 0x5404f87570eb6 0x7c4178101087a 0x5600f8101029e) (w 0x5200bc0c90ea5 0x10c43ab401d8836 0x171c094852716fa 0x1b8c32a886104aa))) (q (q (w 0x9e43aa85b90dd6 0xd1c390822d127e 0x11cc2ef84a712be 0x20dc240875d0062) (w 0x11f423f8319109a 0x331c00fc01d002a 0x1d6a016c0150902 0x5423f802d12ca)) (q (w 0x11fc13c87ec805b 0x1102024c031002a 0x14e1a3893f150a 0xd1c1d8835703a9) (w 0x242c304857c80bf 0x149c02f87530976 0x160c3aa80530eae 0xd1c00f822d127e))))))) (q (q (q (q (q (q (w 0x12043ae803112be 0x11fc18c884d106e 0x124016801508fa 0x1d2200ec01d0eb6) (w 0xb6166801f96c2 0x259400e4049858a 0x264200ec01508fe 0xf3427a8839071a)) (q (w 0x74080882f002a 0x1d5c654801680a7 0x11cc3aa84bf00a6 0x20f43ae87590eb6) (w 0x5441781010876 0x20e448e4017803a 0x14e490838d072e 0x5418b839718c9))) (q (q (w 0x12f4490801d0202 0x40421d80170182 0x54252801d105e 0x20e42168cf0802f) (w 0x129c49086db0dce 0x20bc00b81010826 0x2b5c00e8015107a 0x129400e8101105e)) (q (w 0x24a4245405f802a 0x52038c8a11362 0xc8c4cd4077894e 0x1b9c390831b04f2) (w 0xc4417843f01ce 0x1d4c00e81010eb6 0x1d5c03884af0972 0x5441e807700a6)))) (q (q (q (w 0x40402f8017105e 0x74417843b003a 0x20bc21e8015094a 0x1a43ff4015803a) (w 0x76022805c802f 0xc621a8ccf155d 0x14e18b83f312a5 0xaa02ec2cd0d2d)) (q (w 0xae06680cf015a 0x91202fc4ef14d9 0x2bac27784d502be 0x226489805280ef) (w 0x27e05682070471 0x1cca056c33311a1 0x1d92060c725020e 0x178c3df40c59186))) (q (q (w 0x544fc40c98bd2 0x178c2f287bc819f 0x39e085872081a3 0x5e42f182c515fd) (w 0x1e743cd873718ea 0x2bc2075c0150f32 0x3ee00a80dd058a 0x1cc4080c2791159)) (q (w 0x51600a87410e3e 0x1da20a7c35b01f5 0x53c3d587290202 0x1d02080c015028a) (w 0x4042f187ab029e 0x1ce429386f28203 0x53e00a80d10f52 0x57e00a8c7308b9))))) (q (q (q (q (w 0x12e41cb88a10939 0x3f40af41c7947e 0x3ec39741cd8576 0x57a07dc35b02f2) (w 0x1cf43dc82c50bc6 0x219207dc0fd01f6 0x18fc0e241d3802a 0x25ca0eac0150266)) (q (w 0x8e62b1856109f6 0x2472122c3930de9 0x912131c393072e 0x57a152c38d1886) (w 0x30c20afc2c501ba 0x3243e142a98226 0x21ac0af87348193 0x73621e886b039a))) (q (q (w 0xa0c083870314e9 0x1eac39487890e72 0x21ac21f8473039a 0x7364f18015087a) (w 0x3ee17480fb0e89 0x53c08084dd12cd 0x3ec3d3817905ce 0x129423981c701d6)) (q (w 0xba43a2843f087a 0x247439f40eb839a 0x1d0439d814509be 0x34207dc2e702be) (w 0x1ea207dc0fb123a 0x1da413c8caf123a 0x1ca43d285e305ce 0x3ac1cb80fb0f56)))) (q (q (q (w 0x10ec0e689e31242 0x11cc252843d087e 0x149c47840eb802a 0x3ae075875c81f7) (w 0x28ba080c1f51899 0x78c17d414f8a66 0x1d6c2f48756839b 0xc8e52083188623)) (q (w 0x20f2198c0fd0535 0x3ae075833f8876 0x1e4a1a7c0fd19dd 0xd9e43587c30bd6) (w 0x7644f082ab0ec5 0x31e21bac015048a 0x1d2c067877313c2 0xd9c175824503b2))) (q (q (w 0x3041ba437d802a 0x1c82060c7810eea 0x13743a58145020e 0xd9c4b382eb06fa) (w 0x129421f849d0182 0x31e2060c0eb0826 0x54637877318f6 0x1c84083872e828b)) (q (w 0x1bfc02e43758e96 0x543ae87550eae 0x23cc2c189ae86fb 0xd6c4bb8cb51082) (w 0x1d0c39b873d0e7e 0x541b3874b06fa 0x2482060c4730182 0x3ac3a4426384c6)))))) (q (q (q (q (q (w 0x51439182fc81d7 0x1e2c0628cae828b 0x19b40a287910f1e 0xbac00a83670c46) (w 0x18a43a28263087e 0x12741cb838d01d6 0x2f0c06081c7086a 0x51621f83748183)) (q (w 0x1d6a060c7510182 0x3aa0e3c75d0bc6 0x322060c0c105ca 0xb943a440c981a2) (w 0x1d742f3874a81a3 0x98e2f2875681d7 0x3064f1843d0181 0x136209ec13d18bd))) (q (q (w 0xe34314436782c2 0x20ac640437d872e 0x103420c82208727 0x30619f80c08443) (w 0xc8a1cccbed0631 0x1c22191c48f0926 0x253a1cfc72f0212 0x2f7c3aa43a1802a)) (q (w 0xf1e2998bd4875b 0xf564cb88cd0dbd 0x117a1f7c0150849 0x5422d4401802a) (w 0x103600a84288807 0x109a20bc0150855 0x54230441d802a 0xe9e00a83a6883f)))) (q (q (q (w 0xe921d4c0150751 0x541d543a5802a 0x108600a87d68757 0x262a212c0151311) (w 0x543ef4427802a 0x10ae00a87e28853 0x1c02218c0150c45 0x544bb4441802a)) (q (w 0x115e00a88028887 0x215a22dc0150bc1 0x544c3445d802a 0x118600a89fe88bf) (w 0x21ba23ec0151069 0x5458544d7802a 0x13d600a8a1489b7 0x1a4a0b4c01502d1))) (q (q (w 0x5432044ff802a 0x141600a897a8a03 0x26122a2c015151d 0x54578454b802a) (w 0x15e600a89e08aa3 0x2022c3c0151671 0x544814081802a 0x16b600a87068b53)) (q (w 0x1bea2e3c01518a5 0x543f245df802a 0x17fe00a88588bc3 0x2bfa301c0150d41) (w 0x5463d4609802a 0x189e00a88d68c47 0x32ba31fc0151625 0x543fb4641802a))))) (q (q (q (q (w 0x19be00a88ac8cd7 0x319a33bc01519cd 0x15042d54015802a 0x27ea2d5cbd71806) (w 0xf342b08995071e 0xfc40b2892c8d27 0x13bc60185630516 0x5962a185350976)) (q (w 0x1a862268a9501d5 0x147a354c68f0819 0x241b6839b008e 0x53403d807d004e) (w 0xd4093821b043e 0x1a8410081f303ee 0x12ec27d89a7066e 0x5942b089c50aba))) (q (q (w 0x15fc2bd893312ca 0x11e228844d087a 0xeaa03ec22d0e8d 0x1e5c28f8357175a) (w 0x1a040e081c302de 0x1074348868d0c86 0x1f43a7816581a6 0x8040f982e70e8a)) (q (w 0x87e0ec8451087a 0x8b63d185e70f0d 0x1ecc1b6c67507dd 0xdb43c5467592a2) (w 0x8b433a85e70f0a 0x14d426e8561043e 0x10f425d8b2b134e 0x259449984af089a)))) (q (q (q (w 0x150c14580ea843f 0x259410f89c509de 0xf8c2268a951266 0xcec4eb421f808e) (w 0x13bc02f84d3079a 0xf340a3422d887a 0x97c0a64147887a 0x874178414d8396)) (q (w 0x10ca10ec30d024e 0x4940d581f9015e 0x8fc0fa843284bf 0x97c093821d047a) (w 0xd401341f5861a 0xbbc1308a2500f6 0x240a681f50436 0x11941b5856109f6))) (q (q (w 0x11441c783911596 0x51c19b80a9152a 0x2594256844d087a 0x6b407c801c804f) (w 0x762b0839b010e 0x1d2a01ac2591039 0x1d342f3894d1052 0x1ab43ae87470ea6)) (q (w 0x1d3c03e841d0d1a 0x137427d81270436 0x742a180350b82 0x934013846d055a) (w 0x2a5422884ad12ca 0x8b40a383e3089a 0x276c023857d0152 0x76499843d043e)))))))) (q (q (q (q (q (q (q (w 0x1a3434083ab0e99 0xd609988b0804f 0x150c09381fd01d5 0x24cc4b289090aba) (w 0x16f42cc844d152a 0x7dc532401d803a 0x1ee34a89da808f 0x21e29b8c430ac1)) (q (w 0x763ac84470039 0x105c0998b010d21 0x3e63a98a9d0e8e 0x15fc1028c7f1161) (w 0x59428f83e302de 0x2a842de84bb01a6 0x144c4e2855d00f6 0xe5c0ec820103fa))) (q (q (w 0x1f40238319187e 0x1d1417386db0e9e 0x1d6457b80eb05d2 0x1144226843d088e) (w 0x1134489801d094a 0x9c206401d803a 0x10f465e4027953a 0xc141838c1d088e)) (q (w 0x158412e831880f7 0x53618784ab094e 0x11340a6830d1979 0x159c03d8447087a) (w 0x244c60f407b803a 0x1ec1858309183a 0x53641884da80f7 0x1a7430388ef0a25)))) (q (q (q (w 0x3f423b82c509b6 0x1cbc3ae874907d2 0x740898bdb0ea2 0xeaa0b2ca7300f6) (w 0xb940b241ad953a 0x7d6131875c82cb 0xeda10ecb6d1395 0x30ac52b421f80de)) (q (w 0x101404c8670845b 0x8fe0ab81be8133 0x6be4e281af12b9 0x9760bc853d0a5d) (w 0xbea11fc23f0275 0x17e408f8269056a 0x4ac098817102ee 0x19b432181c30382))) (q (q (w 0x98630d811e84bf 0x2952131c4971835 0x10c4214866d0de2 0x110a156c5e70576) (w 0x5e422f430b90c2 0xcee1668b6c866f 0xdae1a68347127d 0x16e21b6c3cd035d)) (q (w 0xfa41d0439b8b0a 0x29c42798c448743 0x1016189831707a6 0x107a219cc5714fd) (w 0x17b43ab446587d2 0x2f6c3ad44a78e96 0x14de0f887448a5f 0x1d122a1c4ef1655))))) (q (q (q (q (w 0x2e644e0457d8386 0xc644e289a48b33 0x27f230dc6011192 0x25742b1853f09f2) (w 0x292227ccc3b0ac2 0x66414e46719446 0x1c8c0624675833e 0x1a362408a5a818b)) (q (w 0x129c0758bdb10d9 0x129e499855c81d7 0x1d5234ac4291485 0x42c33b469d900e) (w 0x14641c589b28217 0xa940d285da8d43 0x116a152c54111b6 0x7b42aa46af910a))) (q (q (w 0x57e23b815e83db 0x110a359c68f082d 0xf442b045738ae6 0x1af64fb84308d6f) (w 0x1b160c48b1b197d 0x322a364c4f30ac5 0x1ae422d42898512 0x1794214897c8d97)) (q (w 0x113c41e46cd8a4e 0x17da371cc210da3 0x24dc18c45f78126 0x30f408c894b00a6) (w 0x4942d18bc08dcb 0x123c27889088dd3 0x43c36246eb907a 0x1bce1258c268d8b)))) (q (q (q (w 0x1f4a37ac68308ad 0x15842ae81d909ba 0x121e2438a088df7 0xec237ec30b0b99) (w 0x211422d46ff871a 0x17a446c876a8e03 0x1bd435147038ee2 0x199437087ea8d47)) (q (w 0xefc1de86788deb 0xc743548456877b 0x1bf615d86fc8e0f 0x1b6a282c5850a09) (w 0x1c4e1da83b7068e 0x11aa018c43b0061 0x110a38dc46717b2 0x1cc389472381d6))) (q (q (w 0x1c961e784ad079e 0x1dd2365c6cb0a21 0x12b2398c78104e6 0x15e43ad47338e26) (w 0x1a543a547378e96 0x1cdc3a3473981d6 0xf3c22789748e6f 0x1d0e22789128e7f)) (q (w 0x31c3ac47619842 0x1d3c07584570d1e 0x26945188acf0636 0x10fc1e787610e7e) (w 0x1dc6610895f072e 0xbec40482731689 0xb34218866d0c86 0x1d2c3ad872f0eaa)))))) (q (q (q (q (q (w 0x1dc4228875d01d6 0x18c59981d91076 0x1cfc1e783b50e4a 0x1dce21f8aa08ee3) (w 0x1d1410082e50e09 0x115c34780c717a2 0xf3c1d8831b0e9e 0x257c06483970ee6)) (q (w 0x30f4100843f08a2 0x1cfc3b08b330ee2 0x31e41d83cf0e4a 0x3260d885d312ad) (w 0x174e09085411101 0x6fa382c20f08bd 0x179422b472583c6 0x18163028ac88ee3))) (q (q (w 0x1dce564885314e9 0x164230dc5350c35 0xaec37e85c90812 0x146a2c8c4290de2) (w 0x33a228dc5db034a 0x2aa446f4785897a 0x1e1e1e488c9090a 0x234047804300c1)) (q (w 0x1861b78c408087 0x23661d81671045 0x12b2047c36f0f89 0x2aba0b3c497021e) (w 0x249a224c449089e 0x26ca3cbc5c10b42 0x14cc61d83d70d6e 0x1e8648c8c3e8f3b)))) (q (q (q (w 0x1d6439186d314a5 0x1d5c23187088f47 0x167e0f1859e8f6f 0x154a3dec9df12c9) (w 0x1efe3ab875d118e 0x1d5a3e0cb0515f1 0x2e8439e41d183a2 0x1f1e07584568f87)) (q (w 0x165c601844b0519 0xa36090812517ce 0xea2225cc11035d 0xd0c04145978782) (w 0xa161428c848107 0x300c4ae84151265 0x1f5605b840c8fa7 0x1f5e1dc838b076d))) (q (q (w 0x11b23efc5951611 0x1ad441e47e3921a 0x1f961e68cc5095a 0x24223f3c4891555) (w 0x13c65d47eb98ae 0x15fa027ccc5082a 0x21c220ac59b07e6 0x78c64c421f843e)) (q (w 0x1fbe1cf874a8fdb 0x15ea3f8c31714e1 0x59407547f38b2a 0x61e0c38b3682cb) (w 0x2b7a3fac3171369 0x179c53a47f78912 0x200e2f68b6c8fff 0x332a03dc07b01d5))))) (q (q (q (q (w 0x17b419d48098bc6 0xe6e2f1839a8677 0x2f92063c115018d 0xaf404f48158cfa) (w 0x1dce2f38772813f 0x87a224c4510891 0x17a400a421f8006 0x8762f6821c802b)) (q (w 0x1bea0ccc19904b9 0x414015425d8bd6 0xbcc07582fe8057 0x17a62f48640820b) (w 0x16aa04fc26b013d 0x178c282426b824a 0x16ae2f386fc8a0b 0x2272018c43d0061))) (q (q (w 0xa365eb895d051a 0x178e09984df117d 0x17ae2ec83971779 0x1fa22f6c8e10e8d) (w 0x2b941da46418a7e 0x2b4c4a946fb8f8a 0x331452483d30816 0x1fa616c8afa8dfb)) (q (w 0x1d5c3a98a9d0f99 0x1e9240cc74f0eb6 0x1e7c38a87a91986 0x1e7e54e83ee8e2b) (w 0x49a3d4c0c113b5 0x32342ae481d91fe 0x148429a86a10ac2 0x209613c842a8d43)))) (q (q (q (w 0x8961fd82250b01 0x95c12a8233012d 0x8ce48088f0812f 0x1d8a2c0c5ed0eb5) (w 0x28a43ad47318e62 0x3f430447638ea6 0x1a863508a06905b 0x6c661181b11345)) (q (w 0xe9a417c2730ffd 0x5fc3ab46bb8d76 0x2ab241ac74b02ff 0x2464581483f86e2) (w 0xf8c20e44138826 0x211e38c85de9083 0xa6401f81950c3d 0xa0c3ad41958536))) (q (q (w 0xae4198461f8e42 0x30c56848498e5e 0xdd2061c3251192 0x1432426c2cf05ae) (w 0x1f438348519776 0x1cfc0b147078e9e 0x214e4ef89208e7f 0xd4a42ac0a1045d)) (q (w 0x8b4122811b017a 0x1cc41483cd039e 0x177a05ec74516b2 0xe7c05e81cf82fe) (w 0x1cc075874b059a 0x20f43ae87451052 0x71a039cb1b0e5e 0x1cfc1ba40bd803a))))))) (q (q (q (q (q (q (w 0x1744308722845b 0x20f43ae84730eae 0xd4e3a58b1b0e5e 0x199239fc4ef0825) (w 0x11441ba821d0852 0xb9c3a582cd01d6 0x1d5c3ae8b1b0e5e 0x151210ec83d0e7e)) (q (w 0xb9c42bc74b059a 0x1d6c3ae872f10b3 0x20cc59f82aa90b7 0x1d4417787450e46) (w 0x1d6455b875d0e5e 0x20f458d821d10b6 0x87617384731226 0x14940ec8c05073d))) (q (q (w 0x19942e682fb05fa 0x3ac391842910c2 0x172c2c18c0290b7 0x216c43082670b02) (w 0x179c16683530e46 0x20f43ae847305e6 0x2adc10e8b1b0e5e 0x179e0af874885e7)) (q (w 0x244c3a880bd05ca 0x2c6c397883d0eba 0x216e179874b0ace 0x1bc4432cb1501a1) (w 0x1d5c46385e50852 0x94179874b10b6 0x1cbc41e875d08e6 0x17400f40259636)))) (q (q (q (w 0x1bc4303886908c2 0x1d5421484310886 0x1cbc489875108e6 0x179401287591636) (w 0x7e41e875d0eae 0x3f426d883111dd 0x11441ba405d858a 0xf5610783d485e7)) (q (w 0x1d24418c2e510ad 0xb345b0485787aa 0x11cc418875a90b7 0x110c43484610e92) (w 0x1d4421486f10eb2 0x179421886071226 0x9441e875d0eae 0xb2418cb1b0e5e))) (q (q (w 0x1d64221886908c2 0x244c3a884290de2 0x1d742f284310c0e 0x2c6c3978025107a) (w 0x78c12582fa805b 0x15d4172874b19b6 0x147c257874502de 0x100c1ab848b0c52)) (q (w 0x1b4c32186650e8e 0x110c43484610e92 0x10c430389130ea2 0x14943ac8b1b0e5e) (w 0x10a4378802d0b9a 0x179410e8025003e 0x11cc41e875d0eae 0x7c1f48a72803f))))) (q (q (q (q (w 0x1d6448987511062 0x15143ac401f804a 0x9439f875b08e6 0xb641e875d003e) (w 0xb222ec3e908b9 0x1d6c1ea874910b6 0x943ac801f0e7e 0x244c3a8821d0e8e)) (q (w 0x2c6c397883d0eba 0x11cc42b8746803f 0x1cbc3ae89130ea2 0x1d6441e875b1636) (w 0x1d74239875b10b2 0x1d6458d872f107a 0xb618585ca804b 0x1d3c3768aa10e99))) (q (q (w 0x1d4421e89190db6 0x1d6400f87531226 0xb9c10ec0eb004a 0xfa402e80d08917) (w 0x1d44239843d0e9e 0x1cbc41e875d1226 0x1d1c01287591636 0x276a012c21d0916)) (q (w 0x2a4c22d405d8976 0x146426e8a9d095e 0xe3402e87f1134e 0x1d4c4898317072e) (w 0x942b3883d017a 0x259400f843d0e9e 0x160c024802c80bb 0x1cbc3ae847300ba)))) (q (q (q (w 0x159c41e80bd1636 0x2e2c58a402d804a 0xbb43a482c5105a 0x1d5403483570e8a) (w 0x1a8c5d483a50e12 0x17639783bb07be 0x149410ec0490b99 0x2a7402e872f123a)) (q (w 0x10a4378845b0d02 0xb43a680c10e9e 0x1d4c0128567017a 0x1d4441e875d003e) (w 0x1762398b1b1226 0xf344dd8c291239 0x176016801f00ba 0x1cbc3ae84730439))) (q (q (w 0x942b380bd1636 0x7c016891d0a4a 0x2f418584a9107a 0x174012883d0ace) (w 0x160c02485ca805b 0x1bc458d872f08e6 0x1d743ab85e50852 0xeda024c02d107a)) (q (w 0x132418d813300e6 0x137c25787471336 0x1d6c038874905d6 0x1d44060843d02be) (w 0x1d4c58d872f1226 0x179422d86ad003e 0xb441e875d0eae 0x12bc011405d804a)))))) (q (q (q (q (q (w 0x8e3e684cd0eb6 0x8c1908423012d 0x8843a3818b0266 0x100407e80db0e92) (w 0x269c4ca83570806 0x1cbc489875108e6 0x1dc434d85671636 0x10c432a801f0ea6)) (q (w 0x1d5c2f2845b0d5a 0x94016883d0eba 0x1c602e874f0092 0x1ce12481330045) (w 0x1d1c2f382910555 0x1cbc489875100e6 0x1ab400f87531636 0x1d743ab85e508b6))) (q (q (w 0x94024802d107a 0xdf4110831880e7 0x22ca04bc15f0e92 0x2c5433a84010082) (w 0xb1407e882d0662 0x4bc09b82ed0e92 0x1d1404b87470046 0x1d3c0388a9d00e6)) (q (w 0x244c3a8847300ba 0x1dc434d8b1b0e5e 0x10a4378801f0ea6 0x116c35684310c0e) (w 0x20f43ae87570bca 0x7e0248025005a 0x1d54463886506a5 0x2c6c3978473003e)))) (q (q (q (w 0x1d5c2f284290de2 0x2464016883d0eba 0x1a40f28602803f 0x124c24781a68047) (w 0x1265de87588083 0xe9a02ec2b90e5d 0x149c5d2407186b6 0x7ec017804280e7)) (q (w 0x10e2a08904805f 0x1b2204bc1790c11 0x23745c440bd83fa 0x36e369883311de) (w 0x4be29989b70865 0x1d2a0c5c1f11771 0x7b20d3c0eb039e 0xc9455341cf8782))) (q (q (w 0x1a7c34484da83db 0x1b8c38e41f187d2 0x42608381090e56 0x9bc58c8c350be9) (w 0x1ac0ea41fb84d2 0x2e45bc421d82ee 0xdfc1c3850a8443 0xc2e29d851a8557)) (q (w 0xcc65eb839512b9 0x30e21a9c3170c35 0x20e4060437d8932 0x14fc2ed8489071a) (w 0xe5e4c880c086ff 0xfdc0108a390295 0x49c2ce85d9072e 0x10c26c887f0396))))) (q (q (q (q (w 0x2b4c19584f11106 0x86208837f0632 0x52e3be84b10ef5 0x1ff20e5cbbf0ed9) (w 0xdac18c432b82f2 0x1a0c1d5437f9546 0x30ec0468202872f 0x14cc50f8a06811b)) (q (w 0xfde26f8c8e874b 0x2b0a1cccb1f0731 0x1abc2ab440389ba 0x10ce0ec86948847) (w 0x30c2245c8b90ec5 0x2ac43aa4499960a 0x1d3c264c7530ea2 0x39e073870889e3))) (q (q (w 0x17aa28dc38f0bb5 0xe344c7453b8b2a 0xd944bc438d9232 0x179e31387568b9b) (w 0x10722f5c4ef15b5 0x17ac3ab46098d1e 0xd8c1e1898e8c37 0x256c3aa462992ca)) (q (w 0x186c3328cab1116 0x3fc15982ff0c72 0x49c05787190362 0xbbc13287450436) (w 0x268425784f701d6 0x18a417580ed19be 0x46c081838d088e 0x17ac0b582e70dce)))) (q (q (q (w 0x18c5fb8451000a 0x263c1c88357111e 0x5245d78965160a 0x223c00d8adb0666) (w 0x78c211401b960a 0xeec17787450eae 0x2b6c26e82e701d6 0x2592057c5eb19be)) (q (w 0x6c25f80af159e 0x269a00dc3331342 0x76460e8693088e 0x19b415d853d0bce) (w 0x2c1a057c0eb0862 0xf3422689650db6 0x1b6c28d40ed9326 0xacc4c7844d12ca))) (q (q (w 0x1d7407685e7160a 0x337c00d82e7015e 0x2be3a482ef0e8a 0x2bc081849906e9) (w 0x2be21e845105ce 0xbac057801b19e5 0x3ac218401b887a 0x2a1c17140af85ce)) (q (w 0x15428f40ed8bb2 0x1f8c004405586e6 0x78c34a40ff9652 0x19e42c6842a8237) (w 0x10a433282fb13a6 0x10a4363855309ce 0xbec2a785c88293 0x86e1f1864c82d7))))))))) (q (q (q (q (q (q (q (q (w 0xa2a171cc150959 0x176454384bb1926 0x16542498c630246 0x1d5a145c965088e) (w 0x299a17fc75d09ea 0x2fec26a438d8662 0x12663eb83188723 0x21c2b081c90321)) (q (w 0xf1460483650a6a 0x6461978498810f 0x19a231c67f08c5 0x1b742c840298052) (w 0x135c55c856900cf 0x1ae429382bf0a1a 0x1b3421886070b0e 0x2ae403344998576))) (q (q (w 0x15a431b855280cf 0xafc28684d70932 0x181c2c386b9110a 0xaec36684090862) (w 0xafe29385ab070a 0xe1415f834302e9 0x192c2d6855304de 0x10c43368587110a)) (q (w 0x16ac15d86cd0812 0x252c4b241758a4e 0x6244898cbe857f 0xe166168c1e8687) (w 0x1a5224cc0611945 0x1e8213fc1dd04fe 0x275227acc21018e 0x1fea046c08d1676)))) (q (q (q (w 0x9e412a451b870e 0x164660b88de8ad3 0xf1a2cac11705c5 0x286c09345ab829e) (w 0x24841e18ace8bd7 0x18a618988868c37 0x165a31bc5c50ae1 0x37439a446388c6)) (q (w 0x82c1f385748c9b 0x1afc36085ef0c62 0x56c2a785311442 0xd0401e800f033a) (w 0x190c48f81c50bc2 0x1b4c22d86ad0862 0x12c436583830886 0x176c18285608417))) (q (q (w 0x1512182c9330a7e 0x161436643e7858a 0x30e18a80c28a63 0x17962f282c50a95) (w 0x14cc5208a2308a9 0x19fe29288f08ceb 0x151431f84590ae5 0x1d6222cc585041e)) (q (w 0x19fc2eb4689975e 0x154434c82b30d72 0x12860bc835b0942 0xa622a8c53b0eb1) (w 0x19fe1078b8d036e 0x15ca349cb690eb1 0x1a66107870513de 0xd63a980350e8d))))) (q (q (q (q (w 0x1d6c18885e30ea5 0x178e39087470eae 0x30c22ccc4810b31 0x295a248c4911266) (w 0x1f9437e433f867e 0x20f465f46af8902 0x34407546bf8312 0x3aa360c75502f2)) (q (w 0xb9407546dd9022 0x1bb628980ea8dcf 0x1bf63fe87cb191d 0x4cc41e834718f9) (w 0x1f21a3c6510252 0x3ac173833f12be 0x9042eb8559068e 0x144c40e81270926))) (q (q (w 0x76410286c1061a 0xd1e07581f703fa 0x144e03183b701a5 0x1566075823b1021) (w 0x12b238cc165038d 0x11342ad872b805a 0x156438c81c70b82 0x7f40fb8c77068e)) (q (w 0x15660fa834781d6 0x90411487df0621 0xd1c2ac82e51612 0x31da1a3c0eb05ce) (w 0x15842a0853f0fd6 0x15662cd83111266 0x176425d86eb0621 0x89c05485590af6)))) (q (q (q (w 0xb941a382e70452 0x33ac3d4422781d6 0x20f437583490976 0x144c01a4559891e) (w 0x20f4375807d0692 0x8bc42a80a9122e 0x46425485630ab2 0xc3c4a08245022e)) (q (w 0x8ec12088ff1782 0x1b041738227024a 0x3ac1728347040a 0x89e29d8964806b) (w 0xd45ed86e90452 0xd607582e505ce 0x8a2117c3131331 0x7418785670476))) (q (q (w 0xb9417381c702ca 0xd1c01a81f501d6 0x8ee0268732806b 0x2f242568493005d) (w 0x10f4145402f81d6 0x1e411d83790622 0xb6c3fa8127005e 0x29405481f505ba)) (q (w 0x23e41148005000e 0x3ac17382e5060e 0x1601a823d036a 0x660b680190671) (w 0x742b382e50451 0xd411e80eb05ce 0x11aa017c1c7000a 0x1b243a9416d8902)))))) (q (q (q (q (q (w 0x196442281a90ffa 0x1d4414c80fd0cba 0x1d1c3aa8749024e 0xb6c36e82b3040a) (w 0x5b4360800505ba 0x23e405280a9047a 0x3ac1738035059e 0x1b8c2894229805e)) (q (w 0x16cc26587210636 0x1b24128875304f2 0xb9c3a381a90376 0x1c43a6423b81d6) (w 0x1d4c05e83bb079a 0x20ac11d8b770266 0x197432d86810d5a 0x1d2409387510532))) (q (q (w 0x8143a387550a5e 0x1416d86dd0566 0x2a411e816d0d82 0xd416788f9014a) (w 0x8a401780eb05ce 0x71c3d08c1e800b 0xf3462a402f8e32 0x1c663f86ec806b)) (q (w 0x159c25f80770ea5 0x6d407582e7003a 0x5b61e683b4814b 0x3ac1738b5d0149) (w 0xc6c49887668453 0x13343b4835706b6 0x1dac0e583850a22 0x7407582e70eda)))) (q (q (q (w 0x149422384a68397 0x12c437e850d09ba 0x6fc31d88f3003a 0x1aac0e58755014a) (w 0x6fc31d863d11e6 0x159c25f80770452 0x1c640da82e7003a 0x1b04075802f03b2)) (q (w 0xc3440d402f838e 0x27042cc83290692 0x20f424784810fca 0x1d34017849301d6) (w 0x279a052c02f10ce 0xbc07587e5061a 0x10d418241bf8e9a 0x17620e5c0eb1242))) (q (q (w 0xd440e58ba7060e 0x6fc3a687e512fe 0x3ac0178bdb014a 0x6fe35d850e814b) (w 0x12c40e288c10a19 0x26e462341cb8266 0x91a114c0eb15fa 0x15fc1ff809d0612)) (q (w 0x1fa44a0848f0182 0x3ac00281270b3a 0x2941ce82290a82 0x1f407c423b805e) (w 0x257c04e824704ce 0x15fc1f183ff0dd6 0x250424780c10e9e 0x14173859d0fd2))))) (q (q (q (q (w 0xbc052839d01d6 0x150429f823b024e 0xba002c02f0452 0x16941a5409d95c2) (w 0x3e6017853f0bb2 0xbc07e84a10ea9 0x9e457a40fd814a 0x1e9c3d587a50e52)) (q (w 0x2f6c17380fd0ed2 0x34429280eb005e 0x125c2e786eb12be 0x3ac07c84730902) (w 0x1d6404e802f0a7e 0x23c43a8409d800a 0x70431d88f30eaa 0x2941ce86c101a6))) (q (q (w 0x27410081d90a4a 0x169434640d181d6 0x2dea07cc9411242 0x1de4387835b00d2) (w 0x49c07c80d10efa 0x2740ec820105ca 0x3ac29285410a7e 0x2941ce802f0d82)) (q (w 0xf645ea4005800a 0x20f204ec005005e 0x3462ed855d06a2 0x34207cc34f0ea1) (w 0x19ec0178005013a 0x1592002c0eb005e 0x32441e893309fa 0xbc00281fd091e)))) (q (q (q (w 0xeb4013409d81d6 0x257c21a874f00fa 0xe7407582e7017a 0x1d541d681be804f) (w 0x12b2013c0270776 0x3ac03481a912c6 0x324013834a8193 0x140fe80a50d82)) (q (w 0x17542928a0301d6 0xa72013c02f013a 0x18ec419874919ae 0x34403881c481a3) (w 0x3244ac82b30d82 0xb3c16e80270ba2 0xbc04e800501d6 0xc1c3574027814a))) (q (q (w 0x9e01780eb004e 0x6fc20789530759 0x149429f83bb0bb2 0x256436486eb1212) (w 0x7f43aa839d09e6 0x2243ac407181d6 0x72c18a87510113 0x1d2429287eb11e2)) (q (w 0xe741728c47045e 0x71431d88f30eaa 0x29403887530266 0x7f40138747005e) (w 0x1b0407582e7000a 0x1fac24780c880e3 0x7f4052822f00e2 0xbc002802701d6))))))) (q (q (q (q (q (q (w 0x12bc2b68b52800b 0x6426c402787c6 0x7140e0812903b2 0x34c3e081f48033) (w 0x13540948650805f 0x1b544a5875314f2 0x1f43a48965041e 0x160c228843d0b7a)) (q (w 0x2bdc2ed85d90a4a 0xb941138759097e 0x1436080eb05ce 0xf6c15f40718eaa) (w 0x1d1a04ec11915f2 0x1c607582e700e2 0x140406a88430759 0x1d24017874d0cb2))) (q (q (w 0x2be41dd875514f2 0xacc00286c10f82 0x2960758071059e 0x294075830700e1) (w 0x1c404e80ea80e3 0x140fa80050622 0x4ac13a8254800b 0x29616e826280e3)) (q (w 0x16f40b780d10031 0x147c09384bd148a 0xc0c28c89a30baa 0x14e415982db05b2) (w 0xc6421e84110ebe 0x61401784a5126e 0x2740528af90f82 0x3ac172800503ea)))) (q (q (q (w 0x127429a89828033 0x2f6c1728933008e 0x2f1439f84bd088e 0x1ec60f84910ace) (w 0x6d400c8bdb003a 0x26a00cc0eb000a 0x4c42fc80ab07d6 0x189408f86d7192a)) (q (w 0x1c200ec0050a0e 0x7600e812b0f92 0x34c2268c070631 0x16bc0b78177003a) (w 0x1d6410785c30982 0x3ac1738005054e 0x196c44b8624803b 0x74328829f0256))) (q (q (w 0x16bc28382c1057a 0x83c0f285c30982 0xb9c00282a70eb2 0x11341a2401d81d6) (w 0x4c430980f508e6 0x23bc323865f0256 0x1d64107874f003a 0x3ac1738005054e)) (q (w 0x1d445238924803b 0x464397801d01ba 0xc1c39081650226 0x1f42238005054e) (w 0x1d2407582e70032 0x3ac0b2875712c6 0x3ac172843d0032 0x7600c816503ea))))) (q (q (q (q (w 0x2c1455985cd12c9 0x1b9c0da8227097a 0x5940fa8005060e 0xbe00e80eb0032) (w 0x1e7a023cc7f1929 0x1d3c1f480470d22 0x1c543ca407181a6 0x10f402380710d0a)) (q (w 0x7d418382270eb2 0xbc0698165003a 0xbe07580190232 0x12f4017867d1249) (w 0x7d41838447044e 0x5940758005003a 0x3ac17387470032 0x286a00ec1c70033))) (q (q (w 0xbe00e80050646 0xc42023c2e51305 0xc42017c019005e 0xb6c2d540718032) (w 0x3ac038812703ee 0x640e3802f000a 0x1ee23980da805f 0xbc00e8c9f00e1)) (q (w 0x1e1204dc0eb000a 0x10142d5812f059e 0x7404d807103fa 0x6d40758019005e) (w 0x20f43384019800a 0x6408b85330312 0x16002831101d6 0x71a00ec117197d)))) (q (q (q (w 0x1600c8451000a 0x1d3a00cc8270eb1 0x1ba2017c43d0d3e 0x14414407197b6) (w 0xf04011400581d6 0x1d2c0bf87388047 0x1662055c5810137 0xbe433740c98926)) (q (w 0x3082068c3bf0aae 0x113c3f780db803e 0x34207ac37501d7 0x1421486c709ce) (w 0xa045078bf081a3 0x3f600282fb04fa 0x1d2206dc18901b5 0x5963a5875d0c96))) (q (q (w 0x108a0bfc0050399 0x9a40ca41bf800a 0x2f720e3c159041e 0x12e43ac41cb8b06) (w 0x7d64058758839b 0xc02113c567097d 0x1417d4229800a 0x8ae2b3822a8477)) (q (w 0x16e211ec59b0eb1 0x142dd4241800a 0x91e00285b4848b 0x1d6213ac0050b6d) (w 0xff43ac429f87e6 0xb061fd8758854f 0x154a167c0050aa9 0x142e442dd800a)))))) (q (q (q (q (q (w 0xc0600285ca85f7 0xbf2111c2230eb1 0x142ab42fd800a 0xc162b388fa8607) (w 0x2392184c5670979 0x14212430f8ace 0xc5600284268623 0x1d62191c9ad0eb1)) (q (w 0x1fd43ac4329936e 0xd1651987588673 0x10aa1a3c0050851 0x142184349800a) (w 0xd6e0028440869f 0x115a1bcc0050885 0x1422d439d800a 0xf6e002845e877f))) (q (q (w 0x11f21f9c00508c1 0x2a343ac43fb800a 0xffe2b38a4487fb 0x291a211c9db0eb1) (w 0x159c55744258ace 0x10a65718758884f 0x18e213dc00504f5 0x2dbc3ac442b800a)) (q (w 0x5a600281688863 0x13fa220c8630eb1 0x29443ac4443800a 0x116e2b389d488af) (w 0x22fa22fca350eb1 0x159c2d34461800a 0x1286576875888fb 0x1d62252c0050a95)))) (q (q (q (w 0x1b3c3ac44a79286 0x12e62b38c188953 0x16a2040c0050101 0x142ef44bd800a) (w 0x132e2b38aa4897f 0x33a26cc0050bc1 0x142ff40cf800a 0x13fe0028c6a89fb)) (q (w 0x18fa251c0050945 0x143354501800a 0x144e2b38c688a1b 0x1d6228ccccf0eb1) (w 0x14337453b9356 0x154e0028b148a97 0x19da2aac5671029 0x2fc3ac4557800a))) (q (q (w 0x15662b38ce8817f 0x1d622adc5670fed 0x3043ac40a7814e 0x75600281d48183) (w 0x1d62029c0530eb1 0x140af456399a2 0x159c135415f8eb2 0xe8600283a084d7)) (q (w 0x97a2b6c0050d29 0x1fcc3ac425f800a 0x15fe54a87588af7 0x1d62085c0050215) (w 0x1438045998dca 0x167600287048b37 0x1c322d2c0050ddd 0xa243ac45a7800a))))) (q (q (q (q (w 0x16a600286ca8513 0x1d622d9c0050d45 0xa343ac4285850a 0x16d600287b6851b) (w 0x1f9a2dbc0050f7d 0x159c02745b98ace 0x11262b38448809f 0x15ca2ddc5670f45)) (q (w 0x10543ac4573800a 0xa3e2b3828e882b 0x1d620d8c1b10eb1 0x1fa43ac412f825e) (w 0x172600288468b83 0x1c1a2e5c0050d79 0x140e745cd800a 0xcde0028336839f))) (q (q (w 0x20922e7c0050ec5 0x1422e45d1800a 0x962b3802488bb 0x872112c2250eb1) (w 0x843ac421d800a 0x10ce00284328043 0x9fa1bec37d0eb1 0x1404b427f800a)) (q (w 0xe661cc8758812f 0x5d208dc0050235 0x159c0464175800a 0x122e002848a811b) (w 0x5220b5c00502d5 0x1343ac4149800a 0x19e0028066809b 0x28a145c28b0eb1)))) (q (q (q (w 0x1423140a3800a 0x82e002820a88c7 0x11622b3c00517e1 0x1434c4459800a) (w 0x177e57e8758800b 0x172a2bec70b0af9 0x20414e45e184e2 0x20606e8477058a)) (q (w 0x2b220a6c14d0dbd 0xfd214ec665109e 0xfd62ed85d90a7e 0x14fe1df84b117f1) (w 0x1dea2ffc8cd05f5 0x16fa309c77d02d2 0x18e63a9875510f6 0xb7231dc4df123d))) (q (q (w 0x1322041c2cf0106 0x323c3b244c9841e 0x18fe36c84068c7b 0x18f63c5863d0f19) (w 0xd22323c20f066d 0xffa328c6490b06 0x1f232cc4670816 0x1a2c1ad465b88a2)) (q (w 0x764403465d8d3e 0x19ae10286488cbf 0xd564f1811306a9 0x199e333886105f5) (w 0x2c6a154cb050551 0x44c052466f889e 0x59c1ca85da814b 0x9cc3ad42d785ae)))))))) (q (q (q (q (q (q (q (w 0x120419685da8ce3 0x33c3a546778a82 0x1d1403484fc8cfb 0x2a0a342c1d903de) (w 0xcb422d43dd87ba 0x1e440848740865b 0x49416a847c8213 0x15040fb8c468d1b)) (q (w 0x125c1a4810883ef 0x176c2eb858303ee 0xb6c07a46918a82 0x1604348c69105c2) (w 0x1afa34ac24903ee 0x1a4416d88c30206 0x219c57c46918d2a 0x1a463488103183e))) (q (q (w 0xb842a084970bb5 0x2f5c0f78aea85c3 0xcac3c546958242 0x15e43a546998af2) (w 0x13744a6874e8d47 0x1adc1ee879b0182 0xb6c0fb43dd83f2 0x1ac4379840683ef)) (q (w 0x9bc31085fd0db2 0xacc62342db84d2 0x153416d84330b96 0x1a442a081930b86) (w 0x101e1ad88970d56 0x104a152c2a515a5 0x15043cc85bd0c02 0x2f9c34287168867)))) (q (q (q (w 0x16842198541188e 0x52c16a85db0bae 0x16bc2a084070962 0x7dc3a58309054a) (w 0xacc2e58774880f 0x150422d868d0e62 0x10cc20387528867 0x101e0fb86910492)) (q (w 0x1cec3c582b90a01 0x2e7416d443395e6 0x9cc06e816f11b6 0xae42d288ef0532) (w 0x1a440c985c30a9a 0x181c336820f0612 0xd6c44b86ab069e 0xb840fb84070866))) (q (q (w 0x3760fb874b0cee 0x1f0a22dc4b10e79 0x15042eb8583054a 0x9cc22d82da854b) (w 0xacc0d285cb11b6 0x10cc06e8735054a 0x83c1ad86ab112e 0x170c2a68309080e)) (q (w 0x7dc17086910326 0x19343c440dd8cee 0x89c1ec83c68327 0x150434a89c518ba) (w 0x37612480dd065a 0x174a0d2caf70361 0xa9606e81a50dd6 0x16c106806506c1))))) (q (q (q (q (w 0x100427e868502ee 0x1a643fe80f70536 0x1e440c9878b0e22 0x181c43487890e6a) (w 0xde425f86430c2a 0xb843488677069e 0x76423980dd034a 0xa940f7874503f2)) (q (w 0x10c41e405b83ee 0x1504194893300b6 0x24cc2b0404381ba 0xca402185db0356) (w 0x972021c0dd0a82 0x1cc43ba8b3b11ee 0x157202dc5410f02 0x1f3c07bc27509ba))) (q (q (w 0xb542eb858306b6 0x24cc348804300b6 0x3740d285410652 0x6942c081f70492) (w 0x10e12481f701ba 0x10c3c888e30b95 0x1a440fb80dd034a 0xf742ab871c8087)) (q (w 0xd6c35587910f62 0x19dc1ad87cf01ee 0x2d8c3a285830d22 0x1064499883d120a) (w 0xacc02485db0bae 0x7dc06e85410086 0x1240fb82490b02 0x150402182b301ba)))) (q (q (q (w 0x94c5e782508087 0x37624b837480b7 0xb943a480b703e1 0x1d4439789210e9e) (w 0x11cc24084930e42 0x3741738747092e 0x95a07bc6d101bb 0x28425341778262)) (q (w 0x2862188693014e 0x1082053c5830cd5 0x19541a7419384f2 0x6ae13982fc834b) (w 0x8ea0f7c3e90ae5 0x1e4a0f8c34f0cda 0xde20fbc547122a 0xba0fcc69710c2))) (q (q (w 0xba4023402f80fa 0xd6c345841c808f 0x2c43a7820d87c6 0x1fe459240b1885e) (w 0x1acc1ce40c38186 0x7dc2a387748477 0x1d2c2c0811a83ef 0xdc45c042538eae)) (q (w 0x34c53c8c96854b 0xda41ff42db8e8a 0x2b2c1da42e1862e 0x17bc15e8c24862f) (w 0x83c06c80d7097a 0x4c609581310c8e 0x2ed2194c0b70ad1 0x7e42e584bf0812)))))) (q (q (q (q (q (w 0x137463e41f98d9a 0x152c094831b098a 0x1c8413c83290faa 0xe74347834f0caa) (w 0x1d2c41a8104865b 0xcb6196874e86c3 0x15b21eec42d0679 0x2b3453343ff849e)) (q (w 0x76415985aa8803 0x101e13982290356 0xe660e68a630731 0x13dc21683670941) (w 0xb4c15081270032 0x65c58742d585aa 0x10660a1868886cf 0x32cc1b7836b10b9))) (q (q (w 0x31c45018a6686d7 0x10c648c8838885f 0xb5c25686c507c1 0x125c49b86e31076) (w 0xdd442980e685af 0x116e073874a8867 0x6740f181dd1441 0x41e08385a4833b)) (q (w 0x129e036806b0bdd 0xe9635083a51435 0x41417e8159042d 0x15a10bc66d0c0e) (w 0xa742d240298052 0xa76099832880af 0x43e087866f05c5 0xb8e49084930959)))) (q (q (q (w 0x14ec22084d10941 0x29c188426584ca 0xb6403840a78692 0xb662488c1e80e3) (w 0xdc41dc831b07dd 0x1a2c025874f07c6 0x110a1dcccb306b6 0x1c243a4872f03c2)) (q (w 0xfbe3a280f50e96 0x1d243ae81e103a5 0xa5c0e044918e12 0x1d41f744d1820a) (w 0x13de193821e87df 0x120c152806f07dd 0xbac173837108da 0x1c6c48c83b4854b))) (q (q (w 0xa94071804b0772 0xee61b8800705d6 0x2d5a1f7c37102d9 0x30e19780c30816) (w 0x1d2c38481e1192d 0x1d41a786430e8a 0xfbc60082e700c6 0x12c0b6440b85d6)) (q (w 0x18418480c3051e 0xee41b880070816 0x102e2f3874a8187 0x30c2f3453b85ce) (w 0xb9c0fb82ef0e8a 0x22a2a3c2e70e96 0x1fbc1ba83cf018e 0x12c02285470206))))) (q (q (q (q (w 0x14c43ad404585ce 0xdd43ae875508a2 0x22e17389390eae 0xb9c045806f0fdd) (w 0x102a045c0c30772 0x30c03a874503ee 0xb9c0fb80450116 0xed41dd85ac818f)) (q (w 0x2e4c31387930f1a 0x1e3a205c2e703ee 0xbbc3a2840b0b92 0x7dc04580c306e2) (w 0x114063893905ce 0xdc41e783b4808b 0x17c2022c0c7008a 0xec2045c3710006))) (q (q (w 0xdc441f8325069a 0x190c5c98c96818f 0x22c1a7806300de 0xb9c1848499018e) (w 0xa3a037c7450772 0x38c1dc8371000e 0x10c4236408b808a 0x38c177806f0116)) (q (w 0xbac0618371008a 0x12141928b5e808b 0x2f54159853a80df 0x25b43e286fb1192) (w 0x1bc23383ed028a 0x1d1402282e706e2 0x1964152804b01c6 0x1212037c3710772)))) (q (q (q (w 0xa94025806f0f8a 0x116177804506e2 0x1bec47581510bb5 0x1f1442e848507da) (w 0x14417480e305da 0xc1b88895008a 0x14043a3406f80ea 0x22e18d81290c26)) (q (w 0x30e3ba85010ec9 0x31e081822d0fdd 0x75c0ec84bf0185 0x2c8418480610116) (w 0xbb403781f701aa 0x11402882e9018e 0x38c03a8371112a 0x1bc489856280df))) (q (q (w 0x2e0403a83710f8a 0x69a037c07506e2 0xa7c18289d103ee 0x244c42583c308ce) (w 0x1f14003816d02c6 0xdc403a806f076a 0x38c17480c701d2 0x147c1ca837e800f)) (q (w 0xdc403a83b5000e 0xdc403a8b8100a2 0x1d7419d872e800f 0x20bc3dc406f8e96) (w 0x1eec3b6878d0efa 0x22e3a1859480eb 0x1c489883709ed 0x5161b8846c8187))))))) (q (q (q (q (w 0x113c22689310bc5 0x1d141b8874f07ba 0x5140618913000e 0xdc423880450006) (w 0x51448988371236 0x2a8c37d400386e2 0x12c02883710a3e 0x12c1f740c38006)) (q (w 0x2c20641458006 0x77c3a788b30642 0x1364050819b0d1e 0xf6c04b839d03aa) (w 0x1d5c0bc81330c8e 0x1d1c3aa87530e92 0xdc06181450976 0x3540038745008a))) (q (q (w 0xde201bc00301d2 0xf8c4de40c38da6 0x12bc37d80c30aea 0x83c3aa80610a3e) (w 0x35400387450c8e 0xdc4022874700a2 0xc07487490096 0x121437d85da808b)) (q (w 0xb14102875d082a 0x2b0404b83370566 0x1d143978749008a 0x3a407180d5000e) (w 0xc02580370f8a 0x3374004400386e2 0x32cc23540078006 0x78403481c0806f)))) (q (q (w 0x14d402a8086808b 0x15ac304404b878a 0x2dc2e88311073a 0x2584325405184f2) (w 0x19943ad861f0a96 0x6b43a64055868e 0x21e1ae817c80c3 0xfe14c803f0535)) (w 0xa62061cbff000d 0x20ac3038ac905ee 0x38e107835b069e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(1,14698537099),(2,66499000275189672045895722),(3,1058466873409659014),(10,544997684231667760),(11,37783101309046414865981457),(12,1139547609016713330),(13,136903090692231),(14,132505916678297),(15,1810632),(16,76473450461718548955234418),(17,34155954825249060334985233),(18,14832697459),(19,97863179329587),(20,3033010250484760710086934307056586841747759118),(21,5679282685920724468779951402958865),(22,16175046856),(23,103372345019469887810986075),(24,139103993290967),(25,79170139185167),(26,132505044123808),(27,990912328974418034),(31,1414163272303001611),(32,1139547610560651485),(33,139104395567159),(34,11142189240628413808657),(35,1062978719843885228),(36,1139547610761625714),(37,1085496716705767610),(38,1139539362612633714),(39,9335156004166716096627),(40,544998782669348889),(41,8634067138824910782578),(42,74962293083582830601576507),(43,284745856257174233466464870422),(45,767611684168065468537604784168),(46,85766269542459),(47,9187564043226314358990),(48,12323460982407812431886),(51,2535598340524442603861469882122289),(55,96723363592960381536296992),(56,1139547610627449013),(57,13577366650333239771216),(58,6490995069910369124448569723273248),(59,623997044324487282064853745838),(61,8458391237142673787398800298926106),(62,117659959230487),(64,940939013525403961419945697309),(65,7464223873909382567510261274902572),(67,13355924648407215857675),(68,8634062631926278717554),(69,120410416357529),(70,5132063720829809704225343093735539),(71,1058466322848489614),(75,481918149437284378),(76,28110587807869520008265734),(77,1080969473349320736),(78,139104932602001),(79,126034796605192810220724249),(80,8338914727845095194738),(81,888878731603387024313852297264),(82,16980123805),(83,7748177509188844838934),(85,9150666030035837780000),(86,8671010166567827783815),(87,3539127),(88,1728663),(94,1085494517749522601),(95,1139528917520367730),(96,995415378846400626),(97,1058466873409667279),(98,1116998272919207993),(99,932350687727288353),(100,9335106470618263584975),(103,1116992767508578336),(104,4464621016031213133857),(105,113259361722383),(109,1253521),(110,1139532211961094177),(113,34759015656392788417978390),(115,83572547919905),(117,105563586502689),(118,76473561092630749182853276),(122,12886179873),(123,139103052914721),(124,104580717454789898616406075),(125,896306371543924372040243961903),(126,517290348698313165347014244998052143661104),(127,8117553791813754781834),(128,1085494517279613073),(130,1441187618913386528),(131,11806208973589243469849),(132,9335169499568207233057),(133,292764765258981393),(135,13892821145),(141,508942495779250208),(143,222104838832168),(145,139104597401805),(151,9335137998013537263730),(152,34760565182894980355907613),(154,31131758528153741401669642),(157,6125540256393235927987932551790632),(158,1121523314097250473),(159,11437819058456290058278),(160,1040455771018895529),(163,1121528813803233487),(164,2535600816102105108162437013962792),(165,8634112156672665083962),(166,37782326473739374294351901),(167,1139543212648112304),(175,563012631691485213),(178,11807051219845809373232),(179,139102180843673),(180,517972787932479526),(181,7708107968795989421022639869624376),(182,132505044336782),(186,2535598340221989594370845293576240),(187,11437229051170372370439),(191,11806425149670160793647),(192,777516413555760094553181634604),(194,1080981022584717456),(195,1085496717980688557),(196,1646745),(197,9335137998015349252265),(199,1058470170803527819),(200,8523364152535823220878),(201,563016481592762393),(202,6368939076971017257972522568499240),(204,60486364449180741304786930597185806368),(206,37480722140570882396266543),(208,128452353101016640017219596),(210,311),(211,1080969473349353504),(212,132505177284623),(213,11806461178467179749408),(215,1121528813870252205),(216,1139547609687761010),(217,15772475506),(223,62129386946608),(227,52174531574125303540517569615538561070),(228,71335294263840300300902575),(229,1139543212648005749),(230,129208120270962),(231,13577312604387052888081),(232,131954280636463),(233,562985691509030944),(234,463901001343385614),(246,8670938105125499658439),(247,522480784801194034),(248,35738154893360),(250,842271545871089778),(251,1135012671697158205),(252,309521281802300121991927529504),(253,960732746783178471124440047654),(255,1085494517682217105),(261,2515303550009019421672902249234470),(262,14160683030),(266,1378133375638200343),(267,8782565628357388804040473824280608),(268,108202661326189092844003375),(269,13651540942794041221170),(270,3800385095994014294027),(271,936862535235518603),(272,11437373171306787553299),(273,100617327632498),(274,1017931725836279922),(275,15705333875),(276,1441187618644951072),(277,819754100241612915),(279,139104395829436),(281,7342858740676651187795383269417007),(284,9187564045424129376432),(285,47834259308566),(286,139104664330354),(287,6125540257300004097690147737665578),(288,206716307144760),(289,76171514199765411257778348),(290,206716307046456),(291,206716307144808),(294,1085496717980950733),(297,9150666030035836985376),(302,596758433233301089616807788576),(303,1072075721242671580855396352014),(304,158882920235048),(305,139100838690973),(306,626472924365939348094363811954),(309,75264524642086874934255731),(314,1693419988130267192),(315,11437526291494759424041),(317,11806208973589042167833),(319,292759817054060569),(322,9187564043223428407410),(323,1121530463137489065),(324,1121523863517569138),(325,9335174017465378676850),(326,41875732783973988881666786822137716850),(334,93696215596118192817561625),(339,120410684416114),(340,136903090774173),(341,1630361895557537869),(342,37783396483980339681173563),(351,136903963189393),(352,118211661160562),(359,1657386792527724592),(362,76473745609623726764548210),(363,1139513520800637081),(364,136905372205213),(365,91282754872015458261123216),(366,1657386792527921200),(368,8670960626972396986483),(369,139102651023520),(377,136902083837985),(381,1711436585663037500),(382,1441187618913452064),(383,1135039054674198608),(384,1711436585662906428),(385,1657386792259289136),(388,15436898419),(389,1139539913509404845),(391,136355884990579),(392,30790016974870),(394,544983387359035417),(395,76171219020335036124225678),(401,1121511768218574962),(404,11437526309087280939033),(405,91277847448039477437923375),(406,117657945710647),(408,1121528813870227632),(412,1139542662825287794),(414,126458200121478),(415,139104395911328),(417,132505849299097),(418,1139534964968824946),(419,413),(420,8121122872),(421,132505379897520),(423,432),(425,9187564045424532250829),(426,118211393101981),(429,420),(432,11806997176647462387744),(435,32038784983802034270830602),(437,9335110967620418527346),(438,1121528813870244013),(442,105563586494497),(444,416),(446,1139527816330846322),(447,129207314800844),(448,1630361895557636173),(450,136905372688544),(452,198465338834984),(454,1121528813870309552),(456,8560329705972183736494),(457,15533194368767754649647),(459,1932087675817869326),(460,1085496718316396658),(461,1693422187489157176),(462,428),(463,85771571175457),(464,517964540790104090),(466,9335137998015014060238),(467,1504246261309063182),(468,1504246261309030414),(469,1504245711217672206),(470,128657490829387),(478,1837530776011939919),(479,424),(483,1139543212648104124),(490,37783396492986988307603485),(494,126457998794886),(499,4612231017210392829981),(504,136901614297260),(505,940939013525403965817992208413),(506,9335137989766931775669),(507,886401642377635721902182293551),(509,4612172457219889520669),(510,1139547609620996210),(511,2398324453952643661847),(512,1121528813870309583),(513,1612416773058781282),(514,9335169526511544410281),(515,792358098593123057195991621664),(520,16980254908),(521,132506722214088),(523,1540278906820018198),(524,8671010155020405497970),(525,14832853207),(526,188022327492630),(527,1558295504352788506),(528,68727597850680),(529,9003029041347177382002),(530,1058466323318284403),(531,9335169523211465982067),(532,15168348274),(533,19647258394225192691040270),(535,9335174030110165229682),(537,968379483202002977),(540,14430076952),(544,1139547610090455154),(545,292766414593589277),(548,139103992750195),(549,136905372786861),(555,1099002568590942322),(556,37783396492986988374745143),(557,105563317993505),(558,36574286205931623916429337),(559,1139534962686836850),(560,4464580488031405129753),(561,34155991682703462462791694),(562,12765664862997775466522),(567,990912328102002771),(574,9335169523759611019379),(578,139103053766856),(579,8670956116774760177821),(581,113648325319807451179917368),(582,1139540462795194525),(584,9297996761849504587808),(586,16711917725),(588,8670987648569691291822),(589,139103053611165),(591,124829265653053476420935767),(592,1139547610493157490),(593,34760565381070958293868591),(594,32989308665882),(595,1751943688910684175),(596,1139534963089514610),(602,224308023312483),(604,9335169514411882913907),(606,481918149437308975),(607,35738154827808),(612,916146359718112981084990300215),(613,986405980031524979),(616,6491118808599484406086204083363854),(619,562985691509047338),(620,26391433527334),(621,12765561280206010277917),(626,13208413748962376736809),(629,139104597016733),(632,111834272426527470155358258),(634,132505043935377),(636,626472924402985975673557475504),(638,463901001410535438),(639,23878683284360327426474001),(640,517946946456313882),(641,136355080093864),(642,563016481593196636),(646,508963937799495697),(649,626472622171535567917967384691),(652,129207314866290),(653,37480722275687667310362664),(654,1058470171474796714),(656,129207784546474),(663,16980516984),(667,132503030800430),(670,11806479192865622065184),(671,517973337956999210),(673,136905372819687),(674,563016481593065532),(677,8121024568),(680,1139547608681250930),(681,14020088505352482938909),(682,8670987648570161209459),(683,292764765259038737),(684,626472622171607639805522198643),(685,9335169526510470668403),(687,96718529974000387191210001),(689,990912328974811250),(691,7708226811039945284971416212938800),(694,35737886392352),(697,63779392602162),(699,1121523315976298665),(700,544971292731113504),(701,1139547610090717298),(702,91280983714334314741415950),(703,76473745654662473360932978),(704,136352328237113),(707,28455182449),(709,13651153627726985224245),(712,76473561187229983072297136),(713,162181455118376),(714,120960172171417),(715,12322933991431280402446),(716,8634067138823568105586),(717,303),(718,517946396431958042),(719,111225787599529898595065903),(722,11806208973589243494429),(723,792356585258722879859044245536),(724,58830449360938),(725,1139543212648005808),(726,563012083009585200),(729,3948067152569081397327),(730,13577884581332616077360),(731,13577938677313427013680),(732,9335038907277064642675),(733,8634112159971267207218),(735,13355929156955920621615),(736,1139531664957284466),(739,4612194960923368480800),(741,35738154893344),(742,963870386016804943),(743,13873068562588793446456),(744,66528238559257),(751,1139540460714762354),(752,292766964819165209),(754,4612194957624229470234),(756,66528037625912),(757,9335137998014611030184),(758,105565331071033),(759,213856219643910),(761,216055242899462),(762,213308745809960),(763,34456525915544702910005271),(764,222652312666118),(765,195164521971718),(766,224853617901608),(767,1418702609883955260),(769,255041945181199821217651351566),(770,12654984380961251581974),(771,3547451),(773,3514641),(774,216057524879400),(775,3514649),(781,129207046365382),(782,3350817),(783,136349642924089),(784,220455571390504),(785,4464621008333423632416),(786,61479310120983581885907971940762877992),(787,508942496047685664),(788,9335169526511208890573),(789,164380478373928),(792,218258695880776),(793,8560329705972183711912),(795,111830250518345513156714546),(796,109416420787241579843117103),(797,108203325485551235583762470),(798,7261682063566002567025611843829807),(799,990463861641951598581708652594),(800,626470505333803039618333343776),(801,3547439),(802,3186995),(803,4243233054552609906714),(804,134154512908402),(805,11806479192865622130736),(808,945853786403782712),(810,3547447),(811,3383611),(812,990912328907702387),(813,136903560445975),(814,63228026216470),(815,11142630616482445647886),(816,13208332681418425950255),(817,129207314817231),(819,1445724207648178236),(822,3547457),(824,136343804387383),(825,2332704912893443004169322554933273),(826,9335169526511544483992),(828,224306009833544),(829,139101174472872),(830,1116998272918454304),(831,6369444173129812637842476311650351),(832,3481935),(833,3514703),(835,14020088512500852293692),(839,3514711),(841,1017933926738837618),(843,14020088508102268911676),(845,3514715),(846,11142887295272188502030),(847,1540294300586926102),(849,864757652599996448),(850,8195009592078595304595239553302568),(852,235851083202582),(853,3449191),(854,3481959),(855,139104395944096),(858,1139543211507310793),(859,1085497266461343889),(860,3481963),(866,16174522521),(870,563013732679901244),(873,3416435),(877,14832722120),(881,16979796113),(884,9335174029561348718773),(890,124528251687765580307496985),(895,995409880751382726),(897,113648177664763679797084214),(905,121509995208846),(913,3408064),(914,11142342363015744405542),(917,132505111429280),(921,114363102134414),(923,1116998272918356000),(944,14698094737),(952,28723617905),(953,309519768837001462063827255318),(963,9335137998014544224463),(971,9335174025161289031864),(974,76473450479738995181224081),(975,1540357530223042642),(990,16711393425),(992,139104932716704),(994,113813011112078),(995,3506368),(999,3449209),(1000,3088705),(1001,1121528813870055600),(1002,1540278906014588953),(1003,113813212414094),(1004,8486488679886492393677),(1005,3383599),(1006,1693419988130340967),(1008,3088695),(1010,139104395845792),(1014,72544183090809514660061227),(1015,105563586428961),(1022,11142297321521979711530),(1023,11806479192865622130720),(1024,11806425149669892284448),(1025,11806425149670160719904),(1026,96718677547955175890878481),(1028,14020088512500382474269),(1030,113812742217870),(1031,11437526296992653131814),(1033,13577348635934796931113),(1035,120410953343179),(1036,108208011521560239842902054),(1039,96718234826095207838384153),(1040,2629947),(1041,1139543212648366288),(1044,1581102),(1045,3449143),(1047,96718677800160054364004384),(1049,3416379),(1050,131954281414705),(1051,121510733422799),(1052,1040449725382910154),(1053,139102113759385),(1054,16980353224),(1056,188030649032726),(1058,3481903),(1060,11585257889863609835570),(1061,14228791503),(1062,1139514622124163105),(1063,3383607),(1064,60150102410084754279964678472482504744),(1065,14429692049),(1071,1612415117013073958),(1072,3416445),(1076,3416411),(1080,7674777888649368436870),(1081,36574175471409690399072288),(1085,128650578813027),(1090,3481969),(1092,1139539913106604205),(1096,94905289007684416478355482),(1099,3449203),(1103,9298244509318174482601),(1107,986406530055766216),(1111,98967926169768),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,138555109056627),(1118,11142315338119445266446),(1122,118211594018951),(1123,131957099831405),(1124,132505379938511),(1127,129207784136843),(1129,8671005666816961405067),(1133,1139543212648317098),(1134,139102985822269),(1139,139102986403957),(1141,139104060407989),(1143,11585073225236054728730),(1145,3416427),(1150,1085481323139809415),(1151,139102986346675),(1155,11437765008663691845682),(1159,83568722632727),(1161,14832853192),(1164,1810641),(1166,9150670557827942711496),(1168,1761484),(1173,8634112159971199967296),(1175,1914056233065988110),(1178,614088989689740372977409851544),(1179,14765596832),(1181,124259109585010),(1183,1058466322915647686),(1189,120960037953681),(1190,108202698242195238399959087),(1193,8634067138824709456076),(1194,11806479192865420607517),(1197,13356005721448725102666),(1198,1121528813870252208),(1199,1671321),(1200,132505110650929),(1201,12953329680),(1202,2040012),(1203,9298244509318241820880),(1207,1139539913509298381),(1208,869283246352506959),(1212,8670987639222433071242),(1215,139102114029721),(1216,1823999081979174918),(1217,8707921672960638042284),(1230,1121523315976364201),(1231,9298240006267967209642),(1234,8671005660219488985293),(1236,129207314825421),(1245,14295892128),(1247,139104597409992),(1248,8634058125577939419334),(1250,1121528814205984976),(1252,13355924648408021327914),(1253,1499182),(1254,9298244509318241714380),(1256,9335151511563212128460),(1257,1842040971433844776),(1262,132505916383377),(1263,13758603409),(1265,14832820381),(1266,126451555590243),(1267,132506722099376),(1269,5132046386646391757549858316468368),(1270,120960977158227),(1280,1139544860908806301),(1291,76473745650166570851860680),(1292,9335174027361318961352),(1297,16980476117),(1298,132503232192657),(1301,1085494518957662409),(1302,132506990485703),(1310,127008761258150),(1312,139104396075209),(1316,132505916833952),(1318,96718677800186443045756969),(1319,1040445326933483655),(1323,132505916858528),(1326,139100906021032),(1327,1085496718383489169),(1328,120960977551443),(1329,1085496717980852429),(1331,16711868620),(1333,1121523315976560841),(1335,16711778457),(1337,2039894),(1340,131951059410991),(1341,1139547610493149365),(1342,129758144053347),(1346,1135039612953878729),(1349,130306826453197),(1355,4206335084795594637352),(1358,126457662332999),(1359,1044962122311327951),(1360,1035945575999725770),(1370,1040445877025063113),(1372,1842034374364004401),(1374,1139544860908855453),(1375,114363101986891),(1376,15503081578),(1378,127006881923177),(1379,930968692939103469410059976756),(1380,11437499272096421175318),(1381,9298244509318241714379),(1383,1058460275534569670),(1385,139104396075212),(1386,42041866001037499677332962344672297167),(1395,9335151511563212128465),(1397,75264524642109965081100456),(1403,16980582621),(1404,139104932724896),(1414,1085495067438088337),(1419,37783396483989687744757812),(1420,1747432393037717551),(1422,1819489987075645487),(1425,119861130453138),(1430,37783396492972694656450592),(1432,120960171901073),(1433,10537345169),(1440,106109784743975),(1441,1531950),(1444,6125438744705404038538038238920710),(1446,1139531116342476954),(1447,1139539913509134509),(1448,1360178899908419598),(1449,124258908258418),(1459,109411771653782901061181479),(1464,8523413684433464967302),(1471,1040455773166624934),(1473,69823804979453883109982342),(1474,1058470171944542378),(1476,111829918476942290041921591),(1478,11437499272096421175334),(1480,127008760782983),(1481,1080969473349263407),(1483,1121528813870399654),(1485,136903963304096),(1492,12322888959833724805134),(1493,164378196393990),(1497,127008760193063),(1499,1139539913509036205),(1501,37783396502000237560561704),(1506,1135026966354985116),(1507,1139547610761887858),(1508,14228791441),(1509,747805852612901954708832616486),(1510,13577348635934797389872),(1515,1121528814205984944),(1517,16980582641),(1518,1139544862318485692),(1520,134155586912370),(1521,1842038771873669164),(1525,1121516168144322706),(1527,1761304),(1539,1139539912234213546),(1540,1085496716705767594),(1541,120410483466397),(1543,76473708761182573487063239),(1545,1035948325181448397),(1551,136905372696736),(1558,16711917787),(1559,136903896195275),(1560,136903157612701),(1561,9335174032310597722319),(1563,950361788171845811),(1565,1139543212648169648),(1566,120960172171409),(1570,76473708761179823500034248),(1571,1139543212715114672),(1573,139104596238397),(1574,1085494517279621265),(1575,33798608172834084745915700856586253414964740284426),(1576,7261399777570449922909246547361830),(1578,132505111232672),(1582,1121528813870096557),(1584,1121528812259319953),(1590,1062978719373934731),(1592,139104933027954),(1599,126447528566823),(1601,111829881506892948957519927),(1603,9335110971468507898056),(1604,936862535504150543),(1607,108203104088588605979025455),(1608,111834936590322284357967927),(1614,127558852591655),(1615,9335137998015349399721),(1616,127558852329543),(1618,76473450479738993033724076),(1619,596757829619378413292138127536),(1620,9150666051479267893455),(1625,120410953375858),(1628,9150548945242827260056),(1634,139102919458976),(1642,85772108693537),(1643,119857236893723),(1654,76473450479738993235148974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe72074c20b0a7d 0x17020a2c31d072e 0x63463641518902 0x5f6210875c82c7) (w 0x15c20c6c4450e41 0x9ac121419b8986 0x20840d541ad89de 0x126c1fa41d791de)) (q (w 0x239c2e841df85be 0x9ae13c854a845b 0x1a0c26e8ca10751 0x4a4147c39d037e) (w 0x20e4281429f8386 0x10f420986db03fa 0xf3452b8c550876 0xa9613c85e883fb))) (q (q (w 0x10ec490801f1295 0xb7c4f18cd485bf 0xc6c64e875285db 0x1d342cb85e90386) (w 0x190c384875714f2 0xe741a784dd0d06 0x1d6c13c80d30a96 0xd541768a57087a)) (q (w 0xba43a282df19aa 0xb9c3a381030e42 0x17a43a942ed887e 0xc163fe875285ef) (w 0x1d5a192c55114cd 0x38423443378916 0x335c28040e187f2 0xd76176874a8677)))) (q (q (q (w 0xdc63a282ef0e8d 0xe5e03184fd0e89 0x9d2115c22b0561 0x10fc219416b82d6) (w 0x2f1a176c35d05da 0xe409a435d8a72 0xd1c33284d909a2 0x23ba1dcc34f0c86)) (q (w 0x20cc06680f101e6 0x2b24329864f0c1e 0x340078168819b 0x3c609e8744801b) (w 0x9a079c2bb0bc1 0x4cc10c8257040a 0x4f6302869e804f 0x1de211fc2b7047d))) (q (q (w 0x15c42b7820f07d2 0x71e17a81c68787 0x137412287e11719 0xf3e31d875a848b) (w 0x19940e981c70ffd 0x71e1bc8833068e 0xaec0fc43db8b8e 0xfb615d80ce83f3)) (q (w 0x2d4a033c06702e9 0x16a0bac20507c6 0xfb43ae43ef8b26 0x85e0ed821687db) (w 0xaec0e98179069e 0x102e2fd84b687f3 0x10360e287ed0385 0x2032083c283020d))))) (q (q (q (q (w 0x30ec04684cf010a 0xf3417785591046 0x17640ef830e811b 0x190449041df8936) (w 0xc3e37f89c085df 0x91a046c08d0fc9 0x76426e853d0fa2 0x10562c285610aba)) (q (w 0x1f3c29e8961048d 0xbec37c86f70cda 0x161415d84150a4a 0xd3c10b81d2848f) (w 0x2a7c0948244842f 0x444131424596fe 0x10c6197861a882b 0x2d32219c4971661))) (q (q (w 0x53c18c8591081e 0xfba207c55b0b56 0x119e15b82b503d6 0x11a63c384850185) (w 0x11b648988371569 0x11c621884cb06fd 0xec619383cb0761 0x28ac2ad88a712a5)) (q (w 0x119c0d543cb844e 0x13c5738cc488cf 0x3312027c4810d5e 0x205c2b1448b809a) (w 0x2cc422d441b8836 0x4d224dc103021e 0x188c23341358426 0x1dac107857904e6)))) (q (q (q (w 0x20ac1a386650f5e 0x67c28d421386b6 0xa0417a8bcd0606 0xbf20cfc4df04fa) (w 0x86c23544678cce 0x141417d8473052a 0x4ba10dc0d50b0a 0x24dc65c412f880a)) (q (w 0x1b8c42981111792 0x232456a4295892e 0x2472202c4bb068a 0x311225bc5331482) (w 0x2f84004823d11fa 0xf8c2c18648847b 0x9f42c7816a8987 0x17a417c830282d7))) (q (q (w 0x40c24b84ad0776 0x7ac114430389be 0xd7453341eb84de 0xd762998bc68453) (w 0x6b60ec82670359 0x68c2d544cb8ffe 0x68e67688db194a 0x160c06a85ff0535)) (q (w 0x2d4c5f0846b040a 0x11ae26581d28537 0x1752265c4d70f65 0x160c1f189d11516) (w 0x49a268c5710aea 0x10dc0c841438286 0x10de1b189d08323 0x13de0948ac50a95)))))) (q (q (q (q (q (w 0x295a1a1c1170685 0x44c49a45038226 0x1da282c3cd0d8a 0x146e173822705d2) (w 0x104c170451f97b6 0x2e6a170ca6f08a6 0x11dc0a644539226 0x14c661682be829b)) (q (w 0x14ee09484dd1941 0xf86256893707c1 0xf34061847f06fd 0x7641cb871288ff) (w 0x44c62a84ad05d2 0x248403e453d879a 0xf7c1008c548a8f 0xdfe609837e8403))) (q (q (w 0xf841c58a610f3d 0xd444b3438b895a 0xe1435784ad1972 0xd461e6834303fa) (w 0x44c16c83550a09 0x1c4c1d78aa08a0b 0xf340fe84ad061e 0x18e42588636875f)) (q (w 0x191c41445598ea6 0x4cc10586608ab7 0x1aac3a986390962 0x5e41bc88f306b6) (w 0x14cc516893e8417 0x11a234c78708d2 0x1082023c0430a66 0xb0c25986a717c6)))) (q (q (q (w 0x13042c284590ae2 0xb0e1ad8897041e 0x12bc33d81cb0ae1 0x82a023cc9f008e) (w 0x225c10784bd0ab2 0x72e1bc88f306b6 0x102c05d80270475 0xc7410c821d0442)) (q (w 0xd3c32a85070266 0x1210cc35b0d56 0x1d140bc84bd11ba 0x15ea002c20f05d2) (w 0x259210ec441186e 0x20a2205c3070aa2 0xc1c2d54017802e 0x82c4144441861a))) (q (q (w 0x20a2105c5c30e92 0x66c13a41cb8396 0x66e1078585171a 0x9ae4bf826b0e41) (w 0x10fc3a780231051 0x8e3a986e30e12 0x8c152c2a50e41 0x1d4c26f826b0e9a)) (q (w 0x136a011c75b0eae 0x1cbc3a8833b1896 0x1d540e5874884d7 0x10fe26f84608397) (w 0x1d3a22cc04f0915 0x2743e080310716 0xc07f438b8902 0x34c27e446186de))))) (q (q (q (q (w 0x136e414848b94f2 0x12041c5811308c2 0x1d4c1ce868f013a 0x1d4c3e084da8717) (w 0x1ec1d04461813a 0x335c21e874f0516 0x1d44230811300f7 0xa2e3a483790716)) (q (w 0x87443d820f09a1 0x1d24173848100e2 0xde4154807a80e3 0x1d4c03887510e92) (w 0xa2c25d835b112e 0xf042d98a7280f7 0x1c43a8807b0e9a 0x1d4c3aa809d0e12))) (q (q (w 0xd6c44b84bb0eae 0x1ee01180718516 0x1b843ad88b90fb9 0x1d5c3a9821d868e) (w 0xe2e28c837e8517 0xe863a7894d1051 0x1d5c3a9875b09be 0xa2c1c585190e9a)) (q (w 0x1d5c3ae85870d5a 0x9e45f7874e8517 0x1d2445c83371712 0x225c1a386e10eb6) (w 0x57c397433786b6 0x45c5e2438b86aa 0xcb40878595003e 0xe2e3a8875d0716)))) (q (q (q (w 0x1d1439788530915 0xe84230c2e902be 0x1d4419b838b0e9a 0x161c26f86ad0516) (w 0x1d5c3a9875d0eb6 0xcde03d828b8e92 0x1d243a9887b1921 0x15661ad88970743)) (q (w 0x1f40f482790055 0x30f42ca87090e42 0x154c404847308f6 0x2f341dd8c0b0e5e) (w 0x1d5446384df00e6 0x1d5c3a9875d0eb6 0x1b1c1ce860f0e92 0x156405083470de2))) (q (q (w 0xa92039c4bb05ce 0x1d44040872f021e 0x1d4c3ae875b0eaa 0xe7434d87490eae) (w 0xd1c378834f0c0e 0x113c2e6407380e6 0x12b4384801f05be 0xbfc1dd89710782)) (q (w 0x1d6c3aa874d09be 0x1cc17387570ea6 0x7a603d833700e7 0x57a152c43d06fd) (w 0xa9417fc7510676 0xa96154872f058a 0xcde3a9853109b5 0xfcc39787bd09b5))))))) (q (q (q (q (q (q (w 0xcdc3a8875d0ea6 0x1d3c10c8744889f 0x1d44227846105d2 0x1d24152874d066e) (w 0x181c3ae87710d36 0x1d4c1a386f1069e 0xb1417f42198eae 0x24dc22942ff8e5e)) (q (w 0x2042a9875108e6 0x3e219bc2a90e5e 0x1ef415f853108e6 0x231c3aa833709b6) (w 0xd5c23742bf8eba 0x14044ad857501aa 0xd6c44b887b041e 0xcde3aa837911e6))) (q (q (w 0x113e0018c2f01fd 0xa6c3a783e30f3e 0x1d4423983370142 0x1cbc04082c50aa6) (w 0x1d5446382bf0226 0x1d243ab87530eba 0x1a6c34784bb05ce 0x1bc41a78607073a)) (q (w 0x7a410cc219068e 0x7cc1cb407b80f6 0x303c61d83b703b2 0x1aba0f4c753079a) (w 0x19ec2ef41f38882 0xe94184812f024e 0x14cc02181e903e6 0x9e45a0825483d3)))) (q (q (q (w 0xf3439086290a8e 0x19543ad875312fe 0x1820f9c2e7069e 0xeb441480db01a6) (w 0xcfc357874f0b9a 0x1863a6875305ce 0x241a105c20b0ea9 0x335c174841f02ea)) (q (w 0x82c0508751075a 0x44c39085cd04f2 0x7cc3a68061022e 0xd3c341869b0caa) (w 0x1d243a9875b073a 0x1ec0f484bb05ce 0x269429e849c80c3 0xf340fe89bb095a))) (q (q (w 0x1cbc1ea838a82eb 0x11fc3a881750226 0x1d743a9874900f6 0x1d3a0f9c0610eb6) (w 0xf645d4801f14ae 0x13f40ec8c550776 0x804174874501a6 0xe74341874d0ea6)) (q (w 0x14640af875083fb 0x173439782790336 0x7f408b81130e42 0xd6c32a86e1112e) (w 0x7cc3a6834f068e 0x1d243a9875d0eb6 0x57e030807b05ce 0x152a0cdc351075d))))) (q (q (q (q (w 0x2843ec89cd09ba 0x1cbc13c80810ea2 0x66c08b81130e42 0x1d6c3a484bb079a) (w 0x1d543ae839d0d36 0xd1c378834f0c0e 0xb9c1ad88970742 0xd0c05085cc83e7)) (q (w 0x30428141fd85ce 0x20439786c50b9a 0x7cc3a681fd0ea2 0x181c37888970742) (w 0xd3c1a3835b0d36 0x1d4c3ae8755073a 0x57c25d82e70e92 0x7a030c06100f6))) (q (q (w 0xb6460f8385178a 0x1d2423f82fe82bf 0x2f6c0af81130eba 0x8ec013882883e7) (w 0x7f63a7807d153a 0xd6c32a86ab087a 0x45c0f9874d069e 0x2f6c173875302be)) (q (w 0x72c05081fc83e7 0x2043a881470e9a 0x181c37886ab0e5e 0x45c089869b0caa) (w 0xe741a7834706b6 0x1d4c3ae875502be 0x12ec5ed82e70e92 0x1ec03080a183e6)))) (q (q (q (w 0x1d3c18a872080c3 0x83c3ad80310972 0x9e409e407b8e92 0x10c4390874f00fa) (w 0x6cc3a482e712fe 0xd340c28426827b 0x72e0d982e305be 0x4f40e584490659)) (q (w 0x6cc3ad807b0ea2 0x120c1f3872e80f7 0x1c843b083e108e6 0x26a4490874f062a) (w 0x83c238857307c6 0x1d4209ec7490366 0x1d7445c813d0586 0x141c3ad874900f6))) (q (q (w 0xc43a7407b8366 0x1d240d9820f062a 0x9d2018c1170e42 0x27c23c821b162e) (w 0x179437086f1112e 0xd1c1ad837907ce 0x1d5c018875d1172 0x1cbc3a481b3041e)) (q (w 0x45c39082790226 0x19ca018c75b00f6 0xb9c3a7807d019a 0x1d6c39082790e92) (w 0x2cc13b8028813f 0x34c3058655057a 0xcec188897114f2 0x1d34414839d069e)))))) (q (q (q (q (q (w 0x1d4466b809f0862 0x1c8439782790062 0x45c089811912c6 0x1840d9820f00f6) (w 0xa63ad87570e92 0x1d3c03e8841014d 0x1c8413c84210836 0x1a3c22c875d0116)) (q (w 0xb6a018c2e7073a 0x13c24082e90b32 0x174410284c28117 0x1c8418a8051083a) (w 0xb7c3b0874f00fa 0x22c3ae80170e12 0x1d5c3a480310e9a 0xe7434787550eb6))) (q (q (w 0xc6173834f0c86 0xcb421a884b05c5 0xd54196408b92fe 0x1d74040872f021e) (w 0x8cc04b408b8116 0x3e466b874508e6 0xde447980a505d2 0xc43a8808b0e9a)) (q (w 0xd3c30383470de2 0x1d6c3aa839d0d36 0x3ec41440978e92 0x22c3a680970eba) (w 0x1d5c3a480310ea2 0xe7434d87550eb6 0xd1c378834f0c0e 0x3fa018c37911e6)))) (q (q (q (w 0x25e0018481086e 0x5e453c80590341 0x1f4414847b0056 0xb142c6841b0aa6) (w 0x25c3ae88b9118e 0x1d543a485d10b06 0x1bc41ce860f077e 0x258c08c82e7068e)) (q (w 0x1c8413c81130e5e 0xae3ad8031022e 0xac02cc2e905b5 0xc408c834f0c86) (w 0x20e41c789be8057 0x160c255843b1242 0x1c843ad85d1065a 0x1d44040875d00b2))) (q (q (w 0x44c08c872f0056 0x181c3788031022e 0xd3c1a3869b0c86 0x1d240148755073a) (w 0x6d403c402980c2 0x1e60da820280b3 0x21c204bc1b505e1 0x6d44f5409f836a)) (q (w 0x29e0da8632814b 0x2dc2066c1b512f1 0x6d45c140f9836a 0x4660da8aea81f7) (w 0x1d1209ec1b51305 0x6d424c41a18392 0x68e0da81a28393 0x1d1203bc1b500ed))))) (q (q (q (q (w 0x4043a241cb8aee 0x7ce5db87448203 0xe420fec1b5043d 0x6d42be4203836a) (w 0x31e06387448417 0x1d120b1c1630e89 0x293c3a2418b8316 0x6d60da82da8437)) (q (w 0x2e2210fc2ed0e9d 0x29bc39042339172 0x12bc64181cc8477 0xdbc21886588537) (w 0x102a15ec4810366 0x1440a84005800a 0x248405e874f024e 0xa43ad8043079a))) (q (q (w 0x1d5407f8363000a 0x116408987490e42 0x1842408595057a 0x198c06140058006) (w 0x113a05ec36f08da 0xac154844d1226 0x17443ad402b817a 0x1072061c51f1172)) (q (w 0x1d3c03e80d513da 0x30c414841b1122 0x244c34786070e5e 0xe741a781130e42) (w 0xac1a88343150a 0xb9c3a4875d0eaa 0x184002802b817a 0x9ac24b8abc800b)))) (q (q (q (w 0xbfa061c39d0d36 0x30c3ae82330552 0x1d3c5c483e90b06 0x225c3a487510862) (w 0x1403081b306b6 0x1d3c03e865c8187 0x9141964151887a 0x89c0a8875b04f2)) (q (w 0x8b43ad41518e42 0x324256840b060e 0x25fc3908151009a 0x1bc42a9415185ce) (w 0xaa4397834708ee 0x5443ae8029118e 0x30c3a480050ea2 0x181c040422d80c2))) (q (q (w 0xd3c39786f10d36 0x8b42828347073a 0x1d543a881510eba 0x18406180050e92) (w 0x30e18d84f6800b 0x1f043f2807b0045 0xa2a0a8c0050206 0xa941bf875302ea)) (q (w 0x1d2400282ed0206 0x1cba0bac1510eba 0x1d441f982330552 0x225c0ba80bd1582) (w 0xd6c378869b0c0e 0x1d741a3839d069e 0x1410f874902a2 0x1f9401840bd8a0e)))))))) (q (q (q (q (q (q (q (w 0x86403941518f82 0x1d6a039c1510336 0x204045872f0552 0x1d74039802b0ea2) (w 0x40c3a4875502a2 0xe7434d83470de2 0x1405e834f0c0e 0x8e0f48022800b)) (q (w 0xae014810300f5 0x83c1ad8897008e 0x8e3a480230366 0x1d441a181930e41) (w 0x1840d9802b0586 0x141c3ad80230eba 0x1a414f40238e92 0x1c2441481e50782))) (q (q (w 0x2f6c04e875700e2 0xd3c32180050e9a 0x28410c402b8046 0x29e41e0829e808f) (w 0x14c4414870900d2 0x1c63ab834f0c86 0x1c43a8843d005d 0x143a682e708a2)) (q (w 0x11c0d9839d0d1e 0x11c2a180230056 0xc2011c0230056 0xa601180290206) (w 0x22f41d584af1765 0xeb401981791392 0x1abc10088290ea2 0xd3c321839d0d06)))) (q (q (q (w 0xa4030837911e6 0x1d3401187550e92 0xf2c03e402b800a 0x8bc1a5402f9592) (w 0xbc0298307061a 0xd3c32a80050902 0x18401482e70046 0x45c39082790e92)) (q (w 0x82017c75b0056 0xcb42ad8307086a 0x44c08b802f19ae 0x1d243aa875b0056) (w 0x8601480610046 0xa4542801f0039 0x7603080230042 0x7e524842100a5))) (q (q (w 0x19545c681311051 0x35401b84548057 0xac41480891122 0x9e400f81130e5e) (w 0x1d543ad875d0e42 0x2a14489834f0c0e 0x8c0108029000a 0x7e00e874900c2)) (q (w 0x20419685030e5d 0x1d6c3ae802d0ea2 0x1a6c1a386f10eaa 0x7c1a78607073a) (w 0xa45428749003a 0x7601080610046 0x14011859b0369 0x7e00e809d1052))))) (q (q (q (q (w 0x14c400bc0170e11 0x1cbc3de80168043 0x843a883ad07f6 0x1d7446387570eaa) (w 0x8c00287490e9a 0x49a002c01d003e 0x146c277844b0512 0x140508bdb113e)) (q (w 0xb9c3a3801d0046 0x5e2f48756800b 0xd1c332401d8b02 0xaec2e5401f880e) (w 0x1d4c00f80168043 0xfb412485810e96 0x924002874b0e92 0x288c1e98c44802f))) (q (q (w 0x1d5c2998a4115a6 0x39a011c7530bd2 0x315407a83df0d8a 0xaec08181f103b2) (w 0x1d7417b87570053 0x9242c0874b0046 0x1d6c0028749002e 0x8e002874a802f)) (q (w 0x95c11080bb1691 0x1404b402b8266 0xec1b3402d8492 0xbe3bd84fd0ffa) (w 0x83c15b802b0c49 0x7ac08d8235005e 0xd1c33281e30c4e 0x225c1a786550c86)))) (q (q (q (w 0x24c5d5402b86b6 0xec00581970306 0x1ff45c6825104aa 0x5fc017c13309fa) (w 0x10f400b403183c6 0x26c371890e806f 0xee1a786551592 0x9c4023c4510e41)) (q (w 0x1d3c3a4803b00a7 0x5c0028023006e 0x116c4ef8374806f 0x186228803b92ca) (w 0xde00b8005006e 0x1c6638812312c9 0x1d7201bc017006e 0x141c0118073838e))) (q (q (w 0x1d5c2e3875c80f7 0x1d3a044c0230103 0x207c015872d088a 0xd1c33285af0b8e) (w 0x22e24a849a8057 0x143ae82bb0676 0x22c06340938e92 0xbb42128964813b)) (q (w 0x30c40c2851c8143 0xfc2f740bd8f7a 0x7ec12b82210176 0x2260448748818f) (w 0x3cc1b087610e41 0x1d2c089c75d0576 0xd1c3328037000a 0x2ccc39041178e92)))))) (q (q (q (q (q (w 0xbfc15d80f306c2 0x1d2408b874b0eba 0xdc00283470cca 0x1ef422880e6806f) (w 0x45e011800501ea 0x158201bc017006e 0x14d41e283650342 0x25c01b801712ca)) (q (w 0x2f72098c249000a 0x14dc45782b30b46 0x28640b7814f0532 0x53e126853311b6) (w 0x2de13880b70ee5 0xe920a8ca5f14dd 0x1d241078073029e 0x5c283834f0c0e))) (q (q (w 0x8c01b83090262 0x2bdc1ae402d805a 0x53e126896480e7 0x53c2578a9d10bd) (w 0x56413481950496 0x1d7415d81d30ffe 0xd1c33280730a0e 0xd6c355834f0c0e)) (q (w 0x8c3a4843d0e9e 0x5c01b8131005a 0xbfc36287208263 0x8c098875d01e6) (w 0xb401b874900e6 0x9240028097002e 0x40c16c80f4805b 0x1400b8037005a)))) (q (q (q (w 0x1d7420a872e802f 0x26c1ed82b30572 0x1d5c3a4874b019e 0x141c124875b0bda) (w 0x5541f7402d800a 0x15b45c682b7056a 0x83c1a786550b96 0x183415b803e806f)) (q (w 0x4fc09c862d0be6 0x2ec05c84e90b12 0x152c1a488330caa 0x14391834f0622) (w 0x87c2608073841e 0x9243ad85ed005a 0x5c3a587490eae 0x1cc10f402d800a))) (q (q (w 0x143a582490bda 0x2cb43ae40738e92 0x125c0c585ea8137 0x26e3ad809b0086) (w 0x18d402d811d0301 0x203c00885f90c5e 0x36406b884f0cae 0x169402b81d70cca)) (q (w 0x141c04d872f0572 0x46107875b0982 0x39c1ef81011971 0x3aa02bc2ed0206) (w 0x1d2c00880570d8a 0x9243ad85ed0e92 0x460168005002e 0x6f42fc80390b39))))) (q (q (q (q (w 0x2e3413b825f023e 0x2ec05c82b7056a 0xc4410f81f10caa 0x46c0f1820f069e) (w 0x17b43ab87490e96 0xb612480050eb6 0x1954303867f0c95 0x4202bc2bb0cda)) (q (w 0x20bc3ae402d805a 0xd1c332875b080e 0x16e011802d0e92 0x1a9204dc0bb02ed) (w 0x37c077810904ee 0x26c00085f90c22 0x129414c803f02e2 0xfac2c18bdd0566))) (q (q (w 0x225c2ba829b0ae2 0xd3c1ad86550c0e 0x83c10f84c10a0e 0x1d2400881a3095e) (w 0x5c002802d00b6 0xd3c02b875c8003 0x92401180010b02 0x6cc3a48011000a)) (q (w 0x465338001802e 0x24093833501e1 0x23ac07f80e11112 0x14e4244836902c6) (w 0x400b80970022 0xb72008c249000a 0x92404b402d83c6 0xd6c44b83c2807f)))) (q (q (q (w 0x23ac0e5812680b7 0x259429c8493027a 0xc2c02080a68177 0x10605d812103e6) (w 0x44b280110849 0x1d3c2c1805a8023 0x29e4b2800080b7 0x175205dc43d0001)) (q (w 0x29c249853900b6 0x5c02084af0022 0x4605d80010492 0x1d42020c74900f6) (w 0x443ae405b8536 0xd1c332846a80f7 0x1c04b821a814f 0x25e002836f08da))) (q (q (w 0xfa4087814d0e5d 0x1ec05b87510e42 0x25c21e874f0046 0x83c12480170002) (w 0x24c011407b8e92 0x404b801100f6 0x1d2203dc249002e 0x8c02080938102)) (q (w 0x14ec1d440418022 0x150c00040978386 0x2f2020c0170082 0xaec0b7833b00b6) (w 0xd6c3ae84d7112e 0x8c1078103002e 0x87c00087490142 0x150c008807b0082))))))) (q (q (q (q (q (q (w 0x5c0d980170002 0x461dd8abe8003 0x1d5200bc2130f61 0x120426889e50002) (w 0x83c000835b112e 0x199408940418e92 0x1d24002874b068e 0x44421940418082)) (q (w 0x1400e875a80b7 0x83c278401d8492 0x5a03dc35b112e 0x1ea00bc249003a) (w 0x1d243a58017087a 0x5e00280010082 0xd1c33281ab0eb5 0x87c2648748803b))) (q (q (w 0xd6c44b8103009e 0xe82020c0170002 0x13e0008005013a 0xd6409b84e10131) (w 0x5a426385010d2e 0x2a7404382bb12b6 0x12c42ba874d0eba 0x23cc35583470de2)) (q (w 0x225c107821f06f2 0x1d543a9875706b6 0xd6c44b804f0e96 0x400b80410e92) (w 0x84431f4017800a 0x16fa027c8b70c42 0x24ac31e832b0a9e 0x9243c5878f0f1a)))) (q (q (q (w 0xcac17a8b8c80f7 0x26610784bd0266 0x190c002807b0ee9 0x23cc1ad86ab069e) (w 0x1ee00b800106f2 0xeec03183b30eed 0x103418d83570746 0x4cc330895b0b3e)) (q (w 0x52c3be877f0f06 0x190c1a386c70ef6 0x23cc1ad86ab069e 0x1ec00b800106f2) (w 0xac03a409d8082 0x199412480050f6a 0x1ec00b8001068e 0x132a015c09d0082))) (q (q (w 0x1d610781790132 0xaec09980c7043d 0x1eec3d6802b00ae 0x10404e820f00ea) (w 0x1954303801700f6 0x5e000834f0c86 0x1602015c5b9142d 0x130401b8249000a)) (q (w 0x1d2401b80530083 0xde00b84c10046 0x1843ab80730eb5 0xdc00b84c1000a) (w 0xde0028252802f 0xd1c332881f008d 0x8c12480370eae 0x4ac45a4037802e))))) (q (q (q (q (w 0x1c9415a82b70172 0x191c25e803901c6 0x190c3aa869d02f2 0xd3c32a820f0136) (w 0x1d5c0f1821f0002 0xdc00b80230e92 0xb2c3638082802f 0x46c313834704d2)) (q (w 0xe9a01bc62303c6 0x73c03483c10a12 0x30c3ea4039808a 0x33c14a805c808b) (w 0x8c3a480050156 0x92400080170672 0xacc08881a680a7 0x176106801880af))) (q (q (w 0x2be402b80ed11fe 0x20f44df8551072a 0x11444b2874f00fa 0x14c638843d089a) (w 0x14e00b8249000a 0x19c4010c0210eb9 0x14c011874900af 0x1d5c0fc875480d3)) (q (w 0x8c3a480170eba 0x1a42d7800100a6 0x26fa034c11700a7 0x12b41f08583072a) (w 0xa541a4849b126e 0x3d42c0875b092e 0x5c19c80530206 0x1403482490002)))) (q (q (q (w 0x19e4273854a80d3 0x2ae42048bbb0702 0x1a5c26081e70d9a 0x59452682bb02d6) (w 0x1d5c3aa875d05ee 0x9242c0875b0e96 0x1c8c43088f30e92 0xd1c3708665000a)) (q (w 0x196c18840738002 0x1b340338237040e 0x1d743aa82bb0a4e 0x1cc2d787570e96) (w 0x1d2400b8249000a 0x4034805305da 0x1cbc2c184ea802f 0x10415982b90b76))) (q (q (w 0x8c0028001003a 0x2122000c749041e 0xd3c19686070d8a 0x40c17686af0ea2) (w 0x5c011875b0002 0xd2a000c749041e 0x764117872f06fa 0x33c2b682b30572)) (q (w 0x8c00287490b02 0x600b82490002 0x1d6c07a86c50659 0x5c002800105da) (w 0x13b2000c005007e 0x5843e9401d8712 0x13bc26a81190406 0x45ed8016807f)))))) (q (q (q (q (q (w 0xb240ee85f68003 0xbf42b6825104aa 0xd3c32a83470cca 0x14e00080568083) (w 0x14c3ae80f3008d 0x11e3a480010046 0x142c080290eb9 0x8c00b80010492)) (q (w 0x3d416c80470e92 0x5c0238103000a 0x9e402283288003 0xe74347834f0caa) (w 0xa60008370802f 0xaa022c0010e8d 0xc4c0c8402b890a 0xf34399404794ce))) (q (q (w 0x15e542872a80a7 0x46c1a386c7033d 0x1d2c3a985c70c4e 0x143ab875b0e92) (w 0x187a033c5070052 0x3d41818165021e 0x1d6c3a5875303c6 0x1b1c33280050eae)) (q (w 0x19e0148067068e 0x187c1dd81670e5d 0x46c04080150886 0x1d243a5875303c6) (w 0xa400287570eb6 0xc0c41d8374802b 0x1d4c0f184df0b6e 0x40c3ab875b0e96)))) (q (q (q (w 0x19c00a83470d8e 0x1c82033c0050052 0x1d2c3ad86c50dea 0x1c22034c347000a) (w 0x41439081e109ea 0x1a439782b9020e 0x1d243ad8029079a 0x141a386650e96)) (q (w 0x1d72039c06700d3 0x26944af805580aa 0x1d243a583cd0fca 0xbb40818067000a) (w 0x18c32f407580e6 0x1d243aa8053006a 0xd3c321810300ce 0xd6039802900ea))) (q (q (w 0xb40df83870331 0x1b0c25985710b62 0x4ec2fe82930d4e 0x19943638643112e) (w 0xd6c15a82b70502 0x189c08d8347069e 0x2343a3402d83c6 0x1401a81b30002)) (q (w 0x19c123875c80cf 0x6cc0168757079a 0x1d6c3a4874b0a0e 0x401480350982) (w 0xad411f4073800a 0xd3c313811b0c86 0x13043ab807583c6 0x1cc034875502f2))))) (q (q (q (q (w 0x1d2400080350052 0xdd2034c0050e96 0x40c41d845b00b6 0x151423a8ac680b7) (w 0x22e415d816b05f6 0x11c43a8805b0eba 0xd1c33286e10de2 0x1a43a587490eb6)) (q (w 0x1ce00280350366 0xaec24f86f10d0d 0x12b43ae875108e6 0x1d5c1e6806708e2) (w 0x1d6c01a81b300e6 0x40c002874b0e92 0x1b32033c069043e 0x16dc0b282bb0b62))) (q (q (w 0x1d5c0f1805b0eba 0x19943a587490eb6 0x19c3aa83470d8e 0x1ce00280690052) (w 0x1cc1e687e500ad 0xd4034810300ce 0xadc14b83b8806b 0x189c2328091056a)) (q (w 0x1d4c3a8800903c6 0x33443483570eae 0x299c3a788d30e46 0x11400d800512de) (w 0xa418481c9006a 0xa202bc0230e92 0x19e3a480230102 0x121404783b100b1)))) (q (q (q (w 0x1e001836f000e 0x1894537827f0e41 0x1d40b78293180e 0x1c8c15a82b70da6) (w 0x16bc00080050c4e 0xd42e184c10a0e 0x8c3a487570052 0xa402b808880b3)) (q (w 0x15c038803480af 0x22402c805780ce 0x15e02b81b30052 0x15c02cc08b05e5) (w 0x1cba02bc035000a 0x18e415c8525091a 0x189c47982b30e92 0xa402b80050e46))) (q (q (w 0x8c04980230eae 0xd7c62740678052 0x8d415b812d0da6 0x12fc26c87230b52) (w 0x1d540f181790ada 0x1d5c3a9887b0ea2 0x142e180230e92 0xa402b80350b5e)) (q (w 0xa9c00c406780ce 0x6c00180090446 0x133c48c830e8013 0x96409384a10362) (w 0x242bd80190646 0x108a034cc71050e 0x31c419c84bb087a 0x6c41f8826480e7))))))))) (q (q (q (q (q (q (q (q (w 0x3240588b230152 0x134039843d00d2 0x130403a404d8012 0x1a4033808080d3) (w 0x1d5c002874b0002 0xa402b875502f2 0x13404040678e92 0x143a4874b00ce)) (q (w 0xa402b8045006a 0x13601a800500b2 0x1e5a02bc0630769 0x89c5cb84d304b6) (w 0x100427784690b72 0x1a61a98ad280cf 0x6bc62e8c330bb9 0x89c4ce81270a82))) (q (q (w 0x19c35a841300d2 0x19e20084ef14f6 0x1ee026804b15a5 0xf742bf88c9061d) (w 0x1ec25d857b0852 0x11400d80090d6a 0x10aa004c04d006a 0xf140ec8acb00ae)) (q (w 0x1d7202bc4ef0662 0x21403c407b814e 0x2b2c113814102da 0xdb42a1895d00ce) (w 0xf341c2814709de 0x1f5c042809e80cf 0x10f427c8965067a 0x259203cc3cd0fca)))) (q (q (q (w 0x12e02680350096 0xfcc38487bd0e5d 0x181c3ae880510d2 0x1e433286f10e46) (w 0x19c1a380af0ea2 0x85a00dc74b0036 0xfe43aa40678576 0x6c004804b0eba)) (q (w 0x1d2c3a480290002 0xd4022804d000a 0x5e415d80568013 0x2f6c3aa85490eba) (w 0x241b68543138a 0x141e687490e96 0x1640268029006a 0x17a2004c035000a))) (q (q (w 0x36c00dc75b0c3e 0x11606d8708806b 0x16d410584c50b2d 0x1cbc3de80d30e12) (w 0x1d5c0f186270572 0x8c3a487530e9a 0xefc44288450d02 0xa40048005002a)) (q (w 0x2be42238bc8802b 0x1ef4002862703ee 0x5e40168ac08097 0x1d243a584c100ea) (w 0xa400280010eb6 0x1c7a016c757002a 0x34c3de804b022a 0x2413f81570386))))) (q (q (q (q (w 0x46c0f183bf108a 0x12c3128ac08097 0xae415b81790526 0x189c0e98075056a) (w 0x401181e30e92 0x225c2d780150982 0x1d5c014802d06b6 0x8e2318708802b)) (q (w 0x143a980350e95 0x1d340698022805b 0x137c01481e3005a 0x5410f8a9d0ea6) (w 0x143a580090eb6 0x98c15981f08047 0x40c37183750c3e 0x14b4130402d8e96))) (q (q (w 0xa0c2b38479021a 0xab4526816b01fa 0xb43ae81650576 0x1b84378802903c6) (w 0xd1c06886650d8e 0x1d2c3a480150eb6 0x1fc00480050e9a 0xa3c4228b50805b)) (q (w 0x8c01480d3077e 0xb438483c1106a 0x1d5c00480050e9a 0xb63de82f28047) (w 0x8c002845108b5 0x8c002802d002a 0x8e3628015802a 0x544ee84970041)))) (q (q (q (w 0x187c002874b0e92 0x86002874b0046 0xa4362861f0aad 0x84384874b002a) (w 0x7840224021800a 0x1d243a582b9097e 0xae42e5861f000a 0x1d243a580210e5e)) (q (w 0xe7a010c0050052 0x1d2c00a86c501b6 0x152011c021000a 0xdd44ee83df092e) (w 0x1d2400a802308b6 0x8600280210e96 0x82011cbdb0029 0x21c09a402d887a))) (q (q (w 0x259201ac4bd02d2 0x21ec01a40458aaa 0x9ec3a880450eaa 0x36c397872107e6) (w 0x20140ed87090f7a 0x8c3ae82bb03a6 0x1d343a587490612 0x19943a78a9d0ea6)) (q (w 0xd3c30383470de2 0xb439188f310d2 0xa40108009000a 0x9ec54b84cc806b) (w 0x76c0ee8179036e 0x36c0e980670e42 0xd45ed84910eba 0xefc33286ad0052)))))) (q (q (q (q (q (w 0xb43a78a9d068e 0x143a4874b0ea6 0x8400a80090002 0x54011807a8053) (w 0x1d2c3a480210052 0xf7c4ae4023800a 0xaec27f8709144a 0x272c0bc8bdb0eba)) (q (w 0x1d340118ac1050a 0xa43a387490e96 0x540048001000a 0x45c01040018042) (w 0x9f40ce40018002 0x261488000800b 0x1d2c00ac2e50001 0x8e5a180008043))) (q (q (w 0x2014c2d30001 0x7d4000402d85a2 0x1160728000806b 0x2025c2b10001) (w 0xabc000404d85d6 0x15e150800080ab 0x852033c2a30001 0x245e540758012)) (q (w 0x1ee254800080f3 0x203fca5d0001 0x121c0004081831e 0x21e5a780008107) (w 0x2044c1870001 0x894000408b909a 0x23e5008000811b 0x2049c2d50001)))) (q (q (q (w 0x8ac000409985ae 0x2600480408003 0xeda020c6a30e8d 0x26e25883170806) (w 0x1d2c3ae89550e5d 0x16a04ec75b0bda 0x1c0c3b7405b802a 0x2861c9835a813f)) (q (w 0x5bc3a581e30609 0x1d1c01183bf108a 0x94a053c757002a 0x17b401840a9802a) (w 0x20ac3a587530eb6 0xefc1ad8665108a 0xc63a38023068e 0xc43a983f70eb5))) (q (q (w 0x1d1c1df86ad0eae 0x12a055c0150046 0x2c615980af840a 0x2de00080911691) (w 0x65c03cc62b00f1 0x4cc3fe81eb0177 0x199428387530e8e 0x46c11a83bf108a)) (q (w 0xd1c01081e30c4e 0x3405b40bd8046 0x1ff427e81eb02de 0x1d4c3a387550266) (w 0x78c1598235017a 0x211401086270236 0x8c1a383bf0cca 0x24400040b78eae))))) (q (q (q (q (w 0x1d32000cb4902de 0x9a412840919912 0x18405b40bd8412 0x1e72055c0ab002a) (w 0x19940ec85a7081e 0xc240118347097e 0x14cc23e82b30e96 0xbf205bc0ab002a)) (q (w 0x11f415984bf000a 0x14fc2d485250706 0x161a386650b86 0x944159816f015d) (w 0x19f443d8133000a 0x1d1c3ad87550bda 0xd6c415874b0ea6 0x2f6c0118015016e))) (q (q (w 0x1b8412040058156 0x129c3a640af84e6 0x12c0b781d5161a 0x13741028211016f) (w 0x20ac2fa8275101e 0x1c2415982c90dc2 0xd1c1ad81d903b6 0x1042ab85cb02a6)) (q (w 0x17b43a581270266 0x1d4c45c875b0eba 0x2ac04480050046 0x30e3a380150612) (w 0x31e104826d04a1 0x34294803d1169 0xf60ea853f0b52 0x13f43a681d913cd)))) (q (q (q (w 0xf445b800f063e 0x15c406384dd0422 0x4cc64784e50cc2 0x1d6c3aa875d10f6) (w 0xefc35687531172 0x8c1ad88971056 0x2ac0618747001f 0x279c3a6403d800a)) (q (w 0x148c1dd8357074e 0x7540ec816f0472 0x49c27d875309fa 0xacc00040c38112) (w 0x2f40f0810509b2 0xefc42283470cca 0x1c24010835b1056 0x8e2000c15318c2))) (q (q (w 0x40698a250352 0x4cc04481270016 0x1d4c1ce86830186 0x8c18480ab007a) (w 0x40328708819b 0x2894121400198c2 0x954133800101a6 0x1a0c41580c3019a)) (q (w 0x4cc27d839d06b6 0x8c0448753024e 0x2ac01e80050612 0x56c0b9801c8003) (w 0x26a00ec4fd03aa 0x8c1df86ad0352 0x19603187530eaa 0x14942b283d714cd))))))) (q (q (q (q (q (q (w 0x28941d1874f0a16 0x194069874d153a 0x13741a0858b003a 0x1d7443d8c8f0cc2) (w 0x1ae444b87530eaa 0x41df835b0d5a 0x16bc002854d0046 0x63a380ab007a)) (q (w 0x236c299806708f9 0x142f6817c800b 0x16184875b002a 0x40c0028bdb02bd) (w 0x22dc21080e8800b 0x13942f682550172 0x20ac1df86ad018e 0x4cc0b4832106b6))) (q (q (w 0x740318052807b 0x543a5803d017a 0x128c0b483410e9a 0x143aa887b191e) (w 0xefc1ad86ad1056 0x87c3a387530266 0x153401180010206 0x4944cf40018156)) (q (w 0x9bc05d8724800b 0x14e0f186271002 0x1d4c3ab874b0266 0x19940008231002a) (w 0x8c1df8845068e 0x15d2044c7470a0e 0x22dc1088257012a 0x78c39284fd001a)))) (q (q (q (w 0x323c27180150e96 0x1d5c3aa887b0266 0x1ab442282310ea6 0xd6c44b882b077e) (w 0x401180890e8e 0x25609984d88113 0x8ea04dc92f077d 0x15b40b782710a42)) (q (w 0x282055c023012a 0x1c8413885e10162 0xc24011852114de 0xf4428b83b48143) (w 0x6343a740b18d6e 0x84412b80b90166 0x18c058874d094e 0x1c24050816f03aa))) (q (q (w 0x2ac0ec81e11632 0x22400082310612 0x1d4c1ad882b0266 0x28600a874b0046) (w 0x84438484dd016d 0x9d40ec8b19040a 0x1cdc407855f005a 0x1d6c2c0809d1172)) (q (w 0x4118874b0142 0x199409980150112 0xd6c41583470dc2 0x252016c0230ea6) (w 0x236c2d5816f03b2 0x8c3a9802d0052 0x1d1c04480010612 0x15b4138818c805b))))) (q (q (q (q (w 0x543a7874b0143 0x1d540b48065153a 0x8c3a9813309fa 0x196044802d001e) (w 0x1d2c0ee81db18a1 0x16bc032801510f6 0x15340008231001e 0xb41df86ad0112)) (q (w 0x3e01187530266 0x8141288bdb0b01 0x2540b780150096 0xa4099835b1056) (w 0x84400988b680cb 0x5a4407825501d2 0x7743aa852f0b02 0x19400a8bdb0e96))) (q (q (w 0x1d4c099800f0b86 0x20ac04480010462 0x1d1c011802d06b6 0xb6081815e801f) (w 0xb42c0802f03e1 0xefc1ad88451056 0x1d1c01187530e96 0xbe00780150a0e)) (q (w 0x21ec01e802d0eb5 0x5410f87530eaa 0x3c3a3802f0046 0xbe06d807c805b) (w 0xd6c384882b04aa 0x1d2c09981e105f2 0xbb401180150ea6 0xb6016800f0e8e)))) (q (q (q (w 0xa407b893707e9 0x3c0818001005a 0xc240538004805b 0xc2002c02d0002) (w 0x1d5c29080dd14de 0xb4184804b11fe 0x5400080290a0e 0x252002c00f000a)) (q (w 0x8c002816f03a2 0x1d4c00a802d0e8e 0x167c008874c800b 0x1d743a584a312b6) (w 0x1b1c3ab875510f6 0x541df86b9068e 0x13f4031821f005a 0x1d1c01180050ea6))) (q (q (w 0xb400a81d1001e 0xf3c018400f8046 0x1d4c37481330eae 0x1ab40078029002a) (w 0x1d1c0168005077e 0x2ba000c0230002 0x24843a740058b0a 0x2e141ab875108ca)) (q (w 0x298c00080d50a46 0x2c4384400f8612 0x7540ec81e100c6 0x8c007816f012a) (w 0x299c04e400f8ea6 0xddc0a280450e9e 0x5bc290852306ae 0xc2400088cf03aa)))))) (q (q (q (q (q (w 0x3c3a683470cca 0x8c3a987c70d36 0x105a008c0150e96 0x36c4874027804e) (w 0x1d4c54e80270053 0x148453340278e9a 0x17e2016c30900aa 0x160458e82510422)) (q (w 0x9c3a7802d0e6e 0x44019806b00da 0x20ac05e800f0e9a 0xd6c347869b0d5a) (w 0x1d2c09987c7077e 0x5400080230ea6 0xb2c03c40018e8e 0x2f440181e303d6))) (q (q (w 0x1d743a587570266 0x199400a85070ea6 0x20ac1df8845068e 0x1d1c011800106b6) (w 0x1d5c203852e8003 0x211441580bd00a6 0xd1c1df835b0cca 0x4cc00a874b0a0e)) (q (w 0x1d1c00080230ea6 0x15c410888b68003 0x75400e858509ca 0xd041ad88970b16) (w 0x1ab4647813302d2 0x4c12a400f877e 0x20ac00e800f0bda 0xd041ad88970b16)))) (q (q (q (w 0x1ab4647813302d2 0xf341db400f877e 0x6e405087368023 0x2a741d1874f0a22) (w 0x3c03180110e9a 0x1d7443d86b90a9a 0x1d540b4831b077e 0x3e3a587530266)) (q (w 0xd5c1d183bb0121 0x78c4ad859f09fa 0x543a5800f0eae 0x1d7409981690636) (w 0x1b1c3a9875510f6 0x41df86b9068e 0x3a40b4400f8046 0x15b40ae804e8023))) (q (q (w 0x225c00681b90af2 0x5cc1ad86ab191e 0x195409980bd0022 0x4c2fc400d869e) (w 0x9cc40782550422 0x70c0f18b1d003a 0x195432180bd001a 0xd04008817b069e)) (q (w 0x5a41ad86ab191e 0x1d5443d80210266 0x8c00785c30ea6 0x2d22000c7470002) (w 0x199431381eb03c6 0x361a78643068e 0x3ea007c0471951 0x3e011800f1722))))) (q (q (q (q (w 0x1c22008c3ff0385 0x207c01c87210dc6 0x8436386650046 0x1a0c1a78643068e) (w 0x4e3ab8755073a 0xac008865d0ea1 0x1d2c12981e314d6 0x1d3400780150e9e)) (q (w 0x89c00087570026 0x4e011834f0c86 0x13cc1d68513024d 0x4a40db84d50a1e) (w 0x14940118755044e 0x10e200ec1d9188e 0x94410888b7016a 0x1cbc163801d038a))) (q (q (w 0xd3c32a864303be 0x10c3aa837911e6 0x8c00a874b03ba 0x160401782b3045e) (w 0x1cdc0ec8c4d0cfa 0x157c3848227007e 0x8c1a386650a5e 0x4c00080150e96)) (q (w 0x9c00e8254804f 0xde4479834f0caa 0x313433e82b30b02 0x89c01f873703b2) (w 0x10c297855f0e12 0x1d2c01183470cca 0x760098001002a 0x7fc093848f07e9)))) (q (q (q (w 0x8bc18c801d0e9a 0xacc0ec8709189a 0x19f439b874b0abe 0x10c01f80150a5e) (w 0x199411380010026 0x143a009c023068e 0x2c58e82111302 0x95405e82510a4a)) (q (w 0x7640dd81b9188e 0x19f439b874b0566 0x401f80150b02 0x23cc1a78655044e) (w 0x4c011875506f2 0x207c3718720803b 0x1d5c1a386650e96 0x9e00a802301a6))) (q (q (w 0x32016c01d0026 0x105c005824f0172 0x29bc1f487d70636 0xac39082690ea2) (w 0x94c40f880114d6 0x3c00a874f0e96 0x18c00e8757005a 0xe74332868f0026)) (q (w 0x89c0008023068e 0x7c297400b8e8e 0x3600580150e96 0x65c029824b0c49) (w 0x9a43328643112e 0x189c1ad809b04de 0x15e42b68347069e 0x170c260802303c6)))))))) (q (q (q (q (q (w 0x2c00a874b0a0e 0x3e00687570002 0x4e007800d004d 0x1972003c0ad000d) (w 0x11c029874f07fe 0x94c13486650c86 0x1d442b68347069e 0x3c0318013000e)) (q (w 0x1d2c006875703c6 0x2c00a85070046 0x15c2003c7470002 0x70c125816f14fa) (w 0x189c29285c50136 0x190c01b81e30236 0x2e1ad8897069e 0x8c3ae87570042))) (q (q (w 0x3600080070982 0x9c42b681d90719 0x543a584450e42 0x1454025400f8002) (w 0x1cbc1028bd7008a 0x255418882b303b2 0x19b413885e10ada 0x4e00a874b069e)) (q (w 0x13bc2ab81510e11 0x1c8200ec0150e96 0x4e277801305c2 0x1a3c009869f0ea1) (w 0x72009c74f073a 0x4c4878011035a 0x1d2c007874f00be 0xd3c321800d002a)))) (q (q (q (w 0x8c00080070eba 0xd1c002874a801b 0x34002c0150eb6 0x1ba006c0070eba) (w 0x8c06980150f7a 0xd3c33687570152 0x4a008c0070046 0x3c3a7805f0052)) (q (w 0x1c3ae802301a6 0x1400680110002 0x82006c0070eba 0x13043ab88c7006e) (w 0x34011800f8002 0x12008c0070eba 0x4008800580ee 0x1d740068023044e))) (q (q (w 0x18c3e2400d800e 0x1d2c037800b0106 0x8c1a7866d0982 0xdbc00080070eba) (w 0x2e3ab8015001a 0x1714029824b03dd 0xdc401811b0592 0x841a786430cda)) (q (w 0x10c43a7800b0ea2 0x3426080230eae 0x141c00080070eba 0x4238800c8017) (w 0x3421880008023 0x149416684668027 0x1d6c3a5858104ba 0x6240128594803b))))) (q (q (q (w 0x1c84362872f003a 0x150c45c875b08ba 0x1d44009874f079a 0x1d74006800b0022) (w 0x3c005c001000e 0x1401180070eba 0x8c3ae800b044e 0x63a380070002)) (q (w 0x2002c3730101 0x3dc0474001809a 0x1084120875d0b06 0x25a003c3470dc2) (w 0x30c406985b50776 0x78c08180f50f7a 0x190c1ce86830e96 0x1d5c1a386c7069e))) (w 0x2e3a680010046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,942112),(1,14698537099),(2,129207784562827),(3,707131669668626465),(4,2535583470432526721493883951562784),(5,9187559539625344630899),(10,193),(11,1040398040214986777),(12,1139547609016713330),(13,1116976278055739457),(17,46),(25,79170139185167),(26,98415552807026),(29,136902083805217),(32,864791192133828640),(36,1139547610761625714),(38,183),(40,544998782669348889),(43,1548467),(44,136903090765857),(45,16980238369),(46,9335173995468434366486),(48,16711680033),(51,1548459),(52,9335174030111171854543),(56,139104932946034),(57,76473745650166571523063922),(58,168229104672791),(61,139103388999794),(62,117659959230487),(63,16980091048),(67,139103993348269),(69,139100905734177),(70,124259243548786),(73,9335174024612271333490),(76,139098959618201),(79,113648177709826068980367414),(81,888878731603387024313852297264),(82,5132046386646391757549858316222511),(87,1855549574715285559),(95,1139528917520367730),(96,995415378846400626),(98,1116998272919207993),(100,9335106470618263584975),(104,4464621016031213133857),(122,12886179873),(124,8523413684433464639535),(126,517290348698313165347014244998052143661104),(133,292764765258981393),(135,13892821145),(141,508942495779250208),(145,139104597401805),(151,9335169526511544115314),(161,1040430481513177223),(164,2535600816102105108162437013962792),(190,138546586214456),(210,311),(217,15772475506),(230,129208120270962),(246,8670938105125499658439),(248,35738154893360),(254,936862535235231791),(270,1135043453257654375),(271,704545),(276,9335174026811630346354),(286,2821381867769768285201828621824797949308256370),(319,292759817054060569),(326,41875732783973988881666786822137716850),(330,1139547059394945169),(334,93696215596118192817561625),(341,1630361895557537869),(352,118211661160562),(359,1657386792527724592),(364,136905372205213),(369,139102651023520),(374,1761313),(375,626470505592070967449149177888),(384,1711436585662906428),(391,8634071641874446803142),(394,544983387359035417),(402,1139547609352339570),(406,117657945710647),(415,139104395911328),(418,1139534964968824946),(419,413),(423,432),(437,9335110967620418527346),(442,105563586494497),(446,1139527816330846322),(460,1085496718316396658),(461,1693422187489157176),(462,428),(478,1837530776011939919),(483,1139543212648104124),(510,1139547609620996210),(514,5132063720829772909830683879923826),(520,16980254908),(524,8671010155020405497970),(526,188022327492630),(528,68727597850680),(535,9335174030110165229682),(543,36574175471421784959795225),(555,1099002568590942322),(557,105563317993505),(559,1139534962686836850),(581,8855364976075572961327),(602,224308023312483),(603,9335169526511544615120),(646,508963937799495697),(652,129207314866290),(680,1139547608681250930),(694,35737886392352),(697,63779392602162),(701,1139547610090717298),(704,136352328237113),(726,563012083009585200),(730,13577884581332616077360),(731,13577938677313427013680),(742,963870386016804943),(743,13873068562588793446456),(752,292766964819165209),(769,255041945181199821217651351566),(782,3350817),(783,136349642924089),(792,218258695880776),(802,3186995),(808,945853786403782712),(822,3547457),(826,9335169526511544483992),(830,1116998272918454304),(839,3514711),(841,1017933926738837618),(852,235851083202582),(866,16174522521),(881,16979796113),(913,3408064),(923,1116998272918356000),(990,16711393425),(999,3449209),(1005,3383599),(1015,105563586428961),(1024,11806425149669892284448),(1033,13577348635934796931113),(1035,120410953343179),(1036,108208011521560239842902054),(1052,1040449725382910154),(1056,188030649032726),(1061,14228791503),(1063,3383607),(1064,60150102410084754279964678472482504744),(1065,14429692049),(1081,36574175471409690399072288),(1116,138555109056627),(1122,118211594018951),(1123,131957099831405),(1124,132505379938511),(1145,3416427),(1164,1810641),(1168,1761484),(1181,124259109585010),(1202,2040012),(1257,1842040971433844776),(1310,127008761258150),(1331,16711868620),(1346,1135039612953878729),(1376,15503081578),(1383,1058460275534569670),(1459,109411771653782901061181479),(1481,1080969473349263407),(1501,37783396502000237560561704),(1517,16980582641),(1525,1121516168144322706),(1539,1139539912234213546),(1540,1085496716705767594),(1560,136903157612701),(1592,139104933027954),(1599,126447528566823),(1603,9335110971468507898056),(1619,596757829619378413292138127536),(1625,120410953375858),(1628,9150548945242827260056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xb34180847901f9 0x1cbc371875d1172 0x1d2c0f183750fde 0x1bc4363834f0cda) (w 0x1d6c0008023068e 0x1c8404c817c801b 0x40c3a3858100a2 0x1d2c3ad80d1001a)) (q (w 0xe6a007c001043e 0xb3a008c75b0c3e 0x186431883bd0a56 0x1d420e40138c3a) (w 0x4c1f284210ae6 0xe7434786170c8a 0x3a009c3470d8e 0x1d5c3a6800b009a))) (q (q (w 0x43c07a80008017 0x16c02c875d0022 0xd1c370874b0016 0x122c3a3400b8002) (w 0x8c07a87bd009a 0x22e4009810c801f 0x3437180ef0eba 0x34406585b50a1a)) (q (w 0x3c3ad801b09be 0x1b1c3a581e30e9a 0x87c0118757068e 0x3600587530002) (w 0x3402d80590439 0x43ab800b0ea6 0x1d6c30f80068017 0x2c07a82d90d8a)))) (q (q (q (w 0x5400081030e96 0x6ca003c0710003 0x160c2e7400b8002 0x1f3c00589210246) (w 0x8c17688010cd2 0x3600380c50e96 0x14cc097807f0bb5 0x1464060800d0eae)) (q (w 0x1d6a006c0070002 0x1d2c3ab875310e6 0xdf414a400f818a 0x407a845b0116) (w 0x4433a800e8023 0x1c011800b001a 0x9c43a3400d809a 0x76c004400f8e42))) (q (q (w 0x4cc00dc56d0027 0x43a387530eba 0x2c3a58023001a 0x194a006c74b001e) (w 0x4cc18e82550d52 0x1f43de80c50ea6 0x3d43a3845b0e9a 0x2c00682ed043e)) (q (w 0xbba006c04d0046 0x2f6c3ad833f0956 0x9c4011811b0eae 0x1d6a007c7470e42) (w 0x1d4a00ecbdb002e 0x46c3ab801d0b9a 0x1d34011800f0e9e 0x3e3a3872104e2))))) (q (q (q (q (w 0x1ef43a98a851971 0x1cbc099811110a6 0x76c16683df0012 0x15b42f087090eae) (w 0x3c3ae810b0236 0x1c8413880230002 0x2104328400f8e8e 0xc541ce82050d1e)) (q (w 0x116c03e87bd0eb6 0x3c176821f01ea 0x1c843a5874704e2 0x36026800d0002) (w 0x8c0f182ed0ad9 0xb2c0998008801f 0x10b45678bea803b 0x8a41b582c11232))) (q (q (w 0x15c192401f8002 0x66000801f0032 0x7e1da81ed076d 0x7040b78c071241) (w 0x8c425801f00c6 0x200433287db086a 0x64062874b03c6 0x3402680230eae)) (q (w 0x28f40a180f88033 0x24ec0438c87064e 0x13401181cd08be 0xccc20c401f8002) (w 0x140438035024e 0x40e6801f00f6 0x1e44099843e800b 0x1c9c3b2878f0f16)))) (q (q (q (w 0x27c63f8254803f 0x1994334884f0f9e 0x31400f807d1002 0x6400387570e9e) (w 0x34002804d0046 0x1240338c08800f 0x66000853314ce 0xf1c00fc057017d)) (q (w 0x6425b83c91192 0x19d2002c0050002 0x34003800500d2 0x299c0498550800b) (w 0x3c3a540078002 0x1c02680c50eae 0x3e02b8550800f 0x12ec638845700e5))) (q (q (w 0x1e0008005000e 0x314011811b0e95 0x1e3ab8007009a 0x4464801f0821) (w 0x2940428ca68033 0x324171881706f6 0x6441c81fd076e 0x340028023065e)) (q (w 0x10b41874019800e 0x2324217857b07fa 0xd200fc001068a 0x32cc349823d118a) (w 0x232400f84050006 0x6425d8345011a 0x140068001000e 0x2594007805c8007)))))) (q (q (q (q (q (w 0x134001807d0e9e 0x46c3ab40058002 0x1d1c196875a800f 0xe0268003000a) (w 0xe00180610021 0x1c843a38271000d 0x1602680230e96 0x15b438481d90519)) (q (w 0x1c843a382710216 0x8c00283990e96 0xc000800d009a 0x9c400e85e0800b) (w 0x8c39087530eba 0x143a587470002 0x2d9a002c003009a 0x23cc00485c51776))) (q (q (w 0xd1c39181db015e 0x1d7439b867d04fe 0x1c843a38ac10eb6 0x31400180230982) (w 0x1d2c000804d000a 0x8c0098040800f 0x4cc004c7470002 0x1d1c3a9875b0eba)) (q (w 0x14062874b000e 0xe001804d0046 0x5c3a981a50539 0x1d1c01d875b0e42) (w 0x1340118003043e 0x162288003802a 0x1b8c38481e10e6e 0x1e011874b0006)))) (q (q (q (w 0x1d7400d84510b01 0x6cc3a98133000e 0x4011874b0e8e 0x1d4a006c04d0006) (w 0xcc5c983bb0c06 0x2c3de8c310e9a 0x87c081802300b2 0xc02686c50e8e)) (q (w 0x2062005c00d01ea 0x78c26f80a3021e 0x16043ab875b0266 0x1d2c0d987530eba) (w 0x1d1c36280990016 0x40c17680f5009a 0xc0008023001a 0x2bc2e288508017))) (q (q (w 0x4cc0db81db11e6 0x19f439183470256 0x8c3ae80090082 0x1d6c2c087470e96) (w 0xaaa004c00b0eaa 0x360a489d3096a 0x1600380050011 0x137c409800d03e1)) (q (w 0x16dc618875b0b02 0x16b447986c70776 0x231c0f18723068e 0x1d2c3aa875d0eae) (w 0x40c07a86c50132 0xc0008023000a 0xa804d0016 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h55 h59 h61 h79 h95 h108 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1228,(R Z2114 u97 97),Z3333⟩,⟨Z377,Z1412,(R u112 Z2358 112),Z3684⟩,⟨Z723,(R Z1631 u31 31),(R Z2696 u114 114),Z3883⟩,⟨(R Z1046 u17 17),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2183,Z3489⟩,⟨(R u65 Z446 65),(R u95 Z1474 95),(R u63 Z2396 63),Z3763⟩,⟨(R u82 Z906 82),Z1766,(R Z2751 u125 125),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1100,Z1969,Z3003,Z4121⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R u108 Z2257 108),Z3542⟩,⟨Z554,Z1508,Z2594,Z3813⟩,⟨Z952,(R u34 Z1802 34),Z2794,Z3959⟩,⟨(R (R Z1153 u31 31) u55 55),Z2021,(R (R Z3119 u123 123) u128 128),Z4166⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1379 95),(R Z2302 u61 61),Z3596⟩,⟨Z651,Z1546,Z2653,Z3858⟩,⟨(R u82 Z998 82),(R Z1875 u33 33),(R (R Z2909 u119 119) u128 128),Z4030⟩,⟨Z1190,Z2060,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1239,(R u34 Z2134 34),Z3341⟩,⟨Z402,Z1433,Z2363,Z3718⟩,⟨Z791,(R u95 Z1637 95),Z2710,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1059,(R u34 Z1922 34),Z2969,Z4069⟩⟩,⟨⟨Z146,(R Z1283 u81 81),(R (R Z2195 u44 44) u59 59),Z3496⟩,⟨(R u65 Z452 65),Z1479,(R u112 Z2476 112),Z3784⟩,⟨Z917,Z1779,Z2762,Z3930⟩,⟨(R u82 Z1109 82),(R Z1983 u55 55),(R Z3015 u114 114),Z4129⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R u112 (R u108 Z2262 108) 112),Z3560⟩,⟨(R Z563 u79 79),Z1513,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z963,(R u98 Z1828 98),(R Z2804 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1158,Z2043,(R Z3199 u61 61),Z1158⟩⟩,⟨⟨Z310,Z1395,(R Z2324 u111 111),Z3616⟩,⟨Z664,(R u127 (R u95 Z1588 95) 127),Z2665,Z3862⟩,⟨(R u82 Z1010 82),Z1886,Z2921,Z4040⟩,⟨Z1198,Z2076,(R u63 Z3269 63),Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,(R u98 Z2152 98),Z3445⟩,⟨Z406,Z1447,(R u112 Z2368 112),Z3724⟩,⟨(R u112 Z818 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2726 u55 55) u61 61),Z3903⟩,⟨(R Z1070 u81 81),(R u98 Z1938 98),(R Z2989 u50 50),Z4077⟩⟩,⟨⟨(R Z189 u66 66),Z1288,(R u108 Z2205 108),Z3517⟩,⟨Z512,(R Z1498 u125 125),Z2499,Z3800⟩,⟨Z934,Z1790,(R Z2779 u50 50),Z3944⟩,⟨(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3086,Z4156⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R u112 (R u108 Z2268 108) 112),Z3575⟩,⟨(R u108 Z611 108),Z1532,Z2624,Z3833⟩,⟨(R Z967 u81 81),(R u108 (R u98 Z1839 98) 108),(R Z2880 u55 55),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u95 Z1166 95),Z2047,Z3221,(R u95 Z1166 95)⟩⟩,⟨⟨Z333,Z1400,(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨Z678,(R u95 (R Z1600 u79 79) 95),Z2679,Z3873⟩,⟨Z1025,Z1893,(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨Z1215,Z2094,Z3318,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1260 u17 17),(R u98 Z2160 98),Z3471⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2374,Z3738⟩,⟨(R u112 Z823 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u18 Z1083 18),(R u98 Z1950 98),Z2995,Z4109⟩⟩,⟨⟨(R u1 Z205 1),Z1311,(R u108 Z2253 108),Z3536⟩,⟨Z528,Z1503,Z2525,Z3806⟩,⟨(R Z940 u17 17),(R Z1794 u97 97),Z2787,Z3951⟩,⟨Z1132,(R (R Z2010 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z4160⟩⟩,⟨⟨Z261,(R u95 Z1368 95),Z2283,Z3591⟩,⟨Z626,Z1539,(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨(R u18 Z981 18),Z1855,Z2898,(R (R Z3978 u15 15) u79 79)⟩,⟨Z1182,(R u112 Z2054 112),(R (R Z3226 u125 125) u128 128),Z1182⟩⟩,⟨⟨(R Z347 u79 79),Z1404,Z2348,Z3641⟩,⟨Z699,Z1623,Z2690,Z3879⟩,⟨Z1038,(R Z1901 u97 97),Z2958,Z4055⟩,⟨Z1224,Z2103,Z3325,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1229,(R Z2115 u97 97),Z3335⟩,⟨Z378,Z1413,(R u112 Z2359 112),Z3686⟩,⟨Z777,(R u95 Z1633 95),(R Z2697 u114 114),Z3884⟩,⟨(R Z1048 u17 17),(R u34 Z1911 34),Z2965,Z4064⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2185,Z3491⟩,⟨(R u65 Z447 65),(R u95 Z1475 95),(R u63 Z2399 63),Z3765⟩,⟨(R u82 Z907 82),(R Z1768 u33 33),(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨(R u82 Z1103 82),Z1971,Z3004,Z4123⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),(R u108 Z2258 108),Z3543⟩,⟨Z558,Z1509,Z2598,Z3817⟩,⟨Z953,(R u34 Z1811 34),Z2795,Z3960⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2039 112),Z3177,Z4167⟩⟩,⟨⟨Z300,(R u95 Z1384 95),Z2307,Z3613⟩,⟨Z653,Z1547,Z2654,Z3859⟩,⟨(R u82 Z1000 82),Z1880,(R (R Z2910 u119 119) u128 128),Z4034⟩,⟨Z1191,Z2064,(R u63 Z3265 63),Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1245,(R u108 (R u98 Z2145 98) 108),Z3397⟩,⟨Z403,Z1438,Z2364,Z3719⟩,⟨Z794,(R u95 Z1638 95),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z1064,(R u98 Z1932 98),Z2972,Z4073⟩⟩,⟨⟨Z158,(R Z1285 u81 81),(R Z2196 u59 59),Z3498⟩,⟨Z460,(R u95 Z1484 95),(R u112 (R u108 Z2479 108) 112),Z3787⟩,⟨Z922,Z1780,Z2767,Z3938⟩,⟨(R u82 Z1113 82),(R Z1984 u55 55),(R Z3016 u114 114),Z4131⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R u108 Z2265 108),Z3564⟩,⟨Z565,Z1515,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),(R Z2805 u114 114),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u95 Z1160 95),Z2044,(R Z3200 u61 61),(R u95 Z1160 95)⟩⟩,⟨⟨Z316,Z1397,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R Z665 u79 79),(R u127 (R u95 Z1592 95) 127),(R Z2671 u50 50),Z3864⟩,⟨(R u82 Z1011 82),Z1887,Z2922,Z4044⟩,⟨Z1200,Z2080,(R u63 Z3271 63),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1254,(R u108 (R u98 Z2154 98) 108),Z3456⟩,⟨(R u1 Z420 1),Z1452,(R u112 Z2369 112),Z3733⟩,⟨(R u112 Z819 112),(R u98 Z1735 98),Z2732,Z3906⟩,⟨Z1076,(R u98 Z1942 98),(R Z2991 u50 50),Z4078⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z515,Z1500,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3801⟩,⟨Z935,Z1791,Z2781,Z3945⟩,⟨(R u82 Z1121 82),(R Z2006 u111 111),Z3089,Z4157⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),(R u108 Z2269 108),Z3578⟩,⟨Z612,Z1533,(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z970,(R u108 (R u98 Z1840 98) 108),(R Z2881 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u95 Z1169 95),(R u112 Z2051 112),Z3223,(R u95 Z1169 95)⟩⟩,⟨⟨Z336,Z1401,Z2329,Z3633⟩,⟨Z690,Z1606,Z2680,Z3874⟩,⟨Z1027,Z1894,(R (R Z2935 u59 59) u61 61),Z4049⟩,⟨Z1217,Z2096,Z3319,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,(R u98 Z2163 98),Z3473⟩,⟨Z429,(R (R Z1470 u31 31) u61 61),Z2375,Z3739⟩,⟨(R Z824 u79 79),Z1746,(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u18 Z1087 18),Z1955,Z2997,Z4112⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R u112 (R u108 Z2254 108) 112),Z3538⟩,⟨Z532,Z1504,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨(R Z941 u17 17),(R Z1795 u97 97),Z2788,Z3955⟩,⟨Z1135,Z2011,(R (R Z3096 u44 44) u59 59),Z4161⟩⟩,⟨⟨Z262,(R u95 Z1372 95),(R Z2297 u61 61),Z3593⟩,⟨Z627,Z1541,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨(R u18 Z983 18),Z1866,Z2904,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1184,(R u112 Z2055 112),(R (R Z3227 u125 125) u128 128),Z1184⟩⟩,⟨⟨(R Z350 u79 79),Z1406,Z2349,Z3644⟩,⟨Z700,(R Z1628 u31 31),Z2691,Z3880⟩,⟨Z1039,(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z4059⟩,⟨Z1225,Z2106,Z3327,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R u34 Z2122 34),Z3337⟩,⟨Z387,Z1424,Z2361,Z3688⟩,⟨Z788,(R u95 Z1634 95),(R Z2699 u114 114),Z3885⟩,⟨Z1053,(R u34 Z1916 34),Z2966,Z4067⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R (R Z2191 u44 44) u59 59),Z3493⟩,⟨(R u65 Z449 65),(R u95 Z1476 95),(R u112 (R u108 Z2472 108) 112),Z3773⟩,⟨(R u82 Z910 82),Z1777,Z2753,Z3924⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),Z3010,Z4127⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),(R u108 Z2259 108),Z3553⟩,⟨(R Z560 u79 79),Z1510,Z2604,Z3823⟩,⟨Z961,(R u98 Z1826 98),Z2799,(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2040,Z3195,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z306,(R Z1391 u123 123),Z2320,Z3614⟩,⟨Z654,(R u127 (R u95 Z1583 95) 127),Z2656,Z3860⟩,⟨(R u82 Z1007 82),Z1881,(R Z2911 u128 128),Z4035⟩,⟨Z1192,Z2067,(R u63 Z3266 63),Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1247,(R u98 Z2148 98),Z3410⟩,⟨Z404,Z1441,Z2365,Z3721⟩,⟨(R (R Z799 u15 15) u48 48),(R u95 Z1640 95),(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨Z1065,(R u98 Z1936 98),Z2977,Z4074⟩⟩,⟨⟨Z159,(R Z1286 u81 81),(R u108 Z2198 108),Z3500⟩,⟨Z471,(R u95 Z1485 95),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3789⟩,⟨Z924,Z1782,Z2768,Z3939⟩,⟨(R u82 Z1114 82),Z1985,(R Z3017 u114 114),Z4153⟩⟩,⟨⟨(R u65 Z232 65),Z1344,(R u112 (R u108 Z2266 108) 112),Z3572⟩,⟨(R Z588 u44 44),Z1516,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R Z965 u81 81),(R u108 (R u98 Z1836 98) 108),Z2859,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1161,(R u112 Z2045 112),(R Z3201 u61 61),Z1161⟩⟩,⟨⟨Z319,Z1398,(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨(R Z670 u79 79),(R u127 (R u95 Z1594 95) 127),(R Z2673 u50 50),Z3866⟩,⟨Z1021,Z1888,Z2932,Z4045⟩,⟨Z1202,Z2091,(R u63 Z3273 63),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1256 u17 17),(R u108 (R u98 Z2157 98) 108),Z3458⟩,⟨(R u1 Z421 1),Z1453,(R u112 Z2370 112),Z3735⟩,⟨(R u112 Z821 112),(R u98 Z1736 98),Z2733,Z3908⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),Z2992,Z4104⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1299 18),(R u112 (R u108 Z2250 108) 112),Z3524⟩,⟨Z520,Z1501,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨Z936,Z1792,Z2782,Z3946⟩,⟨Z1129,(R (R Z2008 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),(R u108 Z2273 108),Z3579⟩,⟨Z618,Z1535,(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),(R Z2883 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u95 Z1172 95),(R u112 Z2052 112),(R (R Z3224 u125 125) u128 128),(R u95 Z1172 95)⟩⟩,⟨⟨Z342,Z1402,Z2335,Z3635⟩,⟨Z694,Z1617,Z2681,Z3875⟩,⟨Z1032,Z1898,(R (R Z2938 u59 59) u61 61),Z4050⟩,⟨Z1218,Z2100,Z3321,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,Z2170,Z3475⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),Z2380,Z3741⟩,⟨(R u18 Z890 18),Z1763,(R Z2749 u119 119),Z3916⟩,⟨(R u18 Z1089 18),Z1958,Z2998,Z4113⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),(R u112 (R u108 Z2255 108) 112),Z3539⟩,⟨Z542,Z1506,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3809⟩,⟨Z950,(R Z1796 u97 97),Z2789,Z3956⟩,⟨Z1141,Z2014,(R u108 Z3111 108),Z4163⟩⟩,⟨⟨(R Z294 u66 66),(R u95 Z1373 95),(R Z2299 u61 61),Z3594⟩,⟨Z628,Z1542,Z2647,Z3849⟩,⟨(R u18 Z985 18),Z1868,(R (R Z2906 u119 119) u128 128),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1187,Z2056,(R Z3229 u128 128),Z1187⟩⟩,⟨⟨(R Z351 u79 79),Z1407,(R u112 Z2356 112),Z3670⟩,⟨Z720,(R Z1629 u31 31),Z2692,Z3881⟩,⟨Z1043,Z1905,(R (R Z2960 u123 123) u125 125),Z4060⟩,⟨Z1226,Z2109,Z3328,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1236,(R u34 Z2125 34),Z3339⟩,⟨Z393,Z1429,Z2362,Z3716⟩,⟨Z789,(R u95 Z1635 95),Z2700,Z3886⟩,⟨Z1058,(R u34 Z1917 34),Z2968,Z4068⟩⟩,⟨⟨Z139,(R Z1282 u81 81),(R (R Z2193 u44 44) u59 59),Z3495⟩,⟨(R u65 Z450 65),Z1478,(R u112 (R u108 Z2474 108) 112),Z3774⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,Z2755,Z3925⟩,⟨(R u82 Z1108 82),(R Z1982 u55 55),(R Z3013 u114 114),Z4128⟩⟩,⟨⟨(R u65 Z226 65),Z1337,(R u112 (R u108 Z2261 108) 112),Z3559⟩,⟨(R Z561 u79 79),Z1512,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z962,(R u108 (R u98 Z1827 98) 108),(R Z2802 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u95 Z1157 95),(R u112 Z2042 112),(R Z3198 u61 61),(R u95 Z1157 95)⟩⟩,⟨⟨Z307,Z1394,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z663,(R u127 (R u95 Z1586 95) 127),Z2664,Z3861⟩,⟨(R u82 Z1009 82),Z1882,Z2912,Z4038⟩,⟨Z1197,Z2074,(R u63 Z3268 63),Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1248,(R u98 Z2151 98),Z3437⟩,⟨Z405,Z1446,(R u112 Z2367 112),Z3722⟩,⟨(R u112 Z816 112),(R Z1658 u128 128),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z1069,(R u98 Z1937 98),Z2978,Z4075⟩⟩,⟨⟨Z186,(R Z1287 u81 81),(R u108 Z2200 108),Z3505⟩,⟨(R Z509 u66 66),(R u95 Z1487 95),Z2488,Z3792⟩,⟨Z926,Z1789,(R Z2778 u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1115 82),Z1997,Z3071,Z4154⟩⟩,⟨⟨(R u65 Z233 65),Z1349,(R u112 (R u108 Z2267 108) 112),Z3574⟩,⟨(R Z590 u44 44),Z1530,Z2623,Z3832⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),Z2872,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u95 Z1163 95),(R u112 Z2046 112),Z3220,(R u95 Z1163 95)⟩⟩,⟨⟨Z330,Z1399,(R Z2327 u125 125),Z3620⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),Z2678,Z3868⟩,⟨Z1023,Z1892,(R (R Z2933 u59 59) u61 61),Z4046⟩,⟨Z1212,Z2093,Z3317,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1259 u17 17),(R u108 (R u98 Z2158 98) 108),Z3469⟩,⟨(R u1 Z423 1),Z1455,(R u112 Z2371 112),Z3737⟩,⟨(R u112 Z822 112),(R u98 Z1739 98),Z2736,Z3913⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),Z2994,Z4108⟩⟩,⟨⟨Z194,(R u18 Z1303 18),(R u108 Z2252 108),Z3531⟩,⟨Z522,Z1502,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3805⟩,⟨Z937,(R Z1793 u97 97),Z2783,Z3949⟩,⟨Z1130,(R (R Z2009 u111 111) u119 119),(R Z3093 u59 59),Z4159⟩⟩,⟨⟨Z249,(R (R Z1367 u31 31) u59 59),Z2276,Z3589⟩,⟨Z624,Z1536,(R Z2643 u119 119),Z3841⟩,⟨(R u18 Z972 18),Z1852,(R Z2884 u55 55),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1178 u119 119),Z2053,(R (R Z3225 u125 125) u128 128),(R Z1178 u119 119)⟩⟩,⟨⟨Z345,Z1403,Z2339,Z3639⟩,⟨Z695,Z1618,Z2682,Z3876⟩,⟨Z1037,(R Z1900 u97 97),Z2948,Z4053⟩,⟨Z1223,Z2102,Z3324,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1271,Z2181,Z3488⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3756⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1765,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨(R u18 Z1094 18),Z1959,Z3001,Z4114⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),(R u112 (R u108 Z2256 108) 112),Z3540⟩,⟨Z548,Z1507,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩,⟨Z951,(R u34 Z1800 34),Z2793,Z3957⟩,⟨(R (R Z1151 u31 31) u55 55),Z2017,(R u108 Z3117 108),Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1378 95),(R Z2300 u61 61),Z3595⟩,⟨(R Z640 u15 15),Z1545,Z2652,Z3854⟩,⟨(R u82 Z997 82),Z1872,(R (R Z2907 u119 119) u128 128),Z4019⟩,⟨Z1189,(R u112 Z2057 112),(R u63 Z3235 63),Z1189⟩⟩,⟨⟨Z353,Z1411,(R u112 Z2357 112),Z3680⟩,⟨Z722,(R Z1630 u31 31),(R Z2694 u114 114),Z3882⟩,⟨(R Z1044 u17 17),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨Z1227,(R Z2112 u97 97),Z3331,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
