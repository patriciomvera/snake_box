import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2573165 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123156980039726) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 5302214671) (lf 1666395641519816786)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 12617969311018801217558) (lf 2040033)) (node (lf 50029859676187) (lf 103366643826858) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 123705863954589) (lf 127008023044231) (lf 1080992019110232232) (lf 3441021))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 62128917192781) (lf 66528306159669)) (node (lf 116560313417877) (lf 1396146674501828630) (lf 53332287348761) (lf 3547567)) (node (lf 120407194820747) (lf 106115557187757) (lf 9298154428528259072156) (lf 3408215)) (node (lf 30239724216359) (lf 13490512009) (lf 129207784521898) (lf 1917034))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 120410953392339) (lf 2039929)) (node (lf 100615582834823) (lf 66524816023607) (lf 123709622493337) (lf 3195173)) (node (lf 121508719730837) (lf 1441187618913452064) (lf 1859683) (lf 3539297)) (node (lf 1035927981128999046) (lf 129206375243915) (lf 1135037413930401964) (lf 131951596797976))) (node (node (node (lf 112161730035853) (lf 126458199326806) (lf 112161730035853) (lf 112161730035853)) (lf 1080969475564863656) (lf 6241820693) (lf 1711436585663037532)) (node (lf 101715094462613) (lf 136901614280857) (lf 120960977617098) (lf 3408183)) (node (lf 87971601793166) (lf 14228750536) (lf 127558852821158) (lf 3506547)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 7584194609) (lf 100066161770526)))) (node (node (node (node (lf 1006706695) (lf 133052584837166) (lf 1006706695) (lf 1006706695)) (lf 3288702989) (lf 114912858300559) (lf 134706483716307)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 119311441748119) (lf 1843393)) (node (lf 32437673615371) (lf 1548349) (lf 139103053766869) (lf 3293509)) (node (lf 106113677893785) (lf 1646665) (lf 7315742819) (lf 1245208))) (node (node (node (lf 13355901063) (lf 117660227125306) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 132505178595529) (lf 13724918087124272185396)) (node (lf 30238247673863) (lf 100617327796375) (lf 66526426865689) (lf 3277077)) (node (lf 981871590655615114) (lf 103916399599773) (lf 1585320401323098192) (lf 3359067)) (node (lf 100617059377319) (lf 15638143177) (lf 68727060930605) (lf 2064508))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 35737416622121) (lf 119861130461395) (lf 1693419988130136120)) (node (lf 118208171532423) (lf 66524816023605) (lf 9150593986187843240136) (lf 3326245)) (node (lf 8117414157133615939724) (lf 12953559225) (lf 16242229475) (lf 3342691)) (node (lf 7046766631) (lf 129207314768011) (lf 925775) (lf 100066027552796))) (node (node (node (lf 43433863667727) (lf 138552827412566) (lf 43433863667727) (lf 43433863667727)) (lf 11289920813158069854226) (lf 16443416787) (lf 14020088509751603462204)) (node (lf 101715094462601) (lf 9150449853405299277976) (lf 120410617757850) (lf 3359035)) (node (lf 18144022470681) (lf 56630687899719) (lf 1908841) (lf 3252619)) (node (lf 102816082665643) (lf 13758980237) (lf 16175177961) (lf 117658348077086)))) (node (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 936862535504150670) (lf 134156727894226)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 118761685926038) (lf 3227907)) (node (lf 50031738707979) (lf 68723839311931) (lf 139103053766813) (lf 3342663)) (node (lf 1008911880453062808) (lf 5973352521) (lf 130307900334283) (lf 1490998))) (node (node (node (lf 109962438189190) (lf 128655343566906) (lf 109962438189190) (lf 109962438189190)) (lf 3154436111) (lf 1080987069898670280) (lf 139104664576213)) (node (lf 47832446984211) (lf 828762948696850582) (lf 123709622509781) (lf 3490077)) (node (lf 1286173) (lf 106115557073053) (lf 12986944727638820388896) (lf 3539291)) (node (lf 127005875314855) (lf 1663051) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 11216124826914795126824) (lf 1744981) (lf 16712114393)) (node (lf 963857191877664902) (lf 101717107974297) (lf 1558296054712647754) (lf 3244331)) (node (lf 17044242358287) (lf 12953526433) (lf 7047274567) (lf 3244397)) (node (lf 12416524455) (lf 1053962173398212746) (lf 876591) (lf 117658213859356))) (node (node (node (lf 113811198697611) (lf 131956025983066) (lf 113811198697611) (lf 113811198697611)) (lf 133603213615283) (lf 14564368533) (lf 16980484285)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 68725987057755) (lf 3522875)) (node (lf 53328528793625) (lf 127007486189767) (lf 13282160193960348811304) (lf 3449251)) (node (lf 129205167038635) (lf 15906611405) (lf 132507057660081) (lf 128653464518686)))) (node (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 1712209) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 16443220149) (lf 1777753) (lf 3326211)) (node (lf 102814874558603) (lf 68723839311925) (lf 139103053652125) (lf 3162451)) (node (lf 1482921) (lf 7047028745) (lf 129758144512202) (lf 1753174))) (node (node (node (lf 2885804043) (lf 113262583201856) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 63228026216531) (lf 1135043461982863572)) (node (lf 47832446984199) (lf 35737953558581) (lf 123709622509721) (lf 3440927)) (node (lf 121506572230805) (lf 9298023808193998979228) (lf 15101272273) (lf 3408225)) (node (lf 127005338427527) (lf 129206509478091) (lf 130307900154029) (lf 119856968712216))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 6241853525) (lf 136904835801273)) (node (lf 1253401) (lf 101717107875993) (lf 1558295504352788506) (lf 3162419)) (node (lf 88521357615255) (lf 178126521466952) (lf 128108608643239) (lf 3309935)) (node (lf 11879653513) (lf 7315497035) (lf 13503521123394619293742) (lf 128653330300956))) (node (node (node (lf 113811198828687) (lf 128657893703776) (lf 113811198828687) (lf 113811198828687)) (lf 133053390684339) (lf 9003002018649834406036) (lf 2072817)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 68725718605853) (lf 3440961)) (node (lf 53330676293661) (lf 127007083520135) (lf 136904835915977) (lf 3219847)) (node (lf 129205167022219) (lf 5436465227) (lf 16174948529) (lf 105564793733166))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 5302181903) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (lf 3825639445) (lf 1540279456911474710) (lf 2040001)) (node (lf 50031738724379) (lf 103366643826842) (lf 123709890978005) (lf 3195205)) (node (lf 106113677910169) (lf 963883583378350214) (lf 1117020816129196200) (lf 3506557))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 26941189349415) (lf 123709085573325) (lf 68727329415221)) (node (lf 1237015) (lf 1396146674501730326) (lf 66526426882121) (lf 3383707)) (node (lf 120409073901723) (lf 106115557187741) (lf 9298167940976408625308) (lf 3424599)) (node (lf 56628540153895) (lf 14564335817) (lf 1941613) (lf 1966192))) (node (node (node (lf 9597722763) (lf 128655746220096) (lf 9597722763) (lf 9597722763)) (lf 96218677297294) (lf 133605092925651) (lf 66528305946681)) (node (lf 118207768879239) (lf 66524279136297) (lf 136903762026649) (lf 3227941)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 194620672491619) (lf 3162467)) (node (lf 1035927981531652230) (lf 129207314800843) (lf 1135039063399170220) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 7852433429) (lf 1711436585663037500)) (node (lf 119307280507029) (lf 106115288604825) (lf 990912328639266970) (lf 3424567)) (node (lf 87971601760398) (lf 1630279) (lf 1044962122311188646) (lf 3539315)) (node (lf 1400875) (lf 14027432139) (lf 7584161873) (lf 102265185058846)))) (node (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 114912858267791) (lf 134706483716275)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 119311441649815) (lf 1135043461647171776)) (node (lf 50029859659787) (lf 35738222026805) (lf 121510733455517) (lf 3342661)) (node (lf 123705863938201) (lf 5436416071) (lf 7315742795) (lf 1277980))) (node (node (node (lf 13356032135) (lf 119859250413626) (lf 13356032135) (lf 13356032135)) (lf 3288719375) (lf 132506252353743) (lf 13724936101522781667380)) (node (lf 47832447000599) (lf 828762948696850582) (lf 66526963769417) (lf 3375385)) (node (lf 981886983952629915) (lf 139100906021037) (lf 1585320401323098144) (lf 3391835)) (node (lf 96218610196615) (lf 14564270217) (lf 68726792233005) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 62126769446959) (lf 133055269994707) (lf 1693419987324829752)) (node (lf 118209782210711) (lf 66524816023593) (lf 8265118743802991411352) (lf 3162407)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 16242262243) (lf 3211625)) (node (lf 3825606697) (lf 981897982156300426) (lf 925743) (lf 102265050841116))) (node (node (node (lf 9961593105863866925062) (lf 123159932829786) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11289920815357093109778) (lf 14295916693) (lf 16980549869)) (node (lf 119307280507017) (lf 1531963) (lf 1810525) (lf 3391803)) (node (lf 35736342749213) (lf 56630687948871) (lf 66528037642343) (lf 3375481)) (node (lf 96218878664843) (lf 14832771277) (lf 132507057856721) (lf 119857371365406)))) (node (node (node (node (lf 2617434119) (lf 113261912113206) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 114363102478478) (lf 134156727894194)) (node (node (lf 5570453523) (lf 138554169589866) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 972895731106496662) (lf 3260675)) (node (lf 87421711769739) (lf 68723570860085) (lf 123709890928797) (lf 3162443)) (node (lf 368681) (lf 7047094345) (lf 130307900334251) (lf 1523770))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 1080987069898653896) (lf 139104664576181)) (node (lf 30238650327047) (lf 101167352037526) (lf 136903762043093) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 15101305049) (lf 3244381)) (node (lf 127004935774343) (lf 58829979639883) (lf 132507057873069) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 106114751783085) (lf 5973385299) (lf 16712114361)) (node (lf 963870386419859607) (lf 136901614297269) (lf 12765561280206010400794) (lf 3309867)) (node (lf 1288047087694594070) (lf 12953460897) (lf 7047274535) (lf 3309933)) (node (lf 11342766217) (lf 1679437) (lf 843855) (lf 119857237147676))) (node (node (node (lf 96217938911367) (lf 136354072559706) (lf 96217938911367) (lf 96217938911367)) (lf 133603213631667) (lf 16443482325) (lf 139104664395965)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 53332555816989) (lf 3350935)) (node (lf 53330676293663) (lf 113812943986823) (lf 136905372803303) (lf 3506553)) (node (lf 102816082649227) (lf 15906480269) (lf 16175145169) (lf 131951999451166)))) (node (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 53331750412365) (lf 2007157)) (node (node (lf 117108525703317) (lf 138555109113976) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3350935)) (node (lf 120407060603019) (lf 68723839311917) (lf 9298167940976811344076) (lf 3277139)) (node (lf 1482925) (lf 14027399367) (lf 129758144512170) (lf 1785946))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 63227757748243) (lf 1117027414004367540)) (node (lf 87421443301511) (lf 66524279136309) (lf 136903762043081) (lf 3490079)) (node (lf 121506572230797) (lf 1581121) (lf 15101272225) (lf 3440993)) (node (lf 127005875298439) (lf 113813212455051) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 112710479093899) (lf 138552290541646) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607919) (lf 7852466261) (lf 1121530463204868280)) (node (lf 48932092846101) (lf 136901614297257) (lf 121510733439179) (lf 3277107)) (node (lf 88521357615247) (lf 1679561) (lf 128108608413863) (lf 3359091)) (node (lf 15637815465) (lf 6241787981) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 783713206178758790) (lf 131956428636256) (lf 783713206178758790) (lf 783713206178758790)) (lf 133053390700723) (lf 1761367) (lf 2072801)) (node (lf 1269787) (lf 103916399583387) (lf 68725987057749) (lf 3506497)) (node (lf 53330676293657) (lf 127008023109831) (lf 136904835915945) (lf 3375485)) (node (lf 837765199746654346) (lf 5436465223) (lf 1085497268139327664) (lf 113261375242286))))) (node (node (node (node (node (lf 1130630) (lf 128654538260526) (lf 1130630) (lf 1130630)) (lf 4094009387) (lf 12322785372643846045710) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 131956831289446) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 1540279456911376406) (lf 1974497)) (node (lf 32437673615379) (lf 103366643761306) (lf 123709890977997) (lf 3227973)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 1117024664621220008) (lf 3539325))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (lf 3288719403) (lf 132505178595533) (lf 68727597867093)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 66526426882073) (lf 3244303)) (node (lf 120409073868939) (lf 103916399665309) (lf 1843297) (lf 3490135)) (node (lf 30239724199943) (lf 15638077641) (lf 68727060930667) (lf 1982578))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 133605361361107) (lf 1693419988130267224)) (node (lf 118209782161559) (lf 66524279136281) (lf 123709622395033) (lf 3260709)) (node (lf 8117288054694580748428) (lf 1441187618644951072) (lf 133606435250403) (lf 3228003)) (node (lf 3288670247) (lf 120410416439435) (lf 925803) (lf 138548666662936))) (node (node (node (lf 43432789794827) (lf 131955757547606) (lf 43432789794827) (lf 43432789794827)) (lf 63225878470707) (lf 14564368595) (lf 1711436585662906428)) (node (lf 88520954929289) (lf 7084382990303170461848) (lf 120960977617050) (lf 3506487)) (node (lf 87421510402190) (lf 47834058006599) (lf 127558852591782) (lf 3309941)) (node (lf 32438747504683) (lf 14832738507) (lf 7584161841) (lf 105563719991326)))) (node (node (node (node (lf 1543626759) (lf 138550143057966) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 113813078204559) (lf 134706483585203)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 118211661586583) (lf 3162371)) (node (lf 50031738740763) (lf 35738222026797) (lf 139103053766861) (lf 3162439)) (node (lf 1008911880453079196) (lf 5973286983) (lf 7315742763) (lf 1294366))) (node (node (node (lf 7305658333200028598407) (lf 123157785346106) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154468903) (lf 1080978823360118984) (lf 139104933028083)) (node (lf 30238650327059) (lf 101167352135846) (lf 66526963769369) (lf 3490073)) (node (lf 981886983818403978) (lf 139100906021021) (lf 1585320401323032608) (lf 3440987)) (node (lf 127005338443943) (lf 15638012041) (lf 13429734148749316948012) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 133055538430163) (lf 13872496542763149099064)) (node (lf 118209782145159) (lf 66524816023577) (lf 9150593986187708924056) (lf 3309863)) (node (lf 8117414157133615890572) (lf 12953559201) (lf 1892455) (lf 3309929)) (node (lf 7046832169) (lf 1053955576194228362) (lf 876647) (lf 105563585773596))) (node (node (node (lf 96217938911371) (lf 126458467762266) (lf 96217938911371) (lf 96217938911371)) (lf 102816619602099) (lf 14832836821) (lf 16980549821)) (node (lf 119309428007063) (lf 33539064487963) (lf 53332555817045) (lf 3440955)) (node (lf 53328528793629) (lf 12027736546106405347334) (lf 66527500755017) (lf 3408249)) (node (lf 129204361732267) (lf 15906513101) (lf 16175177937) (lf 123155906297886)))) (node (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 114363102445710) (lf 134156727763122)) (node (node (lf 10182981059645284720658) (lf 133057014022256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443187381) (lf 118761685827734) (lf 3285391)) (node (lf 102815008792731) (lf 68723570860077) (lf 123709890863261) (lf 3342667)) (node (lf 160532187676712) (lf 5436416009) (lf 130307900137643) (lf 1572928))) (node (node (node (lf 1006739467) (lf 136351925076026) (lf 1006739467) (lf 1006739467)) (lf 97318524510351) (lf 1728595) (lf 134706483601589)) (node (lf 47830836371463) (lf 100617260679318) (lf 119311441764505) (lf 3359007)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 15101305041) (lf 3318163)) (node (lf 100617059360903) (lf 12175328513094859710474) (lf 139104127639757) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 132503030849709) (lf 6241820755) (lf 16712016089)) (node (lf 963870386017198214) (lf 106115288719529) (lf 1558296054712647706) (lf 3326251)) (node (lf 1288047087694594062) (lf 869298094524989600) (lf 6913024071) (lf 3342701)) (node (lf 15637749927) (lf 5436448843) (lf 843823) (lf 123155772080156))) (node (node (node (lf 113810124955783) (lf 138553095848026) (lf 113810124955783) (lf 113810124955783)) (lf 102266796671155) (lf 14832803989) (lf 1139544861982818492)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 68725718605909) (lf 3375425)) (node (lf 35736342732825) (lf 127008023060679) (lf 132506789404873) (lf 3539321)) (node (lf 129205167055019) (lf 8707854109071898132620) (lf 16175145137) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 53331750412361) (lf 68727597867123)) (node (lf 117110136348821) (lf 1499191) (lf 53332287348809) (lf 3449251)) (node (lf 120409073885339) (lf 68723839311901) (lf 9298167940976811344028) (lf 3342675)) (node (lf 12081004712) (lf 14564270279) (lf 1062978719843958954) (lf 1835104))) (node (node (node (lf 2885902347) (lf 119859653066816) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 12470404365078758055954) (lf 1135041812513849524)) (node (lf 100615985504407) (lf 35737953558569) (lf 119311441666201) (lf 3522847)) (node (lf 121508719730843) (lf 35738222010417) (lf 15101206689) (lf 3490145)) (node (lf 819750800968704134) (lf 129207314784459) (lf 1135039063399416012) (lf 126454038577176))) (node (node (node (lf 94568470126730) (lf 119861129461846) (lf 94568470126730) (lf 94568470126730)) (lf 1080969475564880044) (lf 5973385237) (lf 2072701)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 121510733439131) (lf 3309875)) (node (lf 87421577519247) (lf 1745097) (lf 127008828350631) (lf 3391859)) (node (lf 15637881001) (lf 7315529805) (lf 7584194665) (lf 136349911810076))) (node (node (node (lf 927828394254614662) (lf 133055940280416) (lf 927828394254614662) (lf 927828394254614662)) (lf 1482805) (lf 48934106587159) (lf 2072769)) (node (lf 17044376608779) (lf 102816351084699) (lf 68725987057741) (lf 3522881)) (node (lf 88521357631641) (lf 118211393151111) (lf 1117024664621465800) (lf 3391869)) (node (lf 1053937981860438154) (lf 5436465167) (lf 1990771) (lf 117659421818926))))) (node (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 5570207763) (lf 133056342933606) (lf 5570207763) (lf 5570207763)) (lf 7852171285) (lf 1540278906820018198) (lf 1974465)) (node (lf 50029859659795) (lf 102816283967642) (lf 123709890977949) (lf 3260741)) (node (lf 123708011454623) (lf 1035945575462789254) (lf 1925227) (lf 3383707))) (node (node (node (lf 11208417415) (lf 113262180548666) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 123709085573321) (lf 68727597867061)) (node (lf 47830836387863) (lf 101717107957911) (lf 66526963769429) (lf 3178773)) (node (lf 837756402579759242) (lf 139100906021045) (lf 53332555800657) (lf 3539287)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 68726792478765) (lf 2031736))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 35737416622125) (lf 133605361377491) (lf 1693419988130267192)) (node (lf 100615985488007) (lf 35737953542169) (lf 136903761928345) (lf 3309861)) (node (lf 8117414157133615939732) (lf 11806208974138999439392) (lf 15705358563) (lf 3309923)) (node (lf 3825541159) (lf 129206509461643) (lf 925799) (lf 86871887822876))) (node (node (node (lf 43432789794823) (lf 136353804124246) (lf 43432789794823) (lf 43432789794823)) (lf 63225610002451) (lf 14832804051) (lf 1711436585126035516)) (node (lf 119307817394327) (lf 9150449853405433594024) (lf 120960977551514) (lf 3522871)) (node (lf 1318945) (lf 43435608825863) (lf 127008761233574) (lf 3342709)) (node (lf 10994736874783114616842) (lf 15906480331) (lf 7583965233) (lf 113260301500446)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 118761685926086) (lf 3187075)) (node (lf 50031738707987) (lf 35738222026781) (lf 121510733389981) (lf 3211591)) (node (lf 1008911880453079192) (lf 7047028807) (lf 59930564976683) (lf 1425454))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 3154468879) (lf 1080987069898670284) (lf 136905641320629)) (node (lf 47830836371475) (lf 101167352135830) (lf 66526426767385) (lf 3522841)) (node (lf 981886983952621706) (lf 106115557138589) (lf 1585320401054597152) (lf 3490139)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 62126769446953) (lf 133055538446547) (lf 16712114409)) (node (lf 819742003801809030) (lf 106115288719541) (lf 1794139) (lf 3326247)) (node (lf 1302559) (lf 12953526449) (lf 57731273482279) (lf 3342697)) (node (lf 11879653543) (lf 1053962173263995018) (lf 876623) (lf 113260167282716))) (node (node (node (lf 113810124955787) (lf 128657491050586) (lf 113810124955787) (lf 113810124955787)) (lf 133602945179827) (lf 16443449557) (lf 16980484317)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 53332555817037) (lf 3506491)) (node (lf 35736342749209) (lf 118211393167559) (lf 66527500754985) (lf 3424633)) (node (lf 102815948431499) (lf 14027432077) (lf 16175177905) (lf 126454441230366)))) (node (node (node (node (lf 4765048839) (lf 119858981978166) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 113813011087502) (lf 1099011914909499570)) (node (node (lf 10182981059645553156114) (lf 136355548954736) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058197) (lf 118211594469526) (lf 3293443)) (node (lf 120407194837147) (lf 68723570860061) (lf 139103053717661) (lf 3359055)) (node (lf 1417385) (lf 7047159881) (lf 129207851638955) (lf 1687630))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 63227757764691) (lf 136905641074869)) (node (lf 47832447049751) (lf 1515577) (lf 123709622509769) (lf 3408159)) (node (lf 103914386186389) (lf 9298023808194401697964) (lf 15101304993) (lf 3375457)) (node (lf 127005875364007) (lf 120410416455883) (lf 139104127639725) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 133054732320846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783081) (lf 7852433491) (lf 16712016057)) (node (lf 963870386419851398) (lf 106115288719513) (lf 1558296054712582170) (lf 3211569)) (node (lf 1288047087694561294) (lf 630857) (lf 128108608643271) (lf 3285391)) (node (lf 12416589993) (lf 6241755211) (lf 647215) (lf 126454307012636))) (node (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 133053122248883) (lf 16443416725) (lf 2072825)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 68725718605901) (lf 3408193)) (node (lf 53328528777241) (lf 118210990497927) (lf 132506789404841) (lf 3187075)) (node (lf 129204361715851) (lf 1695823) (lf 132506789224625) (lf 138549069316126)))) (node (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 62128917192783) (lf 66528306159701)) (node (lf 116560313385109) (lf 1396146674501828646) (lf 66526963769431) (lf 3514795)) (node (lf 102815008776331) (lf 106115557187765) (lf 9298167940976811278492) (lf 3359063)) (node (lf 1368103) (lf 15638012103) (lf 129758144315562) (lf 1884262))) (node (node (node (lf 5033385995) (lf 123158187999296) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 12470512453668838203410) (lf 1135043461982617780)) (node (lf 118208171548823) (lf 35737953558553) (lf 136903762043033) (lf 3178789)) (node (lf 121506840682637) (lf 1441187618913452080) (lf 1013430876934635680) (lf 3514795)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 1135039063399415980) (lf 128653061865496))) (node (node (node (lf 112161729912970) (lf 123159664394326) (lf 112161729912970) (lf 112161729912970)) (lf 1080969475564880040) (lf 7852499029) (lf 68727329235005)) (node (lf 84628054252200188107210760) (lf 106115288703129) (lf 120410684874907) (lf 3359031)) (node (lf 87971601793174) (lf 1745101) (lf 127558852821190) (lf 3424627)) (node (lf 15637749897) (lf 5436448781) (lf 7584194641) (lf 138548935098396))) (node (node (node (lf 927837190347636870) (lf 136354475212896) (lf 927837190347636870) (lf 927837190347636870)) (lf 3825639475) (lf 1540279456911474758) (lf 2040049)) (node (lf 32437673631771) (lf 846779546229620890) (lf 68725987057693) (lf 3547567)) (node (lf 106113677910173) (lf 127007486173319) (lf 1117024664621465768) (lf 3416479)) (node (lf 1053944578930204810) (lf 5302214727) (lf 64329148424243) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22763c7824b0f29 0x227e2e385c910a1 0xee4450c3a306c1 0x104a451c417082a) (w 0xe6c20948a58832 0x30c00248a7882e 0xd841b784951153 0x200a455c3c70772)) (q (w 0x201a456c8850b96 0x22b645685c70baa 0x1bd4457c7870d69 0x22b2459c1531163) (w 0xdec33c800503ee 0xd841dc859f06fa 0x22d6335863106de 0x22de43b856b10fd))) (q (q (w 0x1bd245cc4ad0f79 0x12b43e048bb8f0e 0x54a45ec89710f6 0x13403d48bf821a) (w 0x1bf635086fc9183 0x12b43c448c3868a 0x222445c8876918b 0xd1434f86fa9173)) (q (w 0x1dc43b748c78d76 0x1e9a465c6f91193 0x22ac3ce88c5918a 0x22d424786090b32) (w 0x19ac33d86770932 0x43441648b58c62 0x123c1d184cc919b 0x19dc2cc840f0c12)))) (q (q (q (w 0x233e318866b0cf6 0x12468c5450abd 0x105424a88d38042 0x1e7246ac3a50752) (w 0x1342cf48d78cf6 0xd8400283b911b3 0x125c25e88a30186 0x12f41b048db891e)) (q (w 0x16641dc88ab097b 0x18c433588db0c12 0x228c03b88ac9157 0x23763b8873a91b7) (w 0x238629788df8ede 0xb040b988e38c92 0x239644b881f0fe6 0x1e34473c1730a5d))) (q (q (w 0xb3432648e98e76 0x19363f787ad0ad6 0x20ba475c56b0c89 0x23ac476c86d021a) (w 0x1ad40a980fb0606 0x5cc47387370d46 0x23a434e876f0c9a 0xebc20c88e50f4e)) (q (w 0x28c00d80cd0192 0x183400288db092a 0x19b433c86770c36 0x157c1e188d7116a) (w 0x18c41dc836111aa 0xebe45588cf078e 0x123c24b88d31145 0xf1c31883af0c9b))))) (q (q (q (q (w 0x1cda1d7c8ab119e 0x1dbe0ab86b5915e 0x1daa451c5c70fe5 0x182432648b58f0e) (w 0x22ac46783c7075e 0x1e1c39b43af8c62 0x1ba63c386e88c9b 0x171c3d148ab8e6e)) (q (w 0x19e446ac79f119f 0x21da46dc37b11af 0xeba472c87b0b8e 0x8c00243af91b6) (w 0x157c1d2841511b7 0x1ff2474c3710ace 0x7540ce81ed0b96 0x23ae1b885670abe))) (q (q (w 0x23ac477c5c710c1 0x166c33c88650c66 0x166431883b906c2 0x1b7a475c66b075e) (w 0xf0c27048b5916a 0x23ac2a288ee91e3 0xebe33c83af10ca 0x1612475c2b7055d)) (q (w 0x7542c248ef874a 0x1e8247ac3a511e7 0x8420a43af875e 0x23e6027800491ef) (w 0x105447dc3e31141 0x23fe1fa836091fb 0xe1a480c3bb06c1 0x1514481c417114e)))) (q (q (q (w 0xf1c2cf8599009a 0xdfc46a49058006 0x11ec48280050cf2 0x1a8435e49078cd6) (w 0x24260fa82428d7b 0xc02485c273055d 0x23a42c2490d84e6 0x15142af856703aa)) (q (w 0x19e433b890711ae 0xebc23d87a1120a 0x92c1a243af8cd6 0x241605b88be91d3) (w 0x702483c30f0fb5 0x243e11f8243039e 0x2222488c0a3055d 0xebc3ca49138b8e))) (q (q (w 0x30c24a43af8cfa 0x17142e68884922b 0x24660868154922f 0x23f420b491b82e6) (w 0x105c02584e691fb 0x774156491d878a 0x1e7248fc1b10aca 0x5f43e8492182e6)) (q (w 0x12b442e87b709e6 0x59c297852d093e 0x24960dc85649247 0x1afc36cc7770db1) (w 0x592493c19504d2 0xb0414f49298196 0x24b6188833e9257 0x1252497c2950c7d)))))) (q (q (q (q (q (w 0xd82498c39b0746 0x24ce1cd8385084a 0x24d611f804f0b3d 0x24de0f682550b66) (w 0x24e60b880a502ad 0x1bd249dc28904e9 0xd04177893d8dd2 0x58a49fc1730622)) (q (w 0x119447d4187830e 0x1ccc3b4870491f7 0x1582280c50106b2 0x22c40ab4705836e) (w 0xb7c0ce47338686 0x1df43bf87389283 0x251605f81629287 0x5824a3c0bf02bd))) (q (q (w 0x1b4002494980f2 0x1dea406c80d1297 0x1cfc39e494d8d46 0x14b44a7c6fb0e7b) (w 0x1a7634e86e292a3 0x1ad429646e38546 0x1df43bf86f692a7 0x124abc34312ab)) (q (w 0x46400249598236 0x25763c3872892b7 0x1a7c377495f8e6e 0x258e3bf86ea92c3) (w 0x258439749658d6e 0x259e4ae877a92c3 0x124b4c9510685 0x1d5c362496b8226)))) (q (q (q (w 0x25604a81950d52 0xd644b6c69b0e15 0x109c1b0496f8d92 0x25ce1bd840e92e3) (w 0x25024b8c50512e1 0xedc273494185c6 0x12d425e49758a1a 0x25de223848e897b)) (q (w 0x25e6002806f109d 0x20024bdc06f0009 0xd824bec84f00f2 0x484002497f8846) (w 0x260e3c386de9303 0x1bd24c2c8cb0c91 0x262615189879306 0x1b924c5c26305e1))) (q (q (w 0x1aec151898d8d3e 0x26463b88722931f 0x265624289938d72 0x1dac38fc7870e3d) (w 0x266634e86b8932f 0xd824cdc1b70569 0x127c410450d8a1a 0x1cda4cec819102a)) (q (w 0x1dfc3be499f8e3e 0x1a7e34f86ba8efb 0x21fa35dc1d50339 0x268640c883f0582) (w 0x47c4d1c06f02c1 0x269e129819c934b 0x1b6a4d4c079047d 0x1a56362826b0d2a))))) (q (q (q (q (w 0x1f9a362c70106b1 0x20e24d5c7f30b92 0x1b224d6c8450b92 0x90a34dc1950d36) (w 0xf1427346c980e2 0x26c60368160935f 0xc024d3c257134d 0xd0a4d9c30300a2)) (q (w 0x48c0b249b5929e 0x26e60f98004936f 0x8f24ddc11f0009 0x1b40b249bd83ea) (w 0x167a4e0c11f137f 0x1e40b249c383ea 0x271e4b186e0938b 0x124e4c2a505e2))) (q (q (w 0x18b430949cb878a 0x27362a2859a8c5b 0x1caa38bc7870e2d 0x274639089cf8efe) (w 0x274e0d685770ac9 0xa5c23a81410141 0x103c027807a93ab 0xf1427049d7882a)) (q (w 0x1fcc2e287f093b3 0x27760db856493b7 0x1544efc1b70485 0x1c420a8413070e) (w 0x1fbc2e987e693c3 0x221c21c886c93c7 0x1f9c2e787f093cb 0xc4418787de93cf)))) (q (q (q (w 0x20bc18787d693d3 0x27b60f9824293d7 0x27be3ec831d1125 0x1fe44f8c5d71071) (w 0x27ce46381568ff3 0x21aa4fac28d0141 0x8fa4fbc7d50202 0x27ee03889f983e6)) (q (w 0x16ee21285bb0bf5 0x27f62e685c71119 0x105c1d183e30865 0x174440349ff882a) (w 0x17144024807911a 0x152a402c8070b96 0x202a403c0530b3e 0x21e2405c7fd093e))) (q (q (w 0x280e4008a018ba2 0x1f5444084f910d5 0x84410d859e940b 0x28261f685c2940f) (w 0x282e1ae835f0865 0x1052506c0290009 0x9dc1804a0f86fe 0x1d7e3b8875e9423)) (q (w 0xf8c1e747718dda 0x285620a84171427 0x1bd43c3c7870eb5 0x28660be815e942f) (w 0x66c1734a1b817e 0xf941e64a1d832e 0xb250fc4e509d2 0x1d4002402d86fa))))))) (q (q (q (q (q (q (w 0x19944aa83409443 0x289622083609447 0x289e3ae877f0dc1 0x19943adc94d0eb5) (w 0x14c646f8530929b 0x124bdc07512f5 0x106420a4a298192 0xa2414883029457)) (q (w 0x28be3be876c945b 0xbc2518c20f0339 0x672519c341127a 0x90c0f48a3583ae) (w 0x8440fe4a378482 0x1a3251cc303060e 0x187c3244a3b8eee 0x28f625686488c3f))) (q (q (w 0x1d7251fc61d0fe9 0x1c4002475d8efe 0x282521c0771483 0xeac0184a4588e2) (w 0x224416088428757 0x28fe51f87f6948f 0x1a36347868d0001 0x1052347c0c70009)) (q (w 0x18743024a498052 0xa8c45a864a9497 0x293e10781fe949b 0x902528c2590339) (w 0x148a527c243149e 0xc940ce4a5388ce 0xafc16087c294ab 0x296649e82f294af)))) (q (q (q (w 0xafc4074a5b8682 0x297e145827694bb 0x1bc2530c42906c1 0x187433246a18d42) (w 0x28f61628a3c8de3 0x592298c4ad0a62 0x1ba43bd4a638146 0x299e03a816294cb)) (q (w 0x29a602880530b41 0x268416281830f75 0x105a535c87f053a 0xd1441f4a6d8786) (w 0x13402785a094df 0x29ce46f864a94e3 0x90a53ac5af0b35 0xb253bc19f03c6))) (q (q (w 0xa7a016c1cf03b2 0xb043f24a79938e 0x29f61be800494f7 0x58253fc0730009) (w 0x7ea540c051009a 0x14242864a8380a2 0x8fa286c4e10a13 0x8fa542c211042a)) (q (w 0xa3c31d4a87839e 0x2a2e13282f09513 0x1052546c28b04e9 0x2ec0024a8f8852) (w 0x1c663bb87189523 0x1e43c74a938e02 0x1c4e3bb8712952b 0x25c254bc61d10b5))))) (q (q (q (q (w 0x15a42b149718a06 0x2a6e12587a29533 0x199a54ec89d0f45 0x18fc3094a9f8b4a) (w 0x2a8e29e84149543 0x592552c2c5108d 0xd82553c075004e 0x125c248836f0962)) (q (w 0x2aae1ce83849553 0x1252556c4970922 0x13a2557c4b706de 0x9e41574ab1888e) (w 0x2ad61bd84169567 0xd8255bc36f06c1 0xc5c3e64ab98a0a 0x8fc02881609577))) (q (q (w 0x9c0158496957b 0x2b062368360957f 0x2b0e1f589310922 0x103a562c0790825) (w 0x66c1304ac786de 0x23ee47d84949593 0x2b2e25884b706c1 0xd82566c37d092d)) (q (w 0x140c55c4acf88ce 0x1bac3bf872095a3 0x2b4e25286488dd7 0x97612f819704b9) (w 0x181212fc53702c1 0x14c209494d929a 0x7dc121425f84be 0x25fe213897e95ab)))) (q (q (q (w 0x103a56bc079082d 0x7440df4ad98856 0xad456ec2af15b7 0x1a8c3bd866695bf) (w 0x451d87008d47 0xa6431f470186b2 0x16419881429477 0x2b8e13982b495c3)) (q (w 0x652572c273060d 0xe741c1496f92de 0x26d64da852a95cf 0x147628e835f0a3d) (w 0x67228fc053082d 0x111c2484ae983a2 0x245625e891495d7 0x1394576c4730c21))) (q (q (w 0x12c46d4aef888a 0x2bc61e1840e91b7 0x1234ac6950329 0x8fc54e4af3819a) (w 0x1ad42954a9d848a 0x139257bc15315eb 0x54a57cc4e907ca 0x9cc30c4afb814e)) (q (w 0x2bfe2ae854895fb 0x15923bfc77f0d6d 0xf32580c3a50736 0x2c0e27284e100a6) (w 0x2c16150899902ad 0x18ea583c31d0681 0xd02306c28f0c1a 0x48c181463b930a)))))) (q (q (q (q (q (w 0x13443518728930b 0x2c264cf852e8d47 0x1dfc3954b0b890a 0x43426b88bf0e57) (w 0x131426083608eff 0xecc08084d68983 0xa3c14c8300898b 0x2c3e35a852e961b)) (q (w 0x192a588c0ff02a5 0x11041e548e191c2 0xdec24b4b1386c2 0x2c5e27884d6962b) (w 0xce2543ca870485 0x104a58cc6890cf6 0x14aa58dc0530096 0x2c7e26a8b1d92be))) (q (q (w 0xed434c86f30e29 0x16d42cc4b218002 0x2c9613986129647 0x1c92593c11702c1) (w 0xc24182498d931a 0x2cae4cc82a09653 0x1c8e39188dd0a55 0x54a46ecb0f02a5)) (q (w 0x2cb605b8995932a 0x1582597c1f915c9 0x14ba598c1b10aee 0x1ce42954b33883a) (w 0x2cde10981fa966b 0x2ce60d782d90565 0x1b7a385c70b06b1 0x2554333464d8c9a)))) (q (q (q (w 0x1cdc20c852c8dbf 0x84c2d04b3b8826 0x1cfc3924b3d8b86 0x2cfe0c280d48e4b) (w 0x2c1a5a0c3c70009 0x2d0e3a08b078dfa 0x582373c6ff0dcd 0xa42484b45809e)) (q (w 0x942074b47891e 0x8420b4b498826 0x2d3618b82f09697 0x123a5a7c19b0b85) (w 0xe1a5a8cb47070a 0x5525a9c40f1692 0x6fa5aac52d0d6a 0x2d5e15682af004e))) (q (q (w 0x6725acc0b702a5 0x1cd43b24b5b85b6 0x2d761ac862b0e12 0x120a5afc1d70565) (w 0xad25b0c73b1322 0xa240ce4b638052 0x2d9e0d8856096cb 0x9bc3094b698af6)) (q (w 0xac1c14b6b8c5e 0xdfc2b34b6d8ac2 0x157c479856696df 0x2dc6011841491e7) (w 0x2dce1de850509c1 0x135a5bac1d50b01 0x267c2944b77821a 0x1c241ac4b79890a))))) (q (q (q (q (w 0x1864147863e8e13 0x25b43674b7b8c22 0x237c32246cf86b2 0x18a63b2862892db) (w 0x1cba3b2ca9306b1 0x494274472f8e7e 0x1ca645d87289527 0x10b245dc0b70541)) (q (w 0x2d0c295442d86be 0x166402a83ca9687 0x140c4784b7d8b36 0x2e061bd848e96ff) (w 0x58a5c1ca650cc9 0x18ea5c2c15f0096 0xac15a4b87859a 0x2e2e0368ad49713))) (q (q (w 0x2a7259cc0c11671 0x1bc12f4a9d8676 0x1a5e34b800084bf 0x234cc6990001) (w 0x1a4c00046918d22 0x1a4e35f81948003 0x65235fc6c10329 0x1b1c0ca46c18d86)) (q (w 0x1b0e3818358832b 0x17621acc70706b1 0x1cfc35645d98eb2 0x1ac639f86b08d5b) (w 0x1aca357c6ff0d5d 0x1ddc3a146b38dfe 0x1bfe3bb870c8d8f 0x1afa365c7770d95)))) (q (q (q (w 0x1de436146bf8ef2 0x1c0e3b487448d87 0x1b02348c7690d21 0x1d5c00046c18ed2) (w 0xd663ab83588003 0x1c2234bc7350d2d 0x1bcc36a47078e6a 0x1a6637986988dab)) (q (w 0x2782306c4690c19 0x14440346f38006 0x1c3601580048e13 0x24ea39ac1031699) (w 0x8c15a473f854e 0x1d1610a819c8e87 0x25ba3abc30f0681 0x13d43acc56d0ade))) (q (q (w 0x135c2c786688ed3 0x258c4e7877d05e6 0x1b7634b86dc8cd3 0x1dde32489970905) (w 0x2bb23bcc3b716a5 0x11a430c480788ce 0x13c1e7496f8c26 0x2bb620a840f13c3)) (q (w 0x1a625a6c72b09b1 0x2d4e0ab80b5015e 0x27a5c6c31b0d35 0x2e3e0a28149052e) (w 0x1d225c8c1dd0b09 0x232c3254b938d32 0x10d430a4b95868a 0x15a40cf8564972f)))))))) (q (q (q (q (q (q (q (w 0x98c4754b9986c6 0x2e6e1c0800491d7 0xe0424b4b9d892e 0x2e8637e8340973f) (w 0x1dda4b3c96709a9 0xecc35147778156 0x259c3324ba38b4a 0x13524b3c3170206)) (q (w 0x2e9633287350bfe 0x13e418e89570cc9 0x84c2e149578c3a 0x2ea659e8598974f) (w 0x24425d5c0ab0905 0xb143bb491184c6 0x16b438387528eef 0x15c25d6c20d0ea7))) (q (q (w 0x150a3a5c6bf0e96 0x15543004b939726 0x2ebe1e184e68aab 0x125d8c0c10009) (w 0x2ece26f8b1b1692 0x25125dac03101e9 0x1b5c1284bb7830a 0x13e44b342518d7e)) (q (w 0x1b5e197819c8d7f 0x2ea24b3c0fb09cd 0x3ec5ac4ba98786 0x2eee21a84909773) (w 0x2e9627c81031749 0x2ef608084f909a9 0x125a5dfc75f0e59 0x5e44da4bc1804a)))) (q (q (q (w 0x2f1605f84909787 0x146628b851906c1 0xd025e3c5410c0d 0x11342474bc982f6) (w 0x2f363a885ac9797 0x2f3e1ba85750abd 0x157a5e8c2d90339 0x15145e74bd386ea)) (q (w 0x2f562a28b7a979f 0x18425ebc5450b31 0x15925ecc6310886 0x18cc3094bdb86ea) (w 0x1214046843e97bb 0x24c21e408d88fe 0x1662049c6030c02 0x2e7a21ec5b1077a))) (q (q (w 0x250c2954bdf819a 0xd044a7852a97c3 0x2f964038b7a97c7 0x139a5f3c0a30905) (w 0xa3c0ce4be98792 0x2fb636681a697d7 0xde60dd83790acd 0x2fbe2b3839f0ac1)) (q (w 0x2f0a5b0cb610a55 0xf945be4bc3861e 0x12525f8c54517ae 0x297c1824bf38702) (w 0x54a5fac30714bf 0x4641824bf792a6 0x262a5fdc1f917f3 0x2ff6272861501f6))))) (q (q (q (q (w 0x2f2a5ffc36b08fd 0x2f2a600c35d0736 0x139a601c35d06ea 0x9cc15643cd879a) (w 0x301e05080f8980b 0x3026193832b0339 0x302e287850b06c1 0x16642d083f1174d)) (q (w 0x1b0436881e6974f 0x2fca606c2030da3 0x32424a4c0f8192 0x304e1bb84949823) (w 0x14b460ac9430ccd 0x306627f8317182f 0x15842af802b0379 0xacc14482789837))) (q (q (w 0x31c0dd8c1d856a 0x10ec0578486983f 0x308e2d885989843 0x309625d84b306c1) (w 0x16642d085b91505 0x2f4e2bc8bd29507 0x130e26384c306c1 0x131e23683eb1141)) (q (w 0xd02450c44b09c1 0xc441a14c278622 0x2c8e1de8b229853 0x26d2615c04b0009) (w 0x9b40ce4c2d8622 0x2ffa618c1b1185f 0xc245d04bff8872 0x30ce05281529743)))) (q (q (q (w 0x30d61f883e709c1 0xd8236bc3310dad 0x13ac4b34c3787d6 0x30e6139830292cf) (w 0x30ee31782710c29 0x2d5a61ec4490c21 0x15145e94b5784e6 0x2e9618b8ba497a7)) (q (w 0x23c261fc37b0abd 0xedc4504c4188ca 0x31161dc83609887 0x2c84388835706d9) (w 0x5401f80890d32 0x120c23f84d109aa 0xdf447b849486af 0x311e38983b491ef))) (q (q (w 0x11a44784c498d8a 0x12845d54c4b88e6 0x310e1af8c429757 0x196a626c8f90829) (w 0xa641814c4f856e 0x314e60584e698a3 0x120c23f801506d9 0x19142ee8660802b)) (q (w 0x10e41ab45dd8c3a 0xd741b78bca86af 0x315e026841298ab 0x310262cc3c70b42) (w 0xdc42074c4188da 0x1df446485dc98b7 0x177629487390e76 0x317632585e50689)))))) (q (q (q (q (q (w 0x139a611c3b91845 0x2ece1e188f11766 0x1c3a62fc8df0a55 0x93c34d46c38d86) (w 0x28bc322470f849a 0x17742ef85e30cc2 0x2dc0ab45dd8c3a 0x9fe13f8926945f)) (q (w 0x104a630c1250009 0x8c0de4c638762 0x18a6383862898cb 0x104a633c3e51581) (w 0xee42074c69878e 0x29862128a6098d7 0x1d02636c429158d 0x278420a48c39186))) (q (q (w 0x13224f0c37b12e6 0x582637c35b06be 0x2bb2638c41700a6 0xf945674c7386de) (w 0x1c7c4ae8356959f 0x31221abc52b0e6e 0x1aa63ac3d50216 0x28aa035c6910d4a)) (q (w 0xdfc20b469186c6 0x28ae0dd8b6e8d4b 0x6ec63bc37f0ac9 0x31ee232844c98f3) (w 0x31f62af83a911e5 0x1d824b6c96d0a5d 0x73c0de4c7f8e4a 0x320e1f683609903)))) (q (q (q (w 0x5140a3821900bd 0x321621c84828433 0x18ea643c43908fd 0x27442434c898c3a) (w 0xdbc2474c8b89a2 0x2c12647c447191b 0xc7c0ce4c91814a 0x32565f086609927)) (q (w 0x161264bc0bd02c5 0x17a64cc3a903b6 0x40c26a43e987d2 0x32762a288f29937) (w 0x18fe3358b4f0c7d 0x151a335c0270009 0x2d3e0fa82410372 0x58264fc37d0929))) (q (q (w 0x17bc11f4ca18322 0x173c4094ca38b3e 0x13c46164ca5903a 0x329e0fb859e985b) (w 0x117414180870129 0x13540e5820901b6 0xd041a181350266 0x1cdc37e86b312ba)) (q (w 0x1252043c30f0e82 0x13fc5a140958972 0xc7427f89b481b7 0xa0e16688208413) (w 0x30a222ec1f5060d 0x1682359c4f112a2 0xc5c3334b438a8a 0x125423288fc9953))))) (q (q (q (q (w 0x32b6566837d1957 0xc1a36fc6df1851 0x1c42094caf83f2 0x12b41668be29963) (w 0x414084869897c7 0xb2418c83409967 0xd041428664996b 0x92434942858632)) (q (w 0x29646144cb7848e 0x2adc24a4cb98622 0x159c2cb82429977 0x42c34b4cbd8372) (w 0x144c1b04cbf820e 0x13cc5e14cc18a2a 0xc2c16383409787 0x91c1248194858f))) (q (q (w 0x331614583069987 0x8dc6404cc7860a 0x13cc58f4c818046 0x11bc23286109993) (w 0x332e18886f088df 0x8fa666c1f50609 0x15142374ccf8be2 0x334e12a823e99a3)) (q (w 0x112266ac071082d 0x13c42944cd788ca 0x336e015824299b3 0x198a66ec5fd15fd) (w 0x11b455c4cdf8b1a 0x33860d685609573 0x582671c8c90c89 0x1e420a4ce58302)))) (q (q (q (w 0x33a64af84d099cf 0x9c41804ceb8a56 0x166c1f383ca99db 0x2e52678c5a119df) (w 0x2cf22b5c24b0ad6 0x184a59ecbd70a8a 0x8f2679c2710c5e 0xc846494cf5835a)) (q (w 0x33de08081549927 0x138a67cc50909c9 0x103c20b84c70096 0x1dc0024cfb878a) (w 0x33fe214840e99fb 0x2932680c66b0929 0x157c2b38569033e 0x34160cf82429a07))) (q (q (w 0xce2683ca590685 0x342e10a8d098516 0x12524c4c9890689 0x119c61b4d0d98f6) (w 0x9d261bc4e909ce 0x343e30c8611051e 0x1052688c5f91415 0x672509cad71426)) (q (w 0x1445274d138426 0x23ee47d84149a2b 0x345e1be8acd15ae 0x186268cc37b13fd) (w 0xa3c30c4d1b888e 0x1862147c4470c22 0xa3e223828f04ea 0xaca68ec1f317e9))))))) (q (q (q (q (q (q (w 0xe6c61b4d1f836e 0x1e40648d169a43 0x348e12d81909a2f 0x104c1bd8055121d) (w 0xafc4c44d25882a 0x31c60378c709313 0x157c2b381d50379 0x32ae65584969a4f)) (q (w 0xdf456684650929 0x34ae23580f29a53 0x9da53cca7905e1 0x34b61828307063e) (w 0x1662697c3f10b85 0x159a59bc5a1166e 0x34842094d3186f6 0x4840b04d21882e))) (q (q (w 0x34d61ba83609a67 0x2aca69bc37b1a4d 0x30740df819903a2 0x34e613286049567) (w 0x34ee1d885a30b3d 0x181269ec3eb0865 0x99414f46058eba 0x2ad447d8b149a7f)) (q (w 0xdec2b248fb86f6 0x4fe09f80569a83 0x350e1d4839f0929 0x3516109821d00ad) (w 0x125c24880251555 0x351e10d85c29557 0x352601180250acd 0x12526a5c2631495)))) (q (q (q (w 0x25d41b04d4d86ea 0x354624c84949a9f 0x31ce1ad893118e5 0x159a6a9c9e90f25) (w 0x119c2734d558052 0x3526abca930896 0x10646314d598006 0x356e34782b298c7)) (q (w 0x2a3a6aec4670895 0x15cc2b04a8f86e6 0x358603a8a0e9abf 0xe1a6b1c61d10e9) (w 0xf9c2d04d65873a 0x1a43c64d678b36 0x2dc2414d698f2e 0x35b618e87d49ad7))) (q (q (w 0x209c3f380ff0f9d 0x35c627f852a9adf 0x1e526b9c5b30b35 0x2dc5824d759242) (w 0x166c6a383049aef 0xe9432d4d479ace 0x1a43f24d798746 0x48c1834d7b9072)) (q (w 0x35fe03981629afb 0x1cf43b04d818176 0x361624f8b1e9b07 0x236e11f88db0479) (w 0x1e3a6c3c06d14fd 0x7a40ce4d899b02 0x363608f83049b17 0x7a46c7c8db0609))))) (q (q (q (q (w 0x11326c9c19d1b23 0x236a6cac4dd08ce 0x30415a4d9784aa 0x25bc4974d99836a) (w 0x187435f492f8c26 0x7ac53f4d9b8872 0x367612a823d0482 0x6fa62fcc5f0c91)) (q (w 0x367e0b18a6700f2 0xc26d0cbef0705 0x15142b34da38742 0x369e2a285609b4b) (w 0x8f26d4c2910601 0x6746d5c1d703a2 0x345668a82429b5b 0x28426c2c4391b09))) (q (q (w 0x119c2244daf8656 0x90c0f68a4e9b63 0x36d62db859a9b67 0x2a141824db783da) (w 0x36ee0ce8db983d2 0x1f7a6d4c2891b51 0x90a6dec4f109e6 0x26ec4164dbf836a)) (q (w 0x370e168819c9b83 0x7a43c74dc585b2 0x3726167819c9b8f 0x372e3ee84ad0f55) (w 0x373643984ad0f71 0x90a6e7cdb30339 0x6726e8c2b505fa 0x1cc0b24dd38652)))) (q (q (q (w 0x187462f4dd58192 0x37660da82b49baf 0xc126edc4f1163d 0x28b40ce4ddd8246) (w 0x372616a8dc89bbf 0x36f43e984ff10e9 0x2a5e54b88569b7b 0x37863d4861d0f49)) (q (w 0x28c26f1c8d302c1 0x1c8c6424a3183ae 0x37960278ab08e47 0x291607b8a4501dd) (w 0x58a678c1f519e1 0x7d42d04de7804e 0x2e5e30d8b969bd3 0x33a502cdbd1409))) (q (q (w 0x9026f5c491168e 0x37be6a48ded8372 0x37c601080270481 0x9646f9c2550339) (w 0x86c10b8d909beb 0x1e3c0db87ee9b23 0x139a6fbc5d10b9a 0x16626fcc3c90236)) (q (w 0x10c26fdc59b00aa 0x14b2217c42f06b6 0x1340ff4431883e 0x65c6d58dfd8482) (w 0x49a6ffc1d703a2 0xecc26b4e0180a6 0x380e08e84e48767 0x774702c3a90b09)))))) (q (q (q (q (q (w 0x13c43f546598cb2 0xea41ce88d09c0f 0x382e2bd85609c13 0x12706c5851835) (w 0x12943bb4e0f8792 0x384632b82b28eef 0x384e2d8857506c1 0x4ba70aca61141d)) (q (w 0xf0c2094e1780a6 0x200640588009c33 0x202e24f84a50f75 0x202c3e184a110fd) (w 0x217c25687b69c37 0x387e25687ac9c3b 0x219a216c35d0859 0x198a433ce1b1c3a))) (q (q (w 0xe7c5a84e218eb6 0x13411e4e23891e 0x389e13c82ac9c4b 0x3492714c1a90339) (w 0x7dc49a4d2580e2 0x38967128240926b 0x181a715c42b1ad1 0x31fe21c8c8518fe)) (q (w 0x38b60ed81d50481 0x2c6c02885f9047d 0xd6c1e788a69c5f 0x30ce0b48c329c63) (w 0xc124fcc06d13f1 0x1b5438a4e339372 0x2486490878c8e2b 0x133271ac09901f1)))) (q (q (q (w 0x25a2238c4710132 0x2ae24b4c30f02f2 0xd7c26544b7896e 0x1241f444cb86b6) (w 0x2ae6490879487d3 0x97a405c80b1c39 0x3346ec425f8a6a 0x30061d18c009bb3)) (q (w 0x822692c0031a49 0xd6c3bc420982f2 0x12ee25d8c548ef3 0x284a5f1c17b17c5) (w 0x40c0434a1380f2 0x2a864b78aa0810f 0x30725e0c0211781 0xc745114e1d836a))) (q (q (w 0x38e627584e49c6f 0x2db6468854516d9 0x4b271dce2d0339 0xf0c6904e3d8006) (w 0x39060fb80049c7f 0x390e42d836b1115 0x2d6a722c3850929 0x38c41c34b5b85a6)) (q (w 0x1e3a723ca131c63 0x14446d4e49847e 0x15845f785849c97 0x393e08981609c9b) (w 0x1e6a55ec06d1579 0x183c2a44e5189e6 0x395620c8bb29ca7 0x7ea72bc0bd02bd))))) (q (q (q (q (w 0x39662cd859900aa 0x1272dc075151d 0x292272ecd5b036a 0xc5c3784e5f80ee) (w 0x166c6b385c29cc3 0x36866d085669cc7 0x399600183c71205 0x21f44358c8510bd)) (q (w 0x185e30b87a490bf 0x1f243ec5f10b31 0x399e1208e250042 0x12734c1ed0479) (w 0x12c03e4e6b9c4a 0x39be06282ae9cdb 0x151a738c273125d 0x9cc6028aa10362))) (q (q (w 0x39d628a8aca9ce7 0x39de44c861d1129 0x4a273cc61d1041 0x1a9273dc30500a6) (w 0x111c30846a580ee 0x39fe2238b469cfb 0x1682740c11d09cd 0xf245494e83878e)) (q (w 0xc141948c2e9d0b 0x9b417f4e87860e 0xa415942ff864a 0x301401382ae9d13) (w 0x30bc1574e8b84e6 0x2b02746c027035e 0x2b062488497073a 0x2a62747c4a51909)))) (q (q (q (w 0x841594a9986c6 0x9b431e4e918046 0x12c5424e9384e6 0x46417f4e95860e) (w 0x3a5674a830085ff 0x3a5e73182170b35 0x38e274cc1b70559 0x30c41594e39886a)) (q (w 0x1d6c3784c31855e 0x13545cb86648eb7 0x3a6e4a186f0972f 0x95c67a4e9d8a56) (w 0x2932750c1f51d3f 0x293616284a50156 0x180a751c2650541 0x36a46d64e219c42))) (q (q (w 0x3a9619383029b5b 0x2ac2628cc511649 0x220a753c05100aa 0x1f4a754c5d50ba2) (w 0x1d7c35c4eab81fe 0x3aae0868eaa8ebf 0x3ab60cf81e30479 0x1ede05b80a50f6d)) (q (w 0x1f1a757c1770f11 0x1f2a758c103021a 0x29c40a4eb38202 0x1e723dbc7b70f5e) (w 0x17443d0481582e2 0x2be456084e49d6b 0xea44bb4eb7888e 0xf1471143a9873e))))))))) (q (q (q (q (q (q (q (q (w 0x39fc4bb8557000a 0xea41b08c67100e 0x111c2728af91562 0x319e05b82a28753) (w 0xc1a711c0ff1865 0x4940fc85a11ca6 0x9c45ee4e539526 0x36d60f88db49cff)) (q (w 0x3ae673886531649 0x242275dc1f11219 0x3af62238bc1157e 0x58475fc02102bd) (w 0x3b0e12583429d83 0x3b1615f816f0681 0x3b1e2cd85ef1d2d 0x79a764ce8d0565))) (q (q (w 0x3b2e17782f1007a 0x21ea1f9c3f30b85 0x213a766c8790b8a 0x1cac5de4ecf80d2) (w 0x34e621c8d389da3 0x227654d889d1089 0x2a6e2eb85d110a5 0x902769c2730c29)) (q (w 0x13ec3834ed58356 0x3b661668bc89daf 0x5825c6c3191719 0x15bc1284edb92d6) (w 0x13f427d870a8adf 0x3b7e1e485a09dbb 0x2a8433581f91619 0x2c94139890b180a)))) (q (q (q (w 0x12ac599490b9ce2 0x3b5e27e8ed69667 0x6ec770c0c10565 0x3b962fe8e269dc7) (w 0x39aa5b7c1b916dd 0x3b9e68f81b71be2 0x6dc72681db03ba 0x4c0d34ee98e0a)) (q (w 0x15847168e4c9dd7 0xb0c15d869a9ddb 0x3a560f98e948577 0x9d25d7c11d175d) (w 0x7dc3644eef8332 0x3bc60fb823e8d93 0x1c411f4ef394e2 0x180a77bc1f71deb))) (q (q (w 0x32f420b4d839b06 0x3bee34c8edc9df3 0x293a729c3c91ca5 0x6d41204efd80ee) (w 0x3bfa780c0771dff 0xf143354eff9d22 0x3c161e18b489e07 0x363a783c3c50825)) (q (w 0x1d4a1a6c34d06a6 0x4243464f098416 0x382e0d68e0a9e17 0x167a360c6c11799) (w 0x3c362d88bcd8772 0x3c3e30c896f0891 0x163e333858f09ad 0x2e5e3be89cf172d))))) (q (q (q (q (w 0x1c2a788c0630481 0x12ac77d4f139966 0x67c4954efb8166 0x3c5e059868c9e2b) (w 0x20400683910e01 0x19941ef803508c6 0x5540a9852b0a5a 0x1cf43bd81350266)) (q (w 0x1bbc37486b10d3e 0xc5c07f84ff05e2 0x4342788bf6801b 0x2062798c9a806b) (w 0x2182099c6cb0d25 0x18c11f41358b9a 0x1d242a143df9232 0x1e46c08eda8d63))) (q (q (w 0x1bd43748a8a9db7 0x229c69e84129e33 0x3c6e4b18a8a9a7b 0x246278ec3b90825) (w 0x68414f4f1f8d7a 0x41478541a18586 0x3c5a785c6930587 0x13c43324f17815a)) (q (w 0x3c8e36385429e43 0x18843014f258d26 0x18863a381950a86 0x2e5a3f4c7b70fd1) (w 0xaba793c4f1021a 0x1446904f29925e 0x3c9a795c5a114e2 0x167a793c10d1316)))) (q (q (q (w 0x85c2cf4f2d83da 0x23c13f4f2f841e 0x1d32798c2f305de 0x2444178474d9dae) (w 0x1bd445786e9117e 0x2d9a488c10d0686 0x9bc5ee4b6783ba 0x192c22d862a97bb)) (q (w 0xa44156462b8c8e 0x82c3604f338516 0x2d961078b649e6b 0xaca79bc1a91c4d) (w 0x27f44414f398146 0xb043e449fd922e 0x3cf621c8a4a9e77 0x21ca36ec6dd04d5))) (q (q (w 0x192279fc89b09e2 0x197e3b583410cbe 0x199a5fcc1f317f1 0xae4661870707ba) (w 0x3d0e03b82409e83 0x1e3a71dce3b0f1d 0x9043c74f4583ea 0x18c0cf82271e8f)) (q (w 0x23c36e4227848a 0x1b7603b8dec811f 0x1e6a6f6c0b70f21 0x8f43c74f4989e2) (w 0x3d362e8878e9e97 0x2cae05b8b2b16b1 0x167a7a7c071150d 0xc743e745b98b72)))))) (q (q (q (q (q (w 0x3d4e6dc878e9ea3 0x2c2a7aac71f1ad5 0xd961b2849d083a 0x90a7abc26d0671) (w 0x175c4274f5980ee 0x3d765ac87909eb7 0x1e9a7afc5c510e1 0x3d8e2958f61893e)) (q (w 0x3d962e785c510a9 0x3d8c3c584ff0f51 0x3d9e7b287a09ec7 0x3da63cb841f0f45) (w 0x1e3a7b5c4ff0f15 0x17544284f6d934e 0x26e41834f6f8bae 0x2bde0808af69ee3))) (q (q (w 0x1e927b9c57b0ac9 0x26e43c74f7584e2 0x3de615f87889eef 0x1eba7bdc4f10e45) (w 0x1eca141ca570506 0x1eb23d7ca57154a 0x2a9623d87b70156 0x1ed47bec5cf0f7d)) (q (w 0x3e0625087889eff 0x2f327c1c9df0f1d 0xb043d34bcd8b6a 0x1f6427983569f0b) (w 0xd8c6434f87911e 0x2bde2798af69f13 0x21527c5c993145d 0x1e427c6c5d70b96)))) (q (q (q (w 0x3e463d38f8f8582 0x200a7c9c3c90b3d 0x1ffc3fd880917fe 0x1ffe7a487a88ff7) (w 0x381c3fb48038a5a 0x1f6c18e88989013 0x381e025812897ff 0x1e8a7a4c6bd19ed)) (q (w 0x8941a14f958b96 0x22bc4b186f505e6 0x175c3cb4f978d6e 0x3e6e3ff852a9f33) (w 0x32e2713c1b11c4d 0x3e5c48c822b045e 0x1e3a65cc311021a 0x2dc40b4f9d9f32))) (q (q (w 0xf745d6485d90ba 0x319a5d6c6610cca 0x5cc7cfc345130e 0x1ae411486e29f43) (w 0x3e8e00181288dc7 0x2ffe1a088e917fd 0x2244437849f1f0d 0x6746178ea49f0f)) (q (w 0x3e96001812e9d4b 0x3e9e45685451009 0x203a7d4c10d0f25 0x26c0a24fab821a) (w 0x32cc76e450b8a16 0xb441378e6e9f5b 0x3ec60bc878a9f5f 0x3ece160849f0c95))))) (q (q (q (q (w 0x1f721e9c3d30d81 0xb0442c4f3b9e76 0x26c0794fb59026 0x3ee60bc87ce9f6f) (w 0x3eee13284390c0d 0x3ef644984f110dd 0x43e08781110d2d 0x312459083691841)) (q (w 0x135426c84ed09de 0x5b43e643698872 0x308627987cc9643 0x1e62262c4f30989) (w 0x3d243984fbf816e 0x1e2a262c4c502da 0x7827a4c78d02da 0x1a43f140e581ca))) (q (q (w 0x3143cc4fc1904e 0x3f160b68b109f87 0x1e7a7c3cf8710c5 0x5c43d94fc78baa) (w 0x5ec3d64fc982e6 0x5c43c44fcb82e6 0x5c40b687aa9f9b 0x1eb40bb87c69f9f)) (q (w 0x12b442c4fcf9f9e 0x12b441a4fd18f6a 0x2316462852a9fa7 0x1e2a728ce510f15) (w 0x84c5eb4eaf9d5e 0x133c7cd42139686 0x1f14256889a9fab 0x3f4e7e987b09faf)))) (q (q (q (w 0x216a7ecc4ff0fb9 0x1e327edc7cf09fe 0x13fc3ed4fcd9f9a 0x13c47eb4fdd9132) (w 0x12844344fdf918a 0x3f6444d4fe18f8a 0x3f7e7ef8fd49fb3 0x27a7c3c5d11f0d)) (q (w 0x5260a1814908ea 0x11d62788af5117d 0x226257ac6871f19 0x11d44264fe38b96) (w 0x264c45f4475904e 0x29c47324fe5990a 0x242e2a2890a9fcf 0xd5a7f4c02115c5))) (q (q (w 0x183c5d34feb89e2 0x167a7f6c4e709d2 0x1ffc4624fef9412 0x216c7e88474918b) (w 0x20dc086887488eb 0x3fce63e84949fe3 0x1e6a3b7c0630edd 0x22b27d4c1531f52)) (q (w 0xd7c2664ff58442 0x3fe608d84e29fef 0x10527f9c37b1fe5 0x3c0c4b94ffb91de) (w 0x31f447988ef1806 0x23ce726837b187e 0x22b2713c1991c4d 0xdec24a4f038d0e))))))) (q (q (q (q (q (q (w 0x3ffe0fc85a09ffb 0x1a47e0810d1099 0x23f2034c15702a6 0x151c7384fc186f6) (w 0x122c57350019d76 0x17143d14ae78052 0x40441550038f42 0x401e3438f94a00b)) (q (w 0x402627f83171d39 0x1244079846b13e9 0x6fa805c0c51cde 0x22fc3e9500d8056) (w 0x76c2b0500f9622 0x229c21950118362 0xef45d388a0a027 0x6241aa501586be))) (q (q (w 0x298420950178646 0x1f042508864a033 0x2a7e54f8870a037 0x407620c84151ed1) (w 0x1f424d1c1131345 0x7ea3e8c7ab0942 0x1bc6344a819502 0x326a810c005203f)) (q (w 0x356a811c73512c2 0x23ea6adc0050376 0x48475b502580de 0x40a639b88c4a04f) (w 0x5927c3c5d71f0d 0x8741f9502b80de 0xfce110889c843b 0x314244ec29d1549)))) (q (q (q (w 0x5b40064aa584da 0x31460cc8e72801b 0x2512739c5450c21 0x5fc59349458306) (w 0x38be0388e2ea05b 0x36a57bc16d15ed 0x10f480a40db82f2 0x119c1af83cca02b)) (q (w 0x20121e6ca1f0896 0x94686502f8442 0x40c6644d0d9782 0x3e1e2ea8f869993) (w 0xbc2818c20f03f9 0xbba819c7310d42 0x38042705035840e 0x31c5334e0189ca))) (q (q (w 0x40e608187dea06f 0x1e2a81dc6890f39 0x26f281ec78902d2 0x6dc72649bd8352) (w 0x20a424f882ca07f 0x366e6cd87d49053 0x227c44285d310a9 0x218425287bc913f)) (q (w 0x410e81f878ea083 0x222a822cee70f1d 0x1fc2823c8930b9a 0x17344434df79bee) (w 0x4d4431488f911e 0x21dc2e9884e826b 0x412e2e9885aa093 0x1e72826c5d30f3d))))) (q (q (q (q (w 0x1c4732504f9e92 0x220424f8868a0a3 0x414e2e287a090d3 0x415641885cd105d) (w 0x415e3eb85cd0fb1 0x416643685cd10dd 0x21b20b4c1690fa9 0x66479b505b89e2)) (q (w 0x3fcc0ea88f29e6f 0x1382479cc3f1a62 0x3fc1784ff3888e 0x57a82fc31720bb) (w 0x35341b0506192d6 0xb5412b8ee6a0c7 0x1e742e48474a0cb 0x3da408688dca0cf))) (q (q (w 0x20cc43d88bd10e2 0x2eea833c78d20ce 0x13e47304bbb8932 0x111c5f28e009cc3) (w 0x41a62e7885097cb 0x1e32825d04b1115 0x171c417503da07a 0x78c177506b9066)) (q (w 0x37f66fe823ca0db 0x41be21a84eb11e1 0x225c432849f10f5 0x41c6414883490cb) (w 0x1faa839c4f310e5 0x1e3a83aceb11d56 0x26e41a65077a00e 0xd461a983511dfe)))) (q (q (q (w 0xb541a782cf1b25 0x8cc18042cf8692 0x94c12b8c2f055a 0xd241a883548693) (w 0x3bfc0d48e6a8693 0xb3c1a4834b1926 0x3fbc63442cfa0ee 0x244c44b4349878e)) (q (w 0x364e02a823e86a3 0x24d2735c68711a9 0x6a47124eff8b46 0x8fc46d8de49fdf) (w 0x3148334de59d4e 0x161427389dd0706 0x413c2e1835b07e2 0x12c02781430b3e))) (q (q (w 0x2e2c0fb86c90086 0x1a2433e800515aa 0xd4c83280a3059e 0x152c146834b04a6) (w 0x3b9c68f89a704de 0x41dc0db8ee9055a 0x25b21a5ce6b0d0e 0x40742b487a71bc2)) (q (w 0xa47e6886713ba 0x307c7718e91019a 0xb3c344867d0696 0x3b9c68f89a704de) (w 0x1a1c83b81b7055a 0xa477c42cf9cd6 0x213c36480051d22 0x152c167887b0b92)))))) (q (q (q (q (q (w 0x3ba477389a704de 0x39ac0db8d1f055a 0xb3e83b86890d0e 0x15a45ef886711c1) (w 0x3f347b489dd0c1e 0x1cc03b8025056a 0xadc34480051be2 0x152c1208e2505ae)) (q (w 0x6dc11e8dc903da 0x41dc735903f069e 0xb5634382cf05aa 0x225c16bc5c51121) (w 0x37240f682d50697 0x1a1c73581b7047a 0x40ec167834f20ee 0xb56166856a859f))) (q (q (w 0xd3e7e48fcb0fc9 0x2cbc2a38aa51541 0x2b74571456b84e6 0x85c50448e184e6) (w 0x1c411f859f0826 0x3c8256ec1f7078e 0x314a5f0c4f117c2 0x19cc2734dc98236)) (q (w 0x151c02a8b251e1e 0x19ce5978303060e 0x39ae182832b1d49 0x3a92339c2730ce5) (w 0x353a735ce6b03de 0x4643e34d4f86de 0x13ac5b04ea5823e 0x2d8627484e7086a)))) (q (q (q (w 0x1e6277cc3c3166d 0x3f2e24c849f0922 0x1f3405e81770f65 0x12c0b3811302c6) (w 0x2c8659087e482ef 0x1eae08980bd0f55 0x312280ec1631571 0x115e26b84d508ae)) (q (w 0x31264fe8e83113d 0x1eb47e988bf1b99 0x3b7a741c0a3018a 0x110c30a4edf83ee) (w 0x1bf44648c5ca0cb 0x2e5262ec7410e76 0x317429785e70bc6 0x3086610883c972b))) (q (q (w 0x2c840bc81730f8d 0x20e40b987e69643 0x21040b987ee98bb 0x3cc1d580eea0cf) (w 0x25741dd8b3a81e7 0x110c1b784d506c2 0xeae2488495086a 0x15aa59dc06d1251)) (q (w 0x2f40c846738ce6 0x1bc0b0816520f3 0x1fea83dc525059e 0x20043fe852b133e) (w 0x1fee83d8f870a4a 0x1ff64e090791361 0x1fec3cd84f320ad 0xb3c29287fd0ce6))))) (q (q (q (q (w 0xc146b98d088ff7 0x1fec0fc8a75060e 0x1fee3398549059e 0x1e3a3fec17d1cad) (w 0x2a1c6f948019d52 0x7cc03689f905fe 0x3e1e46a87fb1002 0x27941b5c36b10ad)) (q (w 0x1c7c2418485190a 0x231405187370f32 0x29c47f38a7502ca 0x219c2a48f8703f2) (w 0x235433987fb0ffa 0x1fee3c6879b0a4a 0x11341ae84651c89 0x1bc4708aab13cb))) (q (q (w 0x1e344948b3b0196 0x35cc7ab47fb8ff6 0x7e453a8307060a 0x21042e6884291c3) (w 0x4046c281349c8b 0x2384447905709e6 0x36163398549059e 0x335442985cd10a1)) (q (w 0x13441b183b107fe 0x1cdc38f895d190e 0x2fe27abc4390a56 0x3d5c2789047065a) (w 0x20044478135093e 0x3dbc3c74f878ce6 0x41e412c823ea0f3 0x3f9c6b982ff033a)))) (q (q (q (w 0x36147c381f914e2 0x19cc2a487fb11aa 0x3f9c2e9884c9b0b 0x15246c2886d20b2) (w 0x109403046738ce6 0xec4209805704aa 0x2ab426b807113f6 0x1cdc051843512ba)) (q (w 0x7cc2958af7163e 0x224a030c10109e6 0x3d3c1228e6b12ae 0x17342e9885313f6) (w 0x6340784af783e6 0x3154226803108d6 0x31442884911e9e 0x2bdc44188b90b9e))) (q (q (w 0x415c03084991c8a 0x238440081f3111e 0x53c46a8525059e 0x1862a486730ff6) (w 0x1ea2339c05518ad 0x3d3c6f947fb8cf2 0x174c42988e193f6 0x214257bc1f30b9a)) (q (w 0x2bdc44185cf11c2 0x235440081f305fe 0x8fc83c406180c2 0x29c42d083c71d8e) (w 0x152403081f914ea 0x19e42b5406191aa 0x143cd88d500c2 0x223c2788dd680c3)))))))) (q (q (q (q (q (q (q (w 0x2eb429642ffa08e 0x2bde2ea888a91c3 0x3214242836b110d 0x221e0658e8286d7) (w 0x17542eb8fe710a1 0x2ab262ac78f0a92 0x32e43f749e593ca 0x19e4559888b0196)) (q (w 0x1754420882f0f1e 0xb3c3c7880118aa 0x411a556c8d500c2 0x3d5c2788c558cf2) (w 0x315e3cc849f111e 0xbfe166867905fd 0xbfc3de4d858f7e 0x39140628d850b9a))) (q (q (w 0x27428b814a85ff 0x67482b9047066a 0x9541b08bc3185a 0x8fc02483bb048a) (w 0xcd603886730826 0x19e44498fbd1995 0x106429787390efa 0x145e63985cd066a)) (q (w 0xc44278861d0cd1 0x1064297873918aa 0x43428b8883066a 0x307463981a91bee) (w 0x315c59d82ff13ca 0x18482a8aad11aa 0xbfe44782cf1c8a 0xc412a8dc301e9)))) (q (q (q (w 0xb445da4335847e 0x6a419a81eb033a 0x3f2c60e844d08d6 0x31419ac07118e6) (w 0x17342e987bf10a6 0x214228bc4ad0932 0x22e42e780c5066a 0xbfc24c85171106)) (q (w 0x2ab4030852518ae 0x4341b442ff91aa 0x1e7c2e9882710ae 0x28c4df89e3016a) (w 0x1cdc38f895d06d6 0x1e6424f90511faa 0x167219ac5870066 0xf1c0388413199e))) (q (q (w 0x413423a436983ee 0x28c1b5c0c513c6 0xcd459d836913ca 0x2ab417f81f714ea) (w 0xbfe03088d50a92 0x82c798858d0da1 0xd043338cb50596 0xc4437e86a10efa)) (q (w 0x39143a08739185a 0x411c19ac4f10a56 0x145e14e849f08eb 0x11d6110803308e9) (w 0x167645c85cd0f7d 0x434334c0710755 0x17342e787ef10a2 0x434334885290af))))) (q (q (q (q (w 0x215c44187f10ba6 0x1494278859d018a 0x411c25684991676 0x415428b879908ea) (w 0x17f401982cf053a 0x235440086790442 0x20ba23ac2ff00c2 0x3cc228bc78f0baa)) (q (w 0xd0412382250492 0x1bf435083111852 0x14ac2ea87411082 0x1bc494466989e2) (w 0x21044288cb90fde 0x127c3cc85d50bae 0x1e3c2fe829d0cd2 0x18417f8517059e))) (q (q (w 0x215e46a86790f52 0x3bdc65885f10b3d 0x199a53ac1f7078e 0x30b418882451dfe) (w 0x216c41c8aad89e2 0x2104556888a9677 0x1ce43be8b3b0ba6 0x9647f74aad9faa)) (q (w 0x7dc7638ef29677 0x2f0e2e987b4976b 0x12b43cc8faf1172 0xb3c3c98aad093e) (w 0x19e40ce8a750a4a 0x11d442b8b3b126e 0x1403088d505fe 0xbfe5a6891880c3)))) (q (q (q (w 0x11d612c81a90479 0x1e3a030c0610f35 0x394c00248578baa 0x223c74e9046955b) (w 0x223c30e894c98ab 0x13a4273843509d6 0x98c1368dbb009e 0x411c59d81f3060e)) (q (w 0x20047198309000a 0x184556806111aa 0x21024a6c8d50cf2 0x383c2744aad8baa) (w 0x175c690885098af 0x141e48a710baa 0x1843c785491d52 0x168c2758c9498e7))) (q (q (w 0x391264ac59909ce 0x332e2a48005176a 0x17342e989cb10a5 0x173c4e58850999f) (w 0x13ac2738ccf1106 0x411c82a831118aa 0x20bc2e9882698ab 0x36162e98796999f)) (q (w 0x1e9430e8e0f1929 0x32566658c550a92 0x174c42d83690009 0x152462a8c951116) (w 0x110453043699996 0x214c03889030826 0x31ca62ac5cd0ba6 0x2354030894d06d2)))))) (q (q (q (q (q (w 0x32c44284369859e 0x315444189330b9e 0x1e1c6a58e6e9267 0x30a40ce86f505a2) (w 0x15411f824504aa 0x11044998b3b009e 0x3147e58495086a 0x415444790470b3a)) (q (w 0x12b43cc80051dbe 0x332c1b48499093e 0x235429282cf18e6 0x19e44a6854900c2) (w 0x15ac002436991aa 0x1e3c7078ea88ad7 0x1c7c5f38f289267 0x30a40ce86f504de))) (q (q (w 0x3914823824504aa 0xf2411f8ccf0a8e 0x2cec0278055078a 0x127c49980050f32) (w 0x10d4223856b0f32 0x235416784e509ce 0x1e3a499c06106d2 0x914614494d9f8e)) (q (w 0x8fc6678e45208e 0x13c02a83c50792 0x14ac3a086fd000a 0x13a416784eb0ad6) (w 0x3142ce4be780c2 0x12b462b8fcb0f32 0x1842928be7093e 0x220e834888297cf)))) (q (q (q (w 0xc443d94c5598aa 0xabc2d182d10cce 0x7dc0ce860f0b3e 0x29c62a8937176a) (w 0x3354667878d1c86 0x1c7c3be847f06c6 0x28c39b8739137e 0x2cec24f8b610a56)) (q (w 0x111c26d80050f32 0x15ac4a68be7086a 0x2354167893309d6 0x235433c806106d2) (w 0xda6530840e80c3 0x24ce823831d20ad 0x223c823895720ad 0x8fc1228e4520b2))) (q (q (w 0x1402580510232 0x24de4008061059e 0x411c2788f57111d 0x255e40087990f36) (w 0x279405180cb06d5 0x200449b89571c5e 0x40a21b5c8d500c2 0x279444380c5115e)) (q (w 0x127c25687991c5e 0x2354400806106d6 0x2c6a1b5c005126e 0x82482b48878832) (w 0x236c12290471c8a 0x14408d8ea90f1e 0xadc8054937800a 0xc4427f8a23031a))))) (q (q (q (q (w 0x391482b859d0c3a 0x46c447904720aa 0x1e6425685250242 0x1424c82cf093e) (w 0xb3c1b58c61126e 0x29a4002436b80c2 0xdae030836b0a92 0x220c2e685d310a5)) (q (w 0x1fbc2e687f08b3b 0x14c02589028fe3 0x235433c836a9107 0x2c3433c8aa086d7) (w 0x9cc592800500a2 0x151c1b5806111aa 0x14441859c911f 0xcd482a493780c2))) (q (q (w 0xce0199059208e 0xcd60ce8faf1fad 0x39142ce88870d65 0xcc19a905920aa) (w 0x2cec11f8d97048a 0xa74002804b00a2 0x88449b85fd00c2 0x23541b588010cf2)) (q (w 0x2f92019c2cf111e 0x2bf4002811b0cf2 0x235449b84471302 0x1841b585470066) (w 0x6646d48b568067 0x4644d98a070672 0x19e4002805300a2 0x19a457b433584e6)))) (q (q (q (w 0x16bc3cd85170cd3 0x1402980510b3e 0xcd43c78799093e 0x17f403082cf053a) (w 0x221e1b5803311aa 0xeaa334c29d0cd1 0x222c42880c509e2 0x12642ea85d71172)) (q (w 0x16bc3cd85170cd2 0x14c02580510b3e 0x14942fe80fb000a 0xcc44383350f1e) (w 0xb3c46a806106d6 0x12c0288ca2866b 0x145e00283ab80a6 0xcc46a8061066a))) (q (q (w 0x19a67328f6e866b 0x11b45a885ed1c31 0x111c270852306ba 0x167c2d785b10cd2) (w 0x14c02580510236 0x184292878f000a 0xcd41b5803311aa 0x235403080330a2e)) (q (w 0x1860bd87888067 0x59c0af8795017a 0xcc29282cf1572 0x5e40bd87aa866b) (w 0x59c025817702c6 0x5e64ad8b2082ef 0x1e521b5c8070a35 0x5dc00245179f62))))))) (q (q (q (q (q (q (w 0x149416783351572 0x5de3d380338066 0xcd64b183111e4d 0x1bbc1a088eb05e1) (w 0xa4415545238df6 0x2cdc1bf85488b5f 0x19a600183c314da 0x3bf23d5ce711d15)) (q (w 0x11345664887836a 0x1964158488f9a52 0x1966698860f0aca 0xc1a475c1212055) (w 0x90c3c7493783e6 0x18c6318906492af 0x2aa2566c04f0829 0x2aa6211897f0886))) (q (q (w 0x191a592c1251aad 0x13825abc76b1bc2 0x11ac0784be5877e 0x315609089ae97cf) (w 0x22861af83e71141 0x315e1e28b1b09cd 0x2c0a5a2cb4509cd 0x11044bf4b0397ca)) (q (w 0x2d9e5b38e2697cb 0x1802639cc550009 0x3ec5454c95942e 0x332e1db8aca9947) (w 0x181a694c3c51649 0x2b2a3b8ca8b0ee2 0x28c5cf4d4b8772 0x355e1bf8004973f)))) (q (q (q (w 0x2c523f4c89d0fd1 0x2b3c5d3489d8146 0x3b02567c80716f6 0x1ed26cbc005025a) (w 0x5d43c54dc3894a 0x378605d8a669baf 0x2fa2713cd610009 0x37840024be98242)) (q (w 0x34d669a89769c87 0x243a741c37d1821 0xf3c20b4ef383e6 0x2d442a28d0e9dff) (w 0x3d5e53881609e63 0x3247c3c07502c9 0x3dc14980a09f63 0xfb42cc40a181e2))) (q (q (w 0x375e6eb87889fab 0x3f5e3d881750f95 0x21d27f3c7af1021 0xece449885b0766) (w 0x41b27f7d03910e9 0x1724446500b84c6 0x2a7c437488d9eca 0x1df44e783b309aa)) (q (w 0x9401084948767 0x40a60b5878a953f 0x1cac81cc10d09a9 0xc445f1472b917e) (w 0x210c44887bf20cb 0x20543f6506990f2 0x213a40acfcd0f76 0x5cc4214c5d98ba))))) (q (q (q (q (w 0x5cc41e4fcd90f2 0x20f483287b8a0db 0x1faa83dc86b10e6 0x9543c7506da0da) (w 0xfc44038520a0fb 0x22ca83fcbf10a8a 0x146a762cec5014a 0x1e82840c35b06ba)) (q (w 0x2a7c03f50838b9e 0x2fc6c0906080ff 0x14740be851d20c3 0x42142e79068a10b) (w 0x19fc3cb868509d6 0x421e54d878ea0d3 0x1843ce5069a0d2 0x1fa845d0852113))) (q (q (w 0x2fc0af81630226 0x1fe84581672112 0x16641c2860f1bb1 0x146c1f883e517e2) (w 0x32c248849508ce 0x3f7c824508ba102 0x1bec1f8873d17e2 0xa0c2338c270a36)) (q (w 0x421483d908b1e62 0x3f7e84082eb09d6 0x16641c2860f1711 0x146c1f883e517e2) (w 0x32c248849508ce 0x3f7c83c4385a102 0x119c28d83f117e2 0xbac84083851e62)))) (q (q (q (w 0x1fc83486850cfe 0x1a1c3ca86850a3a 0x173c421407f8f52 0x173c42643859072) (w 0x1bdc6134b8990de 0x213c7da83351e63 0x41a6836886a9fbf 0x224419a82c11e61)) (q (w 0x3f7c2e78879103a 0x8f40f18a5a9e63 0x3cc477381b7056e 0xc4454d878f0b3a) (w 0xfc41b54a5b821a 0x18521b5cbf10a8a 0x119c23986a11316 0xfc4333851b0f0a))) (q (q (w 0x21024c5c4eb0b46 0x21b2798c8390ba6 0xbca7efc84d0ba6 0x41b6086903912c2) (w 0x420c37b8335109d 0x296e52d82451852 0x296c62e85cf1f99 0x167a52dc78d070a)) (q (w 0x146c4c581e307ca 0x10d4233831120da 0x296c1b58b511e62 0x4204275878d021a) (w 0x1fe33f868500fe 0x174c437836b10d9 0x1a1403f884d0b9e 0x3d9c03fc7a90d0e)))))) (q (q (q (q (q (w 0x10d41d886a29317 0x168c4038b7b174e 0x13ac44f8bf10a8a 0x41b641c83111f9b) (w 0x3f342e483111089 0x3f3603f898b20da 0x227a836c7390861 0x1a247e6507b86d6)) (q (w 0x1e6c03f898b20f6 0x41fc660836a9f9b 0x227c7e6898b17a6 0x258c793407f80fe) (w 0x1ea25e9c6b71317 0x37643c7407f80fe 0x3f36299807e9e4f 0x41863c7817d20c1))) (q (q (w 0x14743cb85d714b6 0x420423684cd06d6 0x296e3cd807f1f9a 0x296c83dc67f1ecd) (w 0x1252dcfcd06d6 0xcd459a50859b02 0x3bc15a8a1c866b 0x1cc00c80231502)) (q (w 0x4e455580050c1e 0x167c0af8163009a 0xbac05f817d0b32 0xcd209cc46d099a) (w 0x174c82489e320ce 0x13ac3cb81391e62 0x1e6c1f283f10932 0x146c840851d0b3a)))) (q (q (q (w 0x296c7e6807f08da 0x296c33f889e80ff 0x1a1c7b3407f80fe 0x107c438413980fe) (w 0x1a1c44f4335909a 0x1fc09c8fcd06d6 0x2c745bb407f8f52 0xddc48a413982e6)) (q (w 0x3d9c33c807e86ef 0x13368418796883f 0x20fc3ea816b0fd9 0x173c43c49159642) (w 0x263c0a94a5b909e 0x2a063378bf0931f 0x2a04555c679113d 0x304a03fc07f083e))) (q (q (w 0x7dc3c7441f819a 0x2c7684487949503 0x2fbc24a80271a4d 0x38d2590c54506ea) (w 0x20e259ac2751276 0x241c4224c139f72 0x3ee64ee878e920f 0x14727e6c2830689)) (q (w 0x3d4442d50678d0a 0x422e6eb87949ea3 0x1e4a833d0671ecd 0x1a1444f407f80fe) (w 0x1474833907f211b 0x1f3c5de87e68a3b 0x419e2e78830977b 0x9c46c5507f904e))))) (q (q (q (q (w 0x362e6f88bf284e3 0x2fca847cbf90009 0x9c418150918186 0x3345714271860a) (w 0x14400250938376 0x286a84ac90d1872 0xe044925097822a 0x3dce0d68f72a133)) (q (w 0x426e1c081b90acd 0x375284ec0a50f11 0x4f47b8509f822a 0x3dc61398dd9212a) (w 0x45484f89b10009 0x9141848d8ea143 0x183c67850a38682 0x423c5fc8301168e))) (q (q (w 0xbc07c4bf983ea 0x36b47b8860f1bd6 0xca46a38307033a 0x2fe409e83250282) (w 0x2b2c1b085372142 0x147428985150d0a 0x270a017c4cd03ea 0x2d4209ec3f107ca)) (q (w 0x146c0a0c46708da 0xbc840836b027a 0x2c82017c07f099a 0x227c2a28acf1cea) (w 0xbc28e84cd0d0a 0x107c4ad856a8a27 0x144c4858e751982 0x107e03f84cd0a3a)))) (q (q (q (w 0x107c1b5802f20f1 0x41e2017c681099a 0x50428d807f027a 0xbc84084cd06d6) (w 0x19c0568698805f 0x172440f407f80ca 0x4f68518344815b 0x3d9a0a0c7030ea1)) (q (w 0xbc33c866f17e2 0xbe0178679113e 0xdae41c89f30fcd 0x107e61c80511219) (w 0x1e32195c32b1d75 0x2a5c42c44cda052 0x21642e788908a27 0x216c2e788928a3b))) (q (q (w 0x398453287348ad7 0x330473a8c028d33 0x10041fc8b548e07 0x5541fe852c8803) (w 0x1cc44ae86bd0e6e 0x28ca200c40109ae 0x347c15a82b704c6 0x841214751836e)) (q (w 0x36fa485c2a9000a 0x1fa43f04a338042 0x96c3c747e98f6e 0x272618b89c8952f) (w 0x121a567c02b1d11 0x8c0e04b219326 0x1adc4e784d496a3 0x213421c8bbc96ab)))))))))) (q (q (q (q (q (q (q (w 0x3aca5dec84b10b6 0x16825f8c153117e 0x25ca5fcc1f51cf6 0x846864dbf876e) (w 0x2e865d087409a1b 0x14ba381c5070e05 0x3a261a28e61929e 0x3ace48c88b1184d)) (q (w 0x14b264fc0cd193d 0x55275dc41b09de 0x4747434f7181fe 0x428600180d0a0f3) (w 0x24622a80910e01 0x20e23080830e01 0x11560a284c701f1 0x32ba230c06d19a5))) (q (q (w 0xfb42cf4caf823e 0x19d433b8a88a147 0x429635e81569513 0x1a7463350a78e4e) (w 0xe7457850a98d72 0x257c26b439d8746 0x42ae0e28b8c92bf 0x1ce23a1c74315bd)) (q (w 0x6d448450ad972e 0x42c6642883ca15f 0x342520cf591481 0x1c7c24250b39466) (w 0x36e4543819ca16b 0x273c2684db983e6 0x6dc2b350b78e42 0x42ee30e8ad2a173)))) (q (q (q (w 0x2caa85ec2d1055d 0x263424250bf84ca 0x430e21c84d8a183 0x1e3a862c2590f1d) (w 0xf941e550c79cba 0x6740f68cd287cb 0x43266d48a1099a7 0x1e3a865c96516b1)) (q (w 0x264c24150cd91b6 0x1ecc0558810a19f 0x83410382f2a1a3 0xa0e1418fe6a1a7) (w 0x1e3a7f3c7050f1d 0x37d43c750d59212 0xbfe08682fea1af 0x1352735c11f1cd5))) (q (q (w 0x3aac3c950d98872 0x43764b282f2a1b7 0x20aa783c06f1e0d 0x3b125f8d00f17e2) (w 0x20fc40c87bb13ee 0x403e2e6887893ef 0x437e7579089107d 0x3b12870c0c71839)) (q (w 0x3ed441c4ec582de 0x12940538482a1c7 0xed438a81e6a1cb 0x1364102804107ae) (w 0x1cbc17a82f12072 0x181c3b187610d42 0x151444f4205821a 0x13e45cb43d79ece))))) (q (q (q (q (w 0x2e5e0b78afa8e2b 0x13a2619c1011865 0x10b45c750e78786 0x43a6278852a885b) (w 0x363a875c3230609 0x43b60f4832104a6 0x2d4611f8b510479 0x3d62877c1f50279)) (q (w 0x66456450f18372 0x290652082429593 0x2eba3a5c1cd0e95 0x320420a4baf9816) (w 0x199c2c584d69903 0x15942f98432a1e7 0x1401189711602 0x43d620783eb082e))) (q (q (w 0x349c61b84291f4d 0x103c87a80030096 0x78c2cf50f5882e 0xc5c65482f30b46) (w 0x43e67ac878ea1ef 0x43ee24d849d0e15 0x1284297899f1909 0xa0c3f489f2a1fb)) (q (w 0x5ae0b58756a1ff 0x242a880c2611c49 0x242e15482430096 0x42de6438439216d) (w 0x440e44984f90fb1 0x441641a82c11049 0x441e438810d1065 0x20fa167c683059d)))) (q (q (q (w 0xe43684fc99f92 0x2ad42fb8d92a213 0x1b40658d25187e 0x32bc0fc8a5e9a4b) (w 0x1df466f82ee94bf 0x55c3c64cdf92c6 0xb143d34d938d7a 0x3b44619510b8f12)) (q (w 0x3b464b2905e9867 0x33d2711c2651c46 0x2634751505f84b2 0x2ac887c485221b) (w 0x3a8c4c38c26a223 0x1bd42978a6ea227 0x29be37289830e7a 0x10fa88ac3a30865))) (q (q (w 0x10fe242848708a6 0x1682229c4030909 0x418a88bc3c703ee 0xf0c79550638882) (w 0x39867308ed89e57 0xb5288cc3c3114d 0x73c48442d5894a 0x363288dc1f5047e)) (q (w 0x14b44354d8d83f2 0x3d604d80f4a23b 0x447e168826d055d 0x448605b8b21145d) (w 0x294e2738a5309d1 0x1c40f98475113d 0x3a4c1af85c2a247 0x152c573865b0b3e)))))) (q (q (q (q (q (w 0x448c7058f730af6 0xa9c139819708ea 0x448e038804f03e6 0x4402892cf690f39) (w 0xaa47198e25042a 0x37ce6f9823ca24f 0xaa41369123224e 0xb3c02581f30042)) (q (w 0x9b423a8df2a247 0x1fb40b78fc89be7 0x3c827e4c34f0f76 0x20124aac34312aa) (w 0x3a4433f8f8d14da 0x141108029054e 0x19fc2b389fca24f 0x449c3c789090a96))) (q (q (w 0xa9c74882a904e6 0x3d9a893c0050052 0x21ea894c909142a 0x106487e512b8b96) (w 0x283c44a87c110e2 0xd3c45685cb1f1a 0x1e64894878f2256 0x3a4415480a30cfe)) (q (w 0xa406680c1054e 0x140638273224e 0x42c441d434f859e 0x428e1f190a29077) (w 0x3421a7c681069d 0x27b2261cc250986 0x19fc4fe49ed80de 0x406e80d887aa163)))) (q (q (q (w 0x16f410f907704b9 0x16f60f780490776 0x41de02c86830321 0x16f2650c11f1941) (w 0x41dc02b8e6b0652 0x7bc037811f02c2 0x328419085bca24f 0x1a0483b8057224e)) (q (w 0x2da4735819d03de 0x1bc0b089ed2162 0x2f433f82a904da 0x9cc2a5834f023e) (w 0x1e3a02bc67f1ece 0xc863d181ef8b96 0x19fc15480571716 0xf042cf4057869e))) (q (q (w 0x16f640487ec8783 0x1fdc3f5824b12a9 0xc743f987ed0fca 0x20263f287c70fee) (w 0xaa40f991230485 0x196a4f6c677069e 0xa9c04d80e31d26 0x11dc259865a96d3)) (q (w 0x9b45b480d1013e 0x15c1a78003054e 0x2da66b6883e88ef 0x27b4650cf8d0f1d) (w 0x7e44024d6d8cfe 0x27b433f834f1cd7 0x49408c8a049d27 0x12c10d8304a0ef))))) (q (q (q (q (w 0x155c2bd8417033a 0xf1c2cf8fff0a92 0x9b41398e93100a 0x27b46b6867f069e) (w 0x20245fb912a8af7 0x428c261865b0c36 0x3ec58d90770832 0xc051830517f6)) (q (w 0x3940a244c383f2 0x170c23b83f104ba 0xbe45038339033a 0xdec0688b250986) (w 0x3ffc10e85490aca 0x9cc0fc83c70b3e 0xc15482a704da 0x1a046b6867f069e))) (q (q (w 0x1a0c4f6878f0cee 0x27b4402857b00ae 0x1a0c3408ab90cfe 0xf1c2a5405780ae) (w 0x1042072cd31156a 0x7d42cd421d87de 0x10e4278872a854f 0xfbe1398f0e869f)) (q (w 0x1212208c1d11bbd 0x130e25084778156 0x1e8a2bdc1f50699 0x7dc4ef472b8d0a) (w 0x1e4065868f20a2 0x27b67bd88369013 0x220a592c0031105 0x1e3a441c05113be)))) (q (q (q (w 0x6a46fe4bfb836e 0xf8c20a4d6d833a 0x3b4458843e3882e 0x6fc8068b709bbf) (w 0x1ee6a4807a837f 0x2dc681c85ff1e41 0x258c4e7877d05e2 0x13c448c810d0d6e)) (q (w 0x156e2ad8b749bfb 0x2a925bac0570565 0x9cc55087ab18c2 0x304c02a8b609d27) (w 0x447c19280a3000a 0x213c425849f059e 0x2b9433f88590d0a 0x3142609cc611872))) (q (q (w 0x844609819d05b2 0x31842a28ae51872 0x2164342884f0066 0x304e33c867f1d26) (w 0x6ec3e783292001 0xb4415a80db033a 0x2ce474580c1056e 0x20e41398c1318a3)) (q (w 0x127c33c885b059e 0x2164342884f1096 0x9cc6284c138cfe 0x314642d82cf1072) (w 0x6743e783292129 0x20e415b82d901b6 0x6dc7a64e93859e 0x15144298e93180a))))))) (q (q (q (w 0x314442d82731542 0x213c42c884b093e 0x6dc7a688529da3 0xb441f78c050a8a) (w 0x304c62880331da2 0x213c425849f0cf2 0x304e33f88590d0a 0x31461b1843508fd)) (q (w 0x186c48f871f1da6 0x3b6431d819d0dea 0x42541848329064a 0x1f3c0bd82730066) (w 0x304c3da82cd01b6 0x1a14427884b093e 0x19e442d867f10b2 0x3dba768c2cf1072))) (q (q (w 0x37c4014878f0aca 0x6bc0eb81dd15c6 0x376c4264ed99d16 0x3b4c07d811d086a) (w 0x3b641748295145a 0x36c3e78ed11d16 0x304c3da817b059a 0x1a14427884b093e)) (q (w 0x19e442d82cf1072 0x2142174c67f10b2 0x9cc8498dd910ae 0x111c701485785d2) (w 0x2f8c27584f1109a 0x36c3e790950612 0xb3c41c84ad059a 0x1827))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,4612122900030191558685),(10,846849518089030855946956030024),(22,64987400553562886739443847),(23,1094496220117393614),(25,9150620989088540336225),(26,309514329630138465305336471574),(43,1121499123834839191),(48,83569393803297),(52,5801308950768048777592174132060182),(53,2877899250978160459782),(61,8523413671237714567306),(63,15089792466903625818127),(64,12765583798204147130397),(65,28110329535413350150782982),(67,874013476387037888069861900317),(70,846853145309220565352855535686),(71,34456525915544701768908806),(72,28110587807869520008265734),(73,916177787583101432530488442964),(74,1013428126947156118),(80,65289816399338940839149704),(86,131953609793590),(109,4612122915974116999197),(114,73148535450834849361936523),(121,55616786528941771532173446),(122,65289853400914029070958728),(135,1824007880823758854),(153,162181455118376),(154,128658297241686),(156,240188176272918688670088126495),(158,96720965439677298989531168),(159,547230554390646771201988477067),(160,2990435),(164,56826155070416369027842188),(180,8264843959342521901081),(181,11806208973589243486237),(187,1117019163707097185),(188,58035339135439730027274273),(195,1013416029701980302),(202,222104838832168),(208,11437526291494759424041),(223,8486439136440018600103),(247,1425521),(258,19109802617489906538005272892369387551),(260,4612122915974116933661),(265,1094503917571096749),(268,66498447071048940483936394),(270,7637875395503328444557),(275,3288653839),(296,4132304886632685076520),(302,131954281685166),(303,1013431426086068363),(312,8965964399368870363290),(319,34456489031063754745643026),(321,1116998272919207993),(322,114859759342597481028821024),(327,8966135553749580988598),(339,1062978719843836079),(349,1842038771873669164),(353,1751932692720738310),(355,11806208973589042167833),(359,1581239),(362,299615645461887267888804659225),(363,136355146301553),(372,73451135836115832873082958),(383,27506087995559712257204238),(400,1966254),(405,9335147005211651268781),(410,8855419053355559501905),(420,623994324019910590635405590667),(421,136355549888632),(422,869297544165146785),(423,2535585955985303265378411156332566),(424,136355549855864),(427,19109802627395240610011181250073182240),(428,220457719136328),(434,3579060206902842753046),(436,1085484072322023622),(437,4178651795082777512440015679045646),(443,968386083560824967),(444,1040455772226904199),(450,128656686448704),(462,1058466323519627465),(468,1094502817254269082),(469,1085496714557874315),(471,1139545412208287850),(473,69291121041790809157195973726378098714),(480,1062978718434410635),(486,73148646149317541103878282),(489,61961580816872893132931112),(491,133606770761934),(495,708154901664426648692720926751),(497,113813212414094),(498,995415378242396298),(500,13624508557),(503,8966135553199758074039),(505,131954280636463),(512,29319845736435318991872026),(520,842274846687944858),(527,1094478076094898315),(534,4868323061667661323153301015036044),(535,131956429430990),(536,12987016787981905813536),(542,1085496717980950733),(543,846853145309220564801958363154),(553,12617969311018599497743),(554,4239479217460481894408915371786376),(555,57491484122092335728539755907505143818),(558,1058448728716075162),(560,8892118868581959327883),(567,133605831155925),(568,74961665934843113161072789),(570,1085468127255675049),(571,12617969311017995788313),(603,1013431426891849943),(605,9187568539678377894089),(606,119311441690777),(608,123709622419609),(609,12618009843414642122777),(610,32342344752912628957028366),(611,14832836817),(613,1008925627905581208),(614,86871888109601),(640,29017651170518961222123548),(644,139103053766856),(645,66196547657538609962229900),(646,1139531116342493384),(649,9298276038911934242894),(651,105563586043937),(652,139103053611165),(654,136355147006072),(655,932353984919879819),(657,1059731987518848873676346228762),(664,299616551934913576221182001177),(682,13651113095330674655303),(685,1080992017096958119),(693,138554170261628),(695,299615343304291390973695868972),(701,1058452027854938273),(711,7708172341677700124820318760296474),(718,15705358542),(727,6973693518111768363158),(732,1058458625931321514),(733,8892375592454766067885),(734,9298167939323516395550),(748,14905473672996545216558),(750,37783396492999085485949016),(770,1878064824006098994),(774,136355885244595),(779,1099002567986659442),(783,13872496542212319518776),(784,8195009592078595304595239553302568),(788,36272091640008665385730100),(789,931043344219167655751412285492),(790,1139547611231699122),(792,1139544310817661106),(797,36574286084320138514333728),(799,9150688574425945243852),(806,2892087),(812,330794342172799683370721218246018749218966),(815,8357145076113027251948350610014240),(820,599234011486632664189098901639),(821,11208417418),(825,114363102224523),(838,213856219643910),(839,100615985488010),(840,113808983597127),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,37783396492986988307562525),(845,224853617901608),(846,3449143),(847,3514655),(848,3547451),(849,37782916774058281973399612),(850,1040445326933483655),(854,3514649),(855,3547417),(856,224307486441571),(857,309514329630138468605683433504),(858,2892063),(861,128105185640615),(862,3547423),(863,4612208486017445355549),(864,33853944816841031007174696),(865,179775788908616),(866,213310893555784),(867,3187043),(868,1058459723630952587),(869,3186983),(871,162183602864200),(872,32038452888361113923944458),(874,3350827),(875,106115557032093),(876,3186995),(878,1040445325188653191),(879,309517654212968340240143351840),(881,10588683330128273858582),(883,3547447),(884,3383611),(885,2810171),(888,14020088512500852293692),(889,64685206127272410331078795),(894,3547457),(895,3187015),(896,3099395317538511470598),(897,8929264586899236511901),(898,1044962122311065775),(899,222656742391880),(900,1090000867430719627),(901,224306009833544),(902,13356032138),(903,1842034374364004401),(905,3187019),(906,1032515441575152628214060523546),(907,3383631),(908,3187027),(911,3383639),(913,284755528881373903497283764246),(914,3514711),(916,2842945),(917,1843312),(919,3514715),(921,19647258394216945615552526),(922,11585118278274758623261),(926,3514721),(927,102266997989527),(929,8486326530506415587471),(930,103915929870504),(933,33853797224871843798065196),(934,1625868191467806792),(936,4685689757393953241241532473016346),(937,33853944816845430664527916),(939,11806208973589243494429),(940,36573880323514957748928556),(941,13688047119174080364604),(942,3416435),(943,3039519),(946,186372858675272),(948,2535600813684069078067930227703852),(951,1589849285690908694),(952,284755830743754298146871984154),(955,4464634531228745654297),(956,8486488679886492393677),(958,3416445),(959,27808651491856696322809878),(963,3383667),(981,76171477315281164759916679),(983,1116998270905163831),(987,963870386016215063),(1000,7895909108658951888924),(1012,963870386419859479),(1016,128658296782878),(1020,113262583988288),(1021,1974396),(1022,824246153520562329),(1023,138553095626845),(1024,15705358510),(1025,12987642854850899345440),(1026,16108044462),(1027,133605831188693),(1028,8670902060383414247575),(1029,1008923974476701785),(1030,9297875164114440912942),(1034,123155906756641),(1044,8265105217604838694970),(1053,846816881224440323224990384150),(1067,73451135800076590224826446),(1070,8043744286519219970071),(1071,846824135148410040490903928854),(1074,9150666047630171045977),(1075,1117015867252736089),(1076,9298167937122211668057),(1086,8892389113699277291697),(1089,529900905477604360850783690886),(1091,70729798237272470224715911),(1094,131957100494927),(1095,8929206034605582499975),(1102,1040449725517127703),(1103,16108011726),(1104,8929291605748087439565),(1105,131951999377438),(1106,113813010628689),(1107,113813011112078),(1108,118207768879242),(1109,2892091),(1110,16108011694),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,3088695),(1115,9150621011627119288416),(1116,9150621011629736509529),(1117,11437373169657520209951),(1118,9150666047626010296409),(1119,10551947470165694996502),(1120,783720354011013254),(1121,1589806406348177440),(1122,106394770402113081544810528),(1123,1292568830941724704),(1124,3449209),(1125,3088705),(1126,8264979067335235330075),(1127,1966183),(1128,1094503917638443206),(1129,10134610058),(1130,1966310),(1131,2072806),(1132,1062978718232862859),(1133,96768768688283),(1134,29319698112917294823981078),(1135,3088737),(1136,517287686287229437162144277877113368412192),(1137,36574286124865180886564896),(1138,131956832206944),(1139,12986944725439260139551),(1140,11806425149669892284448),(1141,986402128519151755),(1142,8486484160886587252763),(1143,1117024664621293736),(1144,1058466873409683663),(1145,74962330121229603585056975),(1146,1117024664621293735),(1147,972895730972352647),(1148,13624270982),(1149,1040449725315334286),(1150,977397681265098894),(1151,71334740879533037279838348),(1152,954876934080757899),(1153,8486466158039661658246),(1154,86441553801713007995387935),(1155,8855301932278463569979),(1156,1058448728514674830),(1157,6752314571529672417431),(1158,1094478076094898346),(1159,8486322025257252274310),(1160,3732416480631746550397719739105311),(1161,136354877866097),(1162,1008911880251736097),(1163,16108011627),(1164,10551947470165694996494),(1165,86441775180659589822799886),(1166,990912328437907595),(1167,1040440377856114857),(1168,123155906043937),(1169,871575682010008341325995057232),(1170,1044962120431952007),(1171,34456378341592113233592338),(1172,968374535870169230),(1173,11437526296992653131814),(1174,11806479192865622130736),(1175,9298276039463032791218),(1176,118211527385238),(1177,9298212981916725420093),(1178,1062978716488294539),(1179,842270998598467723),(1180,10551974489564368805902),(1181,102266998014131),(1182,2629947),(1183,309514328670813196232205615135),(1184,106115288629401),(1185,3121505),(1186,968380033428299918),(1187,968361891486449817),(1188,932341340871843994),(1189,96217938911366),(1190,1884334),(1191,2892097),(1192,1445708812874547232),(1193,1292586425543950368),(1194,309520072249192106574746091552),(1195,93469629595694),(1196,120407060603014),(1197,102814874558598),(1198,3383643),(1199,1589821252104175642),(1200,2842939),(1201,3416379),(1202,2580767),(1203,120410079993883),(1204,29319845686888028321480733),(1205,87421711769734),(1206,36574286156395326617550880),(1207,133605831123122),(1208,1013431426891784399),(1209,1040449725382910154),(1210,1139531116141191322),(1211,1094495120471548102),(1212,8264857495986705793102),(1213,13892837519),(1214,8264857495984155508782),(1215,123709286916303),(1216,120407194820742),(1217,3383607),(1218,986391685037965471),(1219,2629943),(1220,19647073926779507122053142),(1221,1032515439619671655611281924127),(1222,2810167),(1223,16926990787607296603275286),(1224,3449175),(1225,2810143),(1226,26599578080260235488083990),(1227,3088727),(1228,2547999),(1229,1040432131183337622),(1230,9150593984536427307062),(1231,2892119),(1232,9150593972441799458873),(1233,932333094467510411),(1234,932347937941610635),(1235,106114953126063),(1236,932341891634380959),(1237,131955221053470),(1238,131955221332032),(1239,990912328437547147),(1240,788217906391629963),(1241,103366643826827),(1242,29319845722916825407553568),(1243,986391133402873998),(1244,102816082649222),(1245,102815008776326),(1246,8670811988390934077609),(1247,788217356300238987),(1248,842269348257251467),(1249,1062978718233223343),(1250,932341340804694166),(1251,2580791),(1252,309502843506551433487194472470),(1253,120410416439430),(1254,1094504467595583658),(1255,3416411),(1256,2842967),(1257,1085494517078286505),(1258,14832607381),(1259,7674777888649368551558),(1260,990912328639307915),(1261,131957100101662),(1262,1044962120432017583),(1263,1040432130981970062),(1264,70730683825120790760251596),(1265,126457662914590),(1266,73148498570861901555875974),(1267,128656686170142),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,41874454680166658051635680586850631702),(1271,9298212941231439749181),(1272,113262583087151),(1273,19647110820264355939139598),(1274,116560246309013),(1275,37222805922695227471906260298668179487),(1276,842269899086880907),(1277,932347939015483531),(1278,16108044518),(1279,8855446081008020537486),(1280,128657893621807),(1281,128657894260832),(1282,1135030266030686301),(1283,129206173802669),(1284,1135039063399211180),(1285,131956429463761),(1286,13355901066),(1287,1040445877024571527),(1288,8929070911221921120426),(1289,70730204160225930347012234),(1290,8634058125027579117706),(1291,3039553),(1292,716158662750707862),(1293,968361341596418201),(1294,1116998273120780461),(1295,8634062630277010899082),(1296,113810124955786),(1297,37783211921949166198521888),(1298,986406530055766216),(1299,3039543),(1300,118208171532426),(1301,1040455772629557383),(1302,102816753819802),(1303,10551929453568162258958),(1304,101716906614955),(1305,824254950485975175),(1306,101716906614956),(1307,6899915548466227757198),(1308,8633918497494601515146),(1309,1135043461982617789),(1310,13872496542762679066649),(1311,9298275992726473170974),(1312,113811198918822),(1313,13892968591),(1314,55617229250801190030196872),(1315,9150639008432972570679),(1316,936862532081139847),(1317,13651153631026661179442),(1318,4464580488031405129753),(1319,8633913992245169733770),(1320,1085466478122492076),(1321,76170591763467142023053466),(1322,851283145454321821),(1323,1116976274834137143),(1324,1445688469694529562),(1325,128657894522976),(1326,6863008486290155315225),(1327,73148682898672905106964619),(1328,132505379938511),(1329,87421510336535),(1330,3121467),(1331,932333094467453063),(1332,129207784136843),(1333,74961665682618988334882871),(1334,1058466322848465038),(1335,770066411365351035276938838048),(1336,129207784038539),(1337,1589837195895308344),(1338,1085496716705521803),(1339,96216797241383),(1340,18136064262251954405949466),(1341,7084261359569871495198),(1342,118211393151114),(1343,96217938911370),(1344,129204093018158),(1345,71032730754029767500349595),(1346,103915594293390),(1347,96218677321870),(1348,76473487377727443290259635),(1349,11585073225236054728730),(1350,103916332564659),(1351,1085481323139809415),(1352,87421443301514),(1353,986403780672577675),(1354,113810124955694),(1355,132504104607790),(1356,1040455769877454919),(1357,15705161775),(1358,1080957378587271217),(1359,118761685377159),(1360,9298276039463032750258),(1361,1013423728900710542),(1362,8966135536155247419546),(1363,932336942758183047),(1364,8966131047950527881366),(1365,16980426958),(1366,126456722620463),(1367,1013428127551529110),(1368,1094495120404332698),(1369,73148498426729119146492038),(1370,1040449725315760270),(1371,968390482010407111),(1372,123158188507169),(1373,7084252354570109820987),(1374,792729752423358603),(1375,118211594215559),(1376,995413729243398294),(1377,995413729243439254),(1378,936862535503962271),(1379,968388282987135177),(1380,131954281717937),(1381,123709622509772),(1382,936862535571259531),(1383,109413756493959),(1384,123709890977992),(1385,13872496542762007986201),(1386,1058442130840731787),(1387,932356186829086879),(1388,1085491219147604166),(1389,1035929630799093894),(1390,9298240006266692165771),(1391,8486326530506415587462),(1392,58337054090517623562469515),(1393,1094477526070509718),(1394,1094477526070542490),(1395,119310837670039),(1396,101716906573991),(1397,1094495120471548054),(1398,8634058125577939419334),(1399,1094498968963555482),(1400,1058466322915647686),(1401,118209782145162),(1402,13826007087),(1403,138553901154351),(1404,120410617782426),(1405,10551929440923711389721),(1406,1094498968359362743),(1407,133056142303399),(1408,127007620407462),(1409,8634067138824709456011),(1410,16926990841650492131688462),(1411,15975443353523779272733),(1412,1544788004408262688),(1413,29319698144468883111936022),(1414,134702725243050),(1415,1292586425275514912),(1416,10551803340134145040406),(1417,64987548258139110620332170),(1418,1040449725517127830),(1419,12765709902292852490266),(1420,1013413832088191132),(1421,114363102093451),(1422,123158188458017),(1423,29319845736440270149648410),(1424,1292580927314640918),(1425,1139539913509396685),(1426,1035945575932190859),(1427,986376289995956366),(1428,102815746965565),(1429,26296202859679909463449626),(1430,26599578080272879938953242),(1431,8966176068551893532811),(1432,1085494518957400233),(1433,12987052816778052313120),(1434,534846318737317434148089176200),(1435,8670987639222433071242),(1436,100616656593031),(1437,1085468127255666827),(1438,76171292834334579537576138),(1439,68009973379530092304326790),(1440,129206509461638),(1441,1094503917571096746),(1442,8117553768722198642827),(1443,118761685926023),(1444,114363102478471),(1445,932356186828890247),(1446,1292583126337929242),(1447,68613440138143526198296711),(1448,8486322025807343861928),(1449,123623216985036756824997898),(1450,1292583676697788442),(1451,15201252156891795882040),(1452,10551929453568162258970),(1453,136901614297260),(1454,37481017459623294560436276),(1455,824256049930616982),(1456,542278793642921171429886263318),(1457,896316943107408007),(1458,833264349233897640),(1459,8929264587446643253417),(1460,8265006121920630620221),(1461,1121529913046130869),(1462,73450914556265487358607560),(1463,1040455772629491847),(1464,517286689366230118061172669833153459150879),(1465,1058469622188753101),(1466,9187320823005027131558),(1467,12765561280205473407007),(1468,29319845722928921377816598),(1469,9298276039463033012434),(1470,8707921672962785788108),(1471,8670983144970466771151),(1472,1040450275608510671),(1473,1418702609883824188),(1474,87971601760395),(1475,36574286084320138514137113),(1476,128657491869786),(1477,1058442130840871051),(1478,1842040971433844776),(1479,66498742218954119836795020),(1480,1117024664621220025),(1481,3911169165215450349574),(1482,36574175444400737622622240),(1483,10551929459065653248025),(1484,127000640020519),(1485,127008023044234),(1486,1040449725516660874),(1487,1040449725516537879),(1488,1589874576673144864),(1489,309519165923766794971811274812),(1490,940939013525403965817992208413),(1491,9298240006267967611082),(1492,76171182131347190535807180),(1493,12618009843415447429145),(1494,7707625169460437423097580949741640),(1495,8670956116774760177821),(1496,100615582834826),(1497,1058466873409667279),(1498,1135036313881665675),(1499,1013428124329910414),(1500,10552235715936553009183),(1501,118207567044691),(1502,7018337710537631101633530939990094),(1503,3039579),(1504,118211594018951),(1505,113259899052056),(1506,972895731106177177),(1507,1666456664415027250),(1508,11806353092076122865689),(1509,8929206035155875692742),(1510,1139539912234213546),(1511,8966203116541158547657),(1512,833266548458487961),(1513,710651029405472784137509625887),(1514,76171477315286115515269330),(1515,1094504467595583690),(1516,1139544311555875029),(1517,1044962121573015718),(1518,1139544311555612853),(1519,1040449725516931207),(1520,37783211944481459865616416),(1521,4464548965583463874585),(1522,8302021239699354034383),(1523,65289853522512868277403784),(1524,1058466873409265803),(1525,134702188298408),(1526,14905428604010761609222),(1527,127008761258150),(1528,86446239720617418101612566),(1529,1040450275608019079),(1530,1089973926376063130),(1531,29319845686869884500394006),(1532,581900130816564151434351984796),(1533,127005875298350),(1534,777500098112323837167787278395),(1535,792357796324418850233786949664),(1536,1089990971021205705),(1537,8929264583050610270409),(1538,1094477526137757862),(1539,534854176828936409132123234440),(1540,139100906021032),(1541,121510733349021),(1542,32038452901873012317683722),(1543,1040450275608092807),(1544,972895730300870791),(1545,330790187828178329340721785591889060806681),(1546,1589839395187032124),(1547,37782916796576829731733536),(1548,37782916796570231252451357),(1549,8560329705972183711912),(1550,1089973376687325334),(1551,8929264565456209174663),(1552,8043645193034236928064),(1553,1085496717980852429),(1554,136903762043084),(1555,11806479192865622130720),(1556,11806479192865622065184),(1557,10403045510),(1558,309514329630174497402702397472),(1559,842273747646120104),(1560,8523238036351483216022),(1561,37782289539703984942719001),(1562,130306826453197),(1563,986403230916870298),(1564,1094478076094898330),(1565,1121529911972421813),(1566,9003105606939157643476),(1567,1044962122311327951),(1568,1058466323519676623),(1569,8929215044004330725581),(1570,1058462474557808840),(1571,14352044313792586801162),(1572,1080990369574109323),(1573,1103511116020621519),(1574,936862535571259526),(1575,1121530463204868153),(1576,1540347084392824919),(1577,986399382491603098),(1578,990912328437588107),(1579,990912328505090187),(1580,1058470171206344843),(1581,1040445877025063113),(1582,8265069192108837552161),(1583,36574286124867380446691360),(1584,120409073868934),(1585,113808983597131),(1586,819750800968704143),(1587,11437373169657520111647),(1588,1058460275534053515),(1589,1058460275534569670),(1590,1085485721589465289),(1591,1117015867454570701),(1592,932353985255563403),(1593,990912328437588102),(1594,2150160748464657939917601346150427),(1595,1044962121035858055),(1596,1044962121035997319),(1597,133055538471123),(1598,9150666051479267909830),(1599,34760233285634986286137366),(1600,7674777888649905578151),(1601,130306356682952),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,309521584070535900715876286496),(1605,27808651550416138681237526),(1606,972895731106570441),(1607,8966104026902922125513),(1608,16926990841650492131713038),(1609,106115557187752),(1610,1445719259778662482),(1611,824246703410585742),(1612,1117024664621359281),(1613,12765561280206010277917),(1614,74962367014719950362837190),(1615,972895730905047175),(1616,16107815086),(1617,11585253399457786454071),(1618,128656686366774),(1619,1062978718233125003),(1620,14020088505352482938909),(1621,968387732626915470),(1622,968387729405624455),(1623,1058448728715944075),(1624,936862535503962251),(1625,1842004685268148230),(1626,11806479223652350337056),(1627,1747432393037717551),(1628,37782289463144991374442527),(1629,7969961830324536705174),(1630,71032915212461105579409543),(1631,1824007878944710662),(1632,123709890822301),(1633,1819489987075645487),(1634,851283146058317978),(1635,102816485294234),(1636,29319808829438023770046493),(1637,8302021240799134081227),(1638,1058449279075868826),(1639,126457663143994),(1640,1094503917571219669),(1641,8892389088408227872910),(1642,932356186829086859),(1643,119861331804371),(1644,12987070831177367224400),(1645,896312544523829383),(1646,124807925784691),(1647,126035128903319903525101618),(1648,1044962122311000233),(1649,1896081971361939544),(1650,1013397337870123150),(1651,936862535235526815),(1652,1589821252104241226),(1653,29319845736440270149992480),(1654,1094478076094881962),(1655,71032730812578762820239498),(1656,71032730812578761746538634),(1657,1121529913046163637),(1658,1040428282691272873),(1659,10551947455322220896270),(1660,1139531116342476954),(1661,8080651300866537078923),(1662,113811198697610),(1663,1085481323207401670),(1664,972895730300936330),(1665,571996609764109550677930729494),(1666,96218677100583),(1667,19647258443765338347929626),(1668,9298023808193931870364),(1669,9298023808193931911324),(1670,1089990971020664967),(1671,1094498968359354550),(1672,123159598211249),(1673,130304208887976),(1674,8633913992245169840270),(1675,968387731083485319),(1676,72544072581565432267923598),(1677,1094498968963571890),(1678,8929066404873044705419),(1679,1040432681274695830),(1680,986402131404865678),(1681,72846045570359781772984472),(1682,4888632711090444258377875238084747),(1683,8523413684433464967302),(1684,8929210537655454359691),(1685,65289853522526062886723734),(1686,8929093429220057890970),(1687,1135039063399309484),(1688,1040455773166624934),(1689,986376289995833483),(1690,73450766923757856256327884),(1691,69823804979453883109982342),(1692,111829918476942290041921591),(1693,129204025663563),(1694,8855446083207043825806),(1695,11437499272096421175334),(1696,1044962121573064870),(1697,128107534688406),(1698,8744666513181148037259),(1699,76171182131347188388020378),(1700,127008760782983),(1701,8670983143871089336523),(1702,1040450275608436886),(1703,76472638732920062094139546),(1704,118210788769881),(1705,1135009371148263485),(1706,1040455769877831815),(1707,127007486173322),(1708,963870386017198219),(1709,1040432681274564746),(1710,133055739773139),(1711,1121528813870399654),(1712,1040445877024710791),(1713,9298140864396686942298),(1714,1035947225669755014),(1715,129207784546474),(1716,113260301246479),(1717,12617969311018801094687),(1718,70729023460508926341406892),(1719,7600896314770914394139),(1720,12987070831177165439005),(1721,1085496717980573866),(1722,123158187483167),(1723,26296202859679909463449614),(1724,1121530461661241528),(1725,7600923336362504347663),(1726,986391134678106271),(1727,788217906391597191),(1728,788217906391621767),(1729,1589834447854518322),(1730,1687655),(1731,11745353871),(1732,720663361822449710),(1733,8523368657782637453447),(1734,1058449279075737739),(1735,846779546095444138),(1736,130304678682797),(1737,1950145502217682958),(1738,133055739748507),(1739,8043618173639657226378),(1740,824256600088977543),(1741,4543646026293627706599692049244219),(1742,1085463729074913439),(1743,69520872336584250657857686),(1744,8523413693231168536710),(1745,109412682375302),(1746,1094503917571063974),(1747,1094503917638443174),(1748,102816753819818),(1749,101716571013289),(1750,842274846889312426),(1751,76473487157030168680571050),(1752,121510666354899),(1753,6862977020473640075402),(1754,1139539913509134509),(1755,1139539913509036205),(1756,6899893027717902352523),(1757,6899893027718841974926),(1758,1135026963334570077),(1759,8523382168583667310797),(1760,8264857502583775559738),(1761,7600743172038122463310),(1762,101717107900569),(1763,102815948431406),(1764,986399382491603083),(1765,9150287705671201398812),(1766,9150566928848098377817),(1767,56221692228169096970223754),(1768,56524034363536096271450254),(1769,851283145991192733),(1770,968370137823658119),(1771,85772108046369),(1772,968374537145409671),(1773,37782510941183411468107802),(1774,986391685037899935),(1775,37781108803955435071840278),(1776,932333094467477639),(1777,720663361889689738),(1778,8966104026350548803723),(1779,752189109372567687),(1780,1058470170803527855),(1781,7969961829223346978968),(1782,100061396852759),(1783,1040455770549117063),(1784,96768768532615),(1785,72844680538322124993282214),(1786,132503232192687),(1787,1053942929327112222),(1788,1058466873409249419),(1789,129758144512139),(1790,2535585955985303143781221217329166),(1791,1053944579802652841),(1792,8117553796211801309340),(1794,1117024664621359272),(1795,981871590655615119),(1796,1094503917571219657),(1797,1121523315976298665),(1798,614090803558139179633424580776),(1799,129207314768006),(1800,1121524412602171542),(1801,8892398125847945208020),(1802,8892371091604051705991),(1803,981896331680530587),(1804,1058466322915647630),(1805,1117015863091470423),(1806,8929061901823173116039),(1807,5829855740962542395422),(1808,37783212025555599678210098),(1809,37783174879836731571675161),(1810,96768768655499),(1811,1040445877024710794),(1812,824257699600760999),(1813,8892344068353730928655),(1814,128104850071694),(1815,1085481321395085451),(1816,4746653365566915461945481910894726),(1817,846779546028163206),(1818,65288783476248604570755208),(1819,37783211921949165929889821),(1820,120406858768467),(1821,1049437680767713326),(1822,981886983818403975),(1823,1058466322848104590),(1824,129204361715846),(1825,932333094467477642),(1826,128658297061440),(1827,38884584370724171464149310769110007942),(1828,96768432914478),(1829,96768768565387),(1830,9150666051479267508390),(1831,720663362090942603),(1832,119857237205085),(1833,1058472370967634059),(1834,1058466873409658961),(1835,824246703410593945),(1836,8707921672960638042284),(1837,1085481323139948679),(1838,828762948495466634),(1839,936862533691826311),(1840,299610809205174961964300107801),(1841,9298240006267967209642),(1842,8671005660219421343883),(1843,7600851288121161269399),(1844,1058442681200779430),(1845,1080966726584459403),(1846,927828395059961990),(1847,968375087236792473),(1848,76171477315281164759933111),(1849,1099011915513651410),(1850,1013431426757615773),(1851,9298249016208954138736),(1852,9150404784419448447030),(1853,65893947393870761792094364),(1854,1099011914909573335),(1855,1139544311555645621),(1856,990912328102273181),(1857,972895730904850567),(1858,1058466323049701515),(1859,6899906535768945041562),(1860,29319698112935438443741216),(1861,1094477526137757831),(1862,6899911046515666509959),(1863,103367622207080622914215958),(1864,101167351849095),(1865,2709820965366270665380029364597296532642529358),(1866,842270998598623371),(1867,9298240006267967250602),(1868,1040432681274720431),(1869,13023964332520536506428),(1870,309521584070576447957808676896),(1871,1040437628540108969),(1872,8671010152272834715817),(1873,11437499272096421175318),(1874,842258351797813276),(1875,1094495120404078731),(1876,15705358383),(1877,981870484633411611),(1878,96768767647783),(1879,85772108308513),(1880,711654509138894875),(1881,309512515282083774287235506190),(1882,1916975),(1883,1094495120403939478),(1884,9298253512116429856951),(1885,12986944727088460570656),(1886,73450914497709894297575559),(1887,720663361889624199),(1888,87971601793159),(1889,11806425149670160719904),(1890,2398346975798534291481),(1891,1135036313881682090),(1892,6899911046515666370695),(1893,777516413555760094553181634604),(1894,131957100642400),(1895,8265069139324829949967),(1897,1099011913835569335),(1898,792729753027199111),(1899,1824026575072108616),(1901,7637740264422146023577),(1902,1837537373954220104),(1903,1058470171944280203),(1904,828762947891437703),(1905,1040432681274515591),(1906,6863017558368784269427),(1907,1040432681274704047),(1908,9150666051479267631279),(1909,10847144907794660253719),(1910,74962256293718159898493070),(1911,102266796662953),(1912,1058442681200525451),(1913,69520134529876093897367686),(1914,932341891634380939),(1915,1058459723698135179),(1916,71032730817082911062605962),(1917,20771641845889830796681256536807456778),(1918,70729798237268071574225031),(1919,70730204160229230425260170),(1920,932345739992227975),(1921,15436619950),(1922,1058466322915647623),(1923,986402681496264843),(1924,33853944816845430664527921),(1925,17833574498879822037737478),(1926,1085496716705767594),(1927,1094498968896454834),(1928,96768768655375),(1929,25390246441298027364966406),(1930,11437733493362508881970),(1931,1751930493697449994),(1932,11843327642267988451354),(1933,15385102504420222361626),(1934,1058460275534569614),(1935,15975290227836303171598),(1936,14020088509750865256508),(1937,213862125977699),(1938,3911169165217732329512),(1939,968374537145081902),(1940,76171477315281164491440278),(1941,1058470171944542347),(1942,1062978718233125037),(1943,129206173704365),(1944,126457663193152),(1945,103916131229862),(1946,33853944816841031007215656),(1947,8929061902373466005673),(1948,101167352037399),(1949,9150404801458388541468),(1950,111830250545370408986271794),(1951,9298276025712023183453),(1952,4237311744192104740624806865147942091033550895),(1953,932341891634348167),(1954,129205167022126),(1955,96768164479022),(1956,86871888371745),(1957,96768433111086),(1958,1425515),(1959,932341341543014539),(1960,9298086840439994327101),(1961,842268248410013742),(1962,15237406969485557424159),(1963,8670987616130876784779),(1964,932341341542989959),(1965,123159127523375),(1966,10552357313124948500506),(1967,131956025942106),(1968,136345952133207),(1969,106394770402078992993280032),(1970,16107815019),(1971,16108044494),(1972,131955220553809),(1973,85770296369245),(1974,106114953125934),(1975,15436726319),(1976,10551803340134145040398),(1977,1121523314097250473),(1978,102816485367922),(1979,102815813910574),(1980,83567246254135),(1982,128653061644312),(1983,128656686120984),(1984,83569393999959),(1985,1040432130646196270),(1986,136343804387383),(1987,932332544376094855),(1988,12618469225971206258775),(1989,12654858277971051143182),(1990,16107814959),(1991,100063678832697),(1992,136351656190009),(1993,1062978719373934731),(1994,1966127),(1995,86742825904327641916506138),(1996,1687599),(1997,12987642854850899410976),(1998,1687726),(1999,215421213946507966182341214239),(2000,240186664156269352916145717279),(2001,981871590655615111),(2002,981886983952621703),(2003,133606770761902),(2004,10552519497137359413270),(2005,6863008500583537827867),(2006,309514329703889412803088572422),(2007,1094492919233421465),(2008,968387730009702535),(2009,113643491624268673533354039),(2010,9150512902143969075257),(2011,65289853400915678606860438),(2012,1044962120432017454),(2013,111829881506892948957519927),(2014,9298212975316300472413),(2015,117651435413527),(2016,8523373161384681005198),(2017,100615582834774),(2018,10551974491763392094230),(2019,1884207),(2020,1008911880251703329),(2021,945838393240854617),(2022,96723215973969593341706272),(2023,711654513232846881),(2024,9150512885652569923662),(2025,9150422813660022513722),(2026,1058470171273437386),(2027,6862891440529069260833),(2028,9298275991627162722397),(2029,9298086840441269624910),(2030,9298239962829606887517),(2031,126458468614234),(2032,9298122867041077305433),(2033,138554572242991),(2034,284753715345052498618726211606),(2035,1044962122311065646),(2036,8965959893569615552647),(2037,20771520173717849972199756823442079776),(2038,623995230898868868974619549850),(2039,9298140883638609731611),(2040,9298140900131283918875),(2041,1094495670428688586),(2042,16108011567),(2043,9150593986187239162008),(2044,8117553796212875042955),(2045,74962256302714915336290446),(2046,1040450275608486038),(2047,1058470170803527819),(2049,1966314),(2050,8043618117555973234715),(2051,1581103),(2052,309521584070576445756839034909),(2053,1414228700761129019),(2055,128657893679200),(2056,1040455771018895529),(2057,72543814259588907627266190),(2058,76171255918323485374070989),(2059,7121285486749087408281),(2060,1085484072322023566),(2061,8855446079355061403737),(2062,8265006124121331974177),(2063,1058460275534192779),(2064,1058460275534192774),(2065,37782326473739374294351901),(2066,8523364149783822516363),(2067,8966104026349407748235),(2068,85766269313055),(2069,932332544376094859),(2070,986394431937814670),(2071,16108044335),(2072,1053939631262097546),(2073,1562782060006227994),(2074,11585046203638290464813),(2075,932345738918355079),(2077,1581152),(2078,86871888822305),(2079,74962256293718160435437736),(2080,8486466127797655748697),(2081,74962256293718160435380270),(2082,1040432681274703918),(2083,138554170458236),(2084,126458871267424),(2085,138553901826172),(2086,1884239),(2087,123155906789409),(2088,8671005660219421614219),(2089,1917041),(2090,128658297012282),(2091,128658296766492),(2092,128658297274458),(2093,8486484127351483146333),(2094,11584825526706189361181),(2095,1085494515534741673),(2096,968361341596409902),(2097,69823546729544850796544150),(2098,37783396411922745173434393),(2099,128655343345722),(2100,8265123235304366096417),(2101,131956831895610),(2102,15348200029416728420384),(2103,1058466322847604819),(2104,9150593984536695742522),(2105,9150566911255912357917),(2106,981871590654828571),(2107,9298167922280885215325),(2108,8080516178031825715357),(2109,16712024270),(2110,132503030833198),(2111,128656686399546),(2112,1135030266232520905),(2113,1917007),(2114,788217906391621770),(2115,15705161902),(2116,123155503390753),(2117,105563586494497),(2118,15436882126),(2119,846779546028187782),(2120,1040450275608043655),(2123,968376734893449369),(2124,1044962121572802695),(2125,1040455773166362759),(2126,83566574952471),(2127,7932942221043364503687),(2128,963857191877664907),(2129,129206643695786),(2130,1950076232918024206),(2131,1544752266454679566),(2132,10588822942266880737311),(2133,15089999637986056478759),(2134,874059116546623953578809065498),(2135,8670811988390866698375),(2136,16712024294),(2137,64684283645937042425315479),(2138,1860035030454681622),(2139,34760011924706101771714630),(2140,1040455772025577647),(2141,113643639274792352479641625),(2142,824258249557745814),(2143,284752505349182113926925770778),(2144,1400667868462891030),(2145,12765664862997775466522),(2146,132503030800430),(2147,828762947421552686),(2148,8929070911222122463402),(2149,11621840609843316252698),(2150,96768433020974),(2151,1292581477406097430),(2152,7084369463005371957271),(2153,1414190210337841178),(2154,1058448727910498350),(2155,132503232192558),(2156,12765664863547799822362),(2157,981886983817388059),(2158,1292566082363932698),(2159,1008911880117485601),(2160,8929061901822569209991),(2161,9150512907648506642489),(2162,12618117929806504124441),(2163,1058466323049865370),(2164,12987070831177367224352),(2165,869297543829495962),(2166,106115422871725),(2167,96722736381154319414001696),(2168,1040445325121503367),(2169,940939006552453628518105317402),(2170,4929197528786737898674918973161646),(2171,7708093146764150929878369727389722),(2172,932338592495231022),(2173,1837521980254511180),(2174,284755528844462396549617623062),(2175,337595668729131504088866364965738403586062),(2176,72542633514826559015665803),(2177,9298212941231439978587),(2178,9150449853946866901047),(2179,8855419042361449373723),(2180,32038452888361113923944463),(2181,136349642858551),(2182,12654984380961251581974),(2183,284752808613717738307371589654),(2184,284752808613717738307371589657),(2185,309519768837001462063827255318),(2186,1080987070435565772),(2187,1058470171138973835),(2188,1058466322848489614),(2189,1058448728514699406),(2190,106393737249267691595366432),(2192,26297162157928485549760526),(2194,131956429406289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573165,get4 s2573165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad4749855d1aa1 0x3ebc73780c51542 0x215c0198c130f6a 0x213c42d885905d2) (w 0x19fc33c868504e6 0x2984566836885d3 0x215e1bd8b810886 0xb640ce8e9515bd)) (q (w 0x1f0c7d78e6f018a 0x9cc00288570066 0x21cc856852c90af 0x41dc09281790832) (w 0x226c07d8b1b023e 0x30147998bd082f3 0x298420b896f0aba 0x19cc108804d00aa))) (q (q (w 0x107c184817915ca 0x219c24f8177000a 0x9cc24c88570f32 0x2c2a0bcc67f0cf2) (w 0x67416c87b32112 0x2b8c6028f330146 0x25bc1b1855d0f32 0x10645308417156a)) (q (w 0x19cc108804d00aa 0x2de242bc41f04e6 0xd8c2ae8ae30146 0x2ad420b896f0f32) (w 0x14c025841914c2 0x215c1838b1b20ee 0x5e4002867904e6 0x5e63ce867f02ee)))) (q (q (q (w 0x215e3398b1b060d 0x215c18484191cc1 0x12b40bd8273083e 0x1e5433f87a7000a) (w 0x283a0bcc79d02f2 0x2b8c2b280210be6 0x2ae256fc1bb06fe 0x59c0bd87891bc2)) (q (w 0xa4571417b8f2a 0x2e844864b798056 0x10642cb8ba18a5e 0x844338415082e) (w 0x3a2c15b80c1019a 0x127c5d04c1396f2 0x105c20c87990b2e 0x6d401181bf195a))) (q (q (w 0x1e5460982b5035e 0xadc13987a702f6 0x1eac56f85471d16 0x5e45bc86790cfe) (w 0xb3c34282e90f3a 0x2c0432b858482f3 0x30e20bdc91f0aca 0x184c75c84df0cda)) (q (w 0x9cc1e7854715fa 0x1a2a174ce8b0006 0x4a4196832916b6 0x3c3c2cb890d060e) (w 0x105c0bd82e914da 0x31c010841507c6 0xc1398027019a 0x44723d5cb791d16))))) (q (q (q (q (w 0x1bec4ae873d09a6 0x59c5ff84350dea 0x194c53387951da6 0xca43458fa3140a) (w 0x36a407d819d0656 0xadc2cb890d060e 0x6d43c781af1d16 0xad40118a6d0762)) (q (w 0x3ae2195cb7904e6 0x161c1958613075e 0xf8c20b82e90832 0x6d401181bb037e) (w 0x9cc3d582b5035e 0x3e8a0dfcb791d16 0xad453381af1ba6 0x42cc456432b84e6))) (q (q (w 0x36a419580c1018e 0x15142cb890d060e 0x3a2c5bc827314da 0xba40dd817a8657) (w 0x14f429c8c9f0656 0x9cc20a83e3082e 0x6fc33d8eb916f2 0x8c7f4417b9d16)) (q (w 0x214416a88588047 0x8440ce891f05b6 0x3ec5728c39145a 0x23a437a88af172e) (w 0x5bc7b389090f1e 0x31c3da884b0fce 0x9cc57180c1019a 0x8c74582b716f2)))) (q (q (q (w 0x6fe167883910aa 0x5ec0df81bb113d 0x5ee0bc82cf0046 0x1fca0dfc1f31cd5) (w 0x210a16ac8452052 0xb543c690290b8a 0xb5648a8b19140e 0x19ec41f84f317ed)) (q (w 0x54c35b87151092 0xba63f2883d0f9a 0xc1c025824303dd 0x22cc3f9432b84e6) (w 0xb54174832b0682 0x46408f812500a6 0xadc0df830701f6 0x107c1848c051e66))) (q (q (w 0x28c13988570832 0x14454e8342837f 0x14b216ac6f50096 0x1fdc33d87ed09e6) (w 0x1bdc37d87150e7a 0xcae725878e85d3 0xba41a18ec3048a 0x54c3f98ea50fd6)) (q (w 0x9cc26682d5115e 0x3ec20c841f0612 0x1e54092811f0232 0xb56051827310ae) (w 0x240c2a3848d15f9 0x2a940ce42e9882e 0x105c17481b10aba 0x2cbc108804d00aa)))))) (q (q (q (q (q (w 0x107c0df82d515ca 0x2b941088410837f 0x184c3368eb88423 0x3a5456d42d584e6) (w 0x105c16a855d033a 0xa4410880530096 0x6fc15a82af03a2 0x1e5c0028273083e)) (q (w 0x5e60bc82cf02f6 0x1ea43c584a10411 0x1e643ce87950f12 0x6fe17d88da82f7) (w 0x2fba0e8c19b1b5d 0x127c29542118372 0xba624f852e85ab 0x33e2208cb750559))) (q (q (w 0x59220fc35d0882 0x134e0918073018e 0x6be0d782db0821 0x3d52336c1b50f1d) (w 0x13343ca47ab886a 0x215e1fb888c9097 0x1182446c1f11ae5 0xfc4450446183d6)) (q (w 0x22ce4ec8b029143 0xa9a1bbc35b06ed 0x53c03448e99b22 0x2766591901480d3) (w 0x220a485c2fd1215 0xc4eb48838096 0x2a7603c8e46940f 0x2c52552c11f1b71)))) (q (q (q (w 0xcf47a046598cb2 0x2b7e0fa823e95b7 0x220a019c6410065 0x1b455246418006) (w 0x19661bd86589107 0x1702552cb590f31 0x1dc76a45c18436 0x286608b8a189607)) (q (w 0x317a597c9a90f1d 0x269c8184b5b893e 0x24de092893696eb 0x1b740ed80771ff5) (w 0x1f825d0c37f124a 0x91c3a54a7b94f6 0x2ffe4a782d4848f 0x1e3a367c6cf034d))) (q (q (w 0x261c4954c1393a6 0x33e61138c669873 0x2e726a8c2451e21 0x25ca5cec447204e) (w 0x3f046804d91898e 0x34c46a4837b0006 0x320c2094daf9a6e 0x3ec1794c83914e)) (q (w 0x374e08187d49b73 0x401264dc4391935 0x6a43c74e039d56 0xe7e1cf855a9c8f) (w 0x30da2adc5a51831 0x1ee22d2c04b009e 0x14b42508fe109e2 0x1eea730c47b0a5e))))) (q (q (q (q (w 0x10020b4cfcf02d2 0x29cc8744e6b8202 0xc445e9891a94e7 0x2f4e2e18b7c9237) (w 0x205a749ce97047d 0x53274bc7b9014a 0x116097812b008a 0x4ae3d882cd1069)) (q (w 0x53667081db19e9 0x1f9c426810d104d 0x33d60d7819c99c3 0x1fd25afc1cf16bd) (w 0x44144074ea594f6 0x211416088969d73 0x3da44714ec3903e 0x3b4e2e488969da3))) (q (q (w 0xb046134ed590b2 0x2c3e58781549db3 0x6a44de81d71809 0x26f676787ec8353) (w 0x216a522c18d1489 0x1140a34c0589e2 0x3016602884c808b 0x3b3e42c85d31111)) (q (w 0x35762738d5d09d1 0x1236fc3110dbd 0x3c460db86c98d92 0x344e2cc8d130b41) (w 0x19ca6e4c3c51b91 0x17444214f338856 0x13644b082f49e83 0x121a7aac43904ca)))) (q (q (q (w 0x21027b4c2a5131a 0x24227bdc8450b8e 0x282c224470d8e1a 0x3fa62e3888a9f9f) (w 0x39c4a44ffb9132 0x101c43e40e7938a 0x206c05b87ee90fb 0x145e28b879ca003)) (q (w 0x3fcc2238b471c1d 0x120c4c98bf0a00b 0x14bc20e8edc9327 0x82c349500d8a56) (w 0xd040e58667050a 0xf460642858686 0x1fd2606c2f105de 0x31b280ac7ad059a))) (q (q (w 0x2b361b78a61159a 0x37d2280c3e10a01 0x37d67738e9904de 0x1a62813c9611515) (w 0x10e43bb469984ca 0x2fe65fc878e8eef 0x2852394c72909ad 0x171441850298006)) (q (w 0xa4c07850319066 0x173c3ec429381ee 0x381e7038304a073 0x20ac0808eb10f95) (w 0x2d540a941019d56 0x1f3c187883896ab 0x3ac616787909d57 0x1e3a7d5cfab102d))))))) (q (q (q (q (q (q (w 0x446c3c74e2d9c5a 0x23dc6268972a127 0x31161b78c44a12b 0x239a856c16f0f11) (w 0x1ae44c8848507f6 0xba473c8af0e6e 0x1a1c3d150b39562 0xc3c52c816aa20b)) (q (w 0x110c25a849082d7 0x38246808bee94b3 0x2f2288ec54506ea 0x2f263e188470f5e) (w 0x90c487802b2051 0xe741b0502980f2 0xe54041511f9882 0x12d41dc8368a247))) (q (q (w 0x8d43c75127897a 0x2e0e5c182f2846b 0x2f02894c0770f1d 0xc7c676512b888e) (w 0xb7616e8ee099db 0xdec770c3c719a9 0x187469c512d800a 0x157c32a8c7ca25f)) (q (w 0x334470483608abf 0x44c6492878e9c13 0x44ce3a086a105dd 0x2c9e08b8ebf164d) (w 0x42ba75fc2cf0f29 0x17343de50af80ee 0x1bd44578b970f7e 0x47426683450fe2)))) (q (q (q (w 0x28dc51682d101f6 0x13361208245056e 0x21dc516c2cd1d11 0x21e2744c7bd1112) (w 0x173444887bf145a 0x10ac4908e1b1d12 0xaac0608e5f0832 0xb3c0cc826d04c2)) (q (w 0x9041228f5903d2 0x42bc2a58a2b00ee 0x6d420883f702f2 0x67412c89fc9243) (w 0x9047ac81e91242 0x42bc2a58a2b00ee 0x13340da83f702f2 0x28ac03b81b509a6))) (q (q (w 0xfdc0bc90af0a96 0x28ac75444cd8f32 0x3afc266878f0a96 0x2e42490c3f702f2) (w 0x17cc0108e911c22 0xdfc63c8b0114da 0x25341e18b490376 0x133675f84cd1242)) (q (w 0x1f5a490c46501e1 0x2a22516c88b063a 0x381c182821f0276 0x30bc2c28c0906ba) (w 0x3a442cb82b503ba 0x283c7138b490042 0x19e463c81bb0006 0x5e4515854b0cee))))) (q (q (q (q (w 0x3a441f1413b87ee 0x2c04477843303ba 0x87e63c837f0376 0x87c5a485910275) (w 0x19e433b867b04ba 0x28ac2a590af059e 0x104209dc3f702f2 0x129463f421f8cae)) (q (w 0x225443888970146 0x172c61887c104c6 0x65c0ee8b39123e 0x6ec10f85f311de) (w 0x16463c38b5684bb 0x181c30184391ac5 0x1e943d38591123f 0x3a4415a82b704c6))) (q (q (w 0x87c12e8a0f0042 0x42bc3c787990276 0x28ac2b485410a96 0x5e40dd837f18f2) (w 0x30ba09dc4cd07ee 0x843a18aed111a 0xd6c547837300ee 0x195c2bf85830be6)) (q (w 0x7741fb81790a92 0x160212ec13b099a 0x1ea20d7c57d035e 0xdce3cd87a71e7a) (w 0x10541d285f3035d 0x4ec12e8e91159e 0xf3c85788ac835f 0x2b3c20b84cd07c6)))) (q (q (q (w 0x97609d80031d22 0x6c15681e1185d 0x17e44468ec91d1a 0x105420b83cf04ba) (w 0xc7488acf07c6 0x5e409d8549099a 0x2d8a0d7c1af07ee 0x42bc51b8a1504da)) (q (w 0x7860018077036a 0xb3c0b390371571 0x6bc0f0894c84bb 0x30ba09dc13b099a) (w 0x6be15982b503ba 0x6d4001813b1b9d 0x87402f41e180ee 0x3e940bd814907d2))) (q (q (w 0x19dc0c78a6d066e 0x7840eb8e5d159e 0x4ec5278db3059e 0x6d412082450006) (w 0xb3c130417b80ee 0x6d40cc80770482 0x1dc0da8db30cfe 0xb7409d800302f6)) (q (w 0x19fc456417b836a 0x78616e817b0376 0x1fcc8838b970f81 0x9b62b98c78843b) (w 0x5e46d28efd1f4d 0xdfc0dd800307ee 0xc8216ec26d1456 0xdfc536826d00ee)))))) (q (q (q (q (q (w 0x133651582dd0a96 0x2bcc5f98659111d 0x7ba2b9c1bb0006 0x9b4266857302f6) (w 0x10e405390ce8afb 0x21c43f987c1043a 0x7842be901b112a 0xb740dd90e11d7e)) (q (w 0x13342b9813b0f32 0x22fa0f0c68104da 0x2bea10ecc271162 0x9b63e287f71fe2) (w 0x21b216ec0211491 0x3fd2266c7ef1972 0x32b20f0c1e10cfe 0xdf44ff4573819a))) (q (q (w 0x1a0403b817b193e 0x7843c7417b8cfe 0x11ac490417b82f6 0x15f6001888683c3) (w 0x2e1a2bfcf010f1d 0xf1c65345819016 0xf1c339859e8b23 0xc0388ef28cb3)) (q (w 0xfac1f885fa9017 0x7a412a823c910f 0xb3c4254895836a 0x27fe6f8878e9243) (w 0x1a0420a8a6d1f9d 0x92c7244a378cfe 0x14c182424b848a 0x29264e68b430ce2)))) (q (q (q (w 0x354a544c5cf0f9d 0x1e62567c309060a 0x18c8904afb968e 0x17d42b04b3986c6) (w 0x2d5e0dc8d490482 0x3bb25b1c0271aa9 0x39325c3cd490372 0x16125c8c56103ba)) (q (w 0x28ba0efc3ad03be 0x1af4373834519f2 0x2dcc56543ad8dfa 0x2e5e82687ce96e7) (w 0x2bee24c849f15f5 0x1c9c38f86fd0cbd 0x11f43c38a4a8cbf 0x592618d1130dea))) (q (q (w 0x31fe03981b51ba2 0x398a653c0c11c39 0x274426a48e991d2 0x17842f38c1693a3) (w 0x305e6a480048bc3 0x33e6693848d1a1d 0x33124a7c94f184d 0x3316719888303e6)) (q (w 0x30fc69885f71901 0x9c6564c8186f6 0x35566988d3718ca 0x126b1c3e306c1) (w 0x2ed40024dcf937e 0x358e1bd8d629ba3 0x358a708c17f1c9d 0x307a719cb810886))))) (q (q (q (q (w 0x42e46d0802918fe 0xa44dc4e89836e 0x2422764c5670486 0x2d9253fcb8b14fe) (w 0x2d9672e82b516be 0x3c3a72ec72f09a1 0x8cc5b24ef384de 0x1514534812c96cb)) (q (w 0x5940bf8e3c9dfb 0x152271ec0c902c6 0x96c4d38e9319da 0x29ca749c1f515be) (w 0xcb44864a73895a 0x23a60fa88e89e7b 0x38f27e7c49f1ae1 0x3cac77c50af80ea))) (q (q (w 0x438608b8a1a9df3 0x26c289ac02914d9 0x348c12051378226 0x9c01089089a47) (w 0x44ee16282a2a273 0x79c2d686d50ea9 0x11de252847683cf 0xb8604c82e10535)) (q (w 0x3e8223cc63708f1 0xa244cd46378582 0x105c02a8a148dab 0x6d40db80328eab) (w 0xdf403b84169337 0x2bfc2d0513d8786 0xdc467f4aff95ae 0x1214348852e99ff)))) (q (q (q (w 0x1ae445789910e6e 0x76c0e785648d23 0x2b2c2118c6a839f 0x44fe10a8dac83b7) (w 0x81c02083d903cd 0x1bd44ae86df09ae 0x44fc18040419852 0x79e0db823d1d32)) (q (w 0x1f0289fc4390409 0x2ff28a0c7b50b92 0x1e3a8a1c7a5088e 0xd745665145949e) (w 0x45261bd9094a28f 0x98c74c514b8856 0x453e08f8cc4a29b 0x1e928a8d1390f1d))) (q (q (w 0x13bc3624da59b4a 0x88c177515389da 0x1e92111c2651a7e 0x38248024d1b9a36) (w 0x2f0e5e187bca2ab 0x213a4c5c98b0f49 0x18128abc7e7161e 0x2ac40f46058872)) (q (w 0x394429551598f82 0x1eec055885ea2b7 0x457605287b090bf 0x1e928afc42b0825) (w 0x4844d846198c32 0x331c88d8dbaa2c3 0x1a248274dbb83ea 0x14aa8b2c84b22c7)))))))) (q (q (q (q (q (q (q (w 0x171442251679f96 0x77407c51699086 0x28ba0efc1df0b0a 0x1cdc35e871f08a6) (w 0x43ca229c0b70e82 0x1e3a879c9cf0efa 0x32e4413516b88ba 0x45b62eb885b109a)) (q (w 0x1f6a8b7d0890f65 0x1f04438881f1866 0x1e32619c7f31132 0x17243d150ada15a) (w 0x43418882f0a2e3 0x2f5431a8e72a2e7 0x99415c8c0ca2eb 0xff458551778396))) (q (q (w 0x95473451798806 0xf146058ff89cd3 0x315c5f284e09ff3 0x32c45034c57878a) (w 0x2b444b8825f06de 0x3be212fc3c518ae 0x2a440b14c57a22e 0x27364e687a49963)) (q (w 0x45ee2898c0518bd 0x1fd24e3c9c705e9 0x111c3d24e1f9c3e 0x9e62fe8278888f) (w 0x1e92137c26f0f49 0x18d43d2462f8c5e 0x18ce31987a48c6b 0x1e92309c6130f49)))) (q (q (q (w 0x18543d246118c22 0x15162a287a48c2b 0x18f231cc5fd0c71 0x17f42a5463d8bfa) (w 0x182e30587a48a97 0x1e92307c60f0f49 0x17f413b46098c12 0x11362fe844c84ef)) (q (w 0x1e921d7c3af0f49 0x11143d244438886 0x112e2fe844a888b 0x9ea227c5fd089d) (w 0x9cc3d2427b8bfa 0x1c262fe870884e7 0x1522558cab10f49 0x2bf43d245498bfa))) (q (q (w 0x2bbe57787a495fb 0x1e925bdcb7b0f49 0x2f543d24ae395c6 0x2f2e2fe8bca97ab) (w 0x1e925eccbd90f49 0x23443d24bcf979e 0x201e40387a491a3 0x1e924b7c96f0f49)) (q (w 0x17f46014bd797ae 0x25de4bb87a49807 0x1e9260fc5fd183d 0x17f46004bfd97fa) (w 0x30f661e87a49803 0x1e9264ecc9d0f49 0x323c3d2446f88de 0x12ee2fe84ba991f))))) (q (q (q (q (w 0x1e92668ccd10f49 0x17f4559428f851e 0x30762fe8c1c9567 0x1e9259ecb3d0f49) (w 0x17f46964cf399e6 0x34762fe8d1c9a5b 0x1e926cac5fd1b29 0x18b43d2492f925e)) (q (w 0x39c673887a48c5b 0x1e92550caa10f49 0x39f43d24b6d96da 0x39de2fe8e769cfb) (w 0x1e92745ce8b0f49 0x30ec3d2490d921a 0x343e68787a49877 0x1e92753cea70f49))) (q (q (w 0xea43d24ebd9d7a 0x3ade75b87a48753 0x1e9273fce7f0f49 0x2dac3d24bdd97ba) (w 0x3c3e78787a496d7 0x1e925a1cb430f49 0x3ebc3d24f299e52 0x3e9e7d387a49f5f)) (q (w 0x23ca109c2130f49 0x39cc3d248f38bfa 0x3fb67f687a49ce7 0x3cda4ecc5fd13b1) (w 0x18c43d24f378bfa 0x22862fe88a08c63 0x223a686c5fd1a19 0x2aa43d2488f8bfa)))) (q (q (q (w 0x27962fe89e49553 0x1e92334c5fd0cd1 0x17f45b34de59bca 0x34a62fe8d2896cf) (w 0x1e92017c02f0f49 0x9c43d24ff39fe6 0x34d669a87a484e3 0x1e92289c5fd0a25)) (q (w 0x17f41e64ae595ca 0x43262fe90c8879b 0x1e92508c5fd1421 0x43d43d24da79b4e) (w 0x297e2fe8a5ea1eb 0x1e92621c5fd1885 0x1c543d2417982f2 0x2fd62fe8bf48e2b))) (q (q (w 0x1e9263dc5fd18f5 0x17f40724b9d973a 0x8e01187a481cb 0x7425bccb790f49) (w 0x17f46ae41d18bfa 0x401680287a49abb 0x1e92859d0b30f49 0x246c3d241a98352)) (q (w 0x292652487a49237 0x1e9279ecf3d0f49 0x33b43d2511da23a 0x3bce77987a499db) (w 0x1e92704ce090f49 0x33e43d24efd9dfa 0x38762fe8e1c99f3 0x329a744c5fd1d11)))))) (q (q (q (q (q (w 0x38cc3d24ca78bfa 0x2bae57587a49c67 0x1e9252cca590f49 0x44ac3d243ef87de) (w 0x2bfe2fe8afea257 0x1e92381c5fd0e05 0x45543d24df59bea 0x217e2fe885ea2ab)) (q (w 0x1e921ebc3d70f49 0x17f48bd47a5a2ea 0x45d67c887948bfb 0x21ea8bdc07911f5) (w 0x5fc89b517d8b92 0x460668b9048a2ff 0x3d9a8c1c0c918fd 0x24240f48261005a))) (q (q (w 0x19fc06482430482 0x12fc0c8402d80e6 0x1a04016802b1a02 0x3240b1909f0006) (w 0x39fc0ce402d80e6 0x2b7c46d854703d2 0x4616604830091b7 0x416437e82c121dd)) (q (w 0x2c7c3a0883d10e6 0x59c07d91810a56 0x6e48c18791005a 0x3240b1853b0932) (w 0x48c55f843500e6 0xc0158d011baa 0x67410b8674a303 0x461417c8f750c1a)))) (q (q (q (w 0x13ac50288db0466 0x2afc29d8c7b2302 0x6e401581ab1a02 0x3754091909f0006) (w 0xb403980c902c6 0x8ce839887e805b 0xbe6001837d1425 0x3d9c2ce85f52131)) (q (w 0x18362fa8c988a77 0x14ea46dcc0f2132 0xb4120890905f2 0xb60398dd50246) (w 0x3d9c2ce81b91a45 0xbe40b1909f128a 0xb40c38dd50246 0xb42bd80730192))) (q (q (w 0xb603980c902c6 0x26ec66388830009 0xb44dd418783ea 0x14ee016800485f3) (w 0x191a2bdc447143d 0x251641c8fb50a26 0x14ec17c802d1989 0xc5c2c782f2805b)) (q (w 0x139a17cc10309f2 0x243a09fc3c9027e 0x14ee001806d03ee 0x375a2c7c113137d) (w 0x44dc0024cc5817e 0x33160b380c9198a 0x59c6628d8702c5 0x41ce0168792998b))))) (q (q (q (q (w 0x29e418790391d55 0x19e42b54a7984ca 0x309c00281f71ece 0x260c12286f5047e) (w 0xafc53182a31312 0x37544a5819f1baa 0x298e6ea8dce9297 0x2ad400280551351)) (q (w 0x9144a58dcf80f2 0x67c53180a31312 0x17d47b3494b9baa 0x40e65c58e250ac2) (w 0x20d43d8861d1479 0x3d9c2b5867f184e 0x8fc67281f714b6 0xd141a082451aa6))) (q (q (w 0xa8c4c186f50ed6 0x33960369039033e 0x67c12289890f11 0x2fc6728d311b9e) (w 0xc01689bf0146 0x34fc8394ce5998a 0xd040cf86f51306 0x44c0288d530486)) (q (w 0x1b40168cc519ca 0x1442d09066998b 0x28c413816500a6 0x1bd44c182a31a7e) (w 0x3dfa672c06d068a 0x7dc05f907f1296 0x914725823f137e 0x67c036802d19ca)))) (q (q (q (w 0x3f5c2d08a789297 0x2fc07d805300a2 0x59c0b18161226e 0x67c036802d1296) (w 0x300433d84329297 0x339c1f18d25078a 0x1b41bd8ab5204a 0x1bd44c18ea294f3)) (q (w 0x28c1a2907f1803 0x1444d889bf02ce 0x2e2c7128243048a 0xb46628a791296) (w 0x2fc7bc494b80da 0x29e44a5800494f3 0x21ca4a5c33b2136 0x198a53cc86b093e))) (q (q (w 0x14b2532c2ef14ca 0x2740a54cc59156 0x3324043852c99cb 0x21fc42387dd09e6) (w 0x267c6434087906a 0x3d7e7af886e9a4b 0x3de643f80810fb9 0x3dfe40e85c5103d)) (q (w 0x3f5e41985c9104d 0x1e3a7fbc35b1fed 0x1404331502580e6 0x1a6a280c61d0de2) (w 0xb9a81cc6630416 0x1df433142918522 0xec459e50678dee 0x427e4748c1aa0e7))))))) (q (q (q (q (q (q (w 0x23a28c0c3bd1d01 0x3ae45ad51838a8a 0x191a8c2c835105a 0x192c28e51878c36) (w 0x3de443951898eea 0x7ae0f58ef4a317 0x7a60cb81e916a1 0x21ca5a8cdd310d5)) (q (w 0x232c1a04dd38206 0x216441c88cb8c8e 0xb04465518da1c6 0x374e6e987dc9197) (w 0x3bae1508eeb053d 0x1e828c7c0790f19 0x19f458e51919e9a 0x6f46c38ef0a327))) (q (q (w 0x3212778c0050332 0x55a4e8c43913a2 0x172441950cfa19e 0x465e8be884ea32b) (w 0x3a8a8ccc5c90f2d 0xfec294519b8156 0x25744c88737190e 0x349466c45298e5a)) (q (w 0x14a426883f907fe 0x289c7dd45298872 0x1d6c897472d9a7e 0x33660fa854a8eb7) (w 0x3472294c4f10a51 0x6e46ce4d25823e 0x24242a54d9d833a 0x20cc66487daa33b)))) (q (q (q (w 0x296c24f851ca33f 0x1cc0dc8242a343 0x2068138080a347 0x217a7c0cf810f39) (w 0x1c96392873d0a56 0x21fa42fc4391755 0x29fc2a550279e7e 0x19e40db86771dd2)) (q (w 0x46968d1800494ff 0x2e1c00251a783ea 0x469e8d3854b2353 0x3bb677680791b41) (w 0x19e453f8d25234d 0x1253fc78f0cee 0x29447b351a78372 0x46ae160834094a3))) (q (q (w 0x277a8d6cd250009 0x26e603c813b1372 0x46b48788cd916dd 0x6e476449b99372) (w 0x5840b1854b1376 0x336489c89ba99b3 0x33661a9816102c6 0x1a1c4dc8adf1ecd)) (q (w 0x152c7764cd999b2 0x1cc3418ea1035a 0x336418f8687033a 0x61e0c3854a9d43) (w 0x3b2616790c906a9 0x8dc764815b0609 0x1cc0c38da10472 0x56e4dc8cd91d42))))) (q (q (q (q (w 0x61e30e85690c8d 0x15ac88184f91511 0x9044fc91a6846f 0x7d465791a493f3) (w 0xbec8d24a89870a 0x24dc1e64caf823e 0x1df437882371712 0x14742b583430dee)) (q (w 0x27e41228a8908ba 0x59c18483250516 0xa2e4dc8caf02c2 0x446c0d68a510481) (w 0x26e4145819d08bb 0x6744dc845c8517 0x27e6342883e88bb 0x98c21c89851711))) (q (q (w 0x1d2a300c6030c02 0xcfc4a28649072e 0x1d8c3c386fd0ed6 0xe142d385890c02) (w 0x15ac30e8f670bb6 0x16262e790e30a3a 0x169e32486852341 0x251633187811192)) (q (w 0x3d9c2e790e30b12 0x162628e856b0c3a 0x15ac7b389450a39 0x18742d38f66928b) (w 0x5042d645a78a3a 0xcfc300820b0a86 0x1dd43b586fd0f0e 0x3d9c2ed83e10b4e)))) (q (q (q (w 0x1d2a0a0c51d0c3a 0x1924323820b0946 0x1e0437e88c9067e 0x25140a086f10f0a) (w 0x18742c4881d148e 0x3d9c2b583850bb6 0x50613e854d0a3a 0x82e0fa8d8d2349)) (q (w 0x1e644dc814108b9 0x1c8a0a0c28b0416 0x28145c48a5b2342 0x28c0b3817d030a) (w 0x47c4d88d591bba 0x1e648d381f31382 0x2a64323433f8416 0x1be438f88c9090e))) (q (q (w 0xa0a22ec3450dea 0x287c5c445899522 0x56422e84350872 0x3d420acc54b02ce) (w 0x56222ec9ef0b9e 0x5940b085890146 0xe1430e845d022a 0x7cc122851d0ad6)) (q (w 0x1e6419f82430482 0x26e414581410416 0x50653f815b1b0e 0x82c0ce8caf198d) (w 0x50483d81f52236 0x3a220accd871372 0x361c0ac81b7233a 0x21220acc78f1372)))))) (q (q (q (q (q (w 0x43620adcd531576 0x2ffc8d5420b89f2 0xcfe25c8bc48517 0xca2c4c9831a7d) (w 0x127c5ca45a78afa 0x33470e45ad8582 0x2516066888e8c03 0x113a4c2c06f11a5)) (q (w 0x26e61fb81791a52 0x265e24189970c95 0xda24f7cce90a59 0x2bca480d1471202) (w 0xda41904a5180e2 0x19e45674a5194a2 0x2814296883f0e66 0x63c21981450cf2))) (q (q (w 0x55c4578737059e 0x1a0444b4a7f8832 0x2b6442289f3059a 0x172c2078a7f0f12) (w 0x1e3c06282cf0146 0xd7c1ae80630f1a 0x2944233846b0882 0x10c026804b19aa)) (q (w 0x59c0a2884a94ff 0x1e74728852c9513 0x103c0c78419028a 0x22bc1f9873715b2) (w 0x1e3c544815714fe 0x28c66a804b0086 0x18c3c680c5059e 0x2944233846b0882)))) (q (q (q (w 0x105c2448c9f000a 0x29fe0868b4c94a3 0x2aee3cd87931f52 0x1e52567cb411d51) (w 0x2c047194ad9a15a 0xc1c55d40e581ca 0x15402980e50552 0x10d47e38005078a)) (q (w 0x10541678ad90762 0x122464f80c514a2 0x22fa5a6c0a30f1a 0x17343d04a7f94fe) (w 0x1544ef8bff8f3e 0x122464f8005078e 0x2d365288b4d0f1e 0x2d32657d00f10ed))) (q (q (w 0x29442448c9f11f2 0x29b42be880091f3 0x23e4068813b0042 0x19e457b4a519762) (w 0x1754456882f099a 0x5144c94af78f1e 0x17c0c7c18f10ce 0x264e6d987990d0a)) (q (w 0x41aa0c7c18f0f31 0x5146a981011a0e 0x17c0c78aa30cf6 0x36cc12281e31326) (w 0x3e9457b82411466 0x3440bd813b0042 0x1e3416784350146 0xd7c6d88ebf0cd6))))) (q (q (q (q (w 0x23e4528844908d6 0x369477f41019762 0x63e224844f06be 0x152c580844506c1) (w 0x159c53682dd07c6 0x840c789938042 0x19ac47c8101000a 0x4045d890ac8203)) (q (w 0x141c48e41019d7e 0xb3c4908ab9031f 0x12c0218a8894a3 0x124029814495ef) (w 0x2d3457b8416969b 0x11ac0b382cf1096 0x29465288db10892 0x10d405183b11575))) (q (q (w 0x4044dc878d14a2 0x33548c84a5191f2 0x23045a18fc69577 0x1e3c0018abb082e) (w 0x23e42278a5119aa 0xda440248c18202 0x23041e28cd5088a 0x119c48e4a518202)) (q (w 0x4044608a510896 0x35747d3491d91f2 0x315c2d2804b0852 0x335448e8a6d15e2) (w 0x40446083c51372 0x18c853410191f2 0xd8c21a8d21090e 0x137626e8799078a)))) (q (q (q (w 0x137449085071571 0x2c840a944dd859e 0x139c07d811b1096 0xd8c167843509ba) (w 0x1e340518799078a 0x211226ec101091a 0x121c3cc48c182e6 0x19ec59e905291f3)) (q (w 0x59c42587a3169a 0x2c847d4491d859e 0x26e43cc891d1243 0x113c6d884350d0a) (w 0x2476224846b06be 0xd8c21a89210f31 0x5e2490c2cf1572 0xe1c48e892107ee))) (q (q (w 0x1374224844f06ba 0xa41b1878d0146 0xa40028101091a 0x10ac16e41018202) (w 0x840148a6d13fa 0x9c4c9810101ae 0x137608080d70052 0xb7426e867f0865)) (q (w 0x35c014802107c6 0x2476225835d0202 0x24742228a612005 0x8401482dd14da) (w 0x226a48ec10101ae 0x414035492190d2 0x29844fe406b806e 0xa453682dd088a))))))))) (q (q (q (q (q (q (q (q (w 0x26e608080d70042 0x2092528c5f91be1 0xb720adc15b1aa6 0x282c7a68a5194a2) (w 0x35c16e89b90896 0x120a4dcc4dd0202 0x21e424f8abb9612 0x26e64dc8af79122)) (q (w 0x1e6421a80a31572 0x1374010802914da 0x40406b82dd0832 0x28c4dc4c57923a) (w 0x13745368799086a 0x8401482dd0832 0x26e648e810101ae 0x405a59acb351541))) (q (q (w 0x19f459a90eb16ea 0x26c07080e30896 0x59c82782190132 0xc0698c571372) (w 0x137c1f184dd0036 0x29b42a3841709b6 0x40406b80210052 0xa40138993123a)) (q (w 0x862225c10101ae 0x2fc210cc35f08ce 0x75c54480f90316 0x83c130812f00be) (w 0x28c6f88f592272 0x62e00d80270006 0x2a246148a7f10e9 0x91402f86f50cf6)))) (q (q (q (w 0x62c6f88db3115e 0xec43c6846b086a 0x41ac09786891ef6 0xf3c6d288ad2272) (w 0x34c66b8db1082e 0x11241af80210146 0x112c22780270006 0x34e08080d70052)) (q (w 0x62e43885c710d9 0x10cc16e420f94fe 0xd7408080d701a6 0x34e225844906be) (w 0x127c67544dd8cfe 0x21dc44584f1123b 0x1e724dcc86d1112 0x2a2639b88039006))) (q (q (w 0x2ae24dcc5d51371 0x13744dc8b358d0e 0x29443c784170762 0x1a140108799086a) (w 0x9c6d280d30cf2 0x35c014844b089e 0xc77f40d38202 0x27ba26ec0210052)) (q (w 0xb7420b84190762 0x13724dcc0210052 0xd7c08080d701a6 0x3e9a069c44b0892) (w 0x14538890100e2 0x34c24680c30886 0x112c5a084168897 0x112e069848d0186))))) (q (q (q (q (w 0x1ea426ec4f11371 0x22b24dcc79d0f36 0x298401389ef9b4a 0x33c47b8443091a) (w 0x34c24481010896 0x1e34107906a94a3 0x29841d88a512272 0x8447b8da5082e)) (q (w 0x112c0678815004e 0x40421a80a30886 0x83e069848d0912 0x23dc50586791371) (w 0x40421a80cf102a 0x1224246820f1796 0x202c002444b81a6 0x1dbc20b48f7a25a))) (q (q (w 0x1e743ff83c70a5a 0x23dc4eb8419000a 0x26e60c4814491ef 0x275c45784191511) (w 0x12528c2211f52 0x23dc528878f1dc2 0x10c4dc48f78f1a 0x141e384170096)) (q (w 0x275a528cab9209e 0x19e450584151486 0x112c0618a5111ee 0x119c23581010146) (w 0x1224246820f1796 0x364c3a0420f81a6 0x1444827879d0a5a 0x13ac0de81971412)))) (q (q (q (w 0x1524273859f1602 0x3b84025804d0b4a 0x29b403183c31e56 0xda40028af10832) (w 0x110453683c30042 0x404051820f088e 0x27f2107c0d3091a 0x152c225c66b1a62)) (q (w 0x11041b4820f088e 0x20122d2c0d3091a 0xda42d288f799aa 0x83c0698441091a) (w 0x16941e2844a8b4b 0x34c223820f0a96 0x298416e80048897 0x16941e284410896))) (q (q (w 0x1d5477a444b81a6 0x152c69b8c8100e2 0x1c43aa890e8b4b 0x282c68085a50386) (w 0x83c080802715da 0x12242468bcb06be 0x90a0e1c44b01a6 0x275e03885a58eaa)) (q (w 0x200228fc04b0a3d 0x34c4225848d13ae 0x83c2a580d30386 0xf3c5a580048387) (w 0x12345e5835f0386 0x83c069844b0912 0x275e564819c8387 0x30fc528c60f060d)))))) (q (q (q (q (q (w 0x105c7198055074a 0x294469b4b41a12a 0x2d040018071009a 0x83c24489fd0a3e) (w 0x12340e184431202 0x40c228fc10101a6 0x33541d88f5f14fe 0x20142218901086a)) (q (w 0x83c22580a30a3e 0x70c22189010f1a 0x269a28fc0d3091a 0x1d545a68ef50132) (w 0x413c8c8807119aa 0x1234107844b1572 0x59c00180cf01a6 0x146a528c1010a3e))) (q (q (w 0x23dc55c83bb0cfa 0x2404107844b14a2 0x34c24681c30886 0x8450a41c38a3e) (w 0x112c107848d000a 0xb720e1c0d30386 0x2f9420a420f94c2 0x34c2468a43142a)) (q (w 0x10ac402444b8386 0x112c46984150a37 0x112e0e180d3091a 0x1fbc40d8e231115) (w 0x30cc3c585c720d6 0x10d433d853d0432 0x25fc221846b0856 0x4bc65e89090f12)))) (q (q (q (w 0x105420b8a6d1212 0x1e3c2158f94825f 0x105400280c3025e 0x404335844b11a6) (w 0x4be0e180d3091a 0x105a225c54914e1 0x159228fc3c711b2 0x28242258197037a)) (q (w 0x146c1e3851f082e 0x14f4221846b03be 0x1a14503842712fe 0x1234244867b0d02) (w 0xc06781c301a6 0x243a0efc101025e 0x110c2a5868111e6 0x105402a897f0856))) (q (q (w 0x77c770807119aa 0x12340e1812f0006 0x31c2069c10101a6 0x32424680050a7a) (w 0xa420b412f81a6 0x31544a4800509be 0x119c097844f0a7a 0x4be069807912fe)) (q (w 0x165c0fa82751541 0x90c56b8a151592 0x1433580291e86 0x2a820e1c0d300f2) (w 0x2b2412182750aba 0x31c455e8051164a 0x14f44a481c3023e 0x10ac344867b0d02))))) (q (q (q (q (w 0x111422180d300f2 0xf3a097c97f025e 0x8640ae841713de 0x108c2158c711b2e) (w 0x111409780d308d6 0x31c433541c392fe 0x70e069853d0386 0x101c1c38b3d1009)) (q (w 0x109c33d81c30052 0x110c09784230856 0x327445641c392fe 0x20144d280050052) (w 0x109c0e1853d0d02 0x70e09780d30856 0x3b040648123089d 0x70c06989a5000a))) (q (q (w 0x31cc22741df8a7a 0x8660698de1017e 0x354225c48d18e1 0x70c29e8219000a) (w 0x8664bf846701a6 0x1d40648669089d 0x70c0ef88050432 0x4be069842b025e)) (q (w 0x10540b0848d167d 0xb74002806f1636 0x2012097c12f01a6 0x3c1c224835d0de6) (w 0x31c3429021000a 0x70e069812f0196 0x113c59e86411009 0x3154203838702c2)))) (q (q (q (w 0x14f40028c7100de 0x108c21584270cf6 0x1e620efc97f08ce 0x70a10cc0d30196) (w 0x4bc06380cb03be 0xf14690412f81a6 0x1bca0efc4490387 0x77c1ae835f0866)) (q (w 0x4bc03c80050c82 0x101e06980cb018e 0x2114412855b1091 0x77a211c83f1086) (w 0x4bc50584490242 0x34a0efc0d30196 0x1bc0ef451b8d1e 0x12020efc0d30a36))) (q (q (w 0x201228fc52f133e 0x101c06981df203e 0x2aea0efc0d30d1e 0x10d420c8b1d1f02) (w 0x1c7c39b8f9a880f 0x59c33f8e1b0902 0x10540b083630cf2 0x28c2038f071636)) (q (w 0x2f4167812f086a 0x146c03781df0432 0x77e097879d01a6 0x1e7210cc4db1b61) (w 0x252c69b4481825e 0x136e0ef80d30192 0xb7424184191611 0x28c3cc80d510ce))))))) (q (q (q (q (q (q (w 0x146e0ef812f086a 0x3734279814b1b95 0xd04297852d0612 0x255a2adc6f50e6e) (w 0x260c1518acf033e 0x14c02480550ab6 0x11ac2338441079e 0x106453084250812)) (q (w 0x28c2a584db189a 0x34c28d848d0192 0x110c480800488d7 0x146c064848d08d6) (w 0x11ae240867f01a6 0x1e6406a840705b9 0x11ac0ef8790880f 0x11ac33f828288d7))) (q (q (w 0x101a235c79503be 0x12040ef812f0146 0x34c23583c71452 0x11ae51480d2880f) (w 0x10ca26dc90f0f1d 0x14b22adcc3f074a 0x1ebc27582a30c9a 0x27c5428d790296)) (q (w 0x9840c8879105ca 0x373c54389b11592 0x3e9c221841900de 0x156c2a586091c66) (w 0x27f48a480e5033e 0x3240ef812f0146 0x34c235806f0912 0x14c1dd804900aa)))) (q (q (q (w 0x101c240846b078e 0xf8c4c983ce8093 0xa40698075004e 0x1240ef80d51ab2) (w 0x1122072c40713fa 0x1ee2172c35f076e 0x120c5d58fe109ba 0x39843c887370e3e)) (q (w 0x105420c851b0cee 0x1d401480e50786 0x1204024879901aa 0x77c06984350146) (w 0x22dc16289968093 0x20643dd887b10fe 0x28c341851b10ce 0x77c3cc812f086a))) (q (q (w 0xf0c2278da50d0e 0x35401480270092 0x146c50140e583be 0x4bc691867f025e) (w 0x35403a8161004e 0x1052203c0d303be 0x1d409784071416 0x77c06a802901a6)) (q (w 0x12062e28878880f 0x1a0c097851b1d99 0x137c8168407041e 0xb9403a80e5079e) (w 0x1240ef80d51ab2 0x3244e540e581a6 0x462c41a440781a6 0xd4c4d48fa689bb))))) (q (q (q (q (w 0x5844fe91490ab6 0x1bc02983bb00aa 0x2f2c097868708d6 0x3942038489091a) (w 0x12235c0d30092 0x282c576451b98e2 0x101c235835f0d0e 0x3942468049025e)) (q (w 0x1241e38a288093 0x2a42024c0d301ca 0x3960698049078e 0x1bc4878acf0f1d) (w 0x184a203c3cf00aa 0xd8c2ae8f6904c6 0x3444576446b833e 0x90c4d4879108d6))) (q (q (w 0x1540378469086a 0x13cc48e4469879e 0x19fc43787d91122 0x11a44028a031e9a) (w 0x28c0b0817d080e 0x2ec1d8812f086a 0x112422781df0f32 0xb941e7805300de)) (q (w 0x3940698049017e 0x34c02480bb1396 0x34c4bd8d210093 0xd8c24688f881cb) (w 0x105a172c4350146 0x12420b4407930a 0x283407280d302ba 0x39606980e50242)))) (q (q (q (w 0x1457b806f1149 0x5764028f4d0cfe 0x2bdc29686771f79 0x13c4296446990f2) (w 0x19fc44c8f5f10f6 0x5f489b446b8cee 0x135433c8a048ab7 0x21ac416887b16a2)) (q (w 0x1ebc24f8b0a8f5f 0x11ac2ad914f09ba 0x1420c84690b8a 0x10d4051815d158a) (w 0xd8c024812f01a6 0x123407280d50f32 0x1cdc39089cf0052 0x3560ef82e50e3e))) (q (q (w 0x17ac72686771679 0x9d40cc81bd1836 0x7dc4b78c591ffe 0x2d0c2a28bd7000a) (w 0xd741c380d506be 0x1234014844f0892 0x101c072804903be 0x219a024c0d30092)) (q (w 0xa403a812f146e 0x35606980bb0192 0x58407d84d90f35 0x3542418721139e) (w 0x1d40b384350146 0x34c06480490f32 0x58206ac3b1079e 0x105c1f180d509be)))))) (q (q (q (q (q (w 0x34c00280750052 0x356206ac04902ce 0x1240b381df0896 0x145a072c0d301aa) (w 0x1a1c0b3815d9c9e 0x1bc09784491416 0x34c07280bf01aa 0x59c69940e58092)) (q (w 0x4be069806f0092 0x4bc0728b1b02c1 0x59c06980d500de 0x2e044fe40498092) (w 0x2e0448781f70092 0x1c40248003059e 0x122c25a88fc81a7 0x35434380d281ab))) (q (q (w 0x12464640d380e2 0x4be024848e81cb 0x1245c080d31159 0xb3c00180d7019e) (w 0x25cc45641bd8d0e 0x16c1dd818908aa 0xb9402580d485cb 0x3ac25e84b51202)) (q (w 0x6f424580e301da 0xc06780d701a6 0x28ec30a40d3859e 0xbc0228333151a) (w 0xcc42df40eb859e 0x3b602283f50666 0xfc41e0854b18f9 0x6b456a41bd80a2)))) (q (q (q (w 0xcc40ce8f8d0f1e 0x6f402280ed065e 0x12c02d80eb113e 0x10bc08c811b00a6) (w 0x12d425c84bf0312 0x24d47b34045897a 0x26e41f88ca104ae 0x50c1978331033a)) (q (w 0x11425e805b0312 0x35c573848901c6 0x34c1678003019e 0x38e712878e808b) (w 0x74c0ec80d31f1a 0x144431c829a81d7 0xb3c696897704f6 0x19f4344908081db))) (q (q (w 0xfa434190b301da 0x50c018835d0742 0x11c0ce8189028e 0x3ac36b814300b2) (w 0x33c0c480d701d2 0x11406982cf0006 0x3e4570894080b3 0xc067818900b2)) (q (w 0x328202cc045059e 0x3a60c4835504a6 0x674075c2571941 0x34c0c4835501d2) (w 0x33c02c809901c2 0x227a02cc2cf0006 0x328412b8e25035a 0x16602c86d701a6))))) (q (q (q (q (w 0x74c0ec823b1941 0x1b5c09b894101f2 0x14402581890662 0xb8c075835481c3) (w 0x300c01840e98312 0x8fc4d382df1c6a 0x227c7c68b430f1e 0x14c07481891ece)) (q (w 0x14406980e101ae 0x11402c804b0236 0x1a1c1678003019e 0x44ea02cc8a9008b) (w 0x448c06f40d38156 0x1042070c3db01ba 0x3a60cd82d31d1a 0x3ae5c080491ff9))) (q (q (w 0x17e450740ed984a 0x22ea07cc0770dba 0x67c4c4414385da 0xafc11583448313) (w 0x15146118e08837b 0x766620836883a7 0x39f41b0847322a9 0x8ee2a28bcf087a)) (q (w 0xf0c075837b03b1 0x23c46368c0a83b3 0x2fda172c4470786 0x461a176cac30146) (w 0x6cc6d2432f8ad2 0xcce2a28ef88663 0x1514075846f1b5d 0x14341ce8c8e86ab)))) (q (q (q (w 0x32b21e0c4470786 0x5340ce43cf80ee 0x460c0fa8e7f1b6a 0x1064176414d8a8a) (w 0x16cc79642ed89d6 0x96612c824087d3 0x439a1fac30f20b9 0x28c0ef815301f6)) (q (w 0xef458984e483bf 0x10be6c880ea880f 0x1af41a28d5102ad 0x352c4b9444b8dfa) (w 0x6d476f8004889f 0x220433e883e88ab 0x3a60748cf488d3 0x11ae1ae844917a9))) (q (q (w 0x1a042af8c9d1a02 0xc6d285450d0a 0x2ed4680446f8cf6 0x3694342867b0abe) (w 0x11ce23785451a4e 0x18fc2cd82390829 0xd7459e8c3d0796 0x2ed42c288ef06b6)) (q (w 0x75434286810cf6 0x15146938da511a2 0x2f52239c47308de 0x16dc3408c9d06ba) (w 0x184430c8beb1ae6 0x369446881d50a8a 0x35cc64e4489939a 0x110c779819d0d02)))))))) (q (q (q (q (q (q (q (w 0x23440ea854506ba 0x122e23984891b4a 0x15e4154863f0c25 0x11241b08e13092a) (w 0x359c70484890916 0x23446d28545139a 0xd6c59e448988e6 0x2f744b78e130b0a)) (q (w 0x2f5c689826f16d6 0x7542a2848900aa 0x11ce2398da511a2 0x11be239846f0009) (w 0x112433d868117a9 0x15146b3836106ea 0xf1c5b6437588de 0x39342c2802b000a))) (q (q (w 0x11ce2a285c3032e 0x2d0c4e684430d0a 0xdd41ae846f1ace 0x343a244c6810a8a) (w 0x39342c282a9213e 0x170c23981970922 0x38245a189cd0d0a 0x25bc1ae846f1ace)) (q (w 0x1224340854506ea 0xacc13a42a98cf6 0x2f545cd844886eb 0x15433d846f0d02) (w 0x2df2239c2a917ae 0x154239835f1aae 0xaa4237854517ae 0x12263428b3c88e7)))) (q (q (q (w 0x11cc2ca867b06be 0x9bc60d448b8552 0x9d226cc5450332 0x369c26c8d130362) (w 0x6641ba41b18a8a 0x6c41cf85851722 0x66470641b18a8a 0x7e40d88aa11e52)) (q (w 0x12341c08005176a 0x16c43408bd50892 0x19ec237854506c2 0x122c15484730b2a) (w 0x19ec1ad84888363 0xaa615484730b2a 0x6c21bad1210f21 0x42c0aa41b18552))) (q (q (w 0x6b412c406580ca 0xaa635a90e884b3 0x3f1a1cfca5504e1 0x36b4738878f0a8a) (w 0xd02237ce8b19ea 0x2a6a239c1531162 0x7743c7854718f2 0x6742378dad1ce2)) (q (w 0xca44ad8e8b19ea 0x11be4868f3d064a 0x2ca2244c8c702a9 0xab415983431216) (w 0x122445782b70dea 0x8f4031824502aa 0x6dc75f81f51212 0x6742d78300855b))))) (q (q (q (q (w 0x1366283853e8917 0x2ea41e18fd51e09 0x242488d81c089bb 0x2f641b041c18f1e) (w 0x2ac22afc5b50b26 0x289456045938786 0x41d486e8bf08b2b 0x43740a945af85d6)) (q (w 0x22048478b688b6b 0x4342da45bf8612 0xd1452e87b08bd7 0x43a43a086fd185a) (w 0x43a44a186608c23 0x13b45ae463989e2 0x151455044ed89de 0x111c5b990048c7f))) (q (q (w 0xcbe19786128daf 0x1b761b08e091a99 0x175c6028ceb1099 0x59c80e47219eb6) (w 0x2f5c1d886870e42 0x1e3c0d88c9d0b62 0x111c32a8c9d0cf2 0x3f044688497086a)) (q (w 0x447424c8cd11c12 0x2fcc1c08d492136 0x1242390c5450006 0x1b7670486dd0886) (w 0x31643c785b11f19 0x1540fb8bd707da 0x1b746b38721000a 0x376c41e46dd8a8a)))) (q (q (q (w 0x28c47d47af907e 0xa8c45bc799114b 0xd1437a898318ce 0x231e03182310456) (w 0x106429783f31185 0x12e425e8c6b10f6 0x1e647fe837b0932 0x28c05280b70f82)) (q (w 0x27ca461c81f0676 0x230c469c1570dc6 0x207c1108805118e 0x230e7fa833b1d86) (w 0x231c4f986e3145d 0x3a643c746e3816e 0x2366016878e918f 0x18ce3d286331ce5))) (q (q (w 0x1e96131861b0c25 0x26aa47bc4a10a5d 0x454a47cc52f08a6 0x3ec6dd48fd9e2e) (w 0x24765178b5900c6 0x2506150899902a5 0x36924a1cd4317b5 0x12e455c49778702)) (q (w 0x1c84013897692f7 0x25de1bd8c7c8e43 0x261607584bf11e5 0x7c619481f11421) (w 0x2d0c2a280531a8d 0x186c332499383f2 0x1adc131877d0c2a 0xc5c05b8b111bbe)))))) (q (q (q (q (q (w 0x267e35a82d49333 0x15c24d4d08f0f1d 0xf6c367474f8e9e 0x26e6892852c8d9f) (w 0x2bc24e5ce77112d 0x444a4f7ce3f1672 0x5be15f80a502de 0x27ce7e2896507e9)) (q (w 0xfec1fe8f8b0909 0x23e605b88f91407 0x22b2512cc010ead 0x408a51bc8050362) (w 0xee44fe4a518872 0x309a52ac41311f6 0x28ba4a8c4f112a2 0x3d9a52ed1ab1162))) (q (q (w 0x3b12546c89f0362 0x2a4641991070622 0x27f2550c91d0f1d 0x1ada55dcf6712ee) (w 0x2dc2394abda1e6 0x2b06422881f1d86 0x14ac874828109d9 0xe2c46487370c92)) (q (w 0x237459586b9115e 0x2b0e05b8b59165a 0x207c4228ec302e6 0xe4c2764acf912e) (w 0x192c29590e90502 0x22bc46487370c92 0x54c46e89410d72 0x20147d3859895c3)))) (q (q (q (w 0x11be2378ae495db 0x3d9a57bc2630541 0x1e52584c89f029a 0x53c0b44b138d0e) (w 0x2ca60988e0282d3 0x34b259cc0c718fd 0x5b47354b3f859e 0x29260fc8a4882db)) (q (w 0x27da0f8c19b03e1 0xc8a7416982d2 0x506016814093ef 0x2c52392c47b0e49) (w 0x30725a0c0eb18f6 0x9e41584b4b8376 0x776477819903ba 0x9e6456905113f9))) (q (q (w 0x35742ae804b14d9 0xf140db88051df2 0x124274427984f2 0xac61e2812111d6) (w 0x406422386410641 0x190622283c50096 0x29843398b432321 0x348403884e9088a)) (q (w 0x3e5c7b848eb878a 0x1e2c3c980ff061e 0x1e3c4258aad0f1a 0x2d360bb879c91df) (w 0x23bc28380030cfe 0x3484031807111d6 0xac41fb8179059e 0x1d0a475c3c509ce))))) (q (q (q (q (w 0x1c44028b3d1fda 0x23ac08085110386 0xac41e284e709d2 0x2d0c402410186b6) (w 0x18c026807111de 0x70c1fb8179059e 0xac41e288eb0202 0x1bcc1f88aec8203)) (q (w 0x2ac40808c3706c2 0x139c274844511d6 0xdc45034101878a 0x12c1e288a68e87) (w 0xfac58d48eb8202 0x5e432082b11c02 0x23be080811b07ee 0x38642cf85ed1a79))) (q (q (w 0x23bc1b088070a8e 0x2b441e2804b00a2 0x190408d8e0111d6 0xac41fb81790202) (w 0x2d0c4ef91908c83 0x404028804b0c82 0x17dc2094101878a 0x6dc03887051c4a)) (q (w 0x201e33f88908c83 0x4042a586412321 0x119467d4641878a 0x11961bd80eb1202) (w 0xf1423d8b251ab9 0x1a1455c447b8202 0x1904038880091d7 0x37dc07f82ec91df)))) (q (q (q (w 0x392c712892909c6 0x32bc27f8969048a 0x3aa482390570f1e 0x3fe428b90551c8a) (w 0x104c20c8a610882 0x1e6463682cf22be 0x23bc1e2864108f6 0x11ee2c185ba81ff)) (q (w 0xc1c6848d0b032e 0x302c0268595060a 0x139c6368d210092 0x34a40928a930cfe) (w 0xb3c1e2864101fe 0x30643c540ff8202 0x168c3ce87a90f26 0x1c24425915f0832))) (q (q (w 0x357408d804b1636 0xac42a484651a52 0xb3c1e280ff1e56 0xac67ca80ff8202) (w 0x1e3c4ef8add13f9 0x12c02880ff0562 0x3fc03883208563 0x2aca07fc2b10386)) (q (w 0x24c420742b18092 0x10bc56688d488cb 0x25d420f84e706c2 0x4041e28d29024a) (w 0x353c23244e381fe 0x139c20f80490a12 0x4041e28d5d09d2 0xe8c247441f81fe))))))) (q (q (q (q (w 0x3654284836f082a 0x119415884e088cb 0x4041e28003156a 0x107c02584e301fe) (w 0x19e413c8c1c8563 0xac407f84e10092 0x9e61e2810109c6 0x12c13c88a70a11)) (q (w 0x9e607f83c5083e 0x277c2a486791891 0x9e40388d2100a2 0x3fe1e2810101fe) (w 0x2ad40018051121d 0x348407f8071078a 0x147a080c071078a 0x132414987e91c36))) (q (q (w 0x1a0c1a989a70f3a 0x54c3c642798f32 0x194c45780f70fd2 0x1a2c1a186f50ca2) (w 0x413c3c5815b0846 0x386c4ca42b1831a 0xb9c3c68a450f6e 0x9d430982b10cee)) (q (w 0x310c21a82791592 0xfac827803109c2 0x10641b188a706c2 0x46c07d87990826) (w 0x3fc09080d7024a 0x392c1228e2f150e 0x144121855d1e56 0x1c4080890319aa)))) (q (q (q (w 0x104c50583c50006 0x9e61e280711c5e 0x45a43db828308e5 0x56c425878d03c2) (w 0x1a2429e803109c2 0x1a04568897f0cf6 0x38bc2ae8f2b04f2 0x229c66a8a870486)) (q (w 0xf1403889030826 0x49408d805101f6 0x3fc001812101ae 0x2c845ac40318202) (w 0x2dc7bf4101816e 0xc469041e193b6 0x2242018c3c500e2 0x207442188311db2))) (w 0x2799126 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,4612122900030191558685),(10,846849518089030855946956030024),(17,842273745229897842),(22,118210050777247),(23,995415378846400626),(24,120410416210059),(25,1035928528602734689),(26,309514329630138465305336471574),(32,1393949039022681677936019624959045249339228186),(34,869281600038428811),(36,14161666199),(43,1121499123834839191),(44,7932969233295145640087),(48,83569393803297),(50,10551947481160811274251),(52,708167596529302768272017711126),(53,23576230405468593735196678),(61,8523413671237714567306),(63,15089792466903625818127),(64,2332717292293651395036583345496090),(65,28110329535413350150782982),(67,41210611604508805926315721856813498400),(70,846853145309220565352855535686),(71,34456525915544701768908806),(72,28110587807869520008265734),(73,916177787583101432530488442964),(74,1013428126947156118),(80,65289816399338940839149704),(86,131953609793590),(105,11437526309087280939033),(106,8006855315719552426126),(109,4612122915974116999197),(112,381131705011954687059855483829009095147526),(113,96768164454446),(114,972895730905194647),(115,8006819269330750095513),(116,1121499123834781831),(117,127008090284239),(118,1121523315238363340),(121,55616786528941771532173446),(122,65289853400914029070958728),(124,1085494517682266247),(127,120410416275595),(128,26297162157928485549760538),(135,1824007880823758854),(149,9150422813657874776121),(151,972895730905170071),(153,162181455118376),(154,128658297241686),(156,240188176272918688670088126495),(157,963884132261617799),(158,96720965439677298989531168),(159,581898013425370781073156456587),(160,5030609566527761580877169369702446),(161,767549120744280908782603853851),(164,56826155070416369027842188),(166,8855495628299160641650),(172,69823362131476081516896302),(173,1135012671697158205),(174,67706930168806899335651361),(180,4543799551110257259754182165364767),(181,19647221536763092773609498),(182,3579082731498452017181),(183,37783174906860529969782809),(187,1117019163707097185),(188,102816619053134),(189,136903090692231),(195,13873000950870357991480),(196,50475051293364720217825302),(197,131956832157786),(199,8302021235300434681995),(202,222104838832168),(208,11437526291494759424041),(212,8670811988390866919538),(215,8597025012095827361942),(216,1058472921126355058),(222,96716463893623736394522639),(223,851283145722814619),(224,71032878246906565814698030),(225,986402128183541899),(231,127006882013353),(232,9334894774494520754291),(233,8892389116448593272946),(236,8892389116448727556303),(237,8670983143871089336518),(238,5030631863352111817015977063923827),(239,708172734943746126729409986591),(240,8855491097759551512599),(243,8523238035801391882410),(244,8486344547104082747565),(245,932341891634405515),(247,1425521),(248,8670811987840976789619),(258,19109802617489906538005272892369387551),(260,4612122915974116933661),(261,104576695600647841765367834),(263,1085484072321605767),(264,1040455772226838663),(265,1058472919582482546),(268,121510397894859),(270,309512515282083774287235506198),(271,1121524412870746278),(273,6369444173129812637842476311650351),(275,3288653839),(281,9150593986731289845789),(282,97318255845422),(283,9298212968722586116187),(285,8892389116448727556210),(291,277330306866150151540777033775),(293,765690009562390577),(296,4132304886632685076520),(300,1085494515534733454),(302,1008920128266493985),(303,1013430327111704715),(310,5801393134317497642352485331558432),(311,100617462112370),(312,6936818041063652671602),(313,102816619585650),(315,100067639189619),(316,6490995069910369124448569723273248),(317,102266796662899),(319,34456489031063754745643026),(321,1116998272919207993),(322,960756330244797690802749276192),(325,299610809352780439751368302624),(327,8338914727845095194738),(328,9150449855604658192552),(329,7969808679346279465096),(339,1062978719843836079),(340,10588994101595125514272),(342,581901640830118012546023940122),(349,1842038771873669164),(353,1751932692720738310),(355,11806208973589042167833),(359,1581239),(362,12987052816778924843040),(363,136355146301553),(366,114363102060679),(368,75264635128894884081279129),(370,72846451587902581052252274),(372,12987052816778589241376),(374,547234484875516184432147161114),(380,940939013525403961419945697309),(383,27506087995559712257204238),(400,1966254),(405,96767426256942),(407,113647624244424871515144248),(408,8671010155020405497970),(409,71032915284523648158122098),(410,8855419053355559501905),(415,1013428127752511641),(420,623994324019910590635405590667),(421,136355549888632),(422,869297544165146785),(423,2535585955985303265378411156332566),(424,136355549855864),(426,71032915266509249380204658),(427,19109802627395240610011181250073182240),(428,220457719136328),(434,3579060206902842753046),(436,1085484072322023622),(437,4178651795082777512440015679045646),(441,111834936590378910347878450),(442,55009334895268107410202638),(443,118210990121095),(444,1040455772226904199),(450,128656686448704),(462,1058466323519627465),(463,56523739202121217682391154),(468,1049459124130234482),(469,1085496714557874315),(470,130869429999517199419834399),(471,1139545409791606890),(473,69291121041790809157195973726378098714),(480,9335110967620418527346),(486,70730241085243671794761843),(487,968387731083411591),(489,61961580816872893132931112),(491,131956630732914),(495,708154901664426648692720926751),(497,113813212414094),(498,995415378242396298),(500,1085496716369977517),(503,8338910223695779127410),(505,131954280636463),(506,11584848044704326213661),(512,29319845736435318991872026),(515,4766911016672049768654339180806282),(520,1121499123901980838),(534,4868323061667661323153301015036044),(535,1040453024387555530),(536,12987016787981905813536),(542,1085496717980950733),(543,846853145309220564801958363154),(545,118211795902578),(546,120410819158130),(547,120410953375858),(549,1072108970650359255324858507286),(550,119860996235379),(551,71032915311550745426919631),(553,106690950599804599530684447),(554,8670987648568080588967),(555,57491484122092335728539755907505143818),(558,9298212968722585886781),(560,1085463729074856075),(564,123153624596544),(565,623996741871657931576532607090),(567,842273747042017394),(568,74961665934843113161072789),(569,19647258430245742634549270),(570,1085468127255675049),(571,12618117929805699014681),(572,75263749811297729922900116),(573,5030634338325422321666999583088808),(576,128657893761120),(580,19647110820264355939172366),(581,463044889616795194943287378070),(603,1013431426891849943),(605,9187460451637516640371),(606,119311441690777),(608,123709622419609),(609,12618009843414642122777),(610,32342344752912628957028366),(611,14832836817),(613,1008925627905581208),(614,4665493998454194643506903682244640),(617,8080516178032161185927),(620,8302021240248908120221),(621,8486322022506594091054),(622,76171182131347190535807111),(630,307044495029292585181373857844),(640,63140865400600210088290008187105935388),(645,66196547657538609962229900),(646,1139531116342493384),(649,9298276019114752237646),(651,123158188490785),(652,139103053611165),(653,932353985255563398),(654,136355147006072),(657,1059731987518848873676346228762),(660,37783175050993312446734415),(664,299616551934913576221182001177),(669,8671005642625087955083),(674,129208120270962),(676,15436898419),(677,15705333875),(682,13651113095330674655303),(685,788217356501590155),(687,76473302905780356982857842),(693,138554170261628),(695,299615343304291390973695868972),(697,968387731620216967),(701,70730241089747271422132338),(702,8634008573885799587975),(703,932345739991900206),(704,4543789635498434097596882393235481),(708,15237528551280588808230),(711,788217356501565579),(712,1062978718568669323),(713,8670956121173276180594),(718,15705358542),(722,70730204160225930347069582),(723,579425459257975626493840007265),(726,36574175444400187866800160),(727,4421956529798799172582221770121238),(730,18136064199188913963876374),(732,1058458625931321514),(734,9298167939323516395550),(735,623989486730122071433989062717),(736,1135037413930401981),(748,14905473672996545216558),(750,37783396492999085485949016),(752,37783101264017565484982304),(757,27505276271257128777539606),(766,343045836346250665029640582780883600605216),(768,7932937721842857205875),(770,15385107038258567241778),(772,134705409843314),(773,134705409581170),(774,136355079987377),(775,124808731189362),(776,30908242676918713102727459530913218592),(777,134155586650226),(778,134154512908402),(779,1099002567986659442),(780,124258908258418),(783,13872496542212319518776),(784,8195009592078595304595239553302568),(788,36272091640008665385730100),(789,931043344219167655751412285492),(790,1139547610090455154),(791,136905640812658),(792,1139528917520367730),(793,9150643533480057020530),(794,134704470073458),(795,299610809168213914324107051039),(796,37783211994024354503131168),(797,36574286084320138514333728),(798,1135041810500321395),(799,76171477279255116050219122),(806,2892087),(812,1062978718636040331),(815,849264650346164774728439889952),(820,581898014790542441863391010931),(821,11208417418),(822,100616522227758),(825,114363102224523),(838,213856219643910),(839,100615985488010),(840,710640149700285549333606301718),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,37783396492986988307603485),(845,224853617901608),(846,3449143),(847,3514655),(848,3547451),(849,37782916774058281973399612),(850,1040445326933483655),(854,3514649),(855,3547417),(856,224307486441571),(857,309514329630138468605683433504),(858,2892063),(861,128105185640615),(862,3547423),(863,4612208486017445355549),(864,33853944816841031007174696),(865,179775788908616),(866,213310893555784),(867,3187043),(868,1058459723630952582),(869,3186983),(871,2069036061810208372705369107259398),(872,32038452888361113923944458),(874,8523229028602338467990),(875,8670983145520625279090),(876,3186995),(878,1058472920454709362),(879,37782916774043986778521632),(881,4685749151916334920945208932958239),(883,3547447),(884,3383611),(885,2810171),(888,14020088512500852293692),(889,64685206127272410331078795),(894,3547457),(895,3187015),(896,3099395317538511470598),(897,8523409193480435769459),(898,1044962122311065775),(899,222656742391880),(900,1062974317032202355),(901,224306009833544),(902,8670866033785418399882),(903,1842034374364004401),(905,3187019),(906,1032495794575179479080858001434),(907,3383631),(908,3187027),(911,3383639),(912,1058472920454586482),(913,284755528881373903497283764246),(914,71284395073505132211378290059744043040),(916,1445706064028319770),(917,1843312),(918,284755831075917288663650066470),(919,3514715),(921,19647258394216945615552526),(922,11585118278274758623261),(926,3514721),(927,102266997989527),(929,69823140860635133475274891),(930,103915929870504),(933,33853797224871843798065196),(934,1625868191467806792),(935,15053047625036465766440),(936,4685689757393953241241532473016346),(937,33853944816845430664527916),(938,8634058125027579355278),(939,11806208973589243494429),(940,36573880323514957748928556),(941,2535600816705977789725482202652727),(942,3416435),(943,3039519),(946,186372858675272),(948,2535600813684069078067930227703852),(951,1589849285690908694),(952,284755830743754298146871984154),(955,36574286205931623916429337),(956,8486488679886492393677),(958,3416445),(959,27808651491856696322809878),(963,3383667),(978,124252666609715),(981,15237960912789815353375),(983,4543799551108154024646519560601626),(1000,7895909108658951888924),(1012,963870386419859479),(1016,128658296782878),(1020,113262583988288),(1021,1974396),(1022,824246153520562329),(1023,138553095626845),(1024,15705358510),(1025,12987642858157554401312),(1026,16108044462),(1027,132506855604330),(1028,8670902060383414247575),(1029,8486434621845811880075),(1030,9297875164114440912942),(1034,123155906756641),(1044,8265105217604838694970),(1053,846816881224440323224990384150),(1061,105563720744993),(1067,16108044367),(1070,8043744286519219970071),(1071,103367400765086945107173401),(1074,9150666047630171045977),(1075,1117015867252736089),(1076,9298167937122211668057),(1086,72846451619424479909306545),(1089,842272098110136459),(1091,1085495068377850032),(1094,1085496717980688557),(1095,8043748803866770071667),(1098,8892172917275381571719),(1102,1040449725517127703),(1103,16108011726),(1104,1067473522573025395),(1105,131951999377438),(1106,1040449725315268631),(1107,113813011112078),(1108,118207768879242),(1109,2892091),(1110,16108011694),(1111,3383583),(1112,2629919),(1113,1053963273782313099),(1114,3088695),(1115,1040445322906222615),(1116,9150621011629736509529),(1117,11437373169657520209951),(1118,9150666047626010296409),(1119,10551947470165694996502),(1120,8855301908088200896543),(1121,5030631855493097532009655514169375),(1122,106394770402113081544810528),(1123,1040432681274720302),(1124,3449209),(1125,36574286156377732552253472),(1126,8264979067335235330075),(1127,1966183),(1128,1058473471284658290),(1129,160949132097927575430135726094),(1130,1966310),(1131,2072806),(1132,118210050646062),(1133,74961924180240301053698183),(1134,29319698112917294823981078),(1135,3088737),(1136,517287686287229437162144277877113368412192),(1137,36574286124865180886564896),(1138,131956832206944),(1139,710606902247952746125117874198),(1140,9298240006267967332527),(1141,132504037343265),(1142,8486484160886587252763),(1144,1058466873409683663),(1145,74962256293718162583183475),(1146,1117024664621293735),(1147,12986944724889504055321),(1148,39881018441144200543546180142648000543),(1149,1040449725315334286),(1150,240188478504301524285701414922),(1151,71334740879533037279838348),(1152,8892299034010014236811),(1154,86441553801713007995387935),(1155,8855301932278463569979),(1156,1058448728514674830),(1157,6899906540717217112215),(1158,846779546565165170),(1159,8486322025257252274310),(1160,3732416480631746550397719739105311),(1161,136354877866097),(1162,1008911880251736097),(1163,16108011627),(1164,10551947470165694996494),(1165,309519467786282299260091490318),(1166,708172733763010338040922243103),(1167,916151799441142539984130727986),(1168,9298276029016866521177),(1169,871575682010008341325995057232),(1170,1044962120431952007),(1171,34456378341592113233592338),(1172,968374535870169230),(1173,11437526296992653131814),(1174,11806479192865622130736),(1175,9298276030114432434290),(1177,9298212981916725420093),(1178,1062978716488294539),(1179,986391134678147211),(1180,10551974489564368805902),(1181,102266998014131),(1182,2629947),(1183,309514328670813196232205615135),(1184,16926990841650492131721238),(1185,1040449724912812182),(1186,8043748803868984664179),(1187,968361891486449817),(1188,932341340871843994),(1189,4685796232327512740683547532599351),(1190,1884334),(1191,13023964301730452537376),(1192,309514329630138468605683499040),(1193,1292586425543950368),(1194,309520072249192106574746091552),(1195,93469629595694),(1196,120407060603014),(1197,102814874558598),(1198,3383643),(1199,1589821252104175642),(1200,2842939),(1201,3416379),(1202,2580767),(1203,120410079993883),(1204,29319845686888028321480733),(1205,87421711769734),(1206,36574286156395326617550880),(1207,124259109585010),(1208,1013431426891784399),(1209,1040449725382910154),(1211,74962256293718162717466831),(1212,8264857495986705793102),(1213,8006855307473550778401),(1214,8264857495984155508782),(1215,123709286916303),(1216,120407194820742),(1217,3383607),(1218,72544072590571531473723507),(1219,2629943),(1220,19647073926779507122053142),(1221,1032479775902164654429017956383),(1222,2810167),(1223,16926990787607296603275286),(1224,3449175),(1225,76171182131349937166835826),(1226,26599578080260235488083990),(1227,36573843362474465589395478),(1228,34894770472832635583444979328982704157),(1229,824254950284402785),(1230,9150593984536427307062),(1231,10588976087196683132960),(1232,9150593972441799458873),(1233,932333094467510411),(1234,932347937941610635),(1236,846779544820039726),(1237,131955221053470),(1238,131955221332032),(1239,990912328437547147),(1240,788217906391629963),(1241,103366643826827),(1242,29319845722916825407553568),(1243,986391133402873998),(1244,106394327572162320697884704),(1245,102815008776326),(1246,8265069173412978876431),(1247,788217356300238987),(1248,842269348257251467),(1249,1062978718233223343),(1250,932341340804694166),(1251,1400651923061030938),(1252,309502843506551433487194472470),(1253,9298276037806449909872),(1254,1062978720179241074),(1255,3416411),(1256,34760011924706101771321366),(1257,1085494517078286505),(1258,14832607381),(1259,1080969475564863656),(1260,8670987648570161209459),(1261,131957100101662),(1262,1044962120432017583),(1263,1040432130981970062),(1264,70730683825120790760251596),(1265,126457662914590),(1266,69521278376644494559854707),(1267,128656686170142),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,41874454680166658051635680586850631702),(1271,39050514738930727418244461215384600607),(1272,113262583087151),(1273,29318849468124207614500886),(1274,116560246309013),(1275,102816082550923),(1276,132504036835392),(1277,932347939015483531),(1278,16108044518),(1279,96767157788718),(1280,128657893621807),(1281,217903744039531901117022855190),(1282,1135030266030686301),(1283,7674777888649368551563),(1284,1135039063399211180),(1285,131956429463761),(1286,13355901066),(1287,1040445877024571527),(1288,6936818044912748806259),(1289,70730204160225930347012234),(1290,8634058125027579117706),(1291,3039553),(1292,986375740105891990),(1293,968361341596418201),(1294,1116998273120780461),(1295,8634062630277010899082),(1296,113810124955786),(1297,37783211921949166198521888),(1298,284745856257174233466464870422),(1299,3039543),(1300,118208171532426),(1301,1040455772629557383),(1302,9298194926832661831741),(1303,10551929453568162258958),(1304,101716906614955),(1305,824254950485975175),(1306,101716906614956),(1307,1080987620258201714),(1308,8633918497494601515146),(1309,1135043461982617789),(1310,13872496542762679066649),(1311,9298275992726473170974),(1312,113811198918822),(1313,13892968591),(1315,9150639008432972570679),(1316,9335110974215608688754),(1317,13651153631026661179442),(1318,4464580488031405129753),(1319,8633913992245169733770),(1320,309519769833269774274917711901),(1321,76170591763467142023053466),(1322,72543482213691981294649486),(1323,1116976274834137143),(1324,968391028141899890),(1325,128657894522976),(1326,299607786041985620508739362830),(1327,71031291804385585078034547),(1328,132505379938511),(1329,968370137823658134),(1330,37783211994004011390222378),(1331,932333094467453063),(1332,129207784136843),(1333,74961665682618988334882871),(1334,1058466322848465038),(1335,770066411365351035276938838048),(1336,129207784038539),(1337,309521583664748077784295014425),(1338,1085496716705521803),(1339,96216797241383),(1340,9150593986729276547159),(1341,7084369466306188484638),(1342,118211393151114),(1343,27506087995559712257204246),(1344,129204093018158),(1345,71032730754029767500349595),(1346,103915594293390),(1347,96218677321870),(1348,15201252147002700595232),(1349,11585073225236054728730),(1350,1080987620258463858),(1351,1085481323139809415),(1352,4868318102953192130084776423186457),(1354,113810124955694),(1355,132504104607790),(1356,1040455769877454919),(1357,15705161775),(1358,4746653365566915461932288912212102),(1359,118761685377159),(1360,708172733762614003680923615263),(1361,1013423728900710542),(1362,10552501410720838311962),(1363,932336942758183047),(1364,8302003222002040750194),(1365,16980426958),(1366,126456722620463),(1367,1013428127551529110),(1368,986406529451376754),(1370,1040449725315760270),(1371,968390482010407111),(1372,123158188507169),(1373,9150666053128535351511),(1374,86745039725303814443991066),(1375,118211594215559),(1376,41210936123061253803760776063729524762),(1377,164715609056293214608402176802984980373530),(1378,936862535503962271),(1379,968388282987135177),(1380,131954281717937),(1381,123709622509772),(1383,2765619107595204950145381918234197714673066010),(1384,123709890977992),(1385,13872496542762007986201),(1386,1058442130840731787),(1387,932356186829086879),(1388,105563720712225),(1389,517249968773450285720801619279105248075823),(1390,9298240006266692165771),(1391,1058448728581857422),(1392,164715609056293214607258474154170909933590),(1393,842273746773524594),(1394,842273747041992818),(1395,119310837670039),(1396,101716906573991),(1397,986407080079573106),(1398,1080993666498412658),(1399,1017933926604423282),(1400,1058466322915647686),(1401,118209782145162),(1402,13826007087),(1403,1396214294534086678),(1404,120410617782426),(1405,945830146903646297),(1406,1017928977057505394),(1407,581894387828566615445524963443),(1408,127007620407462),(1409,932341891634372743),(1410,16926990841650492131688462),(1411,15975443353523779272733),(1412,1080977172817371250),(1413,29319698144468883111936022),(1414,134702725243050),(1415,29319698112917294823981070),(1416,10551803340134145040406),(1417,1974336),(1418,1040449725517127830),(1419,12765709902292852490266),(1420,1013413832088191132),(1421,114363102093451),(1422,123158188458017),(1423,29319845736440270149648410),(1425,1139539913509396685),(1426,1035945575932190859),(1427,986376289995956359),(1428,981886975428763675),(1429,26296202859679909463449626),(1430,26599578080272879938953242),(1431,932341891298746414),(1432,1085494518957400233),(1433,12987052816778052313120),(1434,132506184826913),(1435,8670987639222433071242),(1436,842273747377578119),(1437,1085468127255666827),(1439,869297543829471347),(1440,8523377664983972364403),(1441,1058472919582457970),(1442,8117553768722198642827),(1443,118761685926023),(1444,114363102478471),(1445,8523233532199885135987),(1446,1117019166458962054),(1447,68613440138143526198296711),(1448,8265123215508995792923),(1449,123623216985036756824997898),(1450,27808651527870649867649046),(1451,1085494518957334663),(1452,10551929453568162258970),(1453,36574286124867380379582496),(1455,100617193595030),(1456,542278793642921171429886263318),(1457,127008760848519),(1458,55314887182995331629629578),(1459,8523413677836462268531),(1460,8265006121920630620221),(1462,71032952232058840738758770),(1463,1040455772629491847),(1464,517286689366230118061172669833153459150879),(1467,12765561280205473407007),(1468,896319142465953906),(1469,9298276030116244635762),(1470,8707921672962785788108),(1471,8670983144970466771151),(1473,37783211921946417352228890),(1474,87971601760395),(1475,9150666051479267565703),(1476,128657491869786),(1477,1058442130840871051),(1478,1842040971433844776),(1479,66498742218954119836795020),(1480,9150666051479267647654),(1481,3911169165215450349574),(1482,36574175444400737622622240),(1483,126457662898204),(1484,127000640020519),(1486,8523382168580378509426),(1487,1040449725516537879),(1488,9150666051477992497287),(1489,309519165923766794971811274812),(1490,940939013525403965817992208413),(1491,9298240006267967611082),(1492,76171182131347190535807180),(1494,7707625169460437423097580949741640),(1495,8670956116774760177821),(1496,100615582834826),(1497,1058466873409667279),(1498,1135036313881665675),(1499,1013428124329910414),(1500,10552235715936553009183),(1501,118207567044691),(1502,7018337710537631101633530939990094),(1503,3039579),(1504,118211594018951),(1505,126457662865432),(1506,972895731106177177),(1507,1666456664415027250),(1508,792356585627693820369307140151),(1509,8043753311868605218931),(1510,1139539912234213546),(1512,833266548458487961),(1513,623994324019996184319509495980),(1514,76171477279255118197964914),(1519,1040449725516931207),(1520,37783211944481459865616416),(1521,4464548965583463874585),(1523,65289853522512868277403784),(1524,1058466873409265803),(1526,14905428604010761609222),(1527,127008761258150),(1528,86446239720617418101612566),(1529,1040450275608019079),(1530,842273197286178931),(1531,29319845686869884500394006),(1532,581900130816564151433211117614),(1533,127005875298350),(1534,777500097263769101223275757627),(1535,1917158),(1538,9298140911124588765262),(1539,534854176828936409132123234440),(1540,139100906021032),(1541,121510733349021),(1542,6368939076971017257972522568499240),(1543,1040450275608092807),(1544,972895730300870791),(1545,1085494517078237230),(1546,1589839395187032124),(1547,127008760782986),(1548,37782916796570231252451357),(1549,8560329705972183711912),(1550,837770147146154099),(1551,8523233532200489115763),(1552,8043645193034236928064),(1553,1085496717980852429),(1554,136903762043084),(1555,11806479192865622130720),(1556,11806479192865622065184),(1557,10403045510),(1558,309514329630174497402702397472),(1559,842273747646120104),(1560,3579439765654531617179110517549393493321203744),(1562,130306826453197),(1563,986403230916870298),(1564,11843354666614263267366),(1565,1121511768487010418),(1566,9003029041347177382002),(1567,1044962122311327951),(1570,8670938105125499658439),(1571,14352044313792586801162),(1573,1103511116020621519),(1575,1121530463204868153),(1576,1540347084392824919),(1577,986399382491603098),(1581,1040445877025063113),(1582,8265069192108837552161),(1583,36574286124867380446691360),(1584,120409073868934),(1585,113808983597131),(1586,819750800968704143),(1587,11437373169657520111647),(1588,1058460275534053515),(1589,1058460275534569670),(1590,1085485721589465289),(1591,1117015867454570701),(1592,932353985255563403),(1594,2150160748464657939917601346150427),(1595,1044962121035858055),(1596,1044962121035997319),(1597,119861331779699),(1601,1067469673812541582),(1602,12618090910408166268950),(1603,12618090910408166268998),(1604,309521584070535900715876286496),(1605,27808651550416138681237526),(1608,16926990841650492131713038),(1609,106115557187752),(1610,1445719259778662482),(1611,824246703410585742),(1612,1117024664621359281),(1613,104576326562183576145059869),(1614,74962256311735308865028210),(1615,972895730905047175),(1616,16107815086),(1617,11585253399457786454071),(1618,128656686366774),(1619,6863013050369298194547),(1620,14020088505352482938909),(1621,968387732626915470),(1622,968387729405624455),(1623,128658297323616),(1624,720663361822507146),(1625,1842004685268148230),(1626,11806479223652350337056),(1627,1747432393037717551),(1628,37782289463144991374442527),(1629,7969961830324536705174),(1630,71032915212461105579409543),(1631,1824007878944710662),(1632,123709890822301),(1633,1819489987075645487),(1634,1418687215110324256),(1635,102816485294234),(1636,29319808829438023770046493),(1637,8302021240799134081227),(1638,1058449279075868826),(1639,126457663143994),(1641,8892389088408227872910),(1642,932356186829086859),(1645,896312544523829383),(1646,124807925784691),(1647,126035128903319903525101618),(1648,8043708259925788049435),(1649,1896081971361939544),(1650,66498779238556251163148428),(1651,936862535235526815),(1653,29319845736440270149992480),(1654,869297544567799922),(1655,71032730812578762820239498),(1656,71032730812578761746538634),(1657,1121520564580032626),(1659,10551947455322220896270),(1660,4685796232327918672648607372460146),(1662,113811198697610),(1663,1085494517682487497),(1665,571996609764109550677930729494),(1666,96218677100583),(1667,19647258443765338347929626),(1669,9298023808193931911324),(1670,981902925864427635),(1671,1017928976990388338),(1674,8633913992245169840270),(1675,968387731083485319),(1676,72544072581565432267923598),(1677,1017933926738837618),(1678,6899902034917157068915),(1679,1040432681274695830),(1680,986402131404865678),(1682,6899902034917492613235),(1683,8523413684433464967302),(1685,65289853522526062886723734),(1687,1135039063399309484),(1688,1040455773166624934),(1690,69823546729544850863652978),(1691,69823804979453883109982342),(1692,111829918476942290041921591),(1693,129204025663563),(1694,8855446083207043825806),(1695,11437499272096421175334),(1696,1044962121573064870),(1698,8744666513181148037259),(1700,127008760782983),(1706,69823804979453883109982376),(1708,963870386017198219),(1709,1040432681274564746),(1710,986405979695562867),(1711,1121528813870399654),(1712,1040445877024710791),(1713,8523364152535823220878),(1714,1035947225669755014),(1715,129207784546474),(1716,113260301246479),(1717,12617969311018801094687),(1718,70729023460508926341406892),(1719,7600896314770914394139),(1720,12987070831177165439005),(1722,123158187483167),(1723,26296202859679909463449614),(1725,7600923336362504347663),(1726,986391134678106271),(1727,788217906391597191),(1728,788217906391621767),(1729,1589834447854518322),(1730,1687655),(1731,11745353871),(1732,720663361822449710),(1733,8523368657782637453447),(1734,1058449279075737739),(1735,846779546095444138),(1740,824256600088977543),(1741,4543646026293627706599692049244219),(1742,72846303838287613058605191),(1743,69520872336584250657857686),(1745,109412682375302),(1746,1058472919313989746),(1747,1058473471284396146),(1748,102816753819818),(1749,101716571013289),(1750,842274846889312426),(1753,6862977020473640075402),(1754,1139539913509134509),(1755,1139539913509036205),(1756,1414215499172503594),(1757,1058448728514576526),(1758,1135026963334570077),(1759,8523382168583667310797),(1760,8264857502583775559738),(1761,7600743172038122463310),(1762,101717107900569),(1763,102815948431406),(1764,986402131270672523),(1766,9150566928848098377817),(1767,69823399115038421580767366),(1768,1135036313881665670),(1769,9150566931048664883227),(1770,968370137823658119),(1771,85772108046369),(1772,968374537145409671),(1775,37781108803955435071840278),(1776,932333094467477639),(1777,720663361889689738),(1778,8080642274973436698738),(1779,752189109372567687),(1780,1058470170803527855),(1781,7969961829223346978968),(1782,100061396852759),(1783,1040455770549117063),(1784,96768768532615),(1785,72844680538322124993282214),(1786,8892371076209278574706),(1788,1058466873409249419),(1789,129758144512139),(1790,2535585955985303143781221217329166),(1791,1053944579802652841),(1794,1117024664621359272),(1795,65893393987035604224016527),(1796,1058472920589369458),(1797,1121523315976298665),(1799,129207314768006),(1800,869282149794168971),(1802,8892371091604051705991),(1803,981896331680530587),(1804,1058466322915647630),(1805,1117015863091470423),(1806,6863013050369096867955),(1807,9150296712870456139806),(1808,37783212025555599678210098),(1810,96768768655499),(1811,1040445877024710794),(1812,824257699600760999),(1813,8892344068353730928655),(1814,128104447197230),(1815,1085481321395085451),(1816,4746653365566915461945481910894726),(1819,37783211921949165929889821),(1820,120406858768467),(1821,1049437680767713326),(1822,65894390138245978464043143),(1823,1058466322848104590),(1824,129204361715846),(1825,932333094467477642),(1826,128658297061440),(1827,100616656707630),(1828,96768432914478),(1831,720663362090942603),(1833,1058472370967634059),(1834,1058466873409658961),(1835,824246703410593945),(1836,8707921672960638042284),(1837,1085481323139948679),(1838,1932094823784398922),(1839,936862533691826311),(1840,871585958027008451779867836448),(1841,9298240006267967209642),(1842,8671005660219421343883),(1843,7600851288121161269399),(1844,1085496714558021798),(1846,927828395059961990),(1847,968375087236792473),(1849,1099007517198532722),(1850,1013431426757615773),(1852,9150404784419448447030),(1853,65893947393870761792094364),(1855,1139534963089514610),(1856,990912328102273181),(1857,972895730904850567),(1858,1058466323049701515),(1859,6899906535768945041562),(1860,571996610354788219239751999603),(1863,103367622207080622914215958),(1864,101167351849095),(1865,76170997641370311213834382),(1866,842270998598623371),(1867,8043600154838469697559),(1868,1040432681274720431),(1869,13023964332520536506428),(1870,309521584070576447957808676896),(1871,1040437628540108969),(1873,11437499272096421175318),(1874,9150449851754554531870),(1875,986406527370879090),(1876,15705358383),(1877,7600923335263932358715),(1878,96768767647783),(1879,85772108308513),(1880,1581110),(1881,309512515282083774287235506190),(1882,1916975),(1883,986406526230118514),(1884,9150449853955188408377),(1885,12986944727088460570656),(1886,71032472544640484764606578),(1887,1499200),(1888,87971601793159),(1890,2398346975798534291481),(1891,1135036313881682090),(1893,777516413555760094553181634604),(1894,131957100642400),(1895,136354878570616),(1896,594273483001327222080783450144),(1897,136355548954703),(1898,136355549659256),(1899,1824026575072108616),(1900,96718677800160054364004384),(1901,7637740264422146023577),(1902,1837537373954220104),(1903,1058470171944280203),(1904,1058459725174530187),(1905,1040432681274515591),(1906,6863017558368784269427),(1907,1040432681274704047),(1908,9150666051479267631279),(1909,767611684168065468537604784168),(1910,5030631862748276222603560121262214),(1911,102266796662953),(1912,71031107332450595076563078),(1913,8338910223695510675570),(1915,1058459723698135179),(1916,8670987648569691291822),(1917,20771641845889830796681256536807456778),(1918,71032915280008501645238386),(1919,70730204160229230425260170),(1920,932345739992227975),(1921,15436619950),(1922,1058466322915647623),(1924,33853944816845430664527921),(1925,17833574498879822037737478),(1926,1085496716705767594),(1927,1017933376915914866),(1928,8671010159969147674758),(1929,25390246441298027364966406),(1930,11437733493362508881970),(1931,1751930493697449994),(1932,11843327642267988451354),(1933,15385102504420222361626),(1934,1058460275534569614),(1935,15975290227836303171598),(1936,14020088509750865256508),(1937,213862125977699),(1938,3911169165217732329512),(1939,968374537145081902),(1941,1058470171944542347),(1943,129206173704365),(1944,126457663193152),(1945,1085491219147350155),(1946,33853944816841031007215656),(1947,6863017558368448749683),(1948,101167352037399),(1949,9150404801458388541468),(1951,9298276025712023183453),(1952,128655745876015),(1953,932341891634348167),(1954,129205167022126),(1955,96768164479022),(1956,86871888371745),(1957,96768433111086),(1958,1425515),(1959,932341341543014539),(1960,9298086840439994327101),(1961,842268248410013742),(1962,284753715308100463677694885914),(1963,8670987616130876784779),(1965,123159127523375),(1966,10552357313124948500506),(1967,131957100593242),(1968,136345952133207),(1969,106394770402078992993280032),(1970,16107815019),(1971,16108044494),(1973,85770296369245),(1974,106114953125934),(1975,15436726319),(1976,10551803340134145040398),(1977,1121523314097250473),(1978,102816485367922),(1979,102815813910574),(1980,856729468851143229779579912251),(1981,131956831944768),(1982,128653061644312),(1983,131957100298294),(1985,1040432130646196270),(1986,136343804387383),(1987,932332544376094855),(1988,12618469225971206258775),(1990,16107814959),(1991,100063678832697),(1992,136351656190009),(1993,1062978719373934731),(1994,1966127),(1995,86742825904327641916506138),(1996,1687599),(1998,1687726),(1999,215421213946507966182341214239),(2000,240186664156269352916145717279),(2001,981871590655615111),(2003,131956630470770),(2005,8043618185727237677083),(2006,309514329703889412803088572422),(2007,968374537346556018),(2008,968387730009702535),(2009,113643491624268673533354039),(2010,9150512902143969075257),(2011,65289853400915678606860438),(2012,1044962120432017454),(2013,111829881506892948957519927),(2014,9298212975316300472413),(2015,117651435413527),(2016,8523373161384681005198),(2017,100615582834774),(2019,1884207),(2020,1008911880251703329),(2021,945838393240854617),(2022,96723215973969593341706272),(2023,106390084357094681826557981),(2024,9150512885652569923662),(2025,9150422813660022513722),(2027,131955221282874),(2028,9298275991627162722397),(2029,9298086840441269624910),(2030,9298239962829606887517),(2031,126458468614234),(2032,9298122867041077305433),(2033,138554572242991),(2034,284753715345052498618726211606),(2035,1044962122311065646),(2036,138553901154417),(2037,20771520173717849972199756823442079776),(2039,9298140883638609731611),(2040,9298140900131283918875),(2041,990912328974811250),(2042,16108011567),(2043,1117015867454496920),(2045,138554573111420),(2047,1058470170803527819),(2048,8486322015906839584791),(2049,1966314),(2051,1581103),(2052,309521584070576445756839034909),(2053,1414228700761129019),(2054,123323420671523352985853984),(2056,1040455771018895529),(2057,72543814259588907627266190),(2058,9150296712868308394014),(2061,8855446079355061403737),(2063,1058460275534192779),(2064,1058460275534192774),(2065,37782326473739374294351901),(2066,87420772081710),(2067,9298276029017134923869),(2068,579425459663898571157869510815),(2069,932332544376094859),(2071,16108044335),(2072,131957100331066),(2073,1562782060006227994),(2074,11585046203638290464813),(2075,932345738918355079),(2076,1012749804700512923612082479144),(2077,1581152),(2078,86871888822305),(2079,74962256293718160435437736),(2080,8486466127797655748697),(2081,74962256293718160435380270),(2082,1040432681274703918),(2083,138554170458236),(2084,126458871267424),(2085,138553901826172),(2086,1884239),(2087,123155906789409),(2088,8671005660219421614219),(2089,1917041),(2090,128658297012282),(2091,128658296766492),(2092,128658297274458),(2093,8486484127351483146333),(2095,1085494515534741673),(2096,968361341596409902),(2097,69823546729544850796544150),(2098,37783396411922745173434393),(2099,1445724207648178236),(2100,8265123235304366096417),(2101,131956831895610),(2102,15348200029416728420384),(2103,1058466322847604819),(2104,9150593984536695742522),(2105,76171182131349938307481675),(2107,9298167922280885215325),(2108,8080516178031825715357),(2110,132503030833198),(2111,128656686399546),(2113,1917007),(2114,788217906391621770),(2115,15705161902),(2116,123155503390753),(2117,105563586494497),(2118,15436882126),(2120,1040450275608043655),(2121,1058448728111824942),(2123,968376734893449369),(2124,1044962121572802695),(2125,1040455773166362759),(2126,83566574952471),(2128,963857191877664907),(2129,129206643695786),(2130,1950076232918024206),(2132,10588822942266880737311),(2133,15089999637986056478759),(2135,65894390201300223350005895),(2136,16712024294),(2138,1860035030454681622),(2139,34760011924706101771714630),(2140,1040455772025577647),(2141,113643639274792352479641625),(2142,824258249557745814),(2143,284752505349182113926925770778),(2144,1400667868462891030),(2145,12765664862997775466522),(2146,132503030800430),(2147,828762947421552686),(2148,6936818046562150465651),(2149,11621840609843316252698),(2150,96768433020974),(2151,26599578134303431016497166),(2152,7084369463005371957271),(2153,1414190210337841178),(2154,1058448727910498350),(2155,132503232192558),(2156,12765664863547799822362),(2157,981886983817388059),(2159,1008911880117485601),(2160,986406526565720217),(2161,9150512907648506642489),(2162,12618117929806504124441),(2163,1058466323049865370),(2164,12987070831177367224352),(2166,106115422871725),(2167,96722736381154319414001696),(2168,1040445325121503367),(2169,126035128862779262621941786),(2170,4685783854137226491796772124737650),(2171,7708093146764150929878369727389722),(2172,932338592495231022),(2173,1837521980254511180),(2174,284755528844462396549617623062),(2175,337595668729131504088866364965738403586062),(2176,72542633514826559015665803),(2178,1581168),(2179,8855419042361449373723),(2180,32038452888361113923944463),(2181,136349642858551),(2182,12654984380961251581974),(2183,284752808613717738307371589654),(2184,284752808613717738307371589657),(2185,309519768837001462063827255318),(2186,1080987070435565772),(2187,1058470171138973835),(2188,1058466322848489614),(2191,1058466323519627468),(2192,26297162157928485549760526),(2194,131956429406289),(2195,72846451578895381797847193),(2196,113809051148334),(2197,986406525491798130),(2198,8671010164368804798598),(2199,916113412467674390415538610231),(2200,1044962120431624238),(2201,1589803657770450986),(2202,8670956116771471474823),(2203,788217906391654539),(2206,8670956121173276352647),(2207,19109802617489906722472713629464903711),(2208,131955221004312),(2209,777500097263769103972054827067),(2210,8633913987295756763182),(2213,8892371098751481864399),(2214,1040432681274695731),(2216,1058448726903808046),(2217,1747449987975569480),(2219,4543769830269976613703121300045838),(2220,8855256894083166822423),(2221,12987489698378708353056),(2222,6862873374452841963543),(2224,986384536400289931),(2225,106113476558881),(2226,10604478497),(2227,106393220434204796455190560),(2228,131957100380224),(2229,1058448728715903022),(2230,623987673857896919475488555039),(2231,1008911879848075288),(2232,1966159),(2233,94905288935630121780789279),(2234,136352328237113),(2235,52174531574125303540517569615538561070),(2236,29319698144468330805903375),(2237,8523364149784896331926),(2238,131956428505167),(2239,869290946021531787),(2240,8670960626971792859293),(2242,41210611604508806885528399841291878432),(2244,130573139157396080288268344),(2246,5030547671036954320631944035401760),(2247,113811198697502),(2248,1917102),(2249,139103254544417),(2250,131953878229050),(2251,131956429406304),(2252,1687665),(2253,93695994163116321169399833),(2255,4868238865723254535751849076211744),(2256,9150639026031869763671),(2257,1040427732599824519),(2260,9150666051479267565706),(2261,11806461178467179749408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc0188f031571 0x28481e42b18386 0x1364158435382ce 0x35941ae83a106a6) (w 0x35c0b3840b070e 0x70c03780ff0006 0x142c1b488ac8563 0x10c0378815209e)) (q (w 0xac41e281670386 0xe9c50343538062 0xd4c158818e870f 0x63c344884a831f) (w 0x63e0e1806f06a6 0xc456889710e85 0x70c03783c509ce 0xb8c6328b008563))) (q (q (w 0x103c1c383a301ee 0x20548278dc906e2 0x35c0c782b11572 0xc407f83c50006) (w 0x63e0b381c300de 0x10bc69b8df90a95 0xc407f83c50006 0x152477c8eb48563)) (q (w 0x2ae48278b3f0562 0x1bc02680310f1e 0xf140c78ab10386 0x20420c7c18f04be) (w 0xe8489080a121fe 0x1e341f9843506c6 0x14dc34484e9140e 0x35c34286810a66)))) (q (q (q (w 0x3fc1e280030f32 0x63c03180310f1e 0x140c4b88ad10a0e 0x2b1c0e1806f135e) (w 0xf144d78ad112e2 0x15247958ea884bf 0xf1455884e7085e 0x2002158c0310f1e)) (q (w 0xd8c1ba42e38062 0x18c01882e321ea 0x3fc3cc818f0386 0x139c21a82b11aba) (w 0x1bc3c683c509d2 0x10644a942e38386 0x1e441a9c9ef145e 0x13ac171878d0f32))) (q (q (w 0xac4274843509ce 0x70c031806f031e 0x97c3ce83c501fe 0x1e34176879c831f) (w 0x3fcc2238b7f209e 0x386473285491906 0x3ec1e28f2b0b3e 0x484025811b00a2)) (q (w 0x413a0e1cbff031e 0x1a240c781210236 0x63c090811b1096 0x63c090878c84bf) (w 0x320c5308aec8563 0x12c1e284130062 0x26643ec42e3831e 0xbb62e8881d1126))))) (q (q (q (q (w 0x13ac17685d11061 0xb8c222850d1166 0x49408d80310f1e 0x12c55a8799114e) (w 0x2d0c158825f01fe 0x70c0c78051078a 0xc6018919085c7 0x20b444082651bbd)) (q (w 0x2dfc2758bf70faa 0x40421a850d11e2 0x49408d80fb016e 0x106420b8363114e) (w 0xb8c158825f0826 0x167c6418ab50f32 0x12c1e2803100a2 0x3fc3c881c3031e))) (q (q (w 0x1e3c77c8ea88063 0x63e018800481ff 0x1c020e1c44709c9 0x97e150861f04ce) (w 0x19fc0cb8f2f08f5 0x3c344b9865903f6 0xee41ad84250b62 0x19242ff82a084cf)) (q (w 0x172444c42b18582 0x72c101827e85c7 0x16141ad83ca84ff 0x2d7c0d786811e5e) (w 0x8f42a485650d0a 0xc67881f50046 0x1dc0108025036a 0x42345a581b085db)))) (q (q (q (w 0xbb603b802105da 0x6d41bacda52119 0x38721c3c077004a 0x122a1c3c3870042) (w 0x6d444a84751be6 0x3ec156878c8743 0x212c47483050a92 0x67483c867b042a)) (q (w 0x2b2401180731b56 0xb3c01082ed0742 0x6d41c381f5047a 0x28d415940239d22) (w 0xb3c56441f58482 0xc6d981f50482 0x1a140da80231212 0x112c3ba90ba83eb))) (q (q (w 0x20dc340812b106a 0x1e640da87e30f62 0x3b3c2cb8566847b 0x3ec43981df1aba) (w 0x1392156c0a302a6 0x9b43ef84350a0e 0x4102136d0bb21ca 0x165c64485d30ace)) (q (w 0x77c6ae83110f6a 0xab413687b90f8a 0x22fc0a98b1101f6 0x1fda136c7990146) (w 0x9b43d687f52176 0x1c7c46486810f32 0xd1437a86f9115e 0x904122823d0052)))))) (q (q (q (q (q (w 0x28c06380cd0182 0x8c484824303ea 0x77c5e1426d836a 0xb3413187b91d32) (w 0x22bc37482ad05de 0xc4461485eb0dea 0xab615b80a303c6 0xab43e282cd1135)) (q (w 0x8f41368681202a 0x33406080290486 0x9140fa80a3018e 0x6d401189090482) (w 0x31c1678ad91d7e 0x8f633d81f50182 0x2b2402f83370291 0x29b41f18aa31c2e))) (q (q (w 0x423433d8003082e 0xc6d98241059e 0x8c48480c1018e 0xa411e8da50d0a) (w 0xdd20a4c1f5036a 0x8f40fa81b50052 0x1e342d7906a84db 0x212c0ad826d14da)) (q (w 0x3694342867b0292 0x28c0638029047a 0x242412181e303ea 0x8e16781b50046) (w 0xf6177803d05e1 0x14aa0a4cf190685 0x1c7c39e84831c72 0x20a0fac6f50df6)))) (q (q (q (w 0x14bc1ca800909de 0x1cf406f80dd0a56 0x250401b86e50d5a 0x2940b88c910542) (w 0x2408580e0806f 0x54c49c852b0a5e 0x1ab434f873d01be 0x2c7a004c0a502e2)) (q (w 0x9ac08584ef0bfe 0x1aa436c868d06b2 0x21423180970d4e 0x37c06e83990016) (w 0x23a005c28102e2 0x3c277839304be 0x24e4295852f0216 0x1abc457874102a6))) (q (q (w 0xa8c140800b0d56 0x1dcc3728a3d0c96 0x5c405280370012 0x14948c9400b895a) (w 0x216416287b4806f 0x21603c87968107 0x268c04bcde70009 0x4412070c0850f2e)) (q (w 0x3abc07081718b92 0x3642928167163a 0x171c5d0879e81c3 0x96c00287a30d06) (w 0x2143cb82411346 0x3847578b1d02ce 0x2c740b880d90a4a 0x149440a80d90a4a))))) (q (q (q (q (w 0x441458e40e181b2 0x364070878f0b96 0x1a1c3e040d98a4a 0x5c64d1800481c3) (w 0x19fc70d423d82ce 0x369407d87ff13a2 0x28c01380370f32 0x1f043de81610f72)) (q (w 0x299c06480290f7e 0x8f46f08075164e 0x1e3c7a685cb0baa 0xde06c852502ce) (w 0x1a0c2e38ba10f79 0x2ec6f8825b0f82 0xdc03c8163000a 0xde06c81671346))) (q (q (w 0x3863da85c901c1 0x90411f81b91c81 0x3847088cb0847b 0x361c57a878e81c3) (w 0x3640b3803701c2 0x3868cc87a2806f 0x114002425b8d0e 0x59c04c82df01e6)) (q (w 0x7ac0024099902a 0x1e7c12d8ba104a6 0x172c3c786830b8e 0x672129c6870f46) (w 0x3bdc00240998132 0x2e84129809904ae 0x14943d0879f0d06 0x1e3c2e285c704b6)))) (q (q (q (w 0xdc34387a30b96 0x2b5457f8b42806f 0x2524002805300a2 0x1e843cb80851bc2) (w 0x17142e4878f0f3e 0x59c3d185cb0b8e 0x1a1c01b8f491d5e 0x59c2ad9084806f)) (q (w 0x390a028c5171572 0x145c55c81671346 0x1443c785d70f2e 0x149401b80d922de) (w 0x2162a28d0e80a3 0x212204cc8c10fe5 0x436206cc7f702e6 0xa92129c2f312c2))) (q (q (w 0x7dc7c9425b8146 0x187461f856a84bf 0x1dac32586490ad2 0x902135c54b1306) (w 0xe04608865511b6 0x34ba136d09900e6 0x4840368d450cde 0xa065f4825f0792)) (q (w 0xa0400281b904d9 0xa0632a8c9884db 0xab628985c91395 0x20e216fc54f0c05) (w 0xbb6188810d0802 0xcde42685c910e1 0x216a1bac0a51281 0x416a1c3c8990b92))))))) (q (q (q (q (q (q (w 0xe66602904b0ba6 0xcdc27882e31809 0xe8e16283748743 0xbd21d3c6d51a3d) (w 0xe8a1e2c92b14ee 0x24f48d543a384ca 0x2ccc47e43cb9516 0x19634f873d00ca)) (q (w 0x1bbc4958ead05e9 0x271c69f43e38dca 0x3c5c0ab43f383c6 0x3aec29686c507fa) (w 0x191a205c69f0e7a 0x1bec3b983450e96 0x67c6a0440b8816 0xa2430a441f8546))) (q (q (w 0x2e843c74295852a 0x10be68687208847 0x112e2588e75171d 0x3692231c6990f15) (w 0x151460d4465891a 0x2845f3849088f7 0x68479286028143 0x23ec06a80ea8343)) (q (w 0xefe1df8c5281ab 0x1a2401bc0370f39 0x123e6c3878e8917 0x12c626a8bbf1495) (w 0x1d40b38d811f39 0x125463d84968993 0x324264816289c7 0x59c0b144c982ce)))) (q (q (q (w 0x1e3c3428f8c8a13 0x14240398075163a 0x1ce06484c90916 0x2b62264c68511a9) (w 0x122c55c45098972 0x14fc1bb8cc08a17 0x1cc24581671572 0x1436039848b15b2)) (q (w 0x147e039848b15b1 0x1cc245850d1095 0x1cc245897a8a1b 0x1cc2458ad90a1a) (w 0x2b6404a8ab88a1b 0x6c00f80730916 0x90451882428037 0x2fcc4bf889e812b))) (q (q (w 0x12e406180f10136 0x1a14286801b02ce 0x30c25c80a10a3e 0x2ae400d81670a3e) (w 0x220200dc48b00e6 0x6c002407381b2 0x37e43428f668143 0x142c05080310a0e)) (q (w 0x422a061c48b1096 0x6c4c040d98916 0x59c4a38dd681e3 0x2d12286c48b0f2a) (w 0x3c428680050a0e 0x2c72078c1670036 0x30c078848b21c2 0x30c078848b0a2e))))) (q (q (q (q (w 0x3c624585168187 0x57a286c49901d5 0x2fc0b380a10226 0x147e078848b163a) (w 0x1484233833f2115 0x268c650433f8916 0x59c00d8005226e 0x2b2c342853f067e)) (q (w 0x112a19fc1670cf6 0x1425c811300b6 0x6c0b385150a7e 0x57c025812c80b7) (w 0x36606c80bf176e 0x16c19f412d82ce 0x1a14216405b825a 0x393c02185351436))) (q (q (w 0x59c05081131346 0x30c0b380d900b6 0x1a148b840438a3e 0x10c55c805b8f2e) (w 0x10c28540d98916 0x12e407588d4825b 0x10c2458ad90856 0x2aba06cc12d01b2)) (q (w 0x14fc66080e581ca 0x2b6455c884b0972 0x2682096c48b02ce 0x4b219fc2b71cde) (w 0x2ae484680d90086 0x2ae2096c0430916 0x1c0c425442d8d02 0x122c0b3853f005e)))) (q (q (q (w 0x3ac06c80430186 0x10c2458ab9025a 0x2b64021848b12f6 0x7ba021c48b0086) (w 0xc94023819d1e9e 0x26c0a381450652 0x14fc4bf8ad90f46 0x39442581671982)) (q (w 0x142c05080430916 0x26e285848b0a12 0x122c04d81191095 0x142c34280a10086) (w 0x26e285868501c2 0x10c04d802d1941 0x2694002402d8d0a 0x59c021809b005a))) (q (q (w 0xb6078801b8036 0x6c01690971639 0x6e24580430136 0xb603c804902c5) (w 0x149c20a8363221d 0xe2c29740438832 0x13f476e90fb090a 0x28bc00782a48137)) (q (w 0x28605b88af1306 0x1852061c73d11ed 0x186c37380d995ee 0x3c62958b5b0e82) (w 0xa82096cd1901d5 0x99415241458dce 0x21d4104886a828f 0x1e3a150c7d3107a)))))) (q (q (q (q (q (w 0xffc080444ba1da 0x216421c810d14fe 0x1d7c89743ff90e6 0x3dcc3c74467920a) (w 0x142664288728917 0x3222285c4f118bd 0x419482545158622 0xe9c0ce451f8732)) (q (w 0xfec06186e48a43 0x43a2061d1111d46 0x30148324527929e 0x333a299c82710b6) (w 0x2e1c3c7451f8a3e 0xa1c1ca84ec8a6b 0x37c29590e915a6 0x1abc39b876b01ba))) (q (q (w 0x130c58587270e3e 0x4f43c740dd8156 0xa1e567878c827b 0x1e3c87788b11239) (w 0x14de6dd878e89db 0xe7e1cf832904e1 0x18741ab8555190d 0x1e1c38f84f10872)) (q (w 0x14ba2a7d0e90e6e 0x239c229815707fa 0x264415884828aab 0x1e3a158c8c90d3a) (w 0x43bc3c7414d829a 0x160e4f6882a8acf 0x16563c7916d0ff1 0xa8a2d7c435219d)))) (q (q (q (w 0x1d9404645b1833e 0x160e2c1882c8b77 0x21aa2ffcde90f1d 0xcf48bb461f919a) (w 0x2c3a320cea3067b 0x45e40ab465981f6 0x1554412466f91ce 0x155605b9071104e)) (q (w 0x52437a80a11965 0xc44132870f1852 0x160e83885828d1b 0x14264c882b10a11) (w 0xb5a353c9911076 0x40fa354c865093e 0x454c5aa46ab96ce 0x127405b8439021a))) (q (q (w 0x1abe3cc899d14f2 0x30a236ac5ad10e1 0x1bf437386a10c82 0x192c45a8d3e8c83) (w 0x2dc0a346d98ad2 0x41c42948836828f 0x14a63cc882b104e 0x2192380c49f0a9d)) (q (w 0x1fca381c49f1226 0x1f943fa8ea5172a 0x1d7e05b8fe48e87 0x1d9644485cd1121) (w 0x2dc3d6c5cd1039 0x7a23dbc7f12002 0x36143cf41e984aa 0x2dc1ff88348fb3))))) (q (q (q (q (w 0xc441e5879087ff 0x207c2e3881a8ff3 0x20ee04a8d1e9003 0x20ac8388639106d) (w 0x1eac39b4895905a 0xb0457040f181e2 0x24123d5c823016e 0x1ada453c4f1133e)) (q (w 0x242458c3111316 0xa8c297838b002e 0x260c39e84851ad6 0x1bec32f84fd0212) (w 0x3b6414584730dea 0x224a459c2c10622 0x206a45ac8990b8a 0x63407948c18ba6))) (q (q (w 0x41fc05b88b2919b 0x46841c2851d194a 0x305416a48db8f1a 0x10c416a885891cf) (w 0x22ce24f88b291df 0x3baa47bc4350c31 0x42a451741338266 0x6dc1d3883a91f7)) (q (w 0x20ee18783ca874f 0x24ba47ec5d70f1d 0x1cfe2a286dd0e7e 0x2fbc39f8b570705) (w 0x15140db8df52172 0x24260a788ea9207 0x208444d83111515 0x28c3a84913908e)))) (q (q (q (w 0x247686d8bf10ea3 0x24be43f90270801 0x4532062c0c51839 0x258c10e9173056e) (w 0x1ea4498c8bf0d6e 0x1e3c3c986791d7e 0x28c60e49398bae 0x175c3c781b71272)) (q (w 0x296c7de84009273 0x12ac253840a927b 0x317c18c831b0216 0x18742788a230802) (w 0x203c75c8679106e 0x15344168825106a 0x714099410b8bb6 0x1bec37283451a7e))) (q (q (w 0x2504186830b00ca 0x208c13282c10796 0x4342eb840109e2 0x4ce18883ca80cb) (w 0x43403288811032 0x716278840080cb 0x194205c83f1092 0x42c0868679125e)) (q (w 0x53c475854d1272 0xc443a8893080cb 0x1a14032410b821a 0x41fc085856a80cb) (w 0x1e3c75f86791206 0x20b42aa87988ea3 0x20640e288228aab 0x1b742328d0e838b)))))))) (q (q (q (q (q (q (q (w 0x2b844c78869033e 0x1e62434c8810a8a 0x24c605180b70dba 0x434498821d10d1) (w 0xfdc49e48698582 0x21a420549398b9e 0x19e449781c51272 0x1943a88793021a)) (q (w 0x23ac34283f70bae 0xb346444065829e 0x102e43987b91b9a 0x7dc39980630485) (w 0x347c00282450146 0x6dc6e28ca71dce 0x1404098891c83ef 0x12bc25488af0efa))) (q (q (w 0x309c31d86f50dee 0x7dc3dc840b059a 0x39a443a861d0622 0x21cc41581b70cf2) (w 0x32cc76e85008263 0xe5c22c877d1652 0x288c37b80b30796 0x444c18888cb0c76)) (q (w 0x19e443a861d1db2 0x20ac09888170582 0x1a14834413190e6 0x119404241f7829e) (w 0x1e6415186dd033e 0x24c437a88b31306 0xc4440b91ab0582 0x19e443588751206)))) (q (q (q (w 0x21cc0fb81310362 0x194415883d1712 0x1961fb85d70f1e 0x4c6215844f2295) (w 0x216a0fbc50d0f31 0x209c42c88131db2 0x3147e8444f9072 0x11660328796818b)) (q (w 0x1d8c232c6fd0685 0x26447c4840e8953 0x2c3c35c83b10832 0x10e4086891905fe) (w 0x143624f875e8a03 0xc4408583cb1025 0x338442c885b0b2a 0x1d460a78839104e))) (q (q (w 0x4ac16583d30979 0x2f841068c5f0632 0x1264416863909e2 0x20d42ed80eb0262) (w 0x41c47f5412b8b0e 0x4ac3428799105a 0x20d430e854d0b0e 0x13c42c590b68257)) (q (w 0x41c444a83630f32 0x1a1485c8d31105a 0x152c4188f4d036e 0x20d441b861d0256) (w 0x19433c8751104a 0x32e4085878e8257 0x836423889b0263 0xf4e3c78cb90f51))))) (q (q (q (q (w 0x3b847348af30a41 0xf4c1bd81b713a6 0x1c043d443d39d7e 0x225609887a88a43) (w 0xf4c3cc852113f2 0x4c444943d38b0e 0x18c28045219086 0x220449087990482)) (q (w 0x42c3828d310bea 0x3d3475f81b70d0a 0x8341e9854b0a42 0x19433c87510256) (w 0x1a14285882c8217 0x4ae41a80eb0932 0x1e6405b86850b05 0x3ae441b861d0256))) (q (q (w 0x19e43a88835101e 0x22da095c10b00ca 0x246445f890500c6 0x208448986ef0d3e) (w 0x449c3e2420d821a 0x4cc89387b28483 0xdec3c883a30482 0xb04595424181d6)) (q (w 0x4343fc882304ca 0x2044233884887a7 0x24aa1e9c79907a6 0x1dd2135c2c104d6) (w 0x35432280631e3e 0x9ac42487b30c3a 0x34c461f819f0ad2 0x1e442a582650746)))) (q (q (q (w 0xf4c07582410932 0x42c095810d041a 0x19603286790ea2 0x207443c849f1659) (w 0x84c0ce410b9122 0x142a283c71de6 0x28ac6118e0901d6 0x277a095c5451662)) (q (w 0x15f400280710eaa 0x20b483890e8841b 0x1e4c44a87948427 0xf9c2fd42418cf2) (w 0x9142b48a6106d2 0xd1432584b5097a 0x2c37e88c90f62 0x43a406d87410e76))) (q (q (w 0x1a14416400b8932 0x20dc4078eb90016 0x2c52005c825106a 0x18c17f84351152) (w 0x10547fb83bb0762 0xdec07589e112e6 0x237410e888084d7 0x110c1418b150146)) (q (w 0x10642128a61097a 0x3ac0e9849904d6 0x2fda17fc685021a 0x13c421a8419113a) (w 0x126441f87af04d6 0x1a14424810d01d6 0xdec0e9800b05fe 0x116433c806501d6)))))) (q (q (q (q (q (w 0x73434a400b8482 0xc6c1a288bb1f66 0x189c37e86e71192 0x1d0439d828b020e) (w 0x84c2788ac316b6 0x20d43cc882d20e2 0x20dc4078eb90d0a 0x90433c8065104a)) (q (w 0x226c4348822820f 0x9ae5b7800483a7 0xeee2a282ffa22e 0xf4e49087ab1101) (w 0xf4c7598b171341 0x1adc4e78b77204e 0x103c03183b11232 0x226a1f3c10d082a))) (q (q (w 0x2af448243d387a6 0x103e0868821204e 0x13c487490f30e71 0x119e086899d1032) (w 0xb04280c0b70439 0xf4c188840f08ce 0x4341f383630216 0x211c453883e8217)) (q (w 0x42c1f3c8111092 0x1e6433c86850217 0x2c1dd81070482 0x2072207c06508b2) (w 0xd44d0446788ce 0xc4423380b7043a 0x2372233c10d07a6 0x211c41f80b7093e)))) (q (q (q (w 0x106421584671022 0x41c08683bb081e 0x19e4032800b0f32 0x74a207c24108b2) (w 0x74e0d883e71972 0x42c20c84671e81 0x1e6408381d30d0a 0x194207878f0016)) (q (w 0x1e6c12084590cf2 0x1961bd820c8017 0x30fc24c819f0db1 0x2a083c0eb1a62) (w 0x1e8c005c14f11d6 0x1e5c0e9c5c90217 0x126407590708483 0x3b9c5648ee487cf))) (q (q (w 0x11660318b0e881f 0x1e62233c691117d 0x142e24c849f01d6 0x103a290c79d172a) (w 0x1e3c0db8521056e 0x2c3d387a30b96 0x19ec3d4440f8482 0x1e6c20787930262)) (q (w 0x3ae45ca882c881f 0x1aba290c3e7106a 0x10e43af82051e46 0x2084132887f0f32) (w 0x16b40fb8b948b07 0x1e9c8ba87910f3a 0x7de20782410216 0x76a34ad09d1281))))) (q (q (q (q (w 0x1a520edc0eb06f6 0x3ac3c884b904ca 0x1e6485f87908d2b 0x1e4c08691750d2a) (w 0x1e6c0fb840f0482 0x1b22207cd7503ef 0x6dc355854b0046 0x2c3d185cb0f1e)) (q (w 0xdca120c40f0482 0x45d433d8ea3144e 0x1e44132801b0f32 0x9043c880b70f26) (w 0x103c0fb801b0f32 0x35424c845883ef 0x1064635424181d6 0x1e52120c241097a))) (q (q (w 0xf5c77441f783ee 0xe9c3c743738f1e 0x103e2a28ee8874f 0x172c1b944598f1e) (w 0x12340cf8da486e7 0x24c436e8d0f131e 0x16b43cc8f6707ae 0x2164427881321c6)) (q (w 0xdcc0a781d319c2 0x2a3400581f70216 0x3aa0e9c1f70016 0x103c0f7437392ee) (w 0x8341b189948d2b 0x2e5415b8d1f0146 0x17143cc88790d52 0x43416b880500ca)))) (q (q (q (w 0x2c3d186952062 0x22d2106c1d303ee 0x6c43c981310cf6 0x1e6c0fb800b041a) (w 0x83629088328263 0x6c409881d30016 0x4c48ba42d783ee 0x20644ce8b948a43)) (q (w 0x369c464832e8d2b 0x2cac0cf86b904c6 0x1a54498898f120a 0x14843cc810d0a8a) (w 0xb5c08587a706e6 0x7dc00581b10a8a 0x1202098c13103a6 0x414c08541d38b5a))) (q (q (w 0x42e3ca879b0262 0x7dc0a781b11571 0x2e00590030216 0x14b2085c1b71839) (w 0x3eb2098c41b09fa 0x1cf429681531666 0x1bec1fe8067115e 0xc4461487330dea)) (q (w 0x277412f8a0c83ef 0x42c73385f50bde 0x2c7ce814f036e 0x24e2a1809285af) (w 0x1a5a197c74d0ae1 0x1d1c049441b8166 0x1c2c383871b16a6 0x2ccc08484fb06b2))))))) (q (q (q (q (q (q (w 0x1cf40aa86f10262 0x1bec45787870efa 0x187461486f50dee 0x7da049c7a90622) (w 0x1e443d4813302a2 0x106a049c7a70126 0x1764374803d020a 0x99409991130622)) (q (w 0x204c871885b0dea 0x15340498859089e 0x3baa049c00b099e 0x5463668621144e) (w 0x5420fbc2d70f21 0x7341cb82031dae 0x232c49f8c891446 0x18740fb82650582))) (q (q (w 0x1e9c2a687a90622 0x1e4c33c85db0126 0x1e747cc858705ae 0x12ac0e6832e8127) (w 0x18746448a231196 0x7de76e852c82a3 0x19c20e83670809 0x150c3a386971dae)) (q (w 0x139c21a83b10c0e 0xb5e2c384eb09ca 0x116c103841d0ea5 0x26d433286df0a5a) (w 0x1cf4177813105ae 0x1ba438b87870efa 0x1bec07d8109020a 0x30a40a486f50dee)))) (q (q (q (w 0x81e18882650b0e 0x19c1fe8cb303ed 0x37e42038c5283ef 0x4240828efa85af) (w 0x4cc8898c891446 0xd66188861d065f 0xd9e2e480930f45 0xb340028ca70f69)) (q (w 0x127c0628798880b 0x66c88040c590b2 0xadc2028ee51e6e 0x21540db80c5172a) (w 0x256416b440790b2 0x1f3c5f989430a22 0x3a8c1fa819f0146 0x9944c186e91a7e))) (q (q (w 0x139457d895887eb 0x1b843ae8607086a 0x1b1c36585431dd6 0xc2c75586930a22) (w 0xd148d5824d049e 0x1e6424c83f50dea 0x438c13285ad172a 0x3e343c784071026)) (q (w 0x15341b3885510b2 0x1e4c049800b0b0e 0xd9c049868a86cf 0xfd6355878e86cf) (w 0x24e0498367232d 0x203a1b3c90311f9 0x8ec33c83670aaa 0x101e8ca80930016))))) (q (q (q (q (w 0x2bbc05a85af17a9 0xb0e2a280fb0586 0xd9e049867906cd 0x22bc39e81f716b1) (w 0x30a439986f50df6 0x40e220dc31106ca 0x72c15c90fb0c52 0x1bd439b83410262)) (q (w 0x126c35b88af0efa 0x1c7438f843e8397 0x7dc6598737083b 0x2d640338403020a) (w 0x106c33781cb02ae 0xd94410889b0622 0xd9624f866e8397 0x1e641b38ded0396))) (q (q (w 0x2c26786790476 0x32820e5c4070126 0x72c0498367881e 0x37b41b28ed2881f) (w 0x72c207828f0f32 0x72e04985450016 0x100c0828cb30839 0x297423986f500ce)) (q (w 0x20644d08ded1db2 0xc442eb878f1206 0x19e411d88810f32 0x101c049800b099e) (w 0x72c8be81cb10fe 0xd9607d8d068397 0x1ccc1a1822f03ea 0x32dc16185b4845f)))) (q (q (q (w 0x8be117822b044a 0x2fbc00f80f506c1 0x37e400281bb1b4a 0x8244da87cf09d6) (w 0x55207ac5451c12 0x8ac65b82c31f2e 0x1ed411780a301ea 0xc4415b82cd0592)) (q (w 0x3d642c885b093e 0xe4c1ed86c30029 0x192c17482d5086a 0x1c7c464873d1ce6) (w 0x1be437d861b0c4a 0x1534613863b0dea 0x1e3a117c49f0622 0x438c07a82c39206))) (q (q (w 0x8ec42d8799045e 0x1514005843d0cf2 0xd9c07ac859104e 0x8ee04981cb109e) (w 0x204c14785ad0f31 0x213c07a88550476 0x24c2a281cb10b2 0x15a44b640938016)) (q (w 0x63c20c8c7901eb 0x56c74e41cb9766 0x18740e584eb1816 0x1e6424f87fb0397) (w 0xf0c67f81d90cf2 0x24c00587a70f3a 0xc45d080048477 0x18c20c865886cf)))))) (q (q (q (q (q (w 0xd9c19044038cd2 0x8ee00580930476 0x3ec33c90cb1225 0x2dc4f987dd18a6) (w 0x21fc0ec82650f32 0x33fc11d88351042 0xd9e049800b0786 0xac45b086b91771)) (q (w 0x203c0ec8799016e 0x2caa203c3c307ce 0x314c13282c101f6 0x103e188815b1046) (w 0x127c74e828b1045 0x63a207c40f0837 0x116e1e1841d8d4a 0x2ecc0c7840309cd))) (q (q (w 0x1e64207849f09d6 0x101c22d81d90cf2 0x2c1e18cff0476 0x444a1b3c3670126) (w 0x1e64201c881016e 0x20644d081d90cf2 0x2c0498367105a 0x2dc15843678476)) (q (w 0x103e2e588c2880f 0xf0c0c786a50f1e 0x107620e878e8903 0x24c11d83670901) (w 0x9ac77c423b8016 0xc411d83678a8a 0x24e3ca800b0126 0x1e64424849f0395)))) (q (q (q (w 0xf0c0ec8cff0cf2 0x45c434280928397 0x2b4409423b8f2e 0x2e9c10c8bd4815b) (w 0x21210cc5450a06 0x25c462d4481888a 0x1a140ee451195a2 0x31e447880491766)) (q (w 0xf0c288818f0376 0x1a9464e878f081e 0x63c213837f0856 0x8ec1e185111766) (w 0x24e3ca800b0126 0x6ee049890901c1 0xf0c0c786a50641 0x24c48481bb03bb))) (q (q (w 0x42e43c740938016 0xb5447788968377 0x277c02a8a4e8477 0x2ccc27d8f08884f) (w 0x30a437886630262 0x1dcc37e877d0e7a 0x187418887750eda 0x347c7e187be8857)) (q (w 0x191415b82cd093e 0x15a42e7842b0c8e 0x10ae30e854b0e0a 0x1db474c826319bd) (w 0x31428a8645056e 0xc4430e842b10a6 0x6dc33c85690ad6 0x41fc28e854b0e0a))))) (q (q (q (q (w 0x2a6c3c78f670bb6 0x19e41ac856a818b 0x41fc0628ca50582 0x24c7b3851d14b6) (w 0x4032062c14f1572 0x4c4599870b094e 0x24c06283848263 0xd66515818e818b)) (q (w 0x41e3c882c1020d 0x51a1acc54b06b1 0x260c050869717da 0xd0c0a486f50212) (w 0x457468140a184ca 0x36fc075837b097a 0x319c855809a8857 0xd142158799016e))) (q (q (w 0x197c37e86e70e7a 0x317c3ba87730832 0x1874644864911c6 0x203c75c8679106e) (w 0xd642a5882d07ce 0x1e9c0058093018a 0x1e9c1ac8f8e8857 0x14460058093018a)) (q (w 0x18c16a804305d1 0x2dc2038d770e76 0x127c28a882304ca 0x148420188188a43) (w 0x41c3cc86790a22 0xd642a587a70856 0x400c0058093018a 0x1e540a78ab90126)))) (q (q (q (w 0xc42be8004818b 0x78c07d85b4820f 0x67412a8e2486b3 0x6dc6ff8295000a) (w 0x24c54d878f1bea 0x314005844717be 0x95606d878a836f 0x13ac4ee8c5117f9)) (q (w 0x1cf48c482d50ad2 0x1bf430d86e90e3e 0x309c31d86f50df6 0x19e415b856b0622) (w 0x127c54d878f1bea 0x1e4c06280930016 0x1e743d381b70f32 0x53c55c80931ece))) (q (q (w 0x32cc0598156836f 0x1fc0aa41f783ee 0x2ccc09881f708e6 0x1bd445783110582) (w 0x1fe76c86fb0e7a 0x3f6c654858d02d5 0x5ae0a787cf1ade 0x3a9c0278d050545)) (q (w 0x2ac475b857b0146 0x25645cf847283ef 0x214c0b581f701f6 0x1bdc4c1877d00fe) (w 0x15ac1888ed90dea 0x1e4422382c10cf2 0x19e446d856a80ff 0x53c3c9807f0f32))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c06280930016 0x296c0499087036e 0x35d40498f670126 0x24c083919080ff) (w 0xb720b5c07f0016 0x3ec46e80050832 0x6de05180eb0932 0x350425e8abf019d)) (q (w 0x2c540db83a915f2 0xc40a780eb088e 0x127c07882d483ef 0x33f434840f1816e) (w 0xa5605b803116b2 0x111400280771c29 0xc414a80fb09ca 0x1e3a14ac4eb093e))) (q (q (w 0x1e6407882950dc6 0x1fc3c882c103ee 0x2c06287a702d6 0x28c30d80d881e3) (w 0x111c24c8b150c92 0x128c32540d981d6 0x10fc0d3836d0392 0x1a5c388871d0d9a)) (q (w 0x3c08481051966 0x2dc52e8b5918ce 0x1c7c46480d90f32 0x1bd437c88af1306) (w 0x174444083111db2 0x20b440c89a10cf2 0x133c2a680f110f2 0x5ac03f83f70126)))) (q (q (q (w 0x3c600580c50f4e 0x67c295864d0545 0xea40e18d4109d6 0xb0458a80a3036e) (w 0x3ac3c884470932 0x5ac3c841a78062 0x7de2d687a28393 0x1fc0d387990392)) (q (w 0x2c06287a702d6 0x24c0788ecd01e2 0x1a143ca814f1572 0x141425b8d348017) (w 0x24c801407f8a06 0x332c7f9400b8016 0x1203fc0eb00fe 0x38743c740c58846))) (q (q (w 0xbd40d1910881e3 0x5ae4c186e91256 0x206a0d1c5730065 0x180401941a78f5a) (w 0x3f940518e1c8393 0xcc0e48799093e 0x1a7c12283e2852b 0x43416089190912)) (q (w 0x8fa1d4c26506db 0xd14122822707e6 0xea4031816b0dea 0x22b41108587110a) (w 0xb041e5830d0616 0x5ae132818b021a 0x8fe4c186e90789 0x1c3c29684ef0e15))))) (q (q (q (q (w 0x1bd439b83450bce 0x12ac1b68063047e 0xc2c0b58b95094e 0x200413282c10796) (w 0x62c08688ad052a 0x2c3c9835111ca 0x4464219416b8cf2 0x2c8c0198f0500ee)) (q (w 0x44f400242958a92 0x16b41d4c79906db 0x22b414a88010f46 0x239444f803106a2) (w 0x27f433c800b02d6 0x198a0b5c00b0cf2 0x230422742959e6a 0x127c37e87990392))) (q (q (w 0x288c74e87850582 0x18747b7878f0de2 0x333c82583111d9e 0x127c2028c88878b) (w 0x41240e48799209a 0x412c1888f6f0f1e 0xb040a843e3999e 0xc442e9881b040e)) (q (w 0x154c4c1892a82a3 0x204c8c686f504ca 0xf8c0a8844f10a2 0xc441e283991dbe) (w 0x3b3c824878f0c3a 0x15246678f6f2096 0x5462ed816b0016 0x30a41228f0102ed)))) (q (q (q (w 0x1df45b8917287c7 0x1bd437b86e912ba 0xf5422b43f38622 0x14b4790803b0722) (w 0x1cf43bd8b7721d2 0x244c37786e90e5e 0x4346fe83f307c6 0xfdc00588731e7e)) (q (w 0xee41a889b0622 0xe461228f010009 0x100e01883e39852 0x1df417989670ccd) (w 0x101637a86f70dd2 0x139c89e80fb1549 0x1dec33384eb031e 0xcf437786e90d3e))) (q (q (w 0x309c61484031042 0x16842d181e3080a 0x1e3c01d83c30b32 0x20d444d85d50622) (w 0x161c00585491112 0x1e64838854e8077 0xa8c0518fca8857 0x134432384350aa6)) (q (w 0x1cec373895d1192 0x14b41ec87410e6e 0x176c3308bad0ea6 0x13c462f84ab094e) (w 0x23242b786468867 0x17542ed84330f02 0x1df439e88e08867 0x10cc1a286f70df6)))))) (q (q (q (q (q (w 0xc6418d84a70956 0x203c75c8a2318be 0x176c278842b0392 0x20bc2ea878f0c3a) (w 0x3c142f88f008393 0xc41b644338066 0x197c837848286db 0x1e6483880b7230a)) (q (w 0x10cc1b68eb9101e 0x72441583c30b32 0x20bc30e85d50f1e 0x161c0058549106e) (w 0x5ac0a8803b07ee 0x115e0b587a8887f 0x102c2ea80c101e1 0x25143cc870110da))) (q (q (w 0xc441fb85870066 0x32d416586d081e3 0xfcc51180390406 0x13c46fe89551706) (w 0xe6188861d021a 0x232c37a85530b11 0x21b440b82c11db2 0xe21f9c3110c3a)) (q (w 0x3c41f980399972 0xec2c3800b08ae 0x3c621f816b02a2 0xc416085210751) (w 0x239c63687988753 0x139c52984eb18a6 0x1e1435082f301f6 0x208c73c83110cc6)))) (q (q (q (w 0x168c21981e30752 0x3fc1e185990b42 0xec21f80f1087a 0x5440b5800b0a92) (w 0x1af412283de8077 0x2e0c3c281e30082 0x1e3c188861d0de2 0x1ba43bd829481e3)) (q (w 0xcfc131891122e6 0xb2c16482b70622 0x3fe43f82cd0f76 0x41441c883111221) (w 0x18740a882b701fe 0x4cc40c80f109ee 0x1754435861f0f1e 0x21fc440800b10ee))) (q (q (w 0x161c2ed803b105a 0x15b43a940ff82d6 0x2324331864721a6 0x1bdc37c86e90efa) (w 0x13d407f8c270dea 0x21ac30f80f109ee 0x21fc30e85db0b0e 0x20b40b588810622)) (q (w 0x2c01d88770baa 0x309c20189a081e3 0x16842d181e3080a 0x1e3c07883c30b32) (w 0x21dc44085d50622 0x15240a8803b105a 0x62a01dc16b0016 0xe600583510072))))) (q (q (q (q (w 0x227c078c4dd031d 0x15248358ffb0072 0xec2c3816b0016 0xe6005803b11ca) (w 0x1e3a01dc00b0eca 0x3fe2ce8ea90b4e 0x3fc0d382c1065d 0x115c188803b0c3a)) (q (w 0x32bc005803920aa 0xe6342800b0072 0xd0201dc20304a1 0xe446a4151a0ce) (w 0x1d6201cc7950016 0x1a1443b416b89f6 0xcbe3428880852b 0xca19fc99b0565))) (q (q (w 0x3043da43a9819a 0x30615b82cd067e 0x252166c7670c55 0x6d46ec82b304de) (w 0x266c04a40cd819a 0x9bc15a41b5867e 0x42f20dac99b036a 0xf3c3c742b584de)) (q (w 0xfce2be878e87bf 0x3952201c1b5065d 0x101616a82e909d6 0x1adc4c5868510fd) (w 0x9fa219c311117e 0xbcc6138c290116 0x22bc4b186f522e6 0x22e08683110d6e)))) (q (q (q (w 0x15cc342817710fd 0x10cc045815500c6 0xa7441a8873021a 0x1b5c27586648117) (w 0x346c30a85470c36 0x258c3be82f104c6 0x397c0da427f888e 0xcc78080770bf2)) (q (w 0xc467e8e3e887f 0x13545dd90e888af 0x1adc45789cf0e6e 0x19e41a8448389e2) (w 0xea419f44b79136 0x28c24f84668753 0x1dc0d181b50f32 0x22b40c588e50066))) (q (q (w 0x119e33d8aab0cf2 0x133e48385c713d5 0x32ac3188bcd156d 0xbcc031826303c6) (w 0x22bc374815505e2 0xd0423986f50146 0x1c3c2f282cc89bb 0x311420a42cd910a)) (q (w 0x233c16644ef8826 0x22bc46486f5068a 0x19d2166c2c10d72 0x243c1b7855f0a32) (w 0x28c03183cf1956 0xebc166815302aa 0x1374184830b099e 0x27f448b88ad113e))))))) (q (q (q (q (q (q (w 0xb3640082c1021a 0x1e6438185ad050d 0x12dc0a788e5059a 0x43400588010072) (w 0x19e40c5867b0f26 0xe43c984b708ce 0x7d2143c7a90016 0x77c19f41f581f6)) (q (w 0x16b45ca8801056e 0x127c3a086bd0f46 0x1e6433d88e5080a 0x227c45689fd0782) (w 0xa1c00584b70cf2 0x49c2c942cd8072 0xc40a7833f85ca 0xcc03b8402875f))) (q (q (w 0x50c5ac41df83be 0x77c41182c12356 0x1d0437e86bd0dce 0xebc3cc832f080a) (w 0x171c2ea88990f1e 0xb34445904b208e 0xe400584b7050e 0xb643dc41438f26)) (q (w 0xa24031819d1d66 0x3346ec8e69056e 0x77e019899b0752 0x77c4c586f7089d) (w 0xe42ce85950622 0x4342008ecf0a3e 0x2c1cc87931fbe 0xca0efc1430cba)))) (q (q (q (w 0x127c40985270182 0x10040ef87990516 0x165476783110732 0x3f7c08681430cba) (w 0x4122060c7930016 0x30600580c10d0a 0x10640efcf1d06c1 0x2f24296836f14b2)) (q (w 0x1bdc39c80631956 0x262c48d88210146 0xc44005808b0866 0xe406087930286) (w 0x1bdc1f1408b90e6 0xa1e43983111316 0x80c1ea86c10ccd 0x1df415e82b90082))) (q (q (w 0x8742f58bf70efe 0x208448280b70d6e 0x22c3cc9051050e 0x409c2ea810d0f1e) (w 0x2c444887310fe 0x50c188865d0072 0x161c06085db0f26 0x22e2ea84cc8083)) (q (w 0x1de01980770345 0x120d1c3911221 0xadc7598063019a 0x29d403b886b0346) (w 0xec5c140778622 0x1ce461490e90c86 0x205c278898b0dee 0xb2c16082c91f56))))) (q (q (q (q (w 0x12f465d403b8622 0x1bdc4c5879a850f 0x22c2ed803b184e 0x77a01dc311029e) (w 0x32ac52c836f14c2 0x3b1403180a30f12 0x20644d08eb3043a 0x1dc01d886b0c3e)) (q (w 0x22c3c783110082 0x53c00587930286 0x1bda01dc0390182 0x3fc0d38ed91316) (w 0xec3b29059195e 0x50c18880390016 0xadc0d1403b8f26 0x78c23a8cd280ef))) (q (q (w 0x1ba43dd82f3056a 0x1bd403180a3014e 0x1dc6138eb3043a 0xc4421f886b0c3e) (w 0x4e41ec8f3480ef 0x205c2788c2d11ce 0xc4416582c10592 0x21744594139893e)) (q (w 0x127c09c8527102e 0x20644d085008273 0x414403b813910d6 0x1e3c01c85870082) (w 0x2c3c981430116 0x1e6406085db029e 0xa2c0d340418076 0x416465784f101fe)))) (q (q (q (w 0xec3cc80410eca 0x1e4c0a183110016 0x1974345403b8d0a 0x1de01d80418286) (w 0x19740118add0009 0xd82060c9fd113e 0x2aa40728a5914aa 0x2dc84e87990972)) (q (w 0x3acc10e80630146 0x1dc06088010582 0xec44f818b06a2 0x2c0a7808b0f1e) (w 0xee0a187930072 0x1203bc031067d 0x1a7c0f185231466 0x22e07d81530b6a))) (q (q (w 0xabc159826f1c51 0x39615a8bd08183 0x28c05387c30182 0x53c03b87990116) (w 0x115c1e183e90062 0x68e03181548273 0xc40a782e5024d 0x199c34d809a83bf)) (q (w 0x167c61485a30406 0x1df44c886f50e6e 0x22bc15e82b903c6 0x11cc2da86b70d72) (w 0x77c3cc80b716b2 0x115c07d81391042 0x21fc2ea83c30f1e 0xc4444487651d9e)))))) (q (q (q (q (q (w 0x77e0fa84728273 0x439a0fac00b0fb1 0xc405180490116 0x9be0318e3e843b) (w 0x22e018808b02ae 0x22c05380e50f75 0xadc61386f5115e 0x1dc3cc821d0182)) (q (w 0xfa4188814f087e 0x3ec5b040778786 0x424179408b82a6 0x249c36d82030002) (w 0x22c05780b504d2 0x1af43508c29181a 0x267420287410dfa 0xb2c16082c91342))) (q (q (w 0x61e185870622 0x28bc053c0fb04dd 0x1cf4202881916b2 0x309c37a86fb115e) (w 0x1dc1b687990002 0xec09c822103ea 0x2c01c87930286 0x77a000c00b129a)) (q (w 0xb043cc849f0f6e 0x3fc0d3828f1db2 0x4e40008547195e 0x50c188800b029e) (w 0x1a1401c803b0f26 0x12020c0410003 0x9fa03bc0310046 0x2d62057c59301f6)))) (q (q (q (w 0x2bc3cc8a5d014e 0x3b6437a86f7115e 0xd4402080771002 0x444f88ad13fa) (w 0x1e4c0a183110076 0x63ca80390016 0x13c401a8c630efd 0x171c48487a2806b)) (q (w 0x34ec33340398f3e 0x19ec44d403b89ae 0x400580388083 0xaf412783448003) (w 0xe65d384e68017 0x1de07d82d71add 0xcd2053c11b077d 0x1242057c52f21d2))) (q (q (w 0x449446e40c1a0c6 0x3fe25f8aea81cb 0x358a045c6b50115 0x3f02084c0eb0966) (w 0x13ac236852b0ede 0x126401881b70386 0x111c58a80a301d6 0x4e6344882c8237)) (q (w 0x50e16786871efd 0x1c441c484350029 0x32cc3e48c5321ce 0x5547b880b501f6) (w 0x1cdc35e871f02ae 0x50c1e184050e82 0x20843cc83f70a9a 0x2d629282cf133a))))) (q (q (q (q (w 0x38fc1bf8959024d 0x2d4031814314da 0x1b3a05ac031029e 0x14ac21b838b002e) (w 0x5e86784850a5e 0x174400b86870d51 0x49e29287990f42 0x50e867906f0a55)) (q (w 0x71c09384050f4d 0x1a744c88737028e 0x28bc6bb86b9115e 0x9943cc80b70a9a) (w 0x171488240b5816a 0x63a0dbc7a1024f 0x6dc0efca6d06fe 0x2d681d80b500c6))) (q (q (w 0xc405a8367036d 0x101424f808a816b 0x49c41881390786 0x2d441a880f016e) (w 0x2aea045c2cf0f32 0x22c075854b0d0e 0x2c3c0ed879c816b 0x30dc031841901f6)) (q (w 0xf0c1ce8a6d15e2 0x3ac24c837b016a 0x46c3ce40b58116 0x1fe04580b500fe) (w 0xe2c1ed8f1305e9 0x14bc16a822d034a 0x264439b8147090a 0x22bc21b89630d3a)))) (q (q (q (w 0x28bc86786b70d72 0x35a424f8265016e 0xb3c2eb881310b2 0x71c00b408b829e) (w 0x1a744c88737028e 0x28bc58286b9115e 0xa9200bc265016e 0x4600780112182)) (q (w 0x53c47c806b01c9 0x153400b80110a4a 0x22c34380b704ca 0x1a1c44b408b80fe) (w 0x22c24f88590b92 0x22e3cc807f1d62 0x114c05b8a030a5d 0x22c413880f20e2))) (q (q (w 0x1e6403f82cf0a4a 0x2d634491968117 0x2d2072cdc310b1 0x22c81d40b58d0e) (w 0x1e3c76f91a88117 0x1a1c7b38f8d07ae 0x32cc1c4870a8237 0x1ae2093c14f00ee)) (q (w 0x455c0aa85e319c6 0x18344924139829e 0x1411e838117e6 0x37e4093813900c6) (w 0x1e2c27584fd09f6 0x215442d90090bba 0x1e3c33e82ad1ece 0x3b5408d808b1f1a)))))))) (q (q (q (q (q (w 0x2b405980a30a4a 0x360a093c2cf00fe 0x4c63a481310a86 0x12093d171024d) (w 0x4e4041807706ee 0x215476a814f160a 0x161203bcf671bf2 0xe041bb892504ae)) (q (w 0x3b440418005047a 0x13ac6fc807700c6 0x216c80485dd0f16 0x19f41568f6710aa) (w 0x9940458f8d0f1e 0x3b5408d82cf015a 0x1de093807f0a4a 0x1df418a90350cc5))) (q (q (w 0x2c1435b82bb12c6 0x32cc46e408382ae 0x4c4041806707fa 0x49c03b85c91132) (w 0xab47b2854d1daa 0xb3c05682650cfa 0x29a033c07f0236 0x2fcc060800506b6)) (q (w 0x3f44006878b00b2 0x99433e814f10b6 0x45c424c82cf015a 0x1fc08d808b00ce) (w 0x302006c07f1fae 0x1a1c0064059897a 0x208a006c07f016a 0x205c2c3854f0cfa)))) (q (q (q (w 0xb3c4108f7f133a 0x143444b40678a4a 0x1ac5ac407790e2 0x5c03180110d22) (w 0x4613280b707ee 0x4453c849f0b05 0x19c03b85c50b96 0xfdc29282cf0f32)) (q (w 0xe8c12087c08023 0xdec0759107112e 0x1e6a00bc8f30a96 0xfdc58a8435040a) (w 0x44544b940678b96 0x1874439406b81d6 0x22fc03bc60310ea 0x1b94370869f0eba))) (q (q (w 0x38146a0819f054a 0x3fdc03585971d3e 0x3b8403380a31152 0x5c2e5878f0cfa) (w 0x15042a582650b0e 0x3ac1bd88f30f22 0x342a682cf0022 0x41ca008c7930a4a)) (q (w 0x25745ea8b1706be 0x43a458f8737086a 0x3eac33e882309e2 0xb3c7bf899d102e) (w 0x1ea00bc525001a 0x21945ac869114e2 0x20147d385cb220e 0x2dc292814f0f1e))))) (q (q (q (q (w 0xaa448240678f32 0x14947af88b50d52 0x1ee6378e0880d7 0x178c3d3910b0c95) (w 0x19f41dd806a80ff 0x343cc801700ce 0x151480140178022 0x5e008801706e6)) (q (w 0x172c033c2ff0f1d 0x5c81888330a8a 0x12404240118022 0x463438010802f) (w 0x1a7417a822d0549 0x1a435b86b912c6 0x53c2eb8ce1104e 0x3eac33c81c480d3))) (q (q (w 0xb3c40980ad102e 0x177442d406b8a4a 0x19f41d0840110aa 0x4419b810d1daa) (w 0x127c1ff4083801a 0x1402284628117 0x12c421a8491168e 0xe84200885910b6)) (q (w 0x126404587990cfa 0x53c08682650106 0x34008833700d6 0x11634380111fae) (w 0x301413188f716a9 0x1514498867900d2 0x2a6c409884d19c2 0x1a60a785d71f1a)))) (q (q (q (w 0xf5c035cb871ba1 0x1a1c034878f1ece 0xb3c00880450cfa 0x28dc43d400d801a) (w 0x1e72008c78f0b96 0x465a006c689001a 0x3a5c8524045951a 0x2c3c297810d0e82)) (q (w 0x36341800c80d3 0x32041c4f92045 0x10f41b0400d806e 0x3201bc5450902) (w 0x336c487400d8d12 0x3446a408b882e 0x13ac1a9400d8d0e 0x439c03184e7086a))) (q (w 0xa1a053ce3f0786 0xd841b784bd025e 0x2e45c98fba816b 0x49e06987b88237) (w 0x3452097c00d0f19 0x25e4a48079012e 0x4c64158213106d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(4,1062181873515685699593299025945),(5,11806425149669825126432),(6,12953534495),(8,1080983769014222944),(10,846849518089030855946956030024),(11,71032915230468907488960626),(13,1761313),(17,1058469619772547207),(22,950373332574011551),(23,995415378846400626),(24,14698537099),(25,1035928528602734689),(26,4198810400709563766922617561538582),(27,596758131850837812301245366386),(28,76171182131347190535766170),(29,7708172374925484602595248007774234),(30,1414163272303001611),(32,136354542354552),(33,281777395940179522902717084389051325669398),(34,1080983771161706592),(36,14161666199),(40,794657),(43,1121499123834839191),(44,8523382168583398432918),(45,1843406),(48,83569393803297),(50,579425761895389517356815802543),(51,1058472921193373742),(52,36225154660049913781514436500005314574),(53,76171477301775316633272495),(57,9298167925029865488417),(59,916151800548384033570558787634),(61,74962071826276326110314610),(63,113648177313444974033510455),(64,2332717292293651395036583345496090),(65,4612095891077415190557),(66,8671010161618616500338),(67,41210611604508805926315721856813498400),(69,69520872489714885332385934),(70,846853145309220565352855535686),(71,34456525915544701768908806),(72,28110587807869520008265734),(73,9150643533478849101855),(74,833264898855452814),(75,70729798237268071171743882),(76,8855301933377975492641),(77,8276094731445308140653526317793302),(80,10505680474750054669412210551738910717909617860626),(83,4766908537162942745316768503562271),(86,131955221250102),(87,871582331249792817666055667744),(90,968390482010407065),(96,8523382169133892862102),(97,156546007458148055864755836975851614969878),(98,9150666051477992194094),(102,7932924206643713990770),(105,11437526309087280939033),(106,1040449725315358862),(108,62480003920862672815812206777862651959),(109,4612122915974116999197),(110,164715609056293214608402239853931062886425),(112,1966286),(113,96768164454446),(114,9150512885652033036366),(115,8006819269330750095513),(116,1121499123834781831),(117,127008090284239),(118,1121523315238363340),(120,9298240006267967594703),(121,55616786528941771532173446),(122,70424393627088876133285920),(124,1085494517682266247),(127,9187464955233519714418),(128,26297162157928485549760538),(131,8634062628626401517743),(132,9187518998432672448654),(133,8523233532201562980467),(135,1824007880823758854),(141,503637012845616319352831089184251855388682),(147,767588716422459951173956198438),(149,72846451641947425848352882),(150,8855477610054239772814),(151,12953534622),(152,7140032177226853760242391315857440),(153,309521584070432314625576140826),(154,128658297241686),(157,963884132261617799),(158,96720965417101575888158752),(159,581898013425370781073156456587),(160,5030609566527761580877169369702446),(161,479156623139417778155876111317073861459982),(162,1950089428668399638),(163,93695994163116321102151711),(164,284745856294081232413839851546),(166,8855495628299160141870),(168,37783211994006760236449824),(172,69823362131476081516896302),(173,1135012671697158205),(174,67706930168806899335651361),(180,4543799551110257259754182165364767),(181,2535600813684069096083428248813612),(182,3579082731498452017181),(183,37783174906860529969782809),(184,932333094467510406),(187,1117019163707097185),(188,102816619053134),(189,136903090692231),(195,13873000950870357991480),(196,50475051293364720217825302),(197,131956832157786),(199,14698537094),(202,222104838832168),(208,4126059831970073725397927969633190445918314540),(209,1288108110657085466),(211,128658296979510),(212,8670811988390866919538),(215,8597025012095827361942),(216,1058472921126355058),(218,55314813283413100638126177),(219,1917121),(221,1040455772025577518),(222,96716463893623736394522639),(223,851283145722814619),(224,71032878246906565814698030),(225,990912328974418034),(228,12455247340835465328444153862269850819774818084214754180022304),(229,22016489064314851403928098704648957343933378592800),(231,127006882013353),(232,9334894774494520754291),(233,579423642696077408315296374816),(236,8892389116448727556303),(237,1058472921126330575),(238,1080993118689124559),(239,1058472920723611790),(240,8855491097759551512599),(243,8523238035801391882410),(244,8892366574258851537069),(245,932341891634405515),(247,1425521),(248,8670811987840976789619),(251,72540013725840585167134752),(258,19109802617489906538005272892369387551),(259,175867882701268329260168837000387517088950471882965023),(260,4612122915974116933661),(261,104576695600647841765367834),(262,337599989511235781381985995630047201280032),(263,1085484072321605767),(264,1040455772226838663),(268,41875712499088807383029146213448073330),(271,1121524412870746278),(273,6369444173129812637842476311650351),(275,3288653839),(279,2620652002506025054251688039693875134037688352),(281,9150593986731289845789),(282,97318255845422),(283,9298212968722586116187),(285,871584749913088770774127009824),(287,8377068488243220769338017951662106),(291,277330306866150151540777033775),(293,765690009562390577),(296,4132304886632685076520),(297,284754017687187867269845041178),(298,5755947154283021475896),(300,1085494515534733454),(301,1396198901304148006),(302,1008920128266493985),(303,1062978719373975691),(307,72846451569883784362279086),(309,1040455772629491850),(310,72544220187044318847295647),(312,6936818041063652671602),(313,102816619585650),(315,100067639189619),(316,6490995069910369124448569723273248),(317,102266796662899),(320,131957033476273),(321,1116998272919207993),(322,960756330244797690802749276192),(325,299610809352780439751368302624),(328,9150449855604658192552),(329,7969808679346279465096),(330,132506587021408),(336,623989487689375270816709279792),(339,1062978719843836079),(340,10588994101595125514272),(342,9298276037812422615155),(344,1042382087327481035551121268758),(353,41875712501564687461514319126456057902),(355,11806208973589042167833),(359,1581239),(362,12987052816778924843040),(366,114363102060679),(367,111829918476949987696984103),(368,75264635128894884081279129),(369,138554572243023),(370,72846451587902581052252274),(372,12987052816778589241376),(374,34231515423619814515075923824446013471),(380,940939013525403961419945697309),(400,1966254),(405,96767426256942),(408,8671010155020405497970),(409,71032915284523648158122098),(411,131956026753114),(414,6368961373794592712843636861444142),(420,623994324019910590635405590667),(421,136355549888632),(422,869297544165146785),(423,2535585955985303265378411156332566),(426,71032915266509249380204658),(427,19109802627395240610011181250073182240),(428,51687297549436662562676758),(434,46848273857044879218393120),(436,1085484072322023622),(437,4178651795082777512440015679045646),(441,9150666051479267893455),(442,16926990841650492131721241),(444,1040455772226904199),(450,128656686448704),(451,138554572914812),(463,6899870505871676227698),(464,9298239996920775581789),(467,1040432129304018990),(469,1085496714557874315),(470,130869429999517199419834399),(473,69291121041790809157195973726378098714),(482,343045836589639601734513444756127257993248),(485,299616248522722925113529073690),(486,70730241085243671794761843),(489,23021416385294900060731287759221440807959687061530),(491,131956630732914),(495,968387729405567022),(498,995415378242396298),(499,74961924220789191112073274),(503,8338910223695779127410),(505,8634008573885799260206),(506,614090803558139171936909811758),(514,871580820129416288927610495008),(515,1042382087327481035551121268767),(517,41210489810997543241977035699951992864),(519,614090802672497231485666066463),(520,1121499123901980838),(525,41874373565388964303945757211415248928),(526,1040451924339015726),(527,767592950577837568706499502102),(529,9150666051477992169518),(531,579425761341856577561457639566),(533,22655773353403843832775107632736926480244796768288),(534,136902083854369),(535,8671010166018608849031),(536,12987016787981905813536),(542,1085496717980950733),(543,596756619807957435141875187809),(545,118211795902578),(546,120410819158130),(547,120410953375858),(549,106115422855214),(550,119860996235379),(551,6490995069909336106780441988153376),(554,8670987648568080588967),(556,74962256311735307723489326),(557,1058472920723611823),(558,9298212968722585886781),(560,1085463729074856075),(562,1950094376806252576),(564,123153624596544),(565,623996741871657931576532607090),(567,842273747042017394),(568,74961665934843113161072789),(569,19647258430245742634549270),(570,1085468127255675049),(571,12618117929805699014681),(572,75263749811297729922900116),(573,71032952232041246404968562),(576,71032915284526946693070962),(577,710642567847198789508945674266),(580,19647110820264355939172366),(581,1121523314097201198),(583,10671480878),(596,1670871199909281824),(605,9187460451637516640371),(606,119311441690777),(608,123709622419609),(609,12618009843414642122777),(610,32342344752912628957028366),(611,14832836817),(612,1884385),(613,1008925627905581208),(617,8080516178032161185927),(620,8302021240248908120221),(621,8486322022506594091054),(625,981902929555538035),(630,4766829272729370187430001906024479),(631,8670938105125566800014),(644,8539508527287539113596986302324758),(645,1040445321497026649),(649,9298276019114752237646),(650,309521584070535900715809177632),(651,123158188490785),(653,932353985255563398),(654,136355147006072),(657,1059731987518848873676346228762),(659,309514329630174497402702463008),(660,41875712459469587563888729095205036090),(664,299616551934913576221182001177),(665,5111707024243891816572272253607961),(666,9150666051479267237934),(667,1058448727105191982),(669,8671005642625087955083),(674,129208120270962),(676,15436898419),(677,15705333875),(679,20771641890459601515178760084308738080),(685,788217356501590155),(691,96722736381093845670412320),(693,138554170261628),(697,968387731620216967),(701,70730241089747271422132338),(703,932345739991900206),(704,4543789635498434097596882393235481),(711,788217356501565579),(712,1062978718568669323),(713,8670956121173276180594),(718,15705358542),(722,70730204160225930347069582),(726,36574175444400187866800160),(728,1396207697464320022),(732,1058458625931321514),(733,6936866361981906311838118422577222),(734,9298167939323516395550),(735,623989486730122071433989062717),(736,1135037413930401981),(750,37783396492999085485949016),(752,37783101264017565484982304),(766,343045836346250665029640582780883600605216),(767,1058470170803527726),(768,7932937721842857205875),(770,15385107038258567241778),(772,134705409843314),(773,134705409581170),(775,124808731189362),(776,30908242676918713102727459530913218592),(777,134155586650226),(778,134154512908402),(779,1099002567986659442),(780,124258908258418),(783,8265123232001669980187),(790,1139547610090455154),(791,136905640812658),(793,9150643533480057020530),(794,134704470073458),(795,299610809168213914324107051039),(796,37783211994024354503131168),(797,36574286084320138514333728),(798,1135041810500321395),(799,76171477279255116050219122),(800,71947000857817276047921273643926290454),(815,849264650346164774728439889952),(820,581898014790542441863391010931),(821,11208417418),(822,100616522227758),(825,114363102224523),(838,556722723802846370701950493530135640408095),(839,100615985488010),(843,222652312666118),(844,37783396492986988307603485),(845,224853617901608),(846,3449143),(847,3514655),(848,3547451),(849,37782916774058281973399612),(850,1040445326933483655),(851,69955653855569445169670854628402978838),(854,3514649),(856,224307486441571),(857,309514329630138468605683433504),(861,128105185640615),(862,3547423),(863,4612208486017445355549),(866,213310893555784),(867,3187043),(872,32038452888361113923944458),(874,4868318083307114444611828096360480),(878,1058472920454709362),(879,37782916774043986778521632),(883,3547447),(884,3383611),(885,2810171),(888,14020088512500852293692),(889,64685206127272410331078795),(894,3547457),(895,3187015),(896,2535600816706494325583344669671456),(899,222656742391880),(900,1062974317032202355),(901,224306009833544),(902,8670866033785418399882),(903,1842034374364004401),(905,3187019),(906,1032495794575179479080858001434),(908,3187027),(911,3383639),(912,1058472920454586482),(913,284755528881373903497283764246),(914,71284395073505132211378290059744043040),(916,1445706064028319770),(917,1843312),(918,284755831075917288663650066470),(919,3514715),(921,19647258394216945615552526),(922,11585118278274758623261),(926,3514721),(927,623996741871657929925385986162),(929,5030631850959625915637973905571870),(930,103915929870504),(933,33853797224871843798065196),(935,15053047625036465766440),(937,33853944816845430664527916),(939,11806208973589243494429),(941,2535600816705977789725482202652727),(942,3416435),(943,284753715345052498620269723679),(946,136355147202680),(948,2535600813684069078067930227703852),(952,284755830743754298146871984154),(955,36574286205931623916429337),(956,8486488679886492393677),(958,3416445),(963,3383667),(978,124252666609715),(1000,7895909108658951888924),(1004,1884366),(1012,963870386419859479),(1016,128658296782878),(1022,824246153520562329),(1023,138553095626845),(1025,12987642858157554401312),(1026,16108044462),(1027,132506855604330),(1028,8670902060383414247575),(1029,8486434621845811880075),(1030,9297875164114440912942),(1034,123155906756641),(1044,8265105217604838694970),(1053,299616248522718419313334919194),(1061,105563720744993),(1067,16108044367),(1070,8043744286519219970071),(1071,103367400765086945107173401),(1074,9150666047630171045977),(1075,1117015867252736089),(1086,72846451619424479909306545),(1089,842272098110136459),(1091,1085495068377850032),(1094,1085496717980688557),(1095,8043748803866770071667),(1103,16108011726),(1104,1067473522573025395),(1105,131951999377438),(1106,1040449725315268631),(1108,118207768879242),(1109,2892091),(1110,16108011694),(1111,3383583),(1112,710615365687965782955581202463),(1114,138554573144188),(1116,9150621011629736509529),(1117,11437373169657520209951),(1118,9150666047626010296409),(1119,10551947470165694996502),(1121,5030631855493097532009655514169375),(1122,106394770402113081544810528),(1123,1040432681274720302),(1124,3449209),(1126,37222278560234260733345524105107112070),(1128,1058473471284658290),(1129,160949132097927575430135726094),(1130,1966310),(1131,2072806),(1132,118210050646062),(1134,29319698112917294823981078),(1135,3088737),(1137,36574286124865180886564896),(1138,131956832206944),(1140,9298240006267967332527),(1141,132504037343265),(1142,8486484160886587252763),(1145,74962256293718162583183475),(1146,1117024664621293735),(1149,26296202859673312393682958),(1151,71334740879533037279838348),(1152,8892299034010014236811),(1154,86441553801713007995387935),(1155,8855301932278463569979),(1157,6899906540717217112215),(1158,846779546565165170),(1162,1008911880251736097),(1165,309519467786282299260091490318),(1167,916151799441142539984130727986),(1168,9298276029016866521177),(1169,871575682010008341325995057232),(1172,968374535870169230),(1173,11437526296992653131814),(1174,11806479192865622130736),(1176,8671010108833265868823),(1177,9298212981916725420093),(1178,1062978716488294539),(1179,986391134678147211),(1181,102266998014131),(1184,16926990841650492131721238),(1185,1040449724912812182),(1186,8043748803868984664179),(1188,932341340871843994),(1189,4685796232327512740683547532599351),(1192,309514329630138468605683499040),(1195,93469629595694),(1197,102814874558598),(1198,3383643),(1199,1589821252104175642),(1200,2842939),(1201,3416379),(1202,2580767),(1204,29319845686888028321480733),(1205,87421711769734),(1207,124259109585010),(1209,1040449725382910154),(1212,8264857495986705793102),(1214,8264857495984155508782),(1216,120407194820742),(1217,3383607),(1218,72544072590571531473723507),(1219,2629943),(1220,19647073926779507122053142),(1221,1032479775902164654429017956383),(1222,2810167),(1224,3449175),(1225,76171182131349937166835826),(1227,36573843362474465589395478),(1232,9150593972441799458873),(1233,932333094467510411),(1234,932347937941610635),(1236,846779544820039726),(1237,131955221053470),(1238,131955221332032),(1240,788217906391629963),(1241,103366643826827),(1243,986391133402873998),(1244,106394327572162320697884704),(1245,102815008776326),(1246,8265069173412978876431),(1247,788217356300238987),(1248,842269348257251467),(1249,1062978718233223343),(1250,932341340804694166),(1252,309502843506551433487194472470),(1254,1062978720179241074),(1255,3416411),(1258,14832607381),(1259,1080969475564863656),(1260,8670987648570161209459),(1261,131957100101662),(1265,126457662914590),(1266,69521278376644494559854707),(1267,128656686170142),(1268,1134992872366907451),(1272,113262583087151),(1274,116560246309013),(1275,102816082550923),(1277,932347939015483531),(1278,16108044518),(1279,96767157788718),(1280,128657893621807),(1282,1135030266030686301),(1283,7674777888649368551563),(1284,1135039063399211180),(1285,131956429463761),(1286,13355901066),(1287,1040445877024571527),(1288,6936818044912748806259),(1289,70730204160225930347012234),(1290,8634058125027579117706),(1291,3039553),(1292,986375740105891990),(1294,1116998273120780461),(1295,8634062630277010899082),(1296,113810124955786),(1297,37783211921949166198521888),(1298,284745856257174233466464870422),(1300,118208171532426),(1302,9298194926832661831741),(1303,10551929453568162258958),(1307,1080987620258201714),(1308,8633918497494601515146),(1309,1135043461982617789),(1311,9298275992726473170974),(1312,113811198918822),(1313,13892968591),(1315,9150639008432972570679),(1316,9335110974215608688754),(1317,13651153631026661179442),(1318,4464580488031405129753),(1320,309519769833269774274917711901),(1321,76170591763467142023053466),(1322,72543482213691981294649486),(1323,1116976274834137143),(1324,968391028141899890),(1325,128657894522976),(1326,299607786041985620508739362830),(1327,71031291804385585078034547),(1328,132505379938511),(1329,968370137823658134),(1330,37783211994004011390222378),(1331,932333094467453063),(1332,129207784136843),(1333,74961665682618988334882871),(1334,1058466322848465038),(1335,770066411365351035276938838048),(1336,129207784038539),(1337,309521583664748077784295014425),(1338,1085496716705521803),(1340,9150593986729276547159),(1341,7084369466306188484638),(1342,118211393151114),(1344,129204093018158),(1345,71032730754029767500349595),(1346,103915594293390),(1347,96218677321870),(1348,15201252147002700595232),(1349,11585073225236054728730),(1351,1085481323139809415),(1352,4868318102953192130084776423186457),(1354,113810124955694),(1355,132504104607790),(1356,1040455769877454919),(1357,15705161775),(1358,4746653365566915461932288912212102),(1359,118761685377159),(1360,708172733762614003680923615263),(1363,932336942758183047),(1366,126456722620463),(1370,1040449725315760270),(1372,123158188507169),(1376,41210936123061253803760776063729524762),(1378,936862535503962271),(1380,131954281717937),(1387,932356186829086879),(1388,105563720712225),(1389,517249968773450285720801619279105248075823),(1390,9298240006266692165771),(1391,1058448728581857422),(1393,842273746773524594),(1394,842273747041992818),(1395,119310837670039),(1396,101716906573991),(1399,1017933926604423282),(1406,1017928977057505394),(1407,581894387828566615445524963443),(1408,127007620407462),(1409,932341891634372743),(1411,15975443353523779272733),(1412,1080977172817371250),(1413,29319698144468883111936022),(1414,134702725243050),(1417,1974336),(1418,1040449725517127830),(1419,12765709902292852490266),(1420,1013413832088191132),(1421,114363102093451),(1422,123158188458017),(1423,29319845736440270149648410),(1426,1035945575932190859),(1427,986376289995956359),(1431,932341891298746414),(1432,1085494518957400233),(1434,132506184826913),(1435,8670987639222433071242),(1436,842273747377578119),(1437,1085468127255666827),(1440,8523377664983972364403),(1441,1058472919582457970),(1444,114363102478471),(1445,8523233532199885135987),(1446,1117019166458962054),(1447,68613440138143526198296711),(1448,8265123215508995792923),(1450,27808651527870649867649046),(1451,1085494518957334663),(1452,10551929453568162258970),(1453,36574286124867380379582496),(1455,100617193595030),(1456,542278793642921171429886263318),(1457,127008760848519),(1458,55314887182995331629629578),(1460,8265006121920630620221),(1462,71032952232058840738758770),(1463,1040455772629491847),(1468,896319142465953906),(1469,9298276030116244635762),(1470,8707921672962785788108),(1474,87971601760395),(1476,128657491869786),(1477,1058442130840871051),(1478,1842040971433844776),(1480,9150666051479267647654),(1482,36574175444400737622622240),(1483,126457662898204),(1484,127000640020519),(1486,8523382168580378509426),(1488,9150666051477992497287),(1489,309519165923766794971811274812),(1490,940939013525403965817992208413),(1492,76171182131347190535807180),(1495,8670956116774760177821),(1496,100615582834826),(1497,1058466873409667279),(1498,1135036313881665675),(1502,7018337710537631101633530939990094),(1504,118211594018951),(1505,126457662865432),(1506,972895731106177177),(1507,1666456664415027250),(1509,8043753311868605218931),(1513,623994324019996184319509495980),(1514,76171477279255118197964914),(1519,1040449725516931207),(1520,37783211944481459865616416),(1521,4464548965583463874585),(1524,1058466873409265803),(1527,127008761258150),(1530,842273197286178931),(1531,29319845686869884500394006),(1532,581900130816564151433211117614),(1533,127005875298350),(1534,777500097263769101223275757627),(1535,1917158),(1538,9298140911124588765262),(1539,534854176828936409132123234440),(1540,139100906021032),(1541,121510733349021),(1543,1040450275608092807),(1545,1085494517078237230),(1547,127008760782986),(1548,37782916796570231252451357),(1549,8560329705972183711912),(1550,837770147146154099),(1551,8523233532200489115763),(1552,8043645193034236928064),(1553,1085496717980852429),(1554,136903762043084),(1555,11806479192865622130720),(1556,11806479192865622065184),(1557,10403045510),(1558,309514329630174497402702397472),(1559,842273747646120104),(1560,3579439765654531617179110517549393493321203744),(1562,130306826453197),(1563,986403230916870298),(1564,11843354666614263267366),(1565,1121511768487010418),(1566,9003029041347177382002),(1567,1044962122311327951),(1571,14352044313792586801162),(1573,1103511116020621519),(1575,1121530463204868153),(1577,986399382491603098),(1582,8265069192108837552161),(1583,36574286124867380446691360),(1584,120409073868934),(1588,1058460275534053515),(1589,1058460275534569670),(1592,932353985255563403),(1594,2150160748464657939917601346150427),(1595,1044962121035858055),(1601,1067469673812541582),(1605,27808651550416138681237526),(1609,106115557187752),(1610,1445719259778662482),(1611,824246703410585742),(1613,104576326562183576145059869),(1614,74962256311735308865028210),(1615,972895730905047175),(1617,11585253399457786454071),(1618,128656686366774),(1620,14020088505352482938909),(1622,968387729405624455),(1623,128658297323616),(1626,11806479223652350337056),(1627,1747432393037717551),(1628,37782289463144991374442527),(1630,71032915212461105579409543),(1631,1824007878944710662),(1633,1819489987075645487),(1634,1418687215110324256),(1635,102816485294234),(1636,29319808829438023770046493),(1638,1058449279075868826),(1639,126457663143994),(1642,932356186829086859),(1646,124807925784691),(1650,66498779238556251163148428),(1651,936862535235526815),(1653,29319845736440270149992480),(1654,869297544567799922),(1655,71032730812578762820239498),(1656,71032730812578761746538634),(1657,1121520564580032626),(1659,10551947455322220896270),(1660,4685796232327918672648607372460146),(1663,1085494517682487497),(1665,571996609764109550677930729494),(1669,9298023808193931911324),(1670,981902925864427635),(1674,8633913992245169840270),(1675,968387731083485319),(1677,1017933926738837618),(1678,6899902034917157068915),(1680,986402131404865678),(1682,6899902034917492613235),(1683,8523413684433464967302),(1685,65289853522526062886723734),(1687,1135039063399309484),(1688,1040455773166624934),(1692,111829918476942290041921591),(1694,8855446083207043825806),(1695,11437499272096421175334),(1700,127008760782983),(1706,69823804979453883109982376),(1708,963870386017198219),(1709,1040432681274564746),(1710,986405979695562867),(1711,1121528813870399654),(1712,1040445877024710791),(1715,129207784546474),(1716,113260301246479),(1718,70729023460508926341406892),(1720,12987070831177165439005),(1725,7600923336362504347663),(1726,986391134678106271),(1727,788217906391597191),(1728,788217906391621767),(1732,720663361822449710),(1733,8523368657782637453447),(1734,1058449279075737739),(1735,846779546095444138),(1740,824256600088977543),(1741,4543646026293627706599692049244219),(1742,72846303838287613058605191),(1743,69520872336584250657857686),(1745,109412682375302),(1746,1058472919313989746),(1747,1058473471284396146),(1748,102816753819818),(1750,842274846889312426),(1754,1139539913509134509),(1755,1139539913509036205),(1756,1414215499172503594),(1758,1135026963334570077),(1759,8523382168583667310797),(1760,8264857502583775559738),(1763,102815948431406),(1767,69823399115038421580767366),(1768,1135036313881665670),(1769,9150566931048664883227),(1770,968370137823658119),(1775,37781108803955435071840278),(1776,932333094467477639),(1777,720663361889689738),(1778,8080642274973436698738),(1781,7969961829223346978968),(1783,1040455770549117063),(1785,72844680538322124993282214),(1786,8892371076209278574706),(1789,129758144512139),(1795,65893393987035604224016527),(1797,1121523315976298665),(1799,129207314768006),(1804,1058466322915647630),(1807,9150296712870456139806),(1808,37783212025555599678210098),(1811,1040445877024710794),(1813,8892344068353730928655),(1814,128104447197230),(1815,1085481321395085451),(1816,4746653365566915461945481910894726),(1819,37783211921949165929889821),(1821,1049437680767713326),(1822,65894390138245978464043143),(1823,1058466322848104590),(1825,932333094467477642),(1826,128658297061440),(1827,100616656707630),(1828,96768432914478),(1833,1058472370967634059),(1835,824246703410593945),(1836,8707921672960638042284),(1837,1085481323139948679),(1838,1932094823784398922),(1839,936862533691826311),(1840,871585958027008451779867836448),(1841,9298240006267967209642),(1842,8671005660219421343883),(1843,7600851288121161269399),(1844,1085496714558021798),(1846,927828395059961990),(1849,1099007517198532722),(1853,65893947393870761792094364),(1855,1139534963089514610),(1856,990912328102273181),(1857,972895730904850567),(1858,1058466323049701515),(1859,6899906535768945041562),(1860,571996610354788219239751999603),(1863,103367622207080622914215958),(1864,101167351849095),(1865,76170997641370311213834382),(1866,842270998598623371),(1867,8043600154838469697559),(1869,13023964332520536506428),(1871,1040437628540108969),(1873,11437499272096421175318),(1874,9150449851754554531870),(1876,15705358383),(1877,7600923335263932358715),(1879,85772108308513),(1880,1581110),(1882,1916975),(1883,986406526230118514),(1884,9150449853955188408377),(1886,71032472544640484764606578),(1887,1499200),(1888,87971601793159),(1891,1135036313881682090),(1893,777516413555760094553181634604),(1895,136354878570616),(1898,136355549659256),(1900,96718677800160054364004384),(1901,7637740264422146023577),(1903,1058470171944280203),(1904,1058459725174530187),(1905,1040432681274515591),(1909,767611684168065468537604784168),(1910,5030631862748276222603560121262214),(1911,102266796662953),(1912,71031107332450595076563078),(1913,8338910223695510675570),(1916,8670987648569691291822),(1918,71032915280008501645238386),(1919,70730204160229230425260170),(1925,17833574498879822037737478),(1926,1085496716705767594),(1927,1017933376915914866),(1928,8671010159969147674758),(1930,11437733493362508881970),(1933,15385102504420222361626),(1936,14020088509750865256508),(1939,968374537145081902),(1943,129206173704365),(1944,126457663193152),(1945,1085491219147350155),(1948,101167352037399),(1949,9150404801458388541468),(1951,9298276025712023183453),(1953,932341891634348167),(1954,129205167022126),(1955,96768164479022),(1957,96768433111086),(1959,932341341543014539),(1960,9298086840439994327101),(1961,842268248410013742),(1962,284753715308100463677694885914),(1963,8670987616130876784779),(1965,123159127523375),(1966,10552357313124948500506),(1967,131957100593242),(1968,136345952133207),(1969,106394770402078992993280032),(1971,16108044494),(1973,85770296369245),(1974,106114953125934),(1975,15436726319),(1978,102816485367922),(1979,102815813910574),(1980,856729468851143229779579912251),(1981,131956831944768),(1982,128653061644312),(1983,131957100298294),(1985,1040432130646196270),(1986,136343804387383),(1987,932332544376094855),(1990,16107814959),(1992,136351656190009),(1994,1966127),(1996,1687599),(1999,215421213946507966182341214239),(2000,240186664156269352916145717279),(2001,981871590655615111),(2007,968374537346556018),(2008,968387730009702535),(2009,113643491624268673533354039),(2010,9150512902143969075257),(2011,65289853400915678606860438),(2012,1044962120432017454),(2013,111829881506892948957519927),(2014,9298212975316300472413),(2015,117651435413527),(2019,1884207),(2020,1008911880251703329),(2022,96723215973969593341706272),(2023,106390084357094681826557981),(2024,9150512885652569923662),(2025,9150422813660022513722),(2027,131955221282874),(2028,9298275991627162722397),(2029,9298086840441269624910),(2030,9298239962829606887517),(2031,126458468614234),(2032,9298122867041077305433),(2033,138554572242991),(2035,1044962122311065646),(2036,138553901154417),(2039,9298140883638609731611),(2040,9298140900131283918875),(2041,990912328974811250),(2042,16108011567),(2045,138554573111420),(2047,1058470170803527819),(2049,1966314),(2051,1581103),(2052,309521584070576445756839034909),(2053,1414228700761129019),(2056,1040455771018895529),(2057,72543814259588907627266190),(2058,9150296712868308394014),(2061,8855446079355061403737),(2063,1058460275534192779),(2064,1058460275534192774),(2065,37782326473739374294351901),(2066,87420772081710),(2067,9298276029017134923869),(2068,579425459663898571157869510815),(2069,932332544376094859),(2071,16108044335),(2073,1562782060006227994),(2075,932345738918355079),(2081,74962256293718160435380270),(2082,1040432681274703918),(2083,138554170458236),(2084,126458871267424),(2085,138553901826172),(2086,1884239),(2087,123155906789409),(2089,1917041),(2091,128658296766492),(2092,128658297274458),(2095,1085494515534741673),(2096,968361341596409902),(2100,8265123235304366096417),(2101,131956831895610),(2102,15348200029416728420384),(2107,9298167922280885215325),(2108,8080516178031825715357),(2110,132503030833198),(2111,128656686399546),(2113,1917007),(2114,788217906391621770),(2116,123155503390753),(2120,1040450275608043655),(2121,1058448728111824942),(2124,1044962121572802695),(2125,1040455773166362759),(2126,83566574952471),(2128,963857191877664907),(2129,129206643695786),(2135,65894390201300223350005895),(2136,16712024294),(2138,1860035030454681622),(2145,12765664862997775466522),(2146,132503030800430),(2147,828762947421552686),(2148,6936818046562150465651),(2150,96768433020974),(2151,26599578134303431016497166),(2152,7084369463005371957271),(2153,1414190210337841178),(2154,1058448727910498350),(2155,132503232192558),(2156,12765664863547799822362),(2159,1008911880117485601),(2161,9150512907648506642489),(2164,12987070831177367224352),(2168,1040445325121503367),(2171,7708093146764150929878369727389722),(2172,932338592495231022),(2174,284755528844462396549617623062),(2179,8855419042361449373723),(2182,12654984380961251581974),(2185,309519768837001462063827255318),(2187,1058470171138973835),(2191,1058466323519627468),(2192,26297162157928485549760526),(2194,131956429406289),(2196,113809051148334),(2197,986406525491798130),(2198,8671010164368804798598),(2199,916113412467674390415538610231),(2200,1044962120431624238),(2201,1589803657770450986),(2202,8670956116771471474823),(2203,788217906391654539),(2206,8670956121173276352647),(2207,19109802617489906722472713629464903711),(2208,131955221004312),(2209,777500097263769103972054827067),(2210,8633913987295756763182),(2216,1058448726903808046),(2217,1747449987975569480),(2220,8855256894083166822423),(2221,12987489698378708353056),(2224,986384536400289931),(2225,106113476558881),(2226,10604478497),(2227,106393220434204796455190560),(2228,131957100380224),(2229,1058448728715903022),(2232,1966159),(2233,94905288935630121780789279),(2237,8523364149784896331926),(2239,869290946021531787),(2240,8670960626971792859293),(2244,130573139157396080288268344),(2247,113811198697502),(2248,1917102),(2251,131956429406304),(2252,1687665),(2253,93695994163116321169399833),(2255,4868238865723254535751849076211744),(2256,9150639026031869763671),(2257,1040427732599824519),(2261,11806461178467179749408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1453380752269 0x14ec00241398062 0xedc1f58ff2829f 0x25c8c841c59b7e) (w 0xc4097813903eb 0xdec857851a8273 0x165c7aa8b7a8407 0x90c1d88a0b03c6)) (q (w 0xa4013879915ae 0x3ec0b190af1cbe 0x25240168079029e 0xb3c456818b20d6) (w 0x9e33e86870d06 0x37445c58cdd1dc1 0xb45d08085000a 0x4e416780270642))) (q (q (w 0x19f43438683025e 0x21940518b0a804f 0x58c1b184190f32 0x1b46388b1b0406) (w 0x20144fe85c51362 0x9c3ce87a103ea 0x4e409786830d0e 0x35fc4c040279d62)) (q (w 0x3246bf402d82be 0x1a1c013889e80db 0x7d65348f568273 0x26aa101c73d1189) (w 0xb43c74213801a 0x9b43c7402d9f1a 0x3b5211ecf8d043b 0x219c2b2912501ea)))) (q (q (q (w 0x140dc8d810052 0xb43c7823d22c2 0x84c33e8f8d055a 0x465c09c8683004e) (w 0xf246ae402d804e 0x127c80440f58242 0xb6343802c8273 0x1ea2109cd0d1c79)) (q (w 0x67c3c580fb1392 0x2e2c8bf89b10146 0x9943c78005170a 0x26ac1098fd71f1a) (w 0x34013802d0cfa 0x127c05782e28427 0x2be11d8c05204e 0x1e1c19b82ad1a71))) (q (q (w 0x1e6429480af0e6e 0x9c016867d0426 0x1da016c79d0d06 0xb203bc2651f76) (w 0x2f1c534402d8d0e 0xf2427084e7086a 0x9c7b340af800a 0xb6343802d0427)) (q (w 0x8ee5b18d4902c5 0x8f642c8c0505a9 0x7d411dc23b0009 0x4bc013889f07ae) (w 0x1a1c1098687005a 0x2b12013c2cf0f22 0x3be42cc8ba907da 0x13fc2ee402d8786))))) (q (q (q (q (w 0x7d64198837106a 0x19f401681dd0a91 0xb148cd41dd825e 0x7d2109c8730f72) (w 0x3ac45c41f59fa6 0x2e9444542418932 0x25743a086a10316 0x4b439c877d0e6e)) (q (w 0x171c3c5824122b6 0x84c4ae8c9a825b 0x1c948ad86e50e6e 0x1e4096879910ce) (w 0x7d46de85cb0f1e 0x1a64438412d8f16 0x7d409688971132 0x12ec084412d8f16))) (q (q (w 0x3f8452887b883eb 0x84e6de87d10942 0x1b42121c3570fa5 0x3a8c1528623038e) (w 0xbbc01e86650b52 0x1ee418b8ca90156 0x90c64d826510ea 0x1b94377878312ba)) (q (w 0x84c8ad87250e6e 0x9943cf81f50f32 0x171c3c780790f26 0x1e8c6de83f70b96) (w 0x161c0ee867d025a 0x9c097817f0306 0x152422d81ee80f3 0x4b643d867d005a)))) (q (q (q (w 0x172c3cc897d03e9 0x408c43f843911ca 0x19f44408a050d32 0x1f54132812d10d6) (w 0x5fc03c882d10f6 0x1e61fb8027025e 0x12096cac50f1d 0x1e480141c79d06)) (q (w 0x2be84880ae80f3 0x22f2061c2c50185 0x1f120eecfd10b92 0x3b544719009058a) (w 0x1a0c156878b03ba 0x5fc0c1867d0f26 0x1e4013812f224a 0x1ac3c740798f3a))) (q (q (w 0x184a035c5450b96 0x186c4e686a12016 0x35c429885a30e82 0x22f444b83171832) (w 0x20cc3e088991fba 0x1ae3c5854500d6 0x1e8c8ad88df00fd 0x44941b9802d10ce)) (q (w 0x5fc46a854500d6 0x9c006878d0306 0x1e74341867d00f2 0x1064662400d836e) (w 0x1f1442f8874804f 0x216c05580c280d7 0x3203cc7c51136 0x904433400d8d0e)))))) (q (q (q (q (q (w 0x34fc16f864680ff 0x4212061c2650c3a 0x58a097c78f22c2 0x7b43c7417f8052) (w 0x6e60dc878e8307 0x7ea0d5c1ab0f1d 0x8840fe41ed8442 0x7ce0f9878e83df)) (q (w 0x1e3a0fdc2390f1d 0x6b43c7407180e2 0x7f64fd878e835b 0x1e3a109c6f30f1d) (w 0x2a143c7423995ae 0x90e5c5878e8483 0x306a127ca870f1d 0x88454142578442))) (q (q (w 0x9b665e878e84d3 0x1e3a137c9c30f1d 0x88459b427f969e 0xa2668b878e850f) (w 0x1e3a147ca130f1d 0x88469342af9a3a 0xaee6c7878e856b 0x1e3a162ccf10f1d)) (q (w 0x290c3c742c99b32 0xb364e2878e8597 0x1e3a16bce2f0f1d 0x2a743c742d999ce) (w 0xb8e49a878e85bf 0x1e3a179ce950f1d 0x36b43c742f59d7a 0xc5e1a6878e85ff)))) (q (q (q (w 0x1e3a190c2211cb1 0x88477c432f9e9e 0xcfe66a878e866b 0x1e3a1a6c4750f1d) (w 0x26c43c7435195ba 0xd9e110866886a7 0x1e3a1b6cde50f1d 0xeac3c7436f937e)) (q (w 0xe2653a878e86ef 0x1e3a1c5cb3b0f1d 0x2ed43c743919dbe 0xe764e0878e8733) (w 0x1e3a138c2710f1d 0x88451c43a39c16 0xeae84d878e8753 0x1e3a1d7cd8b0f1d))) (q (q (w 0x33343c743bba132 0xf06441878e877f 0x1e3a1e7c4610f1d 0xa9c3c743d99292) (w 0xf8e6db878e854f 0x1e3a1f4d1170f1d 0x417c3c743eb9216 0xff6878878e87db)) (q (w 0x1e3a1ffc9370f1d 0x6fc3c7440189a6 0x100e56f878e837f 0x1e3a219cd6d0f1d) (w 0x88450344379be6 0x115e404878e88a7 0x1e3a22dcb030f1d 0x39c3c742118422))))) (q (q (q (q (w 0x1186788878e81cf 0x1e3a231ca410f1d 0x6a43c744678e1a 0x11b61108d548353) (w 0x33e223ac5910f1d 0x37bc3c744b18442 0x12ee814878e896f 0x1e3a266cb650f1d)) (q (w 0x44b43c744cf9d12 0x1376405878e89a7 0x1e3a270c9f70f1d 0x23a43c744f5a26e) (w 0x1416749878e8a03 0x1e3a286cb390f1d 0x3d0c3c7451196ae 0x146e6ea878e8a33))) (q (q (w 0x1e3a0f3c1e70f1d 0x37d43c7451f95fe 0x1496734878e8a43 0x1e3a294d13d0f1d) (w 0x156c3c745319dda 0x156e531878e8aab 0x1e3a2afd18f0f1d 0x2dbc3c7456da2f6)) (q (w 0x15c64a5878e8adf 0x1e3a0f4c1e90f1d 0x3b843c741eb83d6 0x14ee29d878e8afb) (w 0x1e3a2c1cd9d0f1d 0x5043c74589a346 0x1636692878e8283 0x1e3a2c7c58f0f1d)))) (q (q (q (w 0x373c3c745919a2a 0x3e607c878e8b2b 0x1e3a1aac22106a9 0x9643c7445588aa) (w 0xe7e1cf878e84b3 0x28da2d3c5bf0f1d 0x2c243c745a98442 0x99e11082668b5f)) (q (w 0x1e3a2dad0850f1d 0x3a7c3c74095812a 0x97e12f878e8b7f 0x11ea2e2cd7f0f1d) (w 0x8c3c7447b8442 0x173e76d878e8047 0xcca036c06d0f1d 0x88400843338442))) (q (q (w 0x8862d2878e8023 0x1e3a213c4270f1d 0x42c3c745a59cce 0x6d60da878e8217) (w 0x1e3a04bc0970f1d 0x53c3c7426b84d6 0x1766352878e829f 0x1e3a045c08b0f1d)) (q (w 0x41c3c7406580ca 0x10fe21f878e820f 0x1e3a2eec6010f1d 0x3343c745e3a2c2) (w 0x8fe11f878e819b 0x34e22f2c01b0f31 0x1bc73245eb947e 0x59c2da8eae80df))))))) (q (q (q (q (q (q (w 0x180627a80048bf3 0x1dd4324460d9b12 0x188e59380048c43 0xf2407a804d1685) (w 0x1e74028800c8c4b 0x15047dd8544801b 0xb3c00687908c53 0x2e64069400d8d12)) (q (w 0x2a5c7a5447788ee 0x18c62c480048c57 0x190e00680010f19 0x2992087c10f0329) (w 0x16842cc81e30b46 0x1d6c2f241958786 0xc443f585bd1446 0xac28c46458fee))) (q (q (w 0x196600687948c9b 0x23940a78de100c1 0x173a030c1671fea 0x3ec16645cf82fa) (w 0x3a8c11f86638146 0x12640e38798847f 0x1e8c1608b950b5a 0x190c14e853b0cb2)) (q (w 0x362484441c78f3a 0x71c332c167029e 0x3fd432c8643053a 0x19e40e3c89f0f4e) (w 0x19be39e84048cd3 0xf2a05aca590169 0x1f7c4f48a250cc6 0xa2400246638582)))) (q (q (q (w 0x1bec3378a048d23 0x1f7c4f487570516 0x45c71f466f8582 0x19a43d44693952a) (w 0x260443e864c8d2b 0x20ac71f8e1914da 0x161c00685490392 0x3720e4ca9507ee)) (q (w 0x1ec44158a730aa2 0x36c3e585cf0d26 0x72434887991052 0x196416081c7105e) (w 0x1a5414e86430a76 0x654790886c8393 0x1524132861d0186 0x173c2a981268187))) (q (q (w 0x10142938a0510da 0x1e6424f828b1f66 0x260c464873d0d22 0xc4437a86f90df6) (w 0x14ec34a81c91db2 0xb043348643053a 0x13ac87b41278cb2 0x164c7f987d701f6)) (q (w 0x2d20cac3c305ca 0x21b487488b9017e 0x6563cc8267032a 0x127c202852710d9) (w 0x1cf42ea80c3032a 0x1ba43c3877d1192 0x1bdc37c86fb1306 0x1e4c76c83110dea))))) (q (q (q (q (w 0x19a432181270f52 0x30e32c82c1038e 0x13f425580130121 0x444c69f803d1496) (w 0x9941e281330a2a 0x1ba44c182c1001a 0xc4476c86f50f0e 0x65628d8004824f)) (q (w 0x3f6c00280c922cd 0x6562238195022e 0x1486980fb0a35 0xf7425384ab0ea6) (w 0x30144a890e90cce 0x176c2c38195109a 0x21420cad04d0622 0x1c64046855107f6))) (q (q (w 0x13f427d83930d8a 0xb541748fb30a4e 0x49c0ca8799093e 0x1c7c3be88c90e7a) (w 0x1bdc37c86fb0dd2 0x14ec34a8ed90dea 0x1e4c16081c7053a 0x190c33486590186)) (q (w 0x16ea046c0c31ede 0x18ec37a845f0e3e 0x30e16091ab0516 0x38fc04581e31b71) (w 0x2343ce41278786 0x16d20cac051011b 0xa7433241c782ce 0x65443b85d5107e)))) (q (q (q (w 0x1e9c321800d011a 0x38640138126811b 0x49e0c2812e804f 0x19dc046c4c90119) (w 0x7268948004832b 0x16d2133c8a30fdd 0x71c58e42e582fa 0x2d640078f0a838f)) (q (w 0x522007ca2f028e 0x23b427884058bc2 0x3dec18885c70316 0x3c43d18fe9001a) (w 0x654472889f04ce 0x1aca22fc7930a92 0x13c42f086df0bbe 0x15462e3888b0622))) (q (q (w 0x28c3748ca30599 0xc4461391130dea 0x62c2a887a28aa7 0x3dec44f802d0b27) (w 0x343c9845f11ca 0x99a016c549032a 0x344728f7b02e6 0xa74030445f805a)) (q (w 0xb422f8659113e 0x1ef2016c08d0d02 0x2dc052879901fe 0x14a400240ff8146) (w 0x1c3c04d445f8062 0x1cdc15c8c290bc2 0x22bc23989910dea 0x29c07d81530d72)))))) (q (q (q (q (q (w 0x171c07f845f0f32 0x227c04687a30622 0x6547fd802d0f1a 0x106452a80b4814f) (w 0x2d6429680a30f32 0x1adc39c87c1006a 0x246c4c58a9100c6 0x62c2a884f1021a)) (q (w 0x1e347fd8311014e 0x1e4c32c88e5113e 0x21c2016c02d032a 0xb201ac5cb1972) (w 0xb604686811fea 0x2a543498f6b004d 0x227c7fd83110b26 0x34472906b1ef6))) (q (q (w 0x3fd4016829d032a 0x2ae2013c08d0d02 0x4bc58e402d801a 0x18413340a782ce) (w 0x23947bd889f02e6 0x1a04013829d001a 0x2d43e24027811a 0xd8c1d8841680c3)) (q (w 0x55c24384d100c6 0x1cdc35e871f12ba 0xafc1ba40ff8e82 0x20fc1a7883c825f) (w 0x24144b29172832b 0xec42d186a284cf 0x6521a7c5a10b36 0x5120cac7e5016e)))) (q (q (q (w 0x1f1439382bf0156 0x3fbc040406b80d6 0x1ac2e7815b0fbe 0x212444088750872) (w 0x1c8a040c265001a 0x173c3d990d10942 0xf5462341458f9a 0x1dec268852d050a)) (q (w 0x444397873d0dea 0xbbc12986ef0dd2 0x514188834f03c6 0x20c1fb858709e2) (w 0x20441b41118872 0x23433f80268103 0x51c1138c28804f 0x1a7c34e86f5145e))) (q (q (w 0x23637786ed0dd2 0x51615f80ab2225 0x89e1a089871175 0x836006820d1049) (w 0x1fd43f6849f0e85 0xd3e1e1841c850b 0x15f434887430fd9 0xdd6075837b0932)) (q (w 0x1ecc868804321f9 0xd5c61085cf0506 0x211c41f883d093e 0xf5654a83f7053a) (w 0x163a22fc6d510e5 0x173c00284739ab2 0x21aa250c423053a 0x179c0a4445f88be))))) (q (q (q (q (w 0x1f746e98087061e 0x10e4006850b10ca 0x1f72043c79908be 0x21c8cf8cc90b5a) (w 0x21e3cc845f0872 0x21fc3ea8b511075 0xa141ea84a1010e 0xd3c2a685870f32)) (q (w 0xa740138093041a 0x24c14e8375001a 0x1e32043c00d004e 0x83600680270126) (w 0x465a1bac55505c9 0x2e543d141dd83ba 0x418414181dd1daa 0xf2a1ead197053a))) (q (q (w 0x1e2c18781038206 0x26b419b83d51daa 0x21c3c9820d043a 0x3b521eac027001a) (w 0x1e644d6919703ee 0x21e1ea800d010e 0x1b60c0806d0c01 0xcdc76a8699070d)) (q (w 0x19ec3c9806d0f16 0x9c0ed820d043a 0x285c76c406d810e 0x1fac33d87f70bd6) (w 0x26ac3fa8799069e 0x9c04987e30fca 0x76e0368087001a 0x188a0fbc423031d)))) (q (q (q (w 0x6143da43d58302 0x3ec05180ab02be 0x3aac3e783cb144a 0x3b548b8845f8582) (w 0x1e6407a81f707aa 0x145433d838681eb 0x3a3a072ced501ca 0x17243e09159221a)) (q (w 0x3b5419b860d01ca 0xa740c084f5018a 0x154c33d866281cb 0x1f6a020c5530082) (w 0x117c2e489070206 0x3940208ed5066e 0x3cec041889a8083 0x3b5421c85cf0cf6))) (q (q (w 0x10452b82c110e6 0x1e4c132879501ea 0x21c006802703b6 0x10614e806d0f32) (w 0x1b63fa8a3f0c89 0x14c540851f0485 0x3161ec80c5010f 0x314072c051232d)) (q (w 0x9c0208167041a 0xab43bb914081eb 0x18341ea83370cf6 0x4502081ced509ea) (w 0x3143c5812702ea 0x1afc3c5412782ce 0x10e433d82ad070e 0x1e540818127066e)))))))) (q (q (q (q (q (q (q (w 0x83406280f50f26 0x17940b38027001a 0x19e43fb40418082 0x29ec28580c58a2a) (w 0x1f943f1829d0fea 0x3d600680270126 0x387c3c384eb015d 0x145437a8a230932)) (q (w 0x28fc0368ed90622 0x1fd453d86790fee 0x1fb413287e5053a 0x2be24f80c480db) (w 0x29ec057806d0f31 0x1fb43f2829d0fea 0x64c765406d9572 0x1a5c36686d31dd6))) (q (q (w 0x1f8c342806c815f 0x10400680270126 0x3166c4896a80db 0x20342f18a81027d) (w 0x12081c117000a 0x40c88980a30b1e 0x40e16081170a36 0x1ea476c82030df5)) (q (w 0x292a081d0610206 0x1e1c1f0803d0122 0x288c25780a90dd2 0x145488986f502a2) (w 0x3b6430e83110266 0x418408187bb1102 0x1aa054c2c104ca 0x14541ba80790d26)))) (q (q (q (w 0x1ae1608265093e 0x220476c8c310a29 0x19e4054879900d6 0x2ba035c2c104ca) (w 0x3a8c01e80130112 0x1bd44c186e91a7e 0x19e40ad91ab0796 0x15342c382c100d6)) (q (w 0x994020800d004e 0x4e32c806d0f26 0x1e9a035c8ab0679 0x13d40e340138026) (w 0x34009851702ce 0x4e020868500da 0x67c54c40419f2a 0x24ac23f86291f66))) (q (q (w 0x260c38f87871192 0x1cb2036c6f50df2 0x32dc36385430452 0x1b48d583450616) (w 0x9942a685870872 0xf0c6ae406d8582 0x88c4964079822e 0xc4437e86e70d42)) (q (w 0x2a62a083348113 0x1cdc37387870341 0x43a418983150e82 0x212441e861d17c2) (w 0x15342c3867903b2 0x33fc62940af84ca 0x1f34081c3c3022e 0x21243809009107a))))) (q (q (q (q (w 0x142c05787990cf2 0x161c41f85d713e2 0x211c41280410026 0x3401380930fca) (w 0x2bc3428040815f 0x10645d9882a815f 0x317c47184eb09e2 0xf9c33c88370c3a)) (q (w 0x20d475c882d104e 0x19e40204127801a 0x1fb407a87e68267 0x3d600680270126) (w 0x1ba4177822d1255 0x216c37a83111306 0x175c14e800d089e 0x126428a87a8827f))) (q (q (w 0x21d20bac2c101d6 0x2484337806d0206 0x292a036c7991102 0x444c044847d0ec6) (w 0x5d43cc806d0a2a 0x99401382c1027e 0x1b600985d701ea 0x30b487482252265)) (q (w 0x3ac0ec849910e6 0x40e18885d710b2 0x63c09fc07506cd 0x1ba401e811a82eb) (w 0x22437a80b10ec6 0xc441328c272226 0x32dc2d586de8163 0x1d2436387070d36)))) (q (q (q (w 0x2b6c296411b8e8e 0x1cf43bd8c290303 0x1d8c3b087870dfa 0xae408d854300ee) (w 0x126c24e80b1057a 0x5d4439902706ae 0x216444d81030f32 0x4cc07a806d10fe)) (q (w 0x161c14e812704ca 0x2bc02080270a9a 0x10434280130bae 0x1de2758a2280db) (w 0xa92057c0511059 0x20fa058c0b9034a 0x2a443540f580a2 0x2243b1912f0c06))) (q (q (w 0x14442788810c3a 0x175c13285e50582 0x4c057813301ea 0x21fa009c00d00da) (w 0x1a14036801300a2 0x98477840138082 0xf8c29881ad033a 0x1062a286790a6a)) (q (w 0x15141b981dd1a05 0x123405f82830146 0x34049878d010a 0x9c00986dd053a) (w 0x19e402083731daa 0x34049878d0cf6 0x4c14e80270a8a 0x1c8425886dc8083)))))) (q (q (q (q (q (w 0xd8c15a406d8a8a 0x22605180bb090a 0x10602086791f29 0x12054ccef1685) (w 0x12057c5450a22 0x15141cc80af0a6a 0x9c0098f95015f 0x9d431f41038082)) (q (w 0xdc2ba82570332 0x95a01bc0af0a8a 0x15a4309811b9dde 0x15145ad864b0c36) (w 0x5f47db4127893e 0x25bc13187350f9a 0x35841b882b48267 0x4cc0baca6106c2))) (q (q (w 0x49c15b82830112 0x1cec350871f1192 0x13c487487410e6e 0x212441e849f1846) (w 0x1514412883f13e2 0x2bc036807b0f32 0xdc00680930f1a 0x1cec46481268113)) (q (w 0x20dc415813109e2 0x2bc0368799105a 0x15a408d4127806e 0xa7403687991f66) (w 0x4c013854512de 0xd14114829e8237 0x46c3ba86fd0dce 0x2bc2a2896f04c6)))) (q (q (q (w 0xb0401380130082 0x4c661181748237 0x30f430d8b5b180a 0x1b43cc85450236) (w 0x10405785d7006e 0x4c049878d053a 0x46e160800d004e 0x1ba4177822d053d)) (q (w 0x25bc37a82631306 0x220409883111db2 0xb04093811b109e 0x2bc2a285d70112) (w 0x40c00680930f1a 0x10414e80270026 0x10646b090208113 0x6041a1411b92a2))) (q (q (w 0x49e37a87370ef6 0xbbc17881e5021d 0x2c64c186e90162 0x1cdc093849d21d1) (w 0x46c15e82b90162 0x4c4228896f04c6 0x226c18885d710b2 0x409c41a884710fe)) (q (w 0x40c01b808910e6 0x2bc03687990a8a 0x34049878d0082 0x22614e80270026) (w 0xd845f7866b02c9 0x1426f83bd1a92 0x2f5410c8be9050e 0x2240d88481006e))))) (q (q (q (q (w 0x1e3402080af00da 0x9c2a2800d0126 0x1922036c013053a 0x1b9c464829f0f4a) (w 0x2ba2044c7410e76 0x2c607b8293143a 0x34aa087c98d0545 0x15144b780851276)) (q (w 0x213c0988017163a 0x59c2a280510bae 0x34049878d015e 0x40c036801b00f6) (w 0x10414e80270026 0x1426f8ec0802f 0x2f5410c8be9050e 0x5c0d88481006e))) (q (q (w 0x59c00d8041015e 0x4c3c6854500da 0x9c14e800d0126 0x12fc07591968027) (w 0x4bc3dd8013004e 0x994006883f0c3e 0x19dc0094017905a 0x1061d58004806f)) (q (w 0xd8c17786eb090d 0x352413684350612 0x9ec00284790536 0x193c32b8361013a) (w 0x6e4002406d8af2 0x1954036407b8ac2 0x4c013829d00f6 0xbba036c26503c6)))) (q (q (q (w 0x258c41c807b8622 0x51c3d186e10b92 0x1b46058bef033e 0x3405b8ddf0f16) (w 0x3f5c132838703c6 0x9c009867f01e2 0x1cf44dc406d806e 0x1e2c17784ff0dde)) (q (w 0x26b2049c00d02b6 0x24c1729141028a 0x78c006806d1356 0xe1c8cb80410f32) (w 0x19fc0788fd704ca 0x1b601b80270026 0x29c62e85c90131 0xe8c0ce919700da))) (q (q (w 0x170c19085991bf6 0x3433f80f11cc6 0x1b601380370026 0xe453482690081) (w 0x1b421e83bd13b2 0x12020c037004e 0x5bc8a0806da122 0x3f5c10e89ab135a)) (q (w 0x170c006825f070e 0x4c61280ed006e 0x4c0768f8d004e 0x7b42cf4093804e) (w 0x1204cc0310786 0x9c12f83c30bb2 0x41419e80a0813b 0x2341138a8b057a))))))) (q (q (q (q (q (q (w 0xc44132858702e6 0x25a42f087a2811b 0xb943c5912509fe 0x26ac05381452282) (w 0x3f5c4d68311011a 0x97c04e9197070e 0x9c01b854d001a 0x2647c6408d8f32)) (q (w 0x24c04ec08d0133 0x4c33f80370b86 0x24c1de841c8127 0x12fc0364103804e) (w 0x26b44d5816f2282 0x3410e83871fae 0x27401b80270026 0x1dc2036c25f0206))) (q (q (w 0x3f5c4d682650622 0x10d427380fb070e 0x282461a83f11b7e 0x9c006806d1142) (w 0xef40208541006e 0x1b604c80418126 0x22845048dbf1f19 0xdc013804100da)) (q (w 0x106009867f0126 0x179c3858b8d0685 0x14b424e849b0842 0x2e278800b06ae) (w 0x257437e873700a2 0x13c421c84d10e62 0x20cc41688371056 0x15342c3800d104a)))) (q (q (q (w 0x2122036c037004e 0x3fc47aa4093832a 0x1faa04cc7f710ea 0x3a005c7f30016) (w 0x3e5ac9107049a 0xaf4007800b0fd9 0x1a7437a8c271852 0x1bb4374869f0e7a)) (q (w 0x26418882ef0dde 0x15342c3800d0126 0x1b41328037004e 0x44441e400b8f32) (w 0x179c401400f907e 0x1ba439e86f51852 0x3c18882ef0dde 0x9f400580810f46))) (q (q (w 0x398c1d181e3033a 0x9c01b8013001a 0xa743cc806d04ca 0x21d2005c04107ee) (w 0x282007c7f7227e 0x181c04d843b0bc2 0x1c9c3a087630d1a 0x89c32082b9057a)) (q (w 0x1e6443887eb10ba 0x2661888265053a 0x18a43f985e10951 0x161c04c826709e2) (w 0x150413287990a9a 0x99c435409d8622 0x24c007809d0fda 0x150413287990b0e))))) (q (q (q (q (w 0x2cbc1278260813b 0x2c2cb809d152a 0x1b40138037001a 0x1041fb87990762) (w 0x13444b082ee8017 0x4343f285bd0622 0x28621c82651eaa 0x8143b085bd1cb9)) (q (w 0x78c2cd85410c52 0x41a403984390142 0x9b2039c2650b0e 0x2a540b180050052) (w 0x1b4005816700e6 0x10401b800d0762 0x1e6423a802707ee 0x2a54809812c8017))) (q (q (w 0x1f94350807a80db 0x10e431482050ec6 0x1b4007809d20d2 0x15040f1879304ca) (w 0x1e6400585990b3e 0x4c2c3800d01da 0xdc2e18041004e 0x434202400b87ee)) (q (w 0x26ac1d082ed0f46 0xcdc8cb8387135a 0x1b601b8fd7001a 0x28c05f89892281) (w 0xb8c1b7819f048a 0x303c00287090486 0x1e2a039cb7d184a 0x514041914106ea)))) (q (q (q (w 0x99403987990872 0x1b41c389ad066e 0x9c009800d1fae 0x2c01b85c30082) (w 0x1a2005c00b01ca 0x126425f80630832 0x3ac0fa8973002e 0x5e0098027053a)) (q (w 0x21ac04c868d0d61 0x1a63cc887110ea 0x9f403482670f51 0x27404983a3033a) (w 0x343c680170f32 0x4c013854d0b0e 0x1e4c13283b907ee 0x1b601b80410016))) (q (q (w 0x56c50282530541 0x132c07385cf01f6 0x75c31e865b0932 0x3d1c12282611592) (w 0x16640f185570aba 0x4b411c800d2146 0xd7c54a8c8303ea 0x2a540fa87990772)) (q (w 0xdc009879300da 0x2e013800b0082 0x2ae458e85cf0a2d 0x1aca005c00d0016) (w 0x4494296895100d6 0xcdc8cb83870742 0x161c0068fd70f2a 0x344d6406b806e)))))) (q (q (q (q (q (w 0x2c072806a80db 0x4c33f8f950082 0x1061a780268017 0x2a5420480170f19) (w 0xdec0fa80ed18d6 0x1e4c0208013004e 0x2d5424e9152802f 0x4343af80b70d8e)) (q (w 0x3c3fb84390a86 0x1a2007c26510ea 0x99413382270572 0x1e34034c3110f32) (w 0x19643cc854d001e 0x5c1fb87930b0e 0x3e01380370082 0x3c44080690fd9))) (q (q (w 0xdc013854d0b0e 0x5c3c986590082 0x260c12d82cc801f 0x30a40a486f501f6) (w 0x255c1888245033e 0x3c54a8081165e 0x1e4c13280170f32 0xdc0c180410cb2)) (q (w 0x172c422400f8016 0x3e540074017801a 0x313a007c0130cfe 0x169430d91130ab2) (w 0x168c0608e210146 0x97c2a08f2f0b72 0x424400283910792 0x26ac0b79141097e)))) (q (q (q (w 0xc441328183043a 0x1e4c1c38f8d135a 0x4c01b800b001e 0x199a020c00d004e) (w 0x1e1404d852d0bbe 0x190434687270e82 0xc4411382b9016e 0x944103406984ca)) (q (w 0xae415e806910aa 0xc441328587044e 0x168c8928c1880d3 0x26ac1ba808d0f16) (w 0x514100914100d2 0x465c1c380410f32 0x3c2a68793135a 0x3401380370016))) (q (q (w 0x1aa020c00f1f1a 0x19fc00780411f2a 0x4fc002400f8026 0x3c1a78031005a) (w 0x1a60368041804e 0x3e340b980a71355 0x3c0068069232e 0x106009867f0082)) (q (w 0x1f5401685890c01 0x220443584390106 0x60c3c9826500a2 0x59c0058037004e) (w 0x2e020800f0bca 0x4c005867f1f29 0x12005c0130d02 0x1514033400f87d2))))) (q (q (q (q (w 0x9c0058017006f 0x5c01a8fe2802f 0x19dc0788793006e 0x2c3c680130a8a) (w 0xd6401c4017804e 0x1201ac3bd1ace 0xc4401a83610422 0x15142408391070e)) (q (w 0x24c400b8fd7135a 0x2c00986770f1a 0xd6006829d004e 0xcdc1c388b1117d) (w 0x344d68035008a 0x3f5c49880130cee 0x9c005878d002e 0xda00bc0171f1a))) (q (q (w 0xd600580271f2a 0x78c122836502c9 0x40942c484b716c6 0x1e541c38311000a) (w 0x19dc00683990f26 0x2c01380130a8a 0xd47c68035002e 0xd62e18320802f)) (q (w 0x9d4224819b06be 0x3c401b80851e1e 0x5a01bc5450cee 0xe6411d4041805a) (w 0x4c2a286770082 0x5c0b3800b004e 0xe2022c0130d02 0xd201cc3c90242)))) (q (q (q (w 0xd842bc847b032e 0x120401c8287077a 0x2f4a01ac5450cee 0x112413a835f0336) (w 0xe62a280851e1e 0xe401a86810081 0x5c00d8037008a 0xa7401380130cee)) (q (w 0x2e009867f0016 0x4e0068001147d 0x414a00bc5cf08e5 0xb32013c7a30016) (w 0x184441540359302 0x28c2d88590806f 0x2c247816302c2 0x1644166403982ce))) (q (q (w 0xc41354041952a 0x1462b8856c808b 0x67c72482451311 0x19e005914503fe) (w 0x8fa034c30d0e95 0x2a5416082651306 0xc3c81990d880d7 0x1f7411988731ba6)) (q (w 0x1162a585cf008a 0x1ec4055810f0985 0x19e4013406d905a 0x1ee0058bfe80e7) (w 0x1ea2040c67f0c85 0x3e1401c408380e6 0x21634287ec8073 0x10a046cb8d0e9d))))))))) (q (q (q (q (q (q (q (q (w 0xba416a87c50156 0x1ac3cc85cf0e6e 0x1443318a950582 0x22042b5889b0fee) (w 0x61c2b040438a96 0x232469f819f0f4e 0x309c37a86f91306 0x1ae005854b00f6)) (q (w 0x3a9416080510a39 0x403d829d00d6 0x146005854b001a 0x5441f084a30121) (w 0x187437885151496 0x1df4545803d0f4e 0x1bdc05c86e90f0e 0x99461391130dea))) (q (q (w 0x11428e403d8622 0xf475282c114ae 0xa7402180510f32 0x403d800b00e6) (w 0x1e4c1328659001a 0x291c2858514807b 0x2a6c50088931122 0x19643c9803d0ba2)) (q (w 0x1ec039800b001a 0x1b8407d8f1a807b 0x2ae401c848f02c2 0x1e4c07a80830622) (w 0x2c01e81671d6a 0x70c01b4039801a 0xb64263896b048a 0xdec07582890b2a)))) (q (q (q (w 0x1cc41b807b053a 0xde005907f0b9e 0xe3c37a8cb50e95 0x1b452689891306) (w 0x19c0cf820101a6 0x1e6400b80ab228a 0x1f2c2e787b1006e 0x1f8c1f38a9501b6)) (q (w 0x20dc41a8eb9105a 0x176c005829d20fe 0x9c03d854d00e6 0x196401c800d0002) (w 0x1f140c48956802f 0x35402a80a3048a 0x15b41448595156a 0x1201bca950d22))) (q (q (w 0x281401ec03101f2 0x341ba815b0516 0x15ac440807b004e 0x1a2021c00b00e6) (w 0xba48d582c7072a 0x1ab439e86f501be 0x29344c486e51306 0x11605582c101a6)) (q (w 0x67c0208d592289 0x1e6402187c5008a 0x1fdc2858a95006e 0xa74440856b1136) (w 0x153400580730bb6 0x34000802700f6 0x105201bc0170cb2 0xe4c06183630596))))) (q (q (q (q (w 0x14ac3cc841907b6 0x1fac32580d90a5e 0x149c4c188c90e7a 0x142c37a86f90df6) (w 0x1fd43f689e7184e 0x1ec005829d1d4a 0xc4401c800d0002 0x10e32c8017006e)) (q (w 0x10642fb8a6f083d 0xb6424c82450506 0xa242ca80d50146 0x2a542b6837b01d6) (w 0xfe41da4045853a 0x1354268803f0b16 0x2f1436284350e26 0x126425384ab07ba))) (q (q (w 0x13c487489510cce 0xc4405f8b9d1712 0x12b47be8fd0807f 0x13ac8a140518a3a) (w 0x18ec2958b890c36 0x1cf401f80510a4e 0x1bec374895d0efa 0xb0476c86f50dee)) (q (w 0xc440228a5b0a3a 0x3e447b08254807f 0x1ee2022c29d0b9e 0x121426180a3006a) (w 0x106416c8d6106c6 0x1bec38f873d0a5e 0x219c61385270dea 0xfc3cc80450506)))) (q (q (q (w 0xe432c8017006e 0x34005802700f6 0x21aa01ac043053a 0x173c3ea82f9007a) (w 0x11dc325403d90f2 0x232401e88670f76 0x1ba438f895d0efa 0x1bd437b86f91306)) (q (w 0xd44d0887f184e 0xdc021803f0f32 0x1ec01c8659002e 0xa74006800b004e) (w 0xfec37f8014806b 0x10d41c9847f0d8a 0x1cf48c48bfd05d2 0x13f45c4861b0dd2))) (q (q (w 0x1bf4275865f09f6 0x149c31d86f50df6 0x46841608ed90516 0x1e6401a8a5b0a3a) (w 0xdc1888043007e 0x9c0068659002e 0x1ec01c854d0016 0x10640188e26802b)) (q (w 0x1cf4293852f10de 0x224452386fb0a16 0x210c418889304f2 0x174454d8a010f1a) (w 0x1cc005829d002a 0x5603d800d0002 0x16440dc815d0009 0x3ad455c848f02c2)))))) (q (q (q (q (q (w 0x1ec005801502ce 0x2e0138685001a 0x2a00ac1b918ed 0x1e44005c0270cfe) (w 0x15fc26690f8802f 0xe9a013c0030cda 0x2a5400b803588ae 0x3dfa01bc8d50c86)) (q (w 0x2c01b854b07ea 0x11643c8403791aa 0xbbc297882c8073 0x1bd437d86e90e7a) (w 0x52c13183090686 0x282c04a809f118e 0x10640c88d3d1592 0x19cc1ec824510ce))) (q (q (w 0x32c05e81e3008e 0x45142c884271e8e 0x2fec75f83a71f06 0xe43218a95002e) (w 0x2c00688d5006e 0xd440bd8004806f 0xde00b80370cee 0x400a01cc1eb0865)) (q (w 0xd6c0844037806e 0x115c0b1403d81da 0x10e55c803f891e 0xdc3c88167001a) (w 0x2c941a940458016 0x6e00d8167012e 0xdc00680451572 0x10e0b38042808b)))) (q (q (q (w 0x11e247859107b1 0x1145fd8043005a 0x3401b81670f22 0x190c340802d8016) (w 0x45140188220806f 0x1167188a148087 0xdc01aca950069 0xf6202ac01711aa)) (q (w 0x45142c886730a7a 0x15401b8a9512ae 0x2354016801717f6 0x32ba01bc081005b) (w 0x20da02ac3f302ee 0x20d4416882b0856 0x22046cd886a80cf 0x21c002406990fe))) (q (q (w 0x5c01b8457059a 0x5c01b8457004e 0xdc3428054806f 0xb433f8017005a) (w 0x1fd421f8084806f 0xb401b800d0002 0x41f401c4055802e 0xe6016838b033a)) (q (w 0x156016867f00a9 0x115c1c480270009 0x58c2c78190804f 0x3bcc54a80cb1f5e) (w 0x1a140c780050072 0x3401383f30a8e 0x5c01b8055005a 0x17645d880d0806f))))) (q (q (q (q (w 0x76401883c30216 0x15600b8037005a 0xc4451186850b79 0x3b8c230406b8fee) (w 0x15403582b7202a 0x475f87e30026 0xdc0168679001a 0xdc00b8035002e)) (q (w 0x34000855e8027 0x5c5fd8013228a 0x17dc1094035806e 0x34c45f7803501c6) (w 0xb4009854b1fce 0x19fc00b803717f6 0x9c3c64013805a 0xe9c16890a0804f))) (q (q (w 0x148400280710072 0x9c083806507e6 0xb4009800d0002 0x1bd201ac037002e) (w 0xd8c4338345216a 0x3ccc05180bd048a 0x1047a38043228a 0x1e6401a8a9512ae)) (q (w 0x4013810700ca 0xadc5fd8ebf001a 0xb401b80130a42 0x4e016867f002e) (w 0x1a1412e80330fd9 0xd60b3803f0fea 0xb401a801b0f19 0x400580130f22)))) (q (q (q (w 0x11c321401b801a 0x400d802717f6 0x1e440b3802d001a 0xb433f800b0026) (w 0x222401982948003 0x6e7e380008027 0x2d02013cf950001 0x153c3cc802d8196)) (q (w 0x3442481cb107a 0x190c33c858707ee 0x63a01ac01b0a16 0xde321801b183e) (w 0xdc321802d0035 0x21d43ff8356805b 0x19e42c3854d07ee 0x142c0168799006e))) (q (q (w 0xe601380170036 0x1f4c0be89a31ab5 0x1454380840b056e 0x1e6401c83112012) (w 0x190c33c802d00ce 0x142c1fb80370b0e 0x9c00b80350036 0x5f44bc8c96806b)) (q (w 0xe42c087ba8073 0x1a444083110c3a 0x307c0068035107e 0x19e401680670f32) (w 0xdc2c3801b0c86 0xd61fb8017004e 0x148a01cc96b0ff9 0xe47bc8dd30e5e))))))) (q (q (q (q (q (q (w 0xc441ab807f017a 0x21fc44d8f3f0872 0x19c01a8873108e 0x307c01b802d0f32) (w 0x161c2a683f7001a 0x5c01386430cf2 0xccc095402d8036 0x5c016801b0002)) (q (w 0x42e887a1004e 0x6e34280268003 0x5c428b40018002 0x1e4400d8167206e) (w 0x3432180010016 0x433f80268003 0x1d40648cac8003 0x32c4c0855a8037))) (q (q (w 0x32c60e8bfb13ca 0x332013c0010bba 0x123c1d3402da04a 0x3adc5ef8980806b) (w 0x6d201bc0cb088e 0x171201cc0c7204a 0xfe27a8005018e 0x4662020c0010fb1)) (q (w 0x204021c7a30002 0x15633c8042808f 0x19679883c52091 0x41248258139172d) (w 0x28643cc8ccf1d9e 0x5c05e8001004e 0x5f406287fc80cf 0x1a4502806480d3)))) (q (q (q (w 0x5c000800d00ce 0xc4430e858080cb 0x333c767904b1786 0x9c000800d1e62) (w 0x11c02a8065002e 0x1540008f6e80ab 0x307c121800480ab 0x133a032cbfb008e)) (q (w 0x5c032854b004e 0x9e02a80470002 0x9c02ac0011f31 0x1963428042804f) (w 0x9e0218685004d 0x11c005803f0f21 0x3428b403f82ce 0x1201fc03f00cf))) (q (q (w 0x10400587911696 0x2c7405e87fd0226 0x9c3c88047001a 0x9a005c0650016) (w 0x19fc032800b00ce 0xe4019400b8086 0x9e7b78ecf2092 0x211c41f8fcf1091)) (q (w 0x2c01380168067 0x12013c001008e 0x32c005858f005a 0x1a14013402d808e) (w 0x2d8452d40278086 0xd4051848f084e 0x1e640008bfb0586 0x1ff443380430cf2))))) (q (q (q (q (w 0x9c00b8037022e 0x3d6a01cc0470016 0xf240b280a316c2 0xd841bc80050c4a) (w 0x42a2843d15de 0x1ff443380430f32 0x9c00b8037022e 0x2a6c01c80470016)) (q (w 0x178a01cc0390002 0x31c05e80050322 0x106023800d006a 0x196000800d13e1) (w 0x19e53483c914a5 0x175c39e8f63109d 0x356c15b83410df6 0x42a2843d00ce))) (q (q (w 0x104032800d02b6 0x19e401b87990072 0x5c02180270016 0x1040008a9b008e) (w 0x3600b80270072 0x296c2b5852720fd 0xadc05e88671712 0xb475f82c3006a)) (q (w 0x10c33c80010a42 0x340058027008e 0x14cc427402d802e 0x42eb88590f6a) (w 0x151454d40378cb2 0x325c08980051a92 0xb401b87fd02fa 0x3402186790002)))) (q (q (q (w 0x5c0058027008e 0x2f40288526805b 0x2e2452d856b20fe 0x3afc1618035056e) (w 0x2c33c80010a42 0x11c00b8043004e 0x3bcc0ce4035801a 0x29c46fd89290b66)) (q (w 0x10c2a28efd1662 0xde023800b1ab6 0xadc39f822f0f31 0x216442d884f006e) (w 0x19642eb8a9b104e 0x4006802d006a 0x10c013800b0cf2 0x60218685002e))) (q (q (w 0x1a140008055007d 0x6021867f0086 0x19f43ca400b85d6 0xf0c0e4808a801b) (w 0x5e40008f4509ba 0xfdc1e185ff0a92 0x9e44f80178002 0x2016cbf50001)) (q (w 0xc7c00040359eea 0xe61938000806f 0x201fc3250001 0x3d14000404183f2) (w 0x11e09280008087 0x2028c11d0001 0x47c00040558246 0x19e17e800080cb)))))) (q (q (q (q (q (w 0x2034c1190001 0xc8c000406b822a 0x1ce180800080db 0x203dc3050001) (w 0xcb400040818606 0x21618380008107 0x2043c2730001 0x7cc00040919b8e)) (q (w 0x25e17b80008127 0x204cc3290001 0x26ec000409b85f6 0x27e0fe8000813b) (w 0x2050cafd0001 0x2b8c00040a79366 0x2e658680008157 0x205ec26f0001))) (q (q (w 0x324c00040c184fe 0x31667980008187 0x3702066c2af0001 0xaec00040d18016) (w 0x366162800081a7 0x206fd0d50001 0x36a400040e39ea6 0x39e617800081cb)) (q (w 0x2076ce870001 0x39ec00040f59d0a 0x41648680008207 0x2083cc3b0001) (w 0xbcc00041099ca6 0x43617a80008217 0x2087ce7f0001 0xc5c000411185fe)))) (q (q (q (w 0x45663080008227 0x23a08bcc090001 0x256c000400b8016 0x4661ce8000811f) (w 0x208dc9a90001 0x9c4000411d827a 0x4861d48000823f 0x2091ce810001)) (q (w 0x2b9400041259ffe 0x4b686480008257 0x2097ca110001 0xefc000413197f2) (w 0x4e68b580008267 0x209ec3c10001 0x2ebc000413fa0f2 0x51e1538000828b))) (q (q (w 0x20a4d0930001 0x112c000414b8ace 0x5761f5800082b7 0x20b7ca5f0001) (w 0x5e400041719b1a 0x5d61ff800082e7 0x20bccdb50001 0x6fc000417d8802)) (q (w 0x60e20180008303 0x20c3c4110001 0x10dc000405780ae 0x64e83b80008313) (w 0x20cac88d0001 0x74400041a196f2 0x6d67038000834b 0x20dfc4670001))))) (q (q (q (q (w 0x292400041a98352 0x71e67680008387 0x20d7c1af0001 0x138400041c989ba) (w 0x74628080008397 0x20ebc5050001 0x143400041db843e 0x78e1f7800083bb)) (q (w 0x209dc13b0001 0x79c00041e5a2a2 0x7ae663800083cf 0x20f6cd7d0001) (w 0x7a400041f39eee 0x7d646c800083d3 0x20a0c1410001 0x269400041f78b1a))) (q (q (w 0x5660ac800083f3 0x20fed1810001 0x3a4000414d829a 0x7fe1cf800081d3) (w 0x2100c46f0001 0x7040004203936e 0x81629b80008383 0x2103c5a70001)) (q (w 0x7c4000420d9542 0x8464c9800083e3 0x2109c5af0001 0x93c0ce400189da) (w 0x7ac10ec0e30433 0x8861d8808a843f 0x15ca013c02713f9 0x1e32111c13b2252)))) (q (q (q (w 0x391c0c3422582aa 0x3a6c823422985b6 0x1064275852d0eca 0xdf4220841509ca) (w 0x8be862845a845b 0x411c72284ff0835 0x67401f878b0eca 0x8b43cc8687045e)) (q (w 0x34841db83610cf2 0x7a40f99129151e 0x2041848043004e 0x8ce021879d0b3a) (w 0x187427f82c11c6d 0x1d9482390571c8a 0x1e740138687034e 0x8e602880270cf2))) (q (q (w 0xd82119c2330086 0x44a45308a8f0ef2 0x1114002859d0477 0x346c04980270c32) (w 0x8ce02185470466 0x67422286350c2d 0x8ee68d822f0476 0x8b42728c0b1265)) (q (w 0x34841db83610882 0x18741d68620845b 0x1d9482382c1093e 0x8b43cc87f1034e) (w 0x2a3c33c86870f2a 0x19c0f991290086 0x32bc2ce80270466 0x8bc2ce41a78086)))))))) (q (q (q (q (q (q (w 0x25c0d38005023e 0x10c049823300ce 0x17bc86641a7804e 0x9c2a48147005a) (w 0x2d643f2422d834e 0x1bf435e83431022 0x2684000883e8467 0x1d047b188190fda)) (q (w 0x1408687990466 0x91454b90c5022e 0xc2407d80510302 0x436039808502ea) (w 0x3d2c0d581090009 0x43401a90d7033a 0x69c01381e9045a 0x43616084888213))) (q (q (w 0x4240d382390059 0x167411d80048303 0x8b62a381e902ea 0x6ac00281c90b39) (w 0xd486b819d1e96 0x69c0848181045a 0x9c59a802703d2 0x42433f80268213)) (q (w 0x6242a484548213 0x60602181390256 0x140f2866d0555 0x1cc08b833901ca) (w 0x11c866907d01ce 0x10c1a6813f0302 0x88c5a640e7859e 0x424013867f027f)))) (q (q (q (w 0x604073859c8303 0x2852013c109004e 0x44a428c80e78056 0x14894821c8213) (w 0xf7c0f9418183d6 0x2b2409741a79152 0x70665681c08357 0x14231912901cd)) (q (w 0x7a653480d881cf 0x10c0f280e501dd 0x7a406680d8843b 0x4a40f2808e845b) (w 0x120c0d181c08473 0x125401580de8347 0x18c102402b953e 0x54e0a9815701f6))) (q (q (w 0x198432384fd02d5 0xc6c18c877d1192 0x52c0a886f70df2 0x21d441e861d0582) (w 0x8120b5c81710da 0x10d407d8493081a 0x7061d884d109ae 0x105211dc0430059)) (q (w 0x4334031837d0be2 0x8ec07d8155000a 0x437a8799115e 0x10c42482c10296) (w 0x54c05181c0847f 0x1dec3cc86bd12ba 0x198424c849f0f0a 0x70630e84f10c72))))) (q (q (q (q (w 0x5ac0e0823f1045 0x166c2d085a30d0e 0x1e9c33c81c90a92 0x2d474b416b8086) (w 0x1e6445781530146 0xb040a580010dea 0x3c3440b8687107a 0x29403041c18086)) (q (w 0x1bd445781530146 0x18642482c10296 0x68e0d181e50009 0x60407d87a700c2) (w 0x2122030c0430392 0x22bc39b90e907a6 0x1843cc849f041a 0x3ec33c8f0d0d0e))) (q (q (w 0x5ac0e081c90302 0x9c46a80430f4e 0x60407d81a280c3 0x8820d1c0430392) (w 0x25740aa8b1700c6 0xb543a087370d7a 0x208c27881a30f32 0x60407d81c100c2)) (q (w 0x235433c81c902d6 0x1e3402187a7004e 0x1da2030c8d50cfe 0x2324330864709ee) (w 0x1be418d83190efa 0x20fc0a581510dee 0x18742d186871342 0x220443b85490b36)))) (q (q (q (w 0x10c3d3886b0cf2 0x29405a87ba82a3 0x1e6445781530146 0x20fc0a580010dea) (w 0x3c340a886871342 0x1fb433f88190086 0x2cd401388d500c2 0x1524116400191aa)) (q (w 0x2d61cc80d880c3 0x183c00283770271 0x28c24c91670056 0x22bc39e815321d2) (w 0xb040a586f50df6 0x19e405a84f11e62 0x8f2015cfdf0f4e 0x8344578737209a))) (q (q (w 0x412c030802b0f32 0x174c409402b8cf2 0x278c343802b1036 0x412401388d50002) (w 0x2ae446a80010cfe 0x1fa000c8d50d0e 0x2852015c7bf0b9a 0x7ca05ac23514fa)) (q (w 0x3c5205ac0b50212 0x1bd413184631306 0x476160811d00e6 0x288c09a8309016a) (w 0x13c472282c116b6 0x416482386870c3a 0x235c46a81c90eca 0x4d40d3802a816b)))))) (q (q (q (q (w 0xae3b2849f095a 0xc2412281090235 0x415c37e91ab068a 0x416487480db0e82) (w 0xac07341358582 0x411c3438e45026a 0x446a80270eca 0x19fc3c888d70392)) (q (w 0x235459a879d11aa 0x5da000c0010b3a 0x88c007402b8446 0x812007c5490002) (w 0x3c06c81e914e2 0x12007c0270a92 0x45c34580d986ee 0x6a408282011f46))) (q (q (w 0x9c021800f0256 0x2007c001059e 0x3e007859d027e 0x4d633b867f03a1) (w 0x3c33f854913fa 0x6741698186827f 0x546114809103f6 0x3a604880e903e5)) (q (w 0xd0c0a9c0630495 0x1c543f5883d02aa 0x1d0439c86fd0d7a 0x3ec1848a050862) (w 0x41410087a90f16 0xb3c02186770272 0x19fc3d1808702e6 0x28141d9906c82d7)))) (q (q (q (w 0x41410080fb0612 0x28421a80e90256 0x9c0b585470c5a 0x1e8c0b983f7010e) (w 0x4007813f0cfe 0xd0c0a98cf682d7 0xc2438a86f70d6e 0x8043d4878b01f6)) (q (w 0x10c33b8139020a 0x54e33f87a3010e 0x81c09581931745 0x3c9c21a8091000a) (w 0x78c050819d0f52 0x151c43c80c50c5a 0x1fb4435883f02a6 0x8a4167802702d6))) (q (q (w 0x19fc3d18173010e 0x9e000800f027e 0x2454164808f03fd 0x4fc04380271f92) (w 0x4167800f0452 0x3e02a823a8003 0x127c16a82b10e75 0x27f434387950eca)) (w 0x1243c884e509d6 0x1543cc82cd0146 0x167400081f5001e 0x9e3ce8001001e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126458870874158),(4,1062181873515685699593299025945),(5,4206091864025759563782),(6,2072640),(7,8670956103028112777262),(8,1080983764987543599),(9,9150670554526253105254),(10,1044962121035604014),(11,1058472370967797806),(13,118211392823431),(17,1058469619772219438),(19,614087780985304190931060506656),(21,9150621002285968007214),(22,100066967896179),(23,995415378846400626),(24,14698537099),(25,7140032177226853643078973828366365),(26,12148170866),(27,12953559221),(28,16980091061),(29,7708172374925484602595248007774234),(30,1121523315238363278),(31,12685058205),(32,15771984011),(33,15771983918),(34,579425459663930110096941596806),(35,14698111115),(36,14161666199),(40,14698127515),(42,14698143899),(43,136901480046743),(44,8523382168583398432918),(45,1843406),(48,71032878386531351086915630),(50,10671579275),(51,12013887643),(52,10537361547),(53,10671595675),(54,12953559197),(55,8671005660219421483147),(56,113809051181102),(57,12617924778),(59,66797763742179984220291104),(60,71032472540147879179952243),(61,12617859226),(63,9150593980686123450457),(64,12617924762),(65,16980091037),(66,11946770586),(67,12282388594),(68,874053976508912225204654497830),(69,69520872489714884996612142),(70,309518863618569940569451634728),(71,10537361542),(72,11611234350),(73,11476754478),(74,833264898251276334),(75,12685041835),(76,12684992669),(77,12684976283),(78,10671579270),(79,113811265773614),(83,12617924747),(84,581901642269121693334019063922),(85,100616455241842),(86,131955221250102),(87,9298276035065321242670),(88,5030572429837740257951814373261448),(90,337598992569941677810588968103728300539936),(92,16443154602),(94,129758144315438),(96,8375614537016328380462),(97,12953559208),(98,136904365744242),(102,819739803905843246),(104,1008893738108371040),(105,103365905563694),(106,1040449725315358862),(108,1085496713215524910),(109,4612122915974116999197),(110,164715609056293214608402239853931062886425),(111,129203757498414),(112,1966286),(113,95118091730990),(114,12416622762),(115,8634058125025700036654),(116,136901479981102),(117,127008090284239),(118,824252201572737178),(120,9298240006267967594703),(121,55616786528941771532173446),(122,129207314825355),(124,1085494517681938478),(127,7160203125073955357503323803738134),(128,26297162157928485549760538),(129,8043694750227223527580),(130,103366375325810),(131,136903292002418),(132,70730204160213833235882030),(133,97868145844270),(134,299601136580988802734108131342),(135,139103388999794),(136,101716369686574),(137,106114281906222),(138,14698111110),(139,16980091048),(140,87421241876526),(141,103364630200366),(142,512564002050107277733427265568),(143,846769099258085422),(144,1053940179675463727),(145,120960977551517),(146,129207784521867),(147,4594123668199524474959420227150868515209469984),(149,100616723710066),(150,846778446986428531),(151,846776797584769139),(152,71032730812568864195575854),(153,129205233991726),(154,136904970092590),(156,129204562903086),(157,117661637206151),(158,98966717947950),(160,74961924031618763497300014),(161,479156623139417778155876111317073861459982),(162,1058466322848481437),(163,129758144512046),(164,129203958825006),(165,11806974588824431476768),(166,1080993118688264238),(167,8671005642624014008366),(168,1121496924005982254),(172,8523359626942741372974),(173,12953428014),(174,824257148502597678),(180,4543799551110257259754182165364767),(182,3579082731498452017181),(183,8670789457197181001843),(184,129205234032779),(185,12281856078),(186,120408469757998),(187,1117019163707097185),(188,139103993348269),(189,136903090692231),(190,986388934379495470),(191,896304297448423559),(193,129204428587054),(195,136901547188390),(196,8892154900677513232430),(197,131956832157786),(199,14698537094),(201,1135030261802688605),(202,132506923581613),(208,109413688991858),(210,1139510772894089331),(213,72542633573378852333633651),(214,127004935774254),(215,1049439330035351702),(216,1058472921126355058),(218,8043627186336402997391),(219,1917121),(220,127004801294382),(221,1040455772025577518),(222,96716463893623736394522639),(223,1058455323369619502),(225,1139539913844285554),(226,8523382168583600185458),(227,106115020177522),(228,1035941725963640878),(229,10671448110),(231,127006882013353),(232,1135039063265132590),(233,579423642696077408315296374816),(235,9298217485518836449326),(236,8892389116448727556303),(237,136904835522726),(238,100615985356846),(239,1058472920723611790),(240,8855491097759551512599),(242,129202750808110),(243,1040432131183296558),(244,8670987648019868114990),(245,12148097178),(246,120408470012063),(247,1053936882281431087),(248,1058445979601313907),(249,11476713518),(250,14429708334),(251,819742552684912686),(252,113810192195723),(254,1058466873409642653),(255,756691059396722734),(257,120407194779790),(258,129202952192046),(259,76170591641831462062759982),(260,4612122915974116933661),(261,104576695600647841765367834),(263,1085484072321605767),(264,9298240006268302483570),(265,131955220693038),(268,810742502336348206),(270,581886528261113526875776409646),(271,93468824289326),(273,113811735502894),(274,1288116356994252814),(275,215421214094086426220741001247),(276,136901479964718),(279,1085481320992268334),(281,8782758782368213235033796889542682),(283,9298212968722586116187),(284,71032435394429564788752430),(286,7140032177226632345205983198953504),(288,103915459821614),(291,277330306866150151540777033775),(295,93469830922286),(300,1085494515131858990),(315,100067639189619),(320,131957033476273),(321,1116998272919207993),(322,5030631860631401515556407588683806),(325,299610809352780439751368302624),(327,70730204160225929273098286),(328,9150449855604658192552),(330,132506587021408),(336,623989487689375270816709279792),(340,10588994101595125514272),(342,9298276037812422615155),(344,1042382087327481035551121268758),(346,8523413684433464639535),(358,932332544376094766),(359,1581239),(363,1085481320052777006),(364,936862535235395630),(366,114363102060679),(367,4746653365566915461923491409870894),(368,75264635128894884081279129),(405,96767426256942),(407,932338592696590382),(408,8671010155020405497970),(411,131956026753114),(415,932356186828791854),(420,623994324019910590635405590667),(421,136355549888632),(426,71032915266509249379713071),(427,19109802627395240610011181250073182240),(436,1085484072322023622),(437,4178651795082777512440015679045646),(438,8080642274971020574766),(443,1085496713215565870),(450,128656686448704),(451,138554572914812),(470,130869429999517199419834399),(471,8523368657782637125678),(473,69291121041790809157195973726378098714),(477,1044962121572474926),(486,70730241085243671794761843),(487,1085462628623540270),(491,131956630732914),(492,932333094467485742),(498,995415378242396298),(502,1085494515199189038),(510,1040445324785672238),(515,1042382087327481035551121268767),(519,614090802672497231485666066463),(529,9150666051477992169518),(534,136902083854369),(535,8671010166018608849031),(542,1085496717980950733),(545,118211795902578),(546,120410819158130),(547,120410953375858),(550,119860996235379),(553,7674777888648294653999),(558,9298212968722585886781),(561,113810863341614),(562,1950094376806252576),(564,123153624596544),(565,623996741871657931576532607090),(566,69823804979453883109933103),(568,74961665934843113161072789),(573,71032952232041246001872943),(580,19647110820264355939172366),(581,1121523314097201198),(583,10671480878),(605,579425459663898571157533876270),(606,119311441690777),(608,123709622419609),(610,32342344752912628957028366),(612,1884385),(617,8671010164368804462638),(620,8302021240248908120221),(621,8486322022506594091054),(625,981902929555538035),(631,8670938105125566800014),(644,8539508527287539113596986302324758),(648,1085494518957006894),(649,9298276019114752237646),(651,123158188490785),(652,932341891030114350),(654,136355147006072),(658,1085496714423746606),(666,9150666051479267237934),(669,8671005642624014049326),(674,129208120270962),(676,15436898419),(677,15705333875),(693,138554170261628),(695,1040455772629164078),(701,70730241089747271422132338),(705,72846303838283764163731502),(708,1040424983082360878),(718,15705358542),(724,1080987620257710127),(735,1040437628204556334),(736,1135037413930401981),(738,720663361621123118),(752,37783101264017565484982304),(764,5866767252854319464481),(766,343045836346250665029640582780883600605216),(770,15385107038258567241778),(772,134705409843314),(773,134705409581170),(777,134155586650226),(778,134154512908402),(780,124258908258418),(789,1085473624478236718),(791,136905640812658),(792,1040424983082385454),(793,9150643533480057020530),(795,299610809168213914324107051039),(822,100616522227758),(839,100615985488010),(851,69955653855569445169670854628402978838),(861,128105185640615),(862,3547423),(878,1058472920454709362),(888,14020088512500852293692),(894,3547457),(896,2535600816706494325583344669671456),(900,1062974317032202355),(912,1058472920454586482),(913,284755528881373903497283764246),(916,1445706064028319770),(917,1843312),(921,19647258394216945615552526),(930,103915929870504),(942,3416435),(958,3416445),(1004,1884366),(1012,963870386419859479),(1025,12987642858157554401312),(1027,132506855604330),(1034,123155906756641),(1061,105563720744993),(1067,16108044367),(1074,9150666047630171045977),(1075,1117015867252736089),(1091,1085495068377850032),(1095,8043748803866770071667),(1106,1040449725315268631),(1108,118207768879242),(1111,3383583),(1114,138554573144188),(1121,5030631855493097532009655514169375),(1123,1040432681274720302),(1124,3449209),(1126,37222278560234260733345524105107112070),(1128,1058473471284658290),(1129,160949132097927575430135726094),(1130,1966310),(1134,29319698112917294823981078),(1141,132504037343265),(1145,74962256293718162583183475),(1146,1117024664621293735),(1149,26296202859673312393682958),(1151,71334740879533037279838348),(1152,8892299034010014236811),(1167,916151799441142539984130727986),(1168,9298276029016866521177),(1169,871575682010008341325995057232),(1184,16926990841650492131721238),(1185,1040449724912812182),(1186,8043748803868984664179),(1195,93469629595694),(1198,3383643),(1199,1589821252104175642),(1218,72544072590571531473723507),(1219,2629943),(1220,19647073926779507122053142),(1227,36573843362474465589395478),(1232,9150593972441799458873),(1237,131955221053470),(1238,131955221332032),(1246,8265069173412978876431),(1254,1062978720179241074),(1255,3416411),(1258,14832607381),(1259,1080969475564863656),(1261,131957100101662),(1267,128656686170142),(1274,116560246309013),(1278,16108044518),(1279,96767157788718),(1280,128657893621807),(1282,1135030266030686301),(1284,1135039063399211180),(1285,131956429463761),(1286,13355901066),(1287,1040445877024571527),(1295,8634062630277010899082),(1296,113810124955786),(1297,37783211921949166198521888),(1300,118208171532426),(1302,9298194926832661831741),(1303,10551929453568162258958),(1309,1135043461982617789),(1311,9298275992726473170974),(1315,9150639008432972570679),(1321,76170591763467142023053466),(1323,1116976274834137143),(1325,128657894522976),(1326,299607786041985620508739362830),(1328,132505379938511),(1333,74961665682618988334882871),(1337,309521583664748077784295014425),(1340,9150593986729276547159),(1348,15201252147002700595232),(1354,113810124955694),(1355,132504104607790),(1357,15705161775),(1363,932336942758183047),(1366,126456722620463),(1370,1040449725315760270),(1372,123158188507169),(1376,41210936123061253803760776063729524762),(1380,131954281717937),(1388,105563720712225),(1395,119310837670039),(1399,1017933926604423282),(1408,127007620407462),(1411,15975443353523779272733),(1417,1974336),(1418,1040449725517127830),(1420,1013413832088191132),(1421,114363102093451),(1422,123158188458017),(1423,29319845736440270149648410),(1431,932341891298746414),(1440,8523377664983972364403),(1444,114363102478471),(1450,27808651527870649867649046),(1452,10551929453568162258970),(1453,36574286124867380379582496),(1455,100617193595030),(1457,127008760848519),(1460,8265006121920630620221),(1462,71032952232058840738758770),(1469,9298276030116244635762),(1476,128657491869786),(1480,9150666051479267647654),(1483,126457662898204),(1502,7018337710537631101633530939990094),(1504,118211594018951),(1509,8043753311868605218931),(1521,4464548965583463874585),(1527,127008761258150),(1531,29319845686869884500394006),(1533,127005875298350),(1535,1917158),(1538,9298140911124588765262),(1539,534854176828936409132123234440),(1545,1085494517078237230),(1547,127008760782986),(1553,1085496717980852429),(1557,10403045510),(1563,986403230916870298),(1564,11843354666614263267366),(1566,9003029041347177382002),(1567,1044962122311327951),(1573,1103511116020621519),(1577,986399382491603098),(1588,1058460275534053515),(1589,1058460275534569670),(1594,2150160748464657939917601346150427),(1605,27808651550416138681237526),(1610,1445719259778662482),(1614,74962256311735308865028210),(1615,972895730905047175),(1618,128656686366774),(1623,128658297323616),(1631,1824007878944710662),(1633,1819489987075645487),(1646,124807925784691),(1650,66498779238556251163148428),(1653,29319845736440270149992480),(1663,1085494517682487497),(1665,571996609764109550677930729494),(1669,9298023808193931911324),(1687,1135039063399309484),(1688,1040455773166624934),(1700,127008760782983),(1711,1121528813870399654),(1712,1040445877024710791),(1716,113260301246479),(1725,7600923336362504347663),(1743,69520872336584250657857686),(1745,109412682375302),(1746,1058472919313989746),(1747,1058473471284396146),(1777,720663361889689738),(1781,7969961829223346978968),(1799,129207314768006),(1813,8892344068353730928655),(1814,128104447197230),(1821,1049437680767713326),(1823,1058466322848104590),(1825,932333094467477642),(1826,128658297061440),(1828,96768432914478),(1835,824246703410593945),(1837,1085481323139948679),(1840,871585958027008451779867836448),(1846,927828395059961990),(1849,1099007517198532722),(1864,101167351849095),(1874,9150449851754554531870),(1876,15705358383),(1882,1916975),(1883,986406526230118514),(1887,1499200),(1891,1135036313881682090),(1895,136354878570616),(1898,136355549659256),(1919,70730204160229230425260170),(1927,1017933376915914866),(1943,129206173704365),(1944,126457663193152),(1948,101167352037399),(1949,9150404801458388541468),(1957,96768433111086),(1960,9298086840439994327101),(1966,10552357313124948500506),(1967,131957100593242),(1971,16108044494),(1974,106114953125934),(1981,131956831944768),(1983,131957100298294),(1987,932332544376094855),(1994,1966127),(1999,215421213946507966182341214239),(2000,240186664156269352916145717279),(2001,981871590655615111),(2008,968387730009702535),(2010,9150512902143969075257),(2012,1044962120432017454),(2014,9298212975316300472413),(2015,117651435413527),(2019,1884207),(2020,1008911880251703329),(2022,96723215973969593341706272),(2023,106390084357094681826557981),(2028,9298275991627162722397),(2035,1044962122311065646),(2042,16108011567),(2049,1966314),(2051,1581103),(2056,1040455771018895529),(2061,8855446079355061403737),(2063,1058460275534192779),(2066,87420772081710),(2067,9298276029017134923869),(2069,932332544376094859),(2071,16108044335),(2081,74962256293718160435380270),(2082,1040432681274703918),(2083,138554170458236),(2084,126458871267424),(2085,138553901826172),(2087,123155906789409),(2089,1917041),(2091,128658296766492),(2092,128658297274458),(2110,132503030833198),(2113,1917007),(2126,83566574952471),(2136,16712024294),(2145,12765664862997775466522),(2146,132503030800430),(2147,828762947421552686),(2150,96768433020974),(2151,26599578134303431016497166),(2155,132503232192558),(2156,12765664863547799822362),(2159,1008911880117485601),(2161,9150512907648506642489),(2164,12987070831177367224352),(2172,932338592495231022),(2174,284755528844462396549617623062),(2191,1058466323519627468),(2192,26297162157928485549760526),(2194,131956429406289),(2196,113809051148334),(2197,986406525491798130),(2200,1044962120431624238),(2225,106113476558881),(2226,10604478497),(2228,131957100380224),(2244,130573139157396080288268344),(2251,131956429406304),(2256,9150639026031869763671),(2261,11806461178467179749408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9c0b383d90799 0x7d402a81f7001e 0x19f4130400f8002 0x3b1c10b85ef0292) (w 0x51c0308b2f152a 0x1e42013c5490086 0x40078027016a 0x40078027195e)) (q (w 0x400780270b3a 0xa3c0bf80448143 0x2d60fa8a950392 0x9c05081670b3a) (w 0x812007c001001e 0x9e29d8005204a 0x140ce822f13f9 0x38c0248619006a))) (q (q (w 0x151c54a8031059a 0x40078055004e 0x402a80270b3a 0x38e160814a8143) (w 0x4fe33e86791ef5 0x28140eb84d70541 0x10c04583b1027e 0x1bf4071895d152a)) (q (w 0x127c49187410e6e 0x1e4405081f50f32 0x4334122806b01f6 0x43e46cf87a7004e) (w 0x10c26d81e5049e 0x2a540df82d90832 0x11a209fc0010a76 0x47632e8117023a)))) (q (q (q (w 0x2da441f8729068d 0x4744408a0503ae 0x367c09f886b14d6 0x93c87c83b103ca) (w 0x2a543d3808b09b6 0x1ac07d87910142 0x401390cd048a 0xf9433a411d8086)) (q (w 0x182c0ce85b71e5e 0x4fe08b8073006a 0x3b3c5cb849f0411 0x75c824904b1e62) (w 0x148128149027e 0x4334122811d03d2 0x10c29d802700d6 0x3c00081f50f32))) (q (q (w 0x19c787411d8142 0x11401482cd0a8e 0x12ec14781f5152a 0x3c050811d0392) (w 0x3e08e859d0002 0x59c01383d90b39 0x53a08ec001001e 0x17e205ac0b503ca)) (q (w 0x3c08e806b00ca 0x2d40b1411d8002 0x47482480b5952a 0x4050800f02ce) (w 0x3441028cae801f 0xae54a82230056 0x5dc063902502c9 0x19b406f859c8143))))) (q (q (q (q (w 0x2840328005204a 0x123c10240a18056 0xac0509048818f 0x42c4007c00f0002) (w 0x1540134017802e 0x19dc007402b8002 0x5c015859c8143 0xa3c0148044802f)) (q (w 0x2a540e482cd040a 0x9c2ce402b83ea 0x9e00b80010056 0x2814296895f0315) (w 0xec420c867f0cee 0x10c0df808b05b2 0xc74232402b952a 0x2a5c1058e450e62))) (q (q (w 0x27f482c904720ae 0x3c3c12281f50f32 0x12ec08480670142 0x3c0fa802b0a8e) (w 0x1403580fb002e 0xae000802700ca 0x1840f4867f07ad 0xac0138017001e)) (q (w 0xae3ce802b0b3a 0x9c032806b0bf2 0x79484140458002 0x114068884f0b8a) (w 0x59c00b80b5004e 0x80a00bc0010056 0x9e04981510d1e 0x7b402b81190009)))) (q (q (q (w 0x1a3a013c17d004e 0x400b82cd0396 0xae00080c70b3a 0x16740fa817b05bd) (w 0x1160328549026a 0x4140ce82152199 0x431c07482d3008a 0x9c114802b00ca)) (q (w 0x6000800f002e 0x3e281844509c9 0x5e04b8a3b0c25 0x672000c4c90001) (w 0x2b2419c4027806e 0x11673681488057 0x7600c801d01bd 0x26408880ef15b1))) (q (q (w 0x275a02bc167026e 0x4e482940618482 0x38b42c2408b8f46 0x44a420a8563074a) (w 0x400a050c1b906fe 0x56c0ce40b58086 0x34605a802c818f 0x6e4002809f0425)) (q (w 0x1ec10a80011e96 0x84a074c0d1016a 0x3a40ce81ad08c6 0x4068808b006a) (w 0x16fc061408b816a 0x20fc39b8fce8187 0x297445788490f9a 0x8dc37840d1945e)))))) (q (q (q (q (q (w 0x1bdc3be8b890ad6 0x7ca074c3852356 0x22c082c54b0a22 0x23aa084c0430002) (w 0x42401641198d0e 0x1f1c27c8a228213 0x3a943f587f7147e 0xb0447d411d8fca)) (q (w 0x4de07c81f2826b 0x89a09fc08b0002 0x3f400583850506 0xa400f810101de) (w 0x3042fa913106c6 0x1a1434380d100c6 0x1e2c00380430cf2 0x9f414b818d194a))) (q (q (w 0x1a140ce829103fe 0x204184878d0122 0x1e3cc80430d0e 0x2e12c80251825) (w 0x5c00580070a39 0x15ec21a844503e6 0x22c0008679143e 0x204021813f0126)) (q (w 0x17447f40078212 0xeec2ba85e90be6 0xa6430a844303e6 0x24c0488001007e) (w 0x964005807c802f 0x40178017033a 0x42404080910116 0x5e021809307a2)))) (q (q (q (w 0x329428e828b14b5 0x17ea00fca05070a 0xe0c1ad8b010b82 0x15dc8628c130016) (w 0x7c01f819d035a 0xc2400380170f32 0x19e434286870102 0x244021808b0002)) (q (w 0x2c08f4007827e 0x24c0008097000a 0x5c55c8006802f 0x22c08486850d0e) (w 0x1fa44338996800f 0x221c46685690506 0x1e6406b843513aa 0xdb427484e714a6))) (q (q (w 0x30e48d540178522 0x205c2628818803f 0x1e5400f881d1026 0x27c02780170f1a) (w 0x1e2c0cf81b9000a 0x2647a589cd1096 0x98c03187a70436 0x87c184819d21ae)) (q (w 0xfb403d81eb010a 0x1a1c3428679000e 0x1e000808b0212 0x45a420381d310c9) (w 0x1e647bf8b590d72 0x3d7c4e7820a802f 0x3dfc5ac86b7116a 0x7ca00fc78b13b6))))) (q (q (q (q (w 0x10c2a580010142 0x19ec00b8284805f 0x5e3cc834b0cfa 0xbe021802f1ecd) (w 0x401780430209 0x409b80b4805f 0x174017821280bb 0xeec2fa80c080fb)) (q (w 0x36a040c5112256 0x15ac52d91a10582 0x25e652851d070a 0x1e2c0f980810f32) (w 0x174021800700a2 0x1f433c86850d0e 0x892040c001005e 0xa6c15b91890d7a))) (q (q (w 0x11c40318bc10c12 0x17d41d780c10932 0xeec0ce85690aea 0x3ec08d85110016) (w 0x1c033809b0122 0x1f4342805d0086 0x24c0948001005e 0xaa204fc081000e)) (q (w 0x2e242b58a5b2342 0x1c07d878d1eba 0x19e4342805d0086 0x27c3cc808100fa) (w 0x108c08d916480bb 0x1c04d82130002 0x17408c802f00ba 0x1766158218805f)))) (q (q (q (w 0xff400381a50072 0x201cc02f0002 0x337420b407d89a6 0x4c40da810308c6) (w 0x45404780390103 0xbc003800107fa 0x26e061868a8073 0x1410a804b0691)) (q (w 0x27e00083fd219a 0x3d2c10a8ac91631 0x18603081828143 0x273c424820b1079) (w 0x5543c886b714ba 0x2840d6806100c6 0x1e6404d80c3023a 0xc2401c878b00fa))) (q (q (w 0x1e9c08a808f0102 0x1c07d800107fa 0x4540034039805e 0x6940e7826080c3) (w 0x9400390cd0cfa 0x401781b912ae 0x73c2c2407d80c2 0x7940dc89432262)) (q (w 0xac01b8f6c8137 0xab4301402b842a 0x1e647ae86b70eba 0xac03982630f1a) (w 0x1f40e885410136 0x1840dc8957004a 0x3ec0008051219a 0xae01c802f000e))))))) (q (q (q (q (q (q (w 0x3b544d68c3901c5 0x37c0cf8037815a 0x45c03981b504c6 0x114047802b0cfa) (w 0x186003802f0072 0x26b2013c15b004d 0x22bc37a87912356 0x255c03187a702aa)) (q (w 0x125c25c80ce80fb 0x170c1af844d1796 0x433409482150e12 0x3ec345807d19ba) (w 0x7a40228027023a 0x1c017808f0072 0x26e030802b0612 0x1e9c05681351359))) (q (q (w 0x2ef2050c79900c6 0x91411987310b92 0x1f40cf80a10306 0x47404d87991582) (w 0xac07d8309004e 0xbc01c8045011e 0x465a03ec061000e 0x3cc3f4409b97ee)) (q (w 0x1e3404d80a3092e 0x1a240899125140a 0x170c1af844d006e 0x37c05e819f19ba) (w 0x40c0cd828d04c6 0x4bc039812d036a 0x23c022806100fa 0xac0f4802f01f6)))) (q (q (q (w 0x6aa01bc0070072 0x26b2022c67d0106 0x1b405689ab14ba 0xab430240618612) (w 0x26ac0aa86b7066e 0x114030807304c6 0x18c3d3842f0f32 0x6e47d190cd12ae)) (q (w 0x401c802b006e 0xae017800701f6 0x3d9c01bc3fd0009 0xbc0038001008e) (w 0x1a401b40398056 0x152c4798016806f 0x400380fb0056 0x23cc3cc8037003e))) (q (q (w 0xbc00380fb0002 0x3d9c01c802b0a96 0xff406c40178056 0x40178017000e) (w 0xde2fa91308057 0x6e401cc957004a 0x1c02390cd000a 0x116000802f002e)) (q (w 0x11404783770251 0x1f92030c007002e 0x1af47ae87e101c6 0x98c48f87630dfa) (w 0x6743cc803f00e6 0x255c29287a7085e 0x1840dc8fa30c56 0x1140f485410cf2))))) (q (q (q (q (w 0xfb400380fb0056 0xae000802f002e 0x18600083fd0229 0x1b6003802f2199) (w 0x18404782d70251 0xbc00b800707fa 0x19e400b40618002 0x147422e80e880fb)) (q (w 0x3292041cca5070a 0xe1403187a7021a 0x1a400281b912ae 0x91454b89e70106) (w 0x184022807d00da 0x3ec00080170056 0x212a00bc02f000e 0x7410e402b811e))) (q (q (w 0x1a2440a904f011e 0x6740138073051a 0x59c00085bf02b6 0x2b2402b812e804f) (w 0x23c8668239003a 0x212c013805100d2 0x5c0178007004e 0x429a808e803b)) (q (w 0x7400b854b22c6 0x14d40154027800e 0x400e854b004e 0x5c08c8017000e) (w 0x16fc0e380c6802f 0x1fa446e401d8002 0x27d43ce80f3093e 0x282c3cc80d70216)))) (q (q (q (w 0x2ad410c82e70832 0x14c025832f1636 0x1e343d383fd01f6 0x43345648005031a) (w 0xff400e808f0cf6 0x1c0008017005e 0x3dfc8d59168804f 0xc240aa88af0dea)) (q (w 0x1e9c72480d300c6 0x53400380fb0f1a 0x40178017003a 0x78414189408057) (w 0x42c05882631efe 0x14e46d1879901ae 0x2ad44ab82190a7a 0x12c1978b1b067e))) (q (q (w 0x1e341fe80fb00a6 0xac56480e70d16 0x1c1fe8115004e 0x5c0a6802f003a) (w 0x9e00b82130002 0x1594173828101ed 0x6456c8ac9039e 0x6e44ab8021004a)) (q (w 0x59c8b2808f219a 0x740008007004e 0x433200cc02f002e 0x9e00085451d8e) (w 0x641fe82d70009 0xae003802f0002 0x1bd44ae84d51711 0x5d40c987950686)))))) (q (q (q (q (q (w 0x18541848435000a 0x67401a80b900e6 0x3ec036824520fa 0x9c34283ed003a) (w 0x5c00080190cf2 0x5e0158007005e 0x40dc80392199 0x5c0479164803b)) (q (w 0x1c0178019003a 0x2e448089044800f 0x26aa00bcbfb2086 0x34bc29f81670e66) (w 0x2f4338868b1412 0x28c0028ae7009e 0x4445af81cf1d22 0x1ec1848215033a))) (q (q (w 0x2b2412280631d7e 0x10c23182cf1e96 0x2fec00b854b01be 0x26aa00cc001000e) (w 0x8c15b8ab90912 0x3ec0ae8e6d0566 0x18c12284630032 0x10c06f8f4b03ce)) (q (w 0x2fec75f82cf0a96 0x660008007002e 0x642a2885702e5 0x5e0008007002e) (w 0x15840dd8a0d035d 0x10c04880930a96 0x66000800717f6 0x62483e8111118d)))) (q (q (q (w 0x5c5fd80191e96 0x27fa00cc001000e 0x24c00281a1006e 0x6404380ab03ce) (w 0x40038bfb002e 0x42b78f66800f 0x5e0f980430a96 0x665a08985019d)) (q (w 0x1e6200ec0cd0009 0x20200cc019003e 0x5c0038677013e 0x7e00e8115011e) (w 0x45400f854b0031 0x40038677011e 0xea00cc01d01f6 0x1bd437b895d0efa))) (q (q (w 0xc7442a85e10686 0xcdc1c3919702da 0x281407d89ad1356 0x19dc34186810f16) (w 0x6408a808f1ece 0x6600b8007003a 0x9845648215025d 0x3d2c012848b0d06)) (q (w 0x10b200ec1b912ae 0x7400c80070d06 0x5e0008007002e 0x122c0f9837f0425) (w 0x5c0038091033a 0x1c410940198002 0x5c00c821f000a 0x3d2c2458744803b))))) (q (q (q (q (w 0x87c00e81b9004a 0x4003801900f6 0x41fe805c803b 0x8e04c811a803f) (w 0x5a2013cc2b0079 0x301c3f48bf7040e 0x368c61e86510ca6 0xcfc20c8a0b0aba)) (q (w 0x14c58d81930f1a 0x9c0028463008e 0x7c0cb8023031a 0x1a0c340867707fa) (w 0x3ec0008017000e 0x5c1098019003a 0x1c34186811572 0x640f981ea8033))) (q (q (w 0x6e45648518803b 0x1a0c00e801f8426 0x5c00380190002 0x2c7c1a1883e803b) (w 0xecc24c86f70542 0x15742ac84170cb6 0x3944ab82450612 0x12c19580a70326)) (q (w 0x23c0f9811500a6 0x1a0c3408677000a 0x18bc01a80c50002 0x7c08380fb086a) (w 0x1a0c00c814d003a 0x7600b8001000e 0x45947e4803f05c1 0x6401a862f003a)))) (q (q (q (w 0x1c00b86810d06 0x342a00bc0070cfe 0xb3c09c813301da 0x152c0ed8fe68033) (w 0x19dc1148f4b0032 0xb4c04a81510256 0x40038bfb030e 0x76c7dc4019802e)) (q (w 0x640258005004a 0x1c0c382d3012a 0x1e000801717f6 0x5940608029039d) (w 0x6740f990250a6a 0x5e00380010122 0x6654a824100f5 0x5c2c4813d0009))) (q (q (w 0xb3200bc0070002 0x1854109801d8092 0x50401a811f0532 0x400b81990336) (w 0x2443184017800e 0x7e00380650002 0x50400284230425 0x400b8065003e)) (q (w 0x9dc09c4017800e 0x3d9c0fa81590336 0x564048801f0032 0x66000800703ea) (w 0x7c71d80150425 0x7cc81280010032 0x30456480070116 0x19c0f98f0f204a)))))))) (q (q (q (q (q (q (q (w 0x6402a81f50d06 0x18c400b80070116 0x1c000808b00ca 0xf3c2c18004802b) (w 0x40ac819b032e 0x5e00a800703ea 0x2440ce800b03e5 0x4f431880150002)) (q (w 0x25a005c001000e 0xd414c8615003a 0x47c01f878b0d0a 0x2c0fa87990332) (w 0x19e433f8687015e 0x540038001002e 0x1a1407c80968017 0x2c035809d0f16))) (q (q (w 0x19e433f8687015e 0x43cc8015002e 0x12000c00703ea 0x1c00081dd0396) (w 0x19241cb808c8003 0x1bd43b591ab0c8e 0x3f1c00040078582 0x106471588028017)) (q (w 0x5e0e68344802b 0x382003c61d000d 0x103c00640198cf2 0x643c680010cf2) (w 0x261c7e6400d8cee 0x295c118822b0546 0x7658980e08033 0xdac4578249000d)))) (q (q (q (w 0x191a00fc33b02ae 0x232437a8007002e 0x1da003c6b9115e 0xef462984e71ea2) (w 0x5e42d805906b6 0x330c21a8c950689 0x288c24c83190922 0x150c42784f10bfa)) (q (w 0x213465f87470d0a 0x161c2a68001002e 0x3ec42c851310b6 0x1ed40038fbf02aa) (w 0x7c05180a50166 0x216c7da851310b2 0x433f801d0bae 0x176c006800b0a9a))) (q (q (w 0x46b4878d01c2 0x14b2003c0011536 0x126c5aa84d118ea 0x643ca401789e2) (w 0x1c000803d01aa 0x200cc0630016 0x1094635401d9f2a 0x295c84e88d2803f)) (q (w 0x19fc00f84bd0f2a 0x74000837b01d6 0x226a00fc00b000e 0x8e42489210562) (w 0x49a012c0330f99 0x3f6418e849d0936 0xb044d08f3b0286 0x514011802511a6))))) (q (q (q (q (w 0x41e1868519fe 0x22bc39b86b9016e 0x963cc867f145e 0x5c41f89a111a5) (w 0x29e421c9121071a 0x22bc39b89cf0046 0x1ae405b86a70d6e 0x943428799145e)) (q (w 0xfdc000801f0cfe 0x34003801d0b0e 0x229400c40178016 0x6603180070016) (w 0x18c00381df0015 0x220431b889a803f 0x1c0442340239092 0x21ca012c83d107e))) (q (q (w 0x322a013c86b0c6e 0x104c20a83b106c6 0x5603180ff002a 0x5481382c11f3d) (w 0x8c01280270872 0x7c34280b707ee 0x8ac00c87990cfe 0x161c00080170462)) (q (w 0x1a1c0068007003a 0x7542364007803a 0x234a006cd31187e 0x562e88843148e) (w 0x28044218a471f41 0x542e882310456 0x3ad200ac799016e 0x1e443c68001000e)))) (q (q (q (w 0x1e5c2eb8000800f 0x6633f801c802f 0x251200fc3c70249 0x7c0028c9f223e) (w 0x643d340238a92 0xae2f6859e804f 0xbe1e3804108a6 0xdec0ec8945000a)) (q (w 0x5c003801d0002 0x152461180228067 0x7400b80070066 0x2122011c0011d6a) (w 0xadc79c4025804a 0x1bf435e834102ae 0x98c184891f0ec6 0x31a4042807b00c6))) (q (q (w 0x15042ae85ed1636 0x10400f802f0b3e 0x9c0128005078e 0x19e43428799031e) (w 0x174400c83f7059e 0x8c09d801d0002 0x640098017000e 0x4ec00e80010baa)) (q (w 0x3ad400b80070046 0x74475878d0002 0x138a003c01d0d0e 0x66c0f740138702) (w 0x8e090802d04ee 0x12013c0c9111d 0x12017c0cb2056 0x1ac28b403382de)))))) (q (q (q (q (q (w 0xe672b8b1c806f 0x72019c033000d 0xf1c015403b8cf2 0x1c0028041203e) (w 0x32402a80128057 0x2ec43385088027 0x109477f403d8146 0x1e82021ca0f06fe)) (q (w 0xce00085d10066 0xae00b802b0039 0x19e44498701100d 0x28040c7886310de) (w 0x1c019802f0056 0x42eb85d1003a 0xf440b402b802e 0x28c73087230e76))) (q (q (w 0x265a017c7990176 0xbc435887f0872 0x67401f8ce509d6 0xa0c01285690aee) (w 0x2a9c6af856300fe 0x3ec409d87990146 0x2ec0c882dd0832 0xc02f807502c2)) (q (w 0x967c3802906be 0x21b443b90fd0f79 0x7c433c8597004a 0x644011802d00f2) (w 0xb743cc84170832 0x28c10780bb0052 0x3e1c7d8813b02c2 0x1c015800300ea)))) (q (q (q (w 0x175c2e885d5003a 0x1a001c0170002 0x430c3cd4023813a 0x944ae8a88804b) (w 0x105c1d887990076 0x283c1bf80130832 0x8c03a805501f6 0x4e00380170006)) (q (w 0x960038055004d 0x1cc44ae8127160d 0x43644458a2d093a 0x218433c881b06ae) (w 0xd8422880250276 0x21dc3eb8c2309e6 0x4c2a4886d1082 0x396c035805501f6))) (q (q (w 0x17442eb80030046 0x1c00b80010baa 0x10c7544013803a 0x15401180750026) (w 0x400b800300ca 0xb2001c01d000e 0x57c0108005009a 0x1c001816702c2)) (q (w 0x1c00181670072 0xe0018007006e 0x59c0fc8de302bd 0x4e8038000800f) (w 0x172c39540038006 0xe00180218002 0x8e000867f205d 0x2db2012c685205d))))) (q (q (q (q (w 0x18cc1ae819d0aee 0x9e2a2819516f6 0xc014c5d702e5 0x3d4514402b8002) (w 0xb602a84471d6e 0xc39081c30009 0x3c3c03380a8805f 0x35245b1820302ca)) (q (w 0xc2a281c3000a 0x1470781248067 0x15d45f7847b0366 0x154577843d06c2) (w 0xde00185450002 0x6742bb846b16d9 0x65401b8f0f006a 0xde00186790a8a))) (q (q (w 0x140ce837f0661 0x1514087801f02f2 0x40ba01cc8d50006 0xfdc0b9800106aa) (w 0x3c201ec003002e 0xec801803f8a8a 0x207a021c003002e 0x1bec0de40458b96)) (q (w 0x21c415f800911a6 0x172c00887c12036 0x1e340d88795008a 0xf402187e90002) (w 0xc00b83f702e6 0x2633f8001205e 0x2008c0011fea 0x37aa01ec009155a)))) (q (q (q (w 0x234a021c4430966 0x13bc05282bf00c6 0x1e34754881b0f7a 0x40218a610baa) (w 0xc00b83f702e6 0x4601e80110012 0x234c11582311311 0x17543de82bf0087)) (q (w 0x5cc3f4878d0002 0x443c8800307ee 0xfdc0b98009007a 0x77a004c003002e) (w 0xc40018545182e 0x369401a86ba8023 0x141bf8f0f11a2 0x3ad201ec195006b))) (q (q (w 0xc1fb817306aa 0x10c40e40458002 0xf2023c5d10f7e 0x11c2a28011003e) (w 0x172c46180450fd2 0x5cc00482830002 0xc3ca801707ee 0x29402140118f1a)) (q (w 0x42ea881b0f7a 0x2400887950506 0xc00b83f702e6 0x23d2004cad90f1a) (w 0xdfc4688da50be6 0x151400f80051ac2 0x6475a80118006 0xf600480170002))))))) (q (q (q (q (q (w 0x2352021ca211c7d 0x11e33f8045807a 0x2222021c0550085 0x12024c0010baa) (w 0x13c45f1830902e2 0x42ea888b10da 0x21da016c003005a 0xb2025c0010baa)) (q (w 0x12c02380490036 0xec00e80090d0a 0x6e00b803d0f2a 0x6c016c5d50f79) (w 0x3f3200dc03d0002 0xe3c31386fd048e 0x43a406e8b5b0e82 0x222c43684f114e6))) (q (q (w 0xa5425280030002 0x742ed80010baa 0x6c03780430f32 0x1e5401d80490012) (w 0x5cc01e80470506 0xb4001801707ee 0x5cc3c8803d0002 0x3aa4001801707ee)) (q (w 0x437a00dc03d0002 0x112003c00700d6 0x2400d80070d0a 0xe9420a4007802e) (w 0xdfc6a488d1193a 0x19f42a28211000a 0x6dc00186830d0e 0x1e0058017000e)))) (q (q (q (w 0x111c39080f50009 0x143c0fe40098006 0xc01f88d4802f 0x6e070803901c2) (w 0x9e8678435004d 0x20fc6bd8847093e 0x1e64001878d0002 0xe62eb8858805b)) (q (w 0xeb41b187270909 0x2dc160849f1a06 0x151433f80010072 0x26f446940398006) (w 0x2dc01680391342 0x1e643c686790002 0x2600d867f0012 0x1e6400180270f19))) (q (q (w 0x1f640048790804f 0x167c03386148013 0x17b461b84451896 0x145a4842914c2) (w 0x6c00483c30062 0xc00080290006 0x6e2eb88128013 0x213c42d8c050cc1)) (q (w 0xa94370877d0bae 0x168c2bb8da7033e 0x273430d819d04c6 0x10473986330c32) (w 0x28c15a8005091a 0x65400086dd0e42 0x222002c0030a8a 0x127c11e80270462))))) (q (q (q (q (w 0x175c42790e310b2 0x40028799016e 0x6401d801d0012 0x400d80030a8a) (w 0x3400f8034800b 0x42a28195000a 0x2c00e80090006 0x16010802b0f1a)) (q (w 0x23443ec40099572 0xd8426c83a50736 0x48c00784c10786 0x59c2838051002e) (w 0x1442580070012 0x1a1400085a90006 0x8c002c0030012 0x3600290028013))) (q (q (w 0x1454d400f8cf2 0x71425e40178002 0x1c001801701d6 0x240028001002a) (w 0x3ef467540198f22 0x10d43ce85d110de 0x24041d888a9162a 0xdec24c84b506d2)) (q (w 0x1c000801701d6 0x140078019001a 0x140048001002a 0x145ff40098f22) (w 0xc014878d0012 0x2004cab90002 0x160048005004a 0x44345802f0065)))) (q (q (w 0x2fc36e4009800a 0xc0088009006e 0x390a004c005000e 0x2475a400d83f2) (w 0x2c000801d0cfe 0x614006805b0013 0xa400280070012 0x980030002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h73 h95 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573165 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4025,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,(R u55 Z1974 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R Z2192 u47 47),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),Z2351,Z3632⟩,⟨Z807,Z1792,(R Z2696 u114 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2025,Z2969⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1364 u31 31) u59 59),Z2230,Z3339⟩,⟨Z659,Z1528,Z2380,Z3718⟩,⟨Z922,(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2091,Z3071⟩,⟨Z546,Z1401,Z2262,Z3489⟩,⟨Z716,(R (R Z1629 u31 31) u64 64),Z2488,Z3764⟩,⟨(R Z967 u81 81),Z1888,(R Z2804 u114 114),Z3936⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4118,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R Z1234 u72 72),(R u34 Z2135 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z594,Z1436,(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨Z1021,(R u34 Z1922 34),(R u55 Z2863 55),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4031,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1088 18),Z1988,Z2946⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2200,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z632,Z1500,Z2361,Z3639⟩,⟨Z815,Z1799,(R u55 Z2701 55),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 Z1136 55),Z2043,(R Z2989 u50 50)⟩,⟨Z520,Z1381,Z2239,Z3417⟩,⟨(R Z666 u73 73),Z1534,(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨Z948,(R u98 Z1839 98),Z2768,(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1187,(R (R Z2112 u73 73) u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨Z556,Z1407,Z2270,Z3496⟩,⟨Z721,(R u128 Z1645 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u18 Z974 18),Z1898,(R u63 (R u55 Z2814 55) 63),Z3944⟩⟩,⟨⟨⟨Z320,Z4123,Z320,Z320⟩,(R Z1259 u17 17),(R u98 Z2151 98),(R Z3202 u61 61)⟩,⟨Z599,Z1446,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z778,Z1754,Z2647,Z3854⟩,⟨Z1051,(R u98 Z1938 98),(R u128 Z2896 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3321⟩,⟨Z638,Z1504,Z2365,Z3651⟩,⟨(R Z829 u72 72),(R u34 Z1810 34),Z2732,(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4060,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u55 Z1148 55),(R Z2062 u72 72),Z2997⟩,⟨Z528,(R Z1391 u123 123),Z2250,Z3456⟩,⟨Z671,Z1540,(R Z2461 u64 64),Z3741⟩,⟨Z952,Z1852,Z2782,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1205 u8 8),Z2117,(R u128 Z3109 128)⟩,⟨(R Z560 u73 73),Z1423,(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨Z735,(R u128 Z1651 128),(R u55 Z2600 55),Z3813⟩,⟨(R u82 Z998 82),(R Z1904 u97 97),(R u63 (R u55 Z2821 55) 63),Z3950⟩⟩,⟨⟨⟨Z342,Z4129,Z342,Z342⟩,Z1268,(R u98 Z2158 98),(R u128 Z3218 128)⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2332,Z3596⟩,⟨Z784,Z1778,(R Z2670 u50 50),Z3861⟩,⟨Z1058,(R u98 Z1948 98),Z2901,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z2011,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,Z4164,Z497,Z497⟩,(R u82 Z1332 82),Z2223,Z3327⟩,⟨Z652,Z1513,Z2375,Z3697⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4067,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,Z2076,(R Z3012 u114 114)⟩,⟨Z532,Z1395,Z2256,Z3463⟩,⟨Z704,Z1552,(R u128 Z2478 128),Z3759⟩,⟨Z962,Z1881,Z2789,Z3930⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,Z1215,(R u34 Z2128 34),Z3117⟩,⟨Z565,Z1428,(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z751,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2624,Z3824⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),(R u55 Z2829 55),Z3956⟩⟩,⟨⟨⟨Z346,Z4136,Z346,Z346⟩,(R (R Z1286 u73 73) u81 81),Z2166,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z617,Z1479,Z2339,Z3616⟩,⟨Z793,Z1782,Z2681,Z3868⟩,⟨Z1069,(R u55 Z1961 55),(R u128 Z2905 128),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u55 Z1977 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1302 18),(R (R Z2193 u47 47) u59 59),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2356,Z3633⟩,⟨Z809,(R Z1794 u97 97),(R Z2697 u114 114),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1130,Z2039,Z2972⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),Z2231,Z3341⟩,⟨Z660,Z1529,Z2381,Z3719⟩,⟨Z926,(R u98 Z1836 98),Z2753,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1181 u95 95) u119 119),Z2093,Z3087⟩,⟨Z547,Z1403,Z2265,Z3491⟩,⟨Z718,(R (R Z1630 u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨(R Z969 u81 81),Z1892,(R Z2805 u114 114),Z3938⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1235,(R u34 Z2137 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z595,Z1437,(R Z2324 u111 111),Z3575⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R Z2643 u119 119),Z3841⟩,⟨Z1023,(R u98 Z1932 98),(R u55 Z2865 55),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1089 18),Z1991,Z2947⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),Z2205,(R u128 Z3316 128)⟩,⟨Z633,Z1501,Z2362,Z3641⟩,⟨Z816,(R u34 Z1800 34),(R u55 Z2703 55),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 Z1139 55),Z2045,(R Z2990 u50 50)⟩,⟨Z522,(R Z1388 u95 95),Z2240,Z3432⟩,⟨(R Z667 u73 73),Z1535,(R (R Z2458 u47 47) u64 64),Z3735⟩,⟨Z949,(R u98 Z1840 98),Z2773,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1191,(R (R Z2114 u73 73) u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨Z557,Z1412,Z2271,Z3498⟩,⟨Z722,(R u128 Z1647 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3794⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R u63 (R u55 Z2815 55) 63),Z3945⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4124,(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1260 u17 17),(R u98 Z2152 98),(R u128 Z3214 128)⟩,⟨Z600,Z1447,Z2329,Z3591⟩,⟨Z780,Z1763,Z2652,Z3858⟩,⟨Z1052,(R u98 Z1942 98),Z2897,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4161,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),(R Z2220 u123 123),Z3323⟩,⟨Z646,Z1507,Z2368,Z3661⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2733,(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,Z1156,(R Z2063 u72 72),Z2998⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),Z2252,Z3458⟩,⟨Z694,Z1542,(R u128 Z2473 128),Z3745⟩,⟨Z953,Z1866,Z2783,Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1210,(R u34 Z2119 34),(R u128 Z3110 128)⟩,⟨(R Z561 u73 73),Z1424,(R Z2298 u47 47),Z3524⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1652 128),(R u55 Z2601 55),Z3816⟩,⟨(R u82 Z999 82),Z1905,(R u63 (R u55 Z2823 55) 63),Z3951⟩⟩,⟨⟨⟨Z343,Z4131,Z343,Z343⟩,Z1274,(R u98 Z2160 98),Z3222⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),Z2333,Z3613⟩,⟨Z787,Z1779,Z2678,Z3863⟩,⟨Z1063,(R u98 Z1950 98),(R u128 Z2902 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2013,Z2965⟩,⟨⟨Z498,Z4167,Z498,Z498⟩,Z1337,Z2224,Z3328⟩,⟨Z653,Z1515,Z2376,Z3703⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2080,(R Z3015 u114 114)⟩,⟨Z543,Z1398,Z2257,Z3465⟩,⟨Z706,Z1606,(R u128 Z2480 128),Z3760⟩,⟨Z963,Z1882,Z2795,Z3931⟩⟩,⟨⟨⟨Z282,Z4113,Z282,Z282⟩,Z1217,(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨Z581,Z1429,Z2307,Z3559⟩,⟨Z752,(R u98 Z1735 98),Z2630,Z3833⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z2859,Z3957⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4137,(R Z347 u72 72),(R Z347 u72 72)⟩,(R (R Z1287 u73 73) u81 81),Z2170,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z618,Z1481,Z2341,Z3618⟩,⟨Z796,Z1789,Z2682,Z3873⟩,⟨(R Z1070 u81 81),(R u55 Z1964 55),(R Z2908 u119 119),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4029,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u18 Z1081 18),(R Z1980 u47 47),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),(R (R Z2195 u47 47) u59 59),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2357,Z3635⟩,⟨Z810,(R Z1795 u97 97),(R Z2699 u114 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u55 Z1133 55),Z2040,Z2977⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),Z2233,Z3385⟩,⟨Z664,Z1532,Z2435,Z3722⟩,⟨Z934,(R u98 Z1837 98),Z2755,(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2096,(R (R Z3092 u59 59) u64 64)⟩,⟨Z548,Z1404,Z2267,Z3493⟩,⟨Z719,(R (R Z1631 u31 31) u64 64),Z2525,Z3769⟩,⟨(R u18 Z971 18),Z1893,(R u63 (R u55 Z2808 55) 63),Z3939⟩⟩,⟨⟨⟨Z315,Z4120,Z315,Z315⟩,Z1248,(R u98 Z2145 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z596,Z1441,(R (R Z2325 u111 111) u125 125),Z3578⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨Z1025,(R u98 Z1936 98),(R u55 Z2866 55),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4033,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),Z1997,Z2948⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),Z2211,Z3317⟩,⟨Z634,Z1502,Z2363,Z3642⟩,⟨(R Z827 u72 72),(R u34 Z1801 34),(R u55 Z2704 55),(R (R Z3897 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,(R u55 Z1142 55),(R Z2060 u72 72),Z2992⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),Z2242,Z3437⟩,⟨(R Z669 u73 73),Z1536,(R (R Z2459 u47 47) u64 64),Z3737⟩,⟨Z950,(R u98 Z1841 98),(R Z2776 u50 50),Z3919⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,(R (R Z2115 u73 73) u97 97),(R Z3097 u64 64)⟩,⟨Z558,Z1413,Z2275,Z3505⟩,⟨Z723,(R u128 Z1648 128),Z2594,Z3799⟩,⟨(R u18 Z983 18),(R Z1901 u97 97),(R u63 (R u55 Z2817 55) 63),Z3946⟩⟩,⟨⟨⟨Z340,Z4127,Z340,Z340⟩,Z1262,(R u98 Z2154 98),(R u128 Z3216 128)⟩,⟨Z601,Z1453,Z2330,Z3593⟩,⟨Z781,(R Z1769 u33 33),Z2655,Z3859⟩,⟨Z1053,(R u98 Z1943 98),(R u128 Z2899 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4162,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3324⟩,⟨Z647,Z1509,Z2370,Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1812 34),Z2736,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4063,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1158,Z2064,Z3001⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),Z2253,Z3460⟩,⟨Z695,Z1545,(R u128 Z2475 128),Z3756⟩,⟨Z960,(R Z1875 u33 33),Z2787,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1212,(R u34 Z2122 34),(R u128 Z3114 128)⟩,⟨(R Z562 u73 73),Z1425,(R (R Z2299 u47 47) u61 61),Z3525⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1653 u95 95),(R u55 Z2606 55),Z3817⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R u63 (R u55 Z2824 55) 63),Z3952⟩⟩,⟨⟨⟨Z344,Z4132,Z344,Z344⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),Z2335,Z3614⟩,⟨Z789,Z1780,Z2679,Z3864⟩,⟨Z1064,Z1955,(R u128 Z2903 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2016,Z2966⟩,⟨Z504,Z1341,Z2228,Z3333⟩,⟨Z654,Z1516,Z2378,Z3706⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),(R Z2749 u119 119),(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4069,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2086 u33 33),(R Z3016 u114 114)⟩,⟨Z544,Z1399,Z2258,Z3467⟩,⟨Z707,Z1617,(R u128 Z2481 128),Z3762⟩,⟨(R Z964 u81 81),Z1886,(R Z2800 u114 114),Z3934⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4114,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,(R Z1232 u72 72),(R u34 Z2132 34),Z3177⟩,⟨Z588,Z1430,Z2309,Z3560⟩,⟨Z761,(R u98 Z1736 98),Z2636,Z3835⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R u55 Z2860 55),Z3959⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4138,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1288,Z2174,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z620,Z1490,Z2343,Z3619⟩,⟨Z804,Z1790,(R Z2694 u114 114),Z3874⟩,⟨(R Z1072 u81 81),(R u55 Z1968 55),Z2912,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u18 Z1083 18),Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z415 1),Z4155,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1308 18),(R (R Z2196 u47 47) u59 59),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),Z2359,Z3637⟩,⟨Z813,(R Z1796 u97 97),Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4053,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,Z2042,Z2978⟩,⟨Z519,Z1370,Z2235,Z3412⟩,⟨(R Z665 u73 73),Z1533,Z2446,Z3724⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),Z2762,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1184,Z2102,(R (R Z3093 u59 59) u64 64)⟩,⟨Z555,Z1406,Z2269,Z3495⟩,⟨Z720,(R Z1632 u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u18 Z972 18),Z1894,(R u63 (R u55 Z2811 55) 63),Z3940⟩⟩,⟨⟨⟨Z318,Z4122,Z318,Z318⟩,Z1251,(R u98 Z2148 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z598,Z1442,(R (R Z2326 u111 111) u125 125),Z3579⟩,⟨Z777,Z1753,(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨(R Z1046 u17 17),(R u98 Z1937 98),(R u55 Z2869 55),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3318⟩,⟨Z637,Z1503,Z2364,Z3644⟩,⟨(R Z828 u72 72),(R u34 Z1802 34),Z2710,(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,(R u55 Z1145 55),(R Z2061 u72 72),Z2995⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),Z2243,Z3439⟩,⟨(R Z670 u73 73),Z1538,(R (R Z2460 u47 47) u64 64),Z3739⟩,⟨Z951,Z1850,Z2781,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1200,(R (R Z2116 u73 73) u97 97),(R u128 Z3108 128)⟩,⟨(R Z559 u73 73),Z1421,Z2276,Z3506⟩,⟨Z724,(R u128 Z1650 128),Z2598,Z3800⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),(R u63 (R u55 Z2820 55) 63),Z3949⟩⟩,⟨⟨⟨Z341,Z4128,Z341,Z341⟩,Z1265,(R u98 Z2157 98),(R u128 Z3217 128)⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),Z2331,Z3595⟩,⟨Z783,Z1777,Z2656,Z3860⟩,⟨Z1057,(R u98 Z1944 98),(R u128 Z2900 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨(R Z484 u2 2),Z4163,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨Z648,Z1510,Z2374,Z3680⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2745,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,Z2067,Z3007⟩,⟨Z531,Z1394,Z2254,Z3462⟩,⟨Z703,Z1548,(R u128 Z2477 128),Z3758⟩,⟨Z961,Z1880,Z2788,Z3929⟩⟩,⟨⟨⟨Z244,Z4111,Z244,Z244⟩,Z1213,(R u34 Z2125 34),(R u128 Z3115 128)⟩,⟨(R Z564 u73 73),Z1426,(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1719 34),Z2623,Z3823⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R u63 (R u55 Z2826 55) 63),Z3955⟩⟩,⟨⟨⟨Z345,Z4135,Z345,Z345⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2163 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z616,Z1478,Z2337,Z3615⟩,⟨Z790,Z1781,Z2680,Z3866⟩,⟨Z1065,Z1958,Z2904,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z2019,Z2968⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1363 u31 31) u59 59),Z2229,Z3337⟩,⟨Z658,Z1527,Z2379,Z3716⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4070,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2089 u33 33),(R Z3017 u114 114)⟩,⟨Z545,Z1400,Z2259,Z3488⟩,⟨Z712,(R (R Z1628 u31 31) u64 64),(R Z2483 u111 111),Z3763⟩,⟨(R Z966 u81 81),Z1887,(R Z2801 u114 114),Z3935⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4115,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1233 u72 72),(R u34 Z2134 34),Z3196⟩,⟨Z590,Z1432,Z2320,Z3572⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u82 Z1012 82),(R u34 Z1918 34),(R u55 Z2862 55),Z3960⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4139,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z621,(R Z1494 u95 95),Z2345,Z3620⟩,⟨Z806,Z1791,(R Z2695 u114 114),Z3875⟩,⟨(R Z1074 u81 81),(R u55 Z1970 55),Z2922,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
