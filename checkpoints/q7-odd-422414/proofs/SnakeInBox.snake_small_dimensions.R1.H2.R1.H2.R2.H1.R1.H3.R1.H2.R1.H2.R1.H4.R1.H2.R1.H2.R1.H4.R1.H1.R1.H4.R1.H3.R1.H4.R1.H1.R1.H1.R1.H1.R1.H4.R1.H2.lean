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
private def s2566958 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 7852171285) (lf 119311441666201) (lf 3326251)) (node (lf 14429708439) (lf 35738222026781) (lf 7047274567) (lf 3309929)) (node (lf 35736342749209) (lf 15638143177) (lf 13503521123394619293742) (lf 95667980976156)) (node (lf 7315234859) (lf 1522266157846528083) (lf 1711436585662906428) (lf 133053792796736))) (node (node (lf 5033385995) (lf 828762948696850582) (lf 1810525) (lf 3375425)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 66527500754985) (lf 3408249)) (node (lf 368681) (lf 7315497035) (lf 64329148424243) (lf 105563719991326)) (node (lf 3288719403) (lf 6241820755) (lf 2040001) (lf 131955757547606))) (node (node (lf 1466519) (lf 66524816023577) (lf 121510733455517) (lf 3162443)) (node (lf 12550660251) (lf 178126521466952) (lf 7181459531) (lf 1294366)) (node (lf 100067236446375) (lf 5436465227) (lf 66528306159669) (lf 131953073193006)) (node (lf 35737416622121) (lf 48934106587159) (lf 3547567) (lf 138553498501216))) (node (node (lf 47830836387863) (lf 33539064487963) (lf 1585320401323032608) (lf 3490139)) (node (lf 1302559) (lf 1646665) (lf 139104127639757) (lf 86871619387416)) (node (lf 12416524425) (lf 53331750412365) (lf 66528305946681) (lf 117660227125306)) (node (lf 102816619602099) (lf 53332287348809) (lf 3359007) (lf 102816619602099)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 9150593986187708924056) (lf 3309875)) (node (lf 48932092846101) (lf 68723570860061) (lf 13208337187768711561254) (lf 3342701)) (node (lf 53328528777241) (lf 58829979607051) (lf 7584194609) (lf 113260167282716)) (node (lf 7315234829) (lf 133605092925651) (lf 16980549821) (lf 119860592590926))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 53332555816989) (lf 3522881)) (node (lf 50031738724379) (lf 35738222010417) (lf 132506789404873) (lf 3539321)) (node (lf 1482921) (lf 7315628109) (lf 1666395641519685682) (lf 123155906297886)) (node (lf 3154468903) (lf 5973385237) (lf 1135043461647171776) (lf 123159932829786))) (node (node (lf 1728691) (lf 136901614297269) (lf 123709890928797) (lf 3244369)) (node (lf 981886983952629915) (lf 14228750536) (lf 129758144512202) (lf 1572928)) (node (lf 3825541159) (lf 5302214671) (lf 13724918087124272185396) (lf 105565330604086)) (node (lf 11216124826914795126824) (lf 1540279456911376406) (lf 3178773) (lf 136354877866086))) (node (node (lf 47830836371463) (lf 1414162721943142426) (lf 15101304993) (lf 3375457)) (node (lf 1288047087694561294) (lf 5973352521) (lf 1135037413930401964) (lf 105563317338136)) (node (lf 32438747504683) (lf 12396716465226540220488) (lf 1693419987324829752) (lf 128655343566906)) (node (lf 133603213615283) (lf 66526426882073) (lf 3522847) (lf 133603213615283)))) (node (node (node (lf 4765048839) (lf 16443220149) (lf 1558296054712647706) (lf 3506487)) (node (lf 119307817394327) (lf 106115557187765) (lf 127008828350631) (lf 3391859)) (node (lf 106113677910173) (lf 129207314784459) (lf 16175177961) (lf 126454307012636)) (node (lf 15906218155) (lf 16309199059) (lf 139104127525053) (lf 131955220676686))) (node (node (lf 113811198828687) (lf 35737953558569) (lf 68725987057749) (lf 3227973)) (node (lf 50031738707979) (lf 1441187618644951072) (lf 1117020816129196200) (lf 3391869)) (node (lf 30239724216359) (lf 15906480331) (lf 134156727894226) (lf 133051511095326)) (node (lf 97318524510351) (lf 14832804051) (lf 3227907) (lf 133055537627226))) (node (node (lf 10537345173) (lf 136901614297257) (lf 9298167940976811344076) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 12027736546106405347334) (lf 129207784521898) (lf 1835104)) (node (lf 7046897705) (lf 114912858300559) (lf 139104664576213) (lf 123157516910646)) (node (lf 132503030849705) (lf 118761685926086) (lf 3375385) (lf 136355146301546))) (node (node (lf 10256777044238889312262) (lf 102816351084699) (lf 194620672491619) (lf 3514795)) (node (lf 87971601793174) (lf 7047028745) (lf 925775) (lf 123155503644696)) (node (lf 129205167038635) (lf 132505178595529) (lf 16712016057) (lf 138550948364346)) (node (lf 16308953267) (lf 66526963769369) (lf 3260709) (lf 16308953267)))) (node (node (node (lf 1812062219) (lf 1396146674501828630) (lf 120960977617098) (lf 3440955)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 127558852591782) (lf 3309941)) (node (lf 106113677893785) (lf 128657491853515) (lf 16175145137) (lf 136349911810076)) (node (lf 15906349229) (lf 16309248211) (lf 2072801) (lf 119861129461846))) (node (node (lf 1269909) (lf 66524279136281) (lf 123709890978005) (lf 3162439)) (node (lf 120407194837147) (lf 12953526433) (lf 7315742795) (lf 3539325)) (node (lf 100617059377319) (lf 15906611405) (lf 133605831098546) (lf 117659421818926)) (node (lf 96768768655502) (lf 14564368533) (lf 3326211) (lf 128657893703776))) (node (node (lf 117108525703317) (lf 106115288604825) (lf 53332555800609) (lf 3539287)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 68726792233005) (lf 1982578)) (node (lf 15637749927) (lf 114363102478478) (lf 1135041812513849524) (lf 136351656640566)) (node (lf 63225878470707) (lf 118761685827734) (lf 3375389) (lf 138554572243056))) (node (node (lf 100615985504407) (lf 102816283967642) (lf 16242262243) (lf 3309923)) (node (lf 1318945) (lf 13490512009) (lf 876591) (lf 133051108442136)) (node (lf 128655344107691) (lf 1728595) (lf 2072701) (lf 123158187999296)) (node (lf 7852171315) (lf 119311441764505) (lf 3309863) (lf 7852171315))))) (node (node (node (node (lf 1006706695) (lf 12416622771) (lf 136903762043033) (lf 3211569)) (node (lf 14429905047) (lf 68723839311931) (lf 7047274535) (lf 3342697)) (node (lf 53328528793625) (lf 14564270217) (lf 1974385) (lf 100066027552796)) (node (lf 3288702989) (lf 1522279351986061395) (lf 1711436585126035516) (lf 136352327729216))) (node (node (lf 5033517067) (lf 101167352135846) (lf 53332555817045) (lf 3408193)) (node (lf 1269787) (lf 106115557073053) (lf 66528037642313) (lf 3424633)) (node (lf 434221) (lf 6241787981) (lf 63228563054643) (lf 113260301500446)) (node (lf 26941189316623) (lf 7852433491) (lf 1974497) (lf 133055269191766))) (node (node (lf 1728663) (lf 66524279021593) (lf 139103053766861) (lf 3342667)) (node (lf 14698143899) (lf 1679561) (lf 130307900334251) (lf 1425454)) (node (lf 126455515512999) (lf 5436465223) (lf 68727329415221) (lf 136351119769646)) (node (lf 62126769446959) (lf 1540279456911474758) (lf 3383707) (lf 128658296356966))) (node (node (lf 30238247673863) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3539291)) (node (lf 17044242358287) (lf 5436416071) (lf 139104127639725) (lf 95667712540696)) (node (lf 15637881001) (lf 53331750412361) (lf 1693419988130267224) (lf 119859250413626)) (node (lf 12282405043) (lf 66526963769431) (lf 3408159) (lf 12282405043)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 1794139) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 68723839311925) (lf 128108608643271) (lf 3285391)) (node (lf 53330676293661) (lf 12175328513094859710474) (lf 7584161873) (lf 117658213859356)) (node (lf 11879686315) (lf 14430150867) (lf 16980484285) (lf 123159127523406))) (node (node (lf 43432789794823) (lf 1515577) (lf 68725718605909) (lf 3547567)) (node (lf 32437673615371) (lf 1441187618913452080) (lf 132506789404841) (lf 3187075)) (node (lf 1482925) (lf 7315496973) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 3154468879) (lf 6241820693) (lf 3162371) (lf 126458467762266))) (node (node (lf 945853788618670228) (lf 106115288719529) (lf 123709890863261) (lf 3162451)) (node (lf 1286173) (lf 1630279) (lf 129758144512170) (lf 1687630)) (node (lf 7046766631) (lf 5302181903) (lf 13724936101522781667380) (lf 113261912113206)) (node (lf 106114751783085) (lf 1540278906820018198) (lf 3277077) (lf 138553901154406))) (node (node (lf 47832447049751) (lf 103916399648939) (lf 15101272225) (lf 3408225)) (node (lf 1288046537603203086) (lf 7047094345) (lf 1135039063399170220) (lf 113259898847256)) (node (lf 10994736874783114616842) (lf 123709085573325) (lf 16712114393) (lf 131953878499386)) (node (lf 16308936883) (lf 66526963769429) (lf 3178789) (lf 16308936883)))) (node (node (node (lf 1188989886728839174) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3522871)) (node (lf 119307817394325) (lf 106115557187757) (lf 127558852821190) (lf 3424627)) (node (lf 123705863954589) (lf 129207314800843) (lf 16175177937) (lf 128653330300956)) (node (lf 12685025453) (lf 133605361377491) (lf 1139544861982818492) (lf 133054732320846))) (node (node (lf 11678236815) (lf 35737953558553) (lf 68725987057741) (lf 3260741)) (node (lf 10404369013426366930954) (lf 12953559225) (lf 1117024664621220008) (lf 3416479)) (node (lf 56628540153895) (lf 13758980237) (lf 134156727894194) (lf 136350046027806)) (node (lf 96218744414351) (lf 16443416787) (lf 3260675) (lf 136354072559706))) (node (node (lf 14295441557) (lf 136901614297241) (lf 9298167940976408625308) (lf 3408215)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 1941613) (lf 1884262)) (node (lf 11879653543) (lf 114912858267791) (lf 139104664576181) (lf 126456051843126)) (node (lf 132504104607919) (lf 972895731106496662) (lf 3490073) (lf 138554169589866))) (node (node (lf 10671562903) (lf 103366643826858) (lf 133606435250403) (lf 3539297)) (node (lf 87971601793166) (lf 14027399367) (lf 925743) (lf 126454038577176)) (node (lf 129205167055019) (lf 132506252353743) (lf 16711884985) (lf 113262583201856)) (node (lf 16308986035) (lf 66526426767385) (lf 3309861) (lf 16308986035)))) (node (node (node (lf 2885804043) (lf 1396146674501730326) (lf 120960977617050) (lf 3506491)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 127008761233574) (lf 3342709)) (node (lf 123705863938201) (lf 1679437) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 15906218125) (lf 1089990970954121427) (lf 2072769) (lf 123159664394326))) (node (node (lf 1466517) (lf 35737953542169) (lf 123709890977997) (lf 3211591)) (node (lf 12550643867) (lf 12953460897) (lf 7315742763) (lf 3383707)) (node (lf 127005338443943) (lf 14832738445) (lf 2007157) (lf 123156980039726)) (node (lf 96218677297294) (lf 16443482325) (lf 3350935) (lf 131956428636256))) (node (node (lf 954862087519273109) (lf 9150449853405433594024) (lf 53332287299617) (lf 3359067)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 13429734148749316948012) (lf 2031736)) (node (lf 12416589993) (lf 114363102445710) (lf 1135043461982617780) (lf 138550679928886)) (node (lf 1378133375436881971) (lf 118211594469526) (lf 3391773) (lf 138554706460786))) (node (node (lf 118208171548823) (lf 1548349) (lf 1892455) (lf 3342691)) (node (lf 18144022470681) (lf 14564335817) (lf 843855) (lf 136349643374616)) (node (lf 1417261) (lf 50033618231379) (lf 68727329235005) (lf 126456722931776)) (node (lf 3825639445) (lf 123709622509769) (lf 3326247) (lf 3825639445))))) (node (node (node (node (lf 2617319431) (lf 12685058227) (lf 9150593986187843240136) (lf 3162419)) (node (lf 118209782210711) (lf 68723570860085) (lf 6913024071) (lf 3244397)) (node (lf 53330676293663) (lf 15638012041) (lf 7584194665) (lf 102265050841116)) (node (lf 7315267629) (lf 1522279352254496851) (lf 16980549869) (lf 138551351017536))) (node (node (lf 13691617421) (lf 101167352135830) (lf 53332555817037) (lf 3440961)) (node (lf 32437673631771) (lf 9298023808193998979228) (lf 13282160193960348811304) (lf 3449251)) (node (lf 160532187676712) (lf 7315529805) (lf 1666395641519816786) (lf 117658348077086)) (node (lf 3288719399) (lf 6241853525) (lf 1974465) (lf 136353804124246))) (node (node (lf 1466523) (lf 106115288719541) (lf 121510733389981) (lf 3359055)) (node (lf 120409073901723) (lf 1745097) (lf 130307900137643) (lf 1490998)) (node (lf 126456052383911) (lf 5436465167) (lf 68727597867093) (lf 138550143057966)) (node (lf 62126769446957) (lf 12617969311018801217558) (lf 3211529) (lf 131956831289446))) (node (node (lf 47832447000599) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 3244381)) (node (lf 1288047087694594070) (lf 5973286983) (lf 130307900154029) (lf 100065759117336)) (node (lf 15637749897) (lf 62128917192783) (lf 1693419988130267192) (lf 123157785346106)) (node (lf 133602945179827) (lf 53332287348761) (lf 3440927) (lf 133602945179827)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 51133398278171) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 68723839311917) (lf 128108608643239) (lf 3309935)) (node (lf 53330676293657) (lf 120410416455883) (lf 7584161841) (lf 119857237147676)) (node (lf 12684992683) (lf 133605361361107) (lf 16980353213) (lf 126457662455886))) (node (node (lf 43433863667727) (lf 35737953558581) (lf 68725718605901) (lf 3178821)) (node (lf 50029859659787) (lf 1441187618913452064) (lf 136904835915977) (lf 3219847)) (node (lf 12081004712) (lf 14027432139) (lf 134706483716307) (lf 128653464518686)) (node (lf 3154436111) (lf 7852433429) (lf 3187075) (lf 128657491050586))) (node (node (lf 1243039680132481045) (lf 106115288719513) (lf 139103053717661) (lf 3277139)) (node (lf 51129237069845) (lf 47834058006599) (lf 1062978719843958954) (lf 1753174)) (node (lf 3825606697) (lf 12322785372643846045710) (lf 136905641320661) (lf 117659958689846)) (node (lf 132503030849709) (lf 119311441649815) (lf 3211543) (lf 131957099724906))) (node (node (lf 47832446984199) (lf 103916399648923) (lf 1013430876934635680) (lf 3440993)) (node (lf 88521357615255) (lf 5436416009) (lf 925803) (lf 117657945423896)) (node (lf 102816082665643) (lf 132505178595533) (lf 16712114361) (lf 133053390143546)) (node (lf 12550856883) (lf 66526426865689) (lf 3195173) (lf 12550856883)))) (node (node (node (lf 13423149193) (lf 1499191) (lf 1558295504352788506) (lf 3359035)) (node (lf 119309428007061) (lf 139101174472891) (lf 127558852821158) (lf 3506547)) (node (lf 106113677910169) (lf 119860593524939) (lf 16175177905) (lf 131951865233436)) (node (lf 15906250925) (lf 14698602707) (lf 2072825) (lf 136353267253326))) (node (node (lf 13825720463) (lf 66524816023607) (lf 68725987057693) (lf 3293509)) (node (lf 10671595675) (lf 12953559201) (lf 1925227) (lf 3441021)) (node (lf 30239724199943) (lf 14832771277) (lf 134156727763122) (lf 138549069316126)) (node (lf 96768768688294) (lf 14832836821) (lf 3285391) (lf 138553095848026))) (node (node (lf 12147990677) (lf 106115288703129) (lf 1843297) (lf 3424599)) (node (lf 103914654638229) (lf 127007486189767) (lf 68726792478765) (lf 1917034)) (node (lf 12416524455) (lf 113813078204559) (lf 134706483601589) (lf 128655075131446)) (node (lf 1080969475564863656) (lf 118761685926038) (lf 3522841) (lf 133057014022256))) (node (node (lf 12282175639) (lf 103366643826842) (lf 15705358563) (lf 3162467)) (node (lf 87971601760398) (lf 14564270279) (lf 876647) (lf 128653061865496)) (node (lf 102266259734699) (lf 1008921229322191048) (lf 136904835801273) (lf 117660629778496)) (node (lf 1482805) (lf 123709622509781) (lf 3326245) (lf 1482805)))) (node (node (node (lf 5033287691) (lf 1396146124410372118) (lf 120960977551514) (lf 3522875)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 1908841) (lf 3252619)) (node (lf 1008911880453079196) (lf 5436448843) (lf 1990771) (lf 100066161770526)) (node (lf 1433647) (lf 1744981) (lf 2040049) (lf 126458199326806))) (node (node (lf 1728661) (lf 66524816023605) (lf 123709890977949) (lf 3260743)) (node (lf 14698127515) (lf 869298094524989600) (lf 59930565173323) (lf 1245208)) (node (lf 127005875314855) (lf 15906480269) (lf 68727597867123) (lf 126455514972206)) (node (lf 1450033) (lf 14832803989) (lf 3449251) (lf 133055940280416))) (node (node (lf 1237015) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 3391835)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 132507057873101) (lf 2064508)) (node (lf 11879653513) (lf 113813011087502) (lf 2039929) (lf 105565599039546)) (node (lf 1378164161762459699) (lf 1777753) (lf 3490077) (lf 138555109113976))) (node (node (lf 118209782161559) (lf 35738222026805) (lf 7047274595) (lf 3359079)) (node (lf 35736342749213) (lf 15638077641) (lf 843823) (lf 138548666662936)) (node (lf 3288703019) (lf 63227757764691) (lf 1711436585663037532) (lf 128655746220096)) (node (lf 7852204085) (lf 123709622509721) (lf 3244331) (lf 7852204085))))) (node (node (node (node (lf 1543626759) (lf 16443154611) (lf 8265118743802991411352) (lf 3277107)) (node (lf 1253401) (lf 68723570860077) (lf 6912794663) (lf 3309933)) (node (lf 35736342732825) (lf 1663051) (lf 7584194641) (lf 105563585773596)) (node (lf 7315365933) (lf 120410953392339) (lf 16980549853) (lf 117661569302606))) (node (node (lf 1171471) (lf 101167352037526) (lf 68725987057755) (lf 3506497)) (node (lf 50029859676187) (lf 1581121) (lf 136905372803303) (lf 3506553)) (node (lf 1417385) (lf 5436448781) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 3288719375) (lf 7852466261) (lf 1843393) (lf 138552827412566))) (node (node (lf 1728667) (lf 101717107974297) (lf 139103053766813) (lf 3178833)) (node (lf 14698373275) (lf 1745101) (lf 129207851638955) (lf 1523770)) (node (lf 3288670247) (lf 5302214727) (lf 68727597867061) (lf 102266795671606)) (node (lf 62126769446953) (lf 1540279456911474710) (lf 3244303) (lf 133056342933606))) (node (node (lf 30238650327047) (lf 1414163272302936090) (lf 123709890961569) (lf 3318163)) (node (lf 1288047087694594062) (lf 7047028807) (lf 132507057627309) (lf 102264782405656)) (node (lf 1400875) (lf 62128917192781) (lf 1693419988130136120) (lf 126456320278586)) (node (lf 12550840499) (lf 66526426882121) (lf 3490079) (lf 12550840499)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 1558296054712647754) (lf 3424567)) (node (lf 84628054252200188107194376) (lf 68723839311901) (lf 128108608413863) (lf 3359091)) (node (lf 88521357631641) (lf 129206509478091) (lf 7583965233) (lf 123155772080156)) (node (lf 11611234445) (lf 14698586323) (lf 139104664395965) (lf 128656685744206))) (node (node (lf 9961593105863866925062) (lf 66524279136309) (lf 68725718605853) (lf 3195205)) (node (lf 50031738740763) (lf 1441187618913386528) (lf 136904835915945) (lf 3375485)) (node (lf 1368103) (lf 14832738507) (lf 134706483716275) (lf 131951999451166)) (node (lf 97318524510375) (lf 14564368595) (lf 3195139) (lf 131956025983066))) (node (node (lf 1243039680132513813) (lf 101717107875993) (lf 139103053652125) (lf 3342675)) (node (lf 51131384569883) (lf 43435608825863) (lf 129758144315562) (lf 1785946)) (node (lf 7046832169) (lf 114912858300615) (lf 136905641320629) (lf 119858981978166)) (node (lf 106114751783081) (lf 118211661586583) (lf 3277079) (lf 133056611369066))) (node (node (lf 10256632915856673923078) (lf 103916399583387) (lf 1859683) (lf 3490145)) (node (lf 720663361889681550) (lf 7047159881) (lf 925799) (lf 119856968712216)) (node (lf 129204361732267) (lf 123709085573321) (lf 16712016089) (lf 136351925076026)) (node (lf 133603213631667) (lf 66526963769417) (lf 3227941) (lf 133603213631667)))) (node (node (node (lf 1006739467) (lf 1396146674501828646) (lf 121510733439179) (lf 3391803)) (node (lf 119309428072601) (lf 103916399665309) (lf 1044962122311188646) (lf 3539315)) (node (lf 123705863954585) (lf 128656686547147) (lf 16175145169) (lf 133051376877596)) (node (lf 12684992653) (lf 16309215443) (lf 2072817) (lf 138552290541646))) (node (node (lf 1237141) (lf 66524279136297) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 102815008792731) (lf 12953526449) (lf 7315742819) (lf 3506557)) (node (lf 10847144907794660253702) (lf 15906513101) (lf 1099011914909499570) (lf 105564793733166)) (node (lf 96768768688270) (lf 16443449557) (lf 3293443) (lf 126458870415456))) (node (node (lf 99516339658901) (lf 136901614280857) (lf 53332555800657) (lf 3490135)) (node (lf 121508719763613) (lf 127008023060679) (lf 68727060930605) (lf 1966192)) (node (lf 11342766217) (lf 114363102478534) (lf 1135043461982863572) (lf 131953610063926)) (node (lf 1466419) (lf 972895731106496662) (lf 3244315) (lf 136355548954736))) (node (node (lf 14429659287) (lf 103366643761306) (lf 16242229475) (lf 3228003)) (node (lf 87421510402190) (lf 15638012103) (lf 876623) (lf 131951596797976)) (node (lf 128654538801323) (lf 1080987069898653896) (lf 1121530463204868280) (lf 119859653066816)) (node (lf 3825639475) (lf 136903762043093) (lf 3162407) (lf 3825639475)))) (node (node (node (lf 2885902347) (lf 101717107859607) (lf 120410617757850) (lf 3350935)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 66527500755017) (lf 3375481)) (node (lf 1008911880453062808) (lf 6241755211) (lf 64329148555315) (lf 102265185058846)) (node (lf 26941189349415) (lf 5973385299) (lf 2040033) (lf 128657222615126))) (node (node (lf 1269911) (lf 66524816023593) (lf 139103053766869) (lf 3342663)) (node (lf 120409073885339) (lf 630857) (lf 59930564976683) (lf 1277980)) (node (lf 127005875364007) (lf 1695823) (lf 66528306159701) (lf 128654538260526)) (node (lf 35737416622125) (lf 1761367) (lf 3514795) (lf 136354475212896))) (node (node (lf 30238650343447) (lf 1531963) (lf 1585320401323098144) (lf 3440987)) (node (lf 8117414155484147122316) (lf 126458200129735) (lf 132507057873069) (lf 85772107743256)) (node (lf 15637815465) (lf 1712209) (lf 66528306077785) (lf 113262180548666)) (node (lf 1378164162030895155) (lf 53332287348821) (lf 3522845) (lf 1378164162030895155))) (node (node (lf 12282224791) (lf 35738222026797) (lf 57731273482279) (lf 3211625)) (node (lf 53328528793629) (lf 14027399305) (lf 647215) (lf 86871887822876)) (node (lf 4094009387) (lf 63228026216531) (lf 1711436585663037500) (lf 131954281152576)) (node (lf 7852236853) (lf 136903762043081) (lf 3309867) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e36181c30d91 0x1f8627784f10f19 0xb223f1c4ef0da5 0xd6c18787e585f6) (w 0xbcc1ac47e786ba 0xe5c1e847e986ba 0x1fae18782c905a6 0x1cf63e284f30e79)) (q (w 0x1cf427784fd0e81 0x19f635d867c8e7b 0x18843f6c6bb0bc1 0xf523f8c0e50fdf) (w 0x132429687f380ee 0x154416982c9061e 0x1bca3fac3dd0b0a 0xfc437b47f787e2))) (q (q (w 0x3923fcc7d70f76 0x170431447fb815e 0x1af23fec2b10c53 0x1fdc3db47ff87e2) (w 0x16fc31347f78f92 0x1fda400c5e70562 0xb643fa87f909de 0x1fd62cc85970b2a)) (q (w 0x1894401c6a50d45 0x1ffe3ff86da900b 0xf4429687eb0991 0x15442c283dd0fea) (w 0x201e05787648feb 0x1b42404c4730925 0x1dc1ed480b8b32 0x100620082c8901b)))) (q (q (q (w 0x14b4264830f0fd6 0x1fae2a88585101a 0x159c07487ed0d3d 0x203e352866c901b) (w 0x159c23188118d46 0x205608284629027 0x205e3d580af0ecd 0xf6c40cc0410a71)) (q (w 0x1fb4334481b872e 0x159a40fc0e9103b 0x13bc3eb8757046a 0x3a42f085c30d3e) (w 0x13bc3974821820a 0x1a7a410c8211047 0x90440648258d76 0x1f24379872b021a))) (q (q (w 0x9c04080831042 0xf441ed87e700ba 0x202c40d84730a5a 0x165c2ca853b0fd6) (w 0x19a23f3c7f50aa2 0x13bc3eb47eb8d76 0x202e35d86148feb 0x206e133880d8cd2)) (q (w 0x1b4c410c4ef0dad 0xb64414c597104f 0x20b60b9873c9057 0x554096816f0285) (w 0x1eda417c229044a 0x1f9a418c7bb09de 0x7c40a047e79056 0x124c0ac812d02de))))) (q (q (q (q (w 0x1ce2415c2d50936 0x564096816f09e6 0x1ce616a849b0926 0x1ce4419c4ef0f39) (w 0x132c2cb87a10aa6 0x13242a8830f0592 0x182a39cc5850fce 0xc4c20c4825904a)) (q (w 0x1ce42398832906b 0x1ce62cb87e70f42 0x12ca3f3c22b0449 0x564259483385fa) (w 0x1ce639c86d4906f 0xd6c41cc32d0fc9 0x1d40f882249077 0x14e42488228907b))) (q (q (w 0x1fa416f483f83e2 0x17042f4484186ba 0x210e0b981ba8bd3 0xc4c20c852d0991) (w 0x9ca422c5870b0a 0x70c380484783de 0x39c15882ad019e 0x191c2e7836900de)) (q (w 0x18e431e85ad0b6a 0x117c00782d10646 0xf8c23183c3078e 0x1cec0e182b080df) (w 0x10a438a40cf8f76 0x1bc06745cf8f5e 0x178432886250cda 0x1a7c35185c30b7a)))) (q (q (q (w 0x13cc3a1406f8aca 0x26c07c806f0fae 0x894115825d010e 0x9c0a080df042a) (w 0x4b41ad816f031e 0xde4021803d008e 0x56417e83050602 0x124c24d8539093a)) (q (w 0xb2417082d51056 0x11ec23984c9061e 0x165c2ca833f0a76 0x16242c3859b0b32) (w 0x1be2c285530aa2 0x33e03a81f1105d 0x1bc2cb87e30f89 0x1d5c06786f68c7b))) (q (q (w 0x165c120823509de 0x1fd431e806f0aa6 0x33e31e85970b2a 0x191e2cb85950fe9) (w 0x1fea380c5971059 0x1fd6082874380d6 0x99c415c2810e29 0xf22416c0a3016a)) (q (w 0x3dc02e821b090e 0x1fd43978031105a 0x1cbc08687fa890f 0x17403a807f0dee) (w 0x121c3ab81f1105e 0x59c3d7876b0e7a 0x3d401f80f2890f 0x1c042778486905b)))))) (q (q (q (q (q (w 0x178430586150ca2 0xf8c2b3869f0b86 0x165c29d80cf0c8e 0x18f403788450aa6) (w 0x7cc060827480df 0x1bc27787ba819f 0x1be31e85990b2e 0x6dc0dd81530289)) (q (w 0xac230ac031090f 0x16f407c863d8c4a 0x6dc351882d037a 0x8ac0a185670062) (w 0x1fc114822502aa 0x191c30a873c8c8f 0x14ec3f187d707c6 0x16642cb85951062))) (q (q (w 0x191e03a82248c2b 0x1f22380c05d0449 0x6f431e482d89de 0x50c35181b70b7a) (w 0x89411581550ace 0x1d5c02e80270452 0xf8c3fa80e501ce 0x1d5a31ec0af020a)) (q (w 0x90411a86f70c8e 0x170c34f85670456 0x1cbc1f1863d0bc2 0x20c43f187d70f5e) (w 0x1b1c2cc85970b2a 0x11cc29782730c2a 0x162429d806f0996 0x1b5442285850e72)))) (q (q (q (w 0x1f12037c59b0d92 0x106a297c4ed09ea 0x2bc07345e18186 0xd7231ec1050c2b) (w 0x58c11146479076 0x1b42351c13d0932 0x1aac3024739820a 0x4940ee85eb0c0b)) (q (w 0x1fd611a82168fc7 0x20be17b848f0961 0x156a41dc2830555 0xdb41644845841a) (w 0x3a2424c2f305ba 0x1882425c10300be 0xab4131884d9016 0x1de2427c1050506))) (q (q (w 0x20e208dc1190236 0x1a743184839875e 0x10de21b82c10cca 0x3a2332c13f0929) (w 0x4b2428c2af0fde 0x1acc335485384aa 0x1ec07a48558d62 0x216601880f290af)) (q (w 0x19ba42dc5c30d5d 0x2176313866f8ce2 0x16f4307485f88c2 0x1182307c21b0b7b) (w 0x1acc3114861903a 0x219615788638d62 0x19a4433c6bb0cb5 0x21ae2df861a90d3))))) (q (q (q (q (w 0x178c30bc6b30c2d 0x21ae435866090db 0x21be05d80bd0ec5 0x1f02438c8670d5d) (w 0x217c1574873888e 0x172c34585f090eb 0x18da026c04d024a 0x17d416088778b76)) (q (w 0x21ee1b782c890f3 0x21ea43ec2d906ad 0x964429487b8876 0x10061fc840084b3) (w 0x1cea429c39307a1 0xb2243fc78b0062 0x1aec305488186d6 0x221640285669107))) (q (q (w 0x86c443c8830c41 0x222e0eb82649113 0x86c446c5bf0c21 0x1a9432a488f8bce) (w 0xf24449c5e51123 0x194635d8650912b 0x16f42f248978d3e 0x179c446821c9133)) (q (w 0x227609f82289137 0x1d62221c4430591 0x227e3a8874d07c6 0x1ac2450c6510cd1) (w 0x16fc2f346b18d66 0x1de411a87be8b7f 0xc40db45e78ea2 0x77c2da86069147)))) (q (q (q (w 0x18b416045b58be2 0x1cbc27887228be3 0x13cc27e84a4914b 0x1dfc2788772914f) (w 0x4942dd85f49153 0xb040fd86370b77 0x22ae03980f08beb 0x217415748ad8182)) (q (w 0x22c61ca83d4915f 0x3da459c173099d 0x185c30648b58062 0x22e623984ca916f) (w 0x1b8e37180310dd5 0x1972322c6bb0c89 0x22f632988bb8d66 0x1f6245fc4730a71))) (q (q (w 0x1262460c7cb094e 0x3a2461c13b0956 0x13b439648c5912a 0x4fc24c48c78e5e) (w 0x232e09f81ba9193 0x233639584fb0e45 0x233e39184f70e59 0x234614182810e35)) (q (w 0x234e3b382810e21 0x2356389828f0fa5 0x1cdc46bc4ff0ee5 0x236640080e88e6f) (w 0x236e3c384fb0f39 0x237638780a70f51 0xc3c0b784e50999 0xdb4273851a899b))))))) (q (q (q (q (q (q (w 0x237e1c583d489cf 0x13bc3e648e187f2 0x7b411248e389ea 0xcb41bb48e580ea) (w 0x239e1ad835d05f6 0x1d063e684f90e81 0x1d0427984ed0e7d 0x1d0627c87b88e7f)) (q (w 0x10bc3d4473b8e76 0x133a474c70f0f82 0x9da475c18d0332 0x1a4a476c273008a) (w 0xcb418c46938d4a 0x23be1ad835d0d4b 0x188435dc6bb0d1d 0x23ce08780f091e3))) (q (q (w 0x106c20f832f062d 0x23d60f68274862f 0x23de2c088630559 0x23e634886b30c19) (w 0x1192347c85b0d1d 0xd7c1ad44659022 0x80c104827490b7 0x23f635886a091f7)) (q (w 0x99247fc18b0259 0x4b2480c2ad109a 0x6e40dd816d02b6 0x9e40c681769207) (w 0x1aac2d5490584ea 0x49400085eb120f 0x242e29f85669213 0x1cca486c3f10acd)))) (q (q (q (w 0x1acc348490f8a7a 0x244635d869e8d23 0x1df2181c3030029 0x1cd2489c7d1046a) (w 0x75c110490f921e 0x16b42d58000922b 0x16b629e85288b57 0x245e10d88250ad1)) (q (w 0x4b248cc18b02f1 0x24640dc491b83a2 0xec422949198376 0x247e06b811e923b) (w 0x1bea490c2970259 0x99a491c233046a 0xdc41644925909a 0x17062e0861c924f))) (q (q (w 0x243230ec53d0b01 0xfc4232890d8472 0x24a640586ae88cb 0x15a2495c31306b9) (w 0x59c0dd492d9022 0x8d4390492f825e 0x10fe21f84429263 0xe5420f44438832)) (q (w 0x10c0784933818e 0x100403b83d2926b 0x24de063841a87a7 0x24e60c68193036d) (w 0x99249dc153036d 0x1aac325493d83b2 0x24fe01886c28c97 0x1e5a320c6ab0c81))))) (q (q (q (q (w 0x30c3d949418a7a 0x21ee21c887a9287 0x1b5a24bc49d092d 0x156c29949458386) (w 0x252602185e0928f 0xb224a5c2390f05 0xf6c1ea82d307ea 0xf5417a82dc929b)) (q (w 0xb4c1ec42dd87b6 0x83412e494f87f6 0x254e1c9841e92a3 0xd72233c46707a9) (w 0xb4c164495585b2 0x256621d82c892af 0xb224adc2890e0d 0xc41ac495d876a))) (q (q (w 0x2586169835692bf 0x752233c4670835 0x20e41ec49638256 0xfd41fd82c89073) (w 0x259623580f087eb 0x25624b3c12704b9 0xfa42b349698872 0x11a623480f292d7)) (q (w 0xd721b7c36f1101 0x5540a148818062 0x25b61148143844a 0x170e2e186af0b05) (w 0xb0400089070c59 0x241e108855a8c5b 0x7bc114458f8b1e 0x25c60f7827892df)))) (q (q (q (w 0xb6a43cc8790249 0x22bc22f497385ea 0x25d60aa812c915f 0x14c24bbc39307a9) (w 0xe361c6841b0776 0xd5a4bcc1171159 0xbd41ea497b8626 0x16d4092497d87b6)) (q (w 0x25fe1db855a8b6b 0xeb4195818910f1 0x16042c1823d047e 0x1abc15680d101a6) (w 0x117a0c4c6210bb2 0xcbc20d432b903a 0x18407245d9883e 0x260e0f785389303))) (q (q (w 0x178a4c2c49108ed 0x29c0c449878d66 0x12620c4c0fd051e 0x3a24c4c2fd05e6) (w 0xab24c5c2191132 0x2214156498d851e 0x263e0628274910b 0x170e20785c30cb5)) (q (w 0x196e1e488a108c5 0x1fec32ec9870cb9 0x9ca4c3c0af0826 0x118a4c8c2070422) (w 0x2940724993903a 0x1841f28894932b 0xe1c18a49979302 0xb641ed49998592)))))) (q (q (q (q (q (w 0x267621384129337 0xa9249dc93b0375 0x117a4cfc5a70b32 0x2686208886990d2) (w 0x190a4d1c1610029 0x418585b90c3e 0x269e27084c8934b 0x195a4d4c1ef0a65)) (q (w 0x226410c488d911a 0x1954407845e9357 0x203e4c980e48cab 0x1ac44ac89501c9) (w 0x4f42558494935b 0x26c61b18462935f 0xb024d9c19102e9 0x1fac30546378c6e))) (q (q (w 0x1fae43185828c17 0x26d6275819109a1 0x263232bc6710cad 0x184a4dbc6730c52) (w 0xd7c1ab46138c56 0x26ee14482649373 0x39a4dec12b09d5 0x3924dfc461103a)) (q (w 0x199c34c49c180d6 0x270e160854b0c6a 0x27163368891078d 0xb024e3c0430449) (w 0x20dc24d46318c62 0x10ec20c48378926 0x2bc20949c98622 0x18d631a82c09397)))) (q (q (q (w 0x14c429c82070ab5 0xb0443b85fa840f 0x21de40885628bf7 0x19824e6c6990a91) (w 0x1ac10c46618ce2 0x26de4db845e939f 0x118a4e8c3150991 0xb641e849d386be)) (q (w 0x275e02083d493ab 0x22124ecc9290b01 0xeec2c749db8482 0x238603b88e08b1f) (w 0x22dbc5b70001 0x16bc00045b98b72 0x16c62d880008b5f 0x492000c5b30001))) (q (q (w 0x17b409245b38bd6 0x17b62f781248bd7 0xb02092c5f30249 0x18cc16045ef8c5e) (w 0x140634685008583 0x174a2edc6b30bb5 0x19c42ee45d38ce2 0x175631585d48bbb)) (q (w 0x19d22efc62b0bbd 0x1aac31c45f38d56 0x17de35585f68c57 0x17aa2d7c6ad0b5d) (w 0x1ab42f745eb8d5a 0x18be34e86768bdf 0x17b22d8c69d0b61 0x1a7431845ed8d3a))))) (q (q (q (q (w 0x634580008c63 0x16da160c68b0581 0x199c31a45b78cce 0x180630f86008c67) (w 0x20ba2dcc61f0b71 0x40c4cb461f82b2 0x18e62a7812c8c6b 0xab2333c0a91375)) (q (w 0x128443c46718502 0x19de2158675893e 0x2412345c04312d9 0x16dc304468d808e) (w 0x159c44b83c68c13 0x1aae40185688d3b 0x14e2356c0a71381 0x10521d9c5330766))) (q (q (w 0x1a42dc46b38cba 0xa342dd482f81d2 0x265e2dc867a90f3 0x26ee15888050ad1) (w 0x12624eec3790a69 0x277e165849d025e 0x27860f8807f0449 0x10424f1c1d70fcd)) (q (w 0x19434e49e590e2 0x2a44f285808d3b 0x12f42be49e58512 0x12f6358840f0a4a) (w 0x160433385210821 0x2196432858093cf 0x27a629e842f051e 0x13224f5c19109d5)))) (q (q (q (w 0x1941e349ed936a 0x1c060eb870093df 0x1a1a34ec2390d39 0x61c4f8c4db0c66) (w 0x17ac33f84a493e7 0x265e4cb84708cff 0x10724fac4850a49 0x5404f49f78626)) (q (w 0x17ac30181c893f3 0x17ae21789e48393 0x27b2301c0a30839 0xde41ea49e58626) (w 0x10bc05489e693db 0x29c217841093cf 0x1a2e024868a93f7 0x12924fec6930cbd))) (q (q (w 0x1ec1ea415182a2 0x113422782c893ff 0x113e08682ac889b 0x28061ec804307a1) (w 0x124a501c68509b5 0x4b2502c2d70952 0x11cc5024a07849e 0x28262398206940b)) (q (w 0x152a505c4730991 0x14c2506c56903fa 0x158a507c5510712 0xb5c24c4a0d941a) (w 0x284e2a985329423 0x159a50ac3850785 0x14920a8c56302a2 0xc4426443818702)))))))) (q (q (q (q (q (q (q (w 0x215422f4a1789ba 0x117a50dc5811433 0x4da50ec2ad10ba 0xbdc24a4a1f8bf2) (w 0xa5413b4a218936 0x27164e2845e852b 0x12a511c86101c9 0x11c20e4a2580a2)) (q (w 0x28a60228224944f 0x106c29a80a31115 0x62621781889457 0x2802346c0490d19) (w 0x8244ba4a2d85ae 0x28be0f7822292eb 0x28c614c829d0259 0xb22519c22b0559))) (q (q (w 0x27aa220c4450882 0x111626484d10672 0x17f62f685fd02d5 0x21542c149eb82fa) (w 0xa2451bc461146b 0x50424a4a39886a 0x28f626e84c89477 0x28fe1ff83f70591)) (q (w 0x1f92256c4ad0925 0x10623f2c3b5066a 0xa0c1564a41944e 0x291605e841a9487) (w 0x269a523c283055d 0x18432d49a78622 0x7b41144a498206 0x293610885589497)))) (q (q (q (w 0x22ba527c48d044d 0x7840964a518506 0x15d62ba8a4e94a7 0xb22527c3990a71) (w 0x10843014a55866a 0x295e0f782748c07 0x296629880490a65 0x124a4f3c28913cd)) (q (w 0xebc41a4a5b85b2 0x297e18782c894bb 0x269431f82bf05a1 0x104400780210b72) (w 0xafe1e383c3081e 0x17c4530c6410615 0x27be1f289ee94c7 0x1072532c21104e9))) (q (q (w 0x3c1684a678882 0x15f2007c3c70786 0x29a629e85630a0a 0x280215fc37f057d) (w 0xed452e4a0185a6 0x29ae16a835694bb 0x19b4358880314d1 0xac2534c45d0cd6)) (q (w 0x892536c5690a1a 0x28f2537c52703ae 0x289c41a4a3d861e 0x204422f4a278626) (w 0x18ee2f7863a94e3 0x29ce0e281c70b75 0x142c2be88fd0ac5 0x29a629e8a690a0e))))) (q (q (q (q (w 0x1f8a53ac06b01d1 0xc1c1ac4a7783ee 0x273631989cc94f3 0x273253dc32f12b9) (w 0xf5253ec1ff074e 0x14c253fc3970106 0x29f42be454d8a9a 0x31c20f4a7d8b06)) (q (w 0xc3c1ab4a818732 0x249e1b689269507 0xf524b0c37112c1 0x1ff43394a85872e) (w 0x2a1e18c887c8ffb 0x101616182c70809 0x2a262c184d30a35 0x892545c1f304f1))) (q (q (w 0x219c15f4a8d908a 0xafe22f86690ca2 0x76a547c0ad14c5 0xc7454741db8c0e) (w 0x16c42e3802e951f 0x171e3198698805f 0x106a42dc2cb10b5 0xe645224a91871e)) (q (w 0xf6402189d49527 0xfc4cd49d585b2 0xc0441b4a95808e 0x21dc2314a978926) (w 0x12b616a84ac90ef 0x9254cc3370591 0x36e06d80dd032e 0xf0a0cbc37f078d)))) (q (q (q (w 0x14f44424a9b86fe 0x2a7e0f98274953b 0xf2a550c07f01e1 0xf42551c40f117a) (w 0x2a961c983d185a6 0x4b2553c05f1315 0x10d450d4aa98522 0x2ab650c857c9557)) (q (w 0x156a557c0a90821 0x1d2a2c2c585137a 0x29424dec75509ee 0x7ec0264a51884e) (w 0x5340c180890752 0xab415780d301a2 0xa0433986290bbe 0xc9c1d485f4809b))) (q (q (w 0x34c068814d0306 0x60e21a89b68113 0x7ee1478435115d 0x9e21d4c2410eb1) (w 0x217c52345df82e6 0x11cc26845f5884e 0x2ac61448582936f 0x2ace1ec83af0c8d)) (q (w 0x28723f5c7eb148d 0x248255ac3f10482 0x2ac2dc4ab78536 0x8f414582ac9573) (w 0xab40fe85809577 0x7042d941fd8516 0x24945234abd837e 0x2b42db4abf8506)))))) (q (q (q (q (q (w 0x112c22482c89583 0x9f411d82ac8893 0x6fc0e081248477 0x9dc10282789587) (w 0x2b1e21489a0958b 0x2b261db83af0a61 0x9da565c2830c39 0x11cc5644acd82e6)) (q (w 0x2b460e681b6959f 0x2b4e061807301ed 0x4b256ac42708b9 0x744d24ad78276) (w 0x261628e898495b3 0x256256dc4bb0afd 0x1844624959876a 0x2b7609d8494918b))) (q (q (w 0x2b7e05b811301e5 0xf0a570c03106b5 0x9ca571c415117a 0xcc418a4ae583d2) (w 0x2ba62688ae78996 0x3722e3c5c71419 0x512506c0550176 0x11cc4da4aeb82b2)) (q (w 0x157c2be49b59416 0x2bb609d81b48abf 0x39a554c2931551 0xa3c37f4aef814e) (w 0xdc61b8835695e3 0x245a579c03f07a9 0x124c24d849d025e 0x2446488852495eb)))) (q (q (q (w 0x2bde16483b50835 0x64c57cc2050549 0x222644482b095f7 0x107c20e83b114a9) (w 0x2204352835a94ab 0x20e641c835a8d4b 0xb72473c2d911cd 0xe4c29c4afd872a)) (q (w 0x2bde2ec8af695ff 0x2952580c13f044d 0x8cc44442f385e6 0x126c0ac81409113) (w 0x2acc1ed4b038926 0x242625089089567 0x26ce26889b30991 0x126a582c08101e1))) (q (q (w 0xbcc1ac4b0785b2 0xb5c16442f386ba 0x2c2e16c8b029613 0x133a294c1d90a51) (w 0xdda586c30709a6 0x76410b4b0f866a 0x255441c899a9623 0xb6424c483985b2)) (q (w 0xc0417b83d892ab 0x2c560cc84ea9627 0xf6c1ea82d715ed 0xb5e16b83d895ef) (w 0xf5258bc3dd07b1 0xed41ea4b198812 0x23443634b1b8716 0x30c02180f6963b))))) (q (q (q (q (w 0x29e61af8a78963f 0x14d247ec8fd0afd 0x14ec4424b218086 0x132c19884d09647) (w 0x1b2c01686c0964b 0x2c9e03583c6805b 0x1c22594c28f0e1d 0x2cae3af8723014a)) (q (w 0x132a596c43508bd 0x1ce43644b2f89be 0x2cce035898a9663 0x2c942658b1504ed) (w 0x2cd606188aa962b 0x4b259bc66f0d29 0x5b44764b3982da 0x23f647e85649677))) (q (q (w 0x2cf629983b31089 0x2cfe03980c101ed 0x2d061bf853d0bd5 0x2d0e4ff809701e9) (w 0x107a538ca710acd 0x288416d4b458092 0x2d26239849a968f 0x9ca5a5c4730929)) (q (w 0x5540da4b4d8412 0x2d460968b4f82b6 0x8a25a9c29d11d9 0x138c2654b55808a) (w 0x9da5abc16f09c7 0x4b45acc16d1272 0x2d361018b4c96b7 0x2d7621384290e35)))) (q (q (q (w 0x2d0a5afc0c10ec9 0x91c0964b4380f2 0x5b43614b61849e 0x916122812c96c7) (w 0x2d963d983f10ddd 0xb725b3c0b51609 0x3045824b69872e 0x2dae29e8a70960b)) (q (w 0x4b25b6c4271341 0x92c1224b6f91f6 0x1c3421a87b4848b 0x25043c94b5d96ba) (w 0x150433a87ca9283 0x14f436c4b718a7a 0x10413a4b738dba 0x2dde0ad88fe96eb))) (q (q (w 0x9232ac655032d 0x5cc574433b8676 0x2de60b984d095d3 0xc5a4eec53b13b9) (w 0x2d744744935926a 0x2a7c023853491d3 0x2df60e6812c96f7 0x66459d4b7f83a2)) (q (w 0x2cbe0b78b2e9703 0x11821bac2c706e9 0x5e45a74b8386ca 0x2fc20d4b85824e) (w 0x2e2618084b2970f 0x20225c5c4270e4d 0x12525c6c30105ea 0x12cc51d4b8f895e))))))) (q (q (q (q (q (q (w 0x2e46093816f1477 0xb2234ec3e90d39 0xd625c9c4dd0952 0xfa43784b958626) (w 0xf943df4b9787c6 0x1bb25cccb970df6 0x1b825cdc79b07e2 0x2d545504b9d87e2)) (q (w 0x2e6c3d24b5580fe 0xf943c347a59732 0xf9437a4b998dd6 0x1041114b9f8f72) (w 0x4b25d1c2271743 0xbfc00a4ba58272 0x2ea61b9802c974f 0x2eae0af81590371))) (q (q (w 0x2eb616183190fd1 0x2ebe210841b11d1 0x1b02321c6010c85 0x42c43a47398e72) (w 0xfec4ac4bb18502 0xb0c163840687f7 0x1ce639c86c8880f 0x28324accb971735)) (q (w 0xf945244a0d852e 0x7ee08581fa9493 0x2dc249ac0c31269 0xffc500453f8a7e) (w 0x2dc60f98b7a87ff 0x1a9255ac10d1569 0x2a402646a58062 0x251e1d98946809b)))) (q (q (q (w 0x106a5bdc28f11ed 0x2eac0964b978842 0x2ece18982f29737 0x14da5dac2050449) (w 0x2a8229bc53b06f2 0x7c41144bb7816a 0x2eb416f4bb980fe 0x1b0a352c6a5175b)) (q (w 0x28842594bbb836e 0x28a45504bbd892a 0x10a43674aa180fe 0x2f060ba84ca977f) (w 0x13aa5e1c2890c39 0x126a5e2c4cb164a 0x1fc5144b47968e 0x1e6a514c07f116a))) (q (q (w 0x1e6e3de87a9032e 0x6d23dec0350371 0x21c42c04bc782de 0xfc13a487193f6) (w 0x2f2e03e82249793 0xfd25e6c1ef1679 0x14f43ea444b8896 0x14f43ac47d58fb2)) (q (w 0x31c5a28274979f 0x2f460b988ec968b 0x294a5e9c3930a61 0x2f5613c82770536) (w 0xf541ed82f512b9 0x2f5e1f4819692bb 0x132a24bc2cb092d 0x8925eccbc5032a))))) (q (q (q (q (w 0x4fc1114bdb8106 0x2f7e1bc8b9697bb 0x1602347c68f0c39 0x18724eec41113ba) (w 0x2bb25f0c45f10aa 0x2f960b98be3839e 0x8e41f48065122d 0x2f9e0428b00922f)) (q (w 0x2d425f4c1d90431 0xa6413a4b51969a 0x299653289a897d7 0x1b8e27984f10dc5) (w 0x1f0a346c68d0a69 0x1c325f6c4fd09f2 0x1a4c2f24bef814a 0x2fbe0578bee97e3))) (q (q (w 0x2fce09781670369 0x1bb6035805f0dd9 0x2fd605480af0dfd 0x1d325fbc0a70e09) (w 0x1bb637686e500c2 0x1b523a6c1030da1 0x257420d4bf989f2 0x214a5fdc3930bb2)) (q (w 0x14d217bc2f70602 0xbdc16483bb0082 0xe4c20d85d917f6 0x2ff6035821a85ef) (w 0x138a5ffc1e91425 0x15b44d444e382e2 0x5c44234bcd979a 0x8cc08082ac9803)))) (q (q (q (w 0x132c28a8bd89807 0x99400f816a980b 0x2c841124c0784c6 0x1045904c0983e2) (w 0xcf619e84ea9643 0x302e3dc84ed0f75 0x1dfa294c37f0a51 0x1e3a3efc9450fbe)) (q (w 0x21c24a2c4ff09f2 0x14d2438c28f085e 0x1244eb4c0d83de 0x259e0958966981f) (w 0x18ca047c04f011d 0x9042274c118862 0x21e614588789827 0x18da60ac4a10391))) (q (q (w 0x26c260bc4330862 0x10cc60849b187de 0x30662558adc9823 0x306e05d81e704e9) (w 0x58c5d0cba11601 0x3076332813f177a 0x2ef260fc00d026d 0x1172610c4951756)) (q (w 0x8bc2dd455f8abe 0x2fc4fb422f846e 0x22ae05a88aa93ef 0x149a611c399126d) (w 0x16e460b4b37966e 0x309e263841e984b 0x16aa614c18513e1 0x4ec5c74c2b8156)))))) (q (q (q (q (q (w 0x280a616c473171f 0xc3c26745ed8bda 0x133a617c4dd1407 0x3ba26ec4dd0622) (w 0x104a077c073016a 0x277225fc583097e 0x18da4eec6b11176 0xfbc6124c319572)) (q (w 0x19c2d54c2580ce 0x1c174862c9867 0x16041938017075a 0x39c072845f08c2) (w 0x19bc35780d301a2 0x186c40585dd0b7e 0xa24052843504ca 0x2bc2138a22802f))) (q (q (w 0x34e2148aae81a3 0x1e72193c5f70b65 0x9c0db45dd89ea 0xc40774c358c2a) (w 0x1884405893c986f 0x1fa458783589873 0x30ee1878358961f 0x85a61ec5e90c29)) (q (w 0x16ca098c2370262 0x109c2c042379856 0x31062f98470987f 0x15042934c438b66) (w 0x311633c812508e2 0x2772623c6ed0e49 0x2bc4458427015e 0x31260b784ce9117)))) (q (q (q (w 0x62e0c58195099d 0x1a02625ca7704c5 0x1743fd4c4d9822 0x2e8609f8ba0989f) (w 0x202c3fd870104c9 0x2bc15786210fda 0x15a41d3854a8e03 0x824111454b8aca)) (q (w 0x6142f64c51840a 0x315609c8ba298a7 0x1c6a17fc2ff0135 0x1f0a62bc7170a7a) (w 0x1c0a471c52f11c6 0xdfc2d64c59846a 0x182630481de98b7 0x31763ee84270f65))) (q (q (w 0x1a7c156857b0acd 0x9e40c682a48af7 0x175c0594c5f84ea 0xc942c140b38b62) (w 0x16c61168ac30c66 0x1b0a2ebc1730d85 0x4bc0d18c618372 0x1b520d1c1bd004e)) (q (w 0x1ac3624c6382e6 0x319e21386ce98cb 0x1b0a634c1b50d85 0x26ac4e04c6b89f2) (w 0x139426749ab80d6 0x31b6147870889cb 0x13fc3e981730e89 0x2d64361474589ee))))) (q (q (q (q (w 0x31be3288b2696b3 0x196a638c32b14e9 0xb3616683e106c6 0x1eba639c9c10d89) (w 0xf8c36d4c7589da 0x13dc276879098ef 0x1b5a63dc6d518f3 0x1afa63ec6cb06ca)) (q (w 0x12bc24c4c7f886a 0x320e21386549903 0xea649183a90dc9 0x1b96491894b0dd1) (w 0xefc37680650dc1 0x321627b86f49297 0x232c3614c878dd6 0x280e2708a029913))) (q (q (w 0x1ab635684290655 0x1c603885af0b99 0x29d22d7c2cb1535 0x13cc3c845cd9126) (w 0x8d43624c8b89fe 0xab4647c6db191b 0x319e63386dc9923 0x2e2c39a4c9388c2)) (q (w 0xf7463886c49717 0x325627986d698e3 0x188413381a1055d 0x325e2f187ed0c2e) (w 0x2afa64cc4ff0d95 0x325c30a81a70356 0x1b0a0d5c283015e 0x1ac3a74abf9932)))) (q (q (q (w 0xc944f94c978f32 0x2ff24f9c57d0b02 0x32761588c9b910e 0x6943074c9f820a) (w 0x2bc3a3460f8bca 0x3761dd80dc9943 0x2f2a651cab9182d 0x262652c24703ca)) (q (w 0x42c35f4ca78082 0x8d41f185689953 0xed41de809a9957 0xc6e18d85ec995b) (w 0x1c62657c1e904e9 0x8d43ca4c5998b2 0x16404e4cb18e96 0x7641bf852a80b3))) (q (q (w 0x1f4c21387ac9967 0x32de05885b6996b 0x1c1a65cc0ff0e0d 0x28c413b4cbb8852) (w 0x2b41848414997b 0x32fe03586cc8613 0x330636080ff0d7d 0x330e3b886150e69)) (q (w 0x2652662c07d0d99 0x3fc3564cc781fe 0x332627e86d28d5b 0x332e08281030dd1) (w 0x3336082810d0dc1 0x1b7a667c1030d79 0x1bfa668c10301fe 0x42666886e10212))))))))) (q (q (q (q (q (q (q (q (w 0x334637583f10f29 0x334e3d980af0edd 0x117a66ac3f10edd 0x2efc35f47ff8ffe) (w 0x26dc0c88a0a977f 0x1bf41f887dc99af 0x335666a86e699b3 0x1e5a66dc4350e31)) (q (w 0x1b0266ec709086a 0x109c36e4ccf999e 0x1f6421a871499bf 0x1bf41f287a699c3) (w 0x336e66d87dc99c7 0x1f62672c0b704ed 0x224c3fd4ce789e6 0x109c15f4ce9832e))) (q (q (w 0x1eac3e587c719d7 0x1ffe63387fe99db 0x1ed2661ccc30f69 0x207a677c771015e) (w 0x67439e481f804e 0x33ce163840899e3 0xb6454b8a2d106d 0x33d616c83d8906f)) (q (w 0xf541ed82f50811 0x33e616c864699ef 0x33ee36a84ed0dad 0x325267ec0a70ec5) (w 0xa245f04cff8b4a 0x1b32681c4351a03 0x1fec3864d0598ee 0x1fa41bb4d07932a)))) (q (q (q (w 0x11162228a409a13 0x342e27e84ff19d9 0x343637b83e50f41 0x1c2a5cfcb9f0f3d) (w 0x2aba36fc6df07ca 0xcf2687c66710d6 0x6743ef419b8336 0x1f7e14b8c1a867b)) (q (w 0x252a60dc10f1155 0x43c077494b842a 0x2f260208bc881df 0x2ed2532c1e114c9) (w 0x7cc3464bb58412 0x5e07f80168d1b 0x60a688c4730a61 0xb141ba41838216))) (q (q (w 0x2b1e0548ac686eb 0x344e33185c104c9 0x12f268ac18104c5 0x1c6a25ec8bb0d22) (w 0x169c3684d178152 0x346e0e786c29a33 0x1d9268ec13f1779 0x1c3a3b0c76107c6)) (q (w 0x13ec3c84b419682 0x76a3f0c7e10f8a 0x2e8436141db8002 0x1f4c27a87ca9a3f) (w 0x1f3c27a87c69a43 0x17762ee879e8f9f 0x1e7e3db84fb0f15 0x315a691c4fb0f2d))))) (q (q (q (q (w 0x34962c1857f086a 0x1b42693c4fb0da5 0xf8c3d34d299982 0x13b436a47a78f82) (w 0x1da427a87669a57 0x1c4427a87129a5b 0x1eac27a87ac9a5f 0x3ee07d870e9a63)) (q (w 0x99a699c4270f55 0x106269ac1b702ce 0x29413244198726 0x34e616b82c89a6f) (w 0x2f0a4f6c3dd13d9 0x13dc3c64bc3885e 0x348e69187ca9a77 0x34f63b584ef0ecd))) (q (q (w 0x20d269fc16704c5 0x350e1bc8d418842 0x1f5c3d083e30f75 0x351e3b0876e9a8b) (w 0x1c9a6a4c4290f65 0x2f6a5facbf517de 0x33fc3614d4b83da 0x353e41687d69a9b)) (q (w 0x2f6a6a8c5a5104d 0x2e846a84d5383e2 0x12043554d559a9a 0x33da6abc5e50d57) (w 0x7c40418535076e 0x22c26acc39714fe 0x2ebc5384d5b8106 0x2c8406c853b0212)))) (q (q (q (w 0x1e94021803f006e 0x7c46ac8b550452 0xae411585a70b36 0x11e40c782b3049a) (w 0x4fc0da824502de 0x35346a88d1d056e 0x63e2d28d550496 0x1f5c125c4ed0fa1)) (q (w 0x9140b7818f049b 0x16946a8813f036a 0x34646aa82b71a9a 0x332c6668720831f) (w 0xace5328946848b 0x50e0f7814312dd 0x7b415bc08312d9 0x2d744688a1c8573))) (q (q (w 0x28a407b822b016a 0x30fa50ec0850062 0x111250cc4271432 0x12411444458626) (w 0x34760c786c894cb 0x27126a6c4290ca9 0x107c20e83790842 0x1ba403e88b0938b)) (q (w 0xf741f183f10d9a 0x354618989b29163 0xf741f183d50d99 0x32e665c87209aab) (w 0x356601f80471aa9 0x104c20883a314c5 0x298e1c485348747 0x5cc6aec1ed04f1)))))) (q (q (q (q (q (w 0xd6c33489d29abf 0x2b8c20a82cb10ce 0x29b24e9c841060e 0x19cc33686291006) (w 0x143c28589ba94db 0x1dda4ddca6d08c6 0x41437f4a6d9976 0x23d2085ccb90216)) (q (w 0xc0c04c4ae3853e 0x2ec0854303813a 0x32ee2e08d349973 0x34d64c08d570c69) (w 0x15a4003801d1211 0x200c31e87fb0826 0x9fc13e85e910ce 0x2ad433986690cda))) (q (q (w 0x242612080af08be 0x9a420a85230911 0xd6c0b383070596 0x68c1af81b706b2) (w 0x19bc1588463037a 0x18a42e088670cfa 0x15a4354869f0d4e 0x17540474489804e)) (q (w 0x118c40986730a82 0x17142e5801306d2 0x18c42f782c10c92 0x1c24484a1093e) (w 0x904057863d0ff6 0x4e4848423084a 0x23e2008a010591 0x1fc45a436991c2)))) (q (q (q (w 0x12860f88a4e8913 0x4e4105809504b9 0x354c53f82290096 0x25604181f1072e) (w 0x1df2105cbed0d85 0x1b72291c77b09ea 0x10a438845418b2e 0xf8c67682bf15c6)) (q (w 0x13fc27c879d0f8e 0x171636182b909fa 0x2a6c29284850f85 0x19ac32886bb097a) (w 0x14f41bf845f0cd2 0x177469087cf084e 0x17bc1f185dc8bdf 0x357c318c5970bdf))) (q (q (w 0x2daa324c5c5104e 0x19f669087cf084e 0x2806156827b11e9 0x12f4527c9f308c1) (w 0x34843e784270a7a 0x188c31386b10cde 0xf541bc85231402 0x19f41ee83eb07de)) (q (w 0x352c11580830a06 0x17146af86490b2e 0xaca25ec827031e 0x9e40b984750b2e) (w 0x13f43e542b383de 0x14ec1f18a190b8b 0x165c3618b210d9a 0x9ec15981430572))))) (q (q (q (q (w 0x209c25e81ef04ea 0x12ec2fe42b38d9e 0x2aec11f81851896 0x170435882ad0b06) (w 0x19ac52882830c52 0x109c22f85230ce6 0x12f610a83e31a42 0x6fc0d081c11895)) (q (w 0x17041418a47055a 0x13f4339877b0c52 0x1baa0dfc42708be 0xf8c685464989f6) (w 0x2b8e1418a189403 0x1f1c5b5c7cb0a7a 0x1b0c27e877b0ece 0x20c3458d549897))) (q (q (w 0x165c50086cd1896 0x12d40c782b30d86 0x1f2a500c8270416 0x85427e8767037e) (w 0x14742cb83e30d86 0xacc413818f0d9a 0x28040f882b71402 0xade3188826837f)) (q (w 0x200c54d84810ac5 0x117c334866d0ca2 0x1db43b8853d084e 0x1dca318c3e30ece) (w 0x28063cb894115c6 0x2bc35d890f0a49 0x2b8e22f89a10cd2 0x105423183071371)))) (q (q (q (w 0x178c3f688bb0cd2 0x2bc4e980270c2a 0xb2c2428ae31716 0x9c4e9448586fe) (w 0x109c5c58cc3015e 0x19442f4866908be 0x12242428a9b0cb2 0x18c41f184fb1402)) (q (w 0x63c366837f037e 0x2dac3bd49b98566 0x1b3431883e31372 0x2b624dcc2b3031e) (w 0x18544e585830642 0x219c35887fb00d2 0x19a433587310bd2 0x1e4c22f84890ce6))) (q (q (w 0x1f6c27d84270506 0x18c44dc87810f8e 0x1b3415b84b507c6 0x165c0c782b3037e) (w 0x8ac53742b7904e 0x200c2b1856708fa 0x11f6334866d0d76 0x26e6213853d08be)) (q (w 0x29be3b3876d0ee2 0x1fec003801d00e1 0x1e1466189cb1212 0x122423e853d121e) (w 0xefc10a84fb1402 0x219c33985e90106 0x1f2a038c45f0cd2 0x1ac4038877b1596))))))) (q (q (q (q (q (q (w 0x20c537845f0cd6 0xda44938c3a80e3 0x4c01386fd11c2 0x1c2009c5031986) (w 0xda2038c18f19be 0x2ad43c986f9147a 0x1f6c14184fb084e 0x1c43c087c70f9e)) (q (w 0x20c23b818f14de 0x6fc15b88271052 0x78c09640718566 0x73426f851a83c7) (w 0x13d41238769025a 0x11f63b38cd51092 0x109c29e828311ed 0x2b2e69085230f27))) (q (q (w 0x91c1b484cd0259 0x4b21b4c6e90ee6 0x1e4c66c8247165e 0xda611583f106d2) (w 0x13ec3bd87930f95 0x11dc0c78acb06d2 0x1ac454443698456 0xab40968623039a)) (q (w 0x21242138283048e 0xda43c087db0df2 0xf641f88827031e 0x165c115808307ba) (w 0x2f6c09c861f08fa 0xf641c5804914ca 0x20c03883dd1aaa 0x209c0df82b3056e)))) (q (q (q (w 0x9c183884080e3 0x17a443386151396 0x122433986690e42 0x13ec213877308be) (w 0x268215bc77b0f0a 0xa0c0588a190a6e 0x11d469084bd196a 0x28cc60443698a3a)) (q (w 0x2864339853b0c52 0xf66213828308be 0x12c29a80531089 0x1bf41bc8075107a) (w 0xf640f889091342 0x90469a4053815e 0x12f6359861488fb 0x274c2678027060e))) (q (q (w 0x4b41bc84df02de 0x144123824f0096 0x11f437e8075107a 0x1cd4057805311d2) (w 0xda41ec87970912 0x67422a84f509f6 0x1b1c0f882b70d9a 0x209c03885970566)) (q (w 0x1f2a029c18f037e 0x63c15b805307b2 0x1c436388270b2e 0x1b341f182b3037e) (w 0x63c0df8071012a 0x74409c81b480a7 0x14e02986ce80e3 0x7b402187e71539))))) (q (q (q (q (w 0x9ec68e841b0f9e 0x1f3a0dfc05311ea 0x6fc2108a1b0a7a 0x6fe69088f504f6) (w 0x286c210868b0835 0x13f43e342b38a7a 0x9ec2e286c30566 0x6fc6af86c311ea)) (q (w 0x2f8469041bf80a6 0x356c2ee42b38f9e 0x6fc1f183dd00a6 0xf8c27e879c856f) (w 0x357c0df86c30572 0x6fe4138597056e 0x13f427f8d510f19 0x6fc10586c308ee))) (q (q (w 0x356c366420b80a6 0x2ab215bc3dd07c6 0x132420e84d30842 0x13ec3b9831306d3) (w 0x1e1429e877b0a46 0xf6623b87811162 0x106c23ec049138d 0xacc54e84210456)) (q (w 0x34843e78d2d0506 0x1d9c27d875e8567 0x171627d86ca8a6f 0x1a04238891102a1) (w 0xb241708c110cf2 0x140c1bc85c5071e 0x14dc1418be10a7a 0x14dc1418be1172e)))) (q (q (q (w 0x12d429e83690626 0xacc23b86d9142e 0x10c532415187b2 0xbcc20f84d10366) (w 0x1f2c27d87970626 0xf6423b82b302a2 0x209c02981bf0416 0x165c02982b7031e)) (q (w 0xbe404f4151904e 0xe6420d409f85ea 0x1b0a0dfc05302a2 0xeec422420b9992) (w 0xace0f889e10a6a 0xbe6240834b0f19 0xbe404a83c911b5 0x894360805d01d2))) (q (q (w 0x11d42b188450626 0x14d429c853b0776 0x194440181f10566 0x19cc334866d0bd2) (w 0x107c0c7842108be 0x25602982b700a6 0x252159cd3b0f85 0x5440df820b0732)) (q (w 0x14e413859700a6 0x2f6a04ac92706ad 0x34c433e85ef0456 0x14c6ac8053008a) (w 0x1e1421a870682a3 0x14f44688aaa837f 0x348469685231a5e 0xadc06380bd0f9e)))))) (q (q (q (q (q (w 0x546029818f02a2 0x13441ed8355036d 0x2ba401f8047180a 0x2db217cc2b902e6) (w 0xafc3ce436986fe 0x13f427f87ab0f8e 0x104c69287b487b3 0x23b418384d304f6)) (q (w 0x1b0c0b984d10996 0x19ac43386b107b2 0x2ec5ae845f0cd2 0xf6623b84b50146) (w 0x6dc3f6802715dd 0x1b0c0de818902e6 0x30427e89e90e4a 0x1dd43ce87a30e16))) (q (q (w 0xf8c1f787990176 0x63c17c83d90f4e 0x14c23b815108aa 0x1f8a0c4c053018e) (w 0x199c558814d030a 0x1c5c5288abb131a 0x170435887810fb6 0x19cc335837f0c52)) (q (w 0xbe65ae845f1342 0xda63c083690f09 0x99c11f817d0fc5 0x18a42e082ad04ca) (w 0x117c5f085470ce6 0x294414184271432 0x9c61e865887b3 0x280424289d30786)))) (q (q (q (w 0x1f6c39a84fb06fe 0x2d41b483d90f96 0x1b34051863105f2 0xa0c3f3888485f3) (w 0x1ec43da87630a7a 0x85417c83698eee 0x63c0c4803f008a 0x26e43c242f980a6)) (q (w 0x29ba242c77b0f02 0x14fa1ecc21507b2 0x159c2b4842504fe 0x200c31089091826) (w 0x91c2f287ed0dfa 0x4e4065812d0026 0x8a406487350456 0x1b0c5978a1d044a))) (q (q (w 0x1f2c3ed877109fa 0x28c413848507b2 0xcfc022815108ee 0x11c01f82f905ba) (w 0xda4029818f0312 0x14c0c78045007e 0x4e0298d590312 0x1e1438381bf1a01)) (q (w 0x2aaa064c75d0f02 0x350450d42f9851e 0x1c1427d88d10e12 0x99a17cc2f90e22) (w 0x5c2e087e302fa 0x1cc43b68673047e 0xa3c59681fb0306 0xbe462b85470a7a))))) (q (q (q (q (w 0x59c40d845e85f3 0xc4c41a84d10842 0x1dc427d88d10f2e 0x2f406482f90f96) (w 0x11dc05180470186 0x5440c48013056e 0x4e029818f042a 0xacc27a84fb0f1d)) (q (w 0x1cac27a872c8193 0x62604f82de82a3 0xace022803f12d9 0x4e41385970025) (w 0xade02280470a71 0xb7e23a801300a6 0x146a159c2b300a5 0x137c40982f986be))) (q (q (w 0xb1409684b1039a 0x8ac10688450272 0x8941148d550a76 0x11401f80470a6a) (w 0x4c16f82b30b2e 0x1af2009c82700a6 0x1b2403c8053821a 0x63c39c80f901e2)) (q (w 0x1b22159c01308aa 0x1ce405a82df9952 0x4c22a818f0566 0x992159c6db0027) (w 0x189c30d82ad13c6 0xc4c52a897a86d3 0x12160dd86c287b3 0x253229fc55114c5)))) (q (q (q (w 0xdbe1b5836f0712 0x15460f883970a71 0x2bf22f7c3311481 0xe5449b461f8106) (w 0x19f647885248c63 0xfd2345c0a31279 0x2bcc20d46f9861a 0x1c5e18783f48e17)) (q (w 0x266a392c94b188d 0xfa4375472d80ba 0x1db608386be8e63 0x17823c0c0811509) (w 0x14f447b47938732 0x2c244294799851e 0xc6618c835c8f3b 0x1d223b6c76d0d79))) (q (q (w 0x345c3da47a38dca 0x1f0e0eb8d3e8f63 0x1f1e63c84f10f99 0x10423e6c0fd0d7d) (w 0x1fec32e87cf815e 0x206e1418ab48fcf 0x333c378874d0e51 0x1c9c08287768e9b)) (q (w 0x214e0e686c29093 0x1fc2458c23915e9 0x1b423f8cc0300be 0x13dc3be405380a6) (w 0x13dc3c448db8ee6 0x21243d449098f5a 0x1dcc27d877a9093 0x1e2427d87aa9223)))))))) (q (q (q (q (q (q (q (w 0x222e30b888a9297 0x167463d494d8bc6 0x26360eb826292db 0xd963c483650f5d) (w 0x21a608288691395 0x1de438780fd0e51 0x20641ea49b98216 0x1e2c27b87b89033)) (q (w 0x223e44780e4938f 0x1dfa4e9c0530d91 0xea4158482b9056 0x27a6578873493c7) (w 0x1b22500cc6d0f2d 0x168c3f04a1b8eda 0x1c244fd8722943b 0x1d7c27b876893f7))) (q (q (w 0x9d40f48b389467 0xec44ae41e984ee 0x29be05d8a5694c7 0x3202542c0bb153d) (w 0x17c35e4a898276 0xab413d88ec9557 0xa401585b8955b 0x2b6627887569597)) (q (w 0x3c2317c62f0d09 0x23643914685823e 0x1f343604ae38ee6 0x25064a087948f9b) (w 0x2bc63ca84f70fa1 0x2bce3cb84f70fa5 0x2bf65e189290ccd 0x112e224844b1459)))) (q (q (q (w 0xd261a48341137d 0x19a4073834508c1 0x104c33188670bd2 0x20c11443498692) (w 0x8ac0eb8900937f 0x240609f8b010452 0x1bb637687250e39 0x29620e9c1d30d85)) (q (w 0x224c1e546398c72 0x178c45d84108e4b 0x2bae57581b49613 0x1e5c3c4837f13f5) (w 0x1fec5fb49fb8f0e 0xc3443e4b3981ca 0x2e5e42e846296d7 0x2f0e30a87ef1485))) (q (q (w 0x11825fbc621148d 0x39a601c361084a 0xe843164c47814a 0xeae1d5862c8743) (w 0x60a625c3951335 0x2e9c04d4c578456 0x31b619b84ce974f 0x2ff2640c5e901d1)) (q (w 0x25ea654c5e50b7a 0x21e2661c2fb05ea 0x65c3bb4ccf828e 0x7b401f827899b3) (w 0x31c021831699bf 0x3406009878299db 0x2f5c29e889712d5 0x342e2b68534912f))))) (q (q (q (q (w 0x194e32988bb081d 0x126a68bc2510449 0x6344ba4d1d827e 0x25bc4b88a57044a) (w 0x137c58a497583de 0x91c1124b158996 0x34d605289aa9a4b 0xf2269dc1d91355)) (q (w 0xdfc20a4d3f911a 0x355e0e886c29a83 0x3566096816f15a1 0x1d22449c893078d) (w 0x99a6b0c6e900ca 0x1e8a6b1c1870302 0x199436143a98752 0x35965bf86c28f47))) (q (q (w 0x104225ec0af0979 0x2fbc3634d6786fe 0x35ae43682669ad3 0x2ce66838b390ec5) (w 0x1d4437888dd0fe1 0x13d43dc4d078ef2 0x1fc608087f09adb 0x5aa6b7ccb10ee5)) (q (w 0x8c18f830b0c86 0x9943e7841502fe 0x1a542e0866104d2 0x5fe057852b0d2e) (w 0xc7e63d84730fc1 0x107a321c42f13b9 0x109c22f4d718626 0x5b414988ec9ae7)))) (q (q (q (w 0x35d60a281b48527 0x258a6bbc1731559 0x53c33f49638252 0x27de22089f68cff) (w 0x35e62c184b90825 0x99c2698167099d 0x18da6bdc2891562 0x177a6bec3df07c2)) (q (w 0x22840cb4d7f8082 0x29ea6c0c3e508c6 0xbd61ac835b05ea 0x260a6c1c0fd0ce1) (w 0x28bc09f804308ea 0xdfc3294d8582e6 0x10bc38946539536 0x325c3934d878fa6))) (q (q (w 0x1d726c4ca9b0792 0x1daa6c5c76f046a 0x63a6c6c7af015e 0x332c3bc418f8b42) (w 0x363e00d85fc9997 0x185c3588adb04c5 0x364607486c095b7 0x364e35e82390db5)) (q (w 0x2fa26cac1d115d9 0x36661e48d97911a 0x221c5214d9b80ca 0xbec1bb4d9d97d2) (w 0xf2c1cf838485f7 0xd2c1e443778792 0xe1e1c38d38870b 0x210a1cfc3130fd1)))))) (q (q (q (q (q (w 0x34e60b981b702a6 0x3182672c29f19c9 0x29d26cfc1bd0386 0x107a6d0c06b0e4a) (w 0x1b4248ec41d123a 0x2df40da4da398fa 0x332a0f0c1e100e2 0x91437887290202)) (q (w 0xabc4318c3e848b 0x2df60cb86ce90c7 0x31b23baccd90ee9 0x16744714c6d865a) (w 0x336668687ba9997 0x1b5c686c4f30d85 0x2e2e5c587289b4b 0x1b0a594cb290ef1))) (q (q (w 0x5cc2654da79916 0x36ae32a87ae9b53 0x1dc438d8c470e69 0xdfc21387e69b5b) (w 0x211468b86388fcf 0x260c1d9804308fa 0x2dba4d4c1ef1352 0x1941e44b6f82aa)) (q (w 0x3d26d7c3e51a2f 0x36c60188859007e 0x1b5a6d9c13d1495 0x320c3b84db58b46) (w 0x36de09f86c29907 0xcb61ae832d06b5 0x1f3e3e78521187d 0x185c45d86b104ca)))) (q (q (q (w 0x109c30a80af0bc6 0x1c2414d8a6e9b73 0x8ac1278183025a 0x31aa6ddc18f0ee6) (w 0x1e3c6dd8a2f027e 0x1e5c0f7894708e6 0x1e2c3ca878707c6 0x4fc635878e9b7b)) (q (w 0x91c4d48a2f08e6 0x165c0098dbd0256 0x16743ca85a30f16 0xb2c1bc83c2848f) (w 0x1a8c3288c0d1b7b 0x221409686210a76 0x9ec14d82971826 0x4340f7801314de))) (q (q (w 0x1bac12081830e12 0x1e2c3c383e3048e 0x1e5c2ce87950b46 0x91e0c787730b2e) (w 0x109c3c48393170d 0x29bc13d8ab50842 0xfc412081830e12 0x2c5a3c3c18f0ee6)) (q (w 0x251c1148dbb0922 0x1bac6528bcb00fa 0x1e5412380130f0e 0x168c0f7878b0f2e) (w 0x1c62123c59d0b2e 0x32e429d8cdb16f6 0x241434680c10176 0x8ac5e6889d08e6))))) (q (q (q (q (w 0x1e0c0f7883d00ea 0xf8c159868d8fba 0xf7453f86cd0f4a 0x1a323c3c59d0b2e) (w 0x14ec106825d14e2 0x42c606813d0456 0x11c114822516ba 0xfc06380bb0182)) (q (w 0x3334591410b83de 0x1d4590822b0dd2 0x4fc44e8489145e 0x122652b827b03de) (w 0x122448284731351 0x25c452b818d03de 0xe5c04183da8913 0x1a3437d49a985b2))) (q (q (w 0x16742cb810b0912 0x1b442ce82b30f0e 0x30245b782288913 0x221429d868d9642) (w 0x25c452b818d04f6 0x7bc1f882410216 0x7bc346410b821a 0x1a3652b8971031a)) (q (w 0x163c50c8c230f65 0x42c36d47878a76 0x122436485970b3a 0x9ec3c3410b8da2) (w 0x3034023868c8f0f 0x1c6462b82248d1b 0x7bc3c38a6f1792 0xf7453f87a48f0f)))) (q (q (q (w 0x4343ee868d0f0e 0x1b440858d010026 0x16742cb8489010e 0x42e0c785a3048e) (w 0x43666f818d1791 0x6364b8818d16dd 0x7bc29985891799 0x22fc2488318848f)) (q (w 0x4b429689390286 0x6340638155041a 0x162442282c70452 0x7bc112868d0ada) (w 0x122644e80328633 0x1c9c37f86430e69 0x188431187ed01ce 0x39c32185e28a5b))) (q (q (w 0x1c8438387770f0a 0x11b2296c52d055a 0x9c29680f9174e 0x16a442283b70632) (w 0x28c06380c10072 0x6342c4858f0536 0x15b412e822b04f6 0x554346820d025a)) (q (w 0x6360f78229044a 0x50c248848911dd 0x2cec0678c01018e 0x834096818d14ae) (w 0x8a411281550d1a 0xadc52b40cf83de 0x7bc11280cf048e 0x50e0218982819f))))))) (q (q (q (q (q (q (w 0xce26380331081 0x28bc6c2813d02ee 0x4b466f807f0106 0x50c3468211021a) (w 0xca0aac0cf1792 0x1ba2019c17708e6 0x1884156878312d6 0x36442f287ed1006)) (q (w 0x240c01380db01f2 0x163c2ad82c70066 0x554115821f0ada 0x14ec108858918be) (w 0xfc03f8037021a 0x1b3403a868d19be 0x2f2413d81430106 0x63c36580cf00ba))) (q (q (w 0x117a019c10b03de 0xf8c231403787c6 0x36e0f68222819f 0x31ba085cbc901ed) (w 0x1f34364410d86f2 0x55619f87c68287 0x36a20bbc3390bdd 0xc4352418d9702)) (q (w 0x87e1df8d8883df 0x6da123c2a90b61 0x1574009431982e6 0x12260b98b148027) (w 0x60a0ccc19909d1 0x2e4479452d8466 0x17be45186c28b63 0x1c72346c3e314e1)))) (q (q (q (w 0x217401b46a59262 0x1c8439482ad0f0f 0x17ee2fd81368f8f 0x1fd23e6c8c30d85) (w 0x2eac56e48f3910e 0x30c5fd4903825a 0x1f963f2887c9263 0x1fa63f48a9906b1)) (q (w 0x1c3a537c0a304cd 0x1843774a998152 0x2abe1bf8aae956b 0x2c563938c5b0e65) (w 0x1b0a58bcbef19f9 0x21bc38241398272 0x102c2108435083a 0x42407d86f090df))) (q (q (w 0x426053834881f7 0x35ca591cc190259 0x1974073492d925a 0x253431e465d8822) (w 0x17c3a7463d8506 0x9043b7494d8dde 0xa7c5424b818dce 0x2b740af8aec970f)) (q (w 0x1e24057875e974f 0x7cc29c4bab8e46 0x1a943994bcd872e 0x30066c5874697df) (w 0x1d5c3bf82350fad 0x303663e88129813 0x1e54609c4f10fad 0x31be11a8a4298af))))) (q (q (q (q (w 0x1e5a4c9c99301cd 0x1f2263ec789084e 0x1faa652c79509f6 0x1d458047eb8506) (w 0x333605a811e9973 0x9a266fc4f90ef9 0xdfc0ec841510d6 0x34060eb889c99fb)) (q (w 0x1dee3bf84ef0ef5 0x1f646c2c4ef0f95 0xa0c0ec87da9b13 0x21623edc26704d2) (w 0x1caa048c8b50122 0x1b426c5c75300d6 0xe4c38542df85be 0x118c1b18c168e17))) (q (q (w 0x6142d94d9188be 0xab40a6858303fa 0x7c4f54dbb855e 0x1cca4f5c26504c6) (w 0x2226dfc6e10482 0xca421b408985d2 0x26a423a8538886f 0x24f26e0c1f1072e)) (q (w 0x76457e4dc390d6 0x37161bf869c95fb 0x1da25e8cbd10d85 0x3926e3c76b09da) (w 0xa043b94b099612 0x2bb43614dc98e12 0x37360c786c49b97 0x373e37782330eed)))) (q (q (q (w 0x1262650cca10e9d 0x374609e8a2f02c6 0x1b826e9cd390d85 0x1af2370c73307d2) (w 0xd0c40a4dd58202 0x19a42f288910792 0x22422f48158fda 0x19a415782ad08c2)) (q (w 0x178c3f685db0c42 0x169436b40898502 0x7c401f889c8bb7 0x376623982b69baf) (w 0x249614089251b05 0x360e1c483f907a9 0xe241d98ac913ad 0x1e0c372844e93af))) (q (q (w 0x330c164444f8df6 0xbb41d546e594ba 0xfe418780949593 0x6c43614ddb8802) (w 0x27664ec82668363 0x32ba6eec1f30bbd 0xa445724caf8522 0x377e29e852895cb)) (q (w 0x3786249856f152d 0x2b3e5678b8d0591 0x2e3633985c104c5 0x378e1c784411489) (w 0x10526f2c18f0d91 0x36a6f3c37f015e 0x316c36e40db8ae2 0x294a2b8c6cf0db6)))))) (q (q (q (q (q (w 0x8a6113822902c6 0x1fea4d9c30f1365 0x1eaa529ca430fde 0x25d262dc72b0356) (w 0x25d64c180470086 0x35724acc95913b5 0x36cc23b4983818e 0x10c01f8d7093b7)) (q (w 0xcd419c851a9abb 0x354c2b98a7e8673 0x177c57c8acc8ae7 0x6f40e18bba94ff) (w 0x2be627b87088387 0x36ce16580271b41 0x37a61cc81eb0a71 0x81a6f5c5190929))) (q (q (w 0xe34298841b0b0e 0x12ca103c2b70732 0x23a2182c30502ca 0xfd2298c4211482) (w 0x20fc1ed45879392 0x349c384483f872e 0x1944314857a9393 0x1aec2d6457b8cb2)) (q (w 0x37b66ce86210782 0x10420c6c18d1789 0x143c51b48bd917a 0x217452145098a12) (w 0x28de2b58d1090bb 0x37be16c832d0591 0x103a6f8c13f168d 0x4445b34df38cc2)))) (q (q (q (w 0x24b61f8892c9beb 0x2cb20c6c1730319 0x8e410d4df787c6 0x136c30086889bf3) (w 0xfa468b416b82d6 0x95e12b821287d3 0x95a300c1731321 0x8d464f425780ae)) (q (w 0x327e101889c8d13 0x4a68bc13f1495 0xb541b84dfb827e 0xf2442d846286e3) (w 0x17943f688910cd2 0x57c0a9849890b7 0xfd41b58a8282a7 0xfd60c98b5086d7))) (q (q (w 0x604011832102d5 0x188443387eb0826 0xfd41394023948e 0x5ae09f81b517ba) (w 0x25421fac37f02fd 0x1bda24cc5350ada 0x28aa2b6c6eb09e2 0x1b0a4a8c6d90726)) (q (w 0xec429a4dfd9232 0x75c5ee43b18776 0x2d265a486d89bff 0x380621184250be1) (w 0x764588819f04c5 0x2bfe57f86d8833f 0x1bca701cacf0e15 0x222c36c46498c92))))) (q (q (q (q (w 0x1bdc03287569117 0x2efe5df845e9c0b 0x1e6e37880650f35 0x1eec70285cf1b55) (w 0x36ae02f86e68b9f 0x241a29cc5390db1 0x34e45ad4e07876e 0x1b625adc173158a)) (q (w 0x2da436c4a8b9516 0x38262c4890696d3 0xadc29983b3153e 0xcec5064e0b83e6) (w 0x2ec14b805501b2 0x169c694433b8256 0x3e419d8a0d8286 0x38366aa845e8677))) (q (q (w 0x383e3be84ed0efd 0x17a4328838514e9 0xe1603586730cd2 0x35e645d86b11af1) (w 0x1d7a708c5df0d85 0x13fc3cb87890356 0x385602986e89c27 0x1b5a6eacdd50d81)) (q (w 0xa0c1324e1789e2 0x15546884e19815e 0x8b44f545559412 0x196a70dc14d03b2) (w 0x2f1a70ec34b068a 0x22e436c4bc7839a 0x250463e8a709173 0x22de45b82689c3f)))) (q (q (q (w 0x1b625cecb9d0e65 0x79436c43938726 0x7ae0f586d883cb 0x1b622a7c54f0db1) (w 0x14cc36c45538aa6 0x14d629a86d88a67 0x155a239c4730db1 0x14742ac45578a3a)) (q (w 0x7ce0f986d88ab3 0x1b6223cc51d08f1 0xe2436c406f80de 0xe461c886d88713) (w 0x1b621cdc51d0735 0xe5c36c43998732 0x7c60f886d8872f 0x11da4a9c9530db1))) (q (q (w 0xe3436c44778a3a 0x25be4b786d8871b 0x1b62504ca090db1 0x281436c4a0f941e) (w 0x202640486d8940b 0x1b624f0c9e10db1 0x282c36c43b38766 0x28ae51586d89417)) (q (w 0x1b6252cca590db1 0x2a9436c4a819502 0x2a4e54986d8954b 0x29324dac9b50db1) (w 0x2a7c36c4a4d8a3a 0x2dc65b886d8953f 0x2dca59ecb3d0db1 0x251c36c4b738a3a)))))))))) (q (q (q (q (q (q (w 0x2f4e5e986d8928f 0x1b623eac51d0fa9 0x28bc36c4847908e 0x284e50986d8945f) (w 0x1b6217bc2f70db1 0x2ffc36c4bfb97f6 0x2c8659086d897ff 0x1b624eec9dd0db1)) (q (w 0x308c36c49b7936e 0x20f641e86d89847 0x1b62616cc2d0db1 0x344436c4cd799ae) (w 0x15462a886d89a23 0x1b62250c4a10db1 0x354c36c453f8a7e 0xdbe1b786d89aa7))) (q (q (w 0x1b6215bc2b70db1 0x206436c4a85950a 0x106620c86d89033 0x1b620f4c1e90db1) (w 0x1e0436c479d8f3a 0x250628e89408f03 0x1b623c9c7930db1 0x342c36c497192e2)) (q (w 0x18e631c86d89a17 0x1b6245fc8bf0db1 0x295c36c4b4b9696 0xce01986d894af) (w 0x1b62321c6430db1 0x26a436c49319262 0x15362a686d89353 0x1b626e8cdd10db1)))) (q (q (q (w 0x1c2c36c4b87970e 0x1f6e28e87da8e17 0x1b626e0cdc10db1 0x18f436c4bcd979a) (w 0x32be65786d88c7b 0x1b62572cae50db1 0x376436c4de99bd2 0x20fe41f86d89bb3)) (q (w 0x276a567cacf0db1 0x377436c49db8a3a 0x275e4eb86d89bbb 0x1b624bbc9770db1) (w 0x375c36c4d839b06 0x15ce2b986d89baf 0x1b624bac9750db1 0x28dc36c4207840e))) (q (q (w 0x2ee65dc86d8946f 0x1b6224cc4990db1 0x380c36c43b18762 0x1e6e28e879a9c07) (w 0x1b62705ce0b0db1 0x155436c431f863e 0x147628e8e1e8aab 0xb7a36ccc8f0d91)) (q (w 0x387e07c80f1016a 0x1eea710c0311071 0x35243df4e2389e2 0x2f9423b8ddc9a93) (w 0x3045628293025a 0x16940c64e2582e6 0x5cc06082951c4a 0x389e15a8a9e852b))))) (q (q (q (q (w 0x38a62d2829511c5 0x11e4714883718f5 0x2c142d282951c4e 0xc5a14ac0c10b42) (w 0x16342294e278726 0x35c2ec84671636 0x2e5c3dd44678c62 0x6f45bf82af1b46)) (q (w 0x26141ee8965036a 0x119c57483db07aa 0x22d414a84f10d92 0x23b413d8b0501f2) (w 0x30456282790092 0x339435f458d8102 0x6f44578c7d0852 0x11ac1ee81b510fe))) (q (q (w 0x11dc1ed83d50922 0x1dcc2338ae90f12 0x3dc14a819d0b1a 0x9ec58280f9116a) (w 0x30413c804911da 0x2f8436d44678102 0x2ebc1ee87d30f72 0xf542cb85a30b3a)) (q (w 0x31ec0648d95156e 0x30458280f9116a 0x119c04088ed04f6 0x318c06082790092) (w 0xf54049811e88cf 0x12c10780d5133e 0x7cc54f839702da 0x2c1414a84671516)))) (q (q (q (w 0x16a233c0c10102 0x24c1dc80d5041e 0x1e6202dc3d50096 0x129c0644093846a) (w 0x25042b240d598f6 0x3221dcc7731962 0x11e413c81b3092a 0x11ae25a83970092)) (q (w 0x47a02dc05b04e9 0x2ab2253c403156e 0x1fd411a88830c42 0x23b425386db0d92) (w 0x125456e812f0366 0x16c0eb81f308f2 0x11ac16e83d512ca 0x2c1407c88b5052a))) (q (q (w 0x20407b8467096a 0x200c1dc42dd8182 0x31ec27b86250b2e 0x8542ae8235055a) (w 0x35436d446b896a 0x1b2413a827b08d6 0x22d414a83970092 0x20425a8b0501f2)) (q (w 0x147206ac49d0182 0x31ec27b89c70b2e 0x25942b786db046a 0x12d445a83d507ba) (w 0xa5614a80c10d92 0xc5c14a81f300b5 0x119c25a82dd01aa 0x20458288b501f2)))))) (q (q (q (q (q (w 0x357c064405b8182 0x20445a86c51a2e 0x99a02dc0c100b6 0x2a42178289097e) (w 0x30c1ca8af681ab 0x6f465d8672852b 0x2fa216ec8af08be 0x1eca233c6211106)) (q (w 0x15fa235c7a907c6 0x1182253c2631252 0x15406f44bf901a 0x2b1c026846080ab) (w 0x1efc3c187190852 0x228454d404d8ede 0x1e6663a87ac8b1b 0x24a63df80d30e31))) (q (q (w 0x25963aa84ed0ead 0x1d7a075c89b01d5 0x33ca556c76b09e2 0x10dc2bf4add8586) (w 0x16ea21bc53d0c3a 0x14d2582c57f030a 0x82412d4b1b808a 0x17467a86ec8413)) (q (w 0x188c358857e84b7 0x318e18389b4972f 0x1a3263ac4730319 0x32ee3b787651802) (w 0x1c7a679c53b0ac9 0x1d8c3b287610d5a 0x2bc2356c6cd0e0a 0x15a2714c6a90ad2)))) (q (q (q (w 0x5b46ba4e2b893a 0x2a643d4416d824e 0x35d605487b29533 0x20162b288050559) (w 0x38b66b787950ee6 0x1c62402c2351009 0x268c6564d759aea 0x85a1dec3bd013a)) (q (w 0x1b024d1c219183e 0x31ac36a4c1f8062 0x2df632b8b7c995b 0x22f61bf88bd032d) (w 0x2fea449c89301d1 0x38be57f82b70082 0x1daa1cdc3af0735 0x388c3c54e3189e2))) (q (q (w 0x38d627886ca9c67 0x184234ec53d0d39 0x2fa25becbe916fa 0xd0c22e4e3780ca) (w 0x219c44886691536 0x163456a445d8cbe 0x11742078341068e 0x23e4659445d86fe)) (q (w 0x1a3c6ef458d9622 0x1176213845c8d1f 0x1c5256ac84308f1 0x2bc271cc76b158e) (w 0x34a71dc9c707c6 0x2e643c540d39b86 0x19bc22f879a9733 0xdfc4f7479b8cae))))) (q (q (q (q (w 0x370e62e87be93df 0x38f66108031168d 0x1a1416d8b51013d 0x10401d8a3102a6) (w 0x2b340da8ce50062 0x11e40b988430bbe 0x165c2cd80c11c7a 0x27e36185950b32)) (q (w 0x42a342c0c11979 0x30434281b31462 0x27e361809f0276 0x30447681b30215) (w 0x304562812c8d0b 0x246e48d8c7a997b 0x1b24672c2350559 0x57c28c81d49c7f))) (q (q (w 0x11e401881b9092a 0x263c234891e9c83 0x10c59f8db10bc2 0x11a601880c101ee) (w 0x1e642768d4d0f71 0x8442bb83dd0b9e 0x167c62f86bf11f6 0x167434280f9156e)) (q (w 0x10423480c10276 0x2cfc6d880f700ba 0x1b6c24780310182 0x14243dc44699c82) (w 0x1eea2e7c4ed0fa6 0x336446086f70a5a 0x13b444486f48a5b 0x1afc02e852d0b9e)))) (q (q (q (w 0x145c210827b0b52 0x378c07b80f90d8a 0x2c7c49b898f0872 0x2cfc6d881e70d92) (w 0xbf416488ef0182 0x124c570832d1736 0x11e4720812f08d2 0x32f217ec03108f6)) (q (w 0xbf4234c1731a72 0x1fc68b42fd8062 0x6e46f58c208a2f 0x38fa296c4790062) (w 0x86c13d88830c42 0x14b409786c50216 0x3e42ae8b3f0752 0x3dc6bf805d1b62))) (q (q (w 0x1b3417e80310182 0xad408542fd8a2e 0xc417e8db10182 0xaec06080f28217) (w 0x42c18c8c7a856b 0xad604f82b50b4a 0x2f9409d84791c79 0xa442d2812d0b42)) (w 0x577 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910736390),(7,846849518089030855946956030024),(9,126456119107681),(11,4612122900030191558685),(17,1393949039022681677936019624959045249339228186),(22,113260301246479),(23,351306060709052422),(25,102816619053134),(27,12987052816778924843040),(38,41210611604508805926315721856813498400),(41,123155503390753),(42,8117414168678488031372),(44,65289853400915678606860438),(45,118210050777247),(55,1139545409791606890),(56,1085468127255675049),(68,710606902395427608525661249562),(71,968390482010407065),(72,8006819269330750095513),(73,309521584070553915114050027549),(74,1085484072322023622),(79,626467483240533895180473753646),(89,3320675157441081589766),(100,15705358542),(103,12987052816778589241376),(104,309514329630138465305336471574),(105,2332717292293651395036583345496090),(106,940939013525403961419945697309),(109,1121524412870746278),(110,74054565611136138632970388),(117,16624574865262352122691598),(119,87421711753358),(125,8264852999535111446559),(132,29319845736435318991872029),(133,5111739213103539936220236450357363),(134,15237960912789815353375),(141,725165861937872960),(146,222104838832168),(152,11437526291494759424041),(156,100616656707630),(161,105563720744993),(168,128658296782878),(169,127006882013353),(170,16108044367),(181,8523238035801391882410),(182,8486344547104082747565),(187,15906595021),(191,19109802617489906538005272892369387551),(193,4612122915974116999197),(196,69521130730622216419066004),(197,129206173704365),(198,9298240006267967332527),(199,1581239),(203,12618090910408166268950),(204,1135037413930401981),(205,138554573168781),(207,6369444173129812637842476311650351),(209,3288653839),(213,37782289463144991374442527),(216,97318255845422),(223,9298023790046486437952),(225,765690009562390577),(228,4132304886632685076520),(233,132504104607790),(237,2140065535520910950406),(240,72844680538322124993282214),(241,100617327837352),(242,100617462112370),(244,6936818041063652671602),(245,12148170866),(247,70730646931632093517963423),(248,12282388594),(249,12550824050),(253,4612122915974116933661),(254,114859759342597481028821024),(259,136354610241650),(260,9150449855604658192552),(261,1884334),(271,846816880043695580120248672326),(276,8597025012095827361942),(279,1842038771873669164),(283,17833574498879822037737478),(285,11806208973589042167833),(290,1008911880251703329),(291,517249968773450285720801619279105248075823),(293,136355146301553),(294,136355549888632),(299,75264635128894884081279129),(300,106115288629401),(301,69823436008529866393845783),(329,106115422871725),(330,1040451924875534486),(345,136354878382177),(346,38385799291846006190927055957305221166),(347,15167873138),(348,1035946124346056878),(349,4685766515117994518624540892061811),(351,19109802627395240610011181250073182240),(352,220457719136328),(358,3579060206902842753046),(363,1040450275608436886),(366,29079742750146929419105613692732178458),(367,123158188490785),(377,986402131404865678),(378,995414828620832910),(379,1049459124130234482),(380,1085497268139065425),(381,1080987070435565772),(383,65289705903524282327285908),(385,6789158511833712345236),(386,136355549880457),(388,12765628834200420605963),(395,1053962723422486682),(396,1058448728581857422),(397,61961580816872893132931112),(399,131956630732914),(403,162181455118376),(405,1292586425544015904),(406,113813212414094),(412,1085495068377850032),(413,102816485195809),(414,131954280636463),(420,29319845736435318991872026),(434,8855419053355559501905),(436,1059731987518848873676346228762),(437,8670983143871089336518),(439,8302003222002040750194),(440,1085494517682487497),(442,123159598211278),(443,103375628089504463476801558),(448,916177787583101432530488442964),(450,106690950599804599530684447),(451,69823546729544850796544150),(452,118211795902578),(454,1017933926604423282),(456,14295916658),(457,120410953375858),(459,14430134386),(460,14698569842),(461,981904030141407347),(463,1058466322848489614),(464,3431468238265322127366),(465,57491484122092335728539755907505143818),(468,1116998272919207993),(469,3431436710865484726278),(472,121510330515570),(473,124259109585010),(476,62478827583191692497053982257784356942),(478,66801121486524786960179350),(488,972895731106570441),(489,968389382297403545),(492,8670956116774760267930),(500,12618117929805699014681),(506,19109802617489906722472713629464903711),(509,1013431426891849943),(511,136903627759817),(512,119311441690777),(514,1117015867454570701),(515,1008925627905581208),(524,990912328974811250),(539,63140865400600210088290008187105935388),(543,139103053766856),(544,121510733349021),(545,1139531116342493384),(546,9298240006267967594703),(548,123709890822301),(549,1040455223813529757),(550,139103053611165),(551,792356585627693820369307140151),(558,37783175050993312446734415),(562,299616551934913576221182001177),(563,11843327641718031310870),(564,8670811983992618999950),(565,9150593986729276547159),(569,129208120270962),(571,15436898419),(572,15705333875),(574,14161477815),(578,93469629595694),(579,1035927981598785678),(580,76170997623352613364146330),(587,1040455769877454919),(588,63475689912756135013843058),(592,124259512279154),(595,37783211994004011390222378),(598,1121523315976560841),(606,27506087995559712257204238),(607,1418687215110324256),(614,8670987641972487217325),(622,1085496717511073962),(625,1139539913509134509),(626,1058458625931321514),(627,8892375592454766067885),(640,14905473672996545216558),(644,37783101264017565484982304),(654,343045836346250665029640582780883600605216),(657,128658297061440),(660,111829918476942290041921591),(663,16108011627),(664,1135030264956944477),(665,134155586650226),(666,134154512908402),(667,126457663143994),(668,124258908258418),(671,1139528917520367730),(672,1974396),(677,931043344219167655751412285492),(678,1121520566325100658),(679,136905640812658),(680,124259243843698),(681,139104664068210),(682,76171477279255118063509618),(683,1135043461982617715),(684,1135041810500321395),(687,7708187196958688130282974519984208),(694,131955221004312),(696,111834936590378910347878450),(697,136903627563122),(698,75264229494205337832972438),(701,849264650346164774728439889952),(706,9150688574425945243852),(707,8670983144970735247570),(710,284755831075917288663650066470),(711,136355885326525),(725,26105430022),(726,13651153631026661179442),(727,12618469225971206258775),(728,986375740105891990),(729,213308745809960),(730,4206118886174890491944),(731,27179171846),(732,27447607302),(733,224853617901608),(734,3449143),(735,3514655),(736,3547451),(737,37782916774058281973399612),(738,1687655),(739,7626493056676983223126425174900808),(742,12654858277971051143182),(743,623992510224929416717212721184),(745,3514649),(746,3547417),(747,129205167022126),(748,120410617782426),(749,1581168),(750,128658297241686),(751,1058448728716075162),(752,120960977617055),(755,9150593972441799458873),(756,3547423),(757,4612208486017445355549),(758,33853944816841031007174696),(759,932341891298746414),(760,213310893555784),(761,3187043),(762,309514329630138468605683433504),(763,3186983),(765,252565158260658866960564805638),(766,32038452888361113923944458),(768,1103511113872875695),(769,120410079993883),(770,3186995),(772,4206118886174890213382),(773,2892087),(775,10588683330128273858582),(777,3547447),(778,10551947470165694996494),(779,3416379),(782,14020088512500852293692),(783,1035948325248549047),(788,3547457),(789,3187015),(790,378344154972897286),(791,2990435),(792,120960977658043),(793,222656742391880),(794,3579060201952221806617),(795,224306009833544),(796,1121520563573293170),(797,179775788908616),(798,309519467786282299260091490318),(800,3187019),(801,1032495794575179479080858001434),(802,3383631),(803,977397681265098894),(804,126457662865432),(805,3187027),(808,3383639),(809,34760011924706101771714630),(810,284755528881373903497283764246),(811,3514711),(813,29319698144468883111936022),(814,27808651527870649867649038),(816,3514715),(818,1044962122311065775),(819,11585118278274758623261),(823,3514721),(824,11806208973589243494429),(826,36573880323514957748928556),(827,2535600813684069078067930227703852),(830,1445719259778662482),(831,33853797224871843798065196),(834,846779546028269727),(836,299610809168213914324107051039),(837,11585253399457786454071),(838,36574286124867380379582496),(839,2535600816705977789725482202652727),(840,3416435),(841,3449203),(846,37783396492984790827851801),(849,1040440377856114857),(850,7084369466306188484638),(853,15532703502249109282872),(854,4543799557759496850596632258363447),(856,3416445),(857,1292583126337929242),(861,3383667),(876,136352328237113),(879,7895909108658951888924),(880,9150296712869919252510),(881,716155913233113112),(882,1058466323519627468),(886,963870386419859479),(892,8302021240799134081227),(896,3732416480631746550397719739105311),(901,990912329042026610),(907,8670983143871089336523),(914,1292580927314640918),(918,1040449725517127703),(920,7600743172038122463310),(923,113262583988288),(924,123158188507169),(925,128657894260832),(926,16108011694),(927,16108044462),(928,128657893621807),(929,86441553801713007995387935),(930,1135009921911193679),(934,123155906756641),(944,8265105217604838694970),(950,85772108046369),(954,846816881224440323224990384150),(957,131956831944768),(960,118761685508210),(963,11843354684208932642848),(969,120960977199218),(972,131957100593242),(973,583961764442307558823894739001171610361888),(974,69823546729544850863652978),(975,126458871267424),(977,1044962122311065646),(978,1117015867252736089),(979,9298167937122211668057),(984,9298140883638609731611),(990,927838292006977694),(993,1414228700761129019),(995,37222278495847171376844260680000602142),(998,1085494517078237230),(999,517286689366230118061172669833153459150879),(1002,9298239943588489093232),(1005,777502511240898437642916806682),(1007,12550840477),(1008,16108011726),(1009,4206100871776381009960),(1010,8523391176882903441610),(1011,2535585955985303265378411156332566),(1012,1067469673812541582),(1013,37782916774043986778521632),(1014,3383583),(1015,2629919),(1016,2398346975798534291481),(1017,118761685926041),(1018,11437526296992653131814),(1019,9150621011629736509529),(1020,9150666047626010296409),(1021,10551947470165694996502),(1022,1589806406348177440),(1023,106394770402113081544810528),(1024,1292568830941724704),(1025,3449209),(1026,36574286156377732552253472),(1027,8264979067335235330075),(1028,1058473471284658290),(1029,3383611),(1030,2892091),(1031,29319698112917294823981078),(1032,3088737),(1033,36574286124865180886564896),(1034,710606902247952746125117874198),(1035,8486484160886587252763),(1036,1017932277471658098),(1037,37783396411922745173434393),(1038,2892063),(1039,1589849285690908694),(1040,1966183),(1041,131951999377438),(1042,3088695),(1043,1966310),(1044,2072806),(1045,8855301932278463569979),(1046,136354877866097),(1047,123623216985036756824997898),(1048,131956832206944),(1049,1117024664621293736),(1050,1058466873409683663),(1051,9150666051479267893455),(1052,1040449725315334286),(1053,11806479192865622130736),(1054,101167351930994),(1055,1040449723704721522),(1056,1035945575932575886),(1057,1058448728514674830),(1058,1135043461982617785),(1059,846779546565165170),(1060,8265123235304366096417),(1061,10551974489564368805902),(1062,2629947),(1063,309514328670813196232205615135),(1064,19647258394216945615552526),(1065,132503030833198),(1066,3121505),(1067,968361891486441614),(1068,932341340871843994),(1069,710640149700285549333606301718),(1070,13023964301730452537376),(1071,1445708812874547232),(1072,1292586425543950368),(1073,309520072249192106574746091552),(1074,37783211921949166198456352),(1075,3383643),(1076,240188176272918688670088126495),(1077,2842939),(1078,2580767),(1079,66196141946244982651985978),(1080,37783211917454912755327005),(1081,8265136760946588352608),(1082,29319845686888028388589600),(1083,36574286156395326617550880),(1084,1842040971433844776),(1085,1013431426891784399),(1086,1040449725382910154),(1087,8264857495984155508782),(1088,932356186829086879),(1089,3383607),(1090,36574286084320138514333728),(1091,2629943),(1092,19647073926779507122053142),(1093,1032479775902164654429017956383),(1094,2810167),(1095,16926990787607296603275286),(1096,3449175),(1097,26599578134303431016497166),(1098,26599578080260235488083990),(1099,309521584070549423609117614102),(1100,2547999),(1101,1292563332980850710),(1102,1040432131183337622),(1103,9150593984536427307062),(1104,2892119),(1105,932341891634380959),(1106,131955221053470),(1107,1621353595046060072),(1108,131955221332032),(1109,87971601817753),(1110,102815075917977),(1111,29319845722916825407553568),(1112,571996609764109550677863374870),(1113,1062978718233223343),(1114,932341340804694166),(1115,1400651923061030938),(1116,1062978720179241074),(1117,3416411),(1118,34760011924706101771321366),(1119,1058472920119394418),(1121,1085494517078286505),(1122,26599578080260235488075790),(1123,131957100101662),(1124,1044962120432017583),(1125,1040432130981970062),(1126,126457662914590),(1127,128656686170142),(1128,1134992872366907451),(1129,8486340029205837258813),(1130,9298212941231439749181),(1131,113262583087151),(1132,19647110820264355939139598),(1133,128656686448704),(1134,8265123215508995563547),(1135,118761685950614),(1136,14430150809),(1137,16108044518),(1138,102816686727321),(1139,72544072581565432267923598),(1140,1135030266030686301),(1141,129206173802669),(1142,12617998506),(1143,1053962173465280654),(1144,3039553),(1145,11843354666614263267366),(1146,103366643867802),(1147,37783211921949166198521888),(1148,3039543),(1149,102816753819802),(1150,37783396497499936803749944),(1151,98967926169768),(1152,4685689757393953241241532473016346),(1153,8523413674537390538894),(1154,1053945129088696474),(1155,1135043461982617789),(1156,128657491869786),(1157,13872496542212319518776),(1158,13872496542762679066649),(1159,9298275992726473170974),(1160,126457663193152),(1161,9150639008432972570679),(1162,828762947891413043),(1163,4464580488031405129753),(1164,1053944579131490446),(1165,8634004066987234681004),(1166,76170591763467142023053466),(1168,851283145454321821),(1169,1116976274834137143),(1170,19647221536763092773609498),(1171,132505379938511),(1172,856729468851143229779579912251),(1173,1058466322848465038),(1174,309521583664748077784295014425),(1175,96216797241383),(1176,986406526565662834),(1177,120410953302203),(1178,1053962723153674399),(1179,120960977617083),(1180,103915594293390),(1181,96218677321870),(1182,11585073225236054728730),(1183,113810124955694),(1184,9298276019114752237646),(1185,1116980129165148250),(1186,15705161775),(1187,9298276030114096889970),(1188,120960977199255),(1189,126458468614234),(1190,8043600154838469697559),(1191,1013428127551529110),(1192,777500097263769103972054827067),(1193,986406529451376754),(1194,1044962121573064870),(1195,968390482010407111),(1196,4543789635498434097596882393235481),(1197,7084252354570109820987),(1198,995413729243398294),(1199,936862535503962271),(1200,1085485721589465289),(1201,131954281717937),(1202,131957100298294),(1203,1116998273120706712),(1204,123709890977992),(1205,13872496542762007986201),(1206,16712024270),(1207,842273746773524594),(1208,842273747041992818),(1209,119311374598343),(1210,124257364795506),(1211,986407080079573106),(1212,123707608785049),(1213,1058466322915647686),(1214,118211594494102),(1215,1135043461982658740),(1216,10551929440923711389721),(1217,120409074098346),(1218,124807925784691),(1219,27808651491856696322809878),(1220,127007620407462),(1221,16926990841650492131688462),(1222,1414228693312036906),(1223,986391685037965471),(1224,134702725243050),(1225,29319698112917294823981070),(1226,10551803340134145040406),(1227,477437642238148614),(1228,7933050324479871901896),(1229,1040449725517127830),(1230,12765709902292852490266),(1231,1013413832088191132),(1232,29319845736440270149648410),(1233,767611684168065468537604784168),(1234,3911061066183834943494),(1235,1139539913509396685),(1236,1040449725315604594),(1237,26296202859679909463449626),(1238,26599578080272879938953242),(1239,1085494518957400233),(1240,12987052816778052313120),(1241,8670987641972487307438),(1242,76171182131349938308202610),(1243,1058472919582457970),(1244,1008911880251736097),(1245,36574175444400737622622240),(1246,128656686366774),(1247,118209782366374),(1248,10551929453568162258970),(1249,37481017459623294560436276),(1250,542278793642921171429886263318),(1251,128657894522976),(1252,126457662898204),(1253,12765561280205473407007),(1254,36272091640008665385730100),(1255,11437373169657520209951),(1256,8707921672962785788108),(1257,123158188458017),(1258,127008090284239),(1259,124259244089458),(1260,37783211921946417352228890),(1261,8375664083211111284851),(1262,1032495794575179479632694444058),(1263,127000640020519),(1264,101167351980146),(1265,96723215973969593341706272),(1266,76171182131347190535807180),(1267,940939013525403965817992208413),(1268,9297870667657008095262),(1269,6368939076971017257972522568499240),(1270,118207567044691),(1271,103367400765086945107173401),(1272,33853944816845430664527916),(1273,7707625169460437423097580949741640),(1274,13651113095330674655303),(1275,8670956116774760177821),(1276,65289373785574159936569492),(1277,7018337710537631101633530939990094),(1278,3039579),(1279,972895731106177177),(1280,9298086840439994327101),(1281,1139539912234213546),(1282,8892389116448459006066),(1283,833266548458487961),(1284,76171477279255118197964914),(1285,1062978720179503218),(1286,10604478497),(1287,1139534964968824946),(1288,1044962121573015718),(1289,1139534962686836850),(1290,846853145309220565352855535686),(1291,1085496717980950733),(1292,37783211944481459865616416),(1293,105563586494497),(1294,15436882126),(1295,14905428604010761609222),(1296,127008761258150),(1297,29319845686869884500394006),(1298,7748434238013682426006),(1299,129207382008015),(1300,932346290217803935),(1301,777500097263769101223275757627),(1302,127008090284233),(1303,842274297670320242),(1304,139100906021032),(1305,128656686399546),(1306,1589839395187032124),(1307,9187537021627946123378),(1308,37782916796570231252451357),(1309,614090803558139179633424580776),(1310,1085496717980852429),(1311,136903762043084),(1312,14765744330),(1313,11806479192865622130720),(1314,120960977617053),(1315,11806479192865622065184),(1316,3579060207452397232153),(1317,102816619479190),(1318,1135041810500395123),(1319,517287686287229437162144277877113368412192),(1320,309514329630174497402702397472),(1321,309512515282083774287235506198),(1322,986403230916870298),(1323,846779546565034098),(1324,16376414322),(1325,1044962122311327951),(1326,1058466323519676623),(1327,1058462474557808840),(1328,14352044313792586801162),(1329,995413729444724886),(1330,116010759012502),(1331,986399382491603098),(1332,37783396492999085485949016),(1333,1040445877025063113),(1334,8043645193034236928064),(1335,1414215499172503594),(1336,36574286124867380446691360),(1337,1842034374364004401),(1338,10551929453568162258958),(1339,4206114383674774749224),(1340,113808983597131),(1341,121510599155912),(1342,7707625170669437038695704552898632),(1343,623992811276126011666770133146),(1344,120410080764018),(1345,1058460275534569670),(1346,103366643654770),(1347,70730683825120790760251596),(1348,1121523314097250473),(1349,102815746965618),(1350,76171477324280667164786838),(1351,2150160748464657939917601346150427),(1352,120960977641626),(1353,120960977182834),(1354,127008023109787),(1355,9150666051479267909830),(1356,8265123215508995792923),(1357,12618090910408166268998),(1358,309521584070535900715876286496),(1359,103366643630194),(1360,101167351988383),(1361,27808651550416138681237526),(1362,8080646800015688802418),(1363,16926990841650492131713038),(1364,106115557187752),(1365,83566574952471),(1366,131955221282874),(1367,104576326562183576145059869),(1368,14020088505352482938909),(1369,968387732626915470),(1370,8043465012764586795031),(1371,103916399558813),(1372,1842004685268148230),(1373,11806479223652350337056),(1374,1747432393037717551),(1375,1687726),(1376,1824007878944710662),(1377,1819489987075645487),(1378,102816485294234),(1379,29319808829438023770046493),(1380,28110514020865186482692102),(1381,224855429734415),(1382,1058449279075868826),(1383,1058472920589369458),(1384,1085463729074946190),(1385,120407194804366),(1386,8375664078812863381619),(1387,1040430481714544807),(1388,131953609793590),(1389,126035128903319903525101618),(1390,1117015867454496920),(1391,1013412731167154318),(1392,936862535235526815),(1393,4178651795082777512440015679045646),(1394,869297544567799922),(1395,8670987648019868508330),(1396,8670987648019868377263),(1397,8597218666330316988586),(1398,1040428282691272873),(1399,10551947455322220896270),(1400,136355147006072),(1401,138554170261628),(1402,571996609764109550677930729494),(1403,8523382168583801094294),(1404,113260167520284),(1405,9298023808193931911324),(1406,37783396492986988307603485),(1407,1017933926738837618),(1408,1040432681274695830),(1409,1040455772025569454),(1410,1012749804700512923612082479144),(1411,1040455773166624934),(1412,27808651527870649867649046),(1413,8523413693780991590574),(1414,129204025663563),(1415,8855446083207043825806),(1416,11437499272096421175334),(1417,128107534688406),(1418,7505105637502890508614596360028190),(1419,8043618171432042995739),(1420,614085967264501865862002835606),(1421,134154512719986),(1422,1135009371148263485),(1424,16375799922),(1425,8892371099298821431468),(1426,129207784546474),(1427,12617969311018801094687),(1428,8265006121920630620221),(1429,7600896314770914394139),(1430,12987070831177165439005),(1431,1085496717980590253),(1432,123158187483167),(1433,26296202859679909463449614),(1434,120407261962393),(1435,1589834447854518322),(1436,86446239720617418101612566),(1437,103366643802285),(1438,9298276030114432434290),(1439,102815008759950),(1440,4543646026293627706599692049244219),(1441,64987511270063823201181838),(1442,120410080772283),(1443,1040455773099507878),(1444,1058472919313989746),(1445,1058473471284396146),(1446,102816753819818),(1447,101716571013289),(1448,842274846889312426),(1449,139100771688618),(1450,100616455323807),(1451,1139539913509036205),(1452,842268248410013742),(1453,1058448728514576526),(1454,1135026963334570077),(1455,1008893738108059706),(1456,101717107900569),(1457,102815948431406),(1458,9150566928848098377817),(1459,118208238706845),(1460,1035946125620854898),(1461,8523382168583667310797),(1462,37782510941183411468107802),(1463,842274846687944858),(1464,134153036587122),(1465,138546586230899),(1466,103366643630231),(1467,101716906614955),(1468,1058470170803527855),(1469,37783211921949165929889821),(1470,539776616992758523024604848150),(1471,132503232192687),(1472,9150422813657874776121),(1473,12987016787981905813536),(1474,1053944579802652841),(1475,139100771557490),(1476,1117024664621359272),(1477,9298167939323516395550),(1478,1589803657770450986),(1479,1121523315976298665),(1480,5030631863957386563715866889134251),(1481,8892398125847945208020),(1482,1058466322915647630),(1483,1445724207648178236),(1484,8265105228602035347534),(1486,9150296712870456139806),(1487,8634085150470546735193),(1488,127005942538415),(1489,12349530278),(1490,824257699600760999),(1491,1040455770481967273),(1492,8892344068353730928655),(1493,8043708259925788049435),(1494,70730646931632093518160014),(1495,9298167934925336166493),(1496,29319845686888028321480733),(1497,1058466322848104590),(1498,103916131229846),(1499,100616052662429),(1500,100616455315570),(1501,96768432914478),(1502,9150666051479267508390),(1503,12987489698378708353056),(1504,8707921672960638042284),(1505,309512515282083774287235506190),(1506,9298240006267967209642),(1507,1085496714558021798),(1508,12617998487),(1509,968375087236792473),(1510,124259243876466),(1511,9150404784419448447030),(1512,129205234262062),(1513,1099002568590942322),(1514,6899906535768945041562),(1515,103367622207080622914215958),(1516,9298240006267967250602),(1517,118209849516210),(1518,1040432681274720431),(1519,120406858768467),(1520,309521584070576447957808676896),(1521,1040437628540108969),(1522,8671010152272834715817),(1523,8523364137141049614495),(1524,11437499272096421175318),(1525,1139513522210095258),(1526,15705358383),(1527,9150449851754554531870),(1528,3039519),(1529,96768767647783),(1530,981871590654828571),(1531,15200680102428179562528),(1532,1916975),(1533,986406526230118514),(1534,11437373169657520111647),(1535,1139534963089514610),(1536,9150449853955188408377),(1537,12986944727088460570656),(1538,1135036313881682090),(1539,777516413555760094553181634604),(1540,9150666030035837517881),(1541,131957100642400),(1542,594273483001327222080783450144),(1543,14497276083),(1544,1824026575072108616),(1545,136355548954703),(1546,299615343304291390973695868972),(1547,1837537373954220104),(1548,1085494518957334697),(1549,10671595673),(1550,9150666051479267631279),(1551,113811198697502),(1553,120960977428594),(1554,2535600811265848485923004948340746),(1555,8670992152169519866010),(1556,33853944816845430664527921),(1557,1751932692720738310),(1558,9187537021625127215218),(1559,1085496716705767594),(1560,25390246441298027364966406),(1561,1751930493697449994),(1562,708154901664426648692720926751),(1563,7637740264422146023577),(1564,11843327642267988451354),(1565,1058460275534569614),(1566,15975290227836303171598),(1567,14020088509750865256508),(1568,213862125977699),(1569,3911169165217732329512),(1570,8195009592078595304595239553302568),(1571,10551803340134145040398),(1572,1062978718233125037),(1573,1040451924875927702),(1574,1625868191467806792),(1575,10552217703737335218207),(1576,103916131229862),(1577,33853944816841031007215656),(1578,101167352111273),(1579,136355549659256),(1580,9150404801458388541468),(1581,4665493998454194643506903682244640),(1582,9298276025712023183453),(1583,76169411027718040785748122),(1584,96768164479022),(1585,76171182131349938307481675),(1586,100061396852759),(1587,138553095626845),(1588,96768433111086),(1589,1425515),(1590,129206643695786),(1591,96718677800160054364004384),(1592,537320986753730234229943689230),(1593,10552357313124948500506),(1594,76171182131349937167130738),(1595,136345952133207),(1596,16107815019),(1597,16108044494),(1598,9298140911124588765262),(1599,85770296369245),(1600,1950076232918024206),(1601,41874454680166658051635680586850631702),(1602,128653061644312),(1603,128656686120984),(1604,1040432130646196270),(1605,16107814959),(1606,100063678832697),(1607,136351656190009),(1608,11807033199941621612576),(1609,12987642854850899345440),(1610,1966127),(1611,8043744286519219970071),(1612,1687599),(1613,11843201539279130247199),(1614,215421213946507966182341214239),(1615,8523229028602338467990),(1616,8043618185727237677083),(1617,309514329703889412803088572422),(1618,136354878570616),(1619,6789208051429613404296),(1620,10588822942266880737311),(1621,113643491624268673533354039),(1622,1917102),(1623,869297544567668850),(1624,9150512902143969075257),(1625,111829881506892948957519927),(1626,9298212975316300472413),(1627,1824007880823758854),(1628,1040432681274695833),(1629,41210611604508806885528399841291878432),(1630,842267699728154783),(1631,117651435413527),(1632,86871888371745),(1633,1058466323519627465),(1634,100615582834774),(1635,10551974491763392094230),(1636,1884207),(1637,16712024294),(1638,8265006124671691874456),(1639,15089999637986056478759),(1640,9150512885652569923662),(1641,9150566947541339070491),(1642,9150422813660022513722),(1643,1058472919582482546),(1645,9298275991627162722397),(1646,9298086840441269624910),(1647,128655745876015),(1648,9298239962829606887517),(1649,9298122867041077305433),(1650,11806461178467179749408),(1651,138554572242991),(1652,284753715345052498618726211606),(1653,20771520173717849972199756823442079776),(1654,1053962723153895575),(1655,9298140900131283918875),(1656,16108011567),(1657,1693488158186733624),(1658,1040450275608486038),(1659,74961665925842512922214550),(1660,8523373161384681005198),(1661,1966314),(1662,284753715308100463677694885914),(1663,1581103),(1664,1040432130981806131),(1665,309521584070576445756839034909),(1666,136353803935833),(1667,37222805922695227471906260298668179487),(1668,72543814259588907627266190),(1669,1121511768352768114),(1670,1425521),(1671,37782326473739374294351901),(1672,1099007517198532722),(1673,1562782060006227994),(1674,11585046203638290464813),(1675,1040434330542137494),(1676,1581152),(1677,106114751733806),(1678,1040455772025577647),(1679,127005942538286),(1680,138554170458236),(1681,138553901826172),(1682,824258249557745814),(1683,1884239),(1684,123155906789409),(1685,1917041),(1686,128658297012282),(1687,128658296766492),(1688,128658297274458),(1689,8486484127351483146333),(1690,215419400557778545337688121373),(1691,11584825526706189361181),(1692,1058448728514699406),(1693,284752505349182113926925770778),(1694,131956831895610),(1695,1400667868462891030),(1696,12765664862997775466522),(1697,1058466322847604819),(1698,9150666047630171045977),(1699,9150593984536695742522),(1700,9150593986731289845789),(1701,118210050850999),(1703,136355549855864),(1704,8670987648569691291822),(1705,118209849516146),(1706,945838393240854617),(1707,132503030800430),(1708,8892389088408227872910),(1709,120411020517559),(1710,129207314800791),(1711,1058448729051619482),(1712,7084369463005371957271),(1713,1414190210337841178),(1714,132503232192558),(1715,12765664863547799822362),(1716,981886983817388059),(1717,1292566082363932698),(1718,128657893679200),(1719,9150512907648506642489),(1720,1058466323049865370),(1721,12987070831177367224352),(1722,9150566931048664883227),(1723,96722736381154319414001696),(1724,126035128862779262621941786),(1725,7708093146764150929878369727389722),(1726,1837521980254511180),(1728,284755528844462396549617623062),(1729,968391028141899890),(1730,138553901154417),(1731,9298212941231439978587),(1732,138554573111420),(1733,8486322015906839584791),(1734,8855419042361449373723),(1735,32038452888361113923944463),(1736,123323420671523352985853984),(1737,136349642858551),(1738,1085494515534741673),(1739,12654984380961251581974),(1740,284752808613717738307371589654),(1741,284752808613717738307371589657),(1742,309519768837001462063827255318),(1743,747675611052908593),(1744,26297162157928485549760526),(1745,131956429406289),(1746,1966254),(1747,16107815086),(1748,1062978719843836079),(1749,6862873374452841963543),(1750,708177871660773688811612012558),(1751,12618009843414642122777),(1752,113811198836895),(1753,60149335686491133622616095),(1754,1843312),(1755,127005875298350),(1756,2535585955985303143781221217329166),(1757,960756330244797690802749276192),(1758,1540347084392824919),(1759,9150296712868308394014),(1760,1053960524197716082),(1761,9298276029017134923869),(1762,36574286205931623916429337),(1763,131957100331066),(1764,7600923335263932358715),(1765,1040428282355720238),(1766,1581110),(1767,8043645190834743615543),(1768,8523287577596651708530),(1769,1058448728111824942),(1770,86871619674145),(1771,1040432130981847154),(1772,129208119681138),(1773,72846451578895381797847193),(1774,1058448728514576498),(1775,916113412467674390415538610231),(1776,1080990919330308294),(1778,1499200),(1779,104576326557677776622018591),(1780,124259512262770),(1781,1085494518957351078),(1782,3579439765654531617179110517549393493321203744),(1783,8523364152535823220878),(1784,8523413693231168676015),(1785,1932094823784398922),(1786,118210453299357),(1787,106390084357094681826557981),(1788,11437526291493953937430),(1789,824254950284402785),(1790,1053944578527313966),(1791,1040432681274695731),(1792,1747449987975569480),(1793,71032915289033846801662066),(1794,8855256894083166822423),(1795,1135043461982658749),(1796,136355885252797),(1797,136354609979506),(1798,106393220434204796455190560),(1799,131957100380224),(1800,1058448728715903022),(1801,623987673857896919475488555039),(1802,1008911879848075288),(1803,1966159),(1804,94905288935630121780789279),(1805,52174531574125303540517569615538561070),(1806,29319698144468330805903375),(1807,1008911880318795809),(1808,8523364149784896331926),(1809,131956428505167),(1810,8670992137874325233823),(1811,8634062633025789968498),(1812,130573139157396080288268344),(1813,1693481561116835896),(1814,5030547671036954320631944035401760),(1815,124259512541298),(1816,131953878229050),(1817,131956429406304),(1818,1687665),(1819,93695994163116321169399833),(1820,4868238865723254535751849076211744),(1821,9150639026031869763671),(1822,614090803558139187329536147615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566958,get4 s2566958 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566958 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b217ece2508f1 0xaec17e8b470366 0xad604f810b056a 0x5cc15dc479168d) (w 0xb142ac857685fb 0x44c4b982db0b52 0x2dfc078815f02a6 0x2b1453f8041025a)) (q (w 0x11e40608b510bbe 0x27c0da810b168e 0x12742b24153856a 0xbf40a945178a7a) (w 0x2be20a9c09f0216 0xbf65798d87085e 0x54c09d81b31979 0x14b659f83a882a7))) (q (q (w 0x2bcc2d18e3b1539 0x2bc413d88db18f6 0x9bc07980f90a5a 0x29fa296c319036e) (w 0x2422460c8db0182 0x1ac430e82fd19da 0x2bc457982af0c46 0x14b40de88c10bbe)) (q (w 0x3dc13d8297040a 0x1b3406080f301f2 0x246c0dc42058216 0x4b4296cd390276) (w 0x14b2102c10b040a 0x1de2296c12d0216 0x263c48445df8b46 0x149c29281d706fe)))) (q (q (q (w 0x159c177867e9183 0x18a434f82ab0772 0x12dc46086970d76 0x31ec28188db09aa) (w 0x35bc5788af30a7a 0x168c71d43b989ee 0x1ad440184b78ace 0x35bc1dc84d58afe)) (q (w 0x2bcc29e8c7b09ee 0x135457843b995e2 0x31ea26acaf318f6 0x12de578853d096e) (w 0x614238862f09b5 0x18a435d82ab1182 0xca425b86a90d3e 0x2bc429e8c7b0a06))) (q (q (w 0x6141f3867e896f 0x200c15585670aca 0x187435c86b50c52 0x1d5448984d5096e) (w 0x236c281853d0772 0x11ec5788c7b15e6 0x1a14421418583ea 0x42c0c2852c8557)) (q (w 0x61610282ab0d9a 0x200c1e584970ac9 0xac431086250ca2 0x12de03983a88773) (w 0xde41bf83171211 0x11e407c80ed0772 0x235427b8a0081db 0x12dc02e80ec8773))))) (q (q (q (q (w 0xee405b80f701e6 0x2bc457988db0a7a 0x1b3434281b9037a 0x42c10281850556) (w 0x2de04f82b502a6 0x42c05b846912d9 0x37c2076c153013e 0x54c076813f15aa)) (q (w 0x27e361809f0216 0x3b658e895b0f09 0x3392085c42f1acd 0xff44ff41538f0e) (w 0x8164418b10830b 0xaae11a83e31375 0x1b2215ac0af0d65 0xad43fd44699baa))) (q (q (w 0x1b4c27a86d4856b 0x13566b687b6896f 0xba296c7a70fb9 0x2c743ae402f8032) (w 0x13bc3d540ed81da 0x324c368462f8f5e 0x1ace2d287388d0b 0xf123c3c9630259)) (q (w 0x1ee21e2c4631142 0xfe432348c189da 0x10c1e843cd879a 0x15a429e852c87a3) (w 0x1946fc46478aca 0x22c564808c91ab 0x204710491b8646 0x256e51f89d4923f)))) (q (q (q (w 0x273a2c7c58f0a69 0x28f4567426184c2 0x297404a496d88e6 0xb241dd8e0292e7) (w 0x11cc5028a1717a6 0x275416c89728777 0x258422049738626 0x263e1c98313106a)) (q (w 0x2a92502c49d19e5 0xe4c18984431986 0x2a962ca818c94bb 0x2ffc2718ba70259) (w 0x5ce2398c7502e6 0x22fa271c53b1641 0x22fe45a80430082 0x3122450c8a1006d))) (q (q (w 0x7440dc44df89be 0x2b561408d369593 0x10c07280a31ae1 0x266420d4af980ba) (w 0x1f944ea49998622 0x1c5e38b887c8fcb 0xd6a58ec05d1a01 0xc542c284cb0366)) (q (w 0xb0c16289b514b2 0x167c2cc84b31066 0x2d2440481590b46 0x251a0acc4731606) (w 0x5d40f8812b0b32 0x56409f847312ea 0xeca259c59f1692 0x161452c483383e2)))))) (q (q (q (q (q (w 0x12cc45c8b251726 0x20240ac88330b3e 0xb5418a415988e6 0x11cc59289b70592) (w 0x49c51d44b382b2 0x168c2758bd9036e 0x22e40f8831506aa 0xb140ac8b25136e)) (q (w 0x167c23984b30766 0xb5452f44b38b32 0x28241cb82da8b0b 0x274416188338b3e) (w 0x16640ac84730b0a 0x240c0ba45859416 0x167c0f881eb1722 0x27442d1835503e6))) (q (q (w 0x161416282c70766 0x12cc0ac84731416 0x240e2d189b48b0b 0x16142628599058e) (w 0x20cc0ac49b58966 0x240a0acc9b50b32 0x161426285990586 0x167c2ad48338966)) (q (w 0x26cc4ba81410252 0x296416485990366 0x20cc0ac87e908e6 0x26d42598585098a) (w 0x4a4257855a8283 0x131431c8bbc898b 0x28f40a08a59092a 0x26d441982c902b2)))) (q (q (q (w 0x12cc2cc85850322 0x2b4073414188e6 0x4ec56440298052 0x64640e8d7282b3) (w 0xab2259c92103d1 0x39a262c0e50fde 0x105c4ae455b9002 0x210c69c8144882f)) (q (w 0x283c16441458d86 0x254a2c2c4e10986 0x266c3db48018626 0x1eec27884ef0f16) (w 0x114653184509067 0x392421c89914e9 0x30b436149039ad6 0x1f045428b289243))) (q (q (w 0x2bc481495384f6 0x35cc42a857c92bb 0x1ac42be4855884e 0x109421189c29367) (w 0x27541808a5a8847 0x26d60418c4a8603 0x161e1c985870e15 0x2b3a385ca050a65)) (q (w 0x270e2398977134e 0xb5e1648acf05ad 0x2f024e8c39707a9 0x28162cb8b9115ae) (w 0x28ee16185971721 0xd9433784291c19 0x315c2b188770d4e 0x162406f86bf1066))))) (q (q (q (q (w 0x5940b1809901f2 0x127451d812d0956 0xec29d8a051696 0x154429c8d1103d6) (w 0xf7415b8397179a 0xcbc2ca89d115ba 0x1384505830f0666 0xb5c0a082c3164a)) (q (w 0x37e2398a0f1386 0x11cc1cb89d71411 0x27441cb8a3682c7 0x1dda06fc0df02c6) (w 0x20e20b2c77916da 0xcbe36682d780ba 0x18844418bfd0436 0x9c0d681a70562))) (q (q (w 0x118c19e87fc8667 0x100454187bb06be 0x33d416c83dd07fa 0x17c03586f70d9a) (w 0xcf63ab82a700ba 0x10a6074860f11b1 0x67439f8333067a 0x33c41538c090eae)) (q (w 0xf7c2a489f28667 0x19a42308d7305d2 0x109c2f187ed0d62 0x13862ca87d8867b) (w 0x1b0a2a4cbdd0d85 0x154c688455180b6 0xf9423145538aaa 0x118c1c288a48aab)))) (q (q (q (w 0x1ff66198e008c1f 0x74428d859709d1 0x28c5ad41d1824e 0x13a653a89c1004e) (w 0x20ce10c889901c9 0x1ce243bcb131421 0xb6454b489987fa 0xa6c0b888ec9387)) (q (w 0x275e01a8d3893a3 0x2e52502c89d0d85 0x11d43728835066a 0xfc57f897716d2) (w 0x160219ac047008a 0xda41ac5350a76 0x1a0c2524a0b903a 0x17ee19185fa8d07))) (q (q (w 0x1240208af70fc1 0x284616983d2941f 0x347409f83551231 0x1f563ea87d6946f) (w 0x28ee5d98db312f5 0x8cc02f81011b39 0x331c4368ad48203 0xd142e683c894bf)) (q (w 0x1ac30785cd8686 0x119e23386708c1f 0x2ee2531c37f1a1d 0x20406f4a97827e) (w 0x20e418788e29593 0x217c5214ad786b2 0x1fbc53a485f884e 0x50463d4b1399ca))))))) (q (q (q (q (q (q (w 0xa0c3f84b1f8fc2 0x1b0a594c76b1b1a 0x270c4714b6d89d2 0x35e42f149c398f6) (w 0x302403584c496ff 0x13825c8c77f0eae 0xcf2270c7af084e 0x1a1c34c84db0246)) (q (w 0xc7453e86330972 0xf7c2ca87d9133a 0x138422f8a2307c2 0x1fb445d86b10cd2) (w 0x1eec3d789c10bc6 0x48e2ae87a100d6 0x117c6b981f90845 0xb8c40186690ace))) (q (q (w 0x203c4d585e50fda 0x41403589c1135a 0x1f5c3ab877f1812 0x7e41758422867b) (w 0x159c2b4845f1ae6 0x17943f688030cd2 0x136e072880f1066 0x862270c0bb12e1)) (q (w 0x5cc63d468783ae 0x30454f46998fc2 0x29f62d286c88f43 0x2c5a07dc0e101f5) (w 0x20c41f4b178196 0x3fe07f8108907f 0x341a084cb570911 0x16c05b40fb81f6)))) (q (q (q (w 0x2de1df879a80b7 0x1ce21dfc2b30da1 0x12c427344898b46 0x1ac39289c08963) (w 0x2fbc3e3873289cf 0x231c03589648e4b 0x1f1e2768b9e8f37 0x1df43b48c6f0fa1)) (q (w 0x21825c9c7d30eaa 0x218651d8a7506be 0x246a51dc3930835 0x242c3164b9b8472) (w 0x49c0c584b08c5b 0x30bc43e81750b3a 0x12c618782c306da 0x8d42b385210431))) (q (q (w 0x2e7e27887d89217 0x29de0a6817d14ed 0xab4132822b1229 0x178c3f686170c42) (w 0x7c132491581ce 0x30e4157401f84c6 0xf1c5ef845e977b 0x188431386510cde)) (q (w 0x23400180b29783 0x10941d540b38032 0x117c23182ed0006 0x174c337808d0116) (w 0x86441980190c22 0x6602f8103154e 0x118c00180ad1235 0x234072884b08be))))) (q (q (q (q (w 0x40c2e985bf0cde 0x14844d0400380be 0xb040ef80ad084a 0x17242e586050b56) (w 0xbc400283ad009e 0x7e4081808d0116 0xbac3168608809f 0x118c0568009084a)) (q (w 0x19cc072884b08be 0x13c2e885d50fda 0x24342b4821b03f2 0x6400186a70c22) (w 0xe1f8810300be 0x663ca82390dd5 0x116c22c85050abd 0x1ac434f85670aca))) (q (q (w 0x184430688830cde 0x36c4365404f9622 0x40c27885da8207 0x21c22a80f913a6) (w 0x77e04384550e9a 0x1b0c27985db13a5 0x21e22a808703be 0x21c0efc5a50ded)) (q (w 0x36c43618c1b09e6 0x13c40ef41f981f2 0x77a077c0ef0dd6 0x7e40778c1b0dc6) (w 0x38d436b40ef810e 0x155a0fcc5a503bf 0x154c109803f01ba 0x95418180430082)))) (q (q (q (w 0x1d3407c82a100ae 0x1b745b9804e80af 0x22e40cd80d8809f 0x4bc028804f1bb2) (w 0xaf436381b50456 0xa8c0e5829302de 0x13b436a818f0d8a 0x1b6c27786d30b36)) (q (w 0x1b5c27986c30b42 0x3bc07c874d0b4a 0x15c096404f88aa 0x251c1828ca680af) (w 0x319a06ccb4b08e6 0x149c2c0846f088a 0x186440586930d5e 0x3645b981d904c6))) (q (q (w 0x59c363827b00a2 0x4ec5768be5057a 0x96402b8129039e 0x166c36d86dd009e) (w 0x3e436a86d30b42 0x11543a6818f0d8a 0x1b0c27684ef03f2 0x3bc2d286d709e6)) (q (w 0x13dc4518708809f 0x40c361405798d6 0x3e436b84f309e2 0x13e2d2804f1982) (w 0xb7c39c80f91155 0x3760398e1e81b3 0x13c04380d91c29 0x41438f408788aa)))))) (q (q (q (q (q (w 0x4143c240d98eba 0x21ac6b340ef8e6a 0x17410e410384ce 0x13c4a088128337) (w 0x1e2c11c8da309e2 0x2bca0dac55d09e2 0x159c24e853d14b6 0x11e4441869f0ad2)) (q (w 0x73e04082948397 0x7e64a084f10fa9 0x1dca109c47f0a4d 0x95614180af0692) (w 0x9663c484f10f5d 0x1e5a14ac05f1065 0x34ca150c7d909e2 0xa8e63e8d2309f6))) (q (q (w 0x9642138b9f18f9 0xbc611c8294857b 0x9a21d5cc9f1601 0xbc21d6c7f5125e) (w 0x213467242f183b2 0x26c43fe4459927a 0xa62df866f0052 0x186c3fa8bf304d1)) (q (w 0x22dc588445b8c22 0x30cc074447f82ce 0x300c23085f1068a 0x1592282c5bf0cde) (w 0x189c35382b10cfe 0x109c30e45058a0a 0xe5405e8d708a43 0x7ac2a785348aaf)))) (q (q (q (w 0x83410185348abb 0x8361e78b488407 0x4c60988c430a4d 0xf3641c83cd13a9) (w 0x169c027c04f0da1 0x17261cb8b1a8abf 0x172e20889fd0b59 0x1ce22e8c5a3104d)) (q (w 0x3643b246058abe 0x6e45bb81ba81b3 0x3be07787c08377 0xb7a304c55f1435) (w 0xf744ea462d8abe 0x1ff607c8b668fab 0x11c078462d8c5a 0x3e4304807b030a))) (q (q (w 0x237a0c2c62d0ffa 0x168c70b46098102 0x157c0c287390d96 0x18160c286048c5b) (w 0xdcc1fe89d5104d 0x18b40c2855f08d2 0xf444a746058c0a 0xff4236844907a3)) (q (w 0x3e423487390286 0x2f2c2f344498abe 0x614224462d8456 0x157c39c8a1d0c0a) (w 0x1dc5b44449830a 0x20e62cf87388ffb 0x3e4236844b0285 0x112430281850abe))))) (q (q (q (q (w 0x22640c2855f0e72 0x61423481850abe 0x36c436141858abe 0x178c28389b28893) (w 0x112e035874301a2 0x115c1ad82cb1b31 0xb8c231445786be 0x10cc60b8d7d0792)) (q (w 0x29d4004821c88db 0x157e03587ed1106 0x1552302c53d0d19 0x1a1c29a45558cde) (w 0x19cc29d86130d0f 0x2752425c45f0d1a 0x184c10c484d91ce 0x22660ec821c8433))) (q (q (w 0x1ddc3da81fb0f51 0xa4c36141fb8e1a 0xad41a384e68527 0x1ecc3ca837f015e) (w 0x1d0c5f88dde856b 0x228e54486c2868f 0x29c20cbc1970f65 0xa0c54e48ab884e)) (q (w 0xa8c40d8d22916f 0x237e1d5812c9037 0x2fa41a185550c21 0x21746b945559b36) (w 0x206e40d853690bb 0xb2c4018e2b1011 0x2bc3fd88950bca 0x32c00148e780c2)))) (q (q (q (w 0x24363a386ad0e3e 0x1a0428584810949 0xdec21286330b8e 0xb8c1e3845f1ae6) (w 0x203c40188910cd2 0x2bc2f287ed0c6a 0x1d3c3a3871d0ff6 0x1d4a121c2390486)) (q (w 0x239c2f286350d56 0x1d1c38e87fb015e 0x136a1bdc2430e9e 0x90c48686c1015e) (w 0x2e6a121c6cd06f6 0x23410d845f000a 0x2ac2ea86130cd2 0x26b452486590ca2))) (q (q (w 0xbb421140059b5e 0x117c6b9896b0402 0x19a434f808b011a 0x196c32c86510baa) (w 0x1b02100c0651b5e 0x1fbc274433d867a 0x1b0a1bdc6c31aee 0x33422f442396b6)) (q (w 0x1754334808b0166 0x231400286590ca2 0x1611c8daf135a 0x22e259829b03d1) (w 0x14f415f89f51535 0x1aec328842706fe 0x118a059cd730cd2 0x20541c280e9068a)))))))) (q (q (q (q (q (q (q (w 0x224448583c6819b 0x1b0a259c8030b7a 0x35dc361417382e6 0x171e641876289d3) (w 0x17563618e130e6d 0x1b0a2e3c5c70ec9 0x201c3d4463596f2 0xaa61548e1a8cb7)) (q (w 0x387407446ab97d2 0x3343ae471d902a 0x3360358d470ebe 0x2ef4310855f1571) (w 0xa0c0ec8a73148e 0x171e6a385c68e6f 0x65a3f7c0a71611 0x22443ba88910966))) (q (q (w 0x35141f1824a832f 0x2bc7008b088497 0x11ac1f0806b06fe 0x1eba3bac6cd113e) (w 0x1aac52348078556 0x1aae31486130b82 0x12742b488251621 0x20960358898902b)) (q (w 0x1d7c6a3845d0ee1 0x2ca22ec6cd0ec6 0x20b46a2489987c6 0x26ec397482d87c6) (w 0x2316390873317de 0x1f42473c06b19d1 0x1d52485c7c909ea 0x362c03584f589ea)))) (q (q (q (w 0x7340b6415182a2 0x7362e286d282db 0xad603582b50edd 0x171614184590d89) (w 0x24363ab84ef0ea5 0x1ab63a386ad0edd 0x1dc248dc1bb1601 0x1d943b18d4710aa)) (q (w 0x212c0868668925f 0x1ac11a84da821b 0x282c3a1484b8eb6 0x222c2f14947884e) (w 0x441d0494f8506 0x2c9c10d846305c6 0x2ac441866f0792 0x1884313857b0866))) (q (q (w 0xa0c6378153098a 0x13b43e9496b846a 0x13ec3a949b38fb2 0x27f608e830293eb) (w 0x26f4519806b12d5 0x1b0471d88db15e2 0x287651a80369417 0x28d65c180370f29)) (q (w 0x268a4b5c3e312d5 0x32a453a4327864e 0x4fc1d5891a9493 0x2a2614084589237) (w 0x2cf254dc4ff0d85 0x2a9e23980df0082 0x2e8468e8a2105b6 0x1222510c473027e))))) (q (q (q (q (w 0xa0c49e4aed81c2 0x24f63c187590fba 0x2ce458dc05d1201 0x29946aa4b279ad2) (w 0x1efc6e18348967b 0x1f603e8b3c96b7 0x294c70c822b1bfd 0x2cf63fd85e30c2e)) (q (w 0x1b1c2cb8de50dba 0x246a5b9c4ff0d86 0x2dcc02e8b77806a 0x13fc361833f01c2) (w 0x271c65a834896e7 0xfbc1f5850496f3 0x29c4145828d015a 0x14f421388f70692))) (q (q (w 0x1d1c60085970ee2 0x11ec3b2875d0ede 0x51c19340ad8a06 0x189c30882b11622) (w 0x20cc13f827d0052 0x1d6c0ec823508b2 0x2bc27f8349084e 0x51e14184588053)) (q (w 0x2bc01487c10ea2 0xc9e21383488053 0xa4282c7790f0a 0x2b4057859716b6) (w 0x384244847b16e6 0xa0c58d8b3c8053 0x168c01440ad815e 0x28cc0568af28053)))) (q (q (q (w 0x1b0c6f285971442 0x1d9406686cc9637 0x1d44193875a819b 0x37c1068818864f) (w 0x223c1ee87a7025e 0x8363e0847309b6 0x17403580df0d99 0x136c529820c89b7)) (q (w 0x2de2106c235015e 0x14123d3c4f7067e 0x2d6c19387a7041a 0x2c6c36380af0b2e) (w 0x168c19f84ff0052 0x2a72014c0e10912 0x1ecc3778b650482 0x1e9e5b08ba08a0b))) (q (q (w 0x1ac421b80cb164d 0x188c1f983ed0fda 0x90452188850c42 0xa0c3d386ef0a0a) (w 0x165c5e387b50a7a 0x32e3d98763027e 0x2c5c55c8c17086d 0x116417783a50d62)) (q (w 0x221447b862300ce 0x31bc6ce8283100a 0x8d42cb87b50a7a 0x1ecc3b180cb0e9e) (w 0x3842d188488197 0x25ac0b186cc874b 0x1ed4510874f09b6 0x32c0a085970f52)))))) (q (q (q (q (q (w 0x1ddc48487b3074a 0x13fc36180290ec6 0x1c5c4ea4029867e 0x1f5436640cb86e6) (w 0x1d2c6378796874b 0xfb63b9875f0f2a 0x1f63ca807d19a1 0xaba21bc0290d95)) (q (w 0xd5a38bc6970c52 0xc1c1af88910b5e 0x185425e89930bca 0x239a2d7c37f015e) (w 0x11643a547a787c6 0x1e5c2ea8283015a 0x1dcc3af8bab0f2a 0xc6c20045d581c2))) (q (q (w 0x29c41458b81047e 0x21542138a19030e 0x275406583dd0eca 0x32e25a876f0a06) (w 0x1b343b28d4719d5 0x11ec25a80cb0b46 0x194a065c76f0a7a 0xb2c36684270972)) (q (w 0x2c1c3b28d47125e 0x31ac09f85a31a3a 0x14f406584790ed2 0x17543ae876f0ee2) (w 0x1b0a065c0290b2e 0x1f740c3c1ab015a 0x6ac36e431b8f06 0x20c46f46538d86)))) (q (q (q (w 0xb6409f88c3178e 0x1b72329cde50ca6 0x61c36e47739132 0x1b343b985df0fab) (w 0x1f4a2efc4b50ca6 0x16ba329c77d030e 0x14b436681b9004e 0x199458385190f82)) (q (w 0x379409f85a3015a 0x177c23c865318d6 0x165c2ea80cb0636 0x22ac3b240ad8052) (w 0x1dbc4ea83dd0b46 0x1ac2d185c68197 0x1dc429e80cb0d9a 0x17543b787471802))) (q (q (w 0x32e05680290b2e 0x1fec3a18027065d 0x24f430d85bf0c2a 0x1bf20dcc0af0eb2) (w 0x376c374431b9bb6 0x1b14178831b028e 0x26aa18dc9d505b2 0x17143ad81d9046a)) (q (w 0xd1c3c2432f815e 0xcbe366832f0e92 0x72e11a81cb0fe9 0x158c0138c3d0d51) (w 0x1e14374853d079a 0x296c097849d0396 0x11e40ec82f1160e 0x275418d83dd0d8a))))) (q (q (q (q (w 0x32c05781b9065e 0xa42cb85d5015a 0x1ee41f189ac8053 0x2022056c7d10eaa) (w 0xecc16482d50952 0x32e2398a3d03e2 0x6e63b28d471ae5 0x165c36387d50d91)) (q (w 0x254198851a8397 0x10040de849d124e 0x1b9c158856907f2 0x19b400186291006) (w 0xf746b981830ce6 0xc2d187648007 0x1dbc3b887471802 0x1dc4cd40038eba))) (q (q (w 0xc1c01384bd06f2 0x2a1c43e835b15ba 0x1f0218dc2d913aa 0x266c02e880f14a6) (w 0x249c20083890752 0xf7418d835f06da 0x168c05789d512da 0xd7c3968a22865f)) (q (w 0x59418d842706f2 0x2bc4ea83dd0ef2 0xc19785a30f0a 0xa44ea82d912da) (w 0xe0e584370b2e 0x273c655814f0b69 0x184c401828d0562 0x19b40a985470c52)))) (q (q (q (w 0x6e4213868d0ce6 0x168c3b786cd0eca 0x1d743b887471802 0x5960e585970052) (w 0x6e63ee820d0eb5 0xd6c0d985111171 0x2c8a106cb491012 0xb2418dc3910aa6)) (q (w 0x28f4597820d05aa 0xc6c493420d88e6 0x8362398b2f041a 0xc6e296884b0f81) (w 0xc6c5e1899d0bcd 0x178c45d89cb1b86 0xd5c01383070c2a 0x1f72197c0af06b6))) (q (q (w 0x2dfc3a1431b8636 0xd1e05787591b86 0x109c6b98d790cd5 0xd5e057889f0ea2) (w 0x8d41c4c06b14a5 0xc6c141834706ae 0x2bc19782cb015a 0x1e0c4a38778815b)) (q (w 0x2b4197c7490f0a 0x1b342cb85a3015b 0xc10681650396 0x1d521a3c029086e) (w 0x3442f3435786ae 0xa0c1ab806b14a6 0x203a1abc0af0636 0x1e0c3bc806b07c6))))))) (q (q (q (q (q (q (w 0xd7c1b983570e92 0x594057820d068e 0x165c01480030d9a 0x6e2106c1cb086e) (w 0x6e60a0832f0356 0x2b41af835719bd 0x1b340b281b90b46 0xa410686c30006)) (q (w 0x1b3c0e584370b2e 0xf7409788148007 0xa64ea8b0714b6 0xe07084890005) (w 0x59627880ad8dae 0x27546a341b98d96 0x9c4c941cb87ba 0x1fb4627891a841b))) (q (q (w 0xac42ad8621004e 0x2754366432f815e 0x26ec1a3c3dd07c6 0x8ac5d043578da2) (w 0x1b5c27986c306ae 0xd5e0dc80030db6 0x1b1c0c385990db9 0x1d920c3c6cf06ae)) (q (w 0x72c3b78c011376 0x5fc620877486af 0x1efc366837f11ce 0x26ea1b9c75903b2) (w 0x1b1436882ab074a 0x6e405686db0db2 0x2aac41943a5830e 0x275416c836a87f3)))) (q (q (q (w 0xff40ec83f886d7 0x1b121fcc9d50d8a 0x1b641fc86cd1a76 0x61c0dc86c7015e) (w 0x2cc41d2c6cf074a 0x10de03a889c87f3 0x11bc234817f03ae 0x13cc27686c3183a)) (q (w 0xc07086d70d8e 0x1b341bf81b9067e 0x15c20dcc3a5030a 0x1b642cc8be911f2) (w 0x1b140ec81850d9a 0x6e4362806b0d8e 0xfe41d281850d9a 0xf7410641b98d9e))) (q (q (w 0x2a0a106c9d5079a 0x836106840106be 0x30720dcc1b90d91 0x1b0a1d2c6c3063e) (w 0x11cc60e43f99236 0xe9627983a48953 0x223c1e7812f1691 0xc7c26d80df1032)) (q (w 0x26ec36683dd18f6 0x1e2c3a58d6f0556 0x3840b28bab0f2a 0xc0dc80ad074a) (w 0x37e0dc8003163e 0xc0b2c3570ed5 0x6e40a0818701be 0xe960c386d886af))))) (q (q (q (q (w 0x12f63a8889f1375 0x75c5a588030e15 0x1d0c4d5812f0bca 0x11cc25e84db111e) (w 0x20dc1d286cd015e 0x11cc1ab80ad0db6 0x37c0dc80030282 0xaac46040df830e)) (q (w 0x37c69580ac830f 0x1ce2056c6c90d9e 0x2b40dc80e10282 0x1182001c00319f6) (w 0x328a056c3610866 0x19bc23080e51362 0x189c1a2802b0fda 0xa0c52388510c42))) (q (q (w 0xfc0218c2681bf 0x214433280271196 0xa0c3de81bd0a32 0x165c5bb805d0dba) (w 0xc55f80e1027e 0x2c7413141b98d8e 0x18843f6880b01d2 0x11c41c04357855a)) (q (w 0xe0662684a486c3 0xd821d2c0670b6d 0x18cc326882f0cf2 0x2ac21882c10c6e) (w 0x39c30e80ad1362 0x1fb435d86b10cde 0x291c31086230c4e 0xb0636e82830a7a)))) (q (q (q (w 0x1b740a380e301bd 0x37e36d82c10d8a 0x1404405801f0749 0x18840ec8d9d0506) (w 0xfb43a58d6f0f2e 0xc205847b01be 0x311447c89a281bf 0x6e436240e38bf2)) (q (w 0x5f460880e28583 0x2a7447b814f05de 0x76411a8805109e 0x1b74141853d0582) (w 0x140c06f86db08f6 0x12d40dc86c70b2e 0xe0206fc6d11932 0x23dc40283ef029e))) (q (q (w 0x1182071c53d153a 0xb3c1a641b9982e 0x16dc608802b06c6 0xc1c29584710cf2) (w 0x108420d841d06f2 0xd8c4f842c1896a 0x1fac23083a70302 0x2b416088af0b02)) (q (w 0x1aec358866f04c6 0x28c055880b0c8a 0x2ef431086230c4e 0xa0c0ec84b5148e) (w 0xd1455c81b88303 0x266453341b98056 0x23dc0558c248583 0xb3e0a38d9d153a)))))) (q (q (q (q (q (w 0x1b5a1a6c2830a7a 0x2e8a1b0c4f101be 0x1f436643638456 0x26ea03ec79507c6) (w 0x1e4409f807d06c6 0x2f416043638f2a 0x1743848877088e 0x2c445f48ad5025e)) (q (w 0xb060ec88831016 0x1a4429583791489 0x17dc23889a30c1a 0x37242d984470be6) (w 0x33940e281c704fa 0x1b3416086210562 0x1d2c6b781d90556 0x1e5464586c306c6))) (q (q (w 0x12d423d83610f22 0xb0636380df0006 0xb0616080df0b51 0x38ca1b0cc1d0d85) (w 0x2a6a06fc0df0582 0x3343a342c19442 0xc1dd85970582 0xb02066ce3101be)) (q (w 0x2702160c0df0b2e 0x189c3f6866f0372 0xb3452388510c42 0x273458243638506) (w 0x2b40a6822d1afa 0x1ac43108669055a 0x5361ef85e30fda 0xe06327865106ed)))) (q (q (q (w 0xd2c0dc8ab90cd2 0x53407489c10056 0x1f7414183630e3a 0x1c720a6c2cd0eb2) (w 0x31940a682cd87c6 0x165c1dd86cd0582 0x33406f80030816 0xb062548da6829b)) (q (w 0x304a1b1c14d01be 0x38bc3668c65059a 0x11cc001814d06c6 0x2ae41c0414d81be) (w 0x1314310802b0696 0x179c6328c6f1626 0x13fc3618a210ea2 0xeec3e086cd0506))) (q (q (w 0x37c001840b0b2e 0x388c0a687bf019a 0x11cc25040cd829a 0xc8c31d800e829b) (w 0x33c01b837905d6 0x200c3378d110ad2 0x189c29d85450ca2 0x290c44286210c4a)) (q (w 0xb361f1828308f6 0x1b34166814d1add 0xc2cb83bb0f2e 0xb040a6c7950ebe) (w 0xb0606f80cd0f16 0x1d2c71782ab0d99 0x1e2c0a687910582 0x37c23980cd0f2a))))) (q (q (q (q (w 0x1146b840cd8006 0x37e09f889d14ca 0x108422080ed17c1 0xf8c2a0814d944e) (w 0xdc44b985970d9a 0xc36d86d10626 0x357406f42c1819a 0xc06682c11b4a)) (q (w 0x2f840a9875a8697 0x1084513436387c6 0x1f040358d9c8703 0x9c1bc8860874b) (w 0x110405e839f083e 0x1b340358a5f0e32 0x76451384210fca 0xc4c3b787590f7e))) (q (q (w 0xeee03584b2874f 0x311c21f8027073d 0x29a43ad84470e06 0x17a41dd87470eae) (w 0xf8c01b86730cda 0xc4c21087e50d9a 0xcce2798332888f 0x1c3a223c447144d)) (q (w 0x1ac69a8d9d10e6 0x76451387e50d9a 0x111c3b287510bce 0xc4c1a582c1074e) (w 0x35c2160c003019a 0x33416083991bb2 0x532066c6c90006 0x165c366878507c6)))) (q (q (q (w 0x536189897306e2 0x1b2c70b85a30199 0xd2e56c874a8583 0xe362398dd90719) (w 0x289c4b4887b14d5 0x33416083a78626 0xb0659880cd8006 0x289c0668aed03bd)) (q (w 0xb040708143087a 0x1f5a066c003019a 0x2992160c037146a 0x1744ca43cf879e) (w 0x29421a89010112 0x10c461440a58506 0x18742bf80ad1362 0x18a4358866f148e))) (q (q (w 0xa0c35486a10d4e 0x331437a44478a7a 0x8ac12083e31602 0x13dc22385650ac6) (w 0x14f423c8665093a 0x2f740eb8ada888f 0x22dc2b1822b0d42 0x14f4223878f00fa)) (q (w 0x165c24e8af30506 0x2bc423c8665027e 0x1b0c63d85031466 0xd34579407d928a) (w 0x1f44de82350b2e 0x31ec57889c71466 0x1f60708739019a 0x26c431b83eb1b21))))))))) (q (q (q (q (q (q (q (q (w 0x1f446d40ad815a 0x8d4014407d819a 0x110452040298d8a 0x1f740528719069b) (w 0x34742cb8a3705aa 0x1b1c3df87d118d6 0x1a461540a588f2 0x2af40d380e701d2)) (q (w 0x304434088a6888f 0x1aa4067856305d6 0x291a252c3e30ce6 0x129431485e9088e) (w 0x1f4c141853d17c2 0x2e843618c6b0b2e 0xf8c115823f047a 0x36b2223c9b50d9a))) (q (q (w 0x1aa401385e9069a 0xb5424e86471232 0x199409f8597146e 0x11e407089b51a3a) (w 0x31ac2cb87d2869b 0x1b1c22388b7069a 0x2944da86cd07c6 0x23f425d8356869b)) (q (w 0x8ac141853d004e 0x2e8424e87c11232 0x1cec332813f0b2e 0x1b1c052834d0f72) (w 0x307439f40a588f2 0x2092052c479014a 0x220c2af85b7143e 0xabc5de86210156)))) (q (q (q (w 0x36ac57a413f83b2 0x2dac4ea82d90802 0x2ff4667846c869b 0xac41a686cd00d6) (w 0x15ec31486130cde 0x29c435486a706be 0x14f454e85671026 0x1d1c60085970ee2)) (q (w 0x29423c87650396 0x1b6c00180cd00fa 0x1b6c0528c8c869b 0xd5e00180cd00fa) (w 0x9c01b8457019d 0x1ac1dd8b330cda 0xf8c45b875b03b2 0x111c1d28750888f))) (q (q (w 0xa4366859706ae 0x29423c86db069a 0x33ec00180cd00fa 0x1b240708739019a) (w 0x7c421b84988053 0x1f65d08b850732 0x1afa052c029107d 0x36f4515434d8306)) (q (w 0xdc24e84211192 0x202c328866f1c52 0x188431386290a76 0x2bcc1418a43110a) (w 0x1b0c5d085970456 0x33400183e3128a 0x29436686c70052 0x33463d86d10db6))))) (q (q (q (q (w 0x3a2052c0e10e72 0x6e60dc8ab900ce 0x2b40dc8acb01cd 0x19bc31087ed1362) (w 0x24920dccc6f0c4e 0x2cac66e8ab10976 0x389a1abc0e10e12 0x6e43c78357017a)) (q (w 0x2bcc63786230d62 0x6e636282350b2e 0x1b342cb8a0b15e5 0xc07086c70372) (w 0x29436d8029019a 0x33463d80cd138e 0x1f465640a59662 0x6e60148003019a))) (q (q (w 0x28ec21084e314e1 0xe4c1ee899b152a 0x43401b435793aa 0x3b2086c06b07c6) (w 0xe9603584c51526 0xe9405183990835 0x1b340868421046a 0x165c362823506ae)) (q (w 0xa436d81b9014a 0x14ec343410d8006 0xf744cd856700ba 0x15a21abc9d50726) (w 0x4dc168814b07ce 0x18fc32785f906ee 0x240558ab90b6e 0x1ac58989c117fa)))) (q (q (q (w 0x194440183570d9a 0x188431287ed1106 0x13e43e0828318de 0x1d943a885e70b2e) (w 0x102c23d810d0f72 0x6e4052833f019a 0x43600180290db6 0x117c09bc60b0435)) (q (w 0x28ec4aa8421025e 0x266c02e8a9505ee 0x1b141c983dd046a 0x6e4362414b93aa) (w 0xbde15586d685a3 0x2940a586cd05a2 0xc01486db0372 0x3340868c0b021a))) (q (q (w 0x168c36480e10e72 0x10ec1fd879c8007 0x33467d40298872 0x1be420c40038006) (w 0x363a014c9d50052 0x202c3fa82690266 0x13d43a940a59106 0x16fc0de845a821b)) (q (w 0x2bc11a86150ab6 0x6da0a5c1d90267 0xac40de81a308fe 0x52c01380a50c42) (w 0x1cf40ce84b50f8a 0x8d422c827f04fa 0x2960ec862f015e 0x52e441880b0759)))))) (q (q (q (q (q (w 0x29cc23084250c6d 0x188433482b10a1e 0xfbc09980270296 0x9f405289bb07d6) (w 0x24340ec823508b2 0x18bc057873d0026 0xc3638d4f1062 0x284421f40a58b2e)) (q (w 0x1fdc3668a27072a 0x1b5c27789bb0556 0x353c009890d046a 0x20c43f08477134e) (w 0x238c2cb8003014a 0x15fa052c0030b2e 0x27ac28f813398a6 0x4c4fa83ec836f))) (q (q (w 0x23dc35c82350c52 0xa0c652853d0c3a 0x1e7a0dcc5371a46 0x8d407142d18026) (w 0xa0c27d87530302 0x120c44187f481c7 0x1d2c716862103b2 0xb4407183ed0f1a)) (q (w 0x14f414181b90546 0x14dc6918ca50f3e 0x38e28180a50006 0x219c35887cf1c31) (w 0xa0c31086231016 0xba418e83a286af 0x35cc2308c3f003a 0x198433786af1396)))) (q (q (q (w 0xacc49e861b1016 0x1ecc62e80af1b72 0x1f74141833f0006 0x17044c6401d8ede) (w 0x160c0d986b90442 0x35746ad84211082 0xa0c521822b144e 0x160a110c1670626)) (q (w 0x202c35882670c06 0x160a174c6210c46 0xaa440586af0702 0x290c52382210eb2) (w 0x1344269816705d2 0x285c18986e50992 0x13f414186c3003a 0x11dc3e4876f0fba))) (q (q (w 0x2ca00ec4b50006 0x35521bbc6cd1a8e 0xde4241821b00ba 0x219c401840f0aca) (w 0x19cc334866d0c26 0x27cc4f884610642 0xfbc1f585030afa 0x15921d1c42714e2)) (q (w 0xe8c35a8803182a 0x293a1d1c4fd0a06 0x188c31386b10cde 0xfac1f783a30562) (w 0x23dc538828b051a 0x109c00987471802 0xe8e3b3853d0a06 0x32ec2bd8d43078d))))) (q (q (q (q (w 0x1d1c3668d4700d6 0x24c38243a59802 0x1d1c1d2855710de 0xe8c3b183130026) (w 0x12d400187710a7a 0xe9605280e3003a 0x17f21d6c0a50db9 0x6c0be8abb047e)) (q (w 0x218c4ec835711ee 0x14f405784271b72 0x120c10243fb8506 0x8d463788050c42) (w 0xa0c29e87ab0e9e 0xfee0d583fa840b 0xc1d68013040a 0x294071801d096a))) (q (q (w 0x28c22c4205874a 0xe542ab8d7101da 0x109611a84470d9a 0x299c50e89610d99) (w 0x28c20e891d0842 0x15fc35c85c104ce 0x10943ad8bcf0506 0x1344269801302ce)) (q (w 0x81450b83130992 0xc23b801d074a 0x30d200ec0e3014a 0x59c01185e9037a) (w 0x14f430e89d90d72 0x4ca102c6c30506 0x1c0470c880b0d5e 0x8ac141862d03ae)))) (q (q (q (w 0x904378823f047a 0xa0c38041338f7e 0x9c0d98914874b 0x1492212c4d106ba) (w 0x170434986af036e 0x6de331865f10ce 0x6dc6f383070849 0xe9403a80510312)) (q (w 0x1bc409986cd06fe 0x8ac11e8241047e 0xa0c29e80e308ee 0x1d4410288e9085a) (w 0x1ea432d86c3028e 0x1f0400187b709fa 0x140c00e87650f7e 0x27c2099c0a5096a))) (q (q (w 0x15fc2b28d63093e 0x189440586b11006 0x4cc52186210c46 0x196c102842d0856) (w 0x14f428184b50f52 0x2943e082830f7e 0x743db84fd0eca 0x8842f341338006)) (q (w 0x134c0b382e91486 0xc4c26484d10dca 0xa0c3618133142e 0x1d943db87c109fa) (w 0xc23b80e3003a 0xfec317401d814a 0x1f82071c0031a9e 0x34f46c480e3088a))))))) (q (q (q (q (q (q (w 0x12d4052800308ee 0xc00e8831003a 0x296001890b003b 0x4c0868235059d) (w 0xeb414180a50a7a 0x1354001801d1a5a 0x762d18003003a 0x289a052c17d0391)) (q (w 0x2e5c15640e3887a 0xc00e88268267 0x10c433a401d8d92 0x6262d187b6828f) (w 0x89a0dbc5a30f81 0x1a6c2a542059bf6 0xb3e0f28d248443 0x1f8a174c381006d))) (q (q (w 0x291c0fb81c5038e 0x1fb430b86211c32 0x7de52987fb0bc6 0x178c44585a30f7d) (w 0x291a1c0c2830ff6 0x38641338a4314ee 0x178c3f686170c42 0x1efa1d2c0af0506)) (q (w 0x16021d6c5a30566 0x11d429d85870842 0x9940eb8aff0a6a 0xfee1c986170d62) (w 0x35c2212c0771449 0x27b46b944378732 0x1fb445d86690822 0x172221dc4270bc6)))) (q (q (q (w 0x353a21fc8f70a76 0x20c2223c7dd0b2e 0x116e2cc85970026 0x11fe41584ef11a5) (w 0x2acc29f8a0312ad 0x99c01381d702ce 0x1fb440580e704ca 0xab4262862100ba)) (q (w 0x29cc28682208933 0x188415888210f8a 0x8d42f287ed1006 0x161422685928443) (w 0x9c559848705a6 0x88407280e700ba 0x9ec13e847f00de 0x14bc39e87e10932))) (q (q (w 0x243411a80af11c6 0x20b4155833c80df 0x384418806f0d9a 0xc486801d088e) (w 0x18bc2cc86c7015e 0xc223845b0b2e 0x28c5e0406f8dba 0x8ac57c82048443)) (q (w 0x1b5c15589bb121a 0xba41f186730bd2 0x297436685991062 0x165c3f0873d11c6) (w 0x740378003088e 0x9c04480e6840b 0x10844b483350f82 0x10644b0871b0146))))) (q (q (q (q (w 0xcf6189898f1002 0x8d467282611381 0x17a430980130eb6 0x6dc17486730c52) (w 0x13bc3ec833d0d9a 0x8143e58d231a42 0x74001844700de 0x188c1f6406f8d8e)) (q (w 0x7414180131116 0x252c0578349194a 0x15e400182a30d8e 0x168c3cf41b780de) (w 0xb220dbc003036e 0x360c1af82059876 0x2acc227846105a6 0x174311866b004e))) (q (q (w 0xe04445863d0eb2 0x1bc1418003075a 0x1ecc00e81b70d8e 0x8ac41e86fa84c3) (w 0x188c2f18a431302 0x1ecc05782831116 0xc742f68582867b 0x8c4116802302fa)) (q (w 0x257451189870d62 0x1d0c03585e314a6 0x984366833d0eb2 0x1efc6e184fd015e) (w 0x7400187c90f66 0x1b1c03782830af2 0x316a011c4b50a06 0x80c096426189fa)))) (q (q (q (w 0x59c1cb807115a2 0x1884013880b04ce 0x354c1158a431786 0xa0c00987a90cb6) (w 0x158405289d8867b 0x188c3358a471ae6 0x32843a784271116 0xa0c11f8235047a)) (q (w 0x188c44586ce814b 0x98428180a51486 0x812052c28301c2 0x2acc6c182d3124e) (w 0x1fc4013805d0d7a 0x1d442f38bc314a6 0xcf405287a90cb6 0x98436182830046))) (q (q (w 0x38400186c700de 0x188a052c01d036e 0x4c0868c6f1116 0x2944858d3109aa) (w 0x1bc141801d0006 0x20f437840a58d8e 0x35620dbc22b0482 0x99c167816700e2)) (q (w 0x174030880b0de2 0x2f0c5298621004e 0x1ea432d81b71486 0x314a0dbc2830026) (w 0x294450e88690642 0x8d411e874f084e 0x8161f18283047e 0x21743a78c9712d5)))))) (q (q (q (q (q (w 0xe22102c3e3040a 0x8143d487510bce 0x7425a8023036e 0x1b1c03782610d86) (w 0x1b3428180e10006 0x54c0864023814a 0x34c426a84270026 0x29436680231216)) (q (w 0x1b1c03782830006 0x15e42d440238b46 0x6de01180a580de 0x128c1c183c10ad1) (w 0x16e420a85f10c9e 0x10ac00d89a50b56 0x27744018267085a 0x188431186251016))) (q (q (w 0x198411580071486 0xe941b482250c2a 0x1b5c0f881f700ba 0xcfc2978283042a) (w 0xb22003c0af0fc2 0xdbc1e88d8315ae 0x1ac55586cd07fa 0x2f0c529802700ba)) (q (w 0x6dc003890d046a 0x8c3f0862f1a9e 0x1bc363801d0006 0xec44228bda800f) (w 0x200420c80450b92 0xfc1b4401b8626 0x8e05180e50b7e 0x89411381e51749)))) (q (q (q (w 0x6de1678a06808b 0x17403086fb008a 0x137c00d86cd0046 0x39a0f2c4370626) (w 0x22419a81f7804e 0x28c4c7871919b6 0x160c2dd846c840b 0x133c52384d302fa)) (q (w 0x1ac444886210cd2 0x1fb4118822d02ce 0x131448185e30bca 0x814366806b1382) (w 0x10dc05181e50eb2 0x1efc27e83130d86 0x15e43e4890b194a 0x88426241e58506))) (q (q (w 0x73600181cc840b 0x17402180231ae1 0x89e0138bb28443 0x1bc2011c02301d2) (w 0x1fb40118061036e 0x1141158a430c42 0x4c00d86cd0442 0xc4c26f82830af2)) (q (w 0x8d4210843e8037 0xc4c40086c50832 0x39405189c48047 0x40558266808b) (w 0x7743f1860702fa 0x291c4f5804500d2 0x19cc31485e90b82 0x8f42f3889f05d2))))) (q (q (q (q (w 0x12d4141823f046a 0x28c11340018626 0x1d444e08a7500c3 0x189c3f6866f05d2) (w 0x1b340008a430c42 0x6740e6801b0046 0x1bc00381e50506 0x82c001801d0d8e)) (q (w 0x54410240018006 0x31bc11a86cd07c6 0x1354009810d1c5e 0x3840f2800108ea) (w 0x1b1c03782830006 0x62d1801d000e 0x2a3429a401b814a 0x289c1cc81f10872))) (q (q (w 0x28c1fd40238442 0x1844e040a59002 0x1fb405286cd1626 0x243463786210c46) (w 0x238c6a7801b0046 0xa0c00380010fc2 0xc363806f0af2 0x261a000c6c9003a)) (q (w 0x1e21380d114f2 0x1b4c2778aed0dad 0x104c58685828037 0x8e2cc87dc803b) (w 0x600080030035 0xe313866f0d09 0x6e11881c70561 0x106a030c25118a9)))) (q (q (q (w 0x35cc1b2406f9bb2 0xe1c1ea40a588c6 0x5466d1880e8157 0x1120bec40312ed) (w 0xfdc6f74045903a 0x207c67c41b793aa 0x28ec21083b508be 0x1744ea83dd152a)) (q (w 0x1d920e3c3931336 0x16944b241cd8b4e 0xde400741dd831e 0x299c6b8863f05c2) (w 0x1a40518ab90e06 0x194407480e7188e 0xba433986690bd2 0xcfc23d81dd0626))) (q (q (w 0x63c44f87590d9a 0x340c3ad41e588aa 0x2f402387030886 0x7741898bb3073e) (w 0x1d6444f81e5004e 0x17ea0eec455031e 0x117c1be82e30022 0x4644983c908c6)) (q (w 0x13e400885a50495 0x79622a86cd0daa 0x8164498d4308bd 0x5240f282e90db5) (w 0x16f44488669104a 0x29d459985e50fda 0x764366806b08f6 0x13b42ed41e583ba)))))))) (q (q (q (q (q (q (w 0x288a110c6d50417 0xd7c0518a270842 0x9c1108b951766 0x1b340ee806b03ca) (w 0x11cc10341dd9a32 0x1120eec1dd0442 0x73418982e907c6 0x1d1c035820b0ed2)) (q (w 0x63c36681dd0ede 0x11e42d289c2808b 0x1b420e6c04513aa 0xd7c051899306d6) (w 0x24ac4bd8a55004e 0xb640e683131986 0x73602289d507ba 0x73401481c70da1))) (q (q (w 0x30c41344029808a 0x6a409a82e30646 0x20941e48463006e 0x185c2de88910cd2) (w 0x178c2f287ed06fa 0x7640358a751126 0x1d2c3ca802d07c6 0x116070818f09fe)) (q (w 0x19a441281490021 0x17943f685bd1122 0x7640358a751316 0x2c69f821c8023) (w 0xbc0a8400b8012 0x2c22a80e10c1e 0x1ac0ec847b0022 0x11601480450b4a)))) (q (q (q (w 0x1e5427885a50fad 0xa46e6804507c6 0x173423140458d9a 0x1d1c6a3838500d6) (w 0x63c22a80450ebe 0x38ca022c6cd0052 0x1cc43ca41518b4e 0x5462d28150838f)) (q (w 0x81a022c0451a31 0x7762d281cd863e 0xe5405e8a0f0849 0x340c105c6bf03cb) (w 0x1142cd87970dd6 0xd2c02f8c5703ba 0x2cda113c18f0052 0x2b633d80ad08e2))) (q (q (w 0x62113ce17044d 0x340c35f8c0d03ca 0x1142cd81f90f2e 0x315c0ee818f0696) (w 0x34542bf41e58052 0x8bc30b86b1050e 0x8be074898b0bc6 0xac1a28ab9101d)) (q (w 0x13c43ec80ad045e 0x11ec62b822703ca 0x7642cd81f918f2 0xa40ee818f0696) (w 0x334400b820a8057 0xd2c0ec859b0f2e 0x1140158e17031e 0xa4556802903ba))))) (q (q (q (q (w 0x11620080aa8057 0xa40a885a50055 0x2cc2cd875a8053 0x259444f874f096a) (w 0xae22a818f0eb2 0x2ae3d787a70fad 0x2c42d802f1381 0x1ac19f8011004e)) (q (w 0xf8c1b9400b83b2 0x13b4279800b08d6 0x63c366802b0156 0x1bda005c33f08aa) (w 0x36343eb82f1041a 0x20dc23c82d913aa 0xde40bf86ce8023 0xae279833f1336))) (q (q (w 0xbe4ea82fb10f9 0x149c3da853d0f65 0x16fc34887fb0157 0x4bc10e86110c1a) (w 0x131c5f18b8912aa 0x17403b8add005e 0x13cc361859b0056 0x11e40ec84b50022)) (q (w 0x275441b86c508de 0xa423d818f0016 0x318a005c6c708aa 0x219c504899d058e) (w 0x35cc4d0866906f2 0x32842cd875b084e 0x63c4b2889f0e9e 0x1d0a008c4550052)))) (q (q (q (w 0x1e644d9824b0322 0xb5400a402b88aa 0x27418281611012 0xbe02881190136) (w 0x14e2028c405159d 0xcaa03bc0430082 0x26e22a8b3911d2 0x1bbc00282cb1161)) (q (w 0x160358cd3015e 0x142c36d8d930ad1 0x179440186d7015b 0xbc00289c1101e) (w 0x1154028806b0136 0x166c015847300ee 0x2c01486cd0022 0x222c0ff89cc800b))) (q (q (w 0x3442f1844b06ce 0x35142968743084e 0x11ac1f183df07c2 0x44035859b000a) (w 0x2c22a80290d9a 0x20dc2398cfa800b 0xba002c00b000a 0x90c02886e700ee)) (q (w 0x11cc26d88370d5a 0x1d8c3a38dc70396 0x63c00580050ede 0x169422a802901c2) (w 0x32842cb8326800b 0x63c3a5834b0e9e 0x29a43cb400b88aa 0x166c15e83490f22)))))) (q (q (q (w 0x1412c80af18ae 0xf8c15a40118052 0x172c1bc87f28057 0xd243ca879719a2) (w 0xac366859b057a 0x2bc0ec801107ba 0xa400282590016 0x462d28005155a)) (q (w 0x27045d584f11b19 0x1b3416086730bd2 0x38463d82bd02c6 0x44005859b0b4a) (w 0x169c3688029000a 0x2e58f8e32800b 0x2bc339894d1901 0x12008c99308c6))) (q (q (w 0x10bc68740058b42 0x1d3401e82fe8053 0xb546618d7112f6 0x357407c8441017a) (w 0x169c02780048057 0x2182002c5a5104e 0x9c20e83790842 0xbe5d983131ae2)) (q (w 0x13e03689971965 0x1b0204dc8d50ddd 0x36c439e40d1800a 0x3446d88da481c3) (w 0x16943f081198b4a 0x2a3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,11843944725587562201120),(2,12953534495),(3,4198810400709563766922617561538582),(5,1080983771161706592),(7,846849518089030855946956030024),(8,36225154660049913781514436500005314574),(9,126456119107681),(11,4612122900030191558685),(12,9150512885651294593079),(13,11806425149669825126432),(14,7708172374925484602595248007774234),(15,1414163272303001611),(17,136354542354552),(20,4612095891077415190557),(21,4766938252864292741016549305065505),(22,113260301246479),(23,4766908537162942745316768503562271),(25,102816619053134),(27,12987052816778924843040),(34,8523382168583398432918),(38,41210611604508805926315721856813498400),(39,61479127544630898358499888816436994058),(40,74962071826276326110314610),(41,123155503390753),(42,8117414168678488031372),(43,6494019613304059420700),(44,65289853400915678606860438),(45,5030609566527761580877169369702446),(48,136901480013993),(55,8671010167118389461106),(56,1085468127255675049),(59,15167840370),(62,579425761932179411167731900530),(67,794657),(68,710606902395427608525661249562),(69,6899870505871676227698),(71,968390482010407065),(72,8006819269330750095513),(73,309521584070553915114050027549),(74,1085484072322023622),(77,767588716422459951173956198438),(79,69823362131476081516896302),(82,871582331249792817666055667744),(85,916151800548384033570558787634),(86,113648177313444974033510455),(89,20771641890459601515178760084308738080),(91,71284395073505132211378290059744043040),(100,15705358542),(101,8892389116447921987698),(102,9150643533478849101855),(103,12987052816778589241376),(104,12953534622),(105,2332717292293651395036583345496090),(106,940939013525403961419945697309),(108,8265006138415519318049),(109,1121524412870746278),(110,1008911880318820385),(111,71032915284523647956803734),(112,1080990368298959007),(113,1058469622188728477),(117,16624574865262352122691598),(118,1135012671697158205),(119,9298167925029865488417),(125,4543799551110257259754182165364767),(127,3579082731498452017181),(128,37783174906860529969782809),(129,284754017687187867269845041178),(132,8670987630975357657242),(133,104576695600647841765367834),(134,128658296979510),(140,113812407009440),(141,725165861937872960),(145,338961118836927814842548535442753462722586),(146,222104838832168),(152,4126059831970073725397927969633190445918314540),(153,37783211994006760236449824),(155,1589801458478661654),(156,100616656707630),(159,1282431698577887532887232733366566249744826399),(160,1058472921126355058),(161,105563720744993),(162,8671005645374336647214),(163,2535600813684069096083428248813612),(165,8377068488243220769338017951662106),(166,2687559700233746509268566736128116949133033504),(168,126456790728864),(169,299610809352780439751368302624),(170,16108044367),(172,1085494515534733454),(178,337599989511235781381985995630047201280032),(181,8523238035801391882410),(182,8892366574258851537069),(185,8855495628299160141870),(187,15906595021),(190,9187464955233519714418),(191,19109802617489906538005272892369387551),(192,175867882701268329260168837000387517088950471882965023),(193,4612122915974116999197),(194,1761313),(195,579423642696077408315296374816),(196,132506587021408),(197,129206173704365),(198,9298240006267967332527),(199,1581239),(200,10588994101595125514272),(203,69955653855569445169670854628402978838),(204,1135037413930401981),(205,1396198901304148006),(207,6369444173129812637842476311650351),(209,3288653839),(213,37782289463144991374442527),(216,97318255845422),(218,343044507239949359496563896588254346403865),(219,9187518998432672448654),(220,343045836589639601734513444756127257993248),(221,833264898855452814),(223,9298023790046486437952),(225,765690009562390577),(227,9150512885652033036366),(228,4132304886632685076520),(229,74961924220789191112073274),(230,1117024663681745010),(231,127008291610783),(232,72846414752957380297089193),(233,132504104607790),(237,2140065535520910950406),(239,1966286),(240,72844680538322124993282214),(241,100617327837352),(244,6936818041063652671602),(245,12148170866),(247,70730646931632093517963423),(248,12282388594),(249,12550824050),(251,1288108110657085466),(252,9298276037812422615155),(253,623989487689375270816709279792),(254,114859759342597481028821024),(256,164715609056293214608402239853931062886425),(257,115461137539186),(258,479156623139417778155876111317073861459982),(259,136354610241650),(260,9150449855604658192552),(265,111829918476949987696984103),(268,1950089428668399638),(271,846816880043695580120248672326),(272,1917121),(276,8597025012095827361942),(283,17833574498879822037737478),(285,11806208973589042167833),(290,1008911880251703329),(291,517249968773450285720801619279105248075823),(294,136355549888632),(298,34231515423619814515075923824446013471),(299,75264635128894884081279129),(300,131956026753114),(301,69823436008529866393845783),(329,106115422855214),(330,16926990841650492131721241),(336,138554572914812),(337,9298194960924501876829),(340,6368961373794592712843636861444142),(341,36574175444400187866800160),(345,136354878382177),(347,15167873138),(348,1035946124346056878),(349,8634116675671562698867),(350,9298239996920775581789),(351,19109802627395240610011181250073182240),(352,871584749913088770774127009824),(358,2620652002506025054251688039693875134037688352),(360,1035951073423450233),(363,1040449725315268631),(366,29079742750146929419105613692732178458),(367,123158188490785),(372,871580820129416288927610495008),(377,986402131404865678),(378,995414828620832910),(379,72540013725840585167134752),(380,1085497268139065425),(382,9298212968722586116187),(384,1040455773166624969),(385,6789158511833712345236),(388,12765628834200420605963),(395,1053962723422486682),(396,1058448728581857422),(397,23021416385294900060731287759221440807959687061530),(399,131956630732914),(406,113813212414094),(407,38385170492553433296406812990801969183),(409,614090802672497231485666066463),(412,1085495068377850032),(413,102816485195809),(419,1040445321497026649),(421,131955221250102),(422,5755947154283021475896),(427,6510963002542203947807878729392159),(432,9150666051479267631150),(433,41874373565388964303945757211415248928),(436,1059731987518848873676346228762),(437,1058472921126330575),(440,1085494517682487497),(442,123159598211278),(443,22655773353403843832775107632736926480244796768288),(445,4766829272729370187430001906024479),(454,1058472920723660914),(456,14295916658),(459,14430134386),(460,14698569842),(461,981904030141407347),(464,3431468238265322127366),(465,185597648334988091262939973154323554108981923946119200),(467,1058472921126363343),(468,1116998272919207993),(469,1040432131384664214),(473,124259109585010),(476,9298212968722585886781),(477,1042382087327481035551121268767),(478,66801121486524786960179350),(479,136354878718135),(482,240186967199498103152342990870),(486,1040449725315358862),(487,968389931717550246),(489,968389382297403545),(492,8670956116774760267930),(500,12618117929805699014681),(502,6490995069909336106780441988153376),(506,19109802617489906722472713629464903711),(508,1040432129304018990),(511,136903627759817),(512,119311441690777),(514,1117015867454570701),(515,1008925627905581208),(523,8154447287109207810198),(524,990912328974811250),(529,1058448727105191982),(532,160949132097927575430135726094),(541,710642567847198789508945674266),(544,121510733349021),(546,9298240006267967594703),(548,113810192195630),(552,76170591772482038731997334),(555,281777395940179522902717084389051325669398),(556,299616248522722925113529073690),(558,41875712459469587563888729095205036090),(562,299616551934913576221182001177),(563,284745856257174233466464870422),(564,105563720712225),(565,9150593986729276547159),(566,8276094731445308140653526317793302),(569,129208120270962),(571,15436898419),(572,15705333875),(574,14161477815),(575,594280739175997852730553507899),(578,93469629595694),(579,1035927981598785678),(580,132504037343265),(587,1040455769877454919),(592,124259512279154),(595,37783211994004011390222378),(598,1121523315976560841),(600,72846451569883784362279086),(601,1042382087327481035551121268758),(603,1917158),(607,1418687215110324256),(610,19647258430245742634549270),(614,8670987641972487217325),(618,128658297323616),(621,8671010108833265868823),(622,1085496717511073962),(624,842273747042017394),(626,1058458625931321514),(627,26297162157928485549760538),(628,96722736381093845670412320),(642,41210489810997543241977035699951992864),(644,37783101264017565484982304),(651,13873000950870357991480),(654,343045836346250665029640582780883600605216),(656,114852565094406982325723196),(657,128658297061440),(660,111829918476942290041921591),(662,9298276029016866521177),(664,1135030264956944477),(665,134155586650226),(666,134154512908402),(667,126457663143994),(668,124258908258418),(676,1040432681274720302),(678,1121520566325100658),(679,136905640812658),(680,118210050646062),(681,9150643533480057020530),(682,156546007458148055864755836975851614969878),(683,1058466323385409693),(684,1135041810500321395),(686,136903292002418),(694,131955221004312),(697,136903627563122),(698,75264229494205337832972438),(701,849264650346164774728439889952),(710,284755831075917288663650066470),(711,9150580471538992431218),(726,13651153631026661179442),(728,986375740105891990),(731,27179171846),(733,224853617901608),(734,3449143),(735,3514655),(736,3547451),(737,37782916774058281973399612),(743,623992510224929416717212721184),(744,1884385),(745,3514649),(747,129205167022126),(748,120410617782426),(750,128658297241686),(752,120960977617055),(755,9150593972441799458873),(756,3547423),(757,4612208486017445355549),(759,932341891298746414),(760,213310893555784),(761,3187043),(762,309514329630138468605683433504),(766,32038452888361113923944458),(768,1103511113872875695),(770,309521584070576447957741535264),(772,118761685950623),(777,3547447),(779,3416379),(782,14020088512500852293692),(783,1035948325248549047),(788,3547457),(789,3187015),(791,131956832157786),(792,120960977658043),(793,222656742391880),(794,1058470170803527726),(795,224306009833544),(796,1121520563573293170),(798,309519467786282299260091490318),(800,3187019),(801,1032495794575179479080858001434),(804,126457662865432),(805,3187027),(808,3383639),(810,284755528881373903497283764246),(811,3514711),(813,8265123232001669980187),(814,27808651527870649867649038),(816,3514715),(819,11585118278274758623261),(823,3514721),(824,11806208973589243494429),(827,2535600813684069078067930227703852),(830,1445719259778662482),(831,33853797224871843798065196),(833,15053047625036465766440),(834,12987642858157554401312),(836,299610809168213914324107051039),(837,11585253399457786454071),(838,36574286124867380379582496),(839,2535600816705977789725482202652727),(844,1080977172817371250),(846,37783396492984790827851801),(849,1040440377856114857),(850,7084369466306188484638),(853,71947000857817276047921273643926290454),(856,3416445),(857,132506184826913),(861,3383667),(879,7895909108658951888924),(880,9150296712869919252510),(881,716155913233113112),(882,1058466323519627468),(886,963870386419859479),(907,1670871199909281824),(914,41210611604507597074156980532410581022),(923,556722723802846370701950493530135640408095),(924,123158188507169),(928,128657893621807),(929,86441553801713007995387935),(930,1135009921911193679),(944,8265105217604838694970),(950,85772108046369),(957,131956831944768),(960,118761685508210),(963,1080969475564863656),(969,120960977199218),(972,131957100593242),(973,8855491097759551512599),(975,126458871267424),(976,103366643671154),(977,1044962122311065646),(978,1117015867252736089),(984,9298140883638609731611),(993,1414228700761129019),(995,8634085150470546792537),(998,1085494517078237230),(1005,777502511240898437642916806682),(1007,12550840477),(1008,16108011726),(1010,1040453024387555530),(1011,2535585955985303265378411156332566),(1012,1067469673812541582),(1013,37782916774043986778521632),(1014,3383583),(1015,27808651527870649867673622),(1017,118761685926041),(1018,11437526296992653131814),(1019,9150621011629736509529),(1020,9150666047626010296409),(1021,10551947470165694996502),(1022,1035946125620879474),(1023,106394770402113081544810528),(1024,8670956121173276180594),(1025,3449209),(1027,4868318083307114444611828096360480),(1029,3383611),(1030,2892091),(1032,3088737),(1033,36574286124865180886564896),(1035,8486484160886587252763),(1037,5111736738432350287052876932456473),(1040,1966183),(1041,131951999377438),(1042,93695994163116321102151711),(1043,1966310),(1044,2072806),(1045,8855301932278463569979),(1048,131956832206944),(1050,114855701297610190408613948),(1051,9150666051479267893455),(1052,136902083854369),(1053,11806479192865622130736),(1054,101167351930994),(1056,1035945575932575886),(1057,11474266657253639839758),(1058,1135043461982617785),(1059,846779546565165170),(1060,8265123235304366096417),(1062,8855477610054239772814),(1064,19647258394216945615552526),(1065,132503030833198),(1066,37783211994024354503131168),(1067,968361891486441614),(1068,932341340871843994),(1070,309514329630174497402702463008),(1071,309514329630138468605683499040),(1073,309520072249192106574746091552),(1074,37783211921949166198456352),(1075,3383643),(1077,2842939),(1078,2580767),(1080,37783211917454912755327005),(1082,29319845686888028388589600),(1084,1842040971433844776),(1086,1040449725382910154),(1087,8264857495984155508782),(1088,932356186829086879),(1089,3383607),(1090,36574286084320138514333728),(1091,2629943),(1092,19647073926779507122053142),(1093,1032479775902164654429017956383),(1094,2810167),(1096,3449175),(1098,26599578080260235488083990),(1099,309521584070549423609117614102),(1100,2535600816706494325583344669671456),(1101,1292563332980850710),(1103,9150593984536427307062),(1104,12655011423452152913952),(1105,1121523314097201198),(1106,131955221053470),(1108,131955221332032),(1110,102815075917977),(1111,29319845722916825407553568),(1113,1062978718233223343),(1114,932341340804694166),(1115,309521584070535900715809177632),(1116,1062978720179241074),(1117,3416411),(1118,34760011924706101771321366),(1119,71032915230462858631528562),(1122,5030631850959625915637973905571870),(1123,131957100101662),(1126,126457662914590),(1127,128656686170142),(1128,1134992872366907451),(1130,11437526309087280939033),(1131,113262583087151),(1132,19647110820264355939139598),(1133,128656686448704),(1134,8265123215508995563547),(1136,14430150809),(1137,16108044518),(1138,102816686727321),(1139,284753715345052498620269723679),(1140,1135030266030686301),(1141,129206173802669),(1142,12617998506),(1143,1053962173465280654),(1144,3039553),(1145,11843354666614263267366),(1146,103366643867802),(1147,37783211921949166198521888),(1149,102816753819802),(1151,98967926169768),(1154,1053945129088696474),(1155,1135043461982617789),(1156,128657491869786),(1157,136355147202680),(1159,9298275992726473170974),(1160,126457663193152),(1161,9150639008432972570679),(1163,4464580488031405129753),(1166,76170591763467142023053466),(1167,1040449725315539103),(1168,9187537021624724111406),(1169,1116976274834137143),(1171,132505379938511),(1172,856729468851143229779579912251),(1174,309521583664748077784295014425),(1176,986406526565662834),(1177,120410953302203),(1178,1053962723153674399),(1179,120960977617083),(1180,103915594293390),(1181,96218677321870),(1183,113810124955694),(1184,9298276019114752237646),(1185,1116980129165148250),(1186,15705161775),(1188,120960977199255),(1190,8043600154838469697559),(1191,710615365687965782955581202463),(1192,777500097263769103972054827067),(1193,76170591641860600329142333),(1194,1044962121573064870),(1196,4543789635498434097596882393235481),(1197,1121523315238363340),(1199,936862535503962271),(1201,131954281717937),(1202,131957100298294),(1203,1116998273120706712),(1207,842273746773524594),(1208,842273747041992818),(1209,8892389116448727556303),(1210,124257364795506),(1212,123707608785049),(1214,118211594494102),(1215,1135043461982658740),(1217,120409074098346),(1218,124807925784691),(1220,127007620407462),(1223,72846451587902581052252274),(1224,134702725243050),(1229,1040449725517127830),(1231,1013413832088191132),(1233,767611684168065468537604784168),(1236,1040449725315604594),(1238,26599578080272879938953242),(1239,1085494518957400233),(1241,138554573144188),(1243,1058472919582457970),(1244,1008911880251736097),(1245,36574175444400737622622240),(1246,128656686366774),(1247,118209782366374),(1248,10551929453568162258970),(1251,128657894522976),(1252,126457662898204),(1255,11437373169657520209951),(1256,129205167038621),(1257,123158188458017),(1258,127008090284239),(1259,8670897558982810214558),(1261,8375664083211111284851),(1262,1032495794575179479632694444058),(1263,127000640020519),(1264,101167351980146),(1265,96723215973969593341706272),(1266,76171182131347190535807180),(1267,940939013525403965817992208413),(1268,9297870667657008095262),(1271,103367400765086945107173401),(1275,8670956116774760177821),(1276,65289373785574159936569492),(1277,7018337710537631101633530939990094),(1278,4543735175809846280925967297986708),(1279,972895731106177177),(1280,9298086840439994327101),(1282,1040432131183132718),(1284,76171477279255118197964914),(1286,10604478497),(1289,1139534962686836850),(1290,846853145309220565352855535686),(1292,37783211944481459865616416),(1293,105563586494497),(1294,309521583812322030925807845408),(1299,129207382008015),(1300,932346290217803935),(1301,777500097263769101223275757627),(1302,127008090284233),(1303,842274297670320242),(1304,139100906021032),(1305,128656686399546),(1306,871584748658291338996532043808),(1308,37782916796570231252451357),(1310,1085496717980852429),(1311,136903762043084),(1313,11806479192865622130720),(1315,11806479192865622065184),(1316,26296202859673312393682958),(1317,102816619479190),(1318,1135041810500395123),(1320,309514329630174497402702397472),(1323,846779546565034098),(1324,16376414322),(1327,29318849468124207614500886),(1328,14352044313792586801162),(1329,309519769833269774274917711901),(1330,116010759012502),(1331,986399382491603098),(1332,37783396492999085485949016),(1334,8043645193034236928064),(1335,1414215499172503594),(1336,36574286124867380446691360),(1337,1842034374364004401),(1338,10551929453568162258958),(1341,121510599155912),(1342,1974336),(1343,623992811276126011666770133146),(1344,120410080764018),(1345,1058460275534569670),(1346,103366643654770),(1348,299616248522718419313334919194),(1349,102815746965618),(1351,2150160748464657939917601346150427),(1352,120960977641626),(1353,120960977182834),(1354,127008023109787),(1355,1040432130981879922),(1356,8265123215508995792923),(1358,309521584070535900715876286496),(1359,103366643630194),(1360,101167351988383),(1361,27808651550416138681237526),(1362,9187559541825710022831),(1363,76171477279255118399086706),(1364,106115557187752),(1365,83566574952471),(1366,131955221282874),(1367,104576326562183576145059869),(1368,14020088505352482938909),(1369,968387732626915470),(1370,8043465012764586795031),(1371,103916399558813),(1373,11806479223652350337056),(1374,1747432393037717551),(1376,1824007878944710662),(1377,1819489987075645487),(1378,102816485294234),(1379,29319808829438023770046493),(1380,1058472920454783090),(1382,1058449279075868826),(1385,120407194804366),(1387,72543482213691981294649486),(1391,1013412731167154318),(1392,936862535235526815),(1393,4178651795082777512440015679045646),(1394,869297544567799922),(1395,8670987648019868508330),(1396,8670987648019868377263),(1397,8597218666330316988586),(1399,10551947455322220896270),(1400,136355147006072),(1401,138554170261628),(1403,8523382168583801094294),(1405,9298023808193931911324),(1406,37783396492986988307603485),(1409,1040455772025569454),(1411,1040455773166624934),(1412,27808651527870649867649046),(1413,8523413693780991590574),(1415,8855446083207043825806),(1416,11437499272096421175334),(1417,299607786041985620508739362830),(1418,7505105637502890508614596360028190),(1420,614085967264501865862002835606),(1424,16375799922),(1426,129207784546474),(1428,4868318102953192130084776423186457),(1430,12987070831177165439005),(1431,1085496717980590253),(1433,26296202859679909463449614),(1434,120407261962393),(1437,103366643802285),(1439,102815008759950),(1440,4543646026293627706599692049244219),(1441,64987511270063823201181838),(1442,120410080772283),(1443,1040455773099507878),(1446,102816753819818),(1447,101716571013289),(1448,842274846889312426),(1449,139100771688618),(1450,100616455323807),(1451,1139539913509036205),(1452,842268248410013742),(1454,1135026963334570077),(1455,1008893738108059706),(1457,102815948431406),(1459,118208238706845),(1460,1035946125620854898),(1462,708172733762614003680923615263),(1463,842274846687944858),(1464,134153036587122),(1466,103366643630231),(1469,37783211921949165929889821),(1470,539776616992758523024604848150),(1473,12987016787981905813536),(1475,139100771557490),(1477,9298167939323516395550),(1478,1589803657770450986),(1479,1121523315976298665),(1480,41210936123061253803760776063729524762),(1481,6490995069910369124448569723273248),(1482,1058466322915647630),(1484,8265105228602035347534),(1486,9150296712870456139806),(1487,138554572243023),(1489,12349530278),(1491,1040455770481967273),(1492,8892344068353730928655),(1494,70730646931632093518160014),(1495,9298167934925336166493),(1496,29319845686888028321480733),(1497,1058466322848104590),(1498,103916131229846),(1499,100616052662429),(1500,100616455315570),(1501,96768432914478),(1502,284745856294081232413839851546),(1503,12987489698378708353056),(1506,9298240006267967209642),(1507,1085496714558021798),(1508,12617998487),(1510,124259243876466),(1512,129205234262062),(1514,6899906535768945041562),(1515,103367622207080622914215958),(1520,309521584070576447957808676896),(1521,1040437628540108969),(1523,8523364137141049614495),(1524,11437499272096421175318),(1525,1139513522210095258),(1526,15705358383),(1527,9150449851754554531870),(1530,981871590654828571),(1531,15200680102428179562528),(1532,1916975),(1533,986406526230118514),(1536,9150449853955188408377),(1538,1135036313881682090),(1539,777516413555760094553181634604),(1543,14497276083),(1548,1085494518957334697),(1549,10671595673),(1551,113811198697502),(1553,120960977428594),(1559,1085496716705767594),(1563,7637740264422146023577),(1567,14020088509750865256508),(1576,103916131229862),(1579,136355549659256),(1580,9150404801458388541468),(1582,9298276025712023183453),(1583,76169411027718040785748122),(1584,96768164479022),(1587,138553095626845),(1588,96768433111086),(1590,129206643695786),(1591,96718677800160054364004384),(1592,537320986753730234229943689230),(1593,10552357313124948500506),(1595,136345952133207),(1596,16107815019),(1597,16108044494),(1598,9298140911124588765262),(1599,85770296369245),(1602,128653061644312),(1603,128656686120984),(1604,1040432130646196270),(1605,16107814959),(1607,136351656190009),(1608,11807033199941621612576),(1610,1966127),(1611,8043744286519219970071),(1612,1687599),(1613,11843201539279130247199),(1614,215421213946507966182341214239),(1618,136354878570616),(1621,113643491624268673533354039),(1623,869297544567668850),(1624,9150512902143969075257),(1625,111829881506892948957519927),(1626,9298212975316300472413),(1627,1824007880823758854),(1628,1040432681274695833),(1631,117651435413527),(1632,86871888371745),(1636,1884207),(1637,16712024294),(1638,8265006124671691874456),(1640,9150512885652569923662),(1642,9150422813660022513722),(1643,1058472919582482546),(1645,9298275991627162722397),(1648,9298239962829606887517),(1649,9298122867041077305433),(1650,11806461178467179749408),(1651,138554572242991),(1655,9298140900131283918875),(1656,16108011567),(1659,74961665925842512922214550),(1661,1966314),(1662,284753715308100463677694885914),(1663,1581103),(1665,309521584070576445756839034909),(1666,136353803935833),(1668,72543814259588907627266190),(1669,1121511768352768114),(1670,1425521),(1671,37782326473739374294351901),(1672,1099007517198532722),(1673,1562782060006227994),(1675,1040434330542137494),(1676,1581152),(1677,106114751733806),(1679,127005942538286),(1680,138554170458236),(1681,138553901826172),(1683,1884239),(1684,123155906789409),(1685,1917041),(1687,128658296766492),(1688,128658297274458),(1694,131956831895610),(1696,12765664862997775466522),(1698,9150666047630171045977),(1700,9150593986731289845789),(1701,118210050850999),(1703,136355549855864),(1704,8670987648569691291822),(1707,132503030800430),(1708,8892389088408227872910),(1710,129207314800791),(1711,1058448729051619482),(1712,7084369463005371957271),(1714,132503232192558),(1715,12765664863547799822362),(1720,1058466323049865370),(1721,12987070831177367224352),(1722,9150566931048664883227),(1725,7708093146764150929878369727389722),(1728,284755528844462396549617623062),(1729,968391028141899890),(1730,138553901154417),(1732,138554573111420),(1734,8855419042361449373723),(1738,1085494515534741673),(1739,12654984380961251581974),(1742,309519768837001462063827255318),(1743,747675611052908593),(1744,26297162157928485549760526),(1745,131956429406289),(1746,1966254),(1748,1062978719843836079),(1751,12618009843414642122777),(1754,1843312),(1755,127005875298350),(1756,2535585955985303143781221217329166),(1757,960756330244797690802749276192),(1759,9150296712868308394014),(1760,1053960524197716082),(1761,9298276029017134923869),(1762,36574286205931623916429337),(1764,7600923335263932358715),(1765,1040428282355720238),(1767,8043645190834743615543),(1768,8523287577596651708530),(1769,1058448728111824942),(1771,1040432130981847154),(1772,129208119681138),(1774,1058448728514576498),(1775,916113412467674390415538610231),(1776,1080990919330308294),(1778,1499200),(1780,124259512262770),(1781,1085494518957351078),(1782,3579439765654531617179110517549393493321203744),(1784,8523413693231168676015),(1785,1932094823784398922),(1786,118210453299357),(1787,106390084357094681826557981),(1790,1053944578527313966),(1792,1747449987975569480),(1794,8855256894083166822423),(1795,1135043461982658749),(1796,136355885252797),(1797,136354609979506),(1799,131957100380224),(1800,1058448728715903022),(1803,1966159),(1804,94905288935630121780789279),(1807,1008911880318795809),(1812,130573139157396080288268344),(1817,131956429406304),(1818,1687665),(1819,93695994163116321169399833),(1820,4868238865723254535751849076211744),(1821,9150639026031869763671),(1822,614090803558139187329536147615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566958 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22920b0c66f0ffd 0x1b8c0794163800a 0x3ce59a80c30dae 0x3cc3d281b518ad) (w 0x166c0e78b350dae 0x5442d0811902c6 0x5461f18d0281e7 0x1e52079c5a501e5)) (q (w 0x13c435f879715fa 0x96455686d71bea 0x464079859b114a 0x2945cf4163800a) (w 0xb0463e8dc307c6 0x9640fc8528814b 0x117405286690d76 0x3cc2cd81630d9a))) (q (q (w 0x29636885a10232 0x2ae0ec8cb30155 0x1fca052c5a50149 0x46463d40f3872a) (w 0x1e5463e803682c7 0x184c00c821a836b 0x4bc339805d00e6 0x2d1c2788a3501e2)) (q (w 0x2b2436b8dd90d9a 0xc7c0e6859b057a 0x34408c87e11c66 0x58c2d280a50b42) (w 0x2960c786c50b4a 0x13244f2833712bd 0x29a208cc3131aa2 0x1dac3b8876f086a)))) (q (q (q (w 0xc45878a2682c7 0x3446d281cd8626 0x1bbc11c8e3683bb 0x33540b141e58f66) (w 0xf744ea87f682c7 0x18bc4f387ca83ff 0x19a443386730b82 0x2efc426866b0d62)) (q (w 0x82e27786bf03fe 0x19a40f28867155d 0x1e9405b8bbf0c22 0x1b0c018820b0d9a) (w 0x1afc0b18b5d09e6 0x1f6457e87ae83cb 0x1afc0b181e50fae 0x6de1ff81b682c7))) (q (q (w 0xf946718a630ddd 0x1c320f2cb5d0dbe 0x5242fe420b857e 0x135c5f4821d0a86) (w 0x194131801f0b02 0x1ed437782891562 0x219c1058aaf03b2 0x19a4308861b0d6e)) (q (w 0x1b340f28bbf016e 0x1b1c0ec86d3036e 0x13cc27786c30062 0x58c36b8b5d067e) (w 0x45425a81dd0b36 0xc605280d10222 0x2de3dd81cd1a19 0x13cc366887f036d))))) (q (q (q (q (w 0x343c3df837f1062 0x166c3e088e915fa 0x1c3c0ec80b70f52 0x44401887650f76) (w 0xc619f80a501a2 0x33ea05bc95f0d85 0x8e42aa40318062 0x334427887f88293)) (q (w 0x340c11c86fc82c7 0x1afc0b18c571026 0x166c36385a103f2 0x3446d18111022a) (w 0xc63688031014a 0x1940978019026d 0x38f445f87ff0ada 0x2b246ec82070d9a))) (q (q (w 0x11cc27884f30d86 0x17043e185328033 0x134c339853b1172 0xa2451c8b2d08ca) (w 0x1f6467087f90fae 0x11cc00c876b0dee 0x204405640198d7e 0x4643d286d7177e)) (q (w 0x11cc00c8da3106e 0x1b0408a8111104e 0x166c01880a5000a 0x1611086d10b42) (w 0x1ed200cc35f097d 0x522018c6fd13de 0x1bf43ee879700ca 0x162d28004814b)))) (q (q (q (w 0x1592056c1ff0f49 0x76429e8b110426 0x4460b786c281a3 0x1b0a08ac19d02e9) (w 0x4ec36141378366 0x5260d786c28277 0x1b0a0b7c4cd0d85 0x24e436141759102)) (q (w 0x6ce49d86c2835f 0x2c0a0e6c8b30d85 0x67458541dd833a 0x7fe5a786c283cb) (w 0x1b0a106cae90d85 0x22d43614213965e 0x89e51486c28443 0x1b0a117cae10d85))) (q (q (w 0x2f9c36141ef83de 0x8f659d86c28473 0x1b0a11fcb510d85 0x67415c42419832) (w 0x92e0ce8d508487 0x1b0a038c0710d85 0x7a436142519abe 0x9865c786c283d3)) (q (w 0x1b0a133c19d1209 0x2bac36142699ab2 0xad656686c28513 0x1b0a084c1090d85) (w 0x36a436142b990b2 0xb3e5ab86c28583 0x1b0a170cd950d85 0x78436142e38632)))))) (q (q (q (q (q (w 0x24604886c283c3 0x1b0a178ccb90d85 0x180436142fb974e 0xc166f886c285ff) (w 0x1b0a18ccddd0d85 0x634361431f9bae 0xc8653f86c2831b 0x1b0a191cd170d85)) (q (w 0x2f1c361416b82d6 0xcae71e86c2864f 0x1b0a19acc1f0d85 0x5b436142dd85ba) (w 0x16e02d86c282db 0x1b0a19bc91f0d85 0x22fc361433d954a 0x5660ac86c2868b))) (q (q (w 0x1b0a045c08b0d85 0x275c36141d183a2 0xd9654b86c28693 0x12c21b7c6990d85) (w 0x6ec361419d833a 0xdce5f186c28377 0x1b0a1bec3ab0d85 0x1843614381986e)) (q (w 0x37e06f86c280c3 0x1b0a1c1c4870d85 0x52c361407d80fa 0xcbe19786c28297) (w 0x14a20c2c1850d99 0x25240784385921e 0x21c00243878172 0x32cc23940058da2)))) (q (q (q (w 0x14362438988de 0x2352002c5a7031e 0x1b021c9c3e913be 0x4921cfc0050002) (w 0x134c2534125996e 0xc4c26884c902ce 0x23dc3478184874b 0x1cd414187271716)) (q (w 0xeb600286c88757 0x43c051847f08b1 0x1fdc03d88570442 0x1f1415589bb0d9a) (w 0x33c4418893f1042 0x8d41cf80051a7a 0x38607c80e08763 0xec61cf83ad0762))) (q (q (w 0x353a1c0c10f0701 0x8821d8c7e10762 0x52c1dac05d0146 0x165c1d8414b97d2) (w 0xf743c086cc8763 0x1b5c11a89bb0556 0x1b441cf83ad0762 0xf4607c84488763)) (q (w 0x1b6c678839f0762 0xba21d8c5970fc2 0x142d443e98cde 0x360c04743f78762) (w 0x119c1da8458811f 0xed611a871b11a2 0x234447483dd05b9 0x28c05a80c30f02))))) (q (q (q (q (w 0xb7649f80810442 0x54c31383e911d1 0x8d438d88d10ce2 0x24fc05c8bb287d3) (w 0xff61d886dc87f7 0x1d8c1ffc0c31765 0x24fc25a80050746 0x60c05a86be8747)) (q (w 0x1e0404083dd0442 0x24b42408200882b 0xe041fd86e70ec6 0x1b343b081830e0a) (w 0xfdc3b383a3082a 0xff41cf83ad046a 0xe9461f87aa8403 0x11dc0ec853d01a2))) (q (q (w 0xe04241809a81a3 0xba442e88e90f56 0x1b341f181531956 0x200c33780d1082a) (w 0x189c44186bb0d62 0xa0c31086230c4a 0xe7c1fe820118de 0x26e1d682350762)) (q (w 0x1c4405184211af5 0xc4c4c788010832 0x1fdc03d808e8403 0x67410087ab1ae6) (w 0x21743d5419d8d9a 0x3440ce83e305d2 0x1ac4401866f09fa 0x189c441880b0d76)))) (q (q (q (w 0xa0c31086230c4a 0x26c36e86c718de 0x8d41fb83b1073e 0x341d0409b875a) (w 0x7c2d6843307de 0x6e445b8d9d1622 0x220c11a800503b2 0x31bc31086bb1016)) (q (w 0x2045fd40d18506 0x1ff4375419d8186 0x676693819d1036 0x285424083430f19) (w 0x10c417585f10c96 0x33c655885d0866 0x67436683e3006e 0x1944401866f01a2))) (q (q (w 0x31bc31086250c4e 0x26c363823507fa 0x26e1cf83b1075a 0x2ecc1c1816714dd) (w 0x26e04d86d081a3 0x374029419d810e 0x1404d819d0ef2 0x1322029c6db073e)) (q (w 0x24fc5ca83130a26 0x2e5400c80d08137 0x34608b8b348033 0x1dea029c5d100a5) (w 0x1654029419d800a 0xba6411872a8403 0x8da06ec0dd13a5 0x29d441289c10012))))))) (q (q (q (q (q (q (w 0x8de2848bbc8013 0x13bc3178817084e 0x3614002877b0506 0x1f8417484450dae) (w 0x1b1c23b82011062 0x1fac28385f48747 0x1f2c14184270a12 0x1a2c11043a589de)) (q (w 0x3674310805d1016 0x1b5a1d8c2831486 0x4641fbc62f074a 0xe8c418877b0fc2) (w 0x11dc10080050d8e 0x1dec08282e88233 0xe8e08c80051062 0x4641d180e10fc1))) (q (q (w 0x1bca08cc0530b3e 0x1ac02f86cd02fa 0x224388417d80ba 0x28c21080e50aae) (w 0x22618988010832 0x291c2848a7308d9 0x22443108669045a 0x3942f287ed098a)) (q (w 0x224366802f0146 0x1b5c14184ef02fa 0x46436087e100a6 0x23a044c2011b12) (w 0x174366835f15ae 0x1bdc00389c108c2 0x2ca401385e30cd6 0x109c057863d1116)))) (q (q (q (w 0xa0c044862f074a 0x20c43f086c11b12 0x46410086c7075a 0x13cc0d587ae8113) (w 0x14c2cf80888233 0xfec63f80188113 0x362414183f7127e 0x20c469e877b0fc2)) (q (w 0x22410a8201000a 0x66029859f19e2 0x274a044c0050e71 0xba20bec0f9166a) (w 0x1dec3f0810501c2 0x167c00c80051062 0x28c017401980a6 0x23c37e40e19382))) (q (q (w 0xb2c183835c8357 0x3a41e5840f004e 0x19a42f4865110ce 0x8cc14a42018ce6) (w 0x28c30b87da852b 0x1f04070802f0bc6 0x1dda1aec7850e6a 0x38621d1c7790fce)) (q (w 0x170a1d2c74310da 0x1344265830709a6 0x1c8403583a287fb 0x8cc03282188747) (w 0xc601886fd0cb2 0x3b438d87b101a5 0x1ed41bf80310702 0x76400287850f82))))) (q (q (q (q (w 0x35841f2865481a7 0x86638383810dd2 0x11846dd831d14c1 0x19bc31086af081e) (w 0x186c40580b10cc2 0xff40b382630206 0x12d421382190506 0x2c61bf8029067e)) (q (w 0x62069c0d30ee1 0x291a00cc0530b3a 0x188453a88250346 0x186440585bf0b7a) (w 0x1946ce40538c36 0x221c4e741a38466 0x5943ae4219855a 0xf8c4624165800a))) (q (q (w 0xffa119c7330e52 0x1f943668233127e 0x1ca2156c313144e 0x27541ee8337118a) (w 0x358422b8d80863b 0x29b41c083a90dd2 0x1de43bb83e3057e 0x24fc19f82150f06)) (q (w 0xffe40387b287cb 0x2d4110805d16f9 0x1b341c083a90f4a 0xffc3d44415842a) (w 0xa042878bbc87ff 0x351438c8d75009a 0xffc1bf8005068e 0xaac38c404d8d9a)))) (q (q (q (w 0xdfc0268e39158e 0x2a22026c6cd07fe 0x1343df870f1532 0x1b3411983e5082a) (w 0x594156847b096a 0x1410a8019019a 0x640668215063a 0x334360404d800a)) (q (w 0x38ca0b2c0050032 0x26ec36b416382c6 0x306c1d4816318ae 0x11620b1ce33042a) (w 0x1afc14080a98152 0x22a412c816318ae 0x1343638165039e 0x315a0b1c019000a))) (q (q (w 0x1b344548e3305ee 0x1360b18005009a 0xa820b1c11316cd 0x1afc12c8c5715fa) (w 0x73c2cc86c702c6 0x13400c836b02ca 0xe144788c6e82c7 0x38c39385990e6a)) (q (w 0x1bfa071c7330d9a 0x38c1d38bf51512 0x1ccc38f8721114a 0x1340028019019a) (w 0x10f41c340e382c6 0x45c37542ab8226 0x28c02e806501e2 0x3724384845908ce)))))) (q (q (q (q (q (w 0x315c70b8117846a 0xab636683a70556 0x71c45b85990541 0x365c5eb41c798ae) (w 0x71c27886f71c0a 0x112462b82591836 0xed2089c2150226 0xec401183b10b32)) (q (w 0x20ac05487148047 0x315c12c811709e2 0x1f72011c1130046 0xe042cc8c590052) (w 0x8d43d98c5706fe 0x1b2415680231246 0x6407186c703b2 0x58c366804d000a))) (q (q (w 0xac5134023842a 0x1ccc48783aa8057 0x2a60438e32809b 0x8c07c81650892) (w 0x7e46e2856c81c7 0x306c15582590b32 0x41c2b6411398ae 0x3e422486bf01a2)) (q (w 0xa842f586be81a3 0x9641bf859903f2 0x1b1c364811301a2 0x140b2844901c6) (w 0x8e011818501f2 0x34645b85970e69 0x85439986a5068e 0x6406687210e3e)))) (q (q (q (w 0x3cc5ce40e3800a 0x1cd402688b707ba 0x85439986a50b2e 0x342026c7290e42) (w 0x13436640d187c6 0x85439986a501a2 0x13639c87290e42 0x17fc4d18121180d)) (q (w 0x132068c5b70bf2 0x64066871f0b46 0x189a026c023000a 0x73c36e8c6f02c2) (w 0xe842d641079836 0x202c35d8329003e 0x4cc47b83f300c6 0xa0c45b8d9d0c42))) (q (q (w 0x1bc43e08c6f0a7a 0x8d40ec8c1b020e 0x2941fd803080c7 0x7641f188b71836) (w 0x37b445b4031846a 0x1b3401887c118de 0x8d40ec859700c6 0x7c00680d08063)) (q (w 0x220c4058b1117d2 0x165c0768ce50c42 0x11ec25a82350062 0x76401180050032) (w 0x361d6804d0d8e 0x1b6a018c80d0551 0x13400280dd001a 0x3254006c0230b46))))) (q (q (q (q (w 0x32ac09784968047 0x200c3fa83c30712 0x189444186510d76 0x6942c6404d8c42) (w 0x9f455e85f308e2 0xdfc0268ce50562 0x8d40ec847b096a 0x17040cf883a809b)) (q (w 0x18e14186290c26 0x4c2052c46f0495 0x19cc33486130d76 0x28646b98285050e) (w 0x25cc3c287770a7a 0x76423d84b50b2e 0x2e41b88a6681a3 0x1ddc38381078626))) (q (q (w 0x165c3c288991a06 0x235c1a380d10d9a 0x3425a877909fe 0x1c843c1875d0046) (w 0x3460028019019a 0x34606885a30045 0x10842138a270ec5 0x165c3b8853d14e2)) (q (w 0x30043b2875f0396 0x8a089c0050ede 0x38c39141178b2e 0x1400c80cd0e52) (w 0x98c0d487f481c7 0x188414188831016 0x85400283ed0f2e 0x22dc36e412189fe)))) (q (q (q (w 0x4c611a89d507ba 0xfa402681070f69 0x13636687c10a5a 0x18c1e086970b59) (w 0x1b3402688b71b3a 0x6411a81210262 0x3427f80e303b2 0x35cc0d08b8c809b)) (q (w 0x25cc1ee87b314a2 0xa0c27f879513aa 0x2e605c8a66820f 0x137419c818b0229) (w 0x250c1ec891d0916 0x92c1b880b9144e 0x13a05cc40b0626 0x188434b880b003e))) (q (q (w 0x7645218d9d00c6 0x13643f5404f8506 0x17cc31985bb157a 0x1182090c6790cf6) (w 0x1abc5238131848e 0x1a5435d86290cde 0x48423880ab0d2e 0xf840278231045a)) (q (w 0x1ecc6e182bf07be 0x1f7408386cd0172 0x38c02687bf0f2a 0x85408981d9022e) (w 0x8c00c847b096a 0x168c00684ff01a2 0x108447b404d8046 0x2ae0438764809f)))))))) (q (q (q (q (q (q (q (w 0x2e603681350439 0x1ea2068c0870ef1 0x1a5c6ef8527014a 0x1e2c3e0853d00c6) (w 0x7640c28235010e 0x2ac08b80d109fe 0x36002804d001a 0x13400680870f7d)) (q (w 0x284a006c0230b46 0x4ec09685530092 0x11cc2cb82cf0656 0x33456486c08047) (w 0x8c00c800d000a 0x6400280cd0d82 0xb2c0ee4023801a 0x3252026c05d0792))) (q (q (w 0x26da011c0230b2e 0x10c07b813715ce 0x4b41a28553168e 0x9045648dd9040e) (w 0x502031c4730426 0x11cc03185a9040e 0x343608c9500c7 0x140118019019a)) (q (w 0xe341cc8a08814b 0x344402485328157 0x346239868d0a76 0x199c383810f00b1) (w 0x77202cc3b303ae 0x164071c2c905aa 0x34411583a9009a 0x19cc33485c10ca2)))) (q (q (q (w 0xf8c51e84271ae6 0x1de446b87850eee 0x14436684730eba 0x33436080631592) (w 0x342026c0ab000a 0x1d943b88763084e 0x3343608ac90d9a 0x3442028c0ab000a)) (q (w 0x159c02cc53b0722 0x2b2436683e3046a 0x6400280cd0d82 0x69410b40d1801a) (w 0x1aa431486130562 0x11cc1d981d701a2 0x334360802300c6 0x8d40028019001a))) (q (q (w 0x38e51e80e281a3 0x296429d868d18fa 0x2b24366847301a2 0x8c03184ff0156) (w 0x3406686c1042a 0x34611a80050032 0x202c13181a9042d 0xecc31081d71106)) (q (w 0x1f04071828318de 0x8d402880d10f16 0x18c23984ff009a 0x29400280cd0d82) (w 0x8c10a8019001a 0xa0c02c88f6809b 0x1abc09882ae80a3 0x49202cc6210cd2))))) (q (q (q (q (w 0x2e4131826502d2 0x35ca05cc8831016 0x2e4334805907c2 0x75c0288231045a) (w 0x1e54071839d0766 0x1efc3ee828309fe 0x1ecc6e1876f0f06 0x11cc05280ab009a)) (q (w 0x8c0318ac90d9a 0x3400280cd0d82 0x502026c2150032 0x8c02680518156) (w 0x86a026c00d0032 0x10470f40ab911a 0x13fc3c580e30766 0x1b040318473010e))) (q (q (w 0x2940268005019a 0x8c10a8019001a 0x64006802300a2 0x100c4ea8e32801b) (w 0xa54378800d0032 0x76400287790cb6 0x165400640238eca 0x1461418262809b)) (q (w 0x22a408080f30ad9 0xa8455681cf114a 0x28fc4ad804d000a 0x382052c019001a) (w 0x1d94002871f01b2 0xc4c08a84ce8173 0x3b428782ae819b 0x188433480bd08c2)))) (q (q (q (w 0x1c7c06c87ed005e 0x1d94002875d0172 0x34606182208173 0xbc00b80bd0d7d) (w 0x202c5fb40178e42 0x5c14182630a12 0xa0c0298262802f 0xd7400b87790e52)) (q (w 0xac4dc401783b2 0x108406880b9002e 0x59c51386d71aba 0x1340028313099e) (w 0xaa409f40178032 0x41402982190462 0xae14181d9096a 0x2ec4029c5090dad))) (q (q (w 0x306c35f8da3086a 0x22940be81a30ada 0x2ab445482830056 0x1400b8e330542) (w 0x1b3400c804d08f6 0x5c0668c8a802f 0x13427580a50057 0xaa052c00d0b3a)) (q (w 0x2941888a270fca 0x100c07940cd8032 0x22a445281010ada 0x3660e782a1155a) (w 0x13400c800d000a 0x2940bb80cd0056 0xaba015c00d0b3a 0xd9c287863710f2)))))) (q (q (q (q (q (w 0xafc23083e107be 0x21c00dc4270036 0x198c43386290cd2 0x1d8c213837f081e) (w 0x1d743b587650ee2 0x6423d84b5000a 0xe8c3c24087809a 0x1ed46778cfc814b)) (q (w 0x6c39340cd8e6a 0x714004401b8e5e 0x1ca2004c9c11b1a 0x291c11880090036) (w 0x19bc2de86211486 0x186c30c880b0b7e 0x294066828304c6 0x6423d84b5000a))) (q (q (w 0x1b3404381d9009a 0x1de405887768013 0x291c28786848037 0x186c405866f0c42) (w 0x1b5c00d828304c6 0x4b40fa800901a6 0x145e2826102ce 0x76400c804d001a)) (q (w 0xcfc10a86cd010e 0xfd43da40098056 0x142409f401b8e6a 0x1964339873708da) (w 0x864355822d0462 0x1b343d78727192e 0x2c614181d9042a 0xe2439785090e2d)))) (q (q (q (w 0x12d405883a5084e 0xa0c0ec86cd08f6 0x1ca41d287a8819b 0x12d4052801b019a) (w 0x33623781d90d9a 0x24fc2f781b303a9 0x1400484c7019a 0xc1c0438019009a)) (q (w 0x26015833f0d9a 0xa0c207886b04c5 0x33f405787211716 0x37ca070c37f03b2) (w 0xe240bf86951716 0x3840b384cb08de 0x12d442480ef06fe 0x2407c844903b2))) (q (q (w 0x1340028307010e 0x1b3400c833f0056 0x24fc68480b68013 0x1c842e08050810f) (w 0xdfc1c4817f0d2e 0x21c00d80cd1092 0x11bc0b386c703b2 0x1b3400484c9099e)) (q (w 0x3425a800512b6 0x134275802b0032 0x2bc11b4009867e 0x229415e82550dae) (w 0x96471982a11152 0x1460268aad000a 0x28fc51686090591 0x15b460d86be810f))))) (q (q (q (q (w 0x1b341bf81a30052 0x22a412c81d9010e 0x1455680510542 0x1340158019001a) (w 0x2600480a90012 0x42014c37f1b41 0xf74201802706be 0x27540db887d0046)) (q (w 0x460068019042a 0x8e3da80b10f51 0x29401183a50db9 0x1436080110d9a) (w 0xc3c00c847b096a 0xac00486c703b2 0x40c0fd4051809a 0xe0405180ed11d2))) (q (q (w 0x15dc1ee84070122 0x7544b1815b0ab2 0x122c2488c61037a 0x1463684c902ce) (w 0x1fa40db80b702ea 0x1b3418782c7127e 0x1b1c028893f036e 0x24015804d001a)) (q (w 0xe0416f40098032 0x14004873913a6 0x217c01885f48013 0xa8415e8da308c2) (w 0x2ab436482591c66 0xc602684b5000a 0x325401580090152 0x2e2004c00d0b3a)))) (q (q (q (w 0x297c38d402b809a 0x1cd4017806b017a 0x1fac1418508805f 0x1aac35c402f805e) (w 0x1ca4141806b0b06 0xac0ec802f0f82 0x1b3436b8421075a 0x134c4ad85ef144e)) (q (w 0xc4c26784e50316 0x1340068019096a 0x1b02015c0090222 0x2a0c49f83510022) (w 0x6416c81b712b6 0x46363802b001a 0x17cc58483e11c01 0x11c405788e700d6))) (q (q (w 0x1ed400d873506fe 0xe94011401b83b2 0x1b04011c6cd03b2 0xeb4366847b0036) (w 0x4419f86c7096a 0x6e00c804d0056 0x6c3e080230e51 0x13400c847b096a)) (q (w 0x4436383ad0056 0x220c0cd82208037 0x291c5de86210146 0x121414181bd025e) (w 0x6c49f80d30bde 0x1b1c0ec80110d9a 0x134088802b075a 0x13cc3bf40118012))))))) (q (q (q (q (q (q (w 0x3254008401b800a 0x364008c00d0b3a 0x1400c800d009a 0x118428385828047) (w 0x196433986b908da 0x8b403586ab0e6e 0xae0ec82830432 0xac3c881c90301)) (q (w 0x12d410c822d0462 0x28e2015c28303b2 0x5c35f84d31b46 0x15b401588a51836) (w 0x8c36681a302f6 0x1b1c4548e330542 0x134004801108f6 0x4464580050032))) (q (q (w 0x2464a80308013 0x26006859d0022 0x2407c84490111 0x442ce8c948023) (w 0x2a40044011801a 0x167c006859d0022 0xe442a64009801a 0x18e40b782c88023)) (q (w 0x11cc25689210022 0x24006801b002f 0x464673401b8032 0x111436380170036) (w 0x1b0400684730b2a 0x1faa00dc0190012 0x108445c84d300a6 0x37a4096806f0222)))) (q (q (q (w 0x38cc15082830732 0x2ab4454892108e6 0x2400685950036 0x1fea011c0050032) (w 0x2c12c82a1129e 0x165400288a90046 0x6c55684db001a 0x322c00c80090d82)) (q (w 0x325400b400b8036 0x5e0048019001a 0x14244578c1b1731 0x1e4c2ec842108a6) (w 0x38cc2788dd90732 0x22e200dc2a10506 0x335c08883150662 0x1b5c008801b0c72))) (q (q (w 0x248436386c91592 0x342398595000a 0x5c00580090032 0x342cf80171916) (w 0x274a008c0890017 0x446ec80f100e6 0x3e40048019000a 0x1674006859f0016)) (q (w 0x44874009801a 0x24695400b800a 0x1406e400d8dae 0x5e49f8dfc8023) (w 0x222200cc93f15a5 0x5e40978bbb037a 0x19fa00dc0091bfa 0x220c0a5402384fe))))) (q (q (q (q (w 0xae49f823503b2 0x35d41408d131acd 0x6438c8d490f66 0x2ac6d740198702) (w 0xbe3b286e700ca 0x12da018c5970019 0x16741cf404d8012 0x14e2d1872880a3)) (q (w 0x115a037c8790d05 0x33c01b86fd00ca 0xac36683810cd2 0xcdc1da893f046a) (w 0x1f0457987dd0e6a 0x1b6c28b84948057 0x220c4018b11025e 0x13452186210c4a))) (q (q (w 0x2bc2039c00908f2 0x1cc5f78235066e 0x14000804d042a 0xf9c1d040738012) (w 0x22dc2d681330652 0x7c36d853d0c3a 0x1b440586bb0d62 0x290c6ce86210c46)) (q (w 0x2bc200fc28303b2 0x2fbc11a89230032 0xac03986cd003e 0x1340048031042a) (w 0x7641d680050002 0xd1c45b40198d8e 0x1d043e987d11226 0x1b1c00c84f9128a)))) (q (q (q (w 0xc40048005075a 0x4439c4019809a 0x132008c0050032 0x660048a33066e) (w 0xb9c3108abb0cfd 0xbc48b88891106 0x6c097817b11aa 0x6436680651bfa)) (q (w 0x60c38283810dce 0x1d9438f81cb127e 0x28cc3b8876f1802 0xc42818009042a) (w 0x4006804d08f6 0x1f0200cc3ad000a 0x2b4c474401b85ba 0x1460d80ed02a6))) (q (q (w 0xc4579893f0f82 0xbb4011401f8012 0x2340678ce50476 0x220c2e9866f0c42) (w 0x235448b88890c22 0x5a011c065046a 0x7c37e8023025e 0x1cd41a3801b0d9a)) (q (w 0x140c3e08af30fba 0x13423d80090062 0x440028001001a 0x2a4a00dc019075a) (w 0x1bfc22f801f8842 0x21740c1866f0e4e 0x233c52183470c4e 0x8545f787330e52)))))) (q (q (q (q (q (w 0x14000804d0012 0xeb400c801b0022 0x12e41a0830a8047 0x1904208840f0042) (w 0xc944ff85f106f2 0x160c1ee83eb07de 0x24242138d7310be 0x86141807b1262)) (q (w 0x2bc41f88c8519a1 0x14ec21089508057 0x2174442845f1212 0x1ac433780210056) (w 0x188c313880b10ce 0x2bc411a8c6f0c42 0x861418337138e 0xe046478c770699))) (q (q (w 0x344377402b842a 0xb2c1e48daf00ba 0x19bc231835f045e 0x217431086270ca2) (w 0xac1d487a51486 0x6400d80210d9a 0x240268011075a 0xae0118215000a)) (q (w 0x1c3c06a8ad30f51 0xbe3dc893f0702 0x1e9437883930ad1 0x219c3588803005e) (w 0x1894441880b0ca2 0x1efc52186210c46 0x84366802b0bce 0xeb400c801b0046)))) (q (q (q (w 0x14004804d0022 0x18ac007402b842a 0xbac1e185f10686 0x38a451580cf06f2) (w 0x242429d880b0cde 0x10842bd84310866 0x221431086270c52 0x8d4637815310ba)) (q (w 0xac4e38af11c76 0xa0c01180210d9a 0x241d680190036 0x3e026801108f6) (w 0x117c3d6801f0e25 0xd1c337885d0306 0x2e4c3e889130c4e 0x1d043be87690fa6))) (q (q (w 0x85400784f9128a 0x4400280310012 0x37439c4009809a 0x168c0028009001f) (w 0x11045494009801a 0x342ce80088023 0x3605a82208013 0xfe200cc0090d89)) (q (w 0x24fc00c801b80fe 0x78a00fc827073e 0x1745dd82250222 0x290c00381bd0456) (w 0x36e41ab8027148e 0x36243178283084e 0x141748d3d0ef6 0x165423b844500c2))))) (q (q (q (q (w 0x1e4188019003e 0x341138253023d 0x24fc00c807f01ea 0x238c00f8005000e) (w 0x36006811e800f 0x20f2010c07f01a1 0xfdc418402384a6 0x210418986c7033a)) (q (w 0x7c00385950ae6 0x892015c8e30032 0x7c46ae83991a16 0xbc23a84a0805f) (w 0x362431e862e805f 0x9c36386d1033a 0x642ca802f0d82 0xae015801f000e))) (q (q (w 0x1fc011800d0891 0x1c0158019000a 0x92468f4007803e 0x1846448c6111fe) (w 0x20c2ba400d9b6e 0x36dc4ea8b0712aa 0xae6ae80de8047 0x6f446c832f1569)) (q (w 0x36dc096811118d2 0xac36080271bca 0x92436380230d9a 0x3468f822b04a6) (w 0x7c003801900c2 0x3400c402399f6 0x7c0038023127e 0x3603f80f4800f)))) (q (q (q (w 0x1c007c005001d 0x32003c39f0b3e 0x2eb4477400d927e 0x6e49f801a803f) (w 0x1e00c8827000e 0x1a011c16707f9 0xacc26a402f80a2 0x1362cb80068063)) (q (w 0x3332032c09b000d 0xb24110800d11c2 0x24fc03f8ab305a6 0x1d8c1bb8770801b) (w 0x1ea2036c76f0eca 0x1ce3df87c11682 0x1ecc1bf80230205 0x23a403980130fba))) (q (q (w 0x28c00280b501da 0x1b4366807f0442 0x12d423b802f00ca 0x8e19f8019009a) (w 0x11c1638b431631 0x2acc006822705a6 0x88449f80050046 0x168c00c802f00fe)) (q (w 0x168c018400d800e 0x167400c8007001a 0x4c029400d800e 0x1c00280010e66) (w 0x370400f40238032 0x1c2ce8022805f 0x80c09c82688047 0x88411380471772))))))))) (q (q (q (q (q (q (q (q (w 0xba018c93f00fe 0x24fc00380310042 0x3600c800d0046 0x2e2a010c0190056) (w 0x1cd414188f70b46 0x8ac1788dbe8047 0x1c7c00580210046 0x165c00280011bca)) (q (w 0x6c00c800d000e 0xcd2005c00d0032 0x2c6fe80050002 0x167400680191b6e) (w 0xc4360400b800e 0x1b846b980528037 0x1c9c0f88a0500ea 0x189c33785970e6a))) (q (q (w 0x379438f87351486 0x26a43668d1f0456 0x400d859700fa 0x64003800b000a) (w 0x400d8017001a 0x340058db7000a 0x1c2ce8019000e 0x2c1e886c08017)) (q (w 0x1c2ce80050002 0x1f2400981888003 0x2e6648000800f 0x11f2006cc950001) (w 0x29c4042899b0456 0x1ddc05984270d9a 0x143c2814d0a7a 0xe7c2cb84b5067e)))) (q (q (q (w 0x2992009c00b068e 0x30c1ec8d710922 0x92c189807f06e2 0x5e1cf800b0002) (w 0x9740128bb500a9 0x25c228811f12ce 0x249c09e80f11506 0xebc532847d008e)) (q (w 0xb644ea80851336 0xe7c0058597000a 0x319c15f401b802e 0x12d423d833f0f6a) (w 0x6c36680170b2e 0x3400c800b068e 0x1c340878aa08043 0x22dc44c85050456))) (q (q (w 0x1b3401082831a06 0xe7c2cb801b00da 0xd1c19f8017096a 0x3400c80130016) (w 0x860878bb68027 0x14f401089590de1 0x1de403987c10506 0x1b436680050026)) (q (w 0x12d41cf85970036 0xcfc00c800d002e 0x35d433083688027 0x2b403c80211252) (w 0x31741bf8283057e 0x1ecc3c187bf0fba 0x6c366806d0026 0x11ec19f8005002e))))) (q (q (q (q (w 0x341cf8597096a 0x2a009c00b0032 0x3400c80130196 0x600084f90daa) (w 0x4005c5a30019 0x3e45db82de8003 0x400486c50016 0x32000c005073e)) (q (w 0x1572000c0010b3a 0x430f4009872e 0x1b5c0008e348017 0x32009c051001b) (w 0x6e43cf40178b2e 0x5444e4401b9222 0x14dc652879f1a46 0x400585b10d9a))) (q (q (w 0x6a011c01900f2 0x14011802111d2 0x256200dc0190002 0x348c32482830a7a) (w 0x144888537194a 0x6c00c800b0002 0x1e7c15181b88017 0x1400b800b1222)) (q (w 0x972005c0130002 0x33dc16d4017812e 0x130c28d83751312 0x1f34255824f135e) (w 0x29940968d6500e2 0xc9c68f807f06fa 0x36dc009800d0002 0xdf400b8b548037)))) (q (q (q (w 0x21411c83cf07aa 0x11e44d7849b060a 0x1400c8db70036 0x3400580130002) (w 0x140008c98800b 0x3a002c00d0b46 0x1674002800d0b46 0xb446524005801a)) (q (w 0x1de46fb87848017 0x2c00c40178f06 0x6e00685a30002 0x1400d83650025) (w 0x144f040218032 0xb3436640138026 0x1e2c009822b154e 0x25143af87950f2e))) (q (q (w 0x401083ad09fe 0x3400d80050b2e 0x3c00685a30032 0x342ce800d0b46) (w 0x1b22002c25f0003 0xc4c540400d8b36 0xc4c31a84770002 0x4e3f0800f8002)) (q (w 0x413c8049062d 0x6e0f380008033 0x2010c2910001 0xa5c00040238532) (w 0xae0b88000804b 0x2017c5d70001 0x31c000403183e6 0x14605f8000809b)))))) (q (q (q (q (q (w 0x2029c0c50001 0x9b4000405584e2 0x1b6060800080cb 0x2038c0bb0001) (w 0x9dc000407384e6 0x1ee13a800080f3 0x203ec29f0001 0x2d8c000408384f2)) (q (w 0x21e0f68000810b 0x2044c26b0001 0xa6c000408d853a 0x25e13780008123) (w 0x204dc8ad0001 0x25e400040a591ca 0x2ae4b780008153 0x2057c9910001))) (q (q (w 0x2b7c00040b1839a 0x2d649b80008167 0x205bca8b0001 0x2aa400040b991da) (w 0x2f652580008177 0x205fc00516bd 0x83400040c1967e 0x3165b880008187)) (q (w 0x2063cb590001 0x2d3400040cb91f6 0x33e5ba8000819b 0x2068cbd50001) (w 0x28bc00040d3908e 0x3665a2800081ab 0x206fcbeb0001 0x8fc00040e1847a)))) (q (q (q (w 0x3b63ef800081c7 0x2077cc230001 0x28c400040f38e8a 0x3de55b800081eb) (w 0x2080c2430001 0x94400041039a96 0x41e47a8000820b 0x2088ca850001)) (q (w 0x317c000411383d2 0x45e1338000822b 0x208cc9710001 0xad4000412197a2) (w 0x4c67088000824b 0x2084c1090001 0xb04000413593ee 0x4fe52b80008273))) (q (q (w 0x20a0cdd30001 0x13a4000414b9792 0x5461498000829b 0x20b0c6310001) (w 0xb8c00040338066 0x5960f0800082c7 0x20b3cb6f0001 0x3744000416996a6)) (q (w 0x5c65e6800082df 0x20baccaf0001 0xbfc000417795ca 0x5ee114800082f3) (w 0x20bec9db0001 0x260c000417f8632 0x1600281da8303 0x20c2c18d0001))))) (q (q (q (q (w 0x36c00041898642 0x62e4ba800081b7 0x20c6c3230001 0x5ac000419b9c16) (w 0x676562800082d7 0x20cfc33b0001 0x5b400041a1970e 0x68e54f800082db)) (q (w 0x20d4c5510001 0x27c000405b80b6 0x6e619e8000813f 0x20b9c1730001) (w 0x1384000408b8116 0x71e4998000838b 0x20a2c1450001 0x254c00041c98846))) (q (q (w 0x7365b680008397 0x20e7c9d10001 0xdbc00041d98692 0x7763d0800083b7) (w 0x4b2000c37b0001 0x67406381b38366 0x4e00988e2818f 0xf8c21081610bb9)) (q (w 0x8d429e8a9d11ee 0x434291890b1a42 0xbc00985a50b2e 0x786368807b04f6) (w 0x14f421a823516f5 0x242c6908d2f0a46 0x1b4400985a5021a 0x14602880130b2e)))) (q (q (q (w 0x14e20f0c1e1005e 0xbc23a81e10732 0x348411a860483c3 0x2d4210810d1216) (w 0x1b2426a86cd0092 0x176420b85970b4a 0x10402480d9016a 0x78404480550026)) (q (w 0x2260f08031005e 0x3c02680350391 0x1d244e08720816b 0x43631485e9055e) (w 0x786018804d0105 0x1764144835103a1 0x359409681b3083e 0x640ce80830092))) (q (q (w 0x224009805102da 0x1acc04481e1016a 0x167400940518026 0x16741df405180a2) (w 0x1ea009c0510026 0x7dc0a24051981e 0x9c0e440898876 0x2d607280e90146)) (q (w 0x15f42b28433028d 0xa3414586b11006 0x53409986230c4a 0x1ed43bb853d046a) (w 0x722072c74f0f56 0xde405183d706aa 0x516183840f0826 0x4c41aa804907a5))))))) (q (q (q (q (q (q (w 0x51447480710392 0x17402f86fd0802 0x1b343f68867016a 0x8d40a680010c42) (w 0x51e0178c2f0f0a 0x219c05a805d0289 0x1ae435786cd0bd2 0x21542be83dd07c6)) (q (w 0x1d6a0a2c53d084e 0x16940728145028e 0x11dc26584d109a6 0x39601786db0b2e) (w 0x2d402e808f1299 0x431086cd0fda 0x16943bb8235029a 0x5160178c2f0e9e))) (q (q (w 0x2d402e805f0355 0x8d40a686210fda 0xfc04441478f0a 0x28c36d81470113) (w 0x1e120a3c02f016e 0x1fb43348d730636 0x51c36683e3039a 0x28c2cb8c2f0b4a)) (q (w 0x1b6c0728145016e 0x51e0098827005e 0xbc05b80a30111 0x39c01383828113) (w 0x1b3401b86730bd2 0x51c3ad84270112 0x39405b80a3028a 0x1b6c00988270b2e)))) (q (q (q (w 0x209c2ce86c1005e 0x159421686768113 0xa2c35888030afa 0x4cc3118625051a) (w 0x16942f38779029a 0x11dc265853d09a6 0x1ea42cb87c10f6e 0x1bc2072c02f0db6)) (q (w 0x2d402e805f011e 0x431086cd0fda 0x16942f38779029a 0x1d440178c2f01ca) (w 0x209c04487290b3a 0x641386b30026 0x2da2044c4770185 0x18843f680b500ba))) (q (q (w 0x1b6c4888235029a 0x19a469381b4811f 0x23c36681cd0fda 0x1d2a047c5970112) (w 0x1694047875309f6 0x4c4138001119a 0x209c000859d0f3e 0x641385a50e72)) (q (w 0x9ec1ee807100a1 0x23dc5388d2f0bba 0x148c11a80930d1a 0x34842d2853d084e) (w 0x20a4413890b1a62 0x14636280130002 0x11d41f181710bb9 0x9ec088408f9216))))) (q (q (q (q (w 0x19cc697862919ca 0x8d46988d730306 0x34842d28523011e 0x441380131216) (w 0x167436280511052 0x209c35986d1104e 0x612028c3bf0003 0x11dc47185950b3a)) (q (w 0x2e8a047c0510b3a 0x21409b812d0492 0x130429540b580c2 0x7f4184840f000a) (w 0x219c35d86b100d2 0x19a433582010c52 0x382002c37f0ce6 0x70a034c12d011a))) (q (q (w 0x39c157808d804e 0x17a432187270eee 0x2e0c339866b0c52 0x1afc051827b11d2) (w 0x4c406981c50dba 0xcc0c7802f0b2a 0x3962ce86d703e2 0x394099c4750315)) (q (w 0x4028808f0026 0xabc0468aee81cb 0x9ec32186230bc6 0x71436e86bf0146) (w 0xbc2ca813101a6 0x4cc2ce86d703e2 0x39439487a90ef2 0x144047818f0026)))) (q (q (q (w 0x1c404540138002 0x18404780131372 0x6000818f00a2 0x3c42d280d70311) (w 0x1042c584eb0bc2 0x2c9409c81250092 0x14c01781090262 0xdc259866c8027)) (q (w 0x1694364890b07c6 0x1b1420d842111c6 0x1b34110805d0086 0x11dc0d4801300a6) (w 0x11dc00980c90002 0x24d2028c6d10002 0x4c02880f90572 0x4e000847700a6))) (q (q (w 0x14540a0859b03a9 0x17bc49f8c05032a 0x11dc01781390112 0x2360d481ee80a3) (w 0x400980510192 0x11d403b82208027 0x4009805302fe 0x4029817f0192)) (q (w 0x8d40a640518026 0x4036817e80ef 0x14404680138026 0x4e00980c90002) (w 0xacc05f81c909a9 0x4c000800b127e 0x3e0078ccb0017 0x106c2c8859d1789)))))) (q (q (q (q (q (w 0x11dc02481090272 0xbc0bf8131024a 0x32400080530016 0x72400f400b801e) (w 0x5fa007c1a9127e 0x3c064800f0112 0x4036800b0002 0x2e0ce812c8003)) (q (w 0x4b2000c5d10001 0x55c634400f8042 0x1ac44d401382ba 0x8604c8468803f) (w 0x1e1a028c9e90e41 0xabc3644053835e 0x1b5c0988d2a8113 0x3bc1cc858e811b))) (q (q (w 0x2fe1cc8316811f 0x2592064c02f19f5 0x4b2014c7990052 0xdcc0ce80d382a2) (w 0x3be06480e58002 0x26436486ed10a1 0x4263668233023a 0x6f401a899b0b32)) (q (w 0x1a46e581ff0026 0x9c077800100fa 0x124092827b0392 0x324020803b033a) (w 0x29c3bb4069811a 0x1f6589806b01d6 0x1cd4487842f16f5 0x1f43908bef0e4e)))) (q (q (q (w 0x1afc634812f0d8a 0x9ec09680f70326 0xea408d809880fb 0x2c5204ccb331626) (w 0x1c8439a8ce511e2 0x4c0c486c50132 0x115403e812703fe 0x35c44cd86cd0b52)) (q (w 0x72401386db03ae 0x674024812504f6 0x1a401a80410076 0x32404680010392) (w 0x2c4c707406981de 0x9ec01386c112ca 0x1b3436d8079018e 0x3bc0648001106e))) (q (q (w 0x2a03ec06908f2 0x1f463d400b82d2 0x2440a1406980d2 0x3bc03c819d025a) (w 0x8203ec0c900d2 0x7fc009803b0082 0x3bc03480f900fa 0x2da010c0c9011a)) (q (w 0x2ea010c0210192 0x1694010403b86e6 0x71c53d816080d3 0x37da03ec9d50602) (w 0x1e1438387790cd2 0x23653a8b130fda 0xd5404685310e49 0x318424d80270db6))))) (q (q (q (q (w 0x6fc1f18be08133 0x326a075c7850ef2 0x3be0758ce5046a 0xf8c0c1411b8db6) (w 0x1c845f787330e6a 0x264097811b0e52 0x90409680ed0d7e 0x9ec042802f08f2)) (q (w 0x1d4421a8be08133 0x1d643ad8703113e 0x40a48dea8237 0x3b404c811a8267) (w 0xbc23c8241025a 0x266366827b010a 0x1a403e81330b46 0x4010802f08f2))) (q (q (w 0x2c1c09b88ee8267 0x131209cc02f05b2 0x3ac1b1823511ba 0x139a0a0c06b11d2) (w 0x1ecc38c837f014e 0x6c447782cb0282 0x23a408d80990e4a 0x214120812d01da)) (q (w 0x11e409c86cd04f6 0x1ec09985a3005e 0x90409680df00d2 0x8401784790002) (w 0x123c4774099810a 0x262099c02f18c2 0x4120812d0036 0xbc23c80850042)))) (q (q (q (w 0x2bc409780ee8133 0x1b0408d8479168e 0x904096802504f6 0x1b34042802f08f2) (w 0xc5c2cb83950b46 0x1a404c80210002 0x24c57940ef805e 0x23a457889bd11b6)) (q (w 0x18720a2c5a30d7e 0x1ac44848af305fa 0x51e46d8ce50c46 0x1ec07780250289) (w 0x165c120812d00d2 0x8401784790132 0x2bca04cc0850002 0x1ac44e389090a42))) (q (q (w 0x26f446d8ce50c46 0x6c09640ef95e2 0x401084790482 0x2660178099010a) (w 0x2640a4c5a50911 0x2c4c39240998042 0x2ebc08d86cd01d6 0x168c24883db1372)) (q (w 0x4b40e783270426 0x9c024804104f6 0x4c4092819d01ca 0xb8400586db0392) (w 0x53604c80010042 0x46a0abc0350909 0x23da0a0c6cd0282 0x1cd448786ff085e)))))))) (q (q (q (q (q (q (w 0x5763908bef0e4e 0x1c920b0c0990105 0x10842d1811b011a 0x1f420d80910d9a) (w 0x9ec024812d004e 0x1e40ce80c70db6 0x11e4170800b0032 0x46e4cd814480fb)) (q (w 0x57408d85a30281 0x4b436d80410122 0x1e40ce827b0092 0x2e03e82e10016) (w 0x1203ec2351491 0x227c3a88d73084e 0x1a400540058d9a 0x264000802102c2))) (q (q (w 0x2e0108149029a 0xe5c4ea8e070a69 0x3ec45083c680d3 0xde418186ed015a) (w 0x23a408e85351642 0x8240458211041e 0x1b3413d8085025a 0x1d442138a1c8133)) (q (w 0xde46d0875b0e9e 0xb1c26989070a6a 0xb2c1a981d10a36 0x12ac6ab87cd004e) (w 0x169423d809902b2 0x1b3413d802f0b46 0x1b6c047859700d2 0x2645c587248133)))) (q (q (q (w 0x9ec03486cd011e 0x168c2d281a30062 0x84000800b0b2e 0x2c01780bf00d3) (w 0x8441cb8534811f 0x4b401a81588133 0x21401080010132 0x271a04cc00b00f6)) (q (w 0x236c4de8af102a6 0x66428d40ad91d2 0xb6c16189890237 0x4ec2558d570f9a) (w 0x1b340568025025a 0x1ec13d808f0132 0x42cb85a30b4a 0x1a4042802f0042))) (q (q (w 0x168c2d280310e72 0x3392010c0210016 0x8405b406991e6 0x61c6a2400b8016) (w 0x27042f28e0f0776 0x1664010c6cd12ca 0x28c3608479106e 0x42cd800b005e)) (q (w 0x26645d810a811f 0x27042f189b30f32 0x1afc056c8c712ca 0x1c4026808f028b) (w 0x441b86cd049a 0x2c051802f08f2 0x16640108232811f 0x86366824d0b36))))) (q (q (q (q (w 0x23e017808f18f5 0x231c07e8d191c1d 0xbc03886bf1982 0x2a047c00b011e) (w 0x165c04740fd809a 0x22ec6b3846a829b 0x1ac2f185e5032e 0x143a441539382)) (q (w 0x54c3aa875b0e9e 0x1c92002c6cd11d2 0x168c474800500a2 0x1b34038814d0b4a) (w 0x2c05180010272 0x3f4047802f08f2 0x280414780f2800b 0x3bc03888db0d7e))) (q (q (w 0xbc00585a30b4a 0x53400280fd011e 0x3392002c08f0292 0x19a400b80370396) (w 0xde4e087ed0c42 0x227c3a8828f1431 0x1463ad874f0e92 0x1f743d9828f13b9)) (q (w 0x270401b85e30f06 0x2fbc5bd8734806f 0x14ec02880370e42 0x31435f88e90d9a) (w 0x165c088804d152a 0x28c06485a50b46 0x140058055012e 0x140ed40378002)))) (q (q (q (w 0x8d40c1408f806e 0x236c57989c71c76 0x442064c9bd15e2 0x3be002800b012e) (w 0x2114204812913f9 0x25f41ea83b712fe 0xfc0238039018a 0x1694005809701de)) (q (w 0x1404785970b46 0x271c71d819081df 0x1b04639890915e6 0xdc017800b0146) (w 0x3f404785970b46 0x283201bc0ef0d9a 0xdc00580970222 0xe40844005800a))) (q (q (w 0x372c0ff8013037a 0x8c0d9812d004e 0x5a42cd807104f6 0x14000800b007e) (w 0xde54a80008027 0x57c4aa85990025 0x8c096813b1b96 0x14000812102d2)) (q (w 0x8e01d85a88027 0x31a40c98963133d 0x14e0298162811f 0x22ec3c2810b0eed) (w 0x39c36285e31626 0x23c09d8053004e 0x1b34011803b02ba 0x9ec00986bf006e)))))) (q (q (w 0x1b6c02680710242 0x1400580a30002 0x22a447980768027 0x8e097834b18ae) (w 0x4c0ec80f50171 0x544007403b800a 0x1b1467288a8801f 0x1b6c07387ed0c42)) (q (w 0xf6a029c485004e 0x261403bc03f008e 0x3c0ae80a300a6 0x1c400980c303b2) (w 0x3f413d800b000a 0x1f4454408f8076 0x1b3401386db0696 0xfb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1884206),(1,11843944725587562201120),(2,1116992774622920750),(3,1117025214175567974),(4,136903627546738),(5,1116992773750472750),(6,2072640),(7,106115557031982),(8,120409946300530),(9,5030631863956500921818850984837152),(11,7140032177226853643078973828366365),(12,1053962723153756314),(13,1482931),(14,7708172374925484602595248007774234),(15,10588822941716789379103),(16,42041865998561619008304230506990665754),(17,41210936229531353689128120063311069216),(18,12685058205),(20,39881586497191598174354669554511372302),(21,15772000427),(22,113260301246479),(23,15771983918),(24,1466482),(25,12281856078),(27,118211392790574),(29,5132063720527578132209399830528032),(34,8523382168583398432918),(38,1794203),(39,66797763742179984220291104),(40,343045836467974861322859941900004148641821),(41,2765619109921556935242398525227276542025130010),(42,12013887643),(43,6494019613304059420700),(44,4594123668199524474959420227150868515209469984),(45,74961924031618763497300014),(48,136901479964718),(49,623996741871657917279189745710),(50,12685041819),(52,36572404390318332344320032),(54,1302683),(55,309518863618569940569451634728),(56,1286299),(57,12617924778),(59,14430027931),(60,12617859226),(61,12617924762),(62,41210936177537872039142135322602897439),(65,11946770586),(66,11611234350),(67,1499315),(68,1441257437901750304),(69,756691059396722734),(70,343041848134796866582116717990125337042958),(71,41210936229534073661541783593256599584),(72,12684992669),(73,309521584070553915114050027549),(74,1085484072322023622),(75,12684976283),(76,126035128898807509616402458),(77,10738720921),(79,8523359626942741372974),(82,12349530265),(84,15100797081),(85,100616455241842),(86,343044507442803162770842505061251305152538),(87,16443154602),(88,129758144315438),(89,123705729720462),(90,1121496924005982254),(91,11409768562),(92,1540266),(93,12953559208),(94,12282282134),(95,1053962723153625202),(96,10671562894),(97,1058470171877425198),(98,16376103026),(99,93468824289326),(100,5111781309110132012098974458241053),(101,12416622746),(102,12416622762),(103,12617728151),(104,824252201572737178),(105,106114953052206),(106,101167352037490),(108,14698496188),(109,136904835522726),(110,123158188515361),(111,139100369076378),(112,12617883694),(113,101716369686574),(114,106114281848878),(117,41875225602392195627825910310106529824),(118,1482909),(123,12684951709),(125,4543799551110257259754182165364767),(126,1117013116326232110),(127,3579082731498452017181),(128,126458267099183),(129,14429913271),(130,129204898447406),(131,12617965722),(134,8782758782368213235033796889542682),(136,12617752690),(137,846769099258085422),(138,9298023803246062305434),(139,128654807089199),(140,100616723710066),(141,623994626214584615929455812784),(144,15772123182),(145,338961118836927814842548535442753462722586),(146,129205233991726),(152,129204562903086),(153,576949881816782710966561390638),(154,1058466322848481437),(155,94019452526638),(157,127004935774254),(159,103366375194738),(160,23021416385295565323934667933491321323343361343519),(161,105563720744993),(162,343044507442803162770842689724232881143834),(163,343043510197258062886809040393473400168480),(165,1540247),(168,12953428014),(170,16108044367),(171,927834992868048942),(172,1085494515131858990),(174,343045836346216021146246026973840574513182),(177,129204428587054),(178,8892154900677513232430),(179,101716369662106),(180,16979959978),(181,1040432131183296558),(183,1040440377856041074),(185,1080993118688264238),(186,106115020046450),(187,106115020177522),(188,134705946468398),(189,1049439330035351702),(190,1022417732069671027),(192,14698340522),(194,1135039063265132590),(198,127005875159086),(199,1581239),(203,69955653855569445169670854628402978838),(205,16644849778),(206,12148097178),(207,12147998753),(208,16979828850),(209,12617728114),(212,14429708334),(215,103915459821614),(219,1121523315238363278),(220,1121528264383021102),(221,833264898251276334),(228,129202952192046),(230,86446866464004036719018015),(231,15772000413),(233,132504104607790),(236,1058459173472419886),(237,131955220693038),(238,12617769074),(239,1966286),(242,8523413693780991590447),(245,12148170866),(248,12282388594),(256,7160203125073955357503323803738134),(258,479156623139417778155876111317073861459982),(261,2430993581946599215423835047471378728346714140),(271,846816880043695580120248672326),(272,932332544376094766),(290,1008911880251703329),(299,75264635128894884081279129),(300,131956026753114),(301,69823436008529866393845783),(304,1121523315976249390),(336,138554572914812),(345,136354878382177),(347,15167873138),(348,932333094467485742),(349,8634116675671562698867),(351,19109802627395240610011181250073182240),(363,1040449725315268631),(367,123158188490785),(368,1085494515199189038),(377,986402131404865678),(378,995414828620832910),(380,1085497268139065425),(381,1040455770146414638),(385,6789158511833712345236),(399,1040432129639333934),(406,113813212414094),(409,614090802672497231485666066463),(432,9150666051479267631150),(434,1040432129907769390),(440,1085494517682487497),(441,1040437628204556334),(460,14698569842),(461,981904030141407347),(476,9298212968722585886781),(478,66801121486524786960179350),(482,240186967199498103152342990870),(486,1040449725315358862),(512,119311441690777),(514,1117015867454570701),(532,160949132097927575430135726094),(565,9150593986729276547159),(569,129208120270962),(572,15705333875),(580,132504037343265),(598,1121523315976560841),(601,1042382087327481035551121268758),(642,41210489810997543241977035699951992864),(644,37783101264017565484982304),(654,343045836346250665029640582780883600605216),(662,9298276029016866521177),(664,1135030264956944477),(666,134154512908402),(676,1040432681274720302),(679,136905640812658),(686,136903292002418),(735,3514655),(743,623992510224929416717212721184),(755,9150593972441799458873),(777,3547447),(788,3547457),(808,3383639),(811,3514711),(814,27808651527870649867649038),(830,1445719259778662482),(834,12987642858157554401312),(836,299610809168213914324107051039),(846,37783396492984790827851801),(849,1040440377856114857),(856,3416445),(882,1058466323519627468),(886,963870386419859479),(924,123158188507169),(950,85772108046369),(972,131957100593242),(973,8855491097759551512599),(977,1044962122311065646),(978,1117015867252736089),(995,8634085150470546792537),(998,1085494517078237230),(1014,3383583),(1015,27808651527870649867673622),(1025,3449209),(1050,114855701297610190408613948),(1051,9150666051479267893455),(1052,136902083854369),(1057,11474266657253639839758),(1064,19647258394216945615552526),(1065,132503030833198),(1073,309520072249192106574746091552),(1074,37783211921949166198456352),(1075,3383643),(1080,37783211917454912755327005),(1082,29319845686888028388589600),(1091,2629943),(1098,26599578080260235488083990),(1099,309521584070549423609117614102),(1100,2535600816706494325583344669671456),(1105,1121523314097201198),(1106,131955221053470),(1108,131955221332032),(1117,3416411),(1118,34760011924706101771321366),(1123,131957100101662),(1130,11437526309087280939033),(1133,128656686448704),(1134,8265123215508995563547),(1140,1135030266030686301),(1141,129206173802669),(1147,37783211921949166198521888),(1156,128657491869786),(1169,1116976274834137143),(1171,132505379938511),(1183,113810124955694),(1184,9298276019114752237646),(1186,15705161775),(1201,131954281717937),(1202,131957100298294),(1218,124807925784691),(1220,127007620407462),(1229,1040449725517127830),(1231,1013413832088191132),(1238,26599578080272879938953242),(1239,1085494518957400233),(1241,138554573144188),(1246,128656686366774),(1247,118209782366374),(1248,10551929453568162258970),(1257,123158188458017),(1258,127008090284239),(1262,1032495794575179479632694444058),(1265,96723215973969593341706272),(1276,65289373785574159936569492),(1277,7018337710537631101633530939990094),(1278,4543735175809846280925967297986708),(1280,9298086840439994327101),(1286,10604478497),(1292,37783211944481459865616416),(1293,105563586494497),(1299,129207382008015),(1316,26296202859673312393682958),(1318,1135041810500395123),(1331,986399382491603098),(1338,10551929453568162258958),(1342,1974336),(1345,1058460275534569670),(1351,2150160748464657939917601346150427),(1352,120960977641626),(1354,127008023109787),(1358,309521584070535900715876286496),(1361,27808651550416138681237526),(1365,83566574952471),(1376,1824007878944710662),(1377,1819489987075645487),(1393,4178651795082777512440015679045646),(1400,136355147006072),(1401,138554170261628),(1403,8523382168583801094294),(1405,9298023808193931911324),(1412,27808651527870649867649046),(1424,16375799922),(1454,1135026963334570077),(1480,41210936123061253803760776063729524762),(1482,1058466322915647630),(1489,12349530278),(1492,8892344068353730928655),(1495,9298167934925336166493),(1497,1058466322848104590),(1498,103916131229846),(1501,96768432914478),(1526,15705358383),(1532,1916975),(1549,10671595673),(1576,103916131229862),(1580,9150404801458388541468),(1584,96768164479022),(1587,138553095626845),(1588,96768433111086),(1592,537320986753730234229943689230),(1596,16107815019),(1597,16108044494),(1603,128656686120984),(1604,1040432130646196270),(1608,11807033199941621612576),(1610,1966127),(1614,215421213946507966182341214239),(1624,9150512902143969075257),(1626,9298212975316300472413),(1631,117651435413527),(1636,1884207),(1645,9298275991627162722397),(1650,11806461178467179749408),(1663,1581103),(1666,136353803935833),(1669,1121511768352768114),(1677,106114751733806),(1684,123155906789409),(1696,12765664862997775466522),(1707,132503030800430),(1710,129207314800791),(1720,1058466323049865370),(1743,747675611052908593),(1744,26297162157928485549760526),(1745,131956429406289),(1754,1843312),(1755,127005875298350),(1761,9298276029017134923869),(1762,36574286205931623916429337),(1765,1040428282355720238),(1767,8043645190834743615543),(1776,1080990919330308294),(1796,136355885252797),(1799,131957100380224),(1817,131956429406304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566958 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x43433184f113f5 0x4bc03e8163037a 0x23c3668b9100a6 0x28c13d800f02ba) (w 0x4c0ec807101fa 0x2e401d800b000a 0x20dc010400f800a 0x2c051800f08f2)) (q (w 0x1b3403881450002 0x2c0518001106e 0x31ec07e800f08f2 0x5040ae400f801e) (w 0x9ec05d80138b46 0xdc03881210043 0x2c36d804d0b2e 0x4002800f05c2))) (q (q (w 0x1dc4c28156806f 0x4c36d403b8186 0x165c09080bb04f6 0x3f401d807105c2) (w 0x2c002800f006e 0x8405c40138002 0x1b6c2cb804d05c2 0x1454a8071001e)) (q (w 0x1c0a010c00b0002 0x178c3ad874f0132 0x3a01bc0e71492 0xd45dd403b8b2e) (w 0x51a029c021000a 0x26f446d8af10772 0xec02981d300e2 0x3c009802101fa)))) (q (q (q (w 0x1c40a1400f8016 0x169c0388d288027 0x3c00580138026 0xdcc0bb80d2801f) (w 0x162429a40218002 0x1401880b9008e 0x383a01dc00b001e 0x1fb4310896519ca)) (q (w 0x2e4013827b01ce 0x28c36086db1776 0x3c01081730016 0x267a029c001000a) (w 0x14c4b180b90326 0x2c038803b0b52 0x4c00780050042 0x234028403b8016))) (q (q (w 0xf6c360853b0d9a 0x1afc13d84910a6a 0xadc018803f008e 0x1c405c80270db6) (w 0x840268c691776 0x401d85970b46 0x860058005001e 0x7ac05780470a69)) (q (w 0xb840108853025a 0x1400780010076 0x1600580130016 0x11e4017808702d5) (w 0x2e000800506c2 0xb6c1628e091641 0x4fc065812d02de 0xcc19f80d50156))))) (q (q (q (q (w 0x36dc0f889bf010a 0x11cc0aa8032801f 0x400283610016 0x5ec628814a8017) (w 0x11e44d78495025a 0x2c6db802f010a 0x1522009c001000a 0x31a40b2885301c6)) (q (w 0x140058db70026 0xc7c007400b8002 0x1400581f102d6 0xa436040058002) (w 0x383c2e788508017 0x173c43a87b8801f 0xe3c5d78e0f09da 0xcb436b835f0592))) (q (q (w 0x126c09b813306b6 0x167c2d080df0926 0x6c03d827b01da 0x12b40428261025a) (w 0xbc23c8001000a 0xb2417a8a908027 0x123c1a7830d0aee 0x860008c6105e6)) (q (w 0x15bc050825b001d 0x5408e86c10a62 0x9c09b8355092a 0x37c01786d70042) (w 0x32c076859f0b42 0x1ec108820f04f6 0x214130812d0036 0x560008005095a)))) (q (q (q (w 0x117c46388dd1129 0x12c328805d0cd2 0x1b341ee839b043e 0x4cc013800a8043) (w 0x5447480210aee 0x4c16582d90d9a 0x3b4065859f01be 0x6c03d8211041e)) (q (w 0xbc23c8261025a 0x2e0428001000a 0x31ea009c02f18f5 0x258a005c02f0016) (w 0x98400ac12d0b42 0x11e4002800b010a 0x4b40cf8001005e 0x14017847904c2))) (q (q (w 0x134005c0850002 0x8605686cc8037 0x1afc0108a950025 0xbc2ca801b00e2) (w 0x14000800b0146 0x142d0859f0e72 0x1b043cd800e8017 0x106c21080271ae2)) (q (w 0x2bdc36680350092 0x10436b804904f6 0x20c03c80c70b3e 0x4002859501ca) (w 0x24403c40138016 0xb64451812d0037 0x196431480888043 0x29342bb83dd043e)))))) (q (q (q (q (q (w 0x6f405884eb058e 0x12bc6e582cb06aa 0x9ec07b80e31146 0x16840e48125039e) (w 0x210c10e40298b2a 0x4bc01389650f36 0x1e2019cc691776 0xee23c82fb01ee)) (q (w 0x1401086cd0052 0x86009800b0002 0x197200fc01f0399 0x7c3a7837f014e) (w 0x1b3409786c1003f 0x2bec474899b18d2 0x75c0248041004e 0x724092859f0d7e))) (q (q (w 0x142ca85a10262 0x84009800b0002 0x275416c8de08053 0xca025c4790002) (w 0x1e436081d715f6 0x1b342ca85a10106 0xa400580050096 0x86005819d0042)) (q (w 0xec0e781d90259 0xa6010800b0002 0xf6c366801f1149 0x23a4634812f130a) (w 0x167c35f802715f6 0x4940eb80490082 0x16840c281310392 0x4c00580050b2a)))) (q (q (q (w 0x8463d80290042 0x1b12009c00b033a 0x27f445d8d411b9e 0xdc073822b0bc6) (w 0x31a4013812f0d82 0x64c0d786cd060e 0xe454a812711d6 0x1342cf82a5007e)) (q (w 0x16542d080710172 0x28c0058001000a 0x1c4009401f8026 0x2a540a286cc8043) (w 0x7c02680210053 0x28c00080050b2a 0x31c407d401f8026 0x9c24689fd0aee))) (q (q (w 0x23a42d0816318d2 0x22f439385950b3e 0x27f42bb86ed07ba 0x1b3400a8c69091a) (w 0x83c474803f152a 0x484066859f04f6 0x16540dc85a102f2 0x28c0058001000a)) (q (w 0x134038812b0252 0x1340148013003e 0x4002859500e2 0x7200ac0130146) (w 0x188431188670d62 0xa3c3c88509055e 0x9641508e3301fe 0x23a405188a9114a))))) (q (q (q (q (w 0x16542d0859f0d7e 0x54026807118f6 0x2e00580050026 0x2c00285a11071) (w 0x6f429d88648017 0xde42068c610a6a 0x195c53a83cb004e 0x103441a40138b7e)) (q (w 0x31840138da106f2 0x189c35b82af037a 0x32d44ee40138026 0x270427685e30f72) (w 0x1e6c70780130246 0x231c4b289b30f32 0x1b3413d85a10b3e 0x165416a82d90022))) (q (q (w 0x1445182cb0276 0x4e000800b02e6 0x1b246cf8003055d 0x165436b80351b46) (w 0x1409d85a10b3e 0xa9400980bf0002 0x16540d1803104f6 0x4b400581730b42)) (q (w 0x2dc0008005010a 0x1f1c4d640038016 0x15ac360809d0d8a 0x31436b811d1a16) (w 0x1b3401f80470072 0x16842cf82d90222 0x5cc02a80970146 0x1445182cb0016)))) (q (q (q (w 0x21409681db0002 0xa92009c0030016 0x1654018807300e2 0x44200ac0050b42) (w 0x1bb4007401d8122 0x342c47486c113fa 0x11c01c804d0dae 0x9ec03281af004e)) (q (w 0x5cc2d0859f0b2a 0xfc005801d024e 0x3840008005152a 0x4c001800b002a) (w 0x167c39c800b03b6 0x1e62001c0050b42 0xc0c36086ed0fde 0xe6402188e9023a))) (q (q (w 0x16842cf85950012 0x32c2ae837902e6 0x22c35f8113041e 0x2c00280030252) (w 0x11c2ae40098002 0x2c00280030012 0x91401282568013 0x7ac2a78009141a)) (q (w 0x2c2cf85a10006 0xe002859d000a 0x4c409280d115f5 0x36c3d14009831e) (w 0x184634800908f2 0x6ec05a81190b2a 0x146db8ba30492 0x632002c0030002))))))) (q (q (q (q (q (q (w 0x40018005007e 0x1b5449f8c788007 0x4b409d8d1b18c2 0xc000802f010a) (w 0x16c0ba400581ca 0xc00080050256 0x2cc49f81da800b 0x16c00281a10b52)) (q (w 0x260018001010a 0x1624590822103b5 0xc40d18009022a 0xc000808500b6) (w 0x6bc03c4009800a 0x8c634400b927e 0x2e4098819303ae 0x240d4809f0016))) (q (q (w 0x31ec0008003000a 0x240d4809f0016 0x383a007c0010006 0x10409880a90eda) (w 0x3c07c80f105be 0x140d4809f0036 0x2dc00180010012 0x10c11040058012)) (q (w 0x14d4007c1db0013 0x16c0f581130422 0x400281290256 0x1b400140058006) (w 0xc03680048027 0x6a40a8809e800b 0x21d200ac0010006 0xa844548e330a12)))) (q (q (q (w 0x12436b8da3175e 0x4c40e7859f04f6 0x21400585950172 0x1463d81a9013e) (w 0x5404280130016 0x400181a9013e 0x2440548a1a8037 0x5400d807901ba)) (q (w 0x404f80850026 0x1ee200ac0030352 0x383c276879910c6 0x4413d853b1366) (w 0x14d408f81bd0dae 0x3046308041019e 0xae4110800905aa 0x409d8003127e))) (q (q (w 0xa9460d89d303b6 0x165409688a30346 0x5cc00285a10b3e 0x2140018001002a) (w 0x44007855c8023 0x2dc0018015000a 0x16001806d002a 0x1a4075400f8b4a)) (q (w 0x1b142d1827b03ae 0x1b3405c8131039e 0x214c634812f02d2 0x460d4809f010a) (w 0x32408780570e25 0x371464380a90136 0x26f457989090a7a 0x5a436680110032))))) (q (q (q (q (w 0x21442986db0016 0x236a008c1a9013e 0x10404881310eda 0x3e4078809b00f2) (w 0x2c2ce800f0022 0x404f80850026 0x2e00280030352 0xb0c4c4811b03b9)) (q (w 0x355c3e6893f05b6 0x4b409d81590956 0x169403181a9010a 0x400585970b3a) (w 0x2da007c0050006 0x2c001800f00da 0x14d400480c8801f 0x1afc2d181eb0422))) (q (q (w 0x1b340948113004a 0x1694031800f0352 0x400585970b3a 0xc03680050006) (w 0x41449f82ba800b 0x27c04280131912 0x146db80030352 0xc00283650002)) (q (w 0xbbc03740018002 0x1a7c67285650ace 0x2001c2350c42 0x2ea434240059992) (w 0x53c158400986be 0xe29e80028017 0x32007c59703bd 0x1b0400085970666)))) (q (q (q (w 0x278a006c595001e 0x6b40d3821b110e 0x29f40ef400f9246 0x1fb40e080028023) (w 0x4e15380e915c6 0x1884001800b0ac9 0xe2f287ed1006 0x299c20e8a01009d)) (q (w 0x1e5c02282c30622 0xde433e82b08017 0xf7414583d51586 0x1e2c213851d11ee) (w 0x2b0433c85a308e2 0x11ec000800b0f12 0x1e544a08797096a 0xc65f80e70146))) (q (q (w 0x17402f80670dd6 0x32c44a087950026 0x167400884ff0f2e 0x34002847b0002) (w 0xb436081df0a06 0xe00089450002 0x2c242078a8f08c1 0x1b22005c42707be)) (q (w 0x6dc1e6800f801e 0x9c00280030002 0x4e64a80008023 0x10a200ac36d1505) (w 0x100436489231556 0xb644ea859d002a 0x1400180130002 0x14b425987dc8033)))))) (q (q (q (q (q (w 0x1b941de401b8f0a 0x249c01f8a27023a 0x4d45ca8bb306da 0x1c1a00ec31306e2) (w 0xf7c02c4017802e 0x81466d828f07c2 0x10a411a85e718b2 0xdc409a801b002e)) (q (w 0x1ac00083130b46 0x29d43f686690bca 0x10a200bc6cd0b3a 0xb9400587790bce) (w 0x6c235837f1b42 0x178c3f686691176 0x29d42f2806b032e 0x167400b85a30d9a))) (q (q (w 0x12d419f80010032 0x1400680030026 0x1416b80108017 0x3a008c0270006) (w 0x1400085a3003a 0x1f72007c0270006 0x5e3c287c10d12 0x1ddc3bc88990f05)) (q (w 0x1ea434487b28033 0xc1c1658aa28037 0x804004835906b6 0x8d464e4009804e) (w 0x6c1bf80091b86 0x1ac19f80170032 0x1ac2ce800f0b46 0x6b40d380110d9a)))) (q (q (q (w 0x4c25a80010016 0x4c2d2800d0006 0x1b14360800117f2 0x1b2c27f80008007) (w 0x2e2ce80128013 0x360008087022d 0x972007c1010001 0x1a8c0818a950196)) (q (w 0x2c36d4011810e 0x542008010802f 0x2c0c782d913aa 0x3c00480030026) (w 0x3e0008bf90006 0x357405e81670449 0x21c0c0802b009a 0x5600c87848023))) (q (q (w 0x1740ad82f90789 0x2f411184c30596 0x4f425589af0d46 0x3b40418091025a) (w 0xafc4748071020e 0x1ed429687c106fe 0x21c36685a30b2e 0x141411580a48033)) (q (w 0x6e29e8a19153a 0xa3c08380710d7d 0x6e1f1801b04f6 0x1d411588970de1) (w 0x4f405e822300ba 0x3b40838091025a 0xdfc438870f00e2 0x6429e801b0f52))))) (q (q (q (q (w 0x168c3668015010e 0x4400b818f0b2e 0x13e427e800b067e 0xc00780130002) (w 0x13f400580070012 0x2fe400180130002 0x4c24486c10002 0x4a001c0130b4a)) (q (w 0x32c4fc40078b2e 0xb0c2ce84050252 0x47c2cb8453054a 0xf407888eb01ae) (w 0x289c06c8395071e 0x3e6b88d5d0626 0x20a008c07f0005 0xe2c0248095098e))) (q (q (w 0x40f282d91336 0x4c00180810da6 0x5e004800109fa 0x5c23c81e517d9) (w 0x1ed200bc0090002 0x18a4648828f057e 0x341422f820b0ce6 0x66366801516ba)) (q (w 0x1b1436d88d50d79 0x18a430989e3034a 0x1e94633845f0ce6 0x5427e80191836) (w 0x6636684f909fe 0x306c47480930e1d 0x1f041bf869d0de2 0x643a887a90f7e)))) (q (q (w 0xc2ce8007002a 0x427f84f90026 0x4c001800f0d9a 0x13e436a80170012) (w 0xacc3db40078002 0xac096817d135e 0x21c0838083176a 0x13f400980110b3a)) (q (w 0x1c00680070002 0x1c0368002800f 0x2001c00301ba 0x36d2001c00319fe) (w 0xe001800109e6 0x2fe400184730335 0x280010016 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h73 h95 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2566958 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u18 Z1308 18),Z2258,Z3525⟩,⟨(R u73 Z551 73),Z1503,(R u55 Z2600 55),Z3799⟩,⟨Z783,(R u98 Z1839 98),(R u55 Z2829 55),Z3943⟩,⟨(R u18 Z1083 18),(R (R Z2086 u9 9) u33 33),(R (R Z3200 u61 61) u64 64),Z4076⟩⟩,⟨⟨(R u1 Z212 1),(R Z1388 u95 95),Z2329,Z3614⟩,⟨Z617,Z1538,Z2656,Z3859⟩,⟨(R u18 Z890 18),(R u34 Z1911 34),Z2922,Z3966⟩,⟨(R u55 Z1133 55),(R u34 Z2122 34),(R u128 (R u127 Z3297 127) 128),Z4120⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1413,Z2362,Z3661⟩,⟨(R u73 Z656 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2712 55),(R (R Z3897 u8 8) u72 72)⟩,⟨(R (R Z964 u67 67) u81 81),(R u55 Z1961 55),Z2969,Z4030⟩,⟨Z1187,Z2174,Z3339,Z4140⟩⟩,⟨⟨Z519,Z1453,(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z724,Z1799,Z2787,Z3919⟩,⟨(R u82 Z1010 82),Z2013,Z3087,Z4054⟩,⟨Z1262,Z2228,Z3460,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2275,Z3560⟩,⟨Z581,Z1510,(R Z2618 u59 59),Z3817⟩,⟨Z790,Z1872,(R u55 Z2863 55),Z3949⟩,⟨(R u18 Z1095 18),Z2093,(R u128 Z3216 128),Z4104⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),Z2333,Z3619⟩,⟨Z628,Z1617,Z2679,Z3864⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3972⟩,⟨(R u55 Z1142 55),(R u34 Z2132 34),(R u128 Z3316 128),Z4124⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1424,Z2368,Z3691⟩,⟨(R Z668 u69 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),(R (R Z3903 u8 8) u72 72)⟩,⟨(R u18 Z972 18),(R u55 Z1974 55),(R Z2989 u50 50),Z4035⟩,⟨(R Z1205 u8 8),(R (R Z2195 u47 47) u59 59),Z3412,Z4156⟩⟩,⟨⟨Z530,(R (R Z1473 u31 31) u61 61),(R u128 Z2477 128),Z3758⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1810 34),(R Z2804 u114 114),Z3925⟩,⟨Z1025,(R Z2034 u8 8),(R (R Z3096 u59 59) u64 64),Z4060⟩,⟨Z1268,Z2233,Z3467,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1332 82),(R (R Z2299 u47 47) u61 61),Z3578⟩,⟨Z598,Z1527,Z2636,Z3835⟩,⟨Z806,Z1886,(R u128 Z2896 128),Z3955⟩,⟨(R u82 Z1109 82),(R u73 Z2100 73),Z3223,Z4110⟩⟩,⟨⟨Z346,Z1399,Z2341,Z3635⟩,⟨Z638,(R (R Z1631 u31 31) u64 64),(R Z2697 u114 114),Z3874⟩,⟨Z922,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3978⟩,⟨Z1158,(R u98 Z2148 98),Z3321,Z4130⟩⟩,⟨⟨(R u73 Z486 73),Z1429,Z2376,Z3716⟩,⟨Z694,(R Z1769 u33 33),(R (R Z2752 u119 119) u125 125),(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z985 18),Z1988,Z2997,Z4041⟩,⟨Z1215,(R (R Z2217 u111 111) u123 123),Z3432,Z4160⟩⟩,⟨⟨(R Z536 u9 9),Z1490,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1815 34),(R u63 (R u55 Z2814 55) 63),Z3931⟩,⟨Z1058,Z2043,(R u128 Z3115 128),Z4064⟩,⟨(R u73 Z1277 73),Z2242,Z3493,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z612,Z1533,(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨Z815,(R (R Z1903 u69 69) u97 97),(R u128 Z2903 128),Z3959⟩,⟨(R u82 Z1120 82),(R u73 Z2109 73),(R u128 (R u127 Z3293 127) 128),Z4114⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1404,Z2356,Z3642⟩,⟨Z648,(R u128 Z1651 128),(R u55 Z2703 55),Z3879⟩,⟨Z948,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3327,Z4136⟩⟩,⟨⟨Z498,Z1437,Z2448,Z3724⟩,⟨Z718,Z1789,Z2773,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114),Z4048⟩,⟨Z1248,(R (R Z2221 u111 111) u123 123),Z3451,Z4164⟩⟩,⟨⟨Z544,(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773⟩,⟨Z777,(R u98 Z1829 98),(R u63 (R u55 Z2821 55) 63),Z3937⟩,⟨(R (R Z1074 u69 69) u81 81),Z2064,Z3177,Z4070⟩,⟨(R u18 Z1297 18),Z2253,Z3505,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2259,Z3546⟩,⟨(R u73 Z554 73),Z1504,(R u55 Z2601 55),Z3800⟩,⟨Z784,(R u98 Z1840 98),Z2859,Z3944⟩,⟨(R u18 Z1088 18),(R (R Z2088 u9 9) u33 33),(R (R Z3201 u61 61) u64 64),Z4077⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),Z2330,Z3615⟩,⟨Z618,Z1540,Z2664,Z3860⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),Z2932,Z3969⟩,⟨Z1135,(R u34 Z2125 34),(R u128 (R u127 Z3298 127) 128),Z4121⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1414,Z2363,Z3670⟩,⟨(R u73 Z657 73),(R u98 Z1735 98),Z2733,(R (R Z3900 u8 8) u72 72)⟩,⟨(R (R Z966 u67 67) u81 81),(R u55 Z1964 55),Z2972,Z4032⟩,⟨Z1191,(R (R Z2191 u47 47) u59 59),Z3341,Z4153⟩⟩,⟨⟨Z520,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z735,(R u34 Z1800 34),Z2788,Z3922⟩,⟨(R u82 Z1011 82),Z2016,(R (R Z3092 u59 59) u64 64),Z4055⟩,⟨(R u73 Z1264 73),Z2229,Z3462,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),Z2276,Z3572⟩,⟨Z588,Z1513,Z2623,Z3823⟩,⟨Z793,(R Z1875 u33 33),(R u55 Z2865 55),Z3950⟩,⟨(R u82 Z1103 82),(R u73 Z2094 73),(R u128 Z3218 128),Z4105⟩⟩,⟨⟨Z318,Z1394,Z2335,Z3620⟩,⟨Z632,(R (R Z1628 u31 31) u64 64),Z2680,Z3866⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R u55 Z1145 55),(R u34 Z2135 34),Z3317,Z4127⟩⟩,⟨⟨(R u73 Z455 73),Z1425,Z2370,Z3697⟩,⟨Z671,Z1746,(R (R Z2748 u119 119) u125 125),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u18 Z974 18),(R u55 Z1977 55),(R Z2990 u50 50),Z4038⟩,⟨Z1210,(R (R Z2196 u47 47) u59 59),Z3417,Z4157⟩⟩,⟨⟨Z531,Z1478,(R u128 Z2480 128),Z3759⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1811 34),(R Z2805 u114 114),Z3928⟩,⟨(R Z1046 u17 17),Z2039,(R u128 Z3109 128),Z4061⟩,⟨(R u73 Z1271 73),Z2235,Z3488,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z1337,(R (R Z2300 u47 47) u61 61),Z3579⟩,⟨Z604,Z1528,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z807,Z1892,(R u128 Z2899 128),Z3956⟩,⟨(R u82 Z1113 82),Z2102,(R Z3228 u125 125),Z4111⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z1400,Z2343,Z3637⟩,⟨(R Z643 u9 9),(R u128 Z1645 128),(R Z2699 u114 114),Z3875⟩,⟨Z926,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3979⟩,⟨Z1167,(R u98 Z2151 98),Z3323,Z4131⟩⟩,⟨⟨(R u73 Z489 73),Z1430,Z2381,Z3718⟩,⟨Z695,Z1777,Z2753,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u82 Z997 82),Z1991,Z2998,Z4044⟩,⟨Z1217,(R Z2218 u111 111),Z3437,Z4161⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z1495 u95 95) u125 125),Z2525,Z3764⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1826 98),(R u63 (R u55 Z2815 55) 63),Z3934⟩,⟨Z1064,Z2045,(R u128 Z3116 128),Z4067⟩,⟨(R u73 Z1280 73),Z2243,Z3495,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z613,Z1534,(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨Z816,Z1905,(R Z2908 u119 119),Z3960⟩,⟨(R u82 Z1121 82),(R Z2111 u97 97),(R u128 (R u127 Z3294 127) 128),Z4115⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1406,Z2357,Z3644⟩,⟨(R u73 Z650 73),(R u128 Z1652 128),(R u55 Z2704 55),Z3881⟩,⟨Z950,(R u98 Z1949 98),Z2965,Z4025⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3328,Z4137⟩⟩,⟨⟨(R Z511 u66 66),Z1442,Z2453,Z3733⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),(R Z2776 u50 50),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114),Z4049⟩,⟨(R (R Z1256 u9 9) u17 17),(R (R Z2222 u111 111) u123 123),Z3452,Z4166⟩⟩,⟨⟨Z545,Z1500,Z2594,Z3774⟩,⟨Z778,(R u98 Z1836 98),(R u63 (R u55 Z2823 55) 63),Z3938⟩,⟨Z1076,Z2065,Z3196,Z4073⟩,⟨(R u18 Z1302 18),Z2254,Z3506,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1319 82),Z2270,Z3553⟩,⟨Z557,Z1507,(R u55 Z2606 55),Z3813⟩,⟨Z787,(R u98 Z1841 98),(R u55 Z2860 55),Z3945⟩,⟨(R u18 Z1089 18),(R (R Z2089 u9 9) u33 33),(R u128 Z3214 128),Z4078⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z1390 u95 95) u123 123),Z2331,Z3616⟩,⟨Z621,Z1552,(R Z2670 u50 50),Z3861⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3970⟩,⟨(R u55 Z1136 55),(R u34 Z2128 34),(R u128 (R u127 Z3299 127) 128),Z4122⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1421,Z2364,Z3680⟩,⟨Z660,(R u98 Z1736 98),Z2736,(R (R Z3901 u8 8) u72 72)⟩,⟨(R (R Z967 u67 67) u81 81),(R u55 Z1968 55),Z2977,Z4033⟩,⟨Z1197,(R Z2192 u47 47),Z3352,Z4154⟩⟩,⟨⟨Z522,(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3745⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1801 34),Z2789,Z3923⟩,⟨(R u82 Z1012 82),Z2019,(R (R Z3093 u59 59) u64 64),Z4056⟩,⟨Z1265,Z2230,Z3463,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2283,Z3574⟩,⟨Z590,Z1515,Z2624,Z3824⟩,⟨Z796,Z1880,(R u55 Z2866 55),Z3951⟩,⟨(R u82 Z1107 82),Z2096,(R u128 Z3219 128),Z4108⟩⟩,⟨⟨Z320,Z1395,Z2337,Z3632⟩,⟨Z633,(R (R Z1629 u31 31) u64 64),Z2681,Z3868⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),Z2946,Z3976⟩,⟨(R u55 Z1148 55),(R u34 Z2137 34),Z3318,Z4128⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1426,Z2374,Z3703⟩,⟨Z678,Z1751,(R Z2749 u119 119),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u18 Z981 18),(R Z1980 u47 47),Z2994,Z4039⟩,⟨Z1212,Z2205,Z3424,Z4158⟩⟩,⟨⟨Z532,Z1479,(R Z2483 u111 111),Z3760⟩,⟨Z751,(R u34 Z1812 34),(R u63 (R u55 Z2808 55) 63),Z3929⟩,⟨Z1051,Z2040,(R u128 Z3110 128),Z4062⟩,⟨(R u73 Z1273 73),Z2239,Z3489,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1341,(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨Z607,Z1530,(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨Z809,(R (R Z1900 u69 69) u97 97),(R u128 Z2900 128),Z3957⟩,⟨(R u82 Z1115 82),(R u73 Z2103 73),(R u128 (R u127 Z3291 127) 128),Z4112⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z1401,Z2345,Z3639⟩,⟨(R u73 Z645 73),(R u128 Z1648 128),Z2700,Z3876⟩,⟨Z934,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3980⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3324,Z4132⟩⟩,⟨⟨(R u73 Z491 73),Z1432,Z2435,Z3719⟩,⟨Z709,Z1778,Z2762,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u82 Z998 82),Z1997,Z3001,Z4045⟩,⟨(R Z1234 u72 72),(R (R Z2219 u111 111) u123 123),Z3439,Z4162⟩⟩,⟨⟨(R u73 Z541 73),(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),(R u63 (R u55 Z2817 55) 63),Z3935⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2059 u72 72),Z3117,Z4068⟩,⟨Z1288,Z2250,Z3496,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z614,Z1535,Z2647,Z3854⟩,⟨(R Z827 u72 72),(R u34 Z1906 34),Z2912,Z3964⟩,⟨Z1129,Z2117,(R u128 (R u127 Z3295 127) 128),Z4118⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1407,Z2359,Z3647⟩,⟨(R u73 Z651 73),(R Z1653 u95 95),Z2706,(R (R Z3895 u8 8) u72 72)⟩,⟨Z952,(R u98 Z1950 98),Z2966,Z4028⟩,⟨Z1182,(R u98 Z2161 98),Z3333,Z4138⟩⟩,⟨⟨Z512,Z1446,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),Z2782,(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3071,Z4050⟩,⟨(R (R Z1259 u9 9) u17 17),Z2223,Z3456,Z4167⟩⟩,⟨⟨Z548,Z1501,(R u55 Z2595 55),Z3784⟩,⟨Z780,(R u98 Z1837 98),(R u63 (R u55 Z2824 55) 63),Z3939⟩,⟨(R u18 Z1077 18),Z2067,(R (R Z3198 u61 61) u64 64),Z4074⟩,⟨(R u18 Z1303 18),Z2256,Z3521,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2271,Z3559⟩,⟨Z565,Z1509,(R u55 Z2613 55),Z3816⟩,⟨Z789,Z1852,(R u55 Z2862 55),Z3946⟩,⟨(R u18 Z1094 18),Z2091,(R u128 Z3215 128),Z4103⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),Z2332,Z3618⟩,⟨Z622,Z1606,Z2678,Z3863⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u55 Z1139 55),(R u34 Z2131 34),(R u128 (R u127 Z3300 127) 128),Z4123⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1423,Z2365,Z3689⟩,⟨(R u73 Z663 73),(R u98 Z1739 98),Z2745,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u18 Z971 18),(R u55 Z1970 55),Z2978,Z4034⟩,⟨Z1200,(R (R Z2193 u47 47) u59 59),Z3385,Z4155⟩⟩,⟨⟨Z529,(R (R Z1471 u31 31) u61 61),Z2474,Z3756⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1802 34),Z2795,Z3924⟩,⟨Z1023,Z2025,(R (R Z3094 u59 59) u64 64),Z4059⟩,⟨(R u73 Z1267 73),Z2231,Z3465,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),(R (R Z2297 u47 47) u61 61),Z3575⟩,⟨Z591,Z1516,Z2630,Z3833⟩,⟨Z804,Z1881,(R u55 Z2869 55),Z3952⟩,⟨(R u82 Z1108 82),(R u73 Z2097 73),Z3222,Z4109⟩⟩,⟨⟨(R Z323 u8 8),Z1398,Z2339,Z3633⟩,⟨Z634,(R (R Z1630 u31 31) u64 64),Z2682,Z3873⟩,⟨Z917,(R u98 Z1936 98),Z2947,Z3977⟩,⟨Z1156,(R u98 Z2145 98),Z3319,Z4129⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1428,Z2375,Z3706⟩,⟨Z681,Z1753,(R (R Z2750 u119 119) u125 125),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z983 18),Z1985,Z2995,Z4040⟩,⟨Z1213,Z2211,Z3427,Z4159⟩⟩,⟨⟨(R Z533 u9 9),Z1481,Z2488,Z3762⟩,⟨(R Z771 u95 95),(R u34 Z1813 34),(R u63 (R u55 Z2811 55) 63),Z3930⟩,⟨Z1053,Z2042,(R u128 Z3114 128),Z4063⟩,⟨Z1274,Z2240,Z3491,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z1363 u31 31) u59 59),Z2307,Z3591⟩,⟨Z610,Z1532,(R Z2643 u119 119),Z3841⟩,⟨Z810,(R (R Z1901 u69 69) u97 97),(R u128 Z2902 128),Z3958⟩,⟨(R u82 Z1119 82),(R u73 Z2106 73),(R u128 (R u127 Z3292 127) 128),Z4113⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1403,Z2351,Z3641⟩,⟨Z647,(R u128 Z1650 128),(R u55 Z2701 55),Z3878⟩,⟨(R Z940 u17 17),(R u98 Z1943 98),(R Z2962 u123 123),Z4019⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3325,Z4135⟩⟩,⟨⟨Z497,Z1436,Z2446,Z3722⟩,⟨Z713,Z1780,Z2768,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R Z3012 u114 114),Z4046⟩,⟨Z1235,(R Z2220 u123 123),Z3445,Z4163⟩⟩,⟨⟨(R u73 Z542 73),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3769⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),(R u63 (R u55 Z2820 55) 63),Z3936⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2063 u72 72),(R Z3121 u123 123),Z4069⟩,⟨(R u18 Z1290 18),Z2252,Z3498,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1375,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z615,Z1536,Z2655,Z3858⟩,⟨(R Z829 u72 72),(R u34 Z1910 34),Z2921,Z3965⟩,⟨Z1130,(R u34 Z2119 34),(R u128 (R u127 Z3296 127) 128),Z4119⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1412,Z2361,Z3651⟩,⟨Z654,(R u34 Z1719 34),Z2710,(R (R Z3896 u8 8) u72 72)⟩,⟨Z961,Z1958,Z2968,Z4029⟩,⟨Z1184,Z2170,Z3337,Z4139⟩⟩,⟨⟨Z518,Z1447,(R (R Z2458 u47 47) u64 64),Z3737⟩,⟨Z722,(R (R Z1796 u67 67) u97 97),Z2783,Z3918⟩,⟨(R u82 Z1009 82),Z2011,Z3085,Z4053⟩,⟨(R (R Z1260 u9 9) u17 17),Z2224,Z3458,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨(R u73 Z550 73),Z1502,Z2598,Z3794⟩,⟨Z781,(R u98 Z1838 98),(R u63 (R u55 Z2826 55) 63),Z3940⟩,⟨(R u18 Z1081 18),Z2076,(R (R Z3199 u61 61) u64 64),Z4075⟩,⟨(R u18 Z1306 18),Z2257,Z3524,(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
