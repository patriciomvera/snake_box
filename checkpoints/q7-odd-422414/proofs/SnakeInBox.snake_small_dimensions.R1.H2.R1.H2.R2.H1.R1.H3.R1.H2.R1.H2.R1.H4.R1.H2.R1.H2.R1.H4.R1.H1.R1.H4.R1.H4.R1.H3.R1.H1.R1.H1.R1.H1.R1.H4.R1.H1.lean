import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103916399583387) (lf 139104127639725) (lf 141838208024582)) (node (lf 117110136316053) (lf 113263389532298) (lf 1117025763931635894) (lf 117110136316053)) (node (lf 15100780689) (lf 16443482325) (lf 3178861) (lf 15100780689)) (node (lf 96218744414351) (lf 778271) (lf 136351925076026) (lf 96218744414351))) (node (node (lf 1138699) (lf 139100905906333) (lf 1974385) (lf 1138699)) (node (lf 118208171548823) (lf 4058707078566841499662) (lf 1024123) (lf 118208171548823)) (node (lf 127005875364007) (lf 53332287348761) (lf 131951596797976) (lf 127005875364007)) (node (lf 1080961229026295952) (lf 15705358563) (lf 136353267253326) (lf 1080961229026295952))) (node (node (lf 43432789811215) (lf 56630687948871) (lf 67627817787443) (lf 43432789811215)) (node (lf 2080612379) (lf 62128917192721) (lf 139104597410012) (lf 2080612379)) (node (lf 58827831877675) (lf 136903761928345) (lf 1294366) (lf 58827831877675)) (node (lf 12685090997) (lf 1908841) (lf 138553901154406) (lf 12685090997))) (node (node (lf 7600770206283894702214) (lf 14564270279) (lf 139104933028021) (lf 7600770206283894702214)) (node (lf 1302559) (lf 1728595) (lf 576527829895462974) (lf 1302559)) (node (lf 11879686315) (lf 139103322218709) (lf 113261912113206) (lf 11879686315)) (node (lf 828762948696850582) (lf 4501501008774590709802) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 9799024774) (lf 103366643826842) (lf 1135037413930401964) (lf 9799024774)) (node (lf 30238650343447) (lf 14027432139) (lf 576527280542384184) (lf 30238650343447)) (node (lf 123155772539024) (lf 48934106587159) (lf 1179664) (lf 123155772539024)) (node (lf 96218677297294) (lf 1843297) (lf 1835104) (lf 96218677297294))) (node (node (lf 10403045515) (lf 4228341807) (lf 4722875450107926020144) (lf 10403045515)) (node (lf 100615985488007) (lf 114912858300559) (lf 8255332411) (lf 100615985488007)) (node (lf 1035927981128999046) (lf 136903762043093) (lf 100066027552796) (lf 1035927981128999046)) (node (lf 63225878437907) (lf 495453140528414790) (lf 128657222615126) (lf 63225878437907))) (node (node (lf 96216999387271) (lf 113812943986823) (lf 549502383035138098) (lf 96216999387271)) (node (lf 102815008792731) (lf 132505178595529) (lf 1139544861982818492) (lf 102815008792731)) (node (lf 129204361732267) (lf 549490837760393290) (lf 126454441230366) (lf 129204361732267)) (node (lf 9002857885867424759956) (lf 132506789404841) (lf 138554169589866) (lf 9002857885867424759956))) (node (node (lf 7674638247921714299016) (lf 15638143177) (lf 1117027414004367540) (lf 7674638247921714299016)) (node (lf 423372451913842702) (lf 5839151123) (lf 8658034801) (lf 423372451913842702)) (node (lf 11879686285) (lf 139103053717661) (lf 128655075131446) (lf 11879686285)) (node (lf 136901614297269) (lf 129758144512170) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 11208351879) (lf 68723570860077) (lf 7584211023) (lf 11208351879)) (node (lf 47830836371463) (lf 15906513101) (lf 16712114393) (lf 47830836371463)) (node (lf 12081004712) (lf 423386199232135190) (lf 100065759117336) (lf 12081004712)) (node (lf 132503030849709) (lf 576514084926324816) (lf 1982578) (lf 132503030849709))) (node (node (lf 13624369291) (lf 4228243487) (lf 132507057660081) (lf 13624369291)) (node (lf 7896026202252887867526) (lf 936862535504150670) (lf 2072701) (lf 7896026202252887867526)) (node (lf 11342766217) (lf 136903762043081) (lf 123155772080156) (lf 11342766217)) (node (lf 102816619585683) (lf 128108608643239) (lf 131956428636256) (lf 102816619585683))) (node (node (lf 113811198713999) (lf 127007486173319) (lf 16309313715) (lf 113811198713999)) (node (lf 102815008776331) (lf 132506252353741) (lf 1056863) (lf 102815008776331)) (node (lf 129205167055019) (lf 549490837089239066) (lf 136350046027806) (lf 129205167055019)) (node (lf 279253966913847318) (lf 136904835670185) (lf 138555109113976) (lf 279253966913847318))) (node (node (lf 12013723795) (lf 1663051) (lf 2040023) (lf 12013723795)) (node (lf 87421510402190) (lf 117661972979858) (lf 3187075) (lf 87421510402190)) (node (lf 8707709976289488486540) (lf 1135030266232471708) (lf 1523770) (lf 8707709976289488486540)) (node (lf 136901614280857) (lf 1941613) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 13356032135) (lf 103916399599773) (lf 7449960495) (lf 13356032135)) (node (lf 100615582834835) (lf 1695823) (lf 136905641238713) (lf 100615582834835)) (node (lf 100617059377319) (lf 14430036119) (lf 117657945423896) (lf 100617059377319)) (node (lf 132503030833297) (lf 123709823844560) (lf 123159127523406) (lf 132503030833297))) (node (node (lf 918828891648401546) (lf 1745101) (lf 132506990543024) (lf 918828891648401546)) (node (lf 14564139161) (lf 1712209) (lf 139104664527069) (lf 14564139161)) (node (lf 15637815465) (lf 136903762026649) (lf 136349911810076) (lf 15637815465)) (node (lf 1089973376486105234) (lf 15504007335) (lf 128658296356966) (lf 1089973376486105234))) (node (node (lf 96217938911367) (lf 1035945575462789254) (lf 139104933028083) (lf 96217938911367)) (node (lf 12684861595) (lf 132506252353681) (lf 1007679) (lf 12684861595)) (node (lf 1053944579064430763) (lf 6510321693) (lf 131953073193006) (lf 1053944579064430763)) (node (lf 12416639143) (lf 1925227) (lf 12416639143) (lf 12416639143))) (node (node (lf 14161436819) (lf 12175328513094859710474) (lf 1990839) (lf 14161436819)) (node (lf 10671562897) (lf 16443416787) (lf 3293509) (lf 10671562897)) (node (lf 4058562945784431820814) (lf 6510338135) (lf 126456320278586) (lf 4058562945784431820814)) (node (lf 1531963) (lf 139104396091627) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 102816351084699) (lf 139104396091597) (lf 1138823)) (node (lf 810733705035423890) (lf 128656552321162) (lf 2039929) (lf 810733705035423890)) (node (lf 15100747921) (lf 14832803989) (lf 3309933) (lf 15100747921)) (node (lf 96768768688294) (lf 6376054863) (lf 138550948364346) (lf 96768768688294))) (node (node (lf 9597722763) (lf 851282596235411612) (lf 62129856913489) (lf 9597722763)) (node (lf 118209782161559) (lf 4058707078566841466894) (lf 8389615675) (lf 118209782161559)) (node (lf 127005338427527) (lf 66526426882073) (lf 136349643374616) (lf 127005338427527)) (node (lf 1080961228892078224) (lf 16242229475) (lf 138552290541646) (lf 1080961228892078224))) (node (node (lf 43433863553039) (lf 56630151012359) (lf 67627683438675) (lf 43433863553039)) (node (lf 3959660571) (lf 123709085573325) (lf 139104597409980) (lf 3959660571)) (node (lf 58827831894059) (lf 9150562459341049888920) (lf 113260301500446) (lf 58827831894059)) (node (lf 16443187381) (lf 66528037642343) (lf 131957099724906) (lf 16443187381))) (node (node (lf 1187857) (lf 15638012103) (lf 139104664330421) (lf 1187857)) (node (lf 34636696870935) (lf 5839167571) (lf 8658067577) (lf 34636696870935)) (node (lf 12684992683) (lf 123709890928797) (lf 117659958689846) (lf 12684992683)) (node (lf 1515577) (lf 130307900137643) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 103366643761306) (lf 1135039063399170220) (lf 11208302727)) (node (lf 47830836387863) (lf 14832738507) (lf 576527280542253112) (lf 47830836387863)) (node (lf 1417385) (lf 423386749323591750) (lf 136349106503696) (lf 1417385)) (node (lf 1450033) (lf 53332555800657) (lf 1884262) (lf 1450033))) (node (node (lf 11476787339) (lf 4228341791) (lf 4722875450107657584688) (lf 11476787339)) (node (lf 118208171532423) (lf 114912858267791) (lf 1007723) (lf 118208171532423)) (node (lf 1035927981531652230) (lf 119311441764505) (lf 102265050841116) (lf 1035927981531652230)) (node (lf 102816619602099) (lf 495453140528414758) (lf 136353804124246) (lf 102816619602099))) (node (node (lf 113809185431687) (lf 127007083520135) (lf 16443662563) (lf 113809185431687)) (node (lf 102814874558611) (lf 132506252353743) (lf 1139544861982818492) (lf 102814874558611)) (node (lf 102815948431499) (lf 549490837760393242) (lf 128653464518686) (lf 102815948431499)) (node (lf 1499191) (lf 136905372803273) (lf 133057014022256) (lf 1499191))) (node (node (lf 10403094675) (lf 14564270217) (lf 1135041812513849524) (lf 10403094675)) (node (lf 10671579287) (lf 7718199315) (lf 8658034785) (lf 10671579287)) (node (lf 15906250925) (lf 139103053652125) (lf 131953610063926) (lf 15906250925)) (node (lf 101717107875993) (lf 1062978719843958954) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 13355835527) (lf 68723570860061) (lf 7584210991) (lf 13355835527)) (node (lf 47832447049751) (lf 15906611405) (lf 16712016089) (lf 47832447049751)) (node (lf 1368103) (lf 14564384967) (lf 102264782405656) (lf 1368103)) (node (lf 97318524493969) (lf 15101305049) (lf 2031736) (lf 97318524493969))) (node (node (lf 13624500363) (lf 178126521466952) (lf 132506789224625) (lf 13624500363)) (node (lf 1253401) (lf 114363102478478) (lf 4722929499901061333084) (lf 1253401)) (node (lf 15637749927) (lf 119311441666201) (lf 126454307012636) (lf 15637749927)) (node (lf 133603213631667) (lf 15638257863) (lf 133055940280416) (lf 133603213631667))) (node (node (lf 96217938911371) (lf 1035945575865450695) (lf 1099011914909499570) (lf 96217938911371)) (node (lf 711654513434574986) (lf 132505178579089) (lf 1056831) (lf 711654513434574986)) (node (lf 129204361715851) (lf 1810525) (lf 138549069316126) (lf 129204361715851)) (node (lf 279253416822489110) (lf 1080992019110232232) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 14161207443) (lf 7181279307) (lf 2039991) (lf 14161207443)) (node (lf 10671595673) (lf 133055135768722) (lf 3326211) (lf 10671595673)) (node (lf 1433647) (lf 1135030266232406172) (lf 113262180548666) (lf 1433647)) (node (lf 136901614182553) (lf 68727060930667) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 7305658333200028598407) (lf 139100906021037) (lf 7449927759) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 44535523139655) (lf 1121530463204868280) (lf 118207768879251)) (node (lf 96218610196615) (lf 972895731106496662) (lf 123155503644696) (lf 96218610196615)) (node (lf 132503030800529) (lf 1859683) (lf 126457662455886) (lf 132503030800529))) (node (node (lf 918828892453707914) (lf 14228750536) (lf 132506722107568) (lf 918828892453707914)) (node (lf 7969822186296669536392) (lf 62128917192783) (lf 139104664527037) (lf 7969822186296669536392)) (node (lf 12416524425) (lf 136904298930377) (lf 138548935098396) (lf 12416524425)) (node (lf 12416622771) (lf 127008828350631) (lf 131956831289446) (lf 12416622771))) (node (node (lf 113810124955783) (lf 1646665) (lf 139104664576213) (lf 113810124955783)) (node (lf 14832345243) (lf 8265082710607389065360) (lf 909407) (lf 14832345243)) (node (lf 1053937981860438154) (lf 6241755165) (lf 138550143057966) (lf 1053937981860438154)) (node (lf 12282388647) (lf 4501501009324950700106) (lf 12282388647) (lf 12282388647))) (node (node (lf 7748434236364146507923) (lf 129206509478091) (lf 1892567) (lf 7748434236364146507923)) (node (lf 15100797081) (lf 14832836821) (lf 3342661) (lf 15100797081)) (node (lf 4058562945234340462606) (lf 6510338127) (lf 128655343566906) (lf 4058562945234340462606)) (node (lf 4501284810151336230938) (lf 132507057873101) (lf 4501284810151336230938) (lf 4501284810151336230938))))) (node (node (node (node (lf 1204359) (lf 846779546229620890) (lf 139104396091565) (lf 1204359)) (node (lf 954862087519273109) (lf 1679437) (lf 70926621024345) (lf 954862087519273109)) (node (lf 86871888822416) (lf 9003002018649834406036) (lf 3187075) (lf 86871888822416)) (node (lf 96768768688270) (lf 6376054815) (lf 1687630) (lf 96768768688270))) (node (node (lf 11476770955) (lf 1135011022027194524) (lf 4722875450107926216784) (lf 11476770955)) (node (lf 100615985488019) (lf 4058707078016750108686) (lf 8255332459) (lf 100615985488019)) (node (lf 127005875298439) (lf 66526963769369) (lf 138548666662936) (lf 127005875298439)) (node (lf 1466419) (lf 16242262243) (lf 123159664394326) (lf 1466419))) (node (node (lf 43433863667727) (lf 118211393167559) (lf 549502933931933778) (lf 43433863667727)) (node (lf 3959676955) (lf 132505178595533) (lf 139104597278908) (lf 3959676955)) (node (lf 58827831861259) (lf 8255152211) (lf 117658348077086) (lf 58827831861259)) (node (lf 12685058197) (lf 136905372803303) (lf 133056611369066) (lf 12685058197))) (node (node (lf 11879456911) (lf 14564335817) (lf 1135043461982863572) (lf 11879456911)) (node (lf 423372451913875478) (lf 7718215763) (lf 8658067569) (lf 423372451913875478)) (node (lf 15906218155) (lf 139103322218701) (lf 123157516910646) (lf 15906218155)) (node (lf 66524279136281) (lf 129207851638955) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 13355786375) (lf 102816283967642) (lf 7584211051) (lf 13355786375)) (node (lf 47832447000599) (lf 15906480331) (lf 576527279736946744) (lf 47832447000599)) (node (lf 1482921) (lf 423386749323591702) (lf 138548129792016) (lf 1482921)) (node (lf 62125695688721) (lf 576514084926357592) (lf 1917034) (lf 62125695688721))) (node (node (lf 13624270987) (lf 4228309039) (lf 132507057856721) (lf 13624270987)) (node (lf 118209782210711) (lf 113813078204559) (lf 8255266875) (lf 118209782210711)) (node (lf 11879653543) (lf 123709622509769) (lf 1277980) (lf 11879653543)) (node (lf 102816485367955) (lf 495453140528185382) (lf 126458870415456) (lf 102816485367955))) (node (node (lf 96217938927759) (lf 127008023109831) (lf 16443662515) (lf 96217938927759)) (node (lf 102814874558603) (lf 123709085573265) (lf 1056891) (lf 102814874558603)) (node (lf 129205167038635) (lf 549490837760327706) (lf 131951999451166) (lf 129205167038635)) (node (lf 279253966913945638) (lf 136905372803241) (lf 136355548954736) (lf 279253966913945638))) (node (node (lf 12013707411) (lf 15638012041) (lf 2040051) (lf 12013707411)) (node (lf 10671579279) (lf 118211795902611) (lf 8657969249) (lf 10671579279)) (node (lf 15906349229) (lf 1135030266232471756) (lf 136351656640566) (lf 15906349229)) (node (lf 136901614297257) (lf 129758144315562) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11208417415) (lf 103916399665309) (lf 7449960551) (lf 11208417415)) (node (lf 47832446984199) (lf 15906480269) (lf 16712016057) (lf 47832446984199)) (node (lf 56628540203047) (lf 14564384919) (lf 1245208) (lf 56628540203047)) (node (lf 132503030849705) (lf 15101305041) (lf 2064508) (lf 132503030849705))) (node (node (lf 774704907479523466) (lf 1679561) (lf 132506990739664) (lf 774704907479523466)) (node (lf 12416393367) (lf 114363102445710) (lf 4722929499901061201980) (lf 12416393367)) (node (lf 12416589993) (lf 136904298930389) (lf 128653330300956) (lf 12416589993)) (node (lf 133603213598867) (lf 15638257831) (lf 136354475212896) (lf 133603213598867))) (node (node (lf 113810124955787) (lf 963883583378350214) (lf 2007157) (lf 113810124955787)) (node (lf 837755303000948874) (lf 132506252353737) (lf 1007727) (lf 837755303000948874)) (node (lf 129205167022219) (lf 6510321741) (lf 1425454) (lf 129205167022219)) (node (lf 101717107957927) (lf 1117020816129196200) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 12013756563) (lf 7181295691) (lf 1990887) (lf 12013756563)) (node (lf 10671595665) (lf 14564368595) (lf 3350935) (lf 10671595665)) (node (lf 34637770711055) (lf 1135028616360984732) (lf 117660227125306) (lf 34637770711055)) (node (lf 833265998702641304) (lf 13429734148749316948012) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 900812294115631238) (lf 139100906021021) (lf 7449927727) (lf 900812294115631238)) (node (lf 87421443301511) (lf 61028331806795) (lf 8389615731) (lf 87421443301511)) (node (lf 127005338443943) (lf 1777753) (lf 126454038577176) (lf 127005338443943)) (node (lf 797232803100295312) (lf 63229100089443) (lf 128656685744206) (lf 797232803100295312))) (node (node (lf 1171471) (lf 1630279) (lf 1085497268139327664) (lf 1171471)) (node (lf 1269787) (lf 53331750412305) (lf 139104664395965) (lf 1269787)) (node (lf 15637881001) (lf 123709622395033) (lf 100066161770526) (lf 15637881001)) (node (lf 12685058227) (lf 15503777959) (lf 133056342933606) (lf 12685058227))) (node (node (lf 113811198697607) (lf 5973352521) (lf 139104664576181) (lf 113811198697607)) (node (lf 14832607389) (lf 8855378520966094717072) (lf 909375) (lf 14832607389)) (node (lf 1053944578930204810) (lf 8389369885) (lf 102266795671606) (lf 1053944578930204810)) (node (lf 12282388631) (lf 4501501009324950700074) (lf 12282388631) (lf 12282388631))) (node (node (lf 99516339626131) (lf 129206509461643) (lf 1892535) (lf 99516339626131)) (node (lf 15100797073) (lf 16443449557) (lf 3342667) (lf 15100797073)) (node (lf 97318524510375) (lf 778327) (lf 131953878499386) (lf 97318524510375)) (node (lf 4501284809600976371738) (lf 132507057873069) (lf 4501284809600976371738) (lf 4501284809600976371738))))) (node (node (node (node (lf 1204363) (lf 103366643826858) (lf 1080994218401956012) (lf 1204363)) (node (lf 1237015) (lf 7315529805) (lf 576527280542384216) (lf 1237015)) (node (lf 123155906789520) (lf 1761367) (lf 83572547584016) (lf 123155906789520)) (node (lf 96768768655502) (lf 6375989279) (lf 1753174) (lf 96768768655502))) (node (node (lf 13624254603) (lf 4228341815) (lf 4722875450107926216752) (lf 13624254603)) (node (lf 118208171532435) (lf 114912858300615) (lf 1007731) (lf 118208171532435)) (node (lf 1035923583082487942) (lf 123709622509781) (lf 86871887822876) (lf 1035923583082487942)) (node (lf 63225878470707) (lf 1892455) (lf 126458199326806) (lf 63225878470707))) (node (node (lf 96216999387275) (lf 127007486189767) (lf 549502933931802674) (lf 96216999387275)) (node (lf 87421711769747) (lf 123709085573321) (lf 139104060407996) (lf 87421711769747)) (node (lf 102816082665643) (lf 5570650139) (lf 123155906297886) (lf 102816082665643)) (node (lf 16443220149) (lf 132506789404873) (lf 136355146301546) (lf 16443220149))) (node (node (lf 14027202705) (lf 15638077641) (lf 1135043461982863540) (lf 14027202705)) (node (lf 423372451913875470) (lf 7718232147) (lf 8658067553) (lf 423372451913875470)) (node (lf 12685025453) (lf 139103322218653) (lf 126456051843126) (lf 12685025453)) (node (lf 101717107974297) (lf 129758144512202) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 7584211047) (lf 10134610055)) (node (lf 47830836371475) (lf 14832771277) (lf 16712114409) (lf 47830836371475)) (node (lf 1482925) (lf 423386749323493398) (lf 86871619387416) (lf 1482925)) (node (lf 97318524526737) (lf 576514084926357584) (lf 1966192) (lf 97318524526737))) (node (node (lf 11476885643) (lf 4228309023) (lf 132507057856689) (lf 11476885643)) (node (lf 118209782145159) (lf 114363102478534) (lf 1007675) (lf 118209782145159)) (node (lf 12416524455) (lf 136904298930391) (lf 117658213859356) (lf 12416524455)) (node (lf 133603213615283) (lf 495452590436827174) (lf 128657893703776) (lf 133603213615283))) (node (node (lf 113810124972175) (lf 118211393151111) (lf 134706483716275) (lf 113810124972175)) (node (lf 102815008776339) (lf 132505178595473) (lf 1056879) (lf 102815008776339)) (node (lf 102816082649227) (lf 549489737577611290) (lf 133051511095326) (lf 102816082649227)) (node (lf 279253966913945622) (lf 132506789159081) (lf 138554706460786) (lf 279253966913945622))) (node (node (lf 10403111059) (lf 8560262142083443769480) (lf 2040039) (lf 10403111059)) (node (lf 10671546511) (lf 133055269994707) (lf 3162371) (lf 10671546511)) (node (lf 15906218125) (lf 1008927826794610844) (lf 138550679928886) (lf 15906218125)) (node (lf 136901614297241) (lf 129207784521898) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355901063) (lf 139100906021045) (lf 7449960527) (lf 13355901063)) (node (lf 87421443301523) (lf 8707854109071898132620) (lf 136905641238745) (lf 87421443301523)) (node (lf 56628540137479) (lf 14430134471) (lf 113259898847256) (lf 56628540137479)) (node (lf 132503030849681) (lf 15101272273) (lf 117661569302606) (lf 132503030849681))) (node (node (lf 918820095555379338) (lf 1745097) (lf 132506990739632) (lf 918820095555379338)) (node (lf 12416393353) (lf 113813011087502) (lf 4722929499900524331068) (lf 12416393353)) (node (lf 11879653513) (lf 123709622493337) (lf 131951865233436) (lf 11879653513)) (node (lf 1089971177462849682) (lf 128108608413863) (lf 138553498501216) (lf 1089971177462849682))) (node (node (lf 113811198697611) (lf 1035941177416278150) (lf 68727597867123) (lf 113811198697611)) (node (lf 1286173) (lf 132505178546321) (lf 1007711) (lf 1286173)) (node (lf 837765199746654346) (lf 8389402717) (lf 126455514972206) (lf 837765199746654346)) (node (lf 12416639155) (lf 1117024664621220008) (lf 12416639155) (lf 12416639155))) (node (node (lf 14161240211) (lf 7181262859) (lf 1990871) (lf 14161240211)) (node (lf 15100797085) (lf 14832804051) (lf 3178821) (lf 15100797085)) (node (lf 4058562945784431853606) (lf 794719) (lf 123157785346106) (lf 4058562945784431853606)) (node (lf 1116994424628740264) (lf 13429788193594314162220) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 900812294652559497) (lf 139100905971869) (lf 7449731119) (lf 900812294652559497)) (node (lf 100615985504407) (lf 4058707078566841499718) (lf 8389615723) (lf 100615985504407)) (node (lf 100617059360903) (lf 66526963769431) (lf 128653061865496) (lf 100617059360903)) (node (lf 1080961229026328720) (lf 133606435250403) (lf 131955220676686) (lf 1080961229026328720))) (node (node (lf 25840603766799) (lf 56630151028807) (lf 1990771) (lf 25840603766799)) (node (lf 32437673631771) (lf 62127843434513) (lf 139104127525053) (lf 32437673631771)) (node (lf 1400875) (lf 136904298930329) (lf 102265185058846) (lf 1400875)) (node (lf 16443154611) (lf 1044962122311188646) (lf 136354877866086) (lf 16443154611))) (node (node (lf 113811198828687) (lf 14027399367) (lf 139104933028053) (lf 113811198828687)) (node (lf 8117414155484147122316) (lf 8855446076609772716176) (lf 778303) (lf 8117414155484147122316)) (node (lf 1053944579064422538) (lf 68725987057693) (lf 1490998) (lf 1053944579064422538)) (node (lf 12282290327) (lf 4501501009324950503466) (lf 12282290327) (lf 12282290327))) (node (node (lf 99516339658901) (lf 128656686547147) (lf 1761463) (lf 99516339658901)) (node (lf 15100780697) (lf 14564368533) (lf 3318163) (lf 15100780697)) (node (lf 97318524510351) (lf 778319) (lf 133053390143546) (lf 97318524510351)) (node (lf 103916399648923) (lf 139104127639757) (lf 103916399648923) (lf 103916399648923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174e284818d0aa9 0x175620784110b35 0xaca2ebc2650475 0x10aa2ecc2b704be) (w 0x104c2ab45db8ba6 0x10742ac45578b76 0x3922abc557081e 0xccc11d4559818a)) (q (w 0x177620784e08667 0x177e15a82890bad 0x6222f0c23d0615 0x4540bb45e382a2) (w 0x179615c839082ef 0x15661bc80930ab1 0xe422f3c0cf0411 0x8a42aa45e98582))) (q (q (w 0x157c11785408bd7 0x103420a85ba8bdb 0x17c606280e68bdf 0x176a2efc5df056d) (w 0x3cc29745db8786 0xc7c192851906b2 0x22297c391071e 0x2b407845f3836a)) (q (w 0x17de1e183ac8beb 0x17e60c2802d07d9 0x17ee0b181650985 0x15c22fec3f90869) (w 0x222ffc595043a 0x160a2adc55b00a6 0x93415746018942 0xd941b0823a8c07)))) (q (q (q (w 0xcae19583328c0b 0xada199c1210305 0xb0c11d46078632 0x1502305c5850c13) (w 0xc7c2b6460d8456 0x612307c5650ac6 0x127425a461180be 0x18560ef81888c27)) (q (w 0x60a30bc0550011 0x14c078461982a2 0x161230ec0d10c37 0x8b42aa46178c2e) (w 0x16142af805f0c3f 0x188e06780088c43 0x5441f6462581a2 0x18a602f80f08c4f))) (q (q (w 0x164a315c39f07d1 0x91415a462d89c6 0x13a42c9462f8c0a 0x162427585928c63) (w 0x12ac257857a8c67 0x1534206854a8c6b 0x18e609081888c6f 0x164231dc2e70b79)) (q (w 0x8c42aa463d85ce 0xdf42c342318a82 0x165c20d85a68c7f 0x190606085308b2f) (w 0x190e02b814f0309 0x10e421b826707a9 0x105420785c28c8b 0x994134843a8c8f))))) (q (q (q (q (w 0x14c41ae85b68c93 0x58c0b683ec8c97 0x193e148840a8c9b 0x7ea328c2510569) (w 0xa241414653834e 0x195e15a8655856e 0x7da32cc3f307b9 0x35232dc10b021e)) (q (w 0x93c00d465d800a 0x19861bb85888cbf 0x22331c3250915 0x822332c0ab014e) (w 0x5ea333c1bb0382 0x19a626f84db0286 0x824106816302b5 0x15402d86250cd7))) (q (q (w 0x141628284ee8cdb 0x184a336c1b10cd9 0x13bc000466f8426 0x97c12c44ef89e2) (w 0x198e0f2866289e3 0x742338c0170569 0x13c4159467383ca 0x5840ae44f1856e)) (q (w 0xf8233ac189030e 0x4540e84677873a 0x19e60f2848a83a3 0x7f233dc2c90475) (w 0x19f626f84d7034e 0x12d20bdc11502f5 0xc41f744b58426 0xb41f7467f805e)))) (q (q (q (w 0xfe41f446818056 0x1a1600c81868d07 0x197a343c1510309 0x442344c12d026e) (w 0x69c0e6468b842e 0x9ac09b801e8d1b 0x1302347c3130036 0x11b41d1469187f2)) (q (w 0x11f41d1469388de 0x136c0bd469588f2 0x2240e7417b89be 0xc6a34cc1e50d2f) (w 0x130204dc32b0136 0x612195c4c7038e 0x61234dc16502d6 0x61234ec16302ce))) (q (q (w 0x1a86094869f825a 0x62409680150251 0xbc0c446a3830a 0x71c23446a58cea) (w 0xf6a353c4c70982 0xb2415a46a987e2 0x1ab621884068d57 0x131a357c3c70869)) (q (w 0xb2c1cc46b18602 0xf0421d858e8d67 0x1154244418d831a 0x18ba35ac4d1098a) (w 0x16541e186b5072a 0x83c10985930b16 0x161c0fd847108f6 0xdfc1be80c30b0a)))))) (q (q (q (q (q (w 0x18be33084df09ae 0x164c35ac4710b0d 0x7340e981e5011a 0x174c21441cd89be) (w 0x1ade0f2859283a7 0x1ae602d801501e1 0x161235dc3810a81 0x1dc00446bd86fe)) (q (w 0x11fc31f46bf8062 0x10a61f984288d83 0x182e2c282c70c15 0x1222361c2130a59) (w 0x185c30346c58786 0x164a303c299014e 0x11c411e858b0bee 0x44c26d831b077a))) (q (q (w 0xb2c2c786070c7e 0xe042a0863f064e 0xc6a2fbc2990c16 0xc9c2fb80150032) (w 0x17de14c863f0c16 0x1982303c2fb0475 0x17c15945f78bee 0x1b2609586bb0d8f)) (q (w 0x18fc2fb86030d82 0x4400c82b08d97 0x1af42fb86cb0563 0x161402d86168bef) (w 0x185c18b82b68c2f 0xdfc1c085850a82 0x17de2fb863f05da 0x182c30182b10d91)))) (q (q (q (w 0x17dc360863f0b0a 0x1642158c66106fe 0x18942b884770cfa 0xcc33280f1017a) (w 0x157c31f8185027e 0x4b435d82b10d82 0x18fc126812b0252 0x4aa2fbc0190d82)) (q (w 0x17dc35e467d8d42 0x17dc15686bc8bef 0x11ec31f45f78562 0x150402f86bc8d43) (w 0x1b04350812b0702 0xbb4193831a8257 0x16142c482b50c16 0x18fc332837f06ee))) (q (q (w 0x1aec004812b0bee 0x19f623d867c8d43 0x18fa364c10f0345 0xcc09586c10cfa) (w 0x1a1a095c2b10d42 0x3542ed842b0316 0xe042a080f101ee 0x164c2c582830786)) (q (w 0xb342c7847108f6 0x18fc26d84d10596 0x5400880050006 0xac414482b90256) (w 0x442fb82b50cc2 0xad2095c6bd0256 0x12d2158c31b072e 0xd4c302859508ae))))) (q (q (q (q (w 0x91431283990ae2 0xac41278313054e 0x150407880f70a5a 0x13441bf83810b0a) (w 0x11dc2c8866109ae 0x176a158c4710b26 0x197c00f8689030e 0x150407880fb0d7e)) (q (w 0xb2c166858f0702 0x161415a82b9058e 0x198409584db09a2 0x11ec2c584710b26) (w 0x4ae1bf82b1062e 0x10d421c813907a9 0x4ae095863e8563 0xc5e193832d0475))) (q (q (w 0x73225ac33b0475 0x19a42b8866b034a 0x11ec2af858b022a 0x7362c6855508fe) (w 0x17de2ca84570889 0x3b407d81cd0a29 0x161c016803d04f6 0xe042a0805f06fa)) (q (w 0x4fc0bd41cd8256 0x157c23d858b041a 0x5ee1be858708fe 0x5ec2b880c3069d) (w 0x1afc03c80f70a5a 0xe6418d835305c2 0x185c2aa81cd062e 0x161c2a0805f00b6)))) (q (q (q (w 0x9c426b837d0702 0xaa41568299007a 0xc5c18d412b8256 0x73633b858a82f7) (w 0x163a095c12b0cc1 0x4ac35e434f8bb6 0xbb430582ae8257 0xddc2c482b70c2e)) (q (w 0x1614095837d0b0e 0xbb61c0854106fe 0xbb40bd82c3055d 0xddc2c285870b12) (w 0x5ee095837f06fa 0x5e41d6818b0319 0x157c08a84df09b6 0x8f4126847f0b16))) (q (q (w 0x636104857082f3 0x155428481790c7d 0xacc01e86c7009e 0x5ec095837f0b0a) (w 0x794317412b8d76 0x15c42968515034e 0x164c31280f701f6 0x3c42c7855f0b22)) (q (w 0x93c23f847708e2 0x161c2a082ab0596 0xdfc1be83810b0a 0x67a095c12b02f6) (w 0x19820bcc1a10216 0x69c223412b8256 0x67e1e1842682f7 0xd3a0d0c1530311))))))) (q (q (q (q (q (q (w 0x136c26882cd0596 0x5cc23885930cc2 0x79615c847b0b16 0x79415a80ef0d75) (w 0x4ac18c837f0b0a 0xcc15b86bc83cb 0xc6433280530d46 0x155423d847f0256)) (q (w 0x4ae31f86bb03ca 0xada0f2c2c70c11 0xb2c15742ed80be 0xd3e22a848a8633) (w 0x8cc000850509ed 0x135e16a823a89a3 0x83226dc3c30855 0xbf426044f78366))) (q (q (w 0x12de1ae84b68a0b 0xdca304c4e70b29 0x3921b8c3710472 0xe8a1b9c3850116) (w 0x11ec1d143bb8776 0xb9c1a5462f88ee 0xdca330c4af0c7f 0xa4c20440bf817e)) (q (w 0x19de1e2843a8cd3 0x19f6062822b01c9 0x1342344c0c50699 0x8ea171c2e905c6) (w 0x12d2174c33d066e 0xb4426b44b5866a 0x9d4060834c89a3 0x5ac33444d78956)))) (q (q (q (w 0xf82334c43b086a 0x71c10346a184ea 0x10407346bb837e 0xf0c192848c8d7b) (w 0x1a7e34f81888d7f 0x1b0601880290565 0x13f2365c41f09c1 0x413c84f309ea)) (q (w 0x9ec1ff83e684f3 0x109615d842489fb 0x3a2366c087061d 0x24c18746cf8082) (w 0x1b4e1ac838c8da3 0x1b56117809301c9 0xe3236bc3570719 0x90418746d986a6))) (q (q (w 0x20604080ba8db7 0xea227dc4fb0465 0x8bc34b46dd8786 0x1b7e02a80f08d2f) (w 0x1382370c2b9071d 0xe6c1d446e38942 0x1b9e120829e8dcb 0x7ea374c2bb0721)) (q (w 0xaba375c2130186 0x19e2376c2b30026 0xb2c37646798646 0x1bc61ae834c8ddf) (w 0x1bce15786ed04b1 0xd2a37ac32f0731 0x13b421246f7818a 0x1be6120830a884b))))) (q (q (q (q (w 0x1bee14982910731 0x1382213c5d3084d 0x116426046fd8462 0x1c0613d86f28dff) (w 0x8ca381c23b03ca 0x13a4243423389f2 0x12bc34444f98786 0x1c1612083a88d13)) (q (w 0xfa41f380330501 0x116c1b084c08e0f 0x1c2e30284c08e13 0x198a1e2c3c50869) (w 0xe0433e466389d6 0x68602981a08cfb 0x15622f4c4ed0bd1 0xddc2974559845e))) (q (q (w 0x176e20785da8a5f 0x1a3a34cc22f0d31 0xde41874315862a 0x2fe11580be8d1f) (w 0x1af2386c4a10691 0xddc36b46bd870e 0x1c461bb834a8e1f 0x235fc4eb0d7d)) (q (w 0x13fc119400189e6 0x627a80008467 0x1b52279c2910d59 0xe0434444f5870a) (w 0x14be275852e89ff 0x1c3a2edc4e90bb5 0xe14368468989ce 0x19b602f866c8d5b)))) (q (q (q (w 0x1b9a330c37d0cc1 0x10ea368c41504ea 0x10240b5810b07aa 0x1382373c2b10dab) (w 0x9d41a4470f8956 0x1c5614984388e27 0xd0a38bc27506a1 0xb84229471981f6)) (q (w 0x1c7606084f48e37 0x1c3a38fc4030561 0xb4141470f882e 0x1022390c2b5055e) (w 0x1c8e21a843b02d6 0x1c96262816d080d 0x135a25bc213096d 0xac0ad472786ba))) (q (q (w 0x1cae15f82a08e53 0x3a2396c0c106e5 0x59c0ce472f8126 0x10d421c84c70792) (w 0xe7422247318806 0x1cd61cd84448e67 0x1c1239bc0c30695 0x96415a4739882a)) (q (w 0xa0c39dc02d0006 0x138239fc6f30e7b 0x22c1864741894e 0x29400447438646) (w 0x87426247458152 0x1d2600880088e8f 0x140a3a5c4550889 0x1be2119c3f50466)))))) (q (q (q (q (q (w 0x115c27c43f585ce 0x140e1ce83da89f3 0x19ba37cc01d0175 0xb9c222466f86ba) (w 0x1d3e04580e88e9b 0x117c392c7250981 0x3041ae834a8ea3 0x1d560e384c68ea7)) (q (w 0xf9a3abc4a70691 0x59c08847598516 0x140e13a85028eb7 0x1d761b4836b0475) (w 0x59c263475f898e 0x141617d85048ec3 0x115c25947638d4e 0x98c12f84348ecb))) (q (q (w 0x10e413384368ecf 0x1dae1fc87668ed3 0x6da3b6c44b0985 0x834105876f837a) (w 0x99413485fc8ee3 0x1dd6066820a8ee7 0xe8a3bbc4030d4d 0xfe42fe8707078e)) (q (w 0x1dee0f1848c8ef3 0xa823bec21b0221 0x100c260477f84ea 0x1e0e1fd83e68f03) (w 0xcc619883290475 0xce61a083390475 0xd0617d828f0bad 0x131a2ebc3fb0869)))) (q (q (q (w 0x13123c2c4010436 0x6da3c3c461042e 0x1e26103820b00ea 0x6723c5c1c708d5) (w 0x13442fe478d82c2 0x175e26885d68f1f 0xc2a3c8c4050985 0x984379479385ce)) (q (w 0xd042604795855e 0x1d463a8823a8f2f 0x96400b800d0175 0x1e0e13d8782801b) (w 0xdba309c4570c25 0xa2c3034799846e 0x1e6e13182ae8c0f 0x19ea3cec28d0869))) (q (q (w 0x8d4380467b858a 0x1416282823a8e03 0x19f23cfc3f90ee6 0xa3436a47a18126) (w 0x1e763ce87228dab 0x83236ac6d50561 0x69422447a3836a 0x121e22b84868f4b)) (q (w 0x1dda3d3c0c700f5 0x8e420347778472 0x1eae12482b48f53 0x8223d6c2e70619) (w 0x22c3d647af8be6 0x1ece23787028f63 0x8d413087730e41 0x1ed61ac834c8ee7))))) (q (q (q (q (w 0x1302330c0c30cc1 0xb9c3ab47b78922 0x8ec14984348eaf 0x10d424b84c08f73) (w 0xb0c25a47bb8806 0x1efe0b584c28f7b 0x184a1d5c39b0755 0x134c1c647c189a6)) (q (w 0x1f1625585688f87 0x1f1e2b484170ac1 0x82a3e4c15307d9 0x54410647cb829e) (w 0x10a620684288f9b 0xde619083790721 0x8323e7c1550419 0x1c423e8c20b037a))) (q (q (w 0x124c21a47d386b2 0x1f5e1da81828fab 0x82a3ecc1970309 0x10cc0c347db82a2) (w 0xbd417843b5876a 0x1a7c094818885eb 0x1f7e0de84c48fbb 0x6223f0c3bd0311)) (q (w 0x10fc1dd47e38032 0xcd42eb84b48fcb 0x1fa60cb81868fcf 0x12023f5c05f0569) (w 0x1faa3f6c3a108a6 0xa3414046558caa 0x8223f7c3ef07d2 0xef409447f1836a)))) (q (q (q (w 0x1fce0998128877b 0x81a3fac11d0305 0x10e23fbc20b00ea 0x9d41a647f982ce) (w 0x39e1c080e68ff7 0x1aa43b147fd8182 0x50e0a183dc8fff 0xaba01ac1690069)) (q (w 0x6fc0db41698592 0x42c0c8864487bb 0x1d2e3a584c09003 0x59c401c1bd0449) (w 0x201e0388008900b 0x1f72404c14f0ee1 0xad4159824d0066 0xf8613883e09017))) (q (q (w 0x1e2a406c1150759 0x1c05844bd897a 0x92435540b18006 0x1c8c13182b48d57) (w 0xb2412c47238592 0x19ce04686728f17 0x1812328c05b0ca1 0x98c12c480f848e)) (q (w 0x204e13082589023 0xfba40ac3cb0869 0xa8a40bc3e9051a 0x94c00d48198482) (w 0x187e30f855e9037 0xc32374c4ed0dd1 0xff41f4481d8126 0xe6406d8374903f)))))))) (q (q (q (q (q (q (q (w 0x5d422184e09043 0xa8c18583a9075a 0x13643da41758482 0x1fdc004444389be) (w 0x6140c180110052 0xa43a447b58416 0x1c423a4c1850306 0x9d4221482385ce)) (q (w 0x209e068820a904b 0xbca223c2e7088d 0xafc21442f385ee 0x130c18084688853) (w 0x81a415c4c71053 0x7640c1482d83ae 0x20c60a38110905f 0x20b2362c4d30d89))) (q (q (w 0x8c40f381eb1062 0x20ce2f6860d0ae2 0x20ba214c4d30851 0x20c4088883302ce) (w 0x17b40f381eb0ae2 0x22417c60d0462 0x19142c7483380b2 0x11e42c884570d8a)) (q (w 0x5b40b385930b16 0x7040f181eb0222 0x10ec14884088d8b 0x3cc1124835886e) (w 0x12c441786c50cb6 0x16434e465b8382 0x1b1409481828d8b 0x187c088816302ce)))) (q (q (q (w 0x70432d81ef03e6 0x10a42c7465b905e 0x63c0c886210a12 0x20c40c181890316) (w 0x89c2b8861f0222 0xf0c212418f8abe 0x163a1f9c4dd07e6 0x3ec2c483f3106a)) (q (w 0x12c441781870c42 0x4d4085861f07b2 0x162c0f98593027a 0x1c4438d859087e7) (w 0x197c2c3831f0f26 0x6c11e88250b0a 0xd7407d80b70b12 0x136405e80c90a5a))) (q (q (w 0x70c1ec83a109be 0x6ec0f88593013a 0x15c441783f3031e 0x274078855f044e) (w 0x20bc0c4814f0012 0x187c2af82270ae2 0x10960298832816f 0x2de417861f016e)) (q (w 0x2da214c39d0d41 0xfcc0c781bb0bce 0x20bc2af82270ae2 0x13643a640b78cb6) (w 0x161c2c88457073a 0x3c20c7c47f08f2 0x63c2c943f3884a 0x2de2c580b703de))))) (q (q (q (q (w 0x16120c7c8250b11 0x14b42c48655104a 0x3c407980fb017a 0x27402c800307b2) (w 0x4a432dc0190bcf 0x2dc097882f0c3e 0x161a05bc0b703b2 0x7040c6465f863e)) (q (w 0x157c0fb82270376 0x8340b18208831b 0x4442aa82290ae2 0x6340f381d50242) (w 0x7540fb46c5825e 0x15c20eac12f0376 0x4942aa86250452 0x18942b841258242))) (q (q (w 0x187c2af8123044e 0xaf41c74125824a 0x3c41af86210e37 0x2d429685090b12) (w 0x134c07980f901f6 0x20bc05b812509be 0x1dfe15e877e8e9b 0x1b12419c4df09ba)) (q (w 0x20bc092874d03de 0x11f431046c5816e 0x20de2f585708e9b 0x194436086250cea) (w 0x16143a680f10dc2 0xd7c1ec84df09a6 0x14242c4835f0e36 0x3e407d80b50a5a)))) (q (q (q (w 0x20bc26f84d301e6 0x161a05ac6c5016e 0x5b410340b785ce 0x53434a81d707d2) (w 0x79c08880b50b1a 0x8a42b8861f03d6 0xd7438d41d78aaa 0x3cc07d852d0b12)) (q (w 0x17c2c284df09a6 0x75c417804d0a12 0x162c12085868d8b 0x1a7410585708dc3) (w 0x157c08882270292 0x1d360f781f103e6 0x1b1641786c501e1 0x44411381e70abd))) (q (q (w 0x52409a88398ae2 0x20ee0c4818702a2 0x163c1f483c30755 0x4441d5c19102d6) (w 0x2d42c684dd03ce 0x4942c5812f0226 0x75c0be882f0d8a 0x7041038570824b)) (q (w 0x4942af81f7044e 0x164c09781d702fa 0x52441c412583aa 0x1bc4296483982a2) (w 0x15c41f680c904e2 0x157c088822702d6 0x136409281ef03e2 0x20bc36280bd09be)))))) (q (q (q (q (q (w 0x20ec0978839030a 0x3b40eb80b50b1a 0x632092c82f0d8a 0x4bc31281d78e9a) (w 0x1094113883b0ae2 0x27404b861f0abe 0x2d42c68125013e 0x4bc0eb40b5905e)) (q (w 0x11640db41259076 0x86c0b582070986 0x81a0ebc1f10222 0x7540fb86c58382) (w 0x15c409280cf03ae 0x1654417855f044e 0x4bc41c8185016a 0xeac2c541259076))) (q (q (w 0x7bc09081110b26 0x20e40c2812503ce 0x137441d8113025e 0x137c26e872a824b) (w 0x20020eac2710b0a 0x7542c781910666 0x44441c840107da 0x16540f381ef03d6)) (q (w 0x142402f803d016a 0x7564178125009a 0x75e09a812f0305 0x1fdc0e0821b0222) (w 0x157c113857102a2 0x20bc092842503aa 0x1e12092c0b50b2a 0x6cc10d84011052)))) (q (q (q (w 0x4440a6821b040e 0x79c0f781eb0ae2 0x4942aa861f0452 0x11a2092c0b50b2a) (w 0x131c261830108f2 0x2d42ca821b03de 0x7560f381eb0222 0x86c0ea81651059)) (q (w 0x7ac08880b50b2a 0x1a941f941d583ce 0x9d415241e7884a 0x162c12084df09ba) (w 0x161423f847d0b0e 0x1c33a803d00be 0x27c092858d03ce 0x15c41148555105e))) (q (q (w 0x137415241d583aa 0x7640ea41e789be 0x76626c882283ab 0x7ae01e88330c41) (w 0x179c2c2824f0b0d 0x2f4312882503b2 0x16340dd81c10412 0x89c2b8861f024a)) (q (w 0x16241ac81d50abe 0x20bc079852d01f6 0x61c09a883083df 0x86c3c442298312) (w 0x4bc08888310667 0x16240f581ef0452 0x20bc07c80fb0a12 0x15c430f81250b1a))))) (q (q (q (q (w 0x16540ea855f044e 0x14220f5c591016a 0xf402686210efe 0x162430f84df09ba) (w 0x1efc0c241ef81f6 0x7dc418821b08b2 0x8a6114812f0222 0x1b1a17bc2f705e1)) (q (w 0x161414984f30506 0x162441284c50986 0x14b432d818701f6 0x53c05e86250192) (w 0x7c40e08207031a 0x43408781bb0386 0x20bc0f581ef0452 0x15c430f81250b1a))) (q (q (w 0x16540ea855f044e 0x1ac423440b5816a 0x6240a48674824b 0x7562028800831b) (w 0x5240f5c40107d1 0x8a602c80f083df 0xeae0a3869d0415 0x119a1f9c1bb0d89)) (q (w 0xd6429d4125824a 0x47c0c4446786ae 0x196e31285768bcf 0x1f4a352c35903b1) (w 0x13641a546b189b2 0x134421d46c589be 0x1cae113855e8de3 0xfe421b474d8ae2)))) (q (q (q (w 0x16409781288eff 0x1b4a097c1850306 0x1c423dfc4df09a6 0x1b4c296482586ae) (w 0x20b6233838c9053 0x1f0a22cc4590985 0xa4c20347c389be 0x1fbe0a887ee880f)) (q (w 0xdd23f6c4750fd9 0x192a1bac235046e 0x11d41d0446788ce 0x1dc3fb845302a2) (w 0x101c262464b8fe2 0x1fc60e184078986 0x20be0c181511069 0xbde229847705ed))) (q (q (w 0x44241cc123030d 0xdba41dc1950322 0xc043ae828f0c0a 0x20fe0a4881e907b) (w 0x154a215c4130855 0x1d5434848418942 0x20f4263475587f2 0x12bc39b483d8986)) (q (w 0x118410b84c28e6f 0x211626883989087 0x1302423c3f90985 0xb5c11d484988c2) (w 0x182630485889097 0x157c426c47f0b0d 0x15b41918510909f 0x213c191859290a3))))))) (q (q (q (q (q (q (w 0x157a427c515044e 0x89c427885388e6 0x17c02682dc844f 0xf5e13383d685bb) (w 0x213e18f83230a35 0x213c29183210b69 0x169419285188a47 0x215e40c858490ab)) (q (w 0x16aa42cc2ed0b09 0x1cda291c52310aa 0xac0c145ab86b2 0x11fc32f859290ab) (w 0x1d342c4885b88e6 0x183411380fb03f2 0x202e02b880a844f 0x61a2fcc1530bf1))) (q (q (w 0x4cc0c3485590aa 0x8d439141338272 0x8d414185d88e47 0x1a3e120868e90bb) (w 0x3c21d7c4dd075d 0x53c403485f8c4a 0x8ea430c2090416 0x5ac279486388c6)) (q (w 0x12f618084bc89e7 0x17b2179c07705e5 0x641de46218c42 0x20561648814877b) (w 0x2072309c4e30c25 0xdf43d6481d870a 0x219e212861e90cb 0x1b4226bc37f09ad)))) (q (q (q (w 0xe043a946d186fe 0x1bae25086ea8ea7 0x17c2393c37f0e4d 0xdfc1fa45f18702) (w 0x1dce132877287eb 0x50a397c3850e5d 0x128c25b4143895a 0x202e001880a896f)) (q (w 0x1d0a271c4e309c1 0xdf41a84743870a 0x21ae1be834890d3 0x1ec2436c377071d) (w 0xe143a743818702 0xc2e1c1830a870b 0x5d23a7c4eb0721 0xe1c2704175883e))) (q (q (w 0x1ec61bb838c870f 0x1d4a433c8670bd9 0x8ac2f847538942 0x17c61be87928457) (w 0x192a117c22f0e5d 0x10640a1464b836a 0xdee1bd86e88287 0x138a374c0071011)) (q (w 0xdfc38744e3893a 0x1cbe11a87788e1f 0x1d5a32ac05f0ca9 0xe0c0ba437d86fa) (w 0xee422883a282eb 0x1d5e01882828707 0x1b723bcc1970de1 0x30c41146dd881e))))) (q (q (q (q (w 0xc32e479389b2 0x641db87f29013 0x21c613883da90df 0x14362d182bd0a19) (w 0xcc439c16502b9 0x1b1c0c2887587c6 0x2154439487780be 0x8d420448558306)) (q (w 0x21e61fa858690e7 0x89c23c847f0b22 0x21dc2c2887b8e56 0x2154090858b0c1a) (w 0x20dc39582b90872 0x84c309485583f2 0x11e4243859090ef 0x1654395822709a6))) (q (q (w 0x215415c843907f2 0x10ea243c5930782 0x11cc24348558572 0x1e9a243c72b10aa) (w 0x19bc296407d80fa 0xfe42ca845700fa 0x4640ed86450222 0x11f430680a509a6)) (q (w 0x7e441b8695107e 0x11cc2c984790b22 0x17c42b407d8e56 0x1f40c387a7807a) (w 0x183424384df09ba 0x11f42c581f9106e 0x1f6395847f0b0e 0x1f403b87a701e1)))) (q (q (q (w 0x11f423f858b0b0e 0x20dc24384df09ba 0x1cac30680a503f2 0x17c1fa858480fb) (w 0x5740b28644890f 0x121c0c381850232 0x11fc2c585910b0e 0x89c23e847908e6)) (q (w 0x183400381f9106e 0x183203ec07d0e56 0x137c12086cd01e2 0x161c090858b044e) (w 0x47c004802f0bea 0x10943958185030e 0x18340fc883700fa 0x1b1c3c582ec82cb))) (q (q (w 0x121c0b28584890f 0x2401780330bea 0x61c0c28121023e 0x183441b807d084a) (w 0xc3a03ec72b03f2 0x11f4093416589be 0x21cc1ea4127821a 0x1e2e40c85868d9b)) (q (w 0x19543d3c85d04b1 0x215608881491033 0x1caa42bc03309e1 0xd643c9487388e6) (w 0x21f61fa85908f27 0x61408f802f0011 0x21fe03a8425030e 0x1154231866f0b29)))))) (q (q (q (q (q (w 0x182c1cb8395060a 0x9c4434466f89a6 0x19bc441c2b31103 0x1ac42c484d90b0a) (w 0x1cac23c859105ce 0x18340c088550cdf 0x47c08c847d0b0e 0x16140fc88370e56)) (q (w 0x1ac06380770a5a 0x17c0c2802f0012 0x89c08f83f50b0a 0x20dc23f8587017a) (w 0x11e42c8860d03f2 0x2156395847d0b16 0xf0c42a877b03c1 0x89c269847d0b16))) (q (q (w 0x1f42c7887f0b26 0x18340fc883710e6 0xbc3a4477b8e56 0x1dec05480a50012) (w 0x7e441b860d0e56 0x8f41208858805f 0x484019858b02ca 0x10940048187030a)) (q (w 0x2a405680a50b0e 0x18343958227010e 0x3c43bdc1f9106e 0x1caa42ac60d005e) (w 0x11fc3c5485988fa 0x1cac26f84dd0b16 0x20dc3148585057e 0x142442c860d03f2)))) (q (q (q (w 0x1dec42a803d009a 0x18342c78837005e 0x1b6a017c07d03f2 0xcc0ab407d89be) (w 0x14b236dc3e907ce 0x164430680f50f26 0x1cac23f858708f2 0x161a160c2c10a12)) (q (w 0x18a42fa808702ca 0x16143f586c1047a 0x162407e8509057e 0xb0415c872b044e) (w 0x21a23bdc5eb00a6 0x1e4e26c878b85ce 0x43409a81b903c1 0x2a40c680fd0346))) (q (q (w 0x21562128009023e 0x18a413880bd0f25 0x142415f85850d8e 0x161c42a80a501fa) (w 0x11fc3bd85890b22 0xbc39581f908f2 0xb0415c84210bd6 0x15c00442c18c1a)) (q (w 0xfa440b840a8ef7 0x136e26d85928817 0x62c26e84d30b16 0x11cc23e82c1005e) (w 0x2a40f042c18e56 0x9f42784793823e 0x89c0b248558006 0x1cac2fa85870482))))) (q (q (q (q (w 0x3c20b2c8590b16 0x121c2c28165010e 0x2164160858f0bd6 0x18520b2c72b0bea) (w 0x59407887450066 0x14b20b2c5eb0e56 0x242c480c70886 0x1fac13880310596)) (q (w 0xb042c785eb05da 0x121a439c165017a 0x216439582a708fe 0x21cc2f582c10b1e) (w 0x11fc337858690e7 0x1dc03580c70a5a 0x161443986c10012 0x6540c881110e56))) (q (q (w 0xbc2f582c10b1e 0x16520b2c165017a 0x89c2f8466f8eaa 0x21ce23c8590844f) (w 0x89e2c38241044e 0x59442c887b0b15 0x21ee11b825682cb 0x17c23f82270b09)) (q (w 0x21642c5872b02ca 0x7e432e41658bd6 0x17ac02c800301e2 0x89e39581650152) (w 0x16240ec83570b29 0x2f406d80f70eaa 0x3c42c88587044e 0x2a433a847908fe)))) (q (q (q (w 0x5940018059023e 0x163c0c881950222 0x17ac017872b03f2 0x34a017c60d0582) (w 0x5240c1416580de 0xee14a803a83b3 0xf9a030c02900c1 0x822113c4390552)) (q (w 0xc7c3e1429580de 0x17ae1ae86128583 0x1e42306c405098d 0x1f232ec405024a) (w 0xdc0b8407d8646 0x1cae00280d2806f 0xada3e1c1ab0221 0x34a342c05d0d0a))) (q (q (w 0x21663fb820b0062 0xc42428c8510ac5 0x99c3cd44df89be 0xe5c3ca43d387a6) (w 0x21fe0a887b48f37 0x83410582190f85 0x8540d58204910b 0x22261918864910f)) (q (w 0x11a23f8c10f0fe1 0x11a6203882b0f52 0x1df23d4c0cd110d 0x6ac1124887842e) (w 0x11a40b5882a8357 0x102c0b583e888d3 0x1b3636688349117 0xae01580330565))))))))) (q (q (q (q (q (q (q (q (w 0x12f625e83930935 0x8aa446c2170411 0x51c3fb488f8082 0x107420c85b89123) (w 0x1ce61ce87389127 0x194a0a1c39d0285 0x9d427f46538952 0x8b408a868c912b)) (q (w 0x2341908864845b 0xde0af80368d1b 0x57e25484a50af5 0x146604980890a31) (w 0x158a44bc0c10a55 0x144628c85110116 0x10ea28cc03f0ff9 0xbc0fd4563859e))) (q (q (w 0x7ae0a681ea83f7 0x226630484610c65 0x5ea232c2fd08c9 0x174c2c7417b85ce) (w 0x7c40f981109137 0x227e01e822a913b 0x22450c1ad0411 0x32c10448a38196)) (q (w 0x17408f8186914b 0x22a601784e0914f 0xfec455c27b07d9 0x22be13a83da915b) (w 0x1dfa458c0bd0c51 0x443f948b38792 0x22d625488a88fe7 0x194a45bc4150b4d)))) (q (q (q (w 0x117c33d4653805e 0x22ee22d84c49173 0x151245ec3f90871 0x1dc17b45458a22) (w 0xb2c21d42f788a6 0x5840b583ec917f 0x212e169884a9183 0x230e0e181c10985)) (q (w 0x10ea462c2d70d5d 0x1d7a16bc3c705ae 0xf3c11d475f918a 0x23260168280918f) (w 0xe62438c8710f29 0x191c2dc48cb8552 0x1a242ca45ef8bde 0x85410c81108c8f))) (q (q (w 0x1dd60a78774919b 0x158a467c08710c9 0x58c11245638792 0x61a468c209041a) (w 0x115c22348d380ba 0x20e602e883891ab 0x171246bc0570d3d 0x62224fc49f093a)) (q (w 0x10342cf48d980ba 0x10742cd48db882e 0x237246fc41f11bb 0x10ea365c4e10d96) (w 0x237616783cd0336 0x143a35bc6b70a29 0x143e1838511011a 0x17121ffc3ff1155))))) (q (q (q (q (w 0x1382455c4a70956 0x100c26348e19126 0x14e2471c75d0476 0xd643d848e58e3a) (w 0x23a611e85f091cf 0x1672475c4ab0b5d 0x86c30648ed8956 0x1614021850891df)) (q (w 0x23ce3fe852c91e3 0x34a47ac3570aa5 0x30429b48f78052 0x13be277850091f3) (w 0x1832280c7a10a81 0x334451460d8442 0x23f618f868891f7 0x2232395c0030e55))) (q (q (w 0x158a47fc1110f86 0x6c4452419b8336 0x128425585c88ac7 0x24061738448914b) (w 0xfe42a64903834e 0x10dc0b68834920b 0x24262ff852c920f 0x112241bc83709c1)) (q (w 0xd64296490b899a 0x243e20183c4921b 0x442488c4a90ae1 0x245609c891382c2) (w 0x1ab2252c4a50b91 0x171a356c31f0482 0x12ac2dc49178956 0x157425685689233)))) (q (q (q (w 0x18062578600895b 0x173a48dc4af0a7d 0x15fa251c4a90946 0x128e2518583093a) (w 0x15fa48ec4f50a8d 0x157248fc4a7095e 0xc942d04921895e 0x12ac3fd45178a2e)) (q (w 0x142c19285068ff7 0xe341c78517057a 0x149419285d08a0f 0xe341ab850c8a2f) (w 0xd5c28b450d8722 0x184a283c50d0a0e 0xfe436d451788ce 0x248e34088548db7))) (q (q (w 0x173a492c47d0aad 0x11aa24fc49f094a 0x5541f7446b8602 0x93612685de894b) (w 0x20d2493c1bf0371 0x21641f748358792 0x144c19085749253 0x184e1af86129257)) (q (w 0xea3abc28b0ead 0x5cc44d403b82de 0x143e0e5850e82df 0x1baa0fec02f03f9) (w 0x7043f846eb805e 0x16ae1bb85aa8fe3 0x67a14ac0710529 0x43c32e44e989d2)))))) (q (q (q (q (q (w 0x5ee253817a8cbb 0x122a44dc4a71205 0xddc3d6448b89d6 0x13a620784e886ef) (w 0xac21bfc37f0ff5 0xc041b78235051e 0x10f23d6c4c70986 0x84c2f5443d8782)) (q (w 0x6f409381e08427 0x16cc28b85b6824f 0x247c27045b38b6a 0x102e0b6840a8ff7) (w 0x22481c1190c31 0xc7c2bb491f8362 0x106c2cf45758aea 0x21922cfc5d50b76))) (q (q (w 0x10542de45bb863e 0x10542e045bd8b8a 0x22dc2d445c58b92 0x175636686448b93) (w 0x1b362d6841b0b31 0x15e242ac05710a9 0x14d22bdc57b082a 0xaca29ac533082a)) (q (w 0x24b61f688b782fe 0x166a497c8e10aa9 0x103c2d64931882e 0x15d42c045b18b62) (w 0x1afe0f186be8aeb 0x163c2f4c5e90a11 0x165427c85909267 0x81227cc58b0b1e)))) (q (q (q (w 0x33441649358432 0xacc0b5864e926f 0x9f402b818507da 0x216c27c43ed82a6) (w 0xc7c42644f988f2 0x2b41bb85868c9f 0xaec0ba4939810e 0x24e4078804f0b0a)) (q (w 0x8c4499858b0786 0x164423f85870aaa 0x11e442d82310c4a 0x82c10d88fe82eb) (w 0x161c04383768577 0xc415d493388fe 0x161402b88d709e2 0x1504045868f1273))) (q (q (w 0x161c2c5814f0c3a 0x46435f81e09277 0x83444688308d7f 0x24f6352852c9063) (w 0x24fe41880bd0196 0x24ec00481b10d7e 0x145423f85871266 0x53c49c46bf8b16)) (q (w 0x2642c380090d1e 0x28e2c580870146 0x46415d80cd1051 0x11c2f4468f829e) (w 0x17a60a7868f0312 0x7842c38119127d 0x17a400481b108fe 0x22051c0b50146))))) (q (q (q (q (w 0x158e10e87750ac6 0x164442d80a30d7d 0x15c427c817508f2 0x1632051c58f005e) (w 0x17742c541758956 0x13e623c8591094e 0x52e15d814b11fd 0x822051c0a309f1)) (q (w 0x6c410642bb923e 0x220427844f982a2 0x1a3e23c88aa8bd3 0x161235fc4af0ae1) (w 0x163a38bc58d0e2e 0x227c2f440a38146 0x28e0518592913f 0x95a2fac0530be9))) (q (q (w 0x29431448ff84be 0x15446780f09267 0x1614370830a919f 0xc7c2c382e7119e) (w 0x150423c85910b0e 0x207c0d5430b88fe 0x554341820d0416 0x14b406086a48357)) (q (w 0x1722352c5910b0e 0xd6406088239046 0x1a9427085bd0a6a 0x6ae23c83a30356) (w 0x233e0708231125d 0x158c173839d0bed 0x162c2c885870b1a 0x1bf22b1c479119e)))) (q (q (q (w 0x17de2aa88df01c2 0x4442fb81950309 0x1a04491881f0f52 0x28c0d5856302aa) (w 0x6ae23c83a30616 0xc2e2c584150b19 0x6aa023c0470fb1 0x199c09341ab88fe)) (q (w 0x20a436b85fe824f 0x6ac0fc885b0576 0x13e627c80088357 0x158e27086d70b89) (w 0xc7c2fbc5c909c1 0xbc2b845638ac6 0x6ac2aa88e10ccf 0x107c491859a8dfb))) (q (q (w 0x15541d184e1083a 0x6ac33386fd08fe 0x31413c88688dfb 0x106c2a58091011e) (w 0x17a2047c021082a 0x105c062859b00ae 0x186c04785b90a92 0xb9c1aa85bb010e)) (q (w 0x13842bd85bd071a 0x199c23f8587063e 0x1432047c6fd0356 0x11fc2c3831f10aa) (w 0x23c0a98683008e 0x11e05183a30dfa 0x11a047c71f0475 0x58c32e404788f2))))))) (q (q (q (q (q (q (w 0x162a048c6db0d06 0x155441b8279883a 0xa3415843558356 0x143639082af046a) (w 0x16ee0d5866709c1 0x152c2f4c0c5113d 0x105420d859d1266 0x11c004857b06aa)) (q (w 0x186e0d5858705ce 0x166c49985e90a91 0xb9c30d85b9082e 0x16ec2bd85bd0012) (w 0x6ac2c38355008e 0xc7c36b85828b37 0xe342f488f48b77 0x106c2c2893305ce))) (q (q (w 0x13842dd831f0012 0x161c02383550cce 0x173a0d5c58b0356 0x161c18f81ab0dae) (w 0x46411381868357 0x1ddc0888281032a 0x89e1fc83e70eaa 0x166c0d581d50db2)) (q (w 0xd540238587063e 0x160a023c3a30146 0xb1404741ab8d12 0x11fc02343558472) (w 0x4640c1404788f2 0xff4400438d832a 0x129e25385908b37 0x11e02385bb88f2)))) (q (q (q (w 0x173e34181630db5 0x16322f4c7cb0575 0x1f7a30dc58b0e66 0x1b842c246d7837e) (w 0x1cce49885b88dfb 0x15023e5c0cb1059 0x24dc02346a58d4a 0x33c06586a48fbf)) (q (w 0x11fc24f85630012 0x1f7e32780470fbe 0x1f7c333849f0ac5 0xb9c412449f88fe) (w 0x19fc3e580088ac7 0x127c23f865f0746 0x158c2ca449f808e 0x161c25180bd0b22))) (q (q (w 0x127e23f8047093e 0x14d22b1c47f0d49 0x3342b184e10da6 0x197e023800901a2) (w 0x197a352c67f0011 0xe8c02386a51156 0x1b4e2b184e08cbf 0x14d41ac847f1045)) (q (w 0x1eb2369c6d30b7a 0xe8c1fc86830402 0x1eb445586d28f5b 0xe2432f80cf0196) (w 0x127c02380bd0146 0x158c23f85f68cbf 0x2406880cd0ac7 0x17de32f831f008e))))) (q (q (q (q (w 0x17dc06780cb0ac5 0x158e32f831f008e 0xe8c35280cb0f59 0x17dc45585628bef) (w 0x127c02380a30712 0xe2433387fa8713 0x105420d859c8ac7 0x178428645f78e66)) (q (w 0x152420a854a8bc3 0xb9c2f285e08cbf 0x161c2b185bd0bee 0x158e23f80a30c9e) (w 0x161c113831f0db1 0x24433f880108fe 0xe8c023856307f2 0x11e1c480a3093e))) (q (q (w 0x89e018802909e1 0x162c2b881430b21 0x11e402341438b1a 0xe261548280808f) (w 0x16442c684290b09 0x127e02887d88853 0xa0a2b1c0470b25 0x17433a45bd86aa)) (q (w 0x53c10645e1823e 0xc9c196808e8bcb 0xc5a327c2cb065e 0xfec18b466784f6) (w 0xcb433386030562 0x143c2a246038d66 0x151612286048a1f 0x1bca058c0b101e1)))) (q (q (q (w 0x53c3ee467588de 0x1b4e3b7820c8d4b 0x2ac36cc05b01e1 0x54444586868e67) (w 0x1f2e1fc87068f5b 0x157a270c12b09c1 0xa2c13f47d98d6e 0x236c20885c284ff)) (q (w 0x1bde09586f68b87 0x1422389c12b0e25 0x2ac40347df832e 0x8d411b836c8ff7) (w 0x1c6e095871a86db 0x207e2c284170b19 0x1c52411c12b1151 0x106c2c54715851e))) (q (q (w 0x170c2ce48258b0a 0x13942c7459d91b6 0xd2e095834a89cb 0x3922e1c6310b1d) (w 0xfe43b440e58256 0x1e6611a87988c63 0x163a257c4af0ded 0xcb430244ed89da)) (q (w 0x18b63168594865b 0x20d237bc7270a81 0x1dd43d747278216 0x141e09585068f5f) (w 0xd2238dc71b0a11 0x228c3d743498256 0x13942ca47758eea 0x1ebe0a7800889cb)))))) (q (q (q (q (q (w 0xa4e149828b0c4d 0x147a365c12b0d95 0xf3421a48298956 0x4ac14e838e905b) (w 0x3a214ec12b069a 0x4ac1c840e98256 0xd36095834c871f 0xc42187c12b061d)) (q (w 0x4ac18643118256 0xd460958350861b 0xa8a150c12b0541 0x4ac14f42a38256) (w 0xa9609582a4853f 0x138a1c8c12b0e19 0x4ac3a044e38256 0x1d0609588b48e1b))) (q (q (w 0x1d3a39bc12b0e6d 0x4ac371474f8256 0x1b3e09586ce8dc7 0x18fa2eec12b0bb9) (w 0x4ac023463f8256 0x1c5e0958716808f 0x158a051c12b0145 0x3c2f3412b8256)) (q (w 0x179e05e83508ac7 0x10e4379828d0e79 0xf1437948358596 0xdce2698372906f) (w 0xf402181850aa9 0x1444287853c90b7 0x1446046830c8a1f 0xc3a29ec0f70a59)))) (q (q (q (w 0x8f4187489f811a 0x22a628780e89147 0xa7a45ac46d0b21 0xc42467c4cf04e2) (w 0x2fc2bc48db8482 0x2fe28e85330a92 0x460c280110251 0x126a094c241113d)) (q (w 0x1fcc0c247e78fce 0x19f444b47f38306 0x544494489781ca 0x243e168890e91c3) (w 0x3a2491c2750541 0x9c41a44929807a 0xe461388390925f 0x1fe2498c2b910d9))) (q (q (w 0x5ac33b47f9880a 0x104c270416b878a 0x24de04b80089267 0x13123e7c0d10f9d) (w 0x22ac270493987ba 0xe2614483889277 0x24f605e80c91279 0x134c02380a90c52)) (q (w 0xbc2b8847f0b0e 0x24fe239859308fa 0x4d413886ef0345 0x51c101879310d2) (w 0x189408f88d9030e 0x136407e8629017a 0xbc2b8847f0b0e 0x215c0c4494180be))))) (q (q (q (q (w 0x11f40ef80a90e8a 0x24fc2c4894100be 0x24fe23f858705ce 0x1f3a43ec87d0b09) (w 0x1a543f7861d03ba 0x162407d851483bb 0x24fc43e831f0646 0x11f42c885930b16)) (q (w 0x11fc2c3847908e6 0x38c38b487d8aaa 0x38e188829909b2 0x1c5a4a0c24109bd) (w 0x250e26c80f1017a 0xa924a2c541010e 0x13744a28947807a 0xf6413a80e30532))) (q (q (w 0xe624a0c9410482 0x178a4a2c29f0572 0xc843df4949823e 0x35c39580fd0b12) (w 0x3e423c85ec81af 0x142206bc0d70a2a 0x23643bd48339066 0x6c4037820c8ef7)) (q (w 0x1b8623e86e09297 0x14224a6c2e70621 0xe340c9858f057e 0x9d42c681511206) (w 0x15c426e82a50546 0x64e2f68231005e 0x64c01e85e301c5 0x161c17385410dc2)))) (q (q (q (w 0x8c408c84790b22 0x38e01785710bda 0x137c0c9c23d0cad 0xa9644485148547) (w 0x78423980990b26 0x195c02e80090362 0x16440718585029e 0x8c408c84790b0e)) (q (w 0x26601785710bda 0x240d8894b03c1 0x8c408c88d911ae 0x137e01785710bda) (w 0x6c40f080870131 0x46432b805d0012 0x161426f814f0bda 0x8c4017857101c6))) (q (q (w 0x21c1884099847a 0x17400481b103c2 0x17b423c859105ce 0xbc2b88231029e) (w 0xe743d281e08dc3 0x11f412c858b002e 0x264370885d0cae 0x137c0a781510b1a)) (q (w 0x136417380e30b0a 0x8c408c84790b22 0x161c01785710bda 0x44204cc5ed08fe) (w 0x15c43d480cd126a 0x221c10340cd805e 0x17aa071c02f0ae2 0x16541038593041e)))))))) (q (q (q (q (q (q (q (w 0x33407184730a5a 0x2132066c02f0ae2 0xe7422484df85ce 0x136401883ef0b1a) (w 0x69423e83a30b16 0x15c40a78591019a 0x17b404c8231005e 0x17e437b858c8dc3)) (q (w 0x1654296880502da 0x1b840a588850bd2 0x164406687c30006 0x2642f68231029e) (w 0x17b423c802f0ae2 0x17a617389408297 0x11fc3f785870b1a 0x4842c585f98746))) (q (q (w 0x17b4118802f0ae2 0x1b862c8814b0532 0x16342f4847d0b15 0xbc2b8800f0bc6) (w 0x1bde2c885ed0462 0x162c2f484f90b19 0x1bdc004806f08fa 0x1644370847f0b0e)) (q (w 0x8c4017857108f2 0x1b8237bc14b0bda 0x1bdc2f681e108f2 0x6cc2fc85908dc3) (w 0x15c423e858b0dc2 0xa642f68231005e 0x9c40e6414b8296 0x5c09f82b708fa)))) (q (q (q (w 0x136408f88d900ba 0x16440a5858509ba 0x8c42f684790b1a 0x13c41ce83e08367) (w 0x13640bf847d0b16 0x52c2c285ed09ba 0x17520e6c231027e 0x11cc2c943e18906)) (q (w 0x51c04c83e10bf3 0x8c423e802f0ae2 0x19642c743e18bda 0x11f42c5839d07c2) (w 0x137426c813f039a 0x16542c685910bda 0x26401785711062 0x201c037894b0462))) (q (q (w 0x15c423c81b30012 0x1be2f6847f005e 0x5444a585630011 0x8c4017857100de) (w 0x15c30a406f8bda 0xbc2b8806f029e 0x52c2c285ed0462 0x16440ed80cc80df)) (q (w 0x6242f6809908f2 0x15c40a7858500ae 0x3360a58231005e 0x6c400481db11b1) (w 0x7362f5852c8367 0x242ca80cb041e 0x38c1068207023e 0x161404c81b303c2))))) (q (q (q (q (w 0x164423985930296 0x8c403780cd08f2 0x6ce2f6802f0ae2 0x44c0c08193075d) (w 0x16343e1839d03c2 0x16440d98151028e 0x11f42c580cd08f2 0x2640a5858500de)) (q (w 0x17b4118802f0ae2 0x2661c0854080df 0x145423985930646 0x1bc23f8587016a) (w 0x1be2f684790b22 0xb9c4a087ef0b19 0x2d62c2802f0ae2 0x1f72066c8890b21))) (q (q (w 0x2d440c811382a2 0x1bc01785710b16 0xa8a0a5c61f060e 0xd7429e419385ce) (w 0x11bc0a541b38b12 0x1c0028591074a 0x1bc06787cd08da 0x52e01785710c3e)) (q (w 0xc1c269834f0fd9 0xc8c06681db8b26 0x14540a585930fb2 0x1bc067861f0f9a) (w 0x6ca066c02f0ae2 0x3bc066414b86ae 0x2940388073012e 0xd22039c08700de)))) (q (q (q (w 0x9d426c809785ce 0x4fc35040cd8b1a 0x11b403e85928367 0x164423a858b0463) (w 0x1454043814b019a 0x5c32a8585013a 0x187c03780730012 0x14540438230819b)) (q (w 0x5c32a8585013a 0x187c03780730012 0x1642118c4750b16 0x9d426c8231012e) (w 0x2400b86550b0a 0x163430f806f00e6 0x20c410b89388547 0xeac1df81330222))) (q (q (w 0x16441d285e90b16 0x15c42c688670c3e 0xa8c1a98231005e 0x19542c280cd0b2a) (w 0x2400a80170c3e 0x336039806f01d6 0x8c634f83ab0221 0x15c40a7820d035e)) (q (w 0x187c06686e9005e 0x15c4075807310ce 0x8c2066c06f005e 0x6bc0884231829e) (w 0x1f341d5869f0ede 0x3ac06681510fb6 0xbc2b8861f10ce 0x11e4039c07300de)))))) (q (q (q (q (q (w 0x145419185f8819b 0x21940378073013e 0x1ce0668591010e 0xa82066c8890b25) (w 0x1c6442242a389ba 0xafc15e858f0b12 0xa0411a82390546 0xc1c03780f1005a)) (q (w 0x9c414c848300e6 0x9c417384d90bce 0x157c0468888857f 0x162c23e834f8a2a) (w 0xe6407d831d07ea 0xa8c15c82bd0b12 0x52c3b242a380de 0x134c1f883f90b2a))) (q (q (w 0x187a1d7c06f09b2 0xf8631383e70d2a 0x16241cc831d0be1 0xa6e15c829b057a) (w 0xbc2b883af07c1 0x1f3407685e287c3 0x11f40d2861f0772 0x13641cd83a30892)) (q (w 0xfc40e94563887e 0x134c1f783e702a2 0x158c017857109ba 0xb9c037802f0ae2) (w 0x163403183e10b1e 0xafc151829b04ea 0x213c473852c80c7 0x3f407c80f50b12)))) (q (q (q (w 0x217a07cc06f09a6 0x162c1d180b50006 0x1cc037802f0ae2 0x217a0e9c299087e) (w 0x250c037429b8246 0xa6c2f182e700e6 0xf4478855503a6 0xa6407c850900c6)) (q (w 0x1cc037802f0ae2 0x9442f1865480c7 0xa6e30e805f0536 0x10fc183893f0901) (w 0x1cc31486250536 0x120c017857100de 0xafe0a5863e8547 0xf861f387631195))) (q (q (w 0xebc2c7816f09d1 0x176c2c743af87e2 0x1e6c1cc83f90572 0x49c46883e107c6) (w 0x6c433682bb041a 0x3dc30b805b00aa 0xbc2b880f101fa 0x16142418073060e)) (q (w 0x11f42c5869500de 0x5bc0cf43e18c3e 0x134c1f883f90b1e 0x804415419f89ba) (w 0x15c40cf83e90656 0x1d2a0cfc483005e 0xf0c21344e989b2 0x163c2de86ee884f))))) (q (q (q (q (w 0xe7427483f1084e 0x134c0cf858d10ba 0x155424182e709ba 0x187c23e858b0d2a) (w 0x3f4067861701a2 0x10fc15183e10c4a 0x18c2c2802f0ae2 0xafc2ca419f80de)) (q (w 0x13641f080bd033e 0x1614151843f00de 0x1ac4296419f80c6 0x16c07880bd0192) (w 0x1bc039802f0ae2 0xafc23e812a857f 0xa8c30f819f0b12 0x134c24180630b0a))) (q (q (w 0x11cc30f406385ce 0xbc49e8570833f 0x2d2151c58900de 0x162c1d181d300a6) (w 0x2d62c2843f00de 0x67c151862908de 0x18c2c9807300de 0xa8e00c865683a7)) (q (w 0x15c4039861d0325 0x64e037805f005e 0x1a6c25a86b30345 0xfa440b86870d3e) (w 0x157c046819302a2 0x17c07d851508e6 0x3f423783a3016a 0x1bc21f802f0ae2)))) (q (q (q (w 0x2d6031859303a6 0x64e262814b0b29 0x1ee177808500f5 0x18c2c980b5033d) (w 0xd6406b871a80c7 0x15c426980c90a5a 0x217c078806f005e 0xbc2b8806f00e6)) (q (w 0x2d603188b4810b 0x1f406bc4750b15 0x3ec28a855f011a 0x1f623c859300de) (w 0x21443380ed0f45 0xbc2b8861f02a2 0x162423c808580de 0x134419419f80fa))) (q (q (w 0x187c03781d3807a 0x1624039806f01e2 0x2d40cf858d00fa 0x14b20cfc0630b22) (w 0xbc2b880c90f7e 0xc7c23c819f00de 0x2d42c9807d0b12 0x1d3a05ac0630b22)) (q (w 0xc7c3df419f8572 0xbe40c986c4857f 0xc8c0ed82e105e2 0x162407d85150fb2) (w 0x80c2368593057e 0x195c00c88d90402 0x34406780bd060e 0x14b4031859101da))))))) (q (q (q (q (q (q (w 0x2d42c2861f0192 0xbc2b8806f0c4a 0x11b426d858e8327 0xae422185890596) (w 0xbb43f5818b04e2 0x178c0a88019030a 0x187c14d858b0326 0x189405e84dd09a6)) (q (w 0x164405a858501da 0x324296807300c6 0x11e4037802f0ae2 0x187a0c5c0630b22) (w 0x62c314819388f2 0x18c2c880b50b0a 0x1ea031c07300de 0x162446880fb06c2))) (q (q (w 0x4ac0d880dd024e 0x15402d86170576 0xbc2b884d30532 0x11cc23c8063060e) (w 0x5cc03980f108fa 0xf9a03dc06f10fa 0x79c2c68271075e 0x161437e85e901f2)) (q (w 0x164c2c5803d00f6 0x1a5423e887d01e2 0x1bc23c859108e6 0x89203dc073060e) (w 0xa04313864d097e 0x243ed81ad01ba 0x1dba05ac2930dd2 0x1f343ed80b5000a)))) (q (q (q (w 0x18a4017857100c6 0x1ec30f807300de 0x376389858c816b 0x13642c882e7016a) (w 0x18a42c2806306a6 0x1cc037807b0c3e 0x1f41608588816b 0x161403183530b26)) (q (w 0x1bc03d861f0c52 0x2d423680b500e6 0x11b403e858480e7 0x1bc03183950fd6) (w 0x1e4403382de80f7 0x6bc0ff87eb0222 0x214071845b0b0a 0x16241b8879906de))) (q (q (w 0x1a7c0c2801900f6 0x54414984790bc6 0x18940678063084a 0x15c403780730192) (w 0x161203dc193005e 0xd4c00c865506fe 0x189406880bd00c6 0x1ec2c6806f00e6)) (q (w 0xbc2b884790c3e 0x2161a9837e80fb 0x163403980bd00c6 0x20f41b840b580f6) (w 0x61c1ca84f30402 0x161442e82b311b2 0x1d5c064862501a2 0x219c30f806300f6))))) (q (q (q (q (w 0xbc2b88479019e 0x2d403e807300de 0x1ec31f859080f7 0x18c1a98073017a) (w 0xe5415a406389b2 0x93c07682b480e7 0x1a7c3c281a280f7 0xa0c0a886870f5a)) (q (w 0x11fc31782b70c3e 0x1cc03d82c30596 0x18940688585049e 0x18c2c3802f0ae2) (w 0x1ee03780fd01da 0xb8430f87ef0e2d 0xe5c18d847f0c5e 0x2ac06880bd09b2))) (q (q (w 0x161c01785710c4a 0x1ec14c806f00c6 0x165435486a680fb 0x9d41ce837f0296) (w 0x16442c583270b1a 0x11dc23d83990fde 0x2f426e84d90c5e 0x15c403d829901a2)) (q (w 0x1f437a861f005e 0x1f603780630b0e 0x11dc1c982f30635 0x189423f80ab00fa) (w 0x15c403780630b0e 0xc544a2407d805e 0x3f407d84dd030e 0x178c2c68275047a)))) (q (q (q (w 0x187c076807d0032 0x18c2c3862508fe 0x1ec017857100de 0x642f1858d010a) (w 0x1ec23f861f00fa 0x2f4031858701da 0xbc2b8806f0c4a 0x1f6031884c80f7)) (q (w 0xdd42c784bf0ecd 0xc6c11e82570dba 0x11c42c980f70726 0x3c4433807900b2) (w 0x18a43f7858d073a 0x1bc03d86e90ff6 0x15c4317807d0c3e 0x162c23b8591005e))) (q (q (w 0x2d6031858708f6 0x11ec18d88ff0731 0x137426c87fe81c7 0x3e62c58591073a) (w 0x3e42ca814b0f81 0x11ec10780b501c6 0x16423885930b22 0x163413a886700f2)) (q (w 0x188431786290fde 0x11dc37487fb01e2 0x18c2c3807b0c3e 0x1f4037802f0ae2) (w 0x1fdc09f8428816b 0x18a443387ef016a 0x137426c87fb01e2 0x1ec23b86e90c5e)))))) (q (q (q (q (q (w 0x187c017857100de 0x161c23d858b00fa 0x199403740b580c6 0x10a2071c0630b0e) (w 0x1f3409f80e30c52 0x1ba42c580b5041a 0x137426c847708f6 0x1bc031858700f6)) (q (w 0x1f430f802f0ae2 0x21840de823080f7 0x1fec07780eb0156 0x2b430f802f0ae2) (w 0x2d6031858700de 0x18743f782750b19 0x188423d83a30c52 0x3c443381b50c3e))) (q (q (w 0x1bc05a80630b0e 0xa84017857100fa 0x18840268509057a 0x162426e80f1007a) (w 0x2d403e861f00f6 0x1ec0c740eb80de 0x3ac064852d017a 0x3be017857100de)) (q (w 0x16343f783830bc5 0x187c30e829901de 0x3ac07680b500fa 0x2d6037802f0ae2) (w 0x3b617682710885 0x14b405a8585049e 0x3ac05e86250192 0x18c2c3807d0c3e)))) (q (q (q (w 0x1624017857100de 0x3b4296407d80f6 0x2f431280c9049e 0x1ec2c4802f0ae2) (w 0x18c2c3847f0c3e 0x85408440b580de 0x8140b380670222 0x53c46b86431016)) (q (w 0x2d407880a101c6 0xbc2b885850c42 0x1f423f861f00f6 0x28603780630b0e) (w 0x28403d81d30b11 0x11fc30f87cd0b1a 0x1bc031858700fa 0x38a05ac02f0ae2))) (q (q (w 0x15c405a80f10bca 0x1f423f861f005e 0x1f603780630b0e 0xd6405e837f0141) (w 0x1bc03e80c90a5a 0x1ec2c4802f0ae2 0x2d631787ee80f7 0x1f4068807b0b1a)) (q (w 0x11fc30f80a10532 0x15c403780630b0e 0xd4c1a4402f805e 0x1be17385aa80c7) (w 0x1ee2c883210be1 0x1e3a03ec6cf0a11 0x30448440a1918e 0x1f7c2aa40e3818a))))) (q (w 0x3b60e084c481d7 0x18fa077c4d30d79 0x9d43c540f986ba 0x62e26684448297) (w 0x214a0c7c4ef07ed 0x145418e8865011a 0x22d41978587067e 0xc9c6090c5a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,569517707961641409315949715604),(8,69519950035413760916914343),(21,114363102224523),(23,63),(26,797222905616375946),(27,321265438430319699119964784956359499186314),(29,130302598029450),(35,74961887142613322904313953),(48,7600770212331275804806),(49,121504222822474),(55,517967289300508701),(57,1013431426086387854),(61,1089924441976651801),(62,648561781211652118),(64,65289853400927223210492040),(66,121503216164890),(71,76473708761179823500034248),(72,626472622208528154501192302766),(75,549502382632525898),(76,711631968949428249),(77,7933045819780329840787),(80,76473450479738445022986409),(81,74962256289190918019350625),(88,64684246680382504472526987),(90,8670938101825622368394),(91,14362239059),(95,69520097528291110731694167),(102,1116955935345156118),(107,1990758),(110,1053909389188677711),(113,103912170577947),(114,34086941048854),(115,34086941048846),(116,34086941016078),(117,132503029792784),(118,1139544860908789941),(119,581007784720678929),(124,4612235520809684410394),(137,71032878246906568029356166),(146,9150688575525389566132),(147,467997858884264306003884032134),(148,3800425643785434095641),(149,9150620989088540393569),(151,69520060742900351029821599),(153,128104850071694),(161,8929278100444548005935),(165,4501523526771989405722),(175,128655343706227),(178,711654513434615946),(180,1085481323207401670),(181,1121528813870252205),(183,131951059410991),(186,1917051),(187,33249260347934903160397866),(188,131953275027600),(189,522480784532529207),(197,581028131323527250),(198,6862977020473640075402),(199,307042983687456023622700843014),(201,16913211521),(205,1085494517682217105),(207,114907086069848),(208,1058442130840871051),(213,1135009367189028922),(217,6309335972843526832207),(230,702630269467648060),(232,3800308533151081553942),(234,9335169526511208620205),(235,101716571013289),(236,1058442681200779430),(238,8670897558983347134623),(242,123709286916303),(245,1139539913509134509),(247,1139539913509036205),(253,549472143847866394),(254,549471593488007194),(265,563016481592795165),(275,8486466158036507517062),(276,788217356300238983),(277,3959676942),(278,4243215040154167599151),(279,47832447049742),(281,33853944816845430664527916),(294,8523373161384681005198),(316,15435948079),(319,128657693196491),(330,103366643605651),(334,38690127733175009847926810),(335,495439944778072134),(336,495439944778072078),(337,8634008563437687357575),(338,684613671532027926),(344,9150670557827942711496),(349,6936818045460759527558),(363,1085494517279621265),(366,72543260834744847966658703),(369,3210107309380807507974),(372,123709622419609),(374,932356186829086879),(377,133055739748507),(378,119311374639250),(379,9003105606939358675099),(389,15705358447),(390,48384350765078),(391,48384350666774),(392,47834259308566),(395,123709622509772),(396,1085491219147604166),(405,139104060407989),(406,1139534415615697111),(408,136903762043084),(409,76473487157030168680571050),(412,136903761952921),(416,14832836817),(420,67076383981642),(421,67076383981594),(422,67076383916058),(423,819738703186255959),(424,67075712827418),(426,76473708761179823164465352),(438,138553499295945),(441,581012182767190041),(442,138553297805468),(443,517967289367846934),(444,576514084456497177),(445,62128917250127),(446,63228093325386),(447,58830046748698),(448,517962341497954329),(449,15235178663),(450,391847254522273806),(451,4722915982502626050079),(452,114912589373578),(454,1085468127255675049),(455,70375254458448),(456,111608819581010),(469,842269349196808334),(474,8892380109248801398926),(477,133056142303399),(478,109413622153383),(482,1121528814205984976),(489,8855486620551492485288),(491,1117024664621293736),(494,1103514961828012178),(502,9298240006266692165771),(505,102816753819818),(506,517970587902730319),(511,1139539912234213546),(515,9335151511563211866284),(517,76171182140359338062487722),(533,4722875446807511826479),(542,1085497266528452713),(547,549502933931843634),(556,1139547611231781052),(562,1135043461982863577),(563,138553498763357),(564,626472622208523650349258932401),(565,1135041812513923252),(579,596756620066319953411897024646),(581,544999333096521784),(591,1085481321395208337),(593,138554706968699),(594,1058470170803527819),(595,1982587),(598,1053944579600900150),(599,50583038287903),(602,136904298930380),(603,576529479028400157),(606,75264561540101164989128888),(616,132506252378321),(619,481935742965375005),(623,12281864275),(624,70376932360254),(625,563016481593212990),(626,16913399937),(630,16107184225),(632,8486466158039661658246),(633,130307833077937),(634,47832447049754),(635,1094477526070542490),(636,71031291808897980798419078),(637,224306009833544),(638,1139539913509298381),(639,50582501416991),(640,86867257548855),(641,36876480744838482845556815),(642,1139540462661107912),(643,76171477148607293730848865),(646,74962293200719307437891782),(647,963870386419859479),(648,396364601467789337),(651,76170591479696929353261116),(652,279249017500835857),(657,1117015867252736089),(663,963857739552661584),(666,1053968767111782428),(670,15100796956),(674,9335065932723656450247),(683,131956831797359),(684,436896996570619935),(685,76168193357941247314985006),(698,9150593984536695742522),(701,1053968769125048378),(715,1035945575864721494),(717,9150670557278186627245),(718,131957100494959),(719,131956832059503),(725,53331817357341),(728,1080990369439408224),(729,76171477310776463539830844),(733,1499259),(737,16644964481),(738,1135035764393869423),(740,1053968771004096598),(743,76473450479738993235148974),(745,95667176218673),(746,623996742093032377854448730280),(747,8892389116998885998797),(748,113813011112078),(750,576527830096863294),(751,977397681265098894),(752,70729798237272470224715911),(753,1058448728514674830),(758,12215107647),(759,131957100691567),(761,1094477525801844870),(762,7932924206644854997131),(763,128658297176175),(765,139104596893867),(766,1139543212648366288),(767,103914385932346),(768,16912957563),(769,614091105937163543278098448591),(770,139103322218696),(771,121510599155912),(772,16913268865),(773,123709286916174),(774,1139543211641249949),(775,9150593984536427307062),(776,932341891634380959),(777,4612231017210728382493),(780,1058448728581857446),(781,8634112121488360235090),(782,842269348257251467),(783,12215238719),(784,100065155334207),(785,842260551895695494),(786,102815008776326),(787,1062978718233223343),(788,932341340804694166),(789,1094504467595583658),(790,16913465473),(791,1859799),(792,1139543212648112304),(793,16644833409),(794,15704998011),(795,1080992564033478686),(796,1040432130981970062),(797,1089997560506671187),(798,16241057875),(800,1008892084880662555),(801,932347939015483531),(802,9150670557827942449320),(803,16912228440),(804,132505715417264),(805,9003105586046356021395),(807,76473450457220447221768399),(808,1040445877024710791),(809,517946946456313882),(810,8634008580482332352650),(811,1053956125546889354),(813,8264857502583775559738),(814,9335169527061702738093),(815,1053968767246000158),(816,517964540521439261),(817,544999333096251417),(818,118208171532426),(819,8670983143871089336523),(820,9298244509318241820880),(821,8633918497494601515146),(823,1085496717577986172),(824,936862532081139847),(825,4464503913093844484121),(826,9187442433390716469448),(827,1121528813870252208),(828,4722911482202070376473),(829,132505379938511),(830,3959676950),(831,129207784136843),(832,129207784038539),(833,1139543212648317098),(834,932356185352691847),(835,1058448728581857422),(836,8389402712),(837,1139514622124327080),(838,517967289300475929),(839,15704973435),(840,1139544862318485724),(841,2040035),(842,1859767),(843,252231819058208793),(844,544965794837291033),(845,130303873360014),(846,103915594293390),(847,96218677321870),(848,4501501008774590750762),(849,8486322025257252348046),(850,69520134529876093897367686),(853,1085481323139809415),(854,36573806509518714615291935),(855,1085497268072218825),(857,1085491220020134095),(858,2039894),(859,136349642858551),(860,932336942758183047),(861,134702725243050),(863,1523835),(864,114363102093451),(865,85770296074299),(867,936862535503962271),(868,1080963428250878096),(869,8486430085806564032559),(870,1035951073422860384),(872,481941790816600143),(873,73146985798218124566413458),(874,623996742093032377856596467912),(875,139102986346675),(876,932332544376094855),(877,76473450479738993033724076),(879,932332544376094859),(881,70377133686846),(882,1022377595532795974),(883,623996742093032377856596476104),(884,8929066404873044705419),(885,68723436568605),(886,114363102478471),(887,1085491219147604103),(888,1085495068646342832),(889,8486466158589753508040),(892,4381495706021261461097490666356870),(893,130307229155533),(894,126458200178759),(895,1139547611231781084),(896,8671005660219488985293),(897,71032878418060948539039944),(898,4058752127208774099023),(899,1062978719843991756),(900,1139544312227045589),(901,1139544861982859464),(902,70376462598206),(903,70375925473342),(904,549492487027834906),(906,132505983885488),(907,1053955570690310170),(910,47832447049757),(911,76473708761179823231574216),(912,1053956675907190982),(913,9298244509316563935374),(914,9335151511563212128460),(915,9298244509318174343337),(916,1053937981860438159),(917,86871888846983),(918,391847254522306585),(919,76473487400253687496032457),(920,626470506182420868841535291536),(921,968387730009702535),(922,1022384193407967314),(923,50583038287901),(924,4243233079294843084879),(925,69521130771167260804972683),(926,579425459516329135913662243016),(927,70730646913614396473835720),(928,70376462598203),(929,544983389170819097),(930,100615985488010),(931,1139544860908806301),(932,792729753094414482),(933,76473265944687082157654098),(934,12483739711),(935,66526963761232),(936,76473745650166570851860680),(937,68724979916829),(938,1139543212648267957),(939,128657693171867),(940,1062978719844114637),(941,103915929870504),(942,139103053611165),(943,76473450484245341574242449),(944,1139540462862213293),(947,132506990485703),(948,132506990485680),(949,1139543212648112327),(950,1139544312227061948),(951,1089975025887764626),(952,8929066404872709161106),(953,1139543211440201929),(954,8965964399368870273158),(955,9335169527061703000269),(956,8892375602350840471697),(957,7637740269920173834383),(958,1139514622124392616),(959,1139543212648366256),(960,1139544862318362829),(961,1085496717980852429),(962,1139539913106481325),(963,1139547609687875765),(964,8929070911221921120426),(966,797232803033186448),(967,9335137998015416770772),(968,1139544862318100653),(969,6789226075725204021383),(970,8486479672687237652682),(971,1139544861982793937),(972,123160135016604),(973,8486515703133926711498),(974,9298244509318241714379),(975,1139543212648243404),(976,47832715681823),(977,1094477525197996179),(979,579425459516324627911827079302),(981,936862535436583047),(983,842269349062525062),(984,70375254491224),(985,75264303254152887746027720),(986,846779546095444138),(987,1139547610761887961),(988,8892375600151817486536),(989,76473745654662473696542925),(990,1121520016837714127),(993,842273747646120104),(994,128655075270710),(995,1053955574717079606),(996,1062978718233125003),(997,9335137998015013961932),(998,1058448728716075162),(999,1058448728715944075),(1000,102816485294234),(1001,549492486356312090),(1002,1121528814205870288),(1003,1049465718582927530),(1004,136351656902713),(1005,1058449279075868826),(1006,8486322025257252274310),(1008,1040440927074992270),(1009,896312544523829383),(1010,124807925784691),(1011,75264635367615354770301112),(1012,1085463728604979342),(1013,936862535235526815),(1014,614092012926716688527107997874),(1015,8670987641421523443850),(1016,1139542662825058485),(1017,8597218666330316988586),(1018,1040428282691272873),(1019,103366643761299),(1020,1139543210836074669),(1022,34086941073422),(1024,9150670557827942441133),(1025,1135011021960085660),(1028,102265051635847),(1030,4058752127206894788655),(1031,9335092956520846581959),(1032,1049465171377447046),(1033,1035947225669755014),(1034,1121528814205788361),(1035,129207784546474),(1036,4746653364357731243776642494054534),(1037,4665484109443757495728421985124487),(1038,396364601467789343),(1039,15705161839),(1040,76170628643448889009602715),(1041,70376932360251),(1042,15436726383),(1043,846779545692659851),(1044,128653062004760),(1045,9335169527061367193780),(1046,1121528814205796521),(1047,623994626140594960057253593254),(1050,596757829582516449792287637680),(1051,616566986052578245781808038088),(1052,1040445325188653191),(1053,132503232192687),(1054,1139540462124204220),(1055,1085496717980590253),(1056,138549069307934),(1057,1139547610761617589),(1058,1085491220020134100),(1059,1139544862318485692),(1060,1139547610761887925),(1061,132505379938449),(1064,9150548930945954291766),(1066,8671005660219421614219),(1067,69521130766643865874161798),(1068,7490224873471770607772),(1069,792726998207307791),(1070,1053956125748215946),(1072,6936818041062713122950),(1073,1139545409590984885),(1074,63227824889878),(1076,549486988798541850),(1077,549489737913221194),(1078,70375254491216),(1079,128106460790951),(1080,38219706691601532352730714061180592226),(1081,1499250),(1082,130305752514731),(1083,4612231017210392829981),(1084,963833549088817231),(1085,1035945026109628550),(1087,1058449279075877039),(1088,914297800404647962),(1089,62871780211585455974137882),(1091,139100906021032),(1092,544998782669103126),(1093,9298240006267967250602),(1094,1139513522210095258),(1095,43434668974097),(1096,846779546028318867),(1097,128658296397871),(1098,481935742965604383),(1099,837755296758882326),(1100,134705208270977),(1101,517967839056322615),(1102,136901614207129),(1103,396364600662482969),(1104,846779546430816403),(1105,109407313256470),(1106,16913350779),(1107,932345739992227975),(1108,64684246675877799292821518),(1109,16242262139),(1110,1085496716705767594),(1111,4501501009324950700111),(1112,932341340804661275),(1113,9335137998015349260457),(1114,2039922),(1115,7674777890848593273003),(1116,9335174032310597722319),(1117,1139544311153205436),(1118,1139543212648169648),(1119,1085495068646301872),(1120,129206173704365),(1121,139104060121269),(1122,1085497268072161425),(1123,1085495617529675945),(1124,113263389532303),(1126,103916399558813),(1127,914301648225558598),(1128,9298001285247925452954),(1129,932341891634348167),(1130,4612235524110098817074),(1132,932341341542989959),(1133,463918595878543382),(1134,1121528812259319953),(1135,126457662529583),(1136,71032730677460326759514268),(1137,9335137985368885264541),(1138,9150287688078343987231),(1140,109409125204055),(1141,128657893843040),(1142,128656685883470),(1143,1139543211641364653),(1144,113259361722383),(1145,85766067970062),(1146,1134993974026280990),(1147,711654513434574991),(1148,1080949679992332315),(1149,102814874558598),(1150,68727597703255),(1152,549502383035179058),(1154,9335119983611940306974),(1155,9298244509318241558704),(1157,581027580426731570),(1158,10469777501),(1159,9335174030110903509197),(1160,12483256435),(1161,98967926169768),(1162,128105185681579),(1163,136355146326136),(1164,128658296496230),(1165,102265185591326),(1166,8264852966545400717338),(1167,842273747645841542),(1168,102266796204086),(1169,495454788252196878),(1170,131953677680751),(1171,1103514962096447634),(1172,78619242389526),(1173,7896044216647773003834),(1174,71335294263840300300902575),(1175,111608618254418),(1176,114907555831900),(1177,576527830096527407),(1179,716156463526002822),(1181,1089999761274945598),(1186,68010194893553321233694790),(1187,644075225155715142),(1188,8670811988390866698375),(1190,63227757641750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43409a846b0fcd 0x6d60bf878c8363 0x24bc15983ef00ca 0x6c426682e706a6) (w 0x11bc1d188bf0cd2 0x18b445a843f0d66 0x182427281930596 0x74e138837c8363)) (q (w 0x1bcc04bc271012d 0xd4c23781b10796 0x22d426682cb0d66 0x64c304862d09ca) (w 0xa2c14041938b0e 0x145407d85408363 0xc44304808d0126 0x1cdc29641db8abe))) (q (q (w 0x90423981da83cf 0x64c2c2846f0b16 0x18b445a858705ce 0x76e05e81fc8327) (w 0x64e31684710325 0x157a0ffc4ed0b11 0x8162c58591045a 0x130a116c7f90339)) (q (w 0x8c60c988430efa 0x28431881b507d1 0x91415a850d07f2 0x1acc1b083650c0a) (w 0x18cc2e182cb0c9e 0x64c317847b08e2 0x1fe43b683a28143 0x64c3c6819d0d06)))) (q (q (q (w 0x95e27f8570836b 0x44422584c3042e 0x5fc2a086830746 0xd4c0da81d50fd6) (w 0x9c421a83cf0ed2 0x1d9c2868319056a 0xb2c35986050d5e 0x6d60c985c30c66)) (q (w 0xb8417384530b21 0xd9c1a981e68503 0x170c31981930d66 0xc3c24283ac83cf) (w 0x9cc1718095022e 0x11e42af834d04ee 0x162c29685910186 0x133c266858d0b26))) (q (q (w 0x79c2c382e704b6 0x91c11e836706a6 0x1acc30283650e42 0x170c31982cb0326) (w 0x189436080d2812b 0x18cc165820b0fee 0x189410541178b86 0x25408b857083cf)) (q (w 0x92425f83670142 0xd940da83f90e42 0xb2c0c986b30c0a 0x217208bc5c30c66) (w 0x45c015815b02fe 0xfe43908263117e 0xd9430281b5080a 0x18cc2e182cb0d66))))) (q (q (q (q (w 0x22dc0ad41178326 0x6d60b0802b0506 0x64c1b083650c16 0x230c088425b8532) (w 0x19ec22f849b026a 0x9ce0b084330862 0x8d4201828b106d 0x96c0ff8273036a)) (q (w 0x123c3c042778326 0x6d40ff8403086a 0x64a149c1930732 0x117c305427384e6) (w 0x5fc09981350936 0x9cc0ff81790346 0x64c0b082770526 0x9ce08b80a10532))) (q (q (w 0x1d42149c60b03fd 0xb1c161829306c2 0xa6e14c819303fe 0x15c429686610b21) (w 0x10140b1823108b2 0xd4c0c9845f0216 0xc02b8856857f 0x8c20acc15902ba)) (q (w 0x8c621b815d879a 0xf402f88a90a81 0xb0605084d3030e 0x56c394800310ad) (w 0x60444e82c085bf 0x190c141868509e2 0x10b4239849b05be 0x1d7415f81590462)))) (q (q (q (w 0x2842c382c50592 0x9cc33d846f08be 0xafe08b829b0326 0x58e20281630995) (w 0x13c42a0850f1251 0x126c342848703e6 0x44421684730506 0xb7c3c382310c86)) (q (w 0x11bc15f816302b2 0xa6c162867b08be 0x45c050819309a6 0xa0c379415984e6) (w 0x10ec01584030796 0x4120b1c6770872 0xb7c08886c703e6 0x45c24d87f10bf6))) (q (q (w 0x64c0ff839906ce 0x2dc30d429b8142 0x11b42c8829b08aa 0x1c8414186ed1022) (w 0xe641b284cd0056 0x9cc0ac816303fe 0x5660c980a1022e 0x5620b1c80f0e41)) (q (w 0x21aa0acc11708de 0x1b1c1388353099a 0xa6e3d0855e84e7 0x161c13985410ae2) (w 0x5dc2af427382a2 0x5bc26984cf0b16 0x164405b82730aaa 0xe64237847308da)))))) (q (q (q (q (q (w 0x56409f81170142 0x14042ff427383fe 0xafe0c984b101ee 0x14b4160c71d0a81) (w 0x7fc239855f057e 0x15542e9817685bf 0x1a120bbc4d3099e 0x88c278810d0346)) (q (w 0xb7c0bb815105ba 0x163c2c5855f057e 0xf8c239846f0b0e 0xd842fd84c50982) (w 0xb1c161829308be 0x28414c81ff04e6 0x64c0ac813f022e 0xf9c04b859082ef))) (q (q (w 0x1a441a9869308da 0x25e0c983f9099a 0x19ec11d83c50e01 0x20542c3809708be) (w 0x28408b819307f2 0x20f204bc15902ee 0x126c09a88c30eb6 0x5660c984f30866)) (q (w 0xe742af81a71215 0x11cc236859105ce 0x2842c3858d0b16 0x64c22f82310ae2) (w 0x8ec22f815908de 0x45c1648193058a 0x157c346851482ef 0x7cc118c5890447)))) (q (q (q (w 0x11cc2c881c10222 0x1014216846d0936 0x117c050858702ee 0x45c16482c50476) (w 0x1e220bbc2cb0326 0x11b4102857107e6 0x20f2102c1e308e6 0x60a139c49b085a)) (q (w 0x15540eb80118022 0x5dc1398473040a 0x11bc22f809702b2 0x45c16482c50476) (w 0x1a4c34141598326 0x25c08b819302b2 0xf3409a843a82b3 0x100c1e5873e82ef))) (q (q (w 0x22f421c86770876 0xafe0e0811084e7 0x130a164c1930ff2 0xb76139842f0932) (w 0x15c402f829b0a81 0xef4103818905bf 0x44439084730376 0x10d42028403033a)) (q (w 0x161c16482dd0bfa 0x64c0508273012e 0x6ee08b815902ee 0x4440ca81430aa9) (w 0x11bc23084bb0f12 0xfe4217849b08e6 0x64c23683f1080a 0xb8e3fc811085bb))))) (q (q (q (q (w 0xbbe0c984c70656 0x1cec34182830516 0x10d437983a3079a 0x11b416e8815078a) (w 0x64c0ac82730376 0x56604b81170142 0xdc01180270565 0x126c25e84b902e2)) (q (w 0xd94390860504c6 0x8e236839906ce 0x5e401184730665 0x11b40ac81ff012e) (w 0x161a011c193022e 0x11cc19987dd05be 0x1c84302824908de 0xe641b280970046))) (q (q (w 0x11b4050815903fe 0xfa2011c193022e 0x25c01184010d26 0x15c2011c193022e) (w 0x11543c4855f02f6 0xf4424d8473097a 0x8c08885870c0a 0x45c2368591012e)) (q (w 0x5640ff83990326 0x13341a440238142 0x126c23783d304e2 0x2dc011810d08c2) (w 0x45c050846d0b22 0x7fc0c9839906a6 0x7442aa402382b2 0x164405b8310806f)))) (q (q (q (w 0x9bc236808d047a 0x7cc09d813d0a2a 0x2842c38023022e 0x7fc1cc81930c0a) (w 0x4bc01b40b782b2 0x78c04b84d30b16 0x234237855f0046 0x68c0f881050a2a)) (q (w 0x45c2af80b70222 0x2842c3802306ce 0x5640ff83990326 0x7a40f68110816f) (w 0x2de0118117016e 0xb02097c473022d 0x4bc2af81f501f6 0xd9c05085870a5a))) (q (q (w 0x5640ff81930732 0x2dc085810f0046 0x38c32985fe8047 0x13142af8591041e) (w 0x3dc2a0847308da 0xd8408b845f0962 0xa6401182930326 0x1dba05bc15903fe)) (q (w 0x3c42b8820d00e2 0x15041a880bd0186 0x9c415482e70e3a 0x13142af83ef0b22) (w 0x11cc349846d0e4a 0x45c22f8097099a 0xb0c149819306c2 0x161c0ff82990046))))))) (q (q (q (q (q (q (w 0x2dc29681590142 0x25e0f8849a8047 0x2de2e1833b03fd 0x38e31981770591) (w 0x8c0c98773016d 0x45e1c28514816f 0x1cc42a082e90b0e 0x284269805700aa)) (q (w 0x64c302803d0046 0x15631982cb016e 0x10e2097c2e70a21 0x100c14b80ff006a) (w 0xd6302823b0686 0x11f42c8812f0abd 0xcdc2c3851508ea 0x8c18e8055006a))) (q (q (w 0x64c15980a10de6 0xd631982cb016e 0xcd4379890f0475 0x19d401a40558596) (w 0x164209dc0a1016e 0x11cc05085870462 0x15409d82c50672 0x28401180b7006a)) (q (w 0xd601a846d0326 0xcd43ca82990525 0x170c01181ff0142 0xd42e1846f006a) (w 0x1561ce818a806b 0x1644173839d0e95 0x7fc25a828d0dfe 0x2842c38193099a)))) (q (q (q (w 0x2dc01180350c0e 0xf3411684ca8277 0x100c1398435092e 0x8c0508193058a) (w 0x64c21884c0827b 0xbf405082830e76 0x2dc303813d0476 0x50a0acc023006a)) (q (w 0x56421b83f108da 0x87c1108111079a 0x9c0c980df043a 0xa0c00180a1044e) (w 0x5cc09e823b05fe 0x8c01a80b70c0e 0x4f419c84b50212 0xd4303858b0276))) (q (q (w 0xf640b980b70046 0xd54165873c804f 0x9c084c6330b86 0x2dc050819307b2) (w 0xcd40ff4027806a 0x9ec3cf823b0b86 0xd405b80230326 0x21a400b88b08277)) (q (w 0x26426687eb1026 0xa3437f859105ce 0xcfc3de84b50a2a 0x9c418e819303fe) (w 0xd430380a10b0e 0x9c2aa80b70046 0xa0a04cc13b0b1a 0x2840c9873b0f76))))) (q (q (q (q (w 0x2dc01180350c0e 0x1f7209ec0990276 0xa0c001803308e6 0x26409e82c50552) (w 0x16340138555006a 0x64c09d81090276 0x9e01a80b70142 0x9c04cc46f0c65)) (q (w 0x31429e85408213 0x11f4369413d8186 0x21a20a1c193098a 0x161c2b882e7027a) (w 0x50e266843f0286 0x50c0acc4750b21 0xa0c00380330062 0x8e417e82fb0276))) (q (q (w 0xd413880230142 0x64a003c109004e 0x44209dc5c30e62 0xf2409d81910656) (w 0x181c1468439086a 0x170c1a182cb05d2 0x2dc01180a10326 0x1c0848027006a)) (q (w 0x161a003c02708de 0x1454060802386e6 0xe64197852d0a82 0x1c081810101fa) (w 0xd0c032824c804f 0x8d411c84030872 0x2863578504806b 0x98405bc0650bbd)))) (q (q (q (w 0x1452084c23b05ae 0x161c2b880c506e6 0x42417e84c5042e 0xc5c05084050222) (w 0x170c2a0819b006a 0x3f41cc8193004e 0xa0a013c0070206 0x8dc11c873b0f3e)) (q (w 0x170c0c9864f0f36 0x192201ac0270732 0xd41a18261016e 0xe640c985c30c9e) (w 0x9e01380070206 0x150428a872d0b0d 0x40c013832f0a5a 0x134c1cc80fd0202))) (q (q (w 0xcc44384027800e 0x100c1f884cf099a 0x16342368591073a 0xbbc237858b07f2) (w 0x1c0ff88dd0326 0x9ca01ac0270c66 0xd424d842f08e2 0x44444c84c501c6)) (q (w 0x7fc46e82ef080a 0x64c00380270c66 0xb3c16681fe804f 0x81424d4035800e) (w 0xfe425f842f04ee 0x226423781970aaa 0xd413981990222 0x7fc00388dd0326)))))) (q (q (q (q (q (w 0x55c34140a18c66 0x1cec14583a30506 0x205442186f308da 0x65c088846f0142) (w 0x9c0c982730332 0x1c0ff88dd006a 0x28631984710c66 0x64c20187730475)) (q (w 0xd401380a105f6 0x7fc05087d503fe 0xad2050c0350c66 0x2de21c876700ca) (w 0x1c8412280950ae1 0x1dcc05b83f906ca 0x9c05080070c0a 0x22d204ac193006a))) (q (q (w 0xd4c2c3809506fa 0x1941598271048a 0xfe43908263117e 0x28430280b706ca) (w 0x64c0038035004e 0x96c03282b310b2 0x12fc3908263117e 0x181407e80b707f2)) (q (w 0x2841b38365000e 0x1960c98035004e 0x170a011c0230a29 0x8c032809588e2) (w 0x40c07e85410182 0x9c05083670a5a 0x1e01a80070326 0x1612011c2630e41)))) (q (q (q (w 0x133c1d44027800e 0x6a42244035873a 0x63a032c4cd05d6 0x19435081450282) (w 0x90c25884cf099a 0x7fc2108193006a 0xf041ed839d004e 0xcc41428403086a)) (q (w 0x13341ce83f50b0e 0x7fc18e8193099e 0x22d401382750c66 0xd62c5858d0c66) (w 0x64c01a84930bf9 0x57201ac1ff0c66 0x7fc3198435092e 0x2861fa88b480cb))) (q (q (w 0x161c0138633063a 0x15c403284030662 0x18cc0c9858b006a 0xd6319846f03fe) (w 0xe7426784cd115d 0x38e00388f080cb 0x1eda084c9230b19 0x7fc0c983410862)) (q (w 0x162a09dc0350c66 0x133c491414188de 0x1e7c2c682b9004e 0xd40ff819305a6) (w 0x125c3bf81088287 0x50c16d82910982 0x1c0c984cf0276 0xae401381ff0c66))))) (q (q (q (q (w 0x42601a82650682 0x9c18e83f50281 0x11b42c883290b0e 0x18cc0ff80351096) (w 0x38e08480e30277 0x6440ca88490221 0x4260ff86330326 0x133c0c2803d0541)) (q (w 0x16341ce82750366 0x42421b84970d22 0xa442c880990b16 0x155409d82db08da) (w 0xae41a0826501c6 0x18cc0ff8027006a 0x1c0c984cf099a 0x1fb2071c397006b))) (q (q (w 0x157a084c4530d2a 0xc3c09dc515011a 0x11e42c582410287 0x9c19b831d08ea) (w 0x51601a83270b0e 0x55e432847d0275 0x9c1fa858b066e 0x164418e83270b0e)) (q (w 0x162a0a2c035028a 0xd418e831710f2 0x1dda0aec0070b0a 0x55c2c3417186ca) (w 0x5c40ae831705d2 0xd42c8831d0326 0x57601a84b502af 0x64c0ae83650f75)))) (q (q (q (w 0x55e01a815701c6 0x5140c983a7011d 0x38c0ab843f116a 0xf24171414584d2) (w 0xcac07181450b16 0x38c21a8193098e 0xc7409480d681c7 0x161c2af80070b0a)) (q (w 0x11e401a8157062e 0x100c01a82e90a2a 0x38e0ab819301c6 0x50a094c47502ad) (w 0x10d20a1c58708f2 0x9040a141458972 0xcf42c381290b16 0x16140718605065a))) (q (q (w 0xc74003819302ae 0x11bc2e140e3806a 0x2842c5412981c6 0xcbc2c3831d0252) (w 0x9c01a80e30b86 0x28609d8864806b 0x134c081872d0a29 0x38e0ff81010a5a)) (q (w 0x1424077c0c101dd 0x3fc08b412981c6 0x7fc26981290a5a 0x1ad407185090082) (w 0x4ec18840e38b86 0x11bc37e847301f6 0x11b42c882e7000e 0x170c0ff80e30a82)))))))) (q (q (q (q (q (q (q (w 0xa7a04ac0950b0e 0xa82071c4cf0482 0x2512021c5550086 0x163413a8035099e) (w 0xdfa042c58d010a 0x8400084fb06b6 0xc6c05380ab0012 0xb8411e8243047e)) (q (w 0x3dc29682eb05ca 0x2142c680350c66 0x5c43e5847b0b16 0x18bc21f84710c66) (w 0x161c0c98007012a 0x1ba401b400185ce 0x21c05380ab0012 0x251a010c55f09a6))) (q (q (w 0x8418d80f1047a 0x11fc23d87d90b16 0x161c09e857101f6 0x10fc01a84cf0c66) (w 0x5144224021817a 0xde22f848f09a2 0x41a386b50041 0xa02000c2e105ce)) (q (w 0x117426181bd0dca 0x20342aa81d50222 0x10d42af83c1079e 0x161c2c5824108f2) (w 0x211430284770d5e 0x1644267870909a2 0x22d43198193006a 0x20a010c0950002)))) (q (q (q (w 0xc14084806d0dae 0x73a036c36108b6 0x11e442883090fb2 0x4240d284d30286) (w 0x211425c82e1060e 0x3ec1fc830700da 0xd4319859101ee 0x445a81930042)) (q (w 0x35a010c09505c2 0x42c880210482 0x8423b85868043 0x10da000c0010b22) (w 0x20b4177402182ce 0xf9c3e582890516 0x1b631980070326 0x9040b3843d0751))) (q (q (w 0x131c19585870222 0xe740c984cf08e2 0x10fc1d1806d0b1a 0x18cc45a80990b16) (w 0x1b442c34083812a 0xae4055c471010b 0x1b42c6858b0106 0x22d421f80990746)) (q (w 0x162a041c0950c66 0xe8c036858d0156 0x18cc45a843f0132 0xae421a40ab812a) (w 0x18cc04183cd0156 0x163413a8063012a 0xe8c00084cd00da 0x18cc45a843f0132))))) (q (q (q (q (w 0x140c2c64063812a 0x162c03183f107f2 0x133431988b50132 0x18e04a8193099e) (w 0x11bc1f880650b15 0x23446d4065916a 0x11cc23885690b52 0x1942dc80fb0a3e)) (q (w 0x4031846f07f2 0x252032c193012a 0x64c0318035006e 0x1b609a8110806f) (w 0x230c26184370042 0xd40c980370936 0x1c2a010c065012a 0x194010848f0796))) (q (q (w 0x860c9809500c6 0x18141ca872f01b9 0x400384cd06a6 0x10fc0318193012a) (w 0x4fc42d8508806f 0x133c26683df0542 0x9d4032c06301fa 0xae4218858d07e2)) (q (w 0xdc1cc86910982 0x64c01a809500c6 0x1f2c02a858c806f 0x400383a70746) (w 0x254031843f02e2 0xdc22a80210326 0x654021850880ab 0x86c08883c9086e)))) (q (q (q (w 0x3f4267813d0ae2 0x9d40318193012a 0x133441e83510b1a 0x9d402a858b0002) (w 0x118c16a82b90b1a 0xdc031809509a2 0x10c403240438326 0x163413a804307e2)) (q (w 0x1812021c0950572 0x1961cc84b90d5e 0x19402187350f95 0x1c26680550b16) (w 0x10fc0b880350002 0x64c04a80630042 0x564010c03708aa 0xae423b8084806f))) (q (q (w 0x164403180350732 0xdc2c6858b0042 0x9d443585868087 0x1634021835308ee) (w 0x842c88001099a 0xe6c38285868003 0xd941e087cb08ee 0xfe438488450f1e)) (q (w 0x164401b858b0002 0x25400384cf0042 0x60318193006a 0x8630283950e5d) (w 0x8429684d70b19 0x1504003835306ce 0x64c04a86330002 0xe6416c807c800f)))))) (q (q (q (q (q (w 0x18cc2698477000e 0x14540448035012a 0x1e00085410abe 0x14b400080ef0a81) (w 0x18cc08180ff0a12 0xdc23f8006806f 0x145407f852c800f 0x3a43fe808b006f)) (q (w 0x42a0863309a6 0x1ed2003c0070b0e 0x1a42b8803b004a 0x9b425f858d112a) (w 0x10e445e83530c0a 0x4040cb83990876 0x1042aa850905b2 0x1504003803d008a))) (q (q (w 0x25401a81930c66 0x1a4c1f340078002 0x38a012c8cf07f2 0x904012858d04ea) (w 0x64c15c846f0b16 0x1642012c095000e 0xf042c6846d0e72 0x19dc21d88bd0b16)) (q (w 0x65c0038193004a 0x1042aa8509012a 0x960008541008a 0x9601286b5000d) (w 0x157a01ac3cb0875 0x15042398025045e 0x11c42c380070002 0x24ec000c027000e)))) (q (q (q (w 0x155444984e0800f 0x9e00084e0804b 0x143c33e837d0afd 0x3440486290a82) (w 0x5fc15a8811002e 0x44442185870b9e 0xa0c11d86830606 0xa2c1a9875d0ff2)) (q (w 0x130426182710e76 0x123c24a842f0de6 0x11cc23683cb079a 0x3623882730d26) (w 0x415681890049 0x143c074803d0566 0xef423688ab0a82 0x1d340f88721021a))) (q (q (w 0x100c0da83f308e6 0x11c413985fd086a 0xee230800d0936 0xacc3ab80b10505) (w 0x17c027819c8087 0x7c4262803b0086 0x434230849b0382 0x17f4238827308e6)) (q (w 0x3421a8403080a 0x188402f80248077 0x65408840438002 0x13844498555008b) (w 0x9cc202846d1156 0x11cc00085ed08e2 0x1f7430f8024809f 0x10c15982830006))))) (q (q (q (q (w 0x100c0da803b009e 0x342fe84351156 0x11cc236800104e6 0x24c2006c46f08e2) (w 0xc2c00340258002 0x44988588800f 0x1a01dc00d0596 0xbc1a9869108da)) (q (w 0x34237803b1172 0x3620a85ae800f 0x1c1a01dc3f91079 0x1612021c3e70512) (w 0xbc2704007800e 0x12841c3404f8002 0x18e1e4843a80ab 0x6da009c01304a9))) (q (q (w 0x48c46c406580f2 0x10ec15583be80d3 0x1aec261407d830e 0x5443414083842e) (w 0xefc12f8012810b 0xf2408e8063030e 0x18e20c84e08027 0x1c5a044c41d09c1)) (q (w 0x153a045c8ab0c7a 0x2562a1854b0296 0x8a04cc7670c09 0xc4c2864023846a) (w 0xa2c39e40ab88f6 0xa2c15740b18de6 0x37618b86b281af 0x53c37484750d45)))) (q (q (q (w 0x10cc09983d681c7 0x1f72077c46f077e 0xe3a08bc05f0fc2 0x43a041298002) (w 0x4d61fc86268267 0x4f61a988f90699 0xbc000863709c1 0x42c20286448287)) (q (w 0x52e12583be828b 0x227a0abc1950fe9 0x1e7c003415d8646 0x5e618f87b082ef) (w 0x5ee13e815307dd 0x17f20c5c31f06f5 0x178a0c7c8bd0272 0x4b60a88185025a))) (q (q (w 0xee45e86310075 0xe220c2c07511ed 0x554413402d805a 0x64e14a80f082ab) (w 0x13820ccc4a709c1 0x40cc41a98aae 0x6ce0a883e88333 0x6d60f287ab0e05)) (q (w 0x18e20ddc23d1299 0x2b43a2885502a6 0xb9c44040ad80be 0x11fc2c381cf89e2) (w 0x78e21881a283a3 0xcca0f2c3cf1069 0x231c37841e9821e 0x7c61e6843a83db))))))) (q (q (q (q (q (q (w 0x175a0f9c31f0915 0x99c01141f58472 0x11e27580468047 0x7ea0ffc2cb0c05) (w 0x409541fb8952 0x2ae23880aa8257 0x2da102c05f1031 0x65400940b7859e)) (q (w 0x89e267829c8027 0x152116c02f11e5 0x120c0234055882e 0x8c60b68408808f) (w 0x152a04ec09d0451 0x1a0409642298956 0x8ee36b81108473 0x10d211cc2390fdd))) (q (q (w 0xfec0218439122a 0x8743ba423f902e 0x150c06285728487 0x8fe11f87ca8497) (w 0x1614284888f0ae1 0x11dc253424d8a82 0x96e3bd818884ab 0x1382015c2cb0055)) (q (w 0x23a415a425f8616 0x163c207858a84cb 0x33c00c800884cf 0x21d421b426d8bc6) (w 0x9be02f86870c22 0x3be1f2817d01dd 0x3bc0c483b907d1 0xed4176826f0862)))) (q (q (q (w 0x1ee2077c05f0fd6 0x7c20bec2fb0682 0x11b425341f1832a 0x9ce091818884df) (w 0x161a13ac41d009d 0x103c482427788f6 0x4f2140c5490cbe 0x99209ec4d506ce)) (q (w 0x11e42e685cb0646 0x1dac129426588e6 0x1dac28f425384fe 0x147429084150c0a) (w 0x18a4430857a850b 0x1de41a681050186 0x224c29a87570aaa 0x98c3b385fd097e))) (q (q (w 0x94c16586050492 0x13541b0836706a6 0x2ce059830704e2 0x45c06181510af9) (w 0xab41248265069a 0x14dc09e854d054e 0x17bc2cf85570c0a 0x13541b383530166)) (q (w 0x3ec2a640b384e2 0x3041a6413d827a 0x17f414085350493 0x3ec30282630ece) (w 0xa1409e82530596 0xd9c1a983070166 0x1722059c27109aa 0x181412282630bfa))))) (q (q (q (q (w 0x11dc1d1413d8596 0x4f413f85970f96 0x2ce1b284210166 0x99a124c2490a91) (w 0x1ff42a640b38166 0x13741b382538a6e 0x2cc2ec805f007a 0x996302859f0aae)) (q (w 0x18ec23c84f50acd 0x169c2a480c10696 0x17c132840f0a66 0x155c30285d9048a) (w 0x13541b383530b3e 0x1ff414040c18166 0x224c29a85550d8e 0x181440887670bfa))) (q (q (w 0x4f41598307007a 0x13741b382cb0dde 0x262059c0c10166 0x30405985f707f2) (w 0x1e4422586828133 0x6743c681670cba 0xb2c0c788bd0fd6 0x135412485328167)) (q (w 0x15041a982568183 0x5fc0c881110106 0x2cc060841d0aaa 0x9c43028177016e) (w 0xad445e818f07f2 0xa6416587210632 0xd941b38353104a 0x103c12940b38132)))) (q (q (q (w 0x13741b383530182 0xabc13885570fd6 0x181416382b5007a 0x266059859f0132) (w 0xd32059c0030cad 0x5d427040b78186 0x82c0c282068183 0x6160ca88b2827b)) (q (w 0x13a060c0010181 0x17ba124c7851156 0x131c202824908fa 0x662124c21b0f0a) (w 0x11f404c8253805e 0xc5a124c4790492 0x70c07641f583ea 0xcd419d87b281db))) (q (q (w 0x95e1b488ba8387 0x1592132c4e70965 0x64059427f923a 0x2ce02f81890fba) (w 0x1a5a140c5fd0b1d 0x163c21184e10882 0x115c1e085950bfa 0xbc0008663091a)) (q (w 0x41c782b9064a 0x157c2c98515064a 0x5fc2aa42858fb2 0xa2e36086de8513) (w 0x672148c81f09c1 0x1f32149c8bd031e 0x209402742958be6 0xa76192848a852f)))))) (q (q (q (q (q (w 0xa061e083c30501 0x1f2a14fc2750b15 0x5ba150c3f90eb2 0x1c320b7c2cd0596) (w 0xaae01782a78002 0x99a0cfc31f033d 0xb3c12982af88fa 0x94e004804b056a)) (q (w 0x99c20e87e90aa9 0xbc02581990b16 0x2412982510032 0x2242c5404b88f2) (w 0x66618f874e8113 0x18e000802f00c5 0x1552129c6350b1a 0x94e00482530bc2))) (q (q (w 0x3142a080a90db1 0xb9c43942c1817a 0x9c435f82c106a2 0x19ba160c0090ae2) (w 0x164a161c35306ae 0x12bc0bc82e7116a 0x68c37785890586 0xaba161c0011226)) (q (w 0xbc27082c3032a 0x1740c385710002 0x2408f88d90292 0x1ea0a4c2c104a6) (w 0x3dc28a858908f2 0x18a411e80d501e6 0x1ee00480a905da 0xb0403d81490a81)))) (q (q (q (w 0x4044407b8d7e 0x1afc23e802f0aaa 0x11f4044407b80f6 0xbc2aa8479094e) (w 0x1744a440898002 0x12c03d80090112 0x11f412f404b8b0e 0x12c0ba8001005e)) (q (w 0x147407f85328097 0x226002804a80f7 0x3c33840d58006 0x6e623c81b88293) (w 0x782129c67b0a19 0xc2f041b98372 0xb0613e87c884bf 0x15e00180570d49))) (q (q (w 0x1f6a161c41f009d 0x1b22163c7cd1006 0x102c1f442c9821a 0xb4e0498276859b) (w 0x544166888b10fd 0x22f43b0829285ab 0x1fe432e42d787f2 0x65403e42938526)) (q (w 0x178a03ec3c9023a 0x20fa007c015001e 0x9240f440158772 0xcc32b4249828e) (w 0x4840234033856e 0x21bc15a4121823e 0xeec1f742d9830e 0xb6421d42db85da))))) (q (q (q (q (w 0x39e01780e685b3 0xefa0b4c24702d1 0x23241f54247885e 0x10e41d882d10596) (w 0x10bc3f942d1886e 0xb7e20d804e85bb 0x14b2170c2350e3d 0x108415740c38186)) (q (w 0xb8e23b8590855f 0x168205bc35d016d 0xf72020c50b0082 0x161a03ac075089a) (w 0xb2c15942eb89ea 0x8dc131825285db 0xa3418c425387aa 0x401786e285df))) (q (q (w 0xbe625085d085e3 0x58a17dc7a30b21 0x4148416386ca 0xbf623e88248523) (w 0x208a0ecc19103b1 0x18ac2c842ff8002 0xc1600086ca8607 0x16420d7c1af0b21)) (q (w 0x10fc1d24307873e 0xc3e22785908613 0x6da188c4510b21 0x43d841b7887e) (w 0xc5600084888627 0x120218cc00110d9 0x10fc1d14321887e 0xc9e3848590864b)))) (q (q (q (w 0x19e2194c0010e1d 0x425b432d8002 0xcc621f86e8865f 0xbca092c43f0249) (w 0xbdc2c842f3887e 0xcce000842a85ef 0x197219ac64b0b21 0x11642c84337887e)) (q (w 0xcee21f882a8673 0x16ca19ec43f08d1 0x10fc251433f887e 0xd1e00085068687) (w 0x242051c0010145 0x10fc0b84091887e 0xd2627b859082e3 0x16421a6c43f0f11))) (q (q (w 0x10fc01041098212 0xd5600083788043 0x25202ac00100a9 0x40bc4095887e) (w 0xd6621f84a682f3 0x1dc21adc43f08c9 0x10fc455435d887e 0x7a621f81e886c3)) (q (w 0x1642045c43f0115 0x95c2c842438486 0xd9600085dc84af 0x6a21b4c0011265) (w 0x10fc14940018002 0xa4e14a85908353 0x19214ac43f124d 0x10fc1244065887e))))))))) (q (q (q (q (q (q (q (q (w 0xb6e21f82da8493 0xdc6001824f0ca9 0xdc41b9c5f7004d 0xbc23d80590bc6) (w 0xb8a1bcc2e306b2 0x19c0f1437b8556 0x1fbc0d987eb0d36 0x17dc1bd437d8d0e)) (q (w 0x6408d837d06e2 0xc23d862f06f2 0x167c013401980b2 0x34400c862286e3) (w 0x6600c800886f3 0x29c1bc86290169 0x11ec2fb40b58032 0x9c05383790c52))) (q (q (w 0x95400c802f016a 0x187402980e28033 0x661bc80190bea 0xc02981530fb9) (w 0x2d641282fe814f 0x218a071c3290ac1 0xbfe26384c50806 0x15a20fec0c503f9)) (q (w 0x10342b540e381c6 0xd4c18943798ad2 0xd7e1af887686f7 0xd20e0c1c103ed) (w 0x5640a24035832e 0xa6424b8006828b 0xcda0fbc5f7086e 0x86c19d437d8442)))) (q (q (q (w 0x59c0a2433b821e 0xc941508372828b 0x884202833906b2 0xbc23780070532) (w 0x20541b9437f8c1a 0xd040b5875d0f3e 0xd64306836b06fe 0x8842028339005e)) (q (w 0x3021a0c37d02d7 0x1554449836b805e 0xd040ac816b03aa 0xa7c10386be82d7) (w 0x1554341830f0606 0x5ac01d81911226 0xd04261810b021e 0x420b5c4050442))) (q (q (w 0x1a085c10b028e 0x20fc0fb84390f2e 0x10742aa81911002 0xc942c584050836) (w 0x1f5c2aa41f78556 0x15c406186528443 0x11bc19b833b041e 0x30e0b5840503ee)) (q (w 0xae40b5890d0631 0x7de2c484050872 0xce414781590561 0xc041b780c30f32) (w 0x7dc0b384c70986 0x9a0fbc16b080a 0x1afc0fb802f0132 0xa3e0fc80c302b2))))) (q (q (q (q (w 0x10141478145098d 0x15c20a2c0c3116a 0xa0418a428f91de 0x130c22a858b0182) (w 0x1abc04c85710436 0xbc0a2828f0c0a 0x7dc202832709a2 0x14642a040c18186)) (q (w 0x1adc08180fb0a12 0x15540b5852d0182 0xa3c30286af03aa 0x22d40a2832709a2) (w 0x101401781f70186 0x30606188b50b26 0xaaa061c4a906d1 0x167415341458822))) (q (q (w 0x161c097851a82d7 0x148c432412f8aca 0xa06068833083ef 0x64a139c05904e5) (w 0x64e06787f70302 0xa3e14080090d16 0x33c153c7d10221 0x48c14743038012)) (q (w 0x163a147c47d023a 0x6540a2c585028a 0x17c0a887f7110e 0x5442f182730012) (w 0xa3c23e82810c32 0xce6022859c862b 0x85c10481ad0011 0x5ae009816a8677)))) (q (q (q (w 0xcec02f83090222 0xa0401780590c46 0xce4013434188fa 0xd8401782170673) (w 0xda61478187062a 0x91a022c0450679 0x6fc19d84c3002e 0x91e18480f10412)) (q (w 0x91c045c0bd0115 0x6fc0458208848f 0xda40228247080e 0xc541a081870502) (w 0x11f42c3828f08de 0x10cc09c83d6808b 0x22e3288251077e 0x3c404381bb0ca9))) (q (q (w 0x22c3d78139819e 0xd040c48187008a 0x11bc14783150612 0x155423e85870502) (w 0xa0402f8138808b 0x20e4091808a8273 0x11bc18481390012 0xb52045c47d0502)) (q (w 0x9cc08b83b901de 0x11f402f81510bc6 0x5aa045c5870116 0x156a077c309005e) (w 0x44208bc36111aa 0x69408b81ad01de 0x11bc2c986230412 0x22c0c181510b0e)))))) (q (q (q (q (q (w 0x3be0298059008a 0x3bc0bf805903cd 0x148c1a3812e81df 0x1f4411280f701e6) (w 0x22c23e846f0c4a 0x3bc0268059008a 0xbc1b08290809b 0x22c026815101df)) (q (w 0x164181404d808a 0x45e0c0811d00a6 0x132097c1cd0b29 0x9cc311404d822e) (w 0x207c0a887cf058e 0x8540de8359004e 0x61a08bc08b005e 0x4b408e83610672))) (q (q (w 0xbc04581170222 0x4761b0804e822f 0x5540c982730011 0x47409cc1510bc6) (w 0x44209cc139103e 0x4e20aac59d0026 0x114026808b022e 0x1652026c555008b)) (q (w 0x9d42a4408b8d86 0x4e62dd804e822f 0x15c2006c00d0b59 0x15d4186408b8116) (w 0x9e300802682d7 0xe620bfc35704c9 0x12e41cc419382c6 0x6f610a88a08377)))) (q (q (q (w 0x54409683ab054d 0x7363448564837f 0x20f3c31f0c8d 0x24c432400182e6) (w 0x9961508754848f 0x8fa140c5f7009d 0x2f40df423f84ca 0xa3e11784f5007a)) (q (w 0x53610c814d0699 0x13a10cc02f06e1 0xbc07242918bde 0x3a601780e881cb) (w 0xca2150c02f09c5 0xbc33942a7805e 0xc0e0178896858f 0xd9202ac02f00a9))) (q (q (w 0xbc182430d805e 0x38e01780e2860b 0x9a061c02f0185 0xbc0004027805e) (w 0xbe2ce804e8003 0x5320e1c4710385 0x9b40df414d821e 0x5600a81d884db)) (q (w 0x1120aac1550bed 0x13d41bc40458032 0x10340274315809e 0xce6137804e8653) (w 0xb0a19dc8890a41 0x237c155433d86b2 0x12602487e88683 0x11f402e88250555))))) (q (q (q (q (w 0x1b40dc434790e6 0x103c2c7406d830e 0x40c08080bf009e 0x63403682c901fa) (w 0x11f40c380050006 0xd1c2f1847f0b0e 0x2fe08f887306b2 0x10e16584310085)) (q (w 0x6e13582610035 0x6c41080f10499 0x10c0248235046e 0x21cc0c3847d064a) (w 0x47c1a380bf0bc6 0x6c00f881a8037 0xc0c6806d021a 0x2fc23f847d0092))) (q (q (w 0x47c1a385e3000a 0x1aac1f182b08037 0x3ec126401f85da 0x10c00f80490036) (w 0x11f42398187064a 0x62405f85e310e6 0x7c1328347023e 0x1b40c381890086)) (q (w 0x11f41928003031a 0x1405f887308e6 0x6e08f83470bc6 0x14001804b05f9) (w 0x10e488804e803f 0x6c057801f0555 0x13d413b401b90e6 0x12624e804e803f)))) (q (q (q (w 0xbfa057c1a70d31 0x15c205fc21f0eba 0x21040274187818a 0x93620982aa8373) (w 0xba130c47b0681 0x18d4027402f86b2 0x9ae24f855484cb 0x155217ec0510aa9)) (q (w 0x1afc0274197832e 0xe2c45182b4868f 0x115c0f943658572 0x8f611e815c86d3) (w 0x15521b7c1910aa9 0xeac2aa4147828e 0x4b6096855486e3 0x1502147c28f0aa9))) (q (q (w 0x8fa142c589050a 0x6fc2aa4307860e 0x162c25082de837f 0x168216fc5850b2a) (w 0x15442e8805580aa 0xddc2bb43738b8e 0x7c60f8855486ef 0x161a1bcc57506ed)) (q (w 0x32c0de437d848e 0x6ae2ba81aa837b 0xc362a4830d0a99 0x171a006c00d009d) (w 0x42a1bfc5bf082a 0x1bc2c3410b8322 0x15ac207856680df 0x6ae0d585768323))))))) (q (q (q (q (q (q (w 0x13a1c2c267009d 0xc1c0134387914a 0x9e155829904ca 0x10601e87e90081) (w 0x1d7c092810d0339 0xfe419b803b108e 0x4441a9832a821b 0x30411383f9030a)) (q (w 0xa642af8589103e 0x31420f855509aa 0x496013847d0ae2 0x16242ca8357044d) (w 0x13542b880c5024a 0x843aa4125804e 0x157c0c280c10222 0x155420b82990b1a))) (q (q (w 0xda010c027083e 0x1654013c0af0426 0x15c401085930abe 0x860ac812508fa) (w 0x384125801f0ac1 0x3fc181401f8042 0x164c18f837c8043 0xde23d855f0b12)) (q (w 0x1abc3cf86050d65 0x161c01b82cb02e2 0x11f400f83f908f6 0x161c049816a806f) (w 0xe040108512815f 0x2bc1658193063a 0x11ec2c382e70126 0xdc23e801f0aba)))) (q (q (q (w 0x16d42ac856c8043 0x49618f827e815f 0x8ac01e819f1105 0x38409282470aca) (w 0x2be05782e7018a 0x64c18e82470abd 0x11ec2c380af0596 0x11f400f80370042)) (q (w 0x3fc1bc401f86b2 0x24c3a985130a56 0x11ec2c382e7065a 0x16042ae858308ae) (w 0x161a00fc47d003e 0xde23d80218536 0x1c8200fc47d003e 0x7c0ac40af81ae))) (q (q (w 0x35e30781cc803f 0x13a070c31f04ed 0x15c41ac8037055e 0x7e0ac801f0b1e) (w 0x78201bc3290b19 0xc9411f412581da 0x1a0c09f81fc82d7 0x64e0d3832506b2)) (q (w 0xd4c03686d70249 0xb9c4328711010e 0x1402e8587063e 0x314023812108fe) (w 0x4862f7811c818b 0x1aca092c37f0239 0xba405d419d8132 0x3140ce85888177))))) (q (q (q (q (w 0x166c3cf81930abe 0x209418584fd0122 0x15c400f83250086 0xe142ca89110b26) (w 0x8ca062c01f1222 0xc64189828704ba 0xd2c10882e502fe 0x11fc2af81a703f6)) (q (w 0x15c41ab88fd0b0e 0x103c20a84571222 0x164c06281870b16 0xd420c9c01f0086) (w 0xf4176827109be 0x16240c3891101ce 0x7c13388250326 0x9c2af41878086))) (q (q (w 0x3142c98571030e 0x16b2013c1930b12 0x98c158407b80f6 0x1552062c3f90bfa) (w 0x229c2aa418784be 0x1c8c36a82ec8327 0xc9c422419d8596 0x9a4047419f8132)) (q (w 0xc9c0cf84d10f1e 0x21cc010408f87f2 0x86013857105c6 0x1a0c36d81610075) (w 0x84c29840278b9e 0x1f8c3ee403b8b6e 0x14416c4161856e 0x9d42b34051859e)))) (q (q (q (w 0x7360c8804e833f 0x13a0fdc3610501 0x1b1c2aa41fd9236 0x576120815c8423) (w 0x89e18f837b0ea9 0x7f2115c68d0a49 0x7f62a68549081e 0x155208cc1190aa9)) (q (w 0x5442aa415382a6 0x47e08f855482a3 0x155202ec05d0aa9 0x46c2aa41238246) (w 0x16602c85548237 0x15520c1c1830aa9 0x5cc0ad4195832a 0x6260c4855482b7))) (q (q (w 0x155a0a7c14f0aa9 0x14c2aa423382e6 0x6060c0855480a7 0x155202fc05f0aa9) (w 0x1a742aa42418d36 0x6860d08554848f 0x1552125c69f0aa9 0x1f742aa425d876a)) (q (w 0x98e32a855484bf 0x1552134c3310aa9 0x1ed42aa41d583aa 0x9fe417855484ef) (w 0x1552143c83b0aa9 0x1d242aa418d831a 0x75e0eb85548537 0x1552157c7ef0aa9)))))) (q (q (q (q (q (w 0xcd42aa42cf907e 0xb962f1855485b3 0x1552183c6290aa9 0x1fac2aa43278f26) (w 0x81610285548653 0x1552195c8910aa9 0x5cc048432d925a 0xcc61c685548123)) (q (w 0x9a19ac3ed0aa9 0x5cc093402782e6 0xcde42a8554824f 0x19aa1a5c4f90aa9) (w 0x1fcc2aa435182e6 0x7760ee855486f3 0x15521bdc8e10aa9 0x1f342aa437d8fb6))) (q (q (w 0x6ce0d9855486ff 0x15520f7c1ef0aa9 0x4c2aa4085810a 0x5ee0bd85548027) (w 0x1552008c0110aa9 0x55c2aa4135826a 0x1a6034855482af 0x15521c0c6870aa9)) (q (w 0x2b42aa409d813a 0x8e611c8554815b 0x155212dc25b0aa9 0x5cc16b426d84da) (w 0x1f603e855485af 0x155200ac0150aa9 0x5cc0d442c18582 0x2ce05985548353)))) (q (q (q (w 0x1552149c2930aa9 0xb542aa405780ae 0xe26469855485ab 0x1552007c00f0aa9) (w 0xb742aa42498492 0xb6e16d855485bb 0x1552121c2430aa9 0x1ebc2aa41d983b2)) (q (w 0x5560aa85548717 0x1552085c10b0aa9 0x29c2aa4035806a 0x9ce1398554814f) (w 0x155200cc0190aa9 0x44c2aa4045808a 0xe360b989248227 0x1552036c06d0aa9))) (q (q (w 0x6142aa401b8036 0x1460288554830b 0x1552086c1730219 0x5842aa40418082) (w 0xee01d85b482c3 0x15020b9c02103f9 0x99c09941fd8042 0x76c183438f8ae2)) (q (w 0xd642b88665034e 0x29c341813f0642 0xe3c19280910396 0x244405a409183fa) (w 0x24604880b58ae2 0x161a09fc267068d 0x31419441db85c6 0xae40cc8588818b))))) (q (q (q (q (w 0x4fc1718587018a 0x22f20ccc09103fa 0x4a415c82bd01d6 0x6642c48585063e) (w 0x24409f82e30b0e 0x10741a340918b26 0xa72048c0910b16 0x14b407985150fb2)) (q (w 0x3ae0e584570426 0x4a617181790b0d 0x16240fe835701d6 0x164c2b880910b2a) (w 0x31616580c48123 0x13c133808f02d6 0xb5a047c1fd0122 0x8cc46f80fd0596))) (q (q (w 0x244047804f0132 0x1d9c158408f83fa 0x3dc296832f07e2 0x165441282cb0652) (w 0x23c02782670ae2 0x13c13c809103fa 0x2dc29c408f8d7e 0x23c13783848123)) (q (w 0x3ae19c808e816f 0x4fe2a4840f0a99 0x5ae14c84fd02ed 0xb1413d832d0871) (w 0x11c4047419987f6 0xae40e986f28427 0xe40e380de83a7 0xf2c01a836d012e)))) (q (q (q (w 0x7c408881d300fe 0x39405e83190572 0xd5c18e892b0606 0x160c2bb82cf06ee) (w 0x2dc0cc832502d6 0x15e420e8337011e 0x84c2c3809301d6 0xe441f740358a7e)) (q (w 0x161c28080348073 0x9419440358426 0x24da012c80904b2 0x3cc0128307013a) (w 0x24ac0468376804b 0x1fe2bb85870a26 0x20542ec83e30071 0xb9c1ab807f004a))) (q (q (w 0x29c02f85770b06 0x2dc192816b006a 0x72c04784710b0e 0x3cc2d5853a804b) (w 0x1fe2db82e70456 0x1bac29680f30445 0x940d3807f0b12 0xd40e584710b0e)) (q (w 0x2dc047832502d6 0x23c45a80eb04f2 0xd60cb8050804b 0x11c42c385010ae1) (w 0x202436c4051811e 0x11c412c407f8292 0x3dc194837500fe 0x1acc0bb82cb00a2)))))))) (q (q (q (q (q (q (q (w 0x23c14c8199096a 0xa7a012c0b7004a 0x96012808f04de 0x94047826f052d) (w 0x4ec1b28354804b 0xc4c48680f30a2a 0x72c2c98589063e 0x7c2c3854100be)) (q (w 0x146012847b004a 0x161203fc47b0049 0x164c2c4858f0316 0x14603f80510b0e) (w 0x236012801f0a81 0x161c2c980fb069d 0x144046808f8396 0xb6c0d0405180fe))) (q (q (w 0x7ca018c03102a6 0x161c10f884708aa 0x3040c2847b0222 0x16541b4858680ff) (w 0x1f6203fc07f08f6 0x164c0e5807f01e6 0x444113858680ff 0x94060818508f6)) (q (w 0x25c1af8594812f 0x164c2c4807f0a5a 0x2342b88051004a 0x3ec0e5834e80a3) (w 0x144012847b0b0e 0x163a028c593011a 0x1fe2b880510186 0x15c4013839b1135)))) (q (q (q (w 0x162423d858703ce 0x942c9807f00a2 0x9c23d808e804f 0x7e012801f0a82) (w 0x9e16580fd0351 0x11bc00f81590049 0x57c148401f804a 0x57c01b858e804b)) (q (w 0x10342c64037803e 0x7c14840518b1e 0x56203fc01f0c6a 0x99201bc07f006e) (w 0x1bc296407f803e 0x161a037c0f308f6 0x384037847b0142 0x15c40e5807f0616))) (q (q (w 0x7c01085410b26 0xc2c027406f8b12 0x1bc047c159011b 0x161a037c01f0c6a) (w 0x11ec1658329047a 0x1454021830b103e 0x164c01b801f01f6 0x23c03780210a82)) (q (w 0x44201bc01f0c6a 0x18c01b4043817e 0xde00f858d0c6a 0xc2a031c4190b19) (w 0xdc237807f003e 0x8d40be8780803f 0x14fc09f8132806f 0x3b4036406f8042))))) (q (q (q (q (w 0x2414a811f064e 0x36406d80c7098a 0x4aa03fc30700be 0x73a047c5891012) (w 0x11fc2c3807f1012 0x17c192817b03de 0x2b418380bd0b76 0x1be037801f0abe)) (q (w 0x1b204bc01f0399 0x47c0c9818d0592 0x17c07a80c70012 0x28c19f406d860e) (w 0xc1c036808b1012 0xc3419a8097015a 0x94010806f0686 0x7c439855e8043))) (q (q (w 0x12b404b40218042 0x1b600f855e804b 0x86010806f88fa 0x11cc010826f012d) (w 0x86010846f0042 0x22e036847302e5 0x17c00d85bb03a1 0x2b418380bd0042)) (q (w 0x1b4439808b00da 0x9600f80250043 0x942dd80210521 0x963d386568043) (w 0x7f2010c06f0041 0x23a045c06d08e6 0x31418382c100fe 0x22c03680ad07f2)))) (q (q (q (w 0x3203fc02103aa 0x61c2dd800d8256 0xa2c0ef8188811f 0xbb417082830056) (w 0x8403f808f0596 0xae045805f00da 0xec02380910ba1 0x2427880c704e2)) (q (w 0x2b4183803100be 0x16ec015808b0356 0xc1c018808900da 0x11fc036808b015a) (w 0x8dc410403180da 0x9ec23f881304b2 0xb2c00d82ed0652 0x8405683070062))) (q (q (w 0xac045805f00da 0xc40ce808e8063 0x17c03680210056 0x21cc03684730116) (w 0x86036847d00da 0xae010801f033d 0x7e015801f1241 0x7c2dd829f0041)) (q (w 0xc23f804a803f 0x1bc00f4021800a 0xae3ce82b2803f 0x21cc037801f0169) (w 0xc60fc801f80da 0x7a01dc1ad003d 0x85c00f404b835e 0x1be10a801e80db)))))) (q (q (q (q (q (w 0x7a03fc151003d 0x80c00f408981a2 0x23e064801e8117 0x7a048c0cf003d) (w 0x81c00f40978196 0x286105801e813b 0x7a051c209003d 0x83400f40ad843a)) (q (w 0x2de0a3801e816b 0x7a061c14f003d 0x80400f40c58436 0x32635d801e818f) (w 0x7a065c785003d 0x1fdc00f40cf85f6 0x366134801e81a3 0x7a018c0310cb5))) (q (q (w 0x9fc00f40df84ee 0x3ae157801e81c3 0x7a076c2d9003d 0xdc400f40f585ca) (w 0x51e1f9801e8267 0x7a0a7c7c3003d 0x223400f415190b2 0x57e195801e82a7)) (q (w 0x7a0b5c8fb003d 0x49c00f4173919a 0x5de1a5801e824f 0x7a0bec2bb003d) (w 0x234400f41858c4a 0x62e1a8801e830f 0x7a0c6c1dd003d 0xd2400f4193894a)))) (q (q (q (w 0x67e1a6801e8333 0x7a0d0c37b003d 0xdfc00f41a786fa 0x20e041801e8357) (w 0x7a0d6c1b3003d 0x4d400f4085810a 0x4b6096801e826b 0x7a0d7c887003d)) (q (w 0xe0400f41b383d6 0x72e1ae801e838f 0x7a0e6c1e9003d 0x4f400f41cf8472) (w 0x746136801e827b 0x7a0e9c747003d 0x15c00f41d58526 0x77616a801e80af))) (q (q (w 0x7a007c00f003d 0x1f4400f41df8492 0x7ae121801e83d3 0x7a0f7c38b003d) (w 0x6400f410b8216 0x116022801e8033 0x7a026c04d003d 0x6f400f41f3923e)) (q (w 0x44e089801e837b 0x7a0dfc1bf003d 0x53400f41f9851e 0x5361258110803f) (w 0xf40f481338266 0x7f627a822f017a 0x13a100c68f0521 0x26c14242038d1e))))) (q (q (q (q (w 0x72c15680650642 0x6fc0d583ef03d2 0x196192807f102e 0x26e02e82a30711) (w 0xd6410c80650241 0x81e0ba829080cb 0x46c088420980fe 0x284004825b018a)) (q (w 0x15c10480cf03d2 0x82e10c811b80ca 0x95448c86ad0b0d 0x1f14114891711da) (w 0x82e03f811b0416 0x82c2cc82a70b5d 0x73a105c11b00fe 0x167c02781750622))) (q (q (w 0x7a408880b50236 0x19410580a1018a 0x1fc2f783868237 0x2402e81328417) (w 0x82c067c0cf03d2 0x4ce08d806500ae 0x2294105c31103b9 0x4cc2cf811b009e)) (q (w 0x1960328209016a 0x12c08883110365 0x4b439580ad013a 0x2f4073803d0226) (w 0x79c2c3411b8a82 0x8242c9811b05c6 0x5d4032838506b2 0x19fc0754065870a)))) (q (q (q (w 0x6ce0fc81da8267 0x1f14114825505d5 0x7e42c341db809e 0xd640d988ea83cf) (w 0x8362a38565009e 0x832109c62f03b9 0x642032c0650b62 0xc342c382ab03f2)) (q (w 0x11c41ac829106b2 0x3640754191916a 0x64403240d98266 0x594007816a80cb) (w 0x2f401e81be801f 0x63a072c0e501d2 0x20c088814d005a 0x4d603f83f9026a))) (q (q (w 0xfc42ca845702fd 0x42c09a832507d2 0x6cc0bfc07f0b26 0xd5c094418f80ca) (w 0x4d40bf818f0ade 0x4a62c980650216 0x4d409484a10b29 0x4a62a080650216)) (q (w 0x15bc17383570071 0x1a4c2388587116a 0xb9c01c417f80fe 0x5fc0fc88f50aa6) (w 0x22d434984710b0e 0x42c09a807f0252 0x362032c58900ca 0x1b3417840d9864a))))))) (q (q (q (q (w 0x19404641298b6e 0x17435588e282ff 0x63e05681eb04ae 0x196032817502fd) (w 0x4aa0bfc0210255 0x5fe0bf80eb0006 0x16920c8c5b10555 0x119c23f803905ce)) (q (w 0x5ac0c880850b6e 0x194010817b02ee 0x6fa01cc32500fe 0xe407581330d02) (w 0x21cc032832502fe 0x11c092403980ca 0x8400641258042 0xa0403280390d1e))) (q (q (w 0x3603280390d1e 0xe608880c502bd 0x3603284730019 0x34032c0190641) (w 0x75402c81be82bf 0x642974191814e 0x74419482b90b26 0x162400680a700be)) (q (w 0x23040d884c88367 0x12c18781110802 0xbe20d7c1af013a 0x119c094829702f2) (w 0x2402c812d035e 0x24414d81b30266 0x1fc0538191011e 0x57c00680190b0e)))) (q (q (q (w 0xa0c14684c68253 0x217400c82110162 0x13cc41e415f80be 0x9404d885d02be) (w 0x23204dc01900be 0x492046c12902ea 0x496439832502fe 0xc1c043809f03ed)) (q (w 0x21cc09285a50062 0x3c2018c0190042 0x27e09580a900b2 0x47c43980f503f5) (w 0x224048800900b2 0x7ca04fc031013e 0x6fc0d5805900a6 0x1b340c6820280a7))) (q (q (w 0x2340068031013e 0x98c00b80248063 0x17c02b8307037e 0x3640c8408d8032) (w 0x17dc19c409f811a 0xc4046809f01e3 0x9040f1411f801a 0x4b403f832507d2)) (w 0xca403388b5038e 0x19e02f81d1038e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131956831371311),(3,1139547611097399374),(6,126458870874158),(7,8670681368606899519534),(8,8486322025807008301102),(9,72846304045474638944608302),(10,1085496718316118062),(12,14429708334),(13,1058469619772219438),(15,1058445979601313907),(16,13893034119),(17,128658498511049),(18,70730646913613842355404934),(19,5132063720829809780794782089371695),(21,76171219020335036124225678),(22,14027415695),(23,131957100494963),(24,136354878717998),(25,1053956125547126926),(26,1085481321864765486),(27,9335151512112833700045),(28,1139509673046728750),(29,12148170899),(32,614091104866986619638005358607),(33,9335137978769936285853),(34,1040426082593824814),(35,1035928528602734689),(36,8389550190),(37,12148170866),(38,8523359626942741372974),(39,999534),(40,16108044399),(41,1058446528417579054),(42,9150512870810706599967),(43,1035941725963640878),(44,87420772081710),(46,113809051148334),(47,113810124955694),(48,7600770212331275804806),(49,15704383535),(50,9150620988540462194734),(51,75264303276667034034847790),(52,1040445324785672238),(54,16980091061),(55,12685058205),(57,1013431426086387854),(58,134702389682331),(61,1035883995830911000),(62,8892371099300633321518),(63,15771983918),(64,65289853400927223210492040),(65,139104060088490),(66,1139543212648316974),(68,10671579275),(69,12013887643),(70,8486434619095489134638),(71,10671595675),(72,10671579283),(74,579418203894988751729802330138),(75,10537361555),(76,1139537164663234671),(77,626468390525284497299701055534),(78,12617924778),(79,8671005642624014172206),(80,12617859226),(81,12617924762),(83,8671005642624014049326),(85,8892384605152250298575),(86,16980091037),(87,1053963822799904966),(88,70730646945142892467445960),(89,70730646882074902947684398),(90,11946770586),(91,11611234350),(93,68009604453651418717520008),(95,1139543210299138205),(96,139104395567159),(97,11476754478),(98,16980091053),(99,12684976283),(100,16443154602),(101,139103993299117),(102,1116955935345156118),(103,7637717743124064649262),(104,12617859219),(106,117661637206151),(107,9150593984536427601974),(108,8671005655819696889902),(110,8892344074404871397580),(111,103365905563694),(112,76171219011297048127651886),(113,128656686366774),(114,129195703525398),(115,2080587790),(116,2080555022),(117,1058470171071561774),(118,1098981673037348910),(119,15705161843),(120,136904903016654),(122,129203757498414),(124,4612235520809684410394),(132,74962403881174953736159346),(133,1085493966248714286),(134,5132063720829809807805934358913071),(137,8671005642622873157678),(139,1035914783901474846),(140,100616656707630),(141,5132031531062286754370673460527150),(142,15704416366),(143,1035951071812599854),(144,131957100691571),(145,127004801294382),(147,57128497300358411217584175),(150,129203958825006),(151,1134992876125446204),(153,1058470171071701038),(154,1139543212647874606),(156,1499246),(157,100065759387671),(158,846770199038492815),(159,1080990365010223134),(160,2039910),(161,1080992564033568798),(162,16107815027),(163,12416622762),(164,114363102060679),(165,8560329705973458714759),(166,810742502336348206),(167,100617327837352),(168,914334089859023004),(169,139100369076378),(170,579424250590500499239677583406),(171,1085494515199189038),(172,1892466),(173,1053936882281431087),(174,4464575984433388511257),(176,69520872489714884996612142),(177,76473192207307015183794383),(178,711654513434615946),(180,1085494517682487497),(181,10537361542),(183,1013424829015400495),(184,9335169526510873321587),(185,12684951709),(186,1917051),(187,8670793958046955520046),(188,66526963794007),(189,1058470171138678830),(190,846777345595490438),(192,94019452526638),(193,96768433111086),(194,10671579270),(195,1135006074090520730),(196,93469629595694),(197,1053940179675463727),(199,9335137982617219907630),(200,71032878224375924099268654),(201,129207784521867),(202,132503030800430),(203,132503030603822),(204,100616723710066),(205,1085494517682217105),(206,623996742093032377857737351310),(207,846776797584769139),(208,8670987631523972481070),(211,129205233991726),(212,626472622171607629907098492975),(213,129204562903086),(214,129758144512046),(215,5132031530156477864907034971947122),(218,581901340000755290431814746247),(219,819754100241612915),(220,138549069201438),(221,9335156013512968044752),(222,12147990675),(223,129202952192046),(224,1116996623853338792),(225,1121525514932789455),(227,129204428587054),(229,819748601005752435),(230,1139510772894089331),(231,1058470171071815726),(232,8670866018390040985646),(233,139104597278877),(235,101716235460654),(236,1085496714423746606),(237,1053942378966925338),(238,1135039063265132590),(239,1139534412393635886),(242,4888640140846853638393573965955241),(243,1058463563867602975),(244,12148097178),(246,8892344070006086434985),(247,94018043166766),(248,1121528812326428718),(249,100617327558790),(250,8892389116998886039767),(253,128658297176179),(254,765659769100156959),(255,74962293205220159091564751),(256,131957100691639),(257,15704973422),(258,579425459516324605921326055470),(259,16108044518),(260,131956831772718),(261,9298240006264812617774),(265,1135039063265042478),(272,1049465718582886446),(278,10469236750),(279,47832447049742),(280,1135037413930401981),(285,1139531664017686696),(287,1139543212648317134),(291,103915459821614),(293,93469830922286),(294,7718445103),(297,74962293200720958181728424),(301,932338592495321134),(302,8892380109248801128494),(303,8486322022506594091054),(304,118211325354031),(309,1085481321059459118),(311,2039931),(313,1040424983082360878),(314,8188125231),(320,128658297176186),(323,132503232192558),(324,97318255845422),(328,131957100691578),(333,792727003308638254),(335,15436038191),(336,68727597850734),(338,684613671532027926),(341,942190),(351,103916265373864),(353,8187928623),(355,544983387358937113),(356,131953543487632),(358,9298240006267967348906),(360,4888645093211510583189242364878991),(361,126997284249623),(366,72846525437937515333238830),(367,16913318094),(368,9335169526511208890573),(369,1761394),(372,123709622419609),(375,8892398120348642025670),(377,121510196109427),(378,119311374639250),(379,9003029042994028437618),(382,113809185431598),(383,9335137989766931775669),(386,126457662619695),(388,15705333875),(389,15705358447),(392,15235178610),(393,6510313560),(394,72544183072826454781976602),(395,123709622509772),(400,1117019165787865203),(402,15436898419),(404,936862535235395630),(408,1085468126920122414),(409,508963937866612783),(413,72541157532074942533394454),(414,7718166575),(416,126457662562351),(428,1007731),(429,1135043461982658675),(432,15704481907),(437,1917038),(439,132503030833198),(441,9298276034513888067704),(442,138553297805468),(444,8597218666330316947502),(449,15235178663),(454,131953677164591),(511,1139539912234213546),(547,549502933931843634),(602,136904298930380),(634,47832447049754),(646,74962293200719307437891782),(647,963870386419859479),(651,76170591479696929353261116),(666,1053968767111782428),(674,9335065932723656450247),(733,1499259),(738,1135035764393869423),(746,623996742093032377854448730280),(763,128658297176175),(770,139103322218696),(777,4612231017210728382493),(800,1008892084880662555),(808,1040445877024710791),(819,8670983143871089336523),(820,9298244509318241820880),(832,129207784038539),(839,15704973435),(841,2040035),(857,1085491220020134095),(860,932336942758183047),(864,114363102093451),(876,932332544376094855),(883,623996742093032377856596476104),(892,4381495706021261461097490666356870),(893,130307229155533),(906,132505983885488),(910,47832447049757),(912,1053956675907190982),(915,9298244509318174343337),(917,86871888846983),(921,968387730009702535),(929,544983389170819097),(937,68724979916829),(947,132506990485703),(961,1085496717980852429),(973,8486515703133926711498),(974,9298244509318241714379),(975,1139543212648243404),(994,128655075270710),(995,1053955574717079606),(1001,549492486356312090),(1010,124807925784691),(1032,1049465171377447046),(1035,129207784546474),(1038,396364601467789343),(1040,76170628643448889009602715),(1044,128653062004760),(1081,1499250),(1085,1035945026109628550),(1097,128658296397871),(1106,16913350779),(1110,1085496716705767594),(1114,2039922),(1119,1085495068646301872),(1122,1085497268072161425),(1135,126457662529583),(1138,9150287688078343987231),(1142,128656685883470),(1150,68727597703255),(1152,549502383035179058),(1155,9298244509318241558704),(1158,10469777501),(1163,136355146326136),(1164,128658296496230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x49600680890135 0x13c2e280f90a69 0x49445a80190b0e 0xc403380b3018e) (w 0x47c044808f017a 0x36018826f001a 0x3401880d91169 0xc4137800d0502)) (q (w 0xc82006c03108e6 0xc625f83990cce 0xa1c033c379117d 0x7a4016803103ba) (w 0x6fc0d383ef035a 0x23e192807f01b2 0x3e61ac800d0522 0x5c406e85450e41))) (q (q (w 0xc8407c80dd8596 0x7b208fc00d011e 0xa02092c31b10f6 0x340478359023e) (w 0x102405586fa823f 0xa2407084391022 0x674286805d0302 0x3404780f90596)) (q (w 0xd64140811f016e 0x492070c00d011e 0x1c401c828701ba 0xc8418b800500f2) (w 0x5c40e581e9016a 0x165201cc00d011e 0xe4038c30b0542 0x23c070859301f2)))) (q (q (q (w 0x12c0a94039801a 0x23e0f288be80f3 0x23c2fb807f06d5 0x1fc03c8111032a) (w 0x3410482e3016e 0x23c14040798072 0x23e452800d0baa 0x23c144819d0501)) (q (w 0x8241718079114a 0xe4006807f016e 0x73c34080ce80f3 0x7a406281110622) (w 0x82c0df80a1016a 0x31601c8079016a 0x81a067c057019d 0x5541b540c5818a))) (q (q (w 0x441718311039e 0x33c062810b050e 0xe403c81e9016a 0xe603f81208023) (w 0x1e602e824f0569 0x1acc14487150dcd 0x1434055819d048a 0xe4165832101ba)) (q (w 0xd84140807f001a 0x4040d1403980fe 0x44c12581c70e56 0xe641b381a08157) (w 0x199c055802d0062 0xfbc0ee81df0642 0xc6a016c325035a 0xbcc06d82ad02ca))))) (q (q (q (q (w 0x1e40fa81ff04be 0xb416582dd0642 0xc9400683ef035a 0x374190402d80ae) (w 0xb40908071001a 0xb601c80110b26 0xd6401680d90501 0x4dc0988182805b)) (q (w 0x1d41b381d28063 0xe6068809d01a6 0x1fc016811b0021 0x9ec174808080e3) (w 0x2c0da81110382 0x58407a82470a1e 0xf410981130496 0x2f400680e501ce))) (q (q (w 0x44038800f00fe 0xb24112400b80ae 0x2c188809c801f 0x1c40ee807f005a) (w 0x2c09f81b88017 0xdd400e400b80e2 0x41417480bb0d66 0x1bc0e2872b02ca)) (q (w 0x6540258147013a 0x22b401a8067050e 0x1fc005810b026a 0x15c0168011001a) (w 0x1d9a00ec2070017 0xba412c80ed0376 0xb84082872b01a6 0x3417182cb031e)))) (q (q (q (w 0x674144808e80e3 0xb2c171850d00e2 0x2dc063801d006a 0x15c0168011001a) (w 0xbd435940718016 0x32408482f700ee 0x19c17182870096 0x2c1d08071003a)) (q (w 0x2e0168011001a 0x150200ec02d05c5 0x7600e855f03ce 0x2c00e85f703b5) (w 0xe62005c011017a 0x69c008c2a9097e 0x4401c401d837e 0x12d4200801d0156))) (q (q (w 0x6b406c81dd04fa 0x2c03f83ef102e 0xd641488325001a 0x124c24880368023) (w 0xa64140401d896a 0x2c042801d000e 0x441ac8325001a 0x76238800a800f)) (q (w 0x1fc03381e9050d 0x2c40118668805b 0x1e6c249879c8047 0x8e16580230d66) (w 0x44006800b000e 0xafc0a8401d803a 0x1acc1b183010936 0x70c016882105ba)))))) (q (q (q (q (q (w 0x1fc1f78817035a 0x2c16581f1003a 0x440858325001a 0x3640fd4007800e) (w 0x1e00588b5000e 0xe0c04e400b80ca 0x68c065824703ba 0x71c19480730596)) (q (w 0x1fc0e880f5025a 0xa42008c0fd00be 0x31c0ba809b033a 0x15c04680110166) (w 0x76003800d00be 0x16409681af05bd 0x3ac04880090536 0x1c03f80a70322))) (q (q (w 0xa02005c01d0016 0x20a2016c00b003a 0x23b43e2815d01f6 0x3401689171232) (w 0x2c00e80190b0e 0x27c003400b800e 0x740088132803b 0x2c00380a70d26)) (q (w 0x2340034011801a 0x76008800b01e2 0x31c04d80230241 0x3400c80b3116a) (w 0x2c00880070112 0x441378281003a 0x75c0f040078016 0x1b40b281110232)))) (q (q (q (w 0x2e03f809d015a 0x1ac0a383750df1 0x59406981110732 0xb2c07f82e90206) (w 0x9ac0b981048023 0x2c0ee83310022 0x7cc0bb809d02da 0xc940d6881702f6)) (q (w 0x1c006801b10e6 0xc94340400b80fe 0x6fc0d5819903e6 0x1fc003800d0036) (w 0x4cc1928872803b 0x2e00e800b000e 0x10ea00ec47f000d 0x7401288110512))) (q (q (w 0x143400380210186 0x2d200ec00d0596 0x94c21d836f029e 0xb2c003801d0662) (w 0x1b4088401d801a 0x1c00582028047 0x802005c00b0616 0x96005800700a6)) (q (w 0x244044801b0011 0x6401082048037 0x6c14840218112 0x34012887306b2) (w 0xa02012c00b000e 0x14c3478025003a 0xa0200ec00b000e 0x7400d83590042))))) (q (q (q (q (w 0x2c003800d10e6 0x157a003c00708e6 0x1fc08e400b8e3a 0x1c0ac807f00a2) (w 0x15040fe855e801b 0x60a00dc47b0b0e 0x860b3801d8772 0x36006801b000d)) (q (w 0x6e0e681e90221 0x1741df825d0569 0x1652012c12304a2 0x184c2b2402d8a2e) (w 0xde2b6856f0a52 0xdc2a0802d11c9 0x2dc03e8111037a 0xc2423d8587041e))) (q (q (w 0xbbc118403780fe 0xb2c45f84390766 0xcc1d9802a8073 0xdc16580390512) (w 0x54c01281ef0146 0xc24003807d0222 0xec05b800d00fe 0x1f4088802503de)) (q (w 0xc2405b800d000e 0x654393403380fe 0x11ec0098110806f 0x171a01cc0b702a6) (w 0x1bc09785d100aa 0x444051820f0a82 0xc240198039006e 0x2dc003800d00fe)))) (q (q (q (w 0xe61e3814a806f 0x12e27a81790c81 0x12e02581790a8d 0x12c2a88041045d) (w 0xe430280bf01c6 0xec1a981ef0246 0x161c00981110476 0x2dc006800708f6)) (q (w 0xdc019807f0612 0x115c1b084468027 0x161c1b981a50b2a 0x4c01b800708f6) (w 0xb2009c07f0066 0x7c0ec83fd05a2 0x7a41078111050e 0x6c2c981bf034e))) (q (q (w 0x4c003800d02ae 0xa1c1108906803f 0x55c00d80a103d2 0x3400f80070026) (w 0x4e06b856e801b 0x36003800d02b1 0x50c23d83150b0d 0x1fc0ba80bd0037)) (q (w 0x1f4a00fc007001a 0x14a42b2803385ce 0xbfa01bc58709ea 0xb2c141816302d2) (w 0xcc2a3403982e2 0x2f401c80370a4e 0x4440ba80c70186 0x11ec2c380b700fa))))))) (q (q (q (q (q (q (w 0xc2401281ef012e 0x34003801f00fe 0x161c27a80128067 0x2bc1d986688027) (w 0x41405c81c8806f 0xb2c01b86b306b6 0x4e0098540806f 0x25c0358033006e)) (q (w 0x9423d811103de 0x2f4003803500fa 0x3404580c7016e 0x7e00f807f0612) (w 0x5d402784f50f8d 0x7c23d80bd0b0e 0x254006807f000e 0x2f4003847b0b0e))) (q (q (w 0x7c03f800d02ea 0x41a00fc00702b2 0x5ac036814d05fa 0x1c034800d039a) (w 0x1f9415b4025803e 0x34409e815104b6 0x143c15240338342 0x1ac2c380250176)) (q (w 0xc4004816508f6 0x534088802903ae 0x164c0e683ff00da 0x1c034816b0066) (w 0x3a012c01f001a 0x6240c182fd02ce 0xcc01282cd0772 0x34003806902d6)))) (q (q (q (w 0x3d2007c145003e 0xd8400d40258772 0x1c00680bd001e 0x6e0e68134801f) (w 0xa6003806902d5 0x5436080110209 0x22b413581570596 0x3400f800700d2)) (q (w 0xa4019820f005a 0x3c00685930036 0x740994011803e 0x1c006801f0022) (w 0x65c03080248037 0x3400881330036 0x240200dc00f000e 0x1bc04e81a506b2))) (q (q (w 0x76423d81110b0e 0xe6c00d81230e56 0x55c00680110266 0x46003801f001e) (w 0x2200dc02301bd 0x20c06884310d82 0x73400d828700da 0x6e003806902ae)) (q (w 0x62415a83b70055 0xf40738540803b 0x11ec00982cb003a 0x3c00680bd0036) (w 0x3bc0088007003e 0x11f400381590022 0x36003846f000e 0x2dc007c04502b1))))) (q (q (q (q (w 0x282008c00d000e 0x67a009c05f048e 0x1340e681dd0042 0x134009802f0032) (w 0x1c00680110032 0x3a008c00702b2 0x340038011021e 0x2dc13980088023)) (q (w 0x340488089000e 0x1c008800f0037 0x54026400f801a 0x2dc00980ef0032) (w 0x13400d8019009a 0x3c0068019000e 0x1c23e800702b2 0x1a006c29f000f))) (q (q (w 0xd64006400f84ea 0x1c031811c801b 0x4e16980e88023 0xd6400382c30b09) (w 0x66237800c802b 0x163a00dc47b0019 0x6a200ec007049a 0x14542c482cb0206)) (q (w 0x164c0038323063e 0x2314021852c803f 0xfc284800b0336 0x7406083f901d2) (w 0x540068011000e 0x150400d85870126 0x4c006400b8abe 0x162447e85928023)))) (q (q (q (w 0x40429640138b2a 0x11bc00985090e3a 0x4401f801b0b0e 0x1504006800b000e) (w 0x3623e800b8abe 0x2a008c47f0015 0xcf4003402188e6 0x8c11f85a28047)) (q (w 0x4740068325028a 0x124006800711be 0x8e003800d11be 0x64a012c1390015) (w 0xe34005402984fa 0x1aca015c007004a 0x1ea016c0990f3e 0xb42e087530e86))) (q (q (w 0x1e0c02385ad05ce 0x3419285bf0b4e 0x1c012841d0042 0x2c00880d50056) (w 0x11f444940118046 0x2c00380250022 0x1c00681168023 0x2e00580110b76)) (q (w 0xc12006c0ad0219 0x46003835908de 0x72c0db810f02b5 0x7c18940218316) (w 0x5400e8589121a 0x11bc2c38007001a 0x161c2378013003a 0x1c155841d0b16)))))) (q (q (q (q (w 0xaac20c858d0036 0xe34027400d800e 0x145409d80cc8027 0x161c155841d0282) (w 0xc9200dc0070036 0x4a00fc02908fa 0x2940938187004e 0x7cc0be800901ee)) (q (w 0x6c2dd8473003e 0x340058007002a 0x1c031811d0013 0x1ccc13040098012) (w 0x4e004800b000e 0xd640a482cb0001 0x1c23780110db2 0x6006800b0012))) (q (q (w 0xf04199833b0b99 0x5bc1f28321077e 0x52415b82b90596 0x1ae436c8087002e) (w 0x1c0e5801500b6 0x24002800d0016 0x8400080130b0e 0x240028003000e)) (q (w 0x1b6423e83408003 0x2c00480010152 0x3400580fb000e 0xc82000c00b030a) (w 0x194415a824f01aa 0x64005800100b6 0x54006801d0596 0x21ca001c8b50003)))) (q (q (q (w 0x417140058002 0x2e00081588013 0x145417182c70b0d 0x162c08a80030b26) (w 0x4439855f0016 0xd140bc400d800e 0x161c18f800f103a 0x16242c9858b0012)) (q (w 0x1504001800b0abe 0xfc1164003800a 0x1c081850901fe 0xe2a08003001a) (w 0x5e2002c0f30019 0x142c48593121a 0xc45a82e30b0e 0xc00680fb0002))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h80 h95 h96 h109 h123 h128 h136
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1481,Z2788,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z501,(R (R Z1900 u97 97) u109 109),(R u123 Z3068 123),Z501⟩,⟨(R u80 Z818 80),(R u98 Z2160 98),Z3810,(R u80 Z818 80)⟩,⟨Z1167,(R u63 (R u45 Z2398 45) 63),Z4063,Z1167⟩⟩,⟨⟨Z194,Z1546,Z2859,Z194⟩,⟨Z545,(R Z1982 u167 167),(R u63 (R u45 Z3127 45) 63),Z545⟩,⟨Z961,Z2230,Z3936,Z961⟩,⟨(R Z1233 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4112,(R Z1233 u96 96)⟩⟩,⟨⟨Z309,Z1763,Z2919,Z309⟩,⟨(R u45 Z622 45),Z2031,(R (R Z3224 u125 125) u128 128),(R u45 Z622 45)⟩,⟨Z1032,Z2269,(R (R Z3966 u32 32) u96 96),Z1032⟩,⟨(R u82 Z1325 82),Z2647,Z4157,(R u82 Z1325 82)⟩⟩,⟨⟨Z348,(R u98 Z1827 98),Z3004,Z348⟩,⟨Z724,Z2064,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z724⟩,⟨(R u82 Z1103 82),Z2367,Z4038,(R u82 Z1103 82)⟩,⟨(R Z1388 u95 95),(R Z2726 u181 181),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1496 u95 95) u125 125),(R Z2804 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z518,(R u98 Z1932 98),(R (R Z3093 u59 59) u188 188),Z518⟩,⟨(R (R u80 Z829 80) u96 96),Z2174,(R (R Z3903 u32 32) u96 96),(R (R u80 Z829 80) u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2435,(R (R Z4070 u32 32) u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1568 63),(R Z2883 u184 184),(R u65 Z231 65)⟩,⟨Z555,Z1988,(R u63 Z3137 63),Z555⟩,⟨(R Z967 u81 81),Z2252,Z3944,(R Z967 u81 81)⟩,⟨Z1254,(R (R Z2615 u59 59) u179 179),Z4119,Z1254⟩⟩,⟨⟨Z332,Z1779,(R (R Z2938 u59 59) u185 185),Z332⟩,⟨Z647,Z2043,(R Z3228 u125 125),Z647⟩,⟨Z1053,(R (R u45 Z2297 45) u173 173),Z3975,Z1053⟩,⟨Z1337,Z2680,Z4161,Z1337⟩⟩,⟨⟨Z402,(R u98 Z1839 98),(R Z3015 u114 114),Z402⟩,⟨(R (R Z749 u16 16) u143 143),(R u45 Z2077 45),(R u63 Z3269 63),(R (R Z749 u16 16) u143 143)⟩,⟨(R u82 Z1114 82),Z2374,Z4045,(R u82 Z1114 82)⟩,⟨Z1424,(R (R Z2748 u119 119) u125 125),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1509,(R u63 Z2814 63),(R u65 Z126 65)⟩,⟨Z530,(R u98 Z1943 98),(R u123 Z3100 123),Z530⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2196 u59 59) u171 171),Z3923,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1212,(R (R Z2460 u16 16) u176 176),(R (R Z4076 u32 32) u96 96),Z1212⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1573 63),Z2901,(R u65 Z238 65)⟩,⟨Z562,(R Z2006 u111 111),Z3177,Z562⟩,⟨(R u82 Z999 82),Z2257,Z3952,(R u82 Z999 82)⟩,⟨Z1273,Z2624,Z4137,Z1273⟩⟩,⟨⟨Z336,Z1791,(R u123 Z2953 123),Z336⟩,⟨Z658,Z2051,(R u63 Z3235 63),Z658⟩,⟨Z1064,(R (R u45 Z2302 45) u173 173),Z3979,Z1064⟩,⟨(R (R Z1366 u59 59) u155 155),Z2693,Z4167,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z446 65),Z1852,(R u127 (R u123 Z3050 123) 127),(R u65 Z446 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2112 u97 97) u109 109),Z3318,(R (R Z776 u95 95) u111 111)⟩,⟨Z1126,(R Z2378 u109 109),(R (R Z4050 u32 32) u96 96),Z1126⟩,⟨Z1436,Z2753,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1534,(R u63 Z2821 63),(R u65 Z130 65)⟩,⟨Z541,Z1958,Z3112,Z541⟩,⟨Z948,(R u123 Z2216 123),Z3929,Z948⟩,⟨Z1224,(R (R Z2482 u111 111) u128 128),Z4105,Z1224⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),(R Z296 u66 66)⟩,⟨(R u80 Z610 80),Z2011,Z3220,(R u80 Z610 80)⟩,⟨(R u82 Z1009 82),Z2265,Z3959,(R u82 Z1009 82)⟩,⟨(R Z1286 u81 81),(R u123 Z2635 123),Z4153,(R Z1286 u81 81)⟩⟩,⟨⟨Z343,(R Z1796 u97 97),Z2992,Z343⟩,⟨(R u80 Z700 80),Z2057,(R u63 Z3240 63),(R u80 Z700 80)⟩,⟨(R Z1071 u81 81),(R u45 Z2333 45),Z4030,(R Z1071 u81 81)⟩,⟨(R u123 Z1376 123),Z2700,(R u123 Z1376 123),(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1875 u33 33),(R u127 (R u123 Z3057 123) 127),(R u65 Z452 65)⟩,⟨(R u80 Z808 80),(R u98 Z2151 98),Z3639,(R u80 Z808 80)⟩,⟨(R Z1154 u151 151),(R u63 Z2388 63),Z4059,(R Z1154 u151 151)⟩,⟨Z1447,Z2781,Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1490,Z2793,(R u65 Z24 65)⟩,⟨(R Z506 u66 66),(R (R Z1903 u97 97) u109 109),Z3071,(R Z506 u66 66)⟩,⟨(R u80 Z821 80),(R u98 Z2161 98),Z3816,(R u80 Z821 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2399 63),Z4064,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1547 u96 96),Z2865,(R u65 Z221 65)⟩,⟨Z548,(R Z1983 u167 167),(R u63 Z3128 63),Z548⟩,⟨Z962,Z2233,Z3938,Z962⟩,⟨(R Z1234 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4113,(R Z1234 u96 96)⟩⟩,⟨⟨Z310,Z1765,Z2929,Z310⟩,⟨(R u45 Z628 45),Z2039,(R (R Z3225 u125 125) u128 128),(R u45 Z628 45)⟩,⟨Z1038,Z2273,Z3969,Z1038⟩,⟨(R u82 Z1329 82),Z2652,Z4158,(R u82 Z1329 82)⟩⟩,⟨⟨Z353,(R u98 Z1828 98),Z3010,Z353⟩,⟨Z736,(R u45 Z2065 45),(R u63 Z3265 63),Z736⟩,⟨(R u82 Z1107 82),Z2368,Z4039,(R u82 Z1107 82)⟩,⟨Z1394,Z2736,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1497 u95 95) u125 125),(R Z2805 u114 114),(R u65 Z117 65)⟩,⟨Z519,(R u98 Z1936 98),(R (R Z3094 u59 59) u188 188),Z519⟩,⟨(R u82 Z906 82),(R (R Z2191 u59 59) u171 171),Z3916,(R u82 Z906 82)⟩,⟨Z1182,Z2446,(R (R Z4073 u32 32) u96 96),Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1569 63),(R Z2884 u184 184),(R u65 Z232 65)⟩,⟨Z556,Z1991,(R u63 (R u45 Z3138 45) 63),Z556⟩,⟨(R Z969 u81 81),Z2253,Z3945,(R Z969 u81 81)⟩,⟨Z1262,(R (R Z2616 u59 59) u179 179),Z4122,Z1262⟩⟩,⟨⟨Z333,Z1782,(R u123 Z2940 123),Z333⟩,⟨Z650,Z2045,(R Z3229 u128 128),Z650⟩,⟨Z1057,(R (R u45 Z2299 45) u173 173),Z3976,Z1057⟩,⟨Z1341,Z2690,Z4162,Z1341⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1840 98),(R Z3016 u114 114),(R u65 Z437 65)⟩,⟨(R u80 Z751 80),(R u45 Z2083 45),(R u63 Z3270 63),(R u80 Z751 80)⟩,⟨(R u82 Z1115 82),Z2375,Z4046,(R u82 Z1115 82)⟩,⟨Z1428,(R Z2749 u119 119),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1510,(R u63 Z2815 63),(R u65 Z127 65)⟩,⟨Z531,(R u98 Z1948 98),(R u123 Z3105 123),Z531⟩,⟨Z917,(R u123 Z2204 123),Z3924,Z917⟩,⟨Z1214,(R u80 Z2474 80),(R (R Z4077 u32 32) u96 96),Z1214⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2904,(R u65 Z239 65)⟩,⟨Z565,(R (R Z2008 u111 111) u119 119),(R Z3198 u190 190),Z565⟩,⟨(R u82 Z1000 82),Z2258,Z3955,(R u82 Z1000 82)⟩,⟨Z1274,(R u123 Z2628 123),Z4138,Z1274⟩⟩,⟨⟨Z340,(R Z1793 u97 97),(R Z2963 u125 125),Z340⟩,⟨(R Z666 u109 109),Z2053,(R u63 Z3236 63),(R Z666 u109 109)⟩,⟨Z1065,Z2329,Z3980,Z1065⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2696 u114 114),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z447 65),(R u45 Z1860 45),(R u127 (R u123 Z3051 123) 127),(R u65 Z447 65)⟩,⟨(R u80 Z804 80),(R (R Z2115 u97 97) u109 109),Z3327,(R u80 Z804 80)⟩,⟨Z1129,(R Z2379 u109 109),Z4053,Z1129⟩,⟨Z1440,Z2755,Z1440,Z1440⟩⟩⟩,⟨⟨⟨Z139,Z1535,(R u63 Z2823 63),Z139⟩,⟨Z542,Z1959,(R Z3123 u128 128),Z542⟩,⟨Z949,(R Z2218 u111 111),Z3931,Z949⟩,⟨Z1227,Z2488,Z4108,Z1227⟩⟩,⟨⟨(R Z298 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),(R Z298 u66 66)⟩,⟨Z615,Z2019,Z3221,Z615⟩,⟨(R u82 Z1010 82),Z2266,Z3960,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),Z2636,Z4154,(R u82 Z1316 82)⟩⟩,⟨⟨Z344,Z1799,Z2997,Z344⟩,⟨(R u80 Z701 80),Z2059,(R u63 Z3244 63),(R u80 Z701 80)⟩,⟨(R Z1072 u81 81),(R u45 Z2338 45),Z4033,(R Z1072 u81 81)⟩,⟨(R u123 Z1382 123),(R Z2721 u181 181),(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩,⟨⟨Z455,Z1881,(R u127 (R u123 Z3061 123) 127),Z455⟩,⟨(R u80 Z810 80),(R u98 Z2154 98),Z3641,(R u80 Z810 80)⟩,⟨(R Z1155 u151 151),(R u63 Z2390 63),Z4060,(R Z1155 u151 151)⟩,⟨(R Z1470 u157 157),Z2782,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1494 u95 95),Z2794,(R u65 Z25 65)⟩,⟨(R Z511 u66 66),Z1905,Z3088,(R Z511 u66 66)⟩,⟨(R (R u80 Z824 80) u96 96),Z2166,Z3866,(R (R u80 Z824 80) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2401 63),(R (R Z4067 u32 32) u96 96),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1552 u96 96),(R Z2880 u184 184),(R u65 Z226 65)⟩,⟨Z550,(R Z1984 u167 167),(R u63 Z3135 63),Z550⟩,⟨Z963,Z2242,Z3939,Z963⟩,⟨Z1235,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4115,Z1235⟩⟩,⟨⟨Z320,Z1777,(R (R Z2933 u59 59) u185 185),Z320⟩,⟨(R u45 Z634 45),Z2040,(R (R Z3226 u125 125) u128 128),(R u45 Z634 45)⟩,⟨Z1043,(R u45 Z2282 45),Z3970,Z1043⟩,⟨(R u82 Z1331 82),Z2678,Z4159,(R u82 Z1331 82)⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1836 98),(R Z3012 u114 114),(R u80 Z387 80)⟩,⟨(R (R Z747 u16 16) u143 143),(R u45 Z2070 45),(R u63 Z3266 63),(R (R Z747 u16 16) u143 143)⟩,⟨(R u82 Z1109 82),Z2369,Z4041,(R u82 Z1109 82)⟩,⟨Z1404,Z2745,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1499 u95 95) u125 125),(R u63 Z2808 63),(R u65 Z118 65)⟩,⟨Z522,(R u98 Z1937 98),(R (R Z3096 u59 59) u188 188),Z522⟩,⟨(R u82 Z907 82),(R (R Z2193 u59 59) u171 171),Z3917,(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2458 u16 16) u176 176),(R (R Z4074 u32 32) u96 96),Z1192⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1571 63),Z2897,(R u65 Z233 65)⟩,⟨Z557,Z1997,(R u63 Z3139 63),Z557⟩,⟨(R u82 Z997 82),Z2254,(R (R Z3946 u32 32) u96 96),(R u82 Z997 82)⟩,⟨Z1267,(R (R Z2619 u59 59) u179 179),Z4135,Z1267⟩⟩,⟨⟨Z334,Z1789,(R u123 Z2942 123),Z334⟩,⟨Z652,Z2046,(R u63 Z3232 63),Z652⟩,⟨Z1058,(R (R u45 Z2300 45) u173 173),Z3977,Z1058⟩,⟨(R (R Z1363 u59 59) u155 155),Z2691,Z4163,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1841 98),(R u127 (R u123 Z3045 123) 127),(R u65 Z440 65)⟩,⟨(R u80 Z752 80),Z2094,(R u63 Z3272 63),(R u80 Z752 80)⟩,⟨(R u82 Z1120 82),(R Z2376 u109 109),Z4048,(R u82 Z1120 82)⟩,⟨Z1429,(R (R Z2750 u119 119) u125 125),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1532,(R u63 Z2817 63),(R u65 Z128 65)⟩,⟨Z532,(R u98 Z1950 98),(R u123 Z3106 123),Z532⟩,⟨Z935,(R u123 Z2206 123),(R (R Z3925 u32 32) u96 96),Z935⟩,⟨Z1215,(R u80 Z2476 80),(R (R Z4078 u32 32) u96 96),Z1215⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),(R Z294 u66 66)⟩,⟨(R u80 Z597 80),(R (R Z2009 u111 111) u119 119),(R Z3200 u190 190),(R u80 Z597 80)⟩,⟨(R u82 Z1007 82),Z2261,Z3956,(R u82 Z1007 82)⟩,⟨Z1280,(R u123 Z2629 123),Z4139,Z1280⟩⟩,⟨⟨Z341,(R Z1794 u97 97),Z2965,Z341⟩,⟨(R Z669 u109 109),Z2054,(R u63 Z3238 63),(R Z669 u109 109)⟩,⟨Z1069,(R u45 Z2331 45),(R (R Z4019 u32 32) u96 96),Z1069⟩,⟨Z1369,(R Z2697 u114 114),Z1369,Z1369⟩⟩,⟨⟨(R u65 Z449 65),(R u45 Z1866 45),(R u127 (R u123 Z3055 123) 127),(R u65 Z449 65)⟩,⟨(R u80 Z805 80),(R u98 Z2145 98),Z3613,(R u80 Z805 80)⟩,⟨Z1146,(R Z2380 u109 109),Z4054,Z1146⟩,⟨(R Z1441 u96 96),(R Z2776 u50 50),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1536,(R u63 Z2824 63),(R Z190 u66 66)⟩,⟨Z543,Z1961,(R u63 Z3125 63),Z543⟩,⟨Z950,Z2223,Z3934,Z950⟩,⟨(R Z1229 u96 96),Z2499,Z4109,(R Z1229 u96 96)⟩⟩,⟨⟨Z300,Z1746,(R Z2911 u128 128),Z300⟩,⟨Z618,Z2020,Z3222,Z618⟩,⟨(R u82 Z1011 82),Z2267,Z3964,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R u123 Z2640 123),Z4155,(R u82 Z1319 82)⟩⟩,⟨⟨Z345,(R u34 Z1810 34),Z2998,Z345⟩,⟨(R u80 Z713 80),Z2060,(R u63 Z3245 63),(R u80 Z713 80)⟩,⟨(R Z1074 u81 81),(R u45 Z2339 45),Z4034,(R Z1074 u81 81)⟩,⟨(R u123 Z1383 123),(R Z2722 u181 181),(R u123 Z1383 123),(R u123 Z1383 123)⟩⟩,⟨⟨Z491,Z1894,(R u127 (R u123 Z3062 123) 127),Z491⟩,⟨(R u80 Z812 80),(R u98 Z2157 98),Z3670,(R u80 Z812 80)⟩,⟨Z1156,(R u63 (R u45 Z2394 45) 63),Z4061,Z1156⟩,⟨(R Z1473 u157 157),Z2783,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1495 u95 95) u125 125),(R Z2802 u114 114),(R u65 Z28 65)⟩,⟨Z512,(R u34 Z1917 34),(R (R Z3092 u59 59) u188 188),Z512⟩,⟨(R (R u80 Z827 80) u96 96),Z2170,Z3895,(R (R u80 Z827 80) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2402 63),(R (R Z4068 u32 32) u96 96),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z1566 63),(R Z2881 u184 184),(R u65 Z227 65)⟩,⟨Z551,Z1985,(R u63 (R u45 Z3136 45) 63),Z551⟩,⟨(R Z966 u81 81),Z2250,Z3940,(R Z966 u81 81)⟩,⟨Z1248,Z2594,Z4118,Z1248⟩⟩,⟨⟨Z329,Z1778,(R (R Z2935 u59 59) u185 185),Z329⟩,⟨Z645,Z2042,(R (R Z3227 u125 125) u128 128),Z645⟩,⟨Z1051,(R u45 Z2294 45),Z3972,Z1051⟩,⟨(R u82 Z1332 82),Z2679,Z4160,(R u82 Z1332 82)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1837 98),(R Z3013 u114 114),(R u80 Z399 80)⟩,⟨(R (R Z748 u16 16) u143 143),(R u45 Z2076 45),(R u63 Z3267 63),(R (R Z748 u16 16) u143 143)⟩,⟨(R u82 Z1113 82),Z2371,Z4044,(R u82 Z1113 82)⟩,⟨Z1423,(R (R Z2747 u119 119) u125 125),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,(R u63 Z2811 63),(R u65 Z125 65)⟩,⟨Z525,(R u98 Z1942 98),(R u123 Z3099 123),Z525⟩,⟨(R u82 Z910 82),(R (R Z2195 u59 59) u171 171),Z3919,(R u82 Z910 82)⟩,⟨Z1211,(R (R Z2459 u16 16) u176 176),(R (R Z4075 u32 32) u96 96),Z1211⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1572 63),Z2898,(R u65 Z237 65)⟩,⟨Z558,(R (R Z2005 u111 111) u119 119),(R u63 (R u45 Z3140 45) 63),Z558⟩,⟨(R u82 Z998 82),Z2255,Z3950,(R u82 Z998 82)⟩,⟨Z1268,(R (R Z2620 u59 59) u179 179),Z4136,Z1268⟩⟩,⟨⟨Z335,Z1790,Z2947,Z335⟩,⟨Z656,Z2047,(R u63 Z3234 63),Z656⟩,⟨Z1063,(R (R u45 Z2301 45) u173 173),Z3978,Z1063⟩,⟨(R (R Z1364 u59 59) u155 155),Z2692,Z4166,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z443 65),Z1850,(R u127 (R u123 Z3049 123) 127),(R u65 Z443 65)⟩,⟨(R u80 Z755 80),(R (R Z2111 u97 97) u109 109),Z3317,(R u80 Z755 80)⟩,⟨(R u82 Z1121 82),(R Z2377 u109 109),Z4049,(R u82 Z1121 82)⟩,⟨Z1430,(R (R Z2752 u119 119) u125 125),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1533,(R u63 Z2820 63),(R u65 Z129 65)⟩,⟨Z539,Z1955,Z3111,Z539⟩,⟨Z937,(R u123 Z2210 123),Z3928,Z937⟩,⟨Z1218,(R u80 Z2479 80),Z4103,Z1218⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),(R Z295 u66 66)⟩,⟨(R u80 Z608 80),(R (R Z2010 u111 111) u119 119),(R Z3201 u190 190),(R u80 Z608 80)⟩,⟨(R u82 Z1008 82),Z2262,Z3957,(R u82 Z1008 82)⟩,⟨(R Z1285 u81 81),Z2630,Z4140,(R Z1285 u81 81)⟩⟩,⟨⟨Z342,(R Z1795 u97 97),Z2966,Z342⟩,⟨Z671,Z2056,(R u63 Z3239 63),Z671⟩,⟨(R Z1070 u81 81),(R u45 Z2332 45),Z4028,(R Z1070 u81 81)⟩,⟨(R u123 Z1371 123),(R Z2699 u114 114),(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u45 Z1872 45),(R u127 (R u123 Z3056 123) 127),(R u65 Z450 65)⟩,⟨(R u80 Z807 80),(R u98 Z2148 98),Z3632,(R u80 Z807 80)⟩,⟨(R Z1151 u151 151),(R u63 (R u45 Z2385 45) 63),Z4056,(R Z1151 u151 151)⟩,⟨(R Z1442 u96 96),(R Z2779 u50 50),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z1545,(R u63 Z2826 63),(R Z193 u66 66)⟩,⟨Z544,(R Z1979 u167 167),(R u63 Z3126 63),Z544⟩,⟨Z960,Z2229,Z3935,Z960⟩,⟨(R Z1232 u96 96),Z2525,Z4110,(R Z1232 u96 96)⟩⟩,⟨⟨Z308,Z1752,Z2912,Z308⟩,⟨Z621,Z2021,Z3223,Z621⟩,⟨Z1023,Z2268,Z3965,Z1023⟩,⟨(R u82 Z1323 82),(R Z2643 u119 119),Z4156,(R u82 Z1323 82)⟩⟩,⟨⟨Z346,(R u98 Z1826 98),Z3003,Z346⟩,⟨Z722,Z2063,(R u63 Z3246 63),Z722⟩,⟨(R Z1075 u81 81),Z2345,(R (R Z4035 u32 32) u96 96),(R Z1075 u81 81)⟩,⟨(R u123 Z1387 123),(R Z2724 u181 181),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩,⟨⟨Z497,(R (R Z1899 u97 97) u109 109),(R u127 (R u123 Z3063 123) 127),Z497⟩,⟨(R u80 Z816 80),(R u98 Z2158 98),Z3756,(R u80 Z816 80)⟩,⟨Z1158,(R u63 (R u45 Z2396 45) 63),Z4062,Z1158⟩,⟨Z1479,Z2787,Z1479,Z1479⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
