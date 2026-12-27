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
private def s2577878 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058205) (lf 576527829895462974) (lf 9518817198302440800262)) (node (lf 10403094675) (lf 1695823) (lf 138548935098396) (lf 10403094675)) (node (lf 1482921) (lf 139103322218653) (lf 12483084346) (lf 1482921)) (node (lf 132503030849709) (lf 7584211023) (lf 16912449650) (lf 132503030849709))) (node (node (lf 11208417415) (lf 1515697) (lf 83572547584016) (lf 11208417415)) (node (lf 86871553228934) (lf 123709085573325) (lf 11678277678) (lf 86871553228934)) (node (lf 12416524455) (lf 436900847076180048) (lf 16912449603) (lf 12416524455)) (node (lf 102266662445218) (lf 132506990543024) (lf 102266662445218) (lf 102266662445218))) (node (node (lf 918820095555379338) (lf 1876181) (lf 138548129792016) (lf 918820095555379338)) (node (lf 14832345243) (lf 14832836821) (lf 102266258800686) (lf 14832345243)) (node (lf 102816082649227) (lf 2007269) (lf 933974) (lf 102816082649227)) (node (lf 279253416822489110) (lf 16443580633) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 113810124955787) (lf 15638012041) (lf 138548666662936) (lf 113810124955787)) (node (lf 10537345169) (lf 15101272265) (lf 13825065014) (lf 10537345169)) (node (lf 8707709976289488486540) (lf 129207784521898) (lf 1876070) (lf 8707709976289488486540)) (node (lf 103916399583387) (lf 139104664527037) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1597575) (lf 16980091037) (lf 3162371) (lf 1597575)) (node (lf 12013756563) (lf 4058707078566841466894) (lf 102265185058846) (lf 12013756563)) (node (lf 1876149) (lf 6510338139) (lf 138550948364346) (lf 1876149)) (node (lf 16174686383) (lf 7449960495) (lf 16174686383) (lf 16174686383))) (node (node (lf 900803498022609030) (lf 1663171) (lf 95667175669776) (lf 900803498022609030)) (node (lf 50029859676187) (lf 132505178595529) (lf 13825761358) (lf 50029859676187)) (node (lf 15637815465) (lf 123709890961617) (lf 123159127523406) (lf 15637815465)) (node (lf 12416622771) (lf 549502383035138098) (lf 12416622771) (lf 12416622771))) (node (node (lf 25840603766799) (lf 113812943986823) (lf 95667712540696) (lf 25840603766799)) (node (lf 279240221072211982) (lf 14832803989) (lf 11677646894) (lf 279240221072211982)) (node (lf 6862972516324592599178) (lf 13282160193960214593576) (lf 835674) (lf 6862972516324592599178)) (node (lf 1515701) (lf 8389615707) (lf 1515701) (lf 1515701))) (node (node (lf 113811198697607) (lf 129206509478091) (lf 10469425180) (lf 113811198697607)) (node (lf 1253521) (lf 4501428942933745877066) (lf 1876022) (lf 1253521)) (node (lf 4058562945784431820814) (lf 132507057873101) (lf 1876082) (lf 4058562945784431820814)) (node (lf 103366643826842) (lf 139104597409980) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1335443) (lf 4228341807) (lf 3326251) (lf 1335443)) (node (lf 1237015) (lf 114363102445710) (lf 10603937822) (lf 1237015)) (node (lf 30239724199943) (lf 6376087639) (lf 15033172035) (lf 30239724199943)) (node (lf 132503030800529) (lf 1974385) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13624254603) (lf 1646787) (lf 113259361976336) (lf 13624254603)) (node (lf 102815008776339) (lf 132506252353737) (lf 1876131) (lf 102815008776339)) (node (lf 1400875) (lf 123709823844560) (lf 13825359950) (lf 1400875)) (node (lf 12685090997) (lf 16443416757) (lf 12685090997) (lf 12685090997))) (node (node (lf 25840603750407) (lf 7047028807) (lf 113259898847256) (lf 25840603750407)) (node (lf 3468267126078467915790) (lf 423386749323493398) (lf 15369355310) (lf 3468267126078467915790)) (node (lf 3020251149) (lf 1925227) (lf 16912449626) (lf 3020251149)) (node (lf 1515673) (lf 8255332411) (lf 1515673) (lf 1515673))) (node (node (lf 7600842263877932630150) (lf 5436448843) (lf 10469687324) (lf 7600842263877932630150)) (node (lf 352291) (lf 68725987057755) (lf 933942) (lf 352291)) (node (lf 96218744414351) (lf 139104396091597) (lf 16107044966) (lf 96218744414351)) (node (lf 68723570860061) (lf 1056879) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11208302727) (lf 4228243487) (lf 3342667) (lf 11208302727)) (node (lf 47832447049751) (lf 53331750412305) (lf 128653464518686) (lf 47832447049751)) (node (lf 92370185240710) (lf 6376054815) (lf 15705071722) (lf 92370185240710)) (node (lf 63225610018867) (lf 132507057660081) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 11476885643) (lf 1745097) (lf 9664512016) (lf 11476885643)) (node (lf 837756402579759242) (lf 1728595) (lf 933923) (lf 837756402579759242)) (node (lf 90068884478223274941366282) (lf 860261) (lf 1876054) (lf 90068884478223274941366282)) (node (lf 9002857885867424759956) (lf 2007257) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 96217938927759) (lf 14564335817) (lf 10201382936) (lf 96217938927759)) (node (lf 1302685) (lf 53332287348809) (lf 11677876270) (lf 1302685)) (node (lf 12685025453) (lf 129758144512202) (lf 128657893703776) (lf 12685025453)) (node (lf 4501284810151336230938) (lf 2072701) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 11879456905) (lf 14832771277) (lf 10469818396) (lf 11879456905)) (node (lf 1859747) (lf 139103322218709) (lf 12482953274) (lf 1859747)) (node (lf 96218677297294) (lf 9298226494919463764140) (lf 15704408170) (lf 96218677297294)) (node (lf 16980091067) (lf 1007679) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 1138823) (lf 16980091061) (lf 8658067569) (lf 1138823)) (node (lf 12013707411) (lf 61028331806795) (lf 10940039198) (lf 12013707411)) (node (lf 1876137) (lf 139103053717661) (lf 128655343566906) (lf 1876137)) (node (lf 11879702697) (lf 7584210991) (lf 11879702697) (lf 11879702697))) (node (node (lf 13355901063) (lf 12617973936) (lf 85771570872336) (lf 13355901063)) (node (lf 7969822186296669536392) (lf 132505178595533) (lf 1335350) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 576514084926357592) (lf 16913031292) (lf 15637749927)) (node (lf 98968060313746) (lf 132506722107568) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 918828891648401546) (lf 1026937276964864194) (lf 85772107743256) (lf 918828891648401546)) (node (lf 14832345229) (lf 16443449557) (lf 11677491246) (lf 14832345229)) (node (lf 129205167055019) (lf 495453140528414758) (lf 16912449622) (lf 129205167055019)) (node (lf 1515577) (lf 134155989614776) (lf 1515577) (lf 1515577))) (node (node (lf 113811198697611) (lf 1663051) (lf 86871887822876) (lf 113811198697611)) (node (lf 1286297) (lf 14564270233) (lf 704566) (lf 1286297)) (node (lf 1433647) (lf 1941613) (lf 15705350250) (lf 1433647)) (node (lf 102816351084699) (lf 139104664395965) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1204363) (lf 139100905906333) (lf 3187075) (lf 1204363)) (node (lf 7748434236364146507923) (lf 114912858300559) (lf 13087522846) (lf 7748434236364146507923)) (node (lf 1026919682631073954) (lf 6510338135) (lf 13826023502) (lf 1026919682631073954)) (node (lf 16174686381) (lf 7449927759) (lf 16174686381) (lf 16174686381))) (node (node (lf 900812294115631238) (lf 1728707) (lf 9664118800) (lf 900812294115631238)) (node (lf 50031738724379) (lf 132506252353743) (lf 1335382) (lf 50031738724379)) (node (lf 15637881001) (lf 15101305049) (lf 13825261646) (lf 15637881001)) (node (lf 12685058227) (lf 2007157) (lf 12685058227) (lf 12685058227))) (node (node (lf 43432789811215) (lf 113263121064130) (lf 10200989720) (lf 43432789811215)) (node (lf 423372451913875478) (lf 9003002018649834406036) (lf 11677679662) (lf 423372451913875478)) (node (lf 8633913991695816810658) (lf 16175145161) (lf 15704342618) (lf 8633913991695816810658)) (node (lf 12416622745) (lf 8389615675) (lf 12416622745) (lf 12416622745))) (node (node (lf 113811198828687) (lf 129206509461643) (lf 102265050841116) (lf 113811198828687)) (node (lf 1843353) (lf 4501428942933745877018) (lf 835638) (lf 1843353)) (node (lf 4058562945234340462606) (lf 132507057873069) (lf 16912449637) (lf 4058562945234340462606)) (node (lf 103366643761306) (lf 139104597278908) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1597587) (lf 4228341791) (lf 3350935) (lf 1597587)) (node (lf 30238650343447) (lf 113813011087502) (lf 123155906297886) (lf 30238650343447)) (node (lf 56628540203047) (lf 6376087631) (lf 15033983072) (lf 56628540203047)) (node (lf 16174686353) (lf 4722875450107926020144) (lf 16174686353) (lf 16174686353))) (node (node (lf 10403045515) (lf 1679555) (lf 9664380944) (lf 10403045515)) (node (lf 102815008776331) (lf 132506252353681) (lf 1335398) (lf 102815008776331)) (node (lf 58827026571307) (lf 1859683) (lf 138552290541646) (lf 58827026571307)) (node (lf 16443187381) (lf 139104664330421) (lf 16443187381) (lf 16443187381))) (node (node (lf 43433863667727) (lf 14027399367) (lf 10201251864) (lf 43433863667727)) (node (lf 10671579287) (lf 423386199232135190) (lf 11677777966) (lf 10671579287)) (node (lf 11879686315) (lf 4501501009324950700074) (lf 15033213024) (lf 11879686315)) (node (lf 1531963) (lf 8255266907) (lf 1531963) (lf 1531963))) (node (node (lf 9731956877) (lf 14027432139) (lf 10469720092) (lf 9731956877)) (node (lf 1368227) (lf 53332555816989) (lf 16912449590) (lf 1368227)) (node (lf 96768768688294) (lf 139104396091565) (lf 933990) (lf 96768768688294)) (node (lf 12685107381) (lf 1056831) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 10134610055) (lf 12685090993) (lf 3211625) (lf 10134610055)) (node (lf 86871620378770) (lf 62127843434513) (lf 131951999451166) (lf 86871620378770)) (node (lf 95668720124038) (lf 6375989279) (lf 16107724912) (lf 95668720124038)) (node (lf 63225878470707) (lf 132506789224625) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624369291) (lf 1876169) (lf 128652524994576) (lf 13624369291)) (node (lf 837755303000948874) (lf 63228026216531) (lf 1335410) (lf 837755303000948874)) (node (lf 102816082665643) (lf 1876195) (lf 835670) (lf 102816082665643)) (node (lf 279253966913945638) (lf 2007225) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 113810124972175) (lf 15638077641) (lf 128653061865496) (lf 113810124972175)) (node (lf 1302681) (lf 53332287348761) (lf 138550143057966) (lf 1302681)) (node (lf 15906250925) (lf 129758144512170) (lf 131956428636256) (lf 15906250925)) (node (lf 4501284810151336165402) (lf 4722929499900524331068) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 14027202705) (lf 15906513101) (lf 128653330300956) (lf 14027202705)) (node (lf 10773348927599370633250) (lf 123709890928797) (lf 12482986042) (lf 10773348927599370633250)) (node (lf 1450033) (lf 9298240007367613317292) (lf 138554169589866) (lf 1450033)) (node (lf 139100906021045) (lf 909407) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1204359) (lf 12684992669) (lf 8658067553) (lf 1204359)) (node (lf 10403111059) (lf 4058707078566841499718) (lf 95668115193886) (lf 10403111059)) (node (lf 1482925) (lf 139103053652125) (lf 131953878499386) (lf 1482925)) (node (lf 132503030849705) (lf 7449960551) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 13356032135) (lf 614467) (lf 86871082516496) (lf 13356032135)) (node (lf 1269787) (lf 114912858316945) (lf 12483584058) (lf 1269787)) (node (lf 12416589993) (lf 576514084926357584) (lf 13825130574) (lf 12416589993)) (node (lf 1482805) (lf 549502933931933746) (lf 1482805) (lf 1482805))) (node (node (lf 918828892453707914) (lf 1630279) (lf 86871619387416) (lf 918828892453707914)) (node (lf 8117414155484147122316) (lf 14564368533) (lf 13087653934) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 495452590436827174) (lf 15033172058) (lf 129204361715851)) (node (lf 31339772715033) (lf 8389615731) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 96217938911367) (lf 58829979639883) (lf 10940022812) (lf 96217938911367)) (node (lf 1286289) (lf 1008925627771322520) (lf 737334) (lf 1286289)) (node (lf 4058562945784431853606) (lf 68727060930667) (lf 16108003440) (lf 4058562945784431853606)) (node (lf 846779546229620890) (lf 139104127525053) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1335435) (lf 9298010295745849426076) (lf 3178789) (lf 1335435)) (node (lf 954848893111279762) (lf 114363102478534) (lf 113260301500446) (lf 954848893111279762)) (node (lf 1368103) (lf 6510338127) (lf 1597526) (lf 1368103)) (node (lf 11879653521) (lf 7449927727) (lf 11879653521) (lf 11879653521))) (node (node (lf 2885787659) (lf 1859779) (lf 102264245534736) (lf 2885787659)) (node (lf 50031738740763) (lf 132505178595473) (lf 1335386) (lf 50031738740763)) (node (lf 15637749897) (lf 15101305041) (lf 128656685744206) (lf 15637749897)) (node (lf 12148170901) (lf 16980549845) (lf 12148170901) (lf 12148170901))) (node (node (lf 43433863553039) (lf 109964519030918) (lf 102264782405656) (lf 43433863553039)) (node (lf 423372451913875470) (lf 423386749323591750) (lf 123156980039726) (lf 423372451913875470)) (node (lf 8633859947400709554314) (lf 16175145129) (lf 16107044954) (lf 8633859947400709554314)) (node (lf 12416524441) (lf 8255332459) (lf 12416524441) (lf 12416524441))) (node (node (lf 6420178585566483398790) (lf 927853687049044106) (lf 13087506460) (lf 6420178585566483398790)) (node (lf 1843345) (lf 4501428942933745811482) (lf 15704342582) (lf 1843345)) (node (lf 97318524510375) (lf 139104127639757) (lf 16913309820) (lf 97318524510375)) (node (lf 102816283967642) (lf 139104060407996) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 873787397950750854) (lf 4228309039) (lf 3178821) (lf 873787397950750854)) (node (lf 47830836387863) (lf 1712209) (lf 15369224222) (lf 47830836387863)) (node (lf 96218610196615) (lf 6376087583) (lf 1876163) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 132507057856721) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 11476787339) (lf 1745091) (lf 9664413712) (lf 11476787339)) (node (lf 711654513434574986) (lf 8265082710607389065360) (lf 15704809578) (lf 711654513434574986)) (node (lf 58827831894059) (lf 63229100089443) (lf 737366) (lf 58827831894059)) (node (lf 12685058197) (lf 1135041811574325428) (lf 12685058197) (lf 12685058197))) (node (node (lf 96216999387275) (lf 14564270279) (lf 10201284632) (lf 96216999387275)) (node (lf 10671579279) (lf 1777753) (lf 128654538260526) (lf 10671579279)) (node (lf 12684992683) (lf 4501501009324950503466) (lf 15369764960) (lf 12684992683)) (node (lf 67623924949019) (lf 8255266875) (lf 67623924949019) (lf 67623924949019))) (node (node (lf 11879456911) (lf 14832738507) (lf 123155772080156) (lf 11879456911)) (node (lf 1400995) (lf 68725718605853) (lf 13087752250) (lf 1400995)) (node (lf 96768768688270) (lf 139104127393965) (lf 16912449638) (lf 96768768688270)) (node (lf 12685107373) (lf 1007727) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 11208351879) (lf 1548473) (lf 3187075) (lf 11208351879)) (node (lf 83573018345606) (lf 62128917192781) (lf 10604134430) (lf 83573018345606)) (node (lf 7046897705) (lf 1843297) (lf 933955) (lf 7046897705)) (node (lf 63225610002451) (lf 132506990739664) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 13624500363) (lf 1745101) (lf 131951059927056) (lf 13624500363)) (node (lf 1286173) (lf 14228807874) (lf 16912769148) (lf 1286173)) (node (lf 129204361732267) (lf 1908965) (lf 15704342614) (lf 129204361732267)) (node (lf 279253966913945622) (lf 1908953) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 113811198713999) (lf 14027399305) (lf 131951596797976) (lf 113811198713999)) (node (lf 1302673) (lf 15101272277) (lf 12482723894) (lf 1302673)) (node (lf 15906349229) (lf 1062978719843958954) (lf 15033319520) (lf 15906349229)) (node (lf 4501284809600976371738) (lf 4612235521360850026556) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 131951865233436) (lf 7674638247921714299016)) (node (lf 1384611) (lf 139103322218701) (lf 123157785346106) (lf 1384611)) (node (lf 62125695688721) (lf 7584211051) (lf 16107061360) (lf 62125695688721)) (node (lf 139100906021037) (lf 909375) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1335431) (lf 16980091053) (lf 8657969249) (lf 1335431)) (node (lf 12013723795) (lf 4058707078566841499662) (lf 10603642910) (lf 12013723795)) (node (lf 1876141) (lf 1008927826794610844) (lf 12483182650) (lf 1876141)) (node (lf 11879702673) (lf 7449960527) (lf 11879702673) (lf 11879702673))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 10939924496) (lf 7305658333200028598407)) (node (lf 32437673631771) (lf 123709085573321) (lf 1597603) (lf 32437673631771)) (node (lf 11879653513) (lf 576514084926324816) (lf 13825163342) (lf 11879653513)) (node (lf 3825639475) (lf 549502933931802674) (lf 3825639475) (lf 3825639475))) (node (node (lf 1171471) (lf 56630687948871) (lf 10939990040) (lf 1171471)) (node (lf 1302559) (lf 16443482325) (lf 113261375242286) (lf 1302559)) (node (lf 129205167022219) (lf 1908841) (lf 1876058) (lf 129205167022219)) (node (lf 12416622745) (lf 8389615723) (lf 12416622745) (lf 12416622745))) (node (node (lf 113810124955783) (lf 99740291179273090748661770) (lf 95667980976156) (lf 113810124955783)) (node (lf 1843357) (lf 67626206978075) (lf 15033172022) (lf 1843357)) (node (lf 4058562945784431853582) (lf 139104396091627) (lf 933989) (lf 4058562945784431853582)) (node (lf 103366643826858) (lf 139104597410012) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1597579) (lf 4228341815) (lf 3195173) (lf 1597579)) (node (lf 954862087519273109) (lf 114363102478478) (lf 10603905054) (lf 954862087519273109)) (node (lf 30239724216359) (lf 6510338079) (lf 1597530) (lf 30239724216359)) (node (lf 16174686377) (lf 7449731119) (lf 16174686377) (lf 16174686377))) (node (node (lf 5033385995) (lf 11953940565911115726914) (lf 13087408144) (lf 5033385995)) (node (lf 102815008792731) (lf 132506252353741) (lf 15033720928) (lf 102815008792731)) (node (lf 8560118009301034123400) (lf 15101272273) (lf 131955220676686) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 16980549813) (lf 16443154611) (lf 16443154611))) (node (node (lf 25840603750411) (lf 1646665) (lf 13087473688) (lf 25840603750411)) (node (lf 423372451913842702) (lf 423386749323591702) (lf 11677769774) (lf 423372451913842702)) (node (lf 8633913990596238000266) (lf 1080992018976014504) (lf 933978) (lf 8633913990596238000266)) (node (lf 1515689) (lf 8255332443) (lf 1515689) (lf 1515689))) (node (node (lf 7600770206283894702214) (lf 1053954476615417994) (lf 113260167282716) (lf 7600770206283894702214)) (node (lf 1008893188419813520) (lf 1810525) (lf 16107044918) (lf 1008893188419813520)) (node (lf 97318524510351) (lf 139104127639725) (lf 15704342630) (lf 97318524510351)) (node (lf 1548349) (lf 1056891) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1105927) (lf 4228309023) (lf 3162443) (lf 1105927)) (node (lf 47832447000599) (lf 62128917192783) (lf 10604036126) (lf 47832447000599)) (node (lf 95668787273890) (lf 6376054863) (lf 1597542) (lf 95668787273890)) (node (lf 1466419) (lf 132507057856689) (lf 1466419) (lf 1466419))) (node (node (lf 13624270987) (lf 1679561) (lf 123154966773776) (lf 13624270987)) (node (lf 837756402579759250) (lf 8855446076609772716176) (lf 16107462768) (lf 837756402579759250)) (node (lf 58827026554891) (lf 125359560868002) (lf 15033172054) (lf 58827026554891)) (node (lf 16443220149) (lf 2007273) (lf 16443220149) (lf 16443220149))) (node (node (lf 113809185431687) (lf 15638012103) (lf 123155503644696) (lf 113809185431687)) (node (lf 87421510402190) (lf 53332287348821) (lf 131953073193006) (lf 87421510402190)) (node (lf 15906218155) (lf 130307900137643) (lf 15033221216) (lf 15906218155)) (node (lf 4501284810151336230954) (lf 8255135803) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 14026940559) (lf 15906480331) (lf 15369207836) (lf 14026940559)) (node (lf 1466531) (lf 68725987057693) (lf 113262180548666) (lf 1466531)) (node (lf 96768768655502) (lf 8855504637150434525356) (lf 131957099724906) (lf 96768768655502)) (node (lf 12685107357) (lf 1007711) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13355835527) (lf 1548465) (lf 3219847) (lf 13355835527)) (node (lf 86871620378758) (lf 62128917192721) (lf 138549069316126) (lf 86871620378758)) (node (lf 11879653543) (lf 4722803383716721393744) (lf 1597554) (lf 11879653543)) (node (lf 102816485367955) (lf 132506990739632) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 42333143965709) (lf 1876173) (lf 9664610320) (lf 42333143965709)) (node (lf 414364153013288972) (lf 14564368595) (lf 11677384750) (lf 414364153013288972)) (node (lf 129205167038635) (lf 1941733) (lf 16107044950) (lf 129205167038635)) (node (lf 279253966913847318) (lf 1908921) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 96217938911371) (lf 15638143177) (lf 10201481240) (lf 96217938911371)) (node (lf 1843359) (lf 14564368537) (lf 1597494) (lf 1843359)) (node (lf 15906218125) (lf 129758144315562) (lf 138553498501216) (lf 15906218125)) (node (lf 103916399648939) (lf 139104664527069) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1204243) (lf 15906480269) (lf 10469916700) (lf 1204243)) (node (lf 1417385) (lf 123709890863261) (lf 15369453626) (lf 1417385)) (node (lf 11879702701) (lf 7584211047) (lf 138554572243056) (lf 11879702701)) (node (lf 139100906021021) (lf 778303) (lf 139100906021021) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160e21b817d0999 0xe061bf83810a55 0xa3a2c2c2590485 0x134a2c3c29304a6) (w 0x135a2c4c5710706 0x16262c4837f071a 0x1b22c5c04902cd 0xa94147406d806a)) (q (w 0x163605684fc854b 0x163e2a480ad0a01 0x16462b8829f0871 0x10022c9c0490871) (w 0x8b41ac459586fe 0x9cc2c245978452 0x166e0a181788b33 0xc9a2cec11302c9))) (q (q (w 0xe142b8459f853e 0xc2c29a45a186fa 0xc442a245a38612 0x3322d1c5a30a6e) (w 0xdc1af45a5815a 0x24c06745a782ea 0xfa22d5c2170b53 0xe722d6c15502ae)) (q (w 0x71c08545af86ce 0x143425580148b63 0x12fc03584e08b67 0x16de104849e8b6b) (w 0x12222dcc3110921 0xf2428445bb841e 0x12b400a45bd89f6 0x144c00a44ad8a1e)))) (q (q (q (w 0x129400a44af895e 0xbe412144a589ea 0x7342d842fd85fa 0x16c60e181be89eb) (w 0x2de05c800b016d 0x5205cc2a10485 0xd041f342a18962 0x128c00a44b1867e)) (q (w 0x60c08544a389be 0x14e425584c903e6 0x13d22dfc15909f2 0x7d40fc856d097a) (w 0x170e03581748b83 0x12ae29c84ab0215 0x79a117c415045d 0xfa220ac0f501ee))) (q (q (w 0x13d42e2c33f0682 0x12f40854415882a 0x73420a84bd8ada 0x7e40f444f5838e) (w 0x171e0a181728adb 0x1726059805f01ad 0x35a2e5c14306bd 0x62411145cd80d6)) (q (w 0x1746113824c8b9f 0x14d22dcc5b9091d 0x16e62dc8319062a 0x174e24b838b0919) (w 0x128625084c50029 0x1756292838b0a75 0x12a628584a90029 0x175e24e83350931))))) (q (q (q (q (w 0x1766031814102e9 0xe8a2edc21902d1 0xdfc2bb45dd8246 0x97c1d145df870a) (w 0xbd42a245e184b2 0xada2f1c4750abe 0x7622f2c239047a 0x9ec1bc45e78336)) (q (w 0x40c09583a3073e 0x17ae00280ba8bd3 0xde22f6c17d0725 0x66c0e04379867e) (w 0x103420e84088bdf 0x4cc09b80fb0002 0x103614583a2826f 0x22f8c0d50921))) (q (q (w 0x1742000c40b0812 0xd941ed425384a6 0xa4c129828e8813 0x5d409881da84a7) (w 0x5dc0a9814e8817 0x65c0de45f382f2 0x3cc07a81788beb 0x3cc08b45f38be6)) (q (w 0x63c1068222822f 0x90a2fbc0ff0202 0x44c0b545f98552 0x3e419d83368bf7) (w 0xe401d83608bfb 0xd401b83608bff 0x180e1b3835a8c03 0x79a302c14302e9)))) (q (q (q (w 0x66c0dd460783f2 0xeac0f783ea8377 0x182e1b383e68c13 0x6f2306c3630725) (w 0x66c0de460f8126 0x5540ac81748c23 0x184e08f817482b3 0xdda15cc2b90751)) (q (w 0x7e40f543a98732 0x105e20e84168c2b 0xfaa20ec2ab0661 0x5ec1c9461783f2) (w 0x19c01080d68c33 0x18761b283928c37 0x90a30fc06b051d 0x44c1a1462185c2))) (q (q (w 0xe9e0cd83a68c47 0xa4a153c2a70171 0xaac146462580d6 0x113c22380148c4f) (w 0x3f607e8014888f 0x5a2158c2b10485 0xf9a227c43302fa 0x2ac23842c38586)) (q (w 0xbd41ed46298a6a 0x12fc024842a8c57 0xfde1fb80ca8c5b 0x18be18c80950195) (w 0xbaa318c4050801 0x18d61eb86338576 0xe7a31bc0a70c5d 0x84c0654639831e)))))) (q (q (q (q (q (w 0x2b4176463b815a 0xb7616e86208c7b 0xbb2157c2af0561 0xac61e982650152) (w 0x1664121827b06b9 0x6dc0f3435d84b2 0x12c0664599835e 0x84c05380ca8c43)) (q (w 0x184e30981788c7f 0x190601d8033051d 0xb42321c5890801 0x2a40654645812e) (w 0x192602580ce8c8f 0x192e10b80990195 0xc8a326c2f10645 0xe2c200464f85ee))) (q (q (w 0x7fc233465189a6 0x7fe17882f309b6 0x12fa329c3cb0801 0x85c3074655842e) (w 0x195e14a83248c1f 0x121232cc3c90801 0x91c142465b81be 0x12fc10b865a850b)) (q (w 0x7c405581d88cb7 0xa3c00f828c8cbb 0x197e0c78222803f 0x7e146801f0499) (w 0x32a126c2470599 0x9a400f46618126 0x199617884ca8cc7 0xbb231ec3d70c79)))) (q (q (q (w 0x75a333c3d70156 0x195424246698262 0x17f611685fc8cab 0xed208dc0f30235) (w 0x89c12543b58682 0x68e07b81a28497 0x52a0a4c0f50291 0x3d40a7414b81ea)) (q (w 0x53607a814c829f 0xaf2136c22904d9 0x3cc08c422b8456 0x68607b81a08233) (w 0xdda137c22904dd 0xcf41a742bd867e 0xdde19f837a869f 0x4e219bc0f9066d))) (q (q (w 0x894133413981e2 0x99e19c8348844b 0xea2187c30f0b55 0xc5431d4339867e) (w 0xdee203859e8693 0x7021d4c5c109e9 0x3c409b44f5841e 0xb4618582d0826f)) (q (w 0x18822cfc2130c6d 0xc24326431b8636 0x170618482ea8b57 0x3ea310c2db0c89) (w 0x104207dc41f081e 0x3cc00a440f8826 0x3e607c801481e7 0x5207ac0f50029))))) (q (q (q (q (w 0x120c00a40f781ee 0x104e25980148823 0x5220fc4bb0029 0x119400a4483896e) (w 0x12ce25a801488cb 0x42a00ac4270029 0x340854007800e 0x46008810a801b)) (q (w 0xa82085c4a70215 0x8b419b42a18a2a 0x3e611680f8866f 0xce2085c5150215) (w 0x122c208433984f6 0x104e28b84128823 0x120a20fc51f083d 0x11b423244278a36))) (q (q (w 0x11b628c84b288cb 0x105200ac42f0029 0xc64325441583f2 0x120e18a863c885f) (w 0x18d2253c4050b55 0x91414644b38622 0xe141328284896b 0x12de1c28400850b)) (q (w 0x12ee006800701ed 0x7622d5c0390299 0x2a42174635815a 0xa3401b826e8c6f) (w 0xbd4158463b8522 0x4400384a08563 0x2a431744a1801a 0x39c22484670c7b)))) (q (q (q (w 0x7e41f6464581d6 0x193604c80ce8c97 0x37c26486450909 0x19ae1e786328c8b) (w 0x13440e481cf0941 0x121431e84488cdb 0xbaa337c0df01d6 0x174414846718156)) (q (w 0x19ce13780370006 0x3ca33ac3cf0801 0x2a40664677803a 0x10a424284670096) (w 0x93615d824c890b 0x33a33cc0470525 0xdac1cf467b812a 0x2a417a82ea8cfb))) (q (q (w 0x1a061e782e88cff 0x1282341c27506b1 0x7fc1f644a189a2 0xa0c18f41ff85de) (w 0xa0e15d840105d2 0xc0e18183050485 0xe7a161c2c10585 0x68a182c3a104b6)) (q (w 0x7b40f5831f8356 0x96412f85ae8d0b 0xd6409f83768d0f 0x4fc0f5468986c2) (w 0xbdc192468b83ea 0x1a3e14b83248d1b 0x90a348c36906b1 0x161216fc2e305be))))))) (q (q (q (q (q (q (w 0xfb22c2c2c104f2 0xfaa349c36f03fa 0x68a34ac3af03f6 0x1a5e0f381eb0112) (w 0x136426583cf0ca1 0x1a660db83b48ca3 0x82e1b7820b07d9 0x119a34dc3af0941)) (q (w 0x82e17782f30416 0x12d234ec1f50445 0xb3616682e904c6 0x12d61468255003d) (w 0x89234fc2690485 0x90a20bc22f082e 0xdbc1f446a1875a 0xb5c01784168d47))) (q (q (w 0xb3417482eb05b2 0xb661e78642805f 0xc94017827105d1 0x194426384c3099e) (w 0xaec1e783510992 0x1352017c6570992 0xf3c0178271896e 0x133426c84cb09a6)) (q (w 0xb3615d82cc805f 0x1282175c2690d21 0xc1a1a8c2070406 0xd441f544178472) (w 0x95e12b828c896f 0xe72152c2690549 0xa8c2fc44c384ee 0x135611b8662899f)))) (q (q (q (w 0xd9c34382c30485 0x17e604c83488587 0xbc266866509b5 0xd6c13581488c87) (w 0xd9c10581ff06b2 0x134c2fe82d904e2 0x133426584d9079e 0x1944263802f0c86)) (q (w 0x7fe13d8242805f 0x254105c2bb059d 0x9c6073802e84d7 0x1324233866f0995) (w 0x18ea017c271005e 0x1914265427184aa 0x8dc1618270859f 0xd341e084b684e3))) (q (q (w 0xd441d783ea85b3 0xe8c1b9818f0942 0xfa216cc2d9073a 0xf04121835104fa) (w 0x1344262825f069a 0x934269425f8582 0x1a8225bc2d50992 0xd441f683eb06e2)) (q (w 0x1344262834b069a 0x12841d783c289a7 0xe8c1b9818f0cda 0x62c34d4643873a) (w 0x19161a883a107d2 0xdcc1cb866d0445 0x190c1a683510c8a 0x12de25b84d88c87))))) (q (q (q (q (w 0x136c20384d70c86 0xb1c1214645880a 0x134c1a8827907d2 0x131412d8395069a) (w 0xebc1f444d389a2 0x18e40c583510942 0xf841114351873e 0xe641b9866d0786)) (q (w 0x191425b84d306a2 0x136c20384d7098e 0xbb225bc4cd080a 0x12dc265464585e6) (w 0x39c0768484896f 0x12dc26584c701be 0xe541f34485805e 0x131e15d8680896f))) (q (q (w 0x97c121827d0739 0xb0426884c504e2 0x135c20284db05b2 0xbcc190425f880e) (w 0xeb41f5820908ce 0xa8c15485850486 0x131416a825f052a 0x101426d84cb09a2)) (q (w 0x19b212fc40709ae 0x134c1a883c306e6 0xa8c1548243075a 0x135c26d825f0c86) (w 0x13442628407080a 0x1332017c485005e 0xfa2017c02f059e 0xa7c346425f82b6)))) (q (q (q (w 0xb661998342859f 0x1952190c3f30645 0x4c40b3433381b6 0x12160a181ec86a3) (w 0x1392268c32709cd 0xdf430e44d385e2 0xb6c18583268c3b 0x19460a381ec8c87)) (q (w 0x5d2204c3c70811 0xbec121465780ba 0x6ac0f642fb85fe 0x3425142ff83d6) (w 0x10aa331c4e90022 0xe1427546658532 0xdfc275466f89da 0x6240b9468189de))) (q (q (w 0x198e00386628d0f 0xf042fe86830c15 0xb0e2d783670586 0x1382348c3bd0739) (w 0x138c1788283059a 0x1a441b482dd09ce 0x13a426f82c309e6 0xfd41fe83f105aa)) (q (w 0x1394278866f07f6 0xe2c27542838d02 0xb360a181ea8587 0xa541fd83f1064d) (w 0xaac34043fb85aa 0xb0e16184e10506 0xb0c27383fb0505 0xb0e2cf84688507)))))) (q (q (q (q (q (w 0xfee309811902f1 0x5da0d5c1ab07d5 0x1ac148466f8312 0x1a6e139826e8d23) (w 0x9b2350c6910526 0x1a961b0835b04ee 0x138a331c4e90cc5 0x8c04e46a785b6)) (q (w 0x1aae09181188d53 0x1ab60fa81f30cc5 0x1abe0f5808903cd 0x1ac6215829909cd) (w 0x12fc2da80590cc9 0x71c0e6866280b3 0x2a418a80cc8b6b 0xd4e09a83528ccb))) (q (q (w 0x157a359c1af0345 0x21c07b46b58c3a 0x46407f814e81ef 0xa422f9c5f307f6) (w 0xcd41a2469b8d36 0x1a160a086848d6f 0x1ae607a80f302f1 0x1aee11382290c49)) (q (w 0x1af627e81350ab1 0xfac1f4827d060d 0x1b060be842c8d7f 0x592361c279056d) (w 0x62c34e46c582f6 0xf8e1f186988d8f 0xd5234cc13503ad 0x2c04e435586ca)))) (q (q (q (w 0x44c2ab409d8006 0x1b2e19a83a48d93 0xd82366c34b0739 0x1092367c35b04ee) (w 0x10c2368c04d00a6 0x1b46368848d0092 0x121a369c24b004d 0x139a36ac219042a)) (q (w 0x25c0e046c98d92 0x1b661b5835a8daf 0x19161ff83f90c89 0x15a40068007083d) (w 0x60c0bf80068db7 0x60c0bf84ba8dbb 0x1c07a81728dbf 0x1c079810b001a))) (q (q (w 0x1c25246e1801a 0x12b2371c4ff001a 0x121a372c00d000e 0xfe417645bb8b76) (w 0x1b82373c26507fe 0x17c24a46e18216 0x1ba60a0800d02ea 0x1c375c0db0929)) (q (w 0x1ba415086e08ddb 0xa8633182170dda 0x85c15086eb0021 0x1abc20842a18cc6) (w 0x5d40b9801d0066 0xffc1f983248dd3 0x1ba637481ea8dd7 0xcc33b46ed8276))))) (q (q (q (q (w 0x4ec33bc17502e6 0x1702377c21709be 0x1abc37745c18576 0x36c37681eb0276) (w 0x71c15081f50276 0x1b5419942a1839a 0xa86150833381b6 0x1bb610b821309b9)) (q (w 0x16ea371c0110dc5 0xa8615086ed01b6 0x1952322c2650c89 0x88415046558daa) (w 0x1bb637685ba8543 0x1b82377c6af0ced 0x1bbc0f546e18022 0x1254370813b0ddf))) (q (q (w 0x3420846f18916 0x12540088495000e 0x19de0c086768de7 0xe7c1d1827b06f1) (w 0x1bd614c832486f3 0x5ca0d8c1b103cd 0x170237bc1250242 0x7f434b45c187f2)) (q (w 0x4ec0ac81ea83fb 0x6c60d481b082b3 0x1be614c829f0a5d 0x1bee17882f30901) (w 0x13f405980b1095d 0x170617985c08dfb 0xe8a37fc3ff06f5 0xbcc23542af855e)))) (q (q (q (w 0xbcc234470189fa 0x1c161b3839e8e07 0x194090c1210231 0x13f2032c17502e6) (w 0x73c003470781be 0x1c406b47098392 0x854272407181ee 0x854273470b8996)) (q (w 0xbdc2a8470d899a 0xc1a37dc6fb08e6 0x68c0f6470f8582 0x13bc10a84d68e23) (w 0x138c10a84c88e27 0xb6c1ff83208e2b 0x1c2e179870a8643 0x1c5e21482150855))) (q (q (w 0x104238cc27d0579 0x198a38dc4a3042e 0x1a9238ec6f3042e 0x50c1b0471f8286) (w 0x1c8e04b82d08e43 0x139a2f1c6fb0bc5 0x126a392c493042e 0x1392393c4ef042e)) (q (w 0x1c641f5472985ea 0x1cae0d9871987d2 0x1cb60b9814306f1 0x6e00d802102ed) (w 0x1cbe0c281810de5 0xc0c13c82fd060d 0x8f415a4279858e 0x1cce0fc82228e63)))))))) (q (q (q (q (q (q (q (w 0x1cd624e83cf0921 0x9e61f4827907d9 0xfa2338c3d70ce1 0x88a39bc3af03f6) (w 0x7ec1d18739877e 0x1cf60e483c28e77 0x125424583950b0a 0x9c4126848c872b)) (q (w 0xb5416082430922 0x127424b81c90786 0xebc24a848b091e 0x1cf2138c31d0b46) (w 0x9c424982fd05c2 0x9f41ca873b072e 0x122c1d786950e6e 0x63c1d142e1892a))) (q (q (w 0x12542458585072b 0x73c1e1473b869a 0x63c1cf83df0e7b 0x1cca39dc34d0e76) (w 0x1d060c7873f839e 0x1d0e246824d0921 0x1bca1d2c5d70749 0x1272170c2e10e82)) (q (w 0x1cbc0a443a5874a 0xd6c1ac8705007a 0x125c0cd83a506ce 0x40424a8337090e) (w 0x12741e883ab069a 0xd3439e82e10912 0x111404b8610866f 0x121c2dd848f093a)))) (q (q (q (w 0x12241e181c30396 0xae416541cb875e 0xb2e1b383e88573 0x124423182bb0ce1) (w 0x125424582ef0606 0xae412143a5893a 0xf9c2eb81b506e2 0xc2c1d2860b07d6)) (q (w 0x12741e884950916 0xbf425b83308573 0x12740cd82b90926 0x72c1a58487091e) (w 0xcdc37983af092e 0xb8424484950916 0xae610183ea8397 0x80c1f442e18782))) (q (q (w 0xb84160824306e2 0xd341a583c10de6 0xb860e584950916 0x124a17ec3e50739) (w 0xfa41b8827105ba 0x12542c282fd075e 0x1cec37942718916 0x9c617081cb04e2)) (q (w 0x127407782ad0e85 0xeb41f585b7092e 0xb74121848f0b46 0x63c1cf837105be) (w 0xb541ec84950916 0x72c379839504b2 0xae20e5c27105c2 0x72e13881cb075e))))) (q (q (q (q (w 0x18f2138c2f10921 0x37c27342b987e6 0x112c37686a705c3 0x19c217ec20f03a6) (w 0xb6c292433785e6 0xb6c22d439588a2 0x81c11143a58ab2 0xd40b943c182fe)) (q (w 0xbf606d82fc806b 0x74c17e82130b75 0x1094167846285fb 0x169a167c0e901c6) (w 0xd40bb4145828a 0xaac15986d0806b 0x73c0e486f28567 0x8dc137858687cf))) (q (q (w 0x12de1a68378892b 0x161610b80df0931 0x15e22d3c2370c75 0x16de16a856f049a) (w 0x12a22ddc2470d6d 0x3da2ebc0f30d76 0x182e0f481eb0282 0xb92207c40f0831)) (q (w 0x2741378237047a 0xce60ad8338847b 0x18721f1c2c707c5 0x4425d44198806) (w 0x187615486cc8977 0x82a204c4030811 0xc4c142463b8622 0x19fe18a867e850b)))) (q (q (q (w 0xac232ec3c90cb9 0xc542d242b18626 0x936189824c8b4b 0x1a3a189c3190c99) (w 0xf541a9464d880e 0xfde1fc83f686a7 0x19aa185c30b0c41 0x3fc25b46218622)) (q (w 0xba618882e88cd7 0x9aa347c3090649 0xc6433d426b862a 0xb3e20382ce862b) (w 0x27a18cc3090645 0x9b204dc09b000a 0x27e1ac835b007a 0x19fa25dc10b0975))) (q (q (w 0x84c2d2467b8792 0x169610b83128427 0xd4a186c30d0c99 0x2c34243538712) (w 0x19fe03586a08c9b 0xb3a188c311098d 0x55c15e42cf81b6 0x374074809a898f)) (q (w 0x1a8601d826e8d0b 0x134235bc4ff0dc5 0xbf41ff83f301be 0xc2f542fd841e) (w 0x74c17e86ec89a3 0x13bc14f82e085fb 0x17ae0c381890856 0x1bb410884bf02ee)))))) (q (q (q (q (q (w 0x1b3617e820f03a6 0x1bb406e80df0d61 0x1ac617e820f03a6 0x139a371c0250d55) (w 0x37406f842b053e 0xa4437183a309de 0x1ac427082fd052a 0x1b340e986ed041e)) (q (w 0x12fc0e986ed0bd6 0x17ae17e820f0422 0xbf42f5805905c1 0x83c10881d30dda) (w 0xffc1f9864e80b3 0xf40ab814e841f 0xcfc1cf421186ae 0x12542e842e1867a))) (q (q (w 0x94a2e8c67f05fb 0x3b421245eb807a 0x1ac614b829b0926 0x522366c24d0a89) (w 0xf61ad8359007a 0x14a20a4c21b07d1 0x124210dc4370536 0x1b3c1bb472f8c76)) (q (w 0x4435c437786b6 0x42c36e800d0e77 0x1cb236ec17f0306 0x1a743708733069a) (w 0x16424485cf03e6 0x1802396c18905c2 0xaac037873d8bfa 0x6240a1817500ee)))) (q (q (q (w 0x1d0434687248e83 0x4541d18379052a 0x127c231872d0246 0x1ccc0f981f70dc2) (w 0xffc1f985cf0d3a 0x164244818905c2 0x1a760a186e88d1b 0x1224357813b07cd)) (q (w 0x50437746e980b2 0x6243748411001e 0x1ba610e80590912 0x1409d867703d5) (w 0x1ba41f386778012 0x1a3402c8489043a 0x1ba60a1866a8d1b 0x1cb62e7834d0d59))) (q (q (w 0x13b427280a90c89 0xd8c1a6839e8e83 0xbdc1fc83f307b6 0x1ccc27980e308d2) (w 0xa842e781ef0d5a 0x85c37680eb09ce 0x1b9a1edc1890d1a 0x138427684e50152)) (q (w 0x13cc2348729042e 0x5cc0a181f903ee 0x1a3410b81890dda 0x1b9c38485ce8dcf) (w 0x3fc08a817700d2 0x1d0208ac18905c2 0x85c2738469042e 0x173c33b87088dcf))))) (q (q (q (q (w 0x62417081150d5a 0x456376868d042e 0x19de15682ab01dd 0x173a022c27f0089) (w 0x1ab413fc0110392 0x1a3410b818905c2 0x1bb40a0871b0276 0x73c2e74729822a)) (q (w 0x1cb23a0c6ed03ee 0x1d0433b83a30256 0x85c1ed81890e52 0x42394c6ed0d1a) (w 0xb84396812b0392 0x45438d86ed0312 0x5da396c68d042e 0x1b9c076806f0242))) (q (q (w 0x62439683790e66 0x45437681410276 0x1a3410b872909c2 0x7dc3a0827e8243) (w 0x50409d871b0242 0x454376818905c2 0x1bb401981ea8243 0x173c37b811884ff)) (q (w 0x5cc08a86ed03ee 0x1aac1d146e78312 0x1ca60c486770def 0x1ab40fa812306f1) (w 0x85c019827f0c2a 0x5d40b986ed0d1a 0x1bda13fc1890242 0x1ca413f806f00ee)))) (q (q (q (w 0x4840b981750dce 0x48608a83db0312 0xe8c35781230d59 0x85c02a80770e36) (w 0x5d40b981150d1a 0x62437681210286 0x62439e817480ab 0x9fe37681210286)) (q (w 0x1abc33b85dd0d59 0x15413f871b00de 0x50c0b981750dce 0x1bb41ed81150242) (w 0x15634682170312 0x4560fa81f30dc1 0x1952042c08503d1 0xd9c325412180aa))) (q (q (w 0x2a417a862084ff 0xf6e00280b486f3 0x1c006801101f1 0xa6c29840f98676) (w 0xbd42a745dd887e 0x1614276462188fe 0x118c10b84688b0b 0xfcc26983248d1b)) (q (w 0x1c9c215829f07fe 0x39c39280e50242 0xa7c37544d38d1a 0x3942698217084a) (w 0x1c9c34680e70e4a 0x134c10b82710242 0x9c634680e70e4a 0x134e248821709c9))))))) (q (q (q (q (q (q (w 0x1b9e13886ad85ea 0x1bae0e781830445 0x4c40a183550b09 0x7ac01d80b486ab) (w 0xfe41aa86f78d5e 0x484393865507fa 0x1bb413880bd03de 0x85c246435584c6)) (q (w 0x85c215471b89c2 0x48439386b10536 0xd942e585848537 0x1864111458586c6) (w 0x1c9c2c283fd07e6 0x19540f783550242 0xa6e37680ed0536 0x161638e813b0d2d))) (q (q (w 0x7bc375829b0392 0xa6e38d86ed0caa 0x161632a85850dd9 0x95e1a7825b04ad) (w 0xcbc25a82270519 0xa3c11380b884b7 0xec40b782930b0e 0x95c12d83c30b32)) (q (w 0x161408481c90446 0x1bb432a86eb0536 0x2e61aa81ef0242 0x1c9a12bc1430ddd) (w 0x1c943738121061a 0x4ec32b425b8172 0x88c15083e701de 0x96c38d86550dda)))) (q (q (q (w 0x7bc13880bd0172 0x61c16780ee84b7 0x1c9c32a83ff04b6 0x1c9413880bd0242) (w 0x1a9c22540bd8172 0xa7c21580e904b7 0x2f410b8323064a 0x48439383ff07e6)) (q (w 0x2e605c87250dce 0x2f624c821709d9 0x50c138c5fd06b5 0xd9405e86ed06c6) (w 0xa6e32a81210e4e 0x8b411482330d11 0xb3e2fe83768543 0xc36090865502fe))) (q (q (w 0x7dc346862b09a5 0xfcc150830d0dde 0x1bb432a83d907f2 0xa6e14d80b90242) (w 0x48439382f50811 0x134c14d80bd0172 0x1c941788408861b 0x134c186868d01ce)) (q (w 0x2f405c81210e4e 0x1024393429b8536 0x50c05e80b90242 0x2e632a86ed0536) (w 0x2f605c82f109a5 0x39c34686ad0171 0x83a05cc0bd0e4a 0x41439540bd85b6))))) (q (q (q (q (w 0x83c39f86f0841f 0x88410e849f0d3a 0x122432a80b900aa 0x17f41b0420f80b2) (w 0x7ac1f580c10dee 0x7e402a85990e32 0x1ccc0c183c10e3a 0x16424480b9093e)) (q (w 0x1c640a18655041e 0xf040c1871d075e 0x15424f81f90e66 0x16424486550172) (w 0x56c1ad4055841e 0x5f4212420f86ee 0xc3633b83a28537 0xd84300828b00dd))) (q (q (w 0xd56123848c80df 0xd961f1832b0785 0x44006800708d9 0x1c07a43e38ac6) (w 0xdc415a43e78022 0x13821ffc39f0746 0x76a204c52b0226 0xcd431141db80b2)) (q (w 0x16ec25444b58712 0xa3420f85b30226 0x14641c484a30826 0x89c00483670672) (w 0x13141148013001e 0xe242b744c587d2 0x16426044d3871a 0x29c2394563805e)))) (q (q (q (w 0x84e06682130b0b 0x14f22ddc38902cd 0x168c2a5852d0b6e 0x13e4135844c8b6f) (w 0x4d40f5850709f6 0x1b442db85bb0262 0x169c09081cb005e 0x95438780d90182)) (q (w 0xfac2d182c10486 0xf0c16a82df05ba 0xd9c1b88339072e 0x173c26283e9067e) (w 0x88c0c5819302f6 0x104c0cd86ca84ab 0xf340f384a50cc6 0x1b6c07a860307c6))) (q (q (w 0x42c008800d000e 0xd041d780f90976 0x62c32f82550756 0x1a6425042558446) (w 0x3d430183e30d0e 0x42c07c81ef01e6 0x1adc0cd83d100b2 0x9ae10181f9040e)) (q (w 0xb82250c0490bb5 0x80c00384c5843e 0x322d3c255040e 0x198c36d826b098a) (w 0x169c12a82070406 0xe741948306898b 0xcf419f84b10786 0x441a0823f0482)))))) (q (q (q (q (q (w 0x80c1048207098a 0x1ac2f9423f84aa 0x3bc014812f0236 0x2c002870507fe) (w 0x1a1405b808a8053 0xb1415f802901ba 0x178419782df0486 0x6841f083710786)) (q (w 0x8240fc839f0746 0x9541a681030406 0xa6009823f031e 0x46e1e182e307fd) (w 0x46c097c3e10c71 0x63c12a820901de 0x82a08dc23f069a 0x128c20f84ad0132))) (q (q (w 0xb7c004800f0b66 0xe7c1f083c305aa 0x3bc08d83a30546 0x40c10482070396) (w 0xd34014818f04aa 0xa4a08dc5a3047e 0x2ec03380d70d52 0x184129406781fa)) (q (w 0x35a030c0670006 0x9bc01d828b047a 0xf0c172823500c2 0xa8c154839f07c2) (w 0x1c1410481f90746 0xd3408d80db0052 0xa611f818f04aa 0xee1e185e107fd)))) (q (q (q (w 0xea030c3d10bcd 0x63c12a8029025e 0x952014c23f069a 0xee11f834d025e) (w 0x116c053862f0a79 0x8240fc850308f6 0x72c09080e90e0a 0x63c1a6802901ba)) (q (w 0x19e12a8207047e 0x14d413282f30905 0x93422940bb8c5e 0x11c207ec45508be) (w 0x14da05dc62f0176 0x3f405d855d0d9a 0x114415c83268177 0x14a4293846f0a4a))) (q (q (w 0x116205dc5a30176 0x2ee05d853b0c5e 0x2ec07ec0ad0b09 0x13e412684f68177) (w 0x2ec283850109f6 0xb541d1830d052a 0x3a410481f90786 0xa406e81cb0242)) (q (w 0x81c11f818f069a 0xa601d806704aa 0xe8c1f0832f0785 0x63c1a68029073e) (w 0x1ada014c255047e 0xcd40f3866d06a6 0x104c07a826b0d0e 0x198c08586db01e6))))) (q (q (q (q (w 0x12ec008800707c6 0xd8c1b38373001a 0xa40e781c9067e 0xec0a4839e8077) (w 0xa601483bf0776 0xee10a81130375 0x18ea033c1f907d1 0x114a05dc09705b6)) (q (w 0x13b2079c0990126 0x12ba08dc4dd026a 0x4be0068011000e 0x5d20a4c0590375) (w 0x6ee001801d029e 0x72e05580ad08c5 0x138a11ac0a908d5 0x8f6079844b012a))) (q (q (w 0x104a097c555025d 0x15840068011000e 0x93600886da847f 0x12412ac1130bb5) (w 0x10b4280848904d7 0xaa602486648547 0xe8a15cc5a30801 0x1640ec42bf855a)) (q (w 0x596098816483b3 0xa22171c2bb074d 0x32a144c2470716 0x123a172c059047a) (w 0x2b429a430d8092 0xcbe02c84008653 0x123c02c86350a69 0xdce187845286a7)))) (q (q (q (w 0xd4a1d3c0590815 0x38c17243538796 0x2b41a981f108e2 0x66c24785350b72) (w 0x18c429b435389c6 0xd4c2a043e38b46 0x19a40ba435389f2 0x100c15c43ff80b2)) (q (w 0x14fc1bf853a8573 0xae220fc1890817 0xd4c1e5805901be 0x107c27c81890a7e) (w 0xffc03585d48573 0xf2c06c847103e2 0x138c27c85410336 0xf8a15cc2b906a6))) (q (q (w 0x13e41e5805901be 0xe8a15cc3530572 0x14d212ec26104ba 0xd4e197826187ae) (w 0xcba1f1c01d0d55 0xa9c19843ff87ae 0xcbe1e8832e883f 0x182157c34b055d)) (q (w 0x1b0c147406180b2 0x3ac172434b8b0e 0x1982172c0a70b72 0x102a229c0a700b2) (w 0x14fc20383530052 0x150c2d185370052 0x123a15cc4f90572 0xae4073847105ca))))))))) (q (q (q (q (q (q (q (q (w 0xae615c80df09f2 0xd0c1a2825104cd 0x75e02c81d684a3 0xe3429d42678336) (w 0x194a172c2b90992 0x168c2a18537080a 0xb9617284f900b2 0x8f21a1c0ed0865)) (q (w 0x164068834581d6 0x13e4172848f0652 0xd4e024834281a3 0x13241a985b901a1) (w 0x34615c82e5091e 0x150403080d90c51 0x102e06c847085cb 0x138c27c82e503e2))) (q (q (w 0x10ca068c0d10a86 0x101c20042e581ba 0x13e402c80290a7e 0xe3429b85a301a2) (w 0x98429d82b90992 0xd9c1d040d189f2 0x116e11e848e84c3 0xd4e06f8353091d)) (q (w 0x322237c2ab0745 0x8f41a180590092 0x326247832901d6 0x322194c1ef00c1) (w 0xae426484f901be 0x177c2b740c981a2 0xf242a540d18b42 0xf142a742b9878e)))) (q (q (q (w 0xf1603481768687 0x15421a1c3c90685 0x5e21e4c581079e 0x4542e7448380d2) (w 0x10c414b843c898b 0x85c27945558df2 0xf2205cc0b900aa 0x100c2ad43c98686)) (q (w 0xd340c883a28b0b 0x25c2224191855a 0x341f345a1847a 0x3405a43e78216) (w 0xf4c2bc45a78022 0x8a434f45b7879e 0x15a412645bb86b2 0xe3c1c1852e849b))) (q (q (w 0x177e178868e871f 0x7b22f3c0330169 0x15720f6c4bb07ce 0xf2c2a845f380c2) (w 0x14d404c84e48797 0xc8c17383f68c33 0x152c1e6854e85cf 0xc1ed43f78b6e)) (q (w 0x128c2d285b287b7 0xf2e1eb83ca8b6f 0xae42a883d30af5 0x1c00884648573) (w 0x442134465801a 0x1242213c00d000e 0xdb42dd462387ae 0xa42bb45bb8486))))) (q (q (q (q (w 0xf5424446298af6 0xa6c24d462b8932 0x101c202857e8537 0x141409a85768aff) (w 0x40408281948c5f 0x194e36085048c6b 0x10c6297817d0861 0x16f232bc66509f5)) (q (w 0x195c23543cb8796 0x188e31184888b7b 0x10ca32bc63708f5 0x11c424785350552) (w 0xf3c1eb85068cbf 0x13ec1e8854e8cd3 0xf3c22f43d18cd2 0xf5c26e466988aa))) (q (q (w 0xb6c173466d89ca 0x1b92173c0950802 0x159421346858022 0x1a162a38684884f) (w 0x150a343c3e70c0d 0xe82344c46105b6 0xb6c22c46778cee 0x81410086848d1b)) (q (w 0x1a3e0c7866a840b 0x1a662988299087d 0x1a7628481350af5 0x1a8a12fc25f0e31) (w 0x1c0427d469f840e 0x56e0ad81948d47 0x1aa631f834908e5 0x88a232c47708c9)))) (q (q (q (w 0x1bdc1b0447783e6 0x117416d853e8d5b 0xe961d2853c8d63 0x1b0622682db09f1) (w 0x1b0e22182db08e1 0x112350c2750d41 0x1640ee404582be 0x77602c865c82bf)) (q (w 0xcda144c3170511 0x8cc26a43178612 0x2160438084866f 0xb8a043c2170cc1) (w 0x16410942e3879e 0xabe11c82ae8427 0x82a26ac3090c8d 0x8540e0420b8612))) (q (q (w 0x184602c86108613 0x1cc2118c231055d 0x55c1f342398472 0x191e25d8686855f) (w 0x125a32ec1530299 0x134144435586aa 0x153c154847e8513 0xaa636a849d087e)) (q (w 0x14ba1bbc15d06ed 0xe061c085710716 0xa860a182a10ddd 0x14be2bc83850ae5) (w 0x19862bd83850ae9 0x140212ec25d0055 0x11ea343c503070a 0x152a365c479070a)))))) (q (q (q (q (q (w 0x162a366c549070a 0xe1c29546db82fa 0x14041eb85488dcb 0x14141bf85008dcf) (w 0x156c1bf85568de3 0x13f41ea85588df3 0x72c07e84908e03 0xf3c29341d983b2)) (q (w 0xf5c256470f8a62 0xe1423644a5894a 0xe2c27b446d8826 0x6bc0d544ad8a02) (w 0x15be372856e8357 0x15bc1c2838b0a59 0x125c1c284988a5b 0x1b96145826c8adf))) (q (q (w 0xa3611382290519 0xcf619e833f0739 0xf9a22dc5a108b5 0x37c2dc45a18316) (w 0x5041fd45a38b46 0x159428d82428283 0x16e604b86108acb 0x1aa2200c5a30801)) (q (w 0x168c33346118b46 0xc8e2d183228ccf 0x19662d180590cb1 0x1bd2354c0930691) (w 0xdac37946f58b46 0x1c6e1d183a1069a 0x52318c5a30c61 0x168c0654015809a)))) (q (q (q (w 0xffe2d183fe8197 0x105a182c3670609 0x24c0654237846e 0x10e4089842a882f) (w 0x3362d180cc8e3b 0x14ce29484050a65 0x172a192c5a30649 0x13ba13ec27d04ea)) (q (w 0x157a392c5710226 0x21a2bfc57f0b0a 0x168c2d440878b46 0x16860c785a08b0b) (w 0xc9a067c5a3019d 0x168c1bd43278b46 0xbb62d182ec86f7 0xa1a169c5a305a5))) (q (q (w 0x168c31f42878b46 0x18fe2d186748b53 0xba197c5a3065d 0x168c338402f8b46) (w 0x84e2d182128ce3 0x114a2b1c5a30ac5 0x168c32444538b46 0xb9e2d182e68c93)) (q (w 0x18ca2cac5a30b29 0x168c32746338b46 0x193e01485808b47 0x19d620384050afa) (w 0x1362393c0a90195 0x62421f849d04d6 0x8c40bd819301be 0x15cc278856907e2))))) (q (q (q (q (w 0x153c31b849c84d7 0x15a417d847f01be 0xef426142fb8a3e 0x10721dec2ab05ba) (w 0x9ac00f83bd05f6 0x147c2b4854109e2 0xfcc18a426b8556 0x10fc02580eb08be)) (q (w 0x1274135853101da 0x332025c54101be 0x116c243426b814e 0x62401742fb847a) (w 0xa8c26e445b85c2 0x130e08983088547 0x16f2394c3f3019d 0x176c24642138426))) (q (q (w 0x167c28044098812 0x16f622c8479092e 0x1cae0ba801d0231 0x13e424483150899) (w 0x13e61df839e862b 0x55e0aa81570446 0x55c0dd87090989 0xb8408c801d02ea)) (q (w 0x13120ddc0290cd6 0x55c370814f0392 0x19ac0dd803502e6 0x76a01ac2e10052) (w 0x72c0ed415781fa 0x13720abc1570922 0x13ec244846b0c6e 0x4c41f780c902ae)))) (q (q (q (w 0x173c0f780df01ce 0x1b820abc0350286 0x1c7a0ddc1cf0392 0x1aac2fb846f0c02) (w 0x5cc0ba801d0232 0xa40dd815701ce 0x55e01a85fd05c2 0xf8e0b983e302e9)) (q (w 0x55c1b5813d073e 0x183c2724035806a 0x12442cf84fa82af 0x19c21b5c47308aa) (w 0x127c24482bb05ea 0x1316014849108c6 0x1314239859f08a9 0x37c07380eb0096))) (q (q (w 0x32c1a482348c03 0x12c26283f3046b 0x13ea1a4c0df01ce 0x19ec23046018c02) (w 0xaec1a480950886 0x39c06f84c50c02 0x324014804b01d6 0xd2602480ce812b)) (q (w 0x123c27182550a75 0x954067872e84ab 0x10ca12ac3f307e2 0x169c0f6430d861a) (w 0x121c2fd849683db 0x110e1f983f10e52 0x1a942ff800b0e21 0x11bc36884430262))))))) (q (q (q (q (q (q (w 0xb840f6834d0cd6 0x3b4073821f03e6 0x37c04a82fb0052 0xba2221c5fd01d6) (w 0x124424c82bb04ca 0xe6c19882ef0e52 0x102412a82d50786 0xcc12983610da2)) (q (w 0x1bdc0d780b507b6 0x79c34b86af03d6 0x3b407383f107de 0x3ac06f804b05f6) (w 0xce04a822302f6 0x9561f983f102cd 0xc4421a80490921 0x98c1de841d05de))) (q (q (w 0xacc146833d051e 0x4c412a80470da2 0x110c111817b0066 0x1b1c06f804b01da) (w 0x39c32f85fd012a 0xfcc01780df01da 0xb84157839e8067 0x88410e83bf0d2e)) (q (w 0x25401981cf0392 0xcc0c480348067 0x126c1bc853e8067 0xd6201854d08fa) (w 0x15442408665093d 0x5d4023803507e6 0x2560e48696806b 0xa36399825583f2)))) (q (q (q (w 0xcc07380df0069 0x18dc29f4035851a 0x153423e849b09de 0x18f42a142b38806) (w 0x15442408461093e 0x17140dd42e987e6 0xba219ec73303f2 0xd409d833d0566)) (q (w 0x3ac06f803301ce 0xa3409d833c806b 0x15f42018581067b 0x12aa01ac033006a) (w 0x1cfc14681c90276 0x1ab2146c5430e66 0xebc0f643798286 0xde417485c50e32))) (q (q (w 0x3ac07380df0bfa 0x60c0bf821f0066 0xcc07382b3006a 0x2a42a7403581be) (w 0xba605480868567 0x10021cdc0a50195 0x71c12643bd880e 0x2cc32841c7839a)) (q (w 0xefe1be8400839b 0x1502204c3f70801 0x9cc37242d785ae 0xf4409f8270883b) (w 0x110e1fb83c906de 0x101c1c186d505cd 0x1b541c186da88df 0x15c21f44c5818e))))) (q (q (q (q (w 0xc9414a829f0522 0x15e124855d080e 0x117a124c3670c39 0x1b54067809301c2) (w 0x8ba070c4d9018e 0x13c028800105ae 0x1fc278843f01c2 0xc9407a829f053a)) (q (w 0x15f420380570646 0x12e428e85670492 0x93c180855d05de 0x51c28f85690606) (w 0xb4a000c14309b2 0x1a6c149404f8576 0x22a02bc02500a3 0x18ca03fc22b011e))) (q (q (w 0x9d4136408b85ea 0x34003873a811f 0x1f4018804481c3 0x190405a4031851e) (w 0x18c2f540458d5e 0x1f60a5814f0006 0x187426783370485 0x53e39581728297)) (q (w 0x332115c5fd06b1 0x164c24b422f8092 0x184411a84fa8493 0x151405585f2849f) (w 0x9e214ec47509fa 0x27a169c3670b2e 0x4e216bc35904e6 0x150a09cc225081e)))) (q (q (q (w 0xab41d042258832 0xc0e14f832485eb 0x4ec0fa817f0ddd 0x7cc0fa84aa866f) (w 0xd461a886148743 0xc92207c63f0a69 0xbcc205441985e6 0xb9414f8407064a)) (q (w 0xbec26a42e58a6a 0x123c07280e908e2 0x1324172830d0e2a 0xd4c26442e58a6a) (w 0x123a172c2e50a6e 0x14dc06e80e906e6 0x113c17284e301da 0x1c54271811305ca))) (q (q (w 0xb9629d84c90706 0xa9a186c40f0a81 0xa9e19883eb075a 0xcc629e83cd077d) (w 0xb9420380350a6d 0xebc38c43538192 0x5fc255822506e7 0x74c0bd81830b7e)) (q (w 0xa7c29e81630722 0x37c29b80dd0866 0xc0a112c217091e 0x11c4146835305ee) (w 0x14dc06e843301b2 0x89410b848f01be 0xcc406484e305ca 0xb3a112c54106a6)))))) (q (q (q (q (q (w 0x143419b814303f2 0x143419b82ce851b 0xe4417282250286 0xadc34842cf8192) (w 0x3540bc8237004a 0x16cc37b808f01be 0x9f42fe85ff06c2 0x61c16781ab0182)) (q (w 0x79c35786ef0d2e 0x8940a1828d059a 0x32417283910a1a 0x9f60828372844b) (w 0x7ee0fd859907d1 0xa3611280290a7d 0x98c29285d5050d 0x11c1b082950516))) (q (q (w 0xf8c0ba866b0746 0xe841114287829e 0x50c09d866b0376 0x62414381890a72) (w 0xa34112853f0192 0xecc03340c98bfa 0x14ec1c6830c850f 0x32606484c90e2a)) (q (w 0xa2e20280330a6d 0x14fc14580290a85 0x79a064c0c9044a 0x1672112c1e90b56) (w 0x37c17d428b871a 0x7c13a8672851b 0x121401080f6859f 0xa427940218b36)))) (q (q (q (w 0xdec20284ef01ef 0x36c22586a70646 0x37421580df09ce 0x139c27280d90e06) (w 0x1002186c0df05cb 0xd9c2e543318716 0xdce1fc841686a7 0xe8627e86430899)) (q (w 0xece201804b0af9 0x1521dfc45308bd 0x18341ac43cd842e 0x62c0c7824c8817) (w 0x98409485ae881f 0x9341e78684882f 0x11c63598066889f 0xf4432583010551))) (q (q (w 0xaa606f80ed0792 0x59c09880450c29 0xf440fc83f507f2 0x12407380458792) (w 0x10fc0be80df0e6a 0xf24014857d01da 0xc042ee83928603 0xd8c076843f02fa)) (q (w 0xa42be83f507de 0x10fa180c2a90792 0xaa41b180ed0bda 0xa42be8301052a) (w 0xaa61e483f507de 0x37c180c5fd06f1 0xaa426c81f901ce 0xaa61e883c907ee))))) (q (q (q (q (w 0x50c0ba811f0b35 0xd9c1c9857c86f3 0xf241fa83ef06c6 0xf441e4864b07ee) (w 0xb9c17484e28727 0x3a423f87350cd2 0xa7c21f80e501ba 0xfd41fc83ef0726)) (q (w 0x15f4154855d0a9e 0xf441e483f704fe 0x6cc39f824c84ff 0x1a4c13f817b0446) (w 0xf241e881f90c2e 0xdcc278424d87ee 0x1cd4334847f0152 0x88c06e81c701ca))) (q (q (w 0x110c2a783d103f2 0x9842be829f087e 0xaa42ae83c9052a 0xc940bd81c787ee) (w 0xbbc154855d07de 0x71c192427f849a 0xbbc154855d07de 0xfbc19241c7849a)) (q (w 0x93417782a90aba 0xb4e18282d285cf 0x1bdc147430584c2 0x10fc38780dd00ea) (w 0x15f414a829f052e 0x7ec1b382e70182 0xaa42ae83f70d2e 0x18540fc81c7049a)))) (q (q (q (w 0x10fa1b9c3d10792 0xf9c2be818d0606 0x9341778569081e 0xfdc1b9813f038e) (w 0xaa42ae83ef07a2 0xf4439b83c88727 0x439a43e78726 0xa3c023805b008a)) (q (w 0xb9c14a82970e1e 0xe440ca83e706ae 0x934154855d0792 0xbc09f81c704fe) (w 0xf441fb83730286 0x61c9810107f2 0xf2400080290af9 0x11616083c28003))) (q (q (w 0x1afc02dc237069e 0xc0406081f901be 0x3042cc81b10306 0x1b7c0c486150356) (w 0x95c30385470d5e 0xf440a1850f03f2 0x41e783f70792 0x71e04485e68363)) (q (w 0xfe4067809309c9 0xd9c31a81a2849b 0x1ccc074827f88e2 0xd0c12686690752) (w 0x11c0d88001079e 0xa5e1fb83d10792 0x1b412680e90cd1 0x1a2c30a8297000a)))))))) (q (q (q (q (q (q (q (w 0x41e783f7038e 0xf241e880470362 0x93433442978e6a 0x93600083cf01c6) (w 0x9561e4825507a1 0x11c39a824d052d 0xfd406a8350849b 0x11c1fc81b1005e)) (q (w 0x93612683c907a2 0x113c2a6812b0e09 0x35421a868b02fa 0x41e783f701ba) (w 0x88c1fc81b1005e 0xf441e481f902f6 0x10540ab86688257 0x41e783c907a2))) (q (q (w 0x3040e341578386 0x1cd40ab868b0d26 0x5ec11181a90256 0x7e41fb8197049a) (w 0x332095c3c907a2 0x7e40f480a507f2 0x17c402383d10792 0x7e40f48001079e)) (q (w 0x33609583d10792 0xf42095c0370839 0x6520abc3c903f2 0x414165873301ba) (w 0x1abc34b86b30202 0x6c41fb83c903ce 0x1cca0e3c15707a2 0xfd42a481130d8a)))) (q (q (q (w 0xfe40d8802f0792 0xf3c0e3813109ca 0xd2a0e3c3d10002 0xb2c1f483eb06ae) (w 0x37c04a80dd0776 0x55c06683f70e1e 0x9361e483d1038e 0x6cc14bc1cf089d)) (q (w 0xd8c2f641b3838e 0x6cc16583e90a9a 0x3742a284350532 0xfdc1fa83ef01be) (w 0x6c40178001079e 0x9341e4815707f2 0x55e1e883f7027e 0x55e0ab8255038d))) (q (q (w 0xfdc1e8813f052d 0xa1c18341b38392 0xa3c152835707da 0x1ec387868503f2) (w 0x14c072818d01da 0x24c1a480cf086a 0x6c40178001079e 0x55c39a80cd07f2)) (q (w 0x6cc39983f7027e 0x10d2066c3c907a2 0x33433480e90b16 0xfe40d8802f07ea) (w 0x5ec09881570e6a 0xf241e881b30e66 0x33600083cf09ca 0x79c0d8827f07ed))))) (q (q (q (q (w 0xf240fc80cd0d5e 0x33412a41b187a2 0x19a404384e48367 0x6cc39981b101d2) (w 0x7e406681eb014a 0x41e783c907a2 0x33a000c1570e6a 0x420040cd8432)) (q (w 0x126c203849282af 0x6ce2c484008363 0x156a0e3c6b10ab5 0x10e20f5c5550436) (w 0x119a10dc4970692 0x3a422c424d8b82 0x10dc2c184a084ab 0x1b442ed427f8706))) (q (q (w 0xa5e0148532850f 0x118a152c405093d 0xd2421642a9819e 0x115418580c885cf) (w 0x91406f80db0a8a 0x1b0439143018c4a 0xc9427e430b889a 0x16406c80df0d46)) (q (w 0x15430f829507e6 0xb4420c86c28687 0x9141f980910192 0x91602a80db01b2) (w 0xd2c1f685e30649 0x166c0f081890672 0x1ae4012817902ee 0x91406b85c90162)))) (q (q (q (w 0x189403586bb07e6 0x374180861f052a 0x91602a80df01b2 0xd2c2ad83ed0d69) (w 0x5ec0c483390ab2 0x5e40bb859b03c2 0xfcc02c86fd004a 0x187c14a862500d6)) (q (w 0x88a168c0df01ba 0x842e843018376 0x1734011809d0697 0xd0c06d824505a2) (w 0x15403586bb0c4a 0x91635d860a813b 0xc011802100a1 0x34c03586bb048a))) (q (q (w 0x176400d85d68043 0x8200dc06b02ee 0x154200dc01b043e 0x862398455017a) (w 0x1aec03580d30695 0x6e00d80050016 0x861fc82ed0041 0x151405ec3110ab9)) (q (w 0x9dc32585e30042 0x3242cd86a104de 0x860528263004a 0x17f436f81ab041d) (w 0x8dc0c4814303ce 0x62410f82b70476 0x14413981430b86 0x2c435c80210d22)))))) (q (q (q (q (q (w 0x36c00d80d70b92 0x1aec06e80d901be 0x1a8c192401b80d6 0x141427e829f07e6) (w 0x36406f8059085a 0xc9a010c1870312 0x1b8c1d142458d82 0xa7c148850504e7)) (q (w 0x36c2168245052a 0x5dc06f84fd01ba 0x1ac04e801b0042 0x6e02a83f300b2) (w 0x149a010c5fd0e3d 0xe5429880970416 0x114406f85290192 0x6e02a801b01b6))) (q (q (w 0x119a04ec5fd05d5 0x37c26680d90b46 0x85426d83f3042a 0xccc22480c905b6) (w 0xa410a80df099a 0x135c38583028417 0x37421483f30416 0x37c26680d908ce)) (q (w 0x6e02a82150036 0x130405280af0499 0x6c25f420b80b2 0x6c1868054848b) (w 0x15603184a28037 0x18540d580c10ded 0xc02126c1f90c0e 0x1c620b6c1f902da)))) (q (q (q (w 0x6bc2fe824d06c2 0x181c35786ef0dbe 0xcdc0fc812102da 0x1abc02a416d8172) (w 0x9e202ac48302f2 0xa7e2c3828f0672 0x1a843258277098d 0x1b740d781e9053e)) (q (w 0xcdc0a1871902ee 0x5bc180429f83f2 0x4840b68055053e 0x2e419b81f909d2) (w 0x137410c84bf018e 0x138410b84df00b2 0xa4a00dc01b042e 0x123202ac2270452))) (q (q (w 0x14a421880df050e 0x5be1d9858082db 0xe8a0fec10503f9 0xcfc1574217869a) (w 0x916122802e850f 0x1b62149c65b005d 0x8ec118413f827e 0xa2e10a828a8463)) (q (w 0x9aa14fc4070605 0x191400d426b80b2 0x9e62e28278855f 0x17ea15bc21902cd) (w 0x8641a442d1871a 0x38608580e08433 0x86a085c0c708dd 0xe3c0b6421b8daa))))) (q (q (q (q (w 0xb4610a82d082db 0xbae28783d30a31 0xa3a180c049056d 0xc3a0ffc58703fe) (w 0x1714323430380a6 0x100c23e430f83f2 0xbc422a43378902 0xc9c19282db0d12)) (q (w 0x6ae0d584ba8687 0xaa1a5c20f02e9 0xada015c0a301d2 0x4f40a7434f82fa) (w 0x1044181844686a3 0xc0e25184af0952 0xb42152c2a50925 0xa1c1b04373808e))) (q (q (w 0x942eb438f86b2 0x16021c9c59b0162 0x61410b43958c42 0x85e0e584b2830b) (w 0x1421d4c37f0ac1 0x2ac17643b38006 0xde01b808e8793 0x13ec05481cb08d5)) (q (w 0x182417140a981fa 0xd5402740fd80c2 0xf32027c491093a 0xcc19b41cb81be) (w 0x8b4114836086ab 0x10921e7c143045b 0xe1c31842b18562 0x10ca1c3c437078e)))) (q (q (q (w 0x36c210832305b6 0x10141ec83870172 0xac21c3c43705ee 0xeca158c38701be) (w 0x1ac0bc83fb004a 0x5e616d837a804b 0x126a1c3c40b0935 0x18a21d9c43d0092)) (q (w 0x18c0a043c7880a 0x1bd421140638006 0xdde1bb835a8283 0x1c5a1e8c68d0aad) (w 0x37438685e30dea 0x2e41f980df01b2 0x4521e9c01b07b2 0xc8422c4115843e))) (q (q (w 0xbc41ec80b901b6 0x16418542f18192 0x13741ec80b901b6 0xbc4064824700b2) (w 0x17f41a542478036 0xbc60a186050312 0x86178805f0041 0xa041ec80b9048e)) (q (w 0x2e202fc3d30036 0x1c1c00d82810042 0xf6405c805900be 0x37c05c402187a6) (w 0xa64158405f87b2 0x36406e828508d6 0x84281801b0a02 0x16402f84fd0192))))))) (q (q (q (q (q (q (w 0x10ea02fc3d90172 0x374010801b0562 0xfcc37a83d90172 0x37c06c85e30036) (w 0xfcc0a083d90172 0x3642f180dd0036 0x5061ec80b901be 0x99406c85e30179)) (q (w 0x50400d80210ab2 0x3241ec80b901be 0x3fc09d814e8043 0x173c09d81ba817b) (w 0x19ac08a814f0283 0xa82123c3d905c2 0x83e0a18377041e 0x9962a780210b01))) (q (q (w 0x10fc2a782f3053d 0x36406e855d08fe 0xa1627883cd0396 0x153c30282af0af1) (w 0x72c2ae80a501aa 0x36423f80590a0e 0x85426c81890242 0xa66142857d09e2)) (q (w 0x141c14c856d04c9 0x77c0a0426580b2 0x141c13281890ad2 0x506142857d00b2) (w 0x18542c082f70de9 0x157423f843f0282 0x13c40e580d901ba 0x164283801b07e6)))) (q (q (q (w 0xa64142857d0242 0x136410a84f08283 0x72e20081418282 0x24c10c41df8002) (w 0x50433a815684cb 0x3a4117843e850b 0x11fa14cc4d90282 0xa6614c80e30566)) (q (w 0xa6614c80db0939 0x13642be838303bd 0x1274132843e8543 0x19d42ae80df01da) (w 0xa6422f84f10542 0xe342b9426589b2 0x16120efc4d903be 0x12c2ae42998092))) (q (q (w 0x12e13281df0cea 0x15ca0efc3ff0a9d 0x1a5a132c57d06fe 0xa860a18721049a) (w 0x19d40a0852f0801 0x624123414187ee 0x19d40b7855c848f 0x7c41d3804a82df)) (q (w 0xf2c23f849d014e 0x15f2157c5070b02 0x12c2b9837f0312 0xabc0b781cb0563) (w 0x11c13542af8796 0x141c23f849d055e 0xace055854e855f 0xc9414a82730521))))) (q (q (q (q (w 0x37c0bb855d072a 0x12c035816f0312 0xf22139c57d055e 0xa3c131854f072a) (w 0xb8623f804b00d6 0x544016803f0271 0x153c05f81db05da 0x12c159828102c6)) (q (w 0xb8403d843f072a 0x7c40b781cb06fa 0x76a016c58108fe 0xb40ba81310566) (w 0xf2c025806b04e6 0x1604283847f03e2 0x37434c402d855e 0x11fc2ae82f7064a))) (q (q (w 0xfc06f82ae807f 0x5bc2c082af005a 0x1274043845e805b 0xb427880d901c6) (w 0x14ba016c3d903a6 0xb4c297403f84c2 0x6240f7803f0ad2 0xb42c0804b03b6)) (q (w 0xb6016864e807f 0x15f42b9837f03bd 0xefc24e402d805a 0x39c06f80eb08fe) (w 0xb433a855d09e2 0x131c07f814e805b 0x1b8c1484087857a 0x62402540bf82ee)))) (q (q (q (w 0x54615882848273 0x11fc159803f04c9 0xfd40a1850701b2 0x12c14285c30262) (w 0x2fc1d1403f82a2 0xa1401f852e82a3 0x14c41c58572807f 0xb201fc285007e)) (q (w 0xfc24e854f015a 0x74355840c805b 0xfe2e386050e42 0x12c01f802d0a0d) (w 0x15f41c585310bfa 0x504142857306fe 0xb614282650272 0x157406f82e90939))) (q (q (w 0x117c073847f005a 0x153c016855d01d6 0x37c0fc82a0805b 0x12e1cb83e2807f) (w 0x182016c02d09e1 0xa422e41398156 0x5062028461080e 0xa420b7c29f0841)) (q (w 0x1afc14085e50726 0x1c84150808f01aa 0xb3406085ff007e 0x1c642fe861703f2) (w 0xebc0c4818703f2 0xfe19e8183061e 0xfe01f813b03f9 0x101c364827f0925)))))) (q (q (q (q (q (w 0xc22047c655005e 0xbc04784ef0e4a 0x101c273408f8caa 0x50422b417789de) (w 0x61e05d854c8283 0x88c0e5c3bb0b59 0x54e0fc81fd02a6 0x74e24882190869)) (q (w 0x3241ac82630622 0xbec2fe82ef005a 0xf7c01f8655005e 0x54c187873f031a) (w 0x2c0d141db875e 0x1a5c0ed8225029a 0x54c01f81f9075e 0xcac047815683b7))) (q (q (w 0x4a40c683c30b12 0x1954187873f024a 0x54c0ed82fb007e 0xc0a047c1970052) (w 0xa3c11b824b004e 0x9e04d8357028e 0x45c013824d06c1 0x39403d807500f2)) (q (w 0x67c399815b01da 0x17f404781010352 0x19c01f8655005e 0x7e40a981db0e32) (w 0x20404640278052 0x7240dc40758592 0xf0c19580ee80f3 0x1cfc0928129031a)))) (q (q (q (w 0x30403a8079061e 0x7e40ed802703d2 0x4a4022402782a6 0xc3c35f873f024a) (w 0x1d403c804581be 0x1d60fc80d903d2 0x1160fc80d90089 0x6a439980dd02b5)) (q (w 0x19c03a80450202 0x1a0c18340458052 0xb1c359800b029a 0x16ec36980f480eb) (w 0x34c18382370466 0x8940e680b101aa 0x49c06f807503d2 0xc3c34b873f023e))) (q (q (w 0x1141d783df058e 0x17142fe802701b2 0x9e0a9803f03f2 0x1162a684070a89) (w 0x132c017820b0999 0x85412d86fe80eb 0x1ee38687130e2e 0x1b0c22a82f302dd)) (q (w 0x1172040c1c705b6 0x13ba046c42106f6 0x20404683bd030e 0x20600080c9005a) (w 0x7fc0b681eb0511 0x10dc28986c90aae 0x162403a807b0102 0x32406c80df01aa))))) (q (q (q (w 0x185c1d6802d0052 0xc3c39f818d0b8a 0x54c112835703d2 0x1a5434b864b007e) (w 0x124a03ac1f9004e 0x126a03dc4370432 0x20610c844502f2 0x108421e810b0849)) (q (w 0x13a040c1d30102 0x4c15386d1056e 0x1ec07380b50772 0x171409886170102) (w 0x7e434a86970072 0xa42c48655005e 0x3240f4807505f6 0x6340bd81f9007e))) (w 0x9c34a830f0e7e 0x4f82a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,44131105699797614385815567),(13,639039),(15,936862535504167106),(16,8389353535),(18,1053956124003614879),(19,139103053504664),(20,2072817),(21,534850550051423518200377278598),(22,114),(23,11677450286),(24,586846450401634976841080094856),(25,16175079553),(26,123707608916097),(27,121509860958351),(29,4243215040154167599151),(30,8707921672960638042284),(31,16980074671),(34,131956428775514),(37,1085497817961980074),(39,139100771729560),(40,1053956125546889354),(42,13893132430),(43,8634008563437687357575),(44,516155),(45,604187282985579209551120760988),(47,102262970736703),(48,517946946456313882),(49,113812004266123),(50,833262699832230047),(51,139104597409979),(54,6420237140058287759494),(55,581900130484441677369288286342),(56,4178656753193337445729113929236614),(60,1098981675319574676),(62,1053956124741828779),(63,524940984886627431325157736595),(66,103366643605651),(67,8855504637148823683247),(69,37783433386475137605541914),(74,103366643884202),(77,10604445847),(78,132506923425997),(79,1062978719843991756),(84,837756402578743323),(91,102265185861787),(92,16912728127),(93,4243188036150669795353),(94,102816149790893),(95,8597119600882410184846),(100,86),(101,34086941048854),(102,25840603807758),(103,34086941016078),(104,16108044399),(112,8412526041763293757582),(121,83566574952471),(122,873792345753075846),(123,16174252086),(124,124806650757288),(125,14499591230488700059682),(126,626464155041642236055568965658),(138,1026924631440089256),(140,11275657350),(141,1053944571010342955),(144,16174530623),(149,14027415695),(151,1008905284121591904),(155,2170465435547780508135207559380998),(156,4243160997508596293661),(159,1085496717980688557),(160,123155503915032),(162,1062978716488294539),(164,517946396499173414),(165,72846488553455469670817986),(166,1053937981860438154),(167,96768768688296),(168,8892267506061763010702),(169,16980074669),(171,8590835774),(172,842269349196808334),(175,549471593488007194),(178,6309281903255759478822),(187,131956428775478),(194,132505111224489),(200,132505044066449),(208,12483723443),(209,12081062034),(213,9335079442970366541992),(216,1080987066475487262),(217,1080959576671469630),(221,1026922431678636204),(229,139100637470891),(235,549472143847866410),(236,5829873755908324417586),(238,562999985160208413),(245,1080987069696835665),(246,68915671611059932532818076),(253,1139540460647653546),(258,103915124400218),(263,9298240006267967332527),(264,130305752514731),(265,837755296758882318),(267,47758325776893390571102267),(268,25840603807761),(269,711647912807227414),(274,8633923006042299809964),(277,15839617226),(278,15772180650),(279,279249017500811281),(280,132506252288176),(282,6862891406993763065878),(283,123160135016604),(284,1008923428546789520),(286,10200801303),(287,98967590600806),(290,95662746484766),(291,1085496165607530621),(292,711647912807227407),(295,837755296758882326),(296,108807456331441727099699238),(297,113813010628742),(298,9731620888),(299,8670843516337842946223),(302,8892123369431062618246),(303,9335151511563211866289),(307,4501523500931586908202),(309,32437673631758),(310,113263389532298),(311,128656552321162),(312,15839617194),(316,9335115465721481019580),(318,1139542662825083061),(321,14563532854),(323,130304208887976),(324,3800421136337515962385),(325,463901001410535466),(326,15100739607),(329,15100919854),(331,1085490669324083278),(332,2287643988960093610001),(333,8855148803289835233310),(334,8264979100320919945271),(337,56220880431786372215734319),(338,1135030262003933214),(340,5829873722920827797518),(347,4058499894839557218318),(348,16913350779),(351,1085495067438088337),(353,5755775996604178489369),(357,1139544862318485692),(359,8634071636376821498050),(360,463901001343385614),(363,1062978719844016334),(364,1022377595532795942),(366,1026944424662892738),(367,1026940025743884441),(369,4280162589091381600311),(370,15033688118),(371,56220363553628550863249430),(373,15705071739),(376,1135036311264419982),(378,1085497266461343889),(381,10604445719),(382,8634008581029873401990),(383,102816485294234),(384,4058499894839557218321),(386,9335137998015148032176),(390,1302582),(391,1139513522142937256),(392,517964540790104138),(393,391847256132935694),(394,6862900447728122675214),(395,436899197137412125),(396,576514084792131672),(397,355818457503318033),(399,12685041810),(401,70375254491224),(402,70375254491216),(403,70375254458448),(404,851243555451494426),(407,70376462598203),(408,576527829425578046),(409,11678195775),(411,1135039057962737692),(412,130307833077937),(414,139100771713199),(417,9297843630668228780112),(418,15099748375),(420,279249017500778513),(423,34156212899501764597915662),(424,1058442681200779432),(425,9335137998013403193519),(426,1135030811625529372),(430,581900735574752482063663251626),(434,1044958823440687288),(437,6862900449933185990743),(441,644071375254183978),(444,1058448728514699406),(448,16107815023),(451,39881606799414288670293910963219726366),(455,1058470170803470504),(457,4766859013517517274544288597885006),(461,85216312156182),(464,67706708771832171680366650),(466,1053965468308422745),(468,15368855663),(473,8855148803294063091727),(474,138554908508340),(480,139100570378413),(482,932341891634348167),(483,1053913238821748833),(485,16912957563),(487,129205704024239),(488,1008889886260535383),(493,86871888846983),(497,128104917229738),(507,1917051),(512,70376932360254),(516,128651451285566),(520,711649014735487006),(521,80273610948710),(522,1139513522478481561),(523,1139543212648169641),(527,68917073743777711762563266),(531,1080962878159519856),(535,47832447049754),(553,265742616665235481),(557,132506519584814),(562,810742502202245148),(566,1053922586415644783),(571,102816686710960),(586,1053956125748215946),(592,4058499894839288782865),(593,80273610948662),(594,837749804301860987),(595,68725987041368),(596,927821796849270862),(598,113262180819002),(600,16980418780),(602,4243233079294842822703),(603,9298244509314483323049),(606,1135006073687965820),(609,463901001544753174),(610,508932599234945041),(616,102265051635847),(617,15704383535),(634,265742617940377622),(636,132506990354608),(662,15705161839),(665,1135030265225158734),(689,12483674158),(690,1080980472493310064),(694,139100771729562),(695,128653464559646),(703,138554573062273),(706,279253415547314190),(708,16107552879),(710,8264979067335235330075),(711,102261426741275),(712,1080943082252017745),(714,576527830096863294),(715,15839617219),(719,391845605254864921),(720,1085492866602901675),(722,47832447049742),(724,32437673631766),(728,833200019615301654),(730,101716369547318),(731,657601420891250702),(732,4243142982560129671193),(734,6862900449933186089047),(737,932341891634380959),(738,16980418748),(742,932341340804694166),(743,132503769120943),(745,113260301770782),(751,576529478290464848),(752,132505715417264),(753,138553498763357),(756,76171219020309195453202601),(759,4243030392569378160662),(762,806178421918326806),(763,9298244482926741102748),(764,409875398806396959),(766,227),(767,129207784136843),(769,1139543212648317098),(770,1058448728581857422),(777,96218677321870),(778,139100771664026),(779,139104597278907),(780,6040051735),(781,932336942758183047),(783,936862535503962271),(785,102265185591326),(787,1085491219147604166),(788,128651182866538),(789,1053944577990287390),(790,783705503623798799),(791,8855491099955487432747),(794,1080963428250927248),(795,409875398537764893),(796,132506990739625),(797,517963990832963606),(799,576523981604741182),(801,576514084456497177),(804,355818457503285265),(805,139104060407995),(806,102816082509963),(809,8855274904080005603375),(811,70727916309038398219673631),(812,576529479162880059),(814,1053939631262097546),(816,138554169589871),(817,98967590600758),(818,409861653031788558),(819,414381198463688733),(821,1135039612953428137),(822,12483256374),(823,132502896558222),(827,72846488427326089177825432),(828,113813011087375),(830,1085496718383251629),(831,8634008580482332352650),(832,16107036726),(834,98967590600794),(835,128655343607866),(836,1134990677303369817),(839,138554640253097),(840,936862535235526815),(842,139102986395829),(843,103366643843242),(846,9298212957725321977899),(847,139104597401773),(849,1008908581582118970),(852,409860005374976025),(857,16443138194),(859,837768498281513018),(861,113812541137055),(862,8634085135073625366571),(864,837753100084912186),(865,702645111263797276),(867,132503702012077),(868,123151745146919),(869,128653330341916),(870,15704383578),(871,129207784546474),(872,927828394320977935),(875,3210012722242284470297),(876,1085496717980573866),(880,8412526042313250930856),(883,12483256422),(884,76171218808635065097347241),(885,12617900201),(886,12483543103),(888,131953878491194),(889,810742502202261534),(892,131956428628064),(893,138548934877277),(894,8264857502583775559738),(896,1053965470590263392),(908,9335151511563211866284),(909,72846451538343741617324062),(910,79167991635984),(911,8670987641421523443850),(915,409861653031788566),(921,139100771778736),(924,15637905584),(927,139100771713193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577878,get4 s2577878 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577878 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x155c21b82890a51 0x91203ac1eb099a 0x11c140801b02ce 0x31c2c480d700e2) (w 0x334243407181de 0xbec10d86d10986 0x37c14982dd083e 0xdb402180c500e2)) (q (w 0x2c0428083029a 0x1acc0f180050026 0x5ec0c6804f032e 0xc3c34b873f0262) (w 0x185c3258695075a 0x7e42e28029004e 0xe1a002c153007e 0x2e0988357056e))) (q (q (w 0x2c15b84070935 0x94c0f586d100ea 0xe4036865d06ae 0x32434b85890262) (w 0x18d40bd8333005e 0x3ac39980e307b6 0x54c20a80db01d2 0xa4002803f03f2)) (q (w 0x9e04486b28017 0x165c13a82370485 0xb1c013822506b2 0x1714005864b07d2) (w 0x7e40a980eb01c6 0x2e2fe8005007e 0x125a013c71d0381 0x185409884870516)))) (q (q (q (w 0x10ac04c80268073 0x1854098802f098a 0xc4a013c56d032e 0xbc01384ef0766) (w 0x9e0bd802f0072 0x8dc05082c10055 0xdc432e8003060e 0x67c0d680670596)) (q (w 0x63c2d081ab035e 0x2c30a856d004e 0x1ccc07580e901b6 0x1419980e3082a) (w 0x7e42e2803f02a6 0x101c35e40038192 0x162b180290c5e 0x2e02480ed0875))) (q (q (w 0x15da013c407078d 0xae01385590066 0x11ec24c800b04d5 0xc28180e701be) (w 0x156401584030af6 0x101434e400b804e 0x4d40b1800509fa 0x17d40f340058016)) (q (w 0x4140fa8696804f 0x1104201843c8057 0x6740cc81368073 0x6fc0de810f0222) (w 0x100c277403f87e6 0x101425e404389e6 0xc2bf404f825e 0x126c1d9858480cf))))) (q (q (q (q (w 0x1b61f9840308ba 0x1b424f829908c1 0x1b601c804307e6 0x126a038c3f30691) (w 0x1b203ac49f0806 0x37c07680eb0006 0xa64244406d80ce 0x3b406f844d085a)) (q (w 0x1b408d800501d6 0x1b6005813507e6 0xfcc00280ed05cd 0x15d203dc00b026a) (w 0x1442040c557080a 0xa40198521080a 0x15ac20285528107 0x106c0d380fa810b))) (q (q (w 0xcd40e0811d04a2 0xfc2ba8113096a 0x3c41f983f1005a 0x2141c8800b0266) (w 0xfe03680290066 0x2261f9839b0c29 0x10da046c1130101 0xfc0c9808f880a)) (q (w 0x1b404181f30446 0x13c0c784b6807f 0x1c404486c7007e 0xfe098806d00f6) (w 0xfc0e1821d004d 0x9e098807b07e6 0x13a01fc08f0881 0xcc013407183e6)))) (q (q (q (w 0x101407b402780da 0x32203dc03309ce 0x1ec01380898132 0xcc036402780da) (w 0x1c60fa8070811f 0xb4050c0bb0aa1 0x101406d814100f6 0x9c0368029054a)) (q (w 0x1b242d840b1811e 0xfcc33580710446 0x36c0a08097000a 0x23c0138029054a) (w 0x2d6058806d00f6 0x79409b80170df9 0x7040e28197033a 0x13c0d2802d037e))) (q (q (w 0x87c0c7818b011a 0x20c00283f3016a 0x36c0a08097010a 0x23c0138029054a) (w 0x2c09a806d00f6 0x1606480b10262 0x2e273840509e5 0xa9400bc0db0281)) (q (w 0x9e0058099012e 0xe2036c3f30381 0x1d4076823d0432 0x16f203dc0df01d6) (w 0x10bc06440838986 0xbd40ae804e810b 0x14cc01f81930322 0x23615280530092)))))) (q (q (q (q (q (w 0x23e27e84050a11 0xfbc058c2670059 0x23c00581ef000a 0x99a05ac68f00e2) (w 0xa2c04040bb87de 0x2d40e4822302f6 0x1ce2060c00b000a 0x2d41a6804f0316)) (q (w 0x25404740c58182 0xe7c0e182870076 0x1a3c027818b0446 0x3040628081005a) (w 0x86201dc00b016a 0xcc01d409585f6 0x2d6049844c8077 0x89c11486270a15))) (q (q (w 0xee014803a8183 0xfc4277834f0855 0x13f2062c03b000a 0x11d2066c505080e) (w 0x2d2069c47d080e 0x2d626e848901d6 0x3562138407025d 0xe601c804900e9)) (q (w 0x33206bc20304f9 0x101c2b840f184ce 0x2ac02240f78aae 0x1414580f681f7) (w 0x922082c03b02f6 0x5ec00280df0516 0xfcc1f88167020a 0x414076817b000a)))) (q (q (q (w 0x125c14d828a820b 0x57a085c03b000a 0xa2a053c3ef014e 0x11f423c842302fa) (w 0x140cd810b014e 0x39c07680df0076 0x122405a8218814f 0x3b406f80a7085a)) (q (w 0x57a053c003005a 0x16e401640b581f6 0x50400180cd0192 0x88c0e181d1014e) (w 0x312053c03b020a 0x1312062c1630c5a 0x3b421584ef000a 0x416053803b02ee))) (q (q (w 0x414087c0df090d 0x29e01d80a702ee 0x5dc07680c5021d 0x37c08540c58076) (w 0x1405d4105818a 0x29c01680c503de 0x10b432983008217 0x7e401d800507e2)) (q (w 0x3c4082810b014e 0xec00283ef005a 0x31405381f903de 0xfbc05880cc81e3) (w 0x7e40f7803b000a 0x3c2002c0c5014e 0x15fa002c00501da 0x1601d800500f6))))) (q (q (q (q (w 0xee28284030a11 0x3b421080950889 0x161403a407b81be 0xa8a01cc3f30072) (w 0x20a04ac3f10ca6 0x66c17d80c901ce 0xe40018095005a 0x37c076803300f6)) (q (w 0x1ee13584dc8073 0x11a4243862d0006 0x3b40b180390086 0xe601980df01ce) (w 0xe2041c1a90445 0xab414b403981d6 0xe40248053007e 0x29e0e480d4812b))) (q (q (w 0x2c62a884050a89 0x178c13180c90622 0x11c0268297051e 0x128415280d902d2) (w 0xa401c83f307e2 0x1014291404d805a 0x62c33e40c58a26 0xa9404685a481e3)) (q (w 0xe4005820d01b2 0x2c04a85a4811b 0x2842af40958072 0x36c0a085e307ba) (w 0xeac1f78095054a 0xe4005802d0192 0x7bc0db808d03ee 0x13a046c0c90052)))) (q (q (q (w 0x13204ac1cf0392 0x64c01f817b0732 0x27a01fc0390052 0x13c1d8803f0296) (w 0xd040628223031e 0x25404081130bfa 0x2c00283b701e2 0x23201fc0390052)) (q (w 0x63c31c83a306c6 0x3c401f81b7009e 0xa40028039076e 0xfcc2f7808e807f) (w 0xe72026c00b0226 0xedc046c09d05ae 0x1401f83690bfa 0x2361b4808c807f))) (q (q (w 0xb14036819700f1 0x1c40848243004e 0xe7401e804f04b2 0x20408981630c72) (w 0x23406483c30016 0x31401f80950bfa 0x1b600280390052 0x50404b863b0161)) (q (w 0x234036833f05be 0xb542fe80c9005a 0x25406280050786 0xe4014800b007e) (w 0x13601c804c807f 0x5ec1cb816504e1 0x324013804d08ee 0xfc1a6804f005a))))))) (q (q (q (q (q (q (w 0xfc404a80810226 0xa4005800507e6 0x55436c40278072 0x9c0c580050446) (w 0x3c41a383f105b2 0x1401380810226 0xfe01c80290016 0xb2026c3f105b1)) (q (w 0x13409f808f0292 0x204089803f0386 0x2c01380f1068e 0x9e01c80050052) (w 0x11201fc1cf014d 0x1a7c1d5802d05c6 0x334064800502ee 0x9c01c857f0006))) (q (q (w 0x17f41ef803c809b 0xb431d82d50786 0x4a404b802d01fa 0x34c0ca81410156) (w 0x58c06c80dd01b6 0x334064800502ee 0x13401f857f0006 0x13d2002c039004e)) (q (w 0x6c201ec19b0132 0x324089803d000a 0x15fc00180cd005a 0x3dc01c802702ee) (w 0x5da002c039004e 0x34c05581ef00c2 0xfc00282230412 0x15fc00180cd009a)))) (q (q (q (w 0xb40138039008a 0x9e36b8140800b 0x1c9a01cc02904f9 0xf61f980eb01e6) (w 0x1bac01c80e708c9 0xf41f98005005e 0xfcc002802f02fe 0x1bac13e8662807b)) (q (w 0x14017802902fe 0x35201ec03d07e6 0x5fc375803f84fa 0xf41f98005005e) (w 0x1aa4066403d8052 0xa40bb814100ce 0x13601e822303a2 0xcf40e880f30469))) (q (q (w 0xf402680e70446 0x1361f98005005e 0x13433181cb029d 0x1bac01e82230392) (w 0xf61f98005005e 0x1c6412f8375010d 0x1401783bb07d2 0x1152026c02907e6)) (q (w 0x139423984fb08a6 0x3ac01e817f067a 0xfcc002802f01ce 0x35c01e86eb0d0a) (w 0xfcc002802f0052 0xf6014803d008a 0xbc0bf86eb029d 0x2d2027c3f3000a))))) (q (q (q (q (w 0x6c406c80d307de 0xa40bb819b007a 0x3340278131005a 0xbc375803f0052) (w 0x19c01483f3000a 0x1341e0403f8052 0x1361f98005005e 0xf437580390de5)) (q (w 0x1341f98005005e 0x6ea01cc03f01be 0xfcc002802f0442 0x17e4064403d8b8a) (w 0x1a1406f86b70822 0x198c0068011000e 0x171437580d5061e 0xa41f98005005e))) (q (q (w 0x122405480ca800f 0xdac1f98217001b 0x32400182fb005a 0xbbc07580df01ce) (w 0x16c183401187d6 0x3242fc81b101b2 0xfcc002802f0dd6 0xe41f4836d07d6)) (q (w 0x334014804502ee 0x1c1d780110006 0x102003c03d0052 0xfb4061807304ea) (w 0x5d40b0814506be 0x1c0bf813d06de 0xfcc002802f0072 0xf9413a822a800f)))) (q (q (q (w 0xf941154011800e 0x18dc0d84039800e 0xf60bb804501a6 0x3ac17c809b00fd) (w 0x2dc07a80c9007a 0x68401b806b00d2 0x80c10480390052 0xf942cb814503f2)) (q (w 0xfcc002802f000e 0xcb405f8364806f 0x8741f98005005e 0x199c069403d800e) (w 0x9b401e8045019a 0xbbc0fc820904c6 0xbc00383e5028a 0xa400883f3000a))) (q (q (w 0x9c2008c0370072 0x46008800707ca 0x5cc01bc13103ad 0x1401781ef07de) (w 0xb40cd800707e6 0xb7416f80268073 0xd841f082290786 0x5c409182710d9e)) (q (w 0x1b840cd8039021a 0x4425881bb0406 0x140178007040e 0xb406485fd07e6) (w 0x3ac06f83148023 0xa40fc8011019a 0x461f98047000e 0x44186807b090d)))))) (q (q (q (q (q (w 0x46023800703f2 0x3ac06f82fb0551 0xa4104801101a6 0x46023800707e6) (w 0xa3200bc0170361 0x26404b801701d6 0x37c00640178192 0x4c400b80bb0412)) (q (w 0x7e40f7801102ea 0xfcc002802f005a 0x2ec0668029000e 0x5d409881f903de) (w 0xa4003802d0022 0x361f98005005e 0x137407582c30895 0x341868177090e))) (q (q (w 0xa40fc82090192 0x4e4016400d800e 0x119433186b70d0a 0x14017800d0306) (w 0x82410381ef07e6 0x3600381f90406 0xb40cd80df03b1 0x1c10481ef07de)) (q (w 0x1c194802c8023 0x4401480d301f6 0x5da008c0070412 0x4427140178052) (w 0x9c2cf844a804f 0x5c07580df090e 0x1c104801108d2 0x11c03e86128023)))) (q (q (q (w 0x3432485a509ee 0x122407980ed085a 0x1401780eb01be 0x80c10386b707e6) (w 0x4426e8029019a 0x1e064800703f2 0xbc0c480df0afd 0x1d400383f3000a)) (q (w 0xfcc002802f0312 0x37c03a400d800e 0xf0a008c0070afe 0x9ec1da82b50bc2) (w 0xe8c1cf81010472 0x170c1f1814f00ca 0x4401982a501ba 0xfcc002802f001a))) (q (q (w 0x17f4037400d800e 0x53c1d1866b00ee 0x34063800707c6 0x6240ba8173003a) (w 0x461f98005005e 0x15fa00bc0350075 0x76008800701ce 0x3cc00e85a9066d)) (q (w 0x1c0088043001a 0x1c2bf80eb002e 0x441f98005005e 0xd542d48016801b) (w 0x37c03a80f301ce 0x14017857f01d6 0x46003804307e6 0x3400386e900e1))))) (q (q (q (q (w 0xfcc002802f0312 0x2ec04740178066 0x4c40f7802d002e 0xcc003800b001a) (w 0xa1c27c40078022 0x62400686eb0392 0xbc00880070b9e 0x1004002c3f3000a)) (q (w 0x2e02f8508800f 0xcba006c0150951 0x14c2854011800a 0x1419340158916) (w 0x760028322802f 0x18fa013c0050649 0x1418c4033800a 0xe60028658806b))) (q (q (w 0x190a01dc0050741 0x14198403d800a 0x1060028342807f 0x55a021c0050811) (w 0x142ef4045800a 0x13e0028594809b 0x90a002c0050365 0xe3c13485650752)) (q (w 0x157a02dc0d10702 0x17a202fc5450042 0x84279406181fe 0xe24017406589ca) (w 0x84265406787fa 0x13ea036c4db005e 0xca005c0590016 0x1372037c4e50506)))) (q (q (q (w 0x1c603280590006 0x1ba039c0030171 0x1cc376406f80e2 0x1ce0c4830480e3) (w 0x19200bc295002d 0xc5c23e4065842a 0xf3c12b40758a0a 0xce019854680ef)) (q (w 0x116a010c0210a8d 0x8ec19d805b071a 0x41c11f85150482 0xb401981090206) (w 0xc3c01084bc8067 0x13fc08381030212 0x1522010c03300b2 0xd72019c54d06fe))) (q (q (w 0x84070405b8042 0x1ee01081ec80f3 0x45203ec0210375 0x84039407f8042) (w 0xa433581188043 0x111401e848e80e7 0x56417f80788103 0xd42043c14306f2)) (q (w 0x58c002408d81fe 0x2e014800a800b 0x17f402d83b50785 0x6141e781430472) (w 0x6c140866b069a 0x37c06e80030312 0x16e08081210016 0x16c10e807700c1)))))))) (q (q (q (q (q (q (q (w 0x16e00580030312 0x173c03e813b0055 0x624005805b00fe 0x2c032806c8017) (w 0x7ac01d400b8052 0x6c14080dd01be 0x16400180c90016 0xae03880db00e2)) (q (w 0x37c0f5804100bd 0x32401580dd01b6 0x2c00d828100e2 0xc2fe820e8017) (w 0xae005803e8037 0x14b4003c00b000d 0xfe00580448077 0x10bc02380a5010d))) (q (q (w 0x2c33240418b4a 0x1661c68006808b 0x23202dc0d1000d 0x2c065405f82fe) (w 0x196005816a80c3 0xc6a036c00b019d 0x2c01740718016 0x1de005824e805f)) (q (w 0x10a03fc00b045d 0x2c10940438016 0x13e005804e811b 0x2a2002c00b0009) (w 0xe14003400b818e 0x2561c98086811f 0x1a04bc4d3000d 0x174c003409b8c46)))) (q (q (q (w 0x27e060851a813b 0x44c1c6801500c9 0x56140802f0946 0x5416880dd0019) (w 0x3d425181310502 0x152006c02f0826 0x104c251813106e6 0x3d4006850b005e)) (q (w 0x1aec2db8410801b 0x19e400680f50a16 0x3d42858229044e 0xbaa00ac4130056) (w 0x3400a84a5079e 0xe4248400d81ea 0xe6123802e802b 0x13b429e80e30cad))) (q (q (w 0x1562a580db0932 0x152c1c884a70c51 0x1961fb800701a2 0xc7403280550749) (w 0x196049806c80ab 0xba020c041005d 0x16342a24087810e 0x29e37880068143)) (q (w 0x13e24b804f0935 0x13b2054c1810179 0x13f2047c4eb011e 0xcc00340118022) (w 0x2c605686cc8157 0x142205ac687000d 0x154380404d809a 0x2e6073800a816f))))) (q (q (q (q (w 0x156205bc3d5016d 0x2b4055405580aa 0x2ac04286808157 0x1392055c001000e) (w 0x2c400340bb810a 0x18404c853a8163 0x1540588007070a 0x1740a8408f811e)) (q (w 0x824010405d855a 0xb6c00b81848043 0x1f42e780c9040a 0x62400580e308aa) (w 0x23c05580ad00be 0xf1204cc085002f 0x28c270825d0032 0x17dc10681b500e2))) (q (q (w 0x10ac2e780e30312 0x24417d85b501d2 0x1bc0148061018e 0x264047805f0156) (w 0x163a00bc02d002e 0x5c003802f071a 0x13aa00cc08900c2 0x64017806f80b2)) (q (w 0x660508017802e 0x6400b808509cd 0xf2c010800a802f 0x2ec00b80ab016e) (w 0x19b2005c01707ae 0x186401786e70986 0x186200cc3d703aa 0x2c00c806107ae)))) (q (q (q (w 0x5e05a800b802e 0x23200cc00b014d 0x1374049844d01c6 0x1a8c01340718016) (w 0x1c40238151052a 0x1374049844d01c6 0xbc256818909fa 0x642808007071a)) (q (w 0x8402640278016 0x54414a84fb00ee 0x624013806d008e 0x1c1c684ad005e) (w 0x6400584fd0a02 0x2e4005c001002e 0x1841a2800a802f 0x5e04d800b802e))) (q (q (w 0x8b200cc3f70075 0x4c004800f001a 0x5c1bf8496801b 0xf2010c00b0936) (w 0x1d2013c4590b22 0x32415d802706fe 0x37406d803f0066 0x77422a402781b2)) (q (w 0xce36182db0d12 0x42013c0270041 0xba008c0270df2 0x4401640278c3e) (w 0x20201ec0290023 0x173c100871b052a 0x440c480e300fa 0x125c1c6802f00be)))))) (q (q (q (q (q (w 0x53a026c00b002e 0x7c40e885f7006e 0x66c026846301de 0xf424f83f50912) (w 0x174c017818900ba 0x5c24b838d0022 0x7200bc02d0016 0x1ac337401d8df6)) (q (w 0x13606d86c0806f 0x1340cd80330191 0xf400b80d901b6 0xf400b80d9003a) (w 0x15bc0034017805a 0x7600b800b0c56 0x186a019c0170085 0x62401b807309a2))) (q (q (w 0x7406c803300ce 0xec00b80550022 0x5e00b83f7002e 0xa42af81f10539) (w 0x124c06c847509fa 0x4600880170016 0x5e00880df0041 0x7a00ec02b013d)) (q (w 0x19dc118814f0422 0xe340178189030a 0x125c24482ab002a 0xa407380eb093e) (w 0x4005809d0016 0x7428b401581be 0x5c1c88001002a 0x50c01740158022)))) (q (q (q (w 0x76034802e802f 0xba00fc189005d 0x184c017402180d6 0xce33f802e8057) (w 0xba01bc64d005d 0x1734017403d8e3e 0x136348802e8087 0xba02ac079005d)) (q (w 0x1814017405d86a6 0x19e04a802e80bf 0xba012c025005d 0xbc4017406380c6) (w 0x1ae1e2802e80d3 0xba025c04b005d 0x6c017406d8152 0x2c17284868037))) (q (q (w 0x5408740118022 0x142005c0110016 0x16424b401185fa 0xe001800a802b) (w 0x2a017c19f0015 0x5c005405183e6 0x1c6059800a802f 0x2a039c0af0015)) (q (w 0x784005407583d2 0xde01b800a80ef 0x2a01ec03d0015 0x7ec005407980f6) (w 0x17602e800a80f7 0x2a02fc05f0015 0x19c005407d827e 0xe601c800a80cf))))) (q (q (q (q (w 0x2a031c0630015 0x1b4005406980d2 0x206043800a80db 0x2a00dc01b0015) (w 0xac02a400b8082 0x7402b806a8057 0x1062ff803c803b 0x32401f800b0d01)) (q (w 0x402d8001009e 0x10401b803c8017 0xac0958416806f 0xd9c02e807b01f2) (w 0xe8a015c0170c06 0x12c00f80690256 0xac2fe835b06c2 0x7e005801700da))) (q (q (w 0x2a015c5fd006d 0xe433040298052 0xa415c800b000e 0x9dc1f6400b803e) (w 0x125401382cf04de 0xce413c401f8042 0x4400e8495003e 0x8c008401d8042)) (q (w 0x18c02180810066 0x6401580118042 0x6a008c00b0022 0x5c2fe835b0732) (w 0xa04033804d00be 0x1c400e40178042 0x22c36540198016 0x32400386cd0cc2)))) (q (q (q (w 0x9403b8019005a 0x1c403980a5002e 0x2e000800b0022 0x4005803b0056) (w 0xc7c04181a28017 0x2c00080048023 0x16002800a802f 0xbd403c812d0061)) (q (w 0x10e407282bf055a 0x11c02980490a56 0x6611f818f0016 0x1524071804508f1) (w 0x6c03284588037 0x1c1c680190037 0x1bc2fe807d0016 0x2c00a80170016))) (q (q (w 0x1e000800b012e 0x125c21c80490035 0xbc008819300b2 0x1c005805100ea) (w 0x4005806f000a 0x24c12a8438800b 0x125c005806100fe 0x2c02c8005014a)) (q (w 0x6000800b00de 0x15242ab83d10069 0x178c06d803f071a 0x36406480030016) (w 0x37c00040038002 0xe00480018006 0x2002c00f0001 0x3400040078026))))))) (w 0x14236803e8003 0x380010006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h80 h95 h96 h109 h123 h124 h128 h136
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577878 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1538 96),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z437 65),Z1958,Z3960,(R u65 Z437 65)⟩,⟨(R u82 Z907 82),Z2371,(R Z4059 u115 115),(R u82 Z907 82)⟩,⟨Z1212,(R u63 Z2814 63),(R Z4166 u121 121),Z1212⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u80 Z1649 80) 96),Z3895,(R u65 Z128 65)⟩,⟨(R (R Z564 u91 91) u107 107),Z2039,Z3982,(R (R Z564 u91 91) u107 107)⟩,⟨(R u82 Z998 82),(R (R Z2457 u16 16) u176 176),Z4101,(R u82 Z998 82)⟩,⟨(R (R Z1283 u91 91) u121 121),(R (R Z2909 u119 119) u128 128),(R (R Z1283 u91 91) u121 121),(R (R Z1283 u91 91) u121 121)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1742 98),Z3917,(R Z295 u66 66)⟩,⟨(R u80 Z701 80),(R u98 Z2154 98),Z4018,(R u80 Z701 80)⟩,⟨Z1063,(R u98 (R u82 Z2587 82) 98),(R (R Z4121 u107 107) u121 121),Z1063⟩,⟨(R (R Z1367 u59 59) u155 155),(R u124 Z3111 124),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨Z341,(R u98 Z1841 98),Z3939,Z341⟩,⟨(R u80 Z814 80),(R u124 Z2266 124),(R Z4038 u91 91),(R u80 Z814 80)⟩,⟨Z1126,(R (R Z2752 u119 119) u125 125),(R Z4142 u115 115),Z1126⟩,⟨Z1481,Z3221,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1542 96),Z3317,(R u65 Z27 65)⟩,⟨(R u65 Z449 65),(R Z1983 u167 167),Z3965,(R u65 Z449 65)⟩,⟨(R u82 Z914 82),(R u63 Z2385 63),Z4064,(R u82 Z914 82)⟩,⟨(R u96 Z1217 96),(R u63 Z2821 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 (R u65 Z1692 65) 98),Z3900,(R Z189 u66 66)⟩,⟨Z622,Z2043,Z3994,Z622⟩,⟨(R u82 Z1009 82),Z2472,Z4105,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z2938 u59 59) u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z308,Z1779,Z3922,Z308⟩,⟨(R (R Z745 u16 16) u143 143),(R u98 Z2161 98),(R Z4023 u107 107),(R (R Z745 u16 16) u143 143)⟩,⟨Z1070,(R Z2673 u60 60),(R (R Z4127 u109 109) u115 115),Z1070⟩,⟨(R u124 (R u96 Z1433 96) 124),(R u63 Z3127 63),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩⟩,⟨⟨Z345,Z1881,(R Z3944 u91 91),Z345⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z2297 u173 173),(R Z4043 u91 91),(R u96 (R u80 Z820 80) 96)⟩,⟨(R Z1154 u151 151),Z2782,(R Z4148 u121 121),(R Z1154 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z1568 63),Z3525,(R u65 Z31 65)⟩,⟨Z512,(R (R Z2009 u111 111) u119 119),(R Z3971 u109 109),Z512⟩,⟨Z934,(R u63 Z2394 63),Z4085,Z934⟩,⟨Z1227,Z2859,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1730 98),Z3906,(R u65 Z227 65)⟩,⟨Z656,Z2054,Z4004,Z656⟩,⟨Z1023,(R (R Z2482 u111 111) u128 128),(R Z4111 u121 121),Z1023⟩,⟨(R u82 Z1325 82),(R u124 Z3007 124),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z317,(R u34 Z1802 34),Z3928,Z317⟩,⟨(R Z750 u143 143),(R (R Z2195 u59 59) u171 171),Z4027,(R Z750 u143 143)⟩,⟨(R u18 Z1082 18),Z2700,(R Z4132 u109 109),(R u18 Z1082 18)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R u63 Z3137 63),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩⟩,⟨⟨Z349,(R u34 Z1906 34),(R Z3950 u107 107),Z349⟩,⟨(R u18 (R u1 Z836 1) 18),Z2332,(R (R Z4047 u91 91) u121 121),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2793,(R Z4154 u115 115),Z1167⟩,⟨Z1510,(R u63 Z3234 63),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1573 63),Z3670,(R u65 Z117 65)⟩,⟨Z531,Z2020,Z3976,Z531⟩,⟨(R (R Z967 u91 91) u115 115),(R u63 Z2401 63),Z4094,(R (R Z967 u91 91) u115 115)⟩,⟨Z1239,Z2901,Z1239,Z1239⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R Z3912 u115 115),(R u65 Z237 65)⟩,⟨(R Z668 u109 109),Z2064,(R Z4011 u121 121),(R Z668 u109 109)⟩,⟨Z1046,(R u34 (R u18 Z2557 18) 34),(R Z4117 u107 107),Z1046⟩,⟨Z1337,(R u124 (R u123 Z3100 123) 124),Z1337,Z1337⟩⟩,⟨⟨Z334,(R u98 Z1836 98),(R Z3934 u115 115),Z334⟩,⟨(R u96 (R u80 Z806 80) 96),Z2228,(R Z4031 u121 121),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),Z4136,(R u82 Z1113 82)⟩,⟨(R Z1470 u157 157),Z3177,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u80 Z396 80),(R u98 Z1942 98),(R Z3955 u115 115),(R u80 Z396 80)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2367,(R Z4054 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2804,(R Z4159 u121 121),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),(R u63 Z3240 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1539 96),(R u63 Z3266 63),(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1961,Z3962,(R u65 Z440 65)⟩,⟨(R u82 Z909 82),Z2374,Z4060,(R u82 Z909 82)⟩,⟨(R u96 Z1213 96),(R u63 Z2815 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3896,(R u65 Z129 65)⟩,⟨Z615,Z2040,(R Z3984 u91 91),Z615⟩,⟨(R u82 Z1000 82),(R (R Z2458 u16 16) u176 176),Z4102,(R u82 Z1000 82)⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R Z2910 u119 119) u128 128),(R (R Z1285 u91 91) u121 121),(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R Z1745 u66 66) 98),Z3918,(R Z296 u66 66)⟩,⟨(R u80 Z712 80),(R u98 Z2157 98),Z4020,(R u80 Z712 80)⟩,⟨Z1064,(R (R Z2616 u59 59) u179 179),(R Z4123 u107 107),Z1064⟩,⟨Z1394,(R (R u124 Z3123 124) u128 128),Z1394,Z1394⟩⟩,⟨⟨Z342,Z1852,Z3940,Z342⟩,⟨(R u96 (R u80 Z815 80) 96),(R u124 Z2269 124),(R (R Z4039 u91 91) u107 107),(R u96 (R u80 Z815 80) 96)⟩,⟨Z1129,Z2753,Z4144,Z1129⟩,⟨Z1490,Z3222,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1546,Z3318,(R u65 Z28 65)⟩,⟨Z455,Z1988,Z3968,Z455⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 Z2388 63),Z4080,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1223 96),(R u63 Z2823 63),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1694 65) 98),(R Z3901 u91 91),(R Z190 u66 66)⟩,⟨Z628,Z2045,(R Z3996 u107 107),Z628⟩,⟨(R u82 Z1011 82),(R u80 Z2474 80),(R Z4108 u115 115),(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),Z2965,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z309,(R (R Z1793 u107 107) u115 115),(R Z3923 u91 91),Z309⟩,⟨(R (R Z747 u16 16) u143 143),Z2166,(R Z4024 u109 109),(R (R Z747 u16 16) u143 143)⟩,⟨Z1071,(R u124 Z2690 124),(R Z4128 u109 109),Z1071⟩,⟨(R u124 Z1436 124),(R u63 Z3128 63),(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z346,Z1894,Z3945,Z346⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z2299 u173 173),(R (R Z4044 u91 91) u115 115),(R u96 (R u80 Z822 80) 96)⟩,⟨(R Z1155 u151 151),Z2783,Z4151,(R Z1155 u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1569 63),Z3613,(R u65 Z32 65)⟩,⟨Z518,(R (R Z2010 u111 111) u119 119),Z3972,Z518⟩,⟨Z935,(R u63 Z2396 63),Z4086,Z935⟩,⟨(R u96 Z1228 96),(R Z2883 u184 184),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1731 98),(R Z3907 u107 107),(R u65 Z231 65)⟩,⟨Z658,Z2057,(R Z4006 u115 115),Z658⟩,⟨Z1027,Z2488,Z4113,Z1027⟩,⟨(R u82 Z1329 82),Z3010,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z320,(R u98 Z1826 98),(R Z3929 u107 107),Z320⟩,⟨(R u80 Z751 80),(R (R Z2196 u59 59) u171 171),(R Z4028 u115 115),(R u80 Z751 80)⟩,⟨(R u82 Z1103 82),(R Z2722 u181 181),Z4133,(R u82 Z1103 82)⟩,⟨Z1447,(R u63 Z3138 63),Z1447,Z1447⟩⟩,⟨⟨(R u80 Z381 80),(R u98 Z1932 98),(R Z3951 u109 109),(R u80 Z381 80)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2333,(R Z4049 u91 91),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2794,(R (R Z4155 u115 115) u121 121),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1527 96),(R u63 Z3236 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1643 96),Z3794,(R u65 Z125 65)⟩,⟨(R (R Z561 u91 91) u107 107),Z2021,Z3977,(R (R Z561 u91 91) u107 107)⟩,⟨(R (R Z969 u91 91) u115 115),(R u63 Z2402 63),Z4096,(R (R Z969 u91 91) u115 115)⟩,⟨Z1248,Z2904,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1737 98),Z3913,(R u65 Z238 65)⟩,⟨(R Z669 u109 109),Z2076,(R Z4012 u121 121),(R Z669 u109 109)⟩,⟨Z1051,(R u98 (R u82 Z2577 82) 98),(R (R Z4118 u107 107) u115 115),Z1051⟩,⟨(R (R Z1363 u59 59) u155 155),(R u124 (R u123 Z3101 123) 124),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z335,(R u98 Z1837 98),Z3935,Z335⟩,⟨(R u96 (R u80 Z809 80) 96),Z2230,Z4033,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),Z4137,(R u82 Z1115 82)⟩,⟨(R Z1471 u157 157),(R Z3201 u190 190),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1943 98),Z3956,(R u80 Z399 80)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2368,(R Z4055 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2805,Z4161,Z1182⟩,⟨Z1533,(R u63 Z3244 63),Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1540 96),(R u63 Z3267 63),(R u65 Z25 65)⟩,⟨(R u65 Z443 65),(R Z1979 u167 167),Z3963,(R u65 Z443 65)⟩,⟨(R u82 Z910 82),Z2375,Z4061,(R u82 Z910 82)⟩,⟨Z1215,(R u63 Z2817 63),Z1215,Z1215⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1666 1) 34),Z3897,(R u65 Z130 65)⟩,⟨Z618,Z2041,Z3986,Z618⟩,⟨(R u82 Z1007 82),(R (R Z2459 u16 16) u176 176),(R Z4103 u107 107),(R u82 Z1007 82)⟩,⟨Z1288,(R (R Z2934 u59 59) u185 185),Z1288,Z1288⟩⟩,⟨⟨(R Z298 u66 66),Z1746,Z3919,(R Z298 u66 66)⟩,⟨Z722,(R u98 Z2158 98),Z4021,Z722⟩,⟨Z1065,(R (R Z2620 u59 59) u179 179),(R Z4124 u109 109),Z1065⟩,⟨Z1402,(R u63 Z3125 63),Z1402,Z1402⟩⟩,⟨⟨Z343,Z1866,Z3942,Z343⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z2271 u107 107),(R (R Z4040 u91 91) u109 109),(R u96 (R u80 Z817 80) 96)⟩,⟨(R Z1151 u151 151),Z2755,Z4146,(R Z1151 u151 151)⟩,⟨(R Z1494 u95 95),Z3223,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1551,Z3488,(R u65 Z29 65)⟩,⟨(R Z507 u66 66),(R (R Z2005 u111 111) u119 119),Z3969,(R Z507 u66 66)⟩,⟨Z917,(R u63 Z2390 63),(R Z4082 u107 107),Z917⟩,⟨(R u96 Z1225 96),(R u63 Z2824 63),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z200 1),(R u98 (R u65 Z1695 65) 98),Z3902,(R u1 Z200 1)⟩,⟨Z634,Z2047,(R Z3998 u109 109),Z634⟩,⟨(R u82 Z1012 82),(R u80 Z2476 80),Z4109,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R u124 Z3003 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z310,(R (R Z1796 u107 107) u115 115),Z3924,Z310⟩,⟨(R (R Z748 u16 16) u143 143),(R (R Z2191 u59 59) u171 171),Z4025,(R (R Z748 u16 16) u143 143)⟩,⟨Z1072,(R u124 Z2691 124),(R Z4129 u109 109),Z1072⟩,⟨(R u96 Z1437 96),(R u63 Z3135 63),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z347,(R Z1900 u109 109),Z3948,Z347⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z2300 u173 173),(R Z4045 u91 91),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1156,Z2787,Z4152,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 Z1571 63),Z3632,(R (R u65 Z34 65) u66 66)⟩,⟨Z519,Z2011,Z3974,Z519⟩,⟨Z949,(R u63 Z2398 63),Z4090,Z949⟩,⟨Z1231,Z2897,Z1231,Z1231⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1732 98),(R Z3908 u109 109),(R u65 Z232 65)⟩,⟨(R Z666 u109 109),Z2059,Z4008,(R Z666 u109 109)⟩,⟨Z1038,Z2499,(R (R Z4114 u107 107) u109 109),Z1038⟩,⟨(R u82 Z1331 82),(R Z3016 u121 121),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z329,(R u98 Z1827 98),(R Z3930 u109 109),Z329⟩,⟨(R u80 Z752 80),Z2223,Z4029,(R u80 Z752 80)⟩,⟨(R u82 Z1107 82),(R Z2724 u181 181),Z4134,(R u82 Z1107 82)⟩,⟨Z1466,(R u63 Z3139 63),Z1466,Z1466⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1936 98),Z3952,(R u80 Z387 80)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2339,Z4052,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2799,(R Z4157 u115 115),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1528 96),(R u63 Z3238 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u80 Z1644 80) 96),Z3866,(R u65 Z126 65)⟩,⟨(R (R Z562 u91 91) u107 107),Z2025,(R Z3978 u121 121),(R (R Z562 u91 91) u107 107)⟩,⟨(R u18 Z985 18),Z2435,(R Z4097 u121 121),(R u18 Z985 18)⟩,⟨Z1251,(R (R Z2906 u119 119) u128 128),Z1251,Z1251⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z3914,(R u65 Z239 65)⟩,⟨Z671,(R (R (R Z2111 u107 107) u109 109) u121 121),Z4016,Z671⟩,⟨Z1053,(R u98 (R u82 Z2583 82) 98),(R Z4119 u107 107),Z1053⟩,⟨(R (R Z1364 u59 59) u155 155),(R u124 (R u123 Z3105 123) 124),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨Z336,(R u98 Z1838 98),Z3936,Z336⟩,⟨(R u96 (R u80 Z811 80) 96),(R u124 Z2261 124),(R Z4034 u91 91),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u82 Z1120 82),(R Z2749 u119 119),(R Z4138 u121 121),(R u82 Z1120 82)⟩,⟨(R Z1473 u157 157),(R Z3202 u190 190),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z402,(R u98 Z1948 98),Z3957,Z402⟩,⟨(R u82 Z901 82),Z2369,Z4056,(R u82 Z901 82)⟩,⟨Z1192,(R u63 Z2808 63),(R Z4162 u121 121),Z1192⟩,⟨Z1535,(R u63 Z3245 63),Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1541 96),(R u63 Z3272 63),(R u65 Z26 65)⟩,⟨(R u65 Z446 65),(R Z1982 u167 167),(R Z3964 u91 91),(R u65 Z446 65)⟩,⟨(R u82 Z912 82),(R Z2377 u109 109),(R Z4062 u121 121),(R u82 Z912 82)⟩,⟨(R u96 Z1216 96),(R u63 Z2820 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1689 65) 98),Z3899,Z139⟩,⟨Z621,Z2042,Z3992,Z621⟩,⟨(R u82 Z1008 82),(R (R Z2460 u16 16) u176 176),(R Z4104 u109 109),(R u82 Z1008 82)⟩,⟨(R u18 Z1290 18),(R (R Z2935 u59 59) u185 185),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z300,Z1763,Z3921,Z300⟩,⟨Z724,(R u98 Z2160 98),Z4022,Z724⟩,⟨Z1069,Z2647,(R Z4126 u109 109),Z1069⟩,⟨(R u96 Z1432 96),(R u63 Z3126 63),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z344,Z1875,Z3943,Z344⟩,⟨(R u96 (R u80 Z819 80) 96),Z2286,(R Z4041 u91 91),(R u96 (R u80 Z819 80) 96)⟩,⟨(R Z1153 u151 151),Z2781,(R Z4147 u121 121),(R Z1153 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z1566 63),Z3489,(R u65 Z30 65)⟩,⟨(R Z511 u66 66),(R (R Z2008 u111 111) u119 119),(R Z3970 u107 107),(R Z511 u66 66)⟩,⟨Z922,(R u63 Z2392 63),(R Z4084 u109 109),Z922⟩,⟨(R u96 Z1226 96),(R u63 Z2826 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 (R Z1729 u2 2) 34),Z3905,(R u1 Z212 1)⟩,⟨Z647,Z2051,Z4000,Z647⟩,⟨Z1021,(R u80 Z2479 80),Z4110,Z1021⟩,⟨(R u82 Z1323 82),(R u124 Z3004 124),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z314,Z1799,Z3927,Z314⟩,⟨(R (R Z749 u16 16) u143 143),(R (R Z2193 u59 59) u171 171),Z4026,(R (R Z749 u16 16) u143 143)⟩,⟨Z1074,(R Z2696 u115 115),(R (R Z4130 u109 109) u121 121),Z1074⟩,⟨(R u124 (R u96 Z1438 96) 124),(R u63 Z3136 63),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩⟩,⟨⟨Z348,(R Z1903 u109 109),Z3949,Z348⟩,⟨(R u80 Z825 80),Z2329,(R Z4046 u91 91),(R u80 Z825 80)⟩,⟨Z1158,Z2788,(R Z4153 u115 115),Z1158⟩,⟨Z1500,(R u63 Z3232 63),Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1572 63),Z3661,Z88⟩,⟨Z522,Z2019,(R Z3975 u115 115),Z522⟩,⟨(R (R Z965 u91 91) u115 115),(R u63 Z2399 63),(R Z4092 u115 115),(R (R Z965 u91 91) u115 115)⟩,⟨Z1235,Z2898,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z3909,(R u65 Z233 65)⟩,⟨(R Z667 u109 109),Z2063,Z4010,(R Z667 u109 109)⟩,⟨Z1039,(R (R Z2538 u115 115) u121 121),(R Z4115 u107 107),Z1039⟩,⟨(R u82 Z1332 82),(R u124 (R u123 Z3099 123) 124),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z333,(R u98 Z1828 98),Z3931,Z333⟩,⟨(R (R Z776 u95 95) u111 111),Z2224,Z4030,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2736,(R Z4135 u115 115),(R u82 Z1109 82)⟩,⟨(R Z1469 u157 157),(R u63 Z3140 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1937 98),Z3954,(R u80 Z388 80)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2345,Z4053,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2802,Z4158,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),(R u63 Z3239 63),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 (R u80 Z1646 80) 96),Z3868,(R u65 Z127 65)⟩,⟨(R (R Z563 u91 91) u107 107),Z2031,Z3980,(R (R Z563 u91 91) u107 107)⟩,⟨(R u82 Z997 82),(R Z2456 u176 176),(R Z4098 u121 121),(R u82 Z997 82)⟩,⟨Z1267,(R (R Z2907 u119 119) u128 128),Z1267,Z1267⟩⟩,⟨⟨Z262,(R u98 Z1740 98),(R Z3915 u121 121),Z262⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z2145 98),(R Z4017 u91 91),(R (R Z695 u16 16) u142 142)⟩,⟨Z1058,(R u98 (R u82 Z2586 82) 98),(R Z4120 u107 107),Z1058⟩,⟨(R (R Z1366 u59 59) u155 155),(R u124 (R u123 Z3106 123) 124),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨Z340,(R u98 Z1839 98),(R Z3937 u121 121),Z340⟩,⟨(R u96 (R u80 Z813 80) 96),(R u124 Z2265 124),(R Z4037 u91 91),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u82 Z1121 82),(R (R Z2750 u119 119) u125 125),Z4140,(R u82 Z1121 82)⟩,⟨Z1478,Z3220,Z1478,Z1478⟩⟩,⟨⟨Z406,(R u98 Z1950 98),(R Z3958 u121 121),Z406⟩,⟨(R u82 Z906 82),Z2370,Z4058,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),(R u63 Z2811 63),Z4164,(R u96 Z1210 96)⟩,⟨Z1536,(R u63 Z3246 63),Z1536,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
