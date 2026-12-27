import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 96768768688294) (lf 118761685827734) (lf 3326245)) (node (lf 7674638256168252833928) (lf 136901614182553) (lf 6510338135) (lf 100066161770526)) (node (lf 14698373275) (lf 14027399305) (lf 130307900334251) (lf 126458467762266)) (node (lf 1368103) (lf 123709085573321) (lf 8121147479) (lf 1368103))) (node (node (lf 1269901) (lf 1080961229026328720) (lf 136904298930391) (lf 3162467)) (node (lf 30238650327059) (lf 103366643761306) (lf 15101305049) (lf 128654538260526)) (node (lf 8117414157133615890572) (lf 14698537163) (lf 131957302051020) (lf 136355146301546)) (node (lf 3825606697) (lf 8855446076609772716176) (lf 16712016089) (lf 3825606697))) (node (node (lf 112710479126669) (lf 12416622771) (lf 4501428942933745811482) (lf 123154966773776)) (node (lf 3246879176145877778440) (lf 4228309039) (lf 16242229475) (lf 119859250413626)) (node (lf 87421510402190) (lf 1695823) (lf 16175177905) (lf 87421510402190)) (node (lf 11745468587) (lf 1744981) (lf 67077994676284) (lf 11745468587))) (node (node (lf 113811198713999) (lf 101717107957911) (lf 6241869853) (lf 131951596797976)) (node (lf 1269787) (lf 127008023060679) (lf 1908841) (lf 117661569302606)) (node (lf 123705863954589) (lf 114363102445710) (lf 134156727894194) (lf 123705863954589)) (node (lf 12685025453) (lf 1761367) (lf 16644964576) (lf 12685025453)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 53332287348809) (lf 3244337)) (node (lf 3422773267) (lf 1531963) (lf 6376087631) (lf 117658348077086)) (node (lf 51129505521691) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 136354072559706)) (node (lf 10847144912192706764806) (lf 123709085573265) (lf 7986896951) (lf 10847144912192706764806))) (node (node (lf 1400975) (lf 63225878470707) (lf 136903762043033) (lf 3252619)) (node (lf 47832447049751) (lf 4094124077) (lf 15101304993) (lf 113261912113206)) (node (lf 34636696870935) (lf 5436448843) (lf 7584211051) (lf 34636696870935)) (node (lf 15637749927) (lf 63228026216531) (lf 1007731) (lf 15637749927))) (node (node (lf 25840603766799) (lf 12685090997) (lf 120960977617098) (lf 136349106503696)) (node (lf 101715631349911) (lf 1679561) (lf 4353927054535982596166) (lf 131953878499386)) (node (lf 53328528793629) (lf 43435743043599) (lf 1085497268139327664) (lf 53328528793629)) (node (lf 15772000427) (lf 7852466261) (lf 1007711) (lf 15772000427))) (node (node (lf 113811198828687) (lf 101167352135830) (lf 123709890977997) (lf 100066027552796)) (node (lf 32437673615379) (lf 126458200129735) (lf 132506789404841) (lf 128656685744206)) (node (lf 88521223381137) (lf 53331750412361) (lf 2007157) (lf 88521223381137)) (node (lf 15906349229) (lf 65426780905495) (lf 3227907) (lf 15906349229)))) (node (node (node (lf 9740205152083657170950) (lf 97318524526737) (lf 66526426882073) (lf 3178821)) (node (lf 117110136316053) (lf 4501284810151336165402) (lf 6375989279) (lf 128653464518686)) (node (lf 121508719763613) (lf 1486246156383649867) (lf 1941613) (lf 133055940280416)) (node (lf 127005875364007) (lf 123709085524113) (lf 2039929) (lf 127005875364007))) (node (node (lf 1663147) (lf 133602945179827) (lf 136903761928345) (lf 85771570872336)) (node (lf 118209782210711) (lf 103916399599773) (lf 1013430876934635680) (lf 126456051843126)) (node (lf 3468267126078467915790) (lf 14832738507) (lf 7449960551) (lf 3468267126078467915790)) (node (lf 12416524425) (lf 120410953392339) (lf 8255332459) (lf 12416524425))) (node (node (lf 43432789794823) (lf 16443220149) (lf 120410617757850) (lf 102264782405656)) (node (lf 119307280490633) (lf 1630279) (lf 128108608643271) (lf 1753174)) (node (lf 18143888220177) (lf 4058707078566841466894) (lf 4501537042520553046066) (lf 18143888220177)) (node (lf 15772115115) (lf 16443416787) (lf 974911) (lf 15772115115))) (node (node (lf 97317584773261) (lf 66524279136309) (lf 123709890928797) (lf 117658213859356)) (node (lf 102815008792731) (lf 5436416009) (lf 1080992019110232232) (lf 119861129461846)) (node (lf 1008894837821505680) (lf 62128917192781) (lf 13724918087124272185396) (lf 1008894837821505680)) (node (lf 4058562945784431853582) (lf 4353854988144777674774) (lf 3211529) (lf 4058562945784431853582)))) (node (node (node (lf 109961364504713) (lf 132503030849681) (lf 123709622509781) (lf 3342663)) (node (lf 1237015) (lf 102816351084699) (lf 436900847076180048) (lf 100067235512366)) (node (lf 8117288054694580748428) (lf 129207314784459) (lf 13429734148749316948012) (lf 133056342933606)) (node (lf 126456052433063) (lf 8265082710607389065360) (lf 545000433077911608) (lf 126456052433063))) (node (node (lf 13758505101) (lf 133053122248883) (lf 1794139) (lf 1179664)) (node (lf 117659959279767) (lf 103915929829532) (lf 194621209362531) (lf 136351656640566)) (node (lf 720663361889681550) (lf 15906611405) (lf 7449927727) (lf 720663361889681550)) (node (lf 1400875) (lf 119861130461395) (lf 8255266875) (lf 1400875))) (node (node (lf 11745239183) (lf 4353710855362368126998) (lf 6510321755) (lf 119856968712216)) (node (lf 7969822190145161576596) (lf 56630687883271) (lf 127558852821190) (lf 1917034)) (node (lf 10625473221738958618640) (lf 113813078204559) (lf 134706483716275) (lf 10625473221738958618640)) (node (lf 11879686315) (lf 16443482325) (lf 549504033107984446) (lf 11879686315))) (node (node (lf 7674566190327676371080) (lf 101717107875993) (lf 1008927827197264028) (lf 128653330300956)) (node (lf 120409073885339) (lf 15638012103) (lf 4501501009324950700106) (lf 131955757547606)) (node (lf 1417385) (lf 62128917192721) (lf 134706416484532) (lf 1417385)) (node (lf 97318524510351) (lf 119311441649815) (lf 3178789) (lf 97318524510351))))) (node (node (node (node (lf 17314234374) (lf 96768768688270) (lf 118211594469526) (lf 3211559)) (node (lf 1812111379) (lf 833265998702641304) (lf 6510338127) (lf 102265185058846)) (node (lf 981886983952629915) (lf 15638143177) (lf 130307900137643) (lf 128657491050586)) (node (lf 56628003282983) (lf 132505178595529) (lf 8121147447) (lf 56628003282983))) (node (node (lf 1400973) (lf 1080961229026295952) (lf 123709622509721) (lf 3309923)) (node (lf 47830836371475) (lf 102816283967642) (lf 123709890961569) (lf 131953073193006)) (node (lf 1302559) (lf 15772278987) (lf 131957302050988) (lf 133057014022256)) (node (lf 11879653543) (lf 1728595) (lf 16712016057) (lf 11879653543))) (node (node (lf 918828892453732493) (lf 12685058227) (lf 4501428942383386017818) (lf 126453501706256)) (node (lf 84122774184073) (lf 4228309023) (lf 16242262243) (lf 123157785346106)) (node (lf 1318945) (lf 61028331806795) (lf 132507057660081) (lf 1318945)) (node (lf 129204361732267) (lf 5973385299) (lf 67077457805372) (lf 129204361732267))) (node (node (lf 11745353871) (lf 101717107859607) (lf 6510321741) (lf 133051108442136)) (node (lf 32437673631771) (lf 127008023109831) (lf 66528037642343) (lf 119860592590926)) (node (lf 88521357598865) (lf 113813011087502) (lf 134156727763122) (lf 88521357598865)) (node (lf 11879686285) (lf 48934106587159) (lf 3162371) (lf 11879686285)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 66526963769431) (lf 3162419)) (node (lf 5570256915) (lf 33539064422427) (lf 6376087583) (lf 119857371365406)) (node (lf 121506840682651) (lf 1663051) (lf 129758144315562) (lf 126458870415456)) (node (lf 100617059377319) (lf 132505178595473) (lf 7986798679) (lf 100617059377319))) (node (node (lf 1663119) (lf 11289920813158069854226) (lf 123709622493337) (lf 3187075)) (node (lf 100615985504407) (lf 4094124061) (lf 123709622460577) (lf 117659958689846)) (node (lf 3468267126628559306774) (lf 6241787981) (lf 7584211047) (lf 3468267126628559306774)) (node (lf 12416589993) (lf 50033618214931) (lf 1007723) (lf 12416589993))) (node (node (lf 43432789811215) (lf 12416622741) (lf 990912328639266970) (lf 85772107743256)) (node (lf 119307817394327) (lf 1745097) (lf 4353927054535982596134) (lf 133053390143546)) (node (lf 18144022437905) (lf 61028197556239) (lf 1990771) (lf 18144022437905)) (node (lf 12550791339) (lf 6241820693) (lf 1007679) (lf 12550791339))) (node (node (lf 927837191354318991) (lf 101167352037526) (lf 123709890977949) (lf 102265050841116)) (node (lf 50029859659795) (lf 1646665) (lf 136904835915977) (lf 131955220676686)) (node (lf 123705863938201) (lf 62128917192783) (lf 8121131123) (lf 123705863938201)) (node (lf 15906218125) (lf 4353854988144777773126) (lf 3293443) (lf 15906218125)))) (node (node (node (lf 92919001391241) (lf 132503030849709) (lf 66526963769429) (lf 3293509)) (node (lf 98966516727957) (lf 4501284809600976371738) (lf 1843297) (lf 131951999451166)) (node (lf 121508719730837) (lf 120410416455883) (lf 7584194667) (lf 136354475212896)) (node (lf 100067236446375) (lf 132505178546321) (lf 545000433883349080) (lf 100067236446375))) (node (node (lf 909820593553129612) (lf 133603213615283) (lf 9150593986187843240136) (lf 86871082516496)) (node (lf 100066162573463) (lf 103916332548268) (lf 1859683) (lf 128655075131446)) (node (lf 88521357615255) (lf 15906480331) (lf 7449960527) (lf 88521357615255)) (node (lf 15637881001) (lf 133605092925651) (lf 8255332443) (lf 15637881001))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 1810525) (lf 1245208)) (node (lf 119309428072601) (lf 56630687899719) (lf 128108608643239) (lf 1785946)) (node (lf 53328528777241) (lf 4058707078016750108686) (lf 4501537042520552914994) (lf 53328528777241)) (node (lf 1053944579064430763) (lf 14295916693) (lf 909407) (lf 1053944579064430763))) (node (node (lf 114910844559497) (lf 66524279136281) (lf 123709890863261) (lf 119857237147676)) (node (lf 120407194837147) (lf 5973286921) (lf 1117024664621220008) (lf 123159664394326)) (node (lf 1008894837821472912) (lf 53331750395921) (lf 136905641320661) (lf 1008894837821472912)) (node (lf 4058562945784431820814) (lf 4353854987594686316566) (lf 3244303) (lf 4058562945784431820814)))) (node (node (node (lf 109962438246537) (lf 132503030833297) (lf 136903762043093) (lf 3162443)) (node (lf 30238650343447) (lf 846779546229620890) (lf 436900847076180000) (lf 1425454)) (node (lf 8117414157133615939732) (lf 14698520779) (lf 132507057873101) (lf 136354877866086)) (node (lf 1384489) (lf 8855378520966094717072) (lf 16712114393) (lf 1384489))) (node (node (lf 13758603405) (lf 133053390684339) (lf 51133398278171) (lf 113259361976336)) (node (lf 1253401) (lf 4228341815) (lf 194621209395299) (lf 1523770)) (node (lf 87971601793174) (lf 14832738445) (lf 7449731119) (lf 87971601793174)) (node (lf 58827831894059) (lf 133055269994707) (lf 8255135803) (lf 58827831894059))) (node (node (lf 13892722831) (lf 4353710855362368028694) (lf 53332555816989) (lf 123155503644696)) (node (lf 7969822186296669536392) (lf 12027736546106405347334) (lf 127558852821158) (lf 1966192)) (node (lf 10625756950164750401552) (lf 114363102478534) (lf 134706483585203) (lf 10625756950164750401552)) (node (lf 12684992683) (lf 14832803989) (lf 2040049) (lf 12684992683))) (node (node (lf 7674638247921714299016) (lf 136901614297257) (lf 995415378645057692) (lf 131951865233436)) (node (lf 12550660251) (lf 13490512009) (lf 4501501009324950700074) (lf 133055269191766)) (node (lf 1482921) (lf 123709085573325) (lf 136355885252788) (lf 1482921)) (node (lf 97318524477583) (lf 118211661586583) (lf 3195173) (lf 97318524477583))))) (node (node (node (node (lf 2617319431) (lf 96768768655502) (lf 1777753) (lf 3244331)) (node (lf 1812127763) (lf 1116994424628740264) (lf 6510338079) (lf 1294366)) (node (lf 1286173) (lf 14564270217) (lf 129758144512202) (lf 131956025983066)) (node (lf 56628540203047) (lf 114912858284177) (lf 7986896999) (lf 56628540203047))) (node (node (lf 1663117) (lf 1080961228892078224) (lf 136903762043081) (lf 3309933)) (node (lf 30238650327047) (lf 1548349) (lf 15101305041) (lf 102266795671606)) (node (lf 18144022454295) (lf 15772377291) (lf 130307833036972) (lf 136355548954736)) (node (lf 12416524455) (lf 50033618231379) (lf 136904835801273) (lf 12416524455))) (node (node (lf 1171471) (lf 12148170901) (lf 121510733439179) (lf 128652524994576)) (node (lf 119307280507029) (lf 4228243487) (lf 1892455) (lf 126456320278586)) (node (lf 18144022470681) (lf 44535523139599) (lf 132506789224625) (lf 18144022470681)) (node (lf 12550774955) (lf 6241820755) (lf 1007735) (lf 12550774955))) (node (node (lf 13892837519) (lf 100617327796375) (lf 6510321693) (lf 136349643374616)) (node (lf 50029859676187) (lf 117661570236615) (lf 136905372803303) (lf 123159127523406)) (node (lf 123705863954585) (lf 1712209) (lf 1099011914909499570) (lf 123705863954585)) (node (lf 15906250925) (lf 48934106488855) (lf 3187075) (lf 15906250925)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 53332287348761) (lf 3309875)) (node (lf 99516339658901) (lf 32439015923739) (lf 6376054863) (lf 123155906297886)) (node (lf 121508719730843) (lf 50033081294923) (lf 1062978719843958954) (lf 128657893703776)) (node (lf 127005338443943) (lf 123709085556881) (lf 7986798647) (lf 127005338443943))) (node (node (lf 1400987) (lf 11289920815357093109778) (lf 136903762026649) (lf 3219847)) (node (lf 118208171548823) (lf 4094074909) (lf 15101272225) (lf 119858981978166)) (node (lf 3468267126628559306766) (lf 7315529805) (lf 7584211023) (lf 3468267126628559306766)) (node (lf 11879653513) (lf 63227757748243) (lf 1007707) (lf 11879653513))) (node (node (lf 43433863553039) (lf 16443187381) (lf 120960977617050) (lf 86871619387416)) (node (lf 101715094462601) (lf 1745101) (lf 4353927054535982366758) (lf 136351925076026)) (node (lf 53328528793625) (lf 4058707078566841499718) (lf 64329148555347) (lf 53328528793625)) (node (lf 129205167055019) (lf 14564368595) (lf 974959) (lf 129205167055019))) (node (node (lf 1187857) (lf 100617260679318) (lf 121510733455517) (lf 1277980)) (node (lf 50031738740763) (lf 5436416071) (lf 136904835915945) (lf 133054732320846)) (node (lf 123705863905425) (lf 53331750412305) (lf 8121131093) (lf 123705863905425)) (node (lf 1433647) (lf 3468384250458863616022) (lf 3326211) (lf 1433647)))) (node (node (node (lf 110511187435657) (lf 97318524493969) (lf 66526963769417) (lf 3342661)) (node (lf 116560313385109) (lf 103916399648939) (lf 53332555800657) (lf 133051511095326)) (node (lf 121508719730829) (lf 129206509478091) (lf 7584194637) (lf 128658296356966)) (node (lf 126455515512999) (lf 132506252353681) (lf 545000433883349048) (lf 126455515512999))) (node (node (lf 10537279629) (lf 133603213631667) (lf 8265118743802991411352) (lf 100065222246416)) (node (lf 117658348617879) (lf 103916332548252) (lf 63229100089443) (lf 131953610063926)) (node (lf 88521357615247) (lf 14832771277) (lf 7449960495) (lf 88521357615247)) (node (lf 15637749897) (lf 133605361361107) (lf 8255332411) (lf 15637749897))) (node (node (lf 9961593105863934074886) (lf 1499191) (lf 53332555817045) (lf 113259898847256)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 128108608413863) (lf 1835104)) (node (lf 53328528777233) (lf 114912858300615) (lf 4501537041969656250418) (lf 53328528777233)) (node (lf 3288703019) (lf 14832836821) (lf 909375) (lf 3288703019))) (node (node (lf 114910844690577) (lf 101717107974297) (lf 1008927827197329612) (lf 123155772080156)) (node (lf 12550643867) (lf 14027399367) (lf 1925227) (lf 126458199326806)) (node (lf 1008894837687255184) (lf 62128917192777) (lf 136905641320629) (lf 1008894837687255184)) (node (lf 4058562945234340462606) (lf 119311441748167) (lf 3178785) (lf 4058562945234340462606)))) (node (node (node (lf 109962438312073) (lf 132503030800529) (lf 119311441764505) (lf 3342667)) (node (lf 47830836387863) (lf 103366643826858) (lf 436900847076114464) (lf 123156980039726)) (node (lf 8117414157133615939724) (lf 15772262603) (lf 132507057873069) (lf 131957099724906)) (node (lf 3288670247) (lf 8855446076609906966672) (lf 16712114361) (lf 3288670247))) (node (node (lf 13758734477) (lf 3825639475) (lf 4501428942933745877066) (lf 117657408552976)) (node (lf 48929945346057) (lf 4228341807) (lf 133606435250403) (lf 113262180548666)) (node (lf 87971601793166) (lf 15906480269) (lf 1974385) (lf 87971601793166)) (node (lf 1342130966965354539) (lf 133055538430163) (lf 67077994807388) (lf 1342130966965354539))) (node (node (lf 96217938927759) (lf 4353710854812276670486) (lf 6241869909) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 127558852591782) (lf 1982578)) (node (lf 88521357631641) (lf 936862535504150670) (lf 133605898215603) (lf 88521357631641)) (node (lf 11611234445) (lf 16443416725) (lf 2040033) (lf 11611234445))) (node (node (lf 7674638256168252850316) (lf 136901614297241) (lf 1008927826794610844) (lf 133051376877596)) (node (lf 14698143899) (lf 14564335817) (lf 4501501009324950503466) (lf 136353804124246)) (node (lf 1482925) (lf 132505178595533) (lf 8121147507) (lf 1482925)) (node (lf 96218744414351) (lf 118761685926086) (lf 3227941) (lf 96218744414351))))) (node (node (node (node (lf 1543626759) (lf 96218677297294) (lf 53332287348821) (lf 3309867)) (node (lf 5570224147) (lf 1116994424494424216) (lf 6376087639) (lf 113260301500446)) (node (lf 33537319477275) (lf 15638012041) (lf 129758144512170) (lf 133055537627226)) (node (lf 56628003266567) (lf 132506252353743) (lf 7986896983) (lf 56628003266567))) (node (node (lf 1269903) (lf 1466419) (lf 119311441666201) (lf 3309941)) (node (lf 47830836371463) (lf 4094124085) (lf 123709890896033) (lf 1490998)) (node (lf 18144022454287) (lf 1053962173398221003) (lf 131957301805228) (lf 136355683172466)) (node (lf 11342766217) (lf 63228026200147) (lf 1121530463204868280) (lf 11342766217))) (node (node (lf 17043571204103) (lf 16443154611) (lf 121510733439131) (lf 131951059927056)) (node (lf 88520954929289) (lf 178126521466952) (lf 65427854647335) (lf 128655343566906)) (node (lf 18144022470673) (lf 44535523106831) (lf 16174948529) (lf 18144022470673)) (node (lf 129205167038635) (lf 6241853525) (lf 1007727) (lf 129205167038635))) (node (node (lf 13892968591) (lf 101167352135846) (lf 123709890978005) (lf 86871887822876)) (node (lf 50031738724379) (lf 126457663258823) (lf 132506789404873) (lf 126457662455886)) (node (lf 123705863954577) (lf 53331750412365) (lf 133605831098546) (lf 123705863954577)) (node (lf 12684992653) (lf 65426781003799) (lf 3195139) (lf 12684992653)))) (node (node (node (lf 4764917767) (lf 11216124826914660876304) (lf 66526426882121) (lf 3350935)) (node (lf 117108525703317) (lf 4501284810151336230938) (lf 6376054815) (lf 126454441230366)) (node (lf 121506840682637) (lf 58829979639883) (lf 129207784521898) (lf 131956428636256)) (node (lf 127005875314855) (lf 132505178579089) (lf 7986667575) (lf 127005875314855))) (node (node (lf 1663131) (lf 102816619602099) (lf 123709622395033) (lf 83572547584016)) (node (lf 118209782161559) (lf 103916399665309) (lf 15101206689) (lf 123157516910646)) (node (lf 3468267126628559273998) (lf 14027432139) (lf 7584210991) (lf 3468267126628559273998)) (node (lf 15637815465) (lf 63228026183699) (lf 1007675) (lf 15637815465))) (node (node (lf 25840603750407) (lf 12685058197) (lf 120960977551514) (lf 100065759117336)) (node (lf 119307280507017) (lf 14228750536) (lf 4353927053985891008550) (lf 1687630)) (node (lf 53328528793617) (lf 4058707078566841499662) (lf 4501537042520553046098) (lf 53328528793617)) (node (lf 15772016811) (lf 14832804051) (lf 974943) (lf 15772016811))) (node (node (lf 2951695242168969052168) (lf 1515577) (lf 121510733389981) (lf 113260167282716)) (node (lf 10671595675) (lf 5973352521) (lf 136904835670185) (lf 136353267253326)) (node (lf 1008894837821505688) (lf 62127843434513) (lf 8121131061) (lf 1008894837821505688)) (node (lf 4058562945784431853606) (lf 4353854988144777773078) (lf 3350935) (lf 4058562945784431853606)))) (node (node (node (lf 110512261243017) (lf 132503030849705) (lf 66526963769369) (lf 3162439)) (node (lf 116560313417877) (lf 103916399648923) (lf 53332287299617) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 13893214411) (lf 7584194605) (lf 131956831289446)) (node (lf 126456052383911) (lf 8855446076609906966728) (lf 545000433883217976) (lf 126456052383911))) (node (node (lf 11611021453) (lf 102266796671155) (lf 9150593986187708924056) (lf 102264245534736)) (node (lf 117659959230615) (lf 103916332482716) (lf 194620672491619) (lf 133053121708086)) (node (lf 88521357582479) (lf 15906513101) (lf 7449927759) (lf 88521357582479)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 8255266907) (lf 8560118009301034123400))) (node (node (lf 10671497359) (lf 4353710855362368127014) (lf 53332555817037) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 56630151012359) (lf 127008828350631) (lf 1884262)) (node (lf 53328528744465) (lf 114912858267791) (lf 134706483716307) (lf 53328528744465)) (node (lf 4094042157) (lf 16443449557) (lf 778303) (lf 4094042157))) (node (node (lf 6493974569610265067656) (lf 136901614297269) (lf 1008927827197329564) (lf 126454307012636)) (node (lf 14698127515) (lf 14564270279) (lf 59930565173323) (lf 128657222615126)) (node (lf 160532187676712) (lf 53331750363153) (lf 134706483601589) (lf 160532187676712)) (node (lf 97318524510375) (lf 119311441748119) (lf 3293473) (lf 97318524510375)))) (node (node (node (lf 1171597) (lf 1080961229026328744) (lf 123709622509769) (lf 3318163)) (node (lf 47832447000599) (lf 103366643826842) (lf 436900846807679008) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 132507057627309) (lf 133056611369066)) (node (lf 2751782921) (lf 8855446076609906933904) (lf 136905641107641) (lf 2751782921))) (node (node (lf 95118293082253) (lf 4094074931) (lf 4501428942933745877018) (lf 119856431841296)) (node (lf 3246879176145877778452) (lf 4228341791) (lf 15705358563) (lf 117660227125306)) (node (lf 87971601760398) (lf 8707854109071898132620) (lf 16175177937) (lf 87971601760398)) (node (lf 102816082665643) (lf 133055538446547) (lf 67077994807356) (lf 102816082665643))) (node (node (lf 113810124972175) (lf 101717107957927) (lf 6241869901) (lf 128653061865496)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 127008761233574) (lf 2031736)) (node (lf 88521357631633) (lf 114363102478478) (lf 134156727894226) (lf 88521357631633)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 1974497) (lf 15906218155))) (node (node (lf 7674638256168252850312) (lf 136901614280857) (lf 6510338139) (lf 136349911810076)) (node (lf 120409073901723) (lf 15638077641) (lf 4501501008774590709802) (lf 123159932829786)) (node (lf 12081004712) (lf 114912858316945) (lf 8121147495) (lf 12081004712)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3309861) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6a394c3b707f9 0x1b9a395c639041a 0xb3a396c52b0a5a 0xbd41af472f85fa) (w 0x15fc264473186c6 0x1c5c297869e8993 0x14ac29c86a28d3f 0x105c32e469f8d3e)) (q (w 0x1cce014835e8cbb 0x18439ac37f06bd 0x1c6c32e870a8e6f 0x1ce6070829e8cbb) (w 0x136239dc0ed0d85 0xa4285473d897a 0x1d0621382ce8e7f 0x1d0e271857f0b25))) (q (q (w 0x1d1638b83790c85 0x17623a3c1a504d1 0xc7c22447498a56 0x1d360d484f28e97) (w 0x1cba3a7c3b70891 0x1d4e1b08751865e 0xd823aac317059d 0xe1416747578056)) (q (w 0xcfc167475986fe 0xd8c39882e88eb7 0x1d7e0e682068ebb 0xa723b0c23504d1) (w 0x102c2cb4763846a 0xe161c283608ecb 0x127a2c9c4e10b25 0x1a6a3b3c37902ae)))) (q (q (q (w 0xb0c3424769857a 0x2b43b6c6a70ed7 0x1b4432983ff015e 0x1dbe202840b082e) (w 0x1dc62db85b90d81 0x1dce2bf85810de9 0x1dd629485310e2d 0x1dcc38d858b0df9)) (q (w 0x1dde076812c8ee7 0x1de62c0858f0d71 0x1de437e85830d55 0x1d4e3a983628ef7) (w 0x1df62bf85830d61 0x1df435c858d0e35 0xd8c013844e8efb 0x6cc133477f8642))) (q (q (w 0x7c23c0c18f09ba 0x102c24f47838376 0x1bc417187008f0b 0x1e260b3813e8f0f) (w 0x17e4305c62b0c15 0x502115c1770456 0x9342bd478b8162 0xbd417e8400849b)) (q (w 0x1e3e27184cc8f1b 0x80c3c8c02b0a15 0x70c109851d0f27 0x1ce615287388f2b) (w 0xb0c0a6809b025d 0x1e6612082368f2f 0x13943cdc19109b5 0x1b6c34d86a70dae))))) (q (q (q (q (w 0x2b409f44e58dbe 0x1e7e056813a8f3b 0x35a3d0c0690279 0x1b023d1c423015a) (w 0x3dc36047a58b5a 0x17bc30a47a781ea 0xb3a2f7c601058e 0xb8c1ad46018702)) (q (w 0x180623486008f53 0x1d023d5c3210d9d 0x5943d14741883a 0x1b5424086d08f47) (w 0x1ebe1bd82ce8f5b 0x123c36847b18d9e 0x160c35447b38d0a 0xafc34247b58dde))) (q (q (w 0x1b442c786a68f6f 0x1a042c786888f73 0x1ef60e082028f77 0x1ae23dfc19104d9) (w 0x1f0635786ab0816 0x1f0e37985810e25 0x3ec3e2c0650279 0x1f2603482028f8f)) (q (w 0xb1a3e5c5a90b81 0x160436647cd8c22 0x160434b47cf8d7e 0x160c34b47d18d12) (w 0x14b434347d38d02 0x14b436747d58d26 0x19c10347d78db6 0x97c01382068fb3)))) (q (q (q (w 0x1f6e0df82a1053a 0x4f23eec321089d 0x1f8634d87df80c6 0x1f8e35382c101f6) (w 0xfec1b147e58d76 0xa7c016829c8fcf 0x1fae01482a28fd3 0x8023f6c0650d9d)) (q (w 0x18c0a047ef839a 0x1a6a3f9c0fb0fe3 0x1a9c03487f58582 0x73428547f78d9e) (w 0x1fee03481408ff3 0x1ff636f857d0db9 0x1a9c3ffc5830dbd 0x1abc2c187129003))) (q (q (w 0x20162c386dc9007 0x12f428348078da2 0x202e240849c9013 0x10fa406c2dd06c1) (w 0x44c04b480f8752 0xd6a408c24f07b6 0x1c0a409c3610056 0x1dc63b886c70b76)) (q (w 0x1a4240ac3210891 0x137240bc6930a52 0x64410348198322 0xba440ec0311037) (w 0x207e033836106be 0x208638c83a90e01 0x1b6a411c5a90bb1 0x17742ef86df09c6)))))) (q (q (q (q (q (w 0x209e29d86ce904b 0xb1434d48298d36 0x12d4348482b8d0a 0x12d4386482d8d2a) (w 0x20c61228096905f 0x20ce33a80e50dfd 0x20d603381cb0405 0x1c7241bc2c503e5)) (q (w 0x1bea41cc5310a56 0x1a8a41dc58b0b0a 0x1a82351c71d0a6a 0x1a86351852f0a52) (w 0x1a8e017850b0985 0x1a7441ec5350e19 0x19d423086fe8d3b 0x21060f4850a907f))) (q (q (w 0xcdc293484383b6 0xb2c16683a0908b 0x21262b58596908f 0x212e15581bb0521) (w 0x1da426c229051d 0x4ea427c0230052 0x214e056885182ba 0x21560bc817d0509)) (q (w 0x153a42bc1110571 0x144c2de48598746 0x1724114855090b7 0x217e113855090bb) (w 0x13f2430c20903e1 0xd941b048638a26 0x904124829e90cb 0x21a60dd81f490cf)))) (q (q (q (w 0x178a2e9c5d70ba6 0xc2fc886b8c56 0x15ac34b486d82ee 0x17262e4855090df) (w 0x1f2a438c3050035 0x178c00148738556 0x144c2e145e38bca 0x21d62b585528bcb)) (q (w 0x11f243bc27304b5 0x60412d4879879e 0x21f60c2825a90f7 0x7d243fc383059d) (w 0x114c2de4881830a 0x221604c81409107 0x221e016802f0a1d 0x143a444c31f06c5))) (q (q (w 0x7ca445c0290056 0x3f4228488d830a 0x224604d8258911f 0x80a2e9c1850ba5) (w 0x80a449c1db03c2 0x225e0cb88958346 0x155244cc02d040d 0x18ac30d489b8746)) (q (w 0x180623386008c37 0x165244ec4e10b31 0x3f422745958ad2 0xb3c1c0835a913f) (w 0x1eb444f846708d2 0x1b4c24686cf0f66 0x1cc2450c6d1090e 0x119c23482cf0fda))))) (q (q (q (q (w 0x1ecc3d680fd089e 0x121c369848d0d9e 0x123436783210da2 0x1eb636884870da6) (w 0x972451c2730dbd 0x106416748a58132 0x229e20183ff05ba 0x122c454c3210da5)) (q (w 0x22b605888ab8d0a 0x2c407e802b0281 0x124424486850da6 0x1b4a457c7ad0d9e) (w 0x22c623f84830f56 0x107c459c2dd0801 0x22de017813a916b 0x100401783590f15))) (q (q (w 0x22b445588b7095a 0x1eb445886d5115e 0x4ec254889e86b3 0xedc22848ab81fa) (w 0x1b5405888aa915b 0x1b4c24886850906 0x22ae3d683590912 0x3f4457c7ed0281)) (q (w 0x22de3d680b11156 0xd7a3a3c7470329 0x12bc1af48b98fda 0x1fb409f86cf06b2) (w 0x1b543d680b11156 0x22de45b86d308fe 0x1ec245dc2e306c5 0x113a3d8c6cf0702)))) (q (q (q (w 0xec416e82cf08d2 0x9c1af48bd86b6 0xec43d888bd117f 0xb7416748bd8d9e) (w 0x9c234835d1183 0xb3a40ac451102a 0x119c22448c388d2 0x231e2348448918b)) (q (w 0x1ec240ac8c51029 0x1b4c45e8815118a 0x1a14242848b0daa 0xd6445586cf116e) (w 0xaac33643598f5a 0x80c016813c902b 0x6640cb81a3095e 0x10643f683fd05c6))) (q (q (w 0x1eb41ac83410f62 0x2314369848b0d0a 0xb3a455c3410f62 0x1e341ff88b787aa) (w 0x223c34248c9866a 0x11fc242888f8da6 0x22ae45588cb8daa 0xb3a466c06906bd)) (q (w 0x122c36988c5118e 0x23341ad868505ba 0x1ea446583590332 0x223a455c7ad1156) (w 0x22ac36784910912 0x22ae45a86ce911f 0x1ec4462c2dd06b5 0x12bc09f48c78d9e))))))) (q (q (q (q (q (q (w 0xd7c1b183fb1197 0x122c36786850fda 0x1eb41d886d30912 0x122c34248cf911e) (w 0x22f40cc86d3119a 0x1eb436787b10f52 0x22f6467888f06b2 0x234607e84a90fbd)) (q (w 0x194c469c8770dbd 0x1e8c04c85a711ab 0x69c2008579012e 0xb840bd81a50352) (w 0x107c46881990326 0x227c234846b059e 0x1a9c0c085d70b9e 0x124434288cf06b2))) (q (q (w 0x22f424486d3076e 0x5023d1c7ad111e 0x1fb407e836307f6 0x121436986cf0d0a) (w 0x1e8c36a847f0906 0x80a3d1c7ad111e 0x65c0d187a30062 0xd643d682e30332)) (q (w 0x22f607e8140911f 0x113244bc8970331 0x225c17082cf08ce 0x22f41fd80310636) (w 0x1a1436a86d301fa 0x1b3c24884830912 0x1e8c1ac87ad111e 0x233e17b83fe911f)))) (q (q (q (w 0x223e3d1802b111d 0xd82468c02b0f45 0x124436a86cf0f62 0x235e468888f090a) (w 0x225c26c84eb11a5 0x1a9c0c085d70b9e 0x50405686530132 0xff41db84c3005e)) (q (w 0xc416588d70d0a 0x107c447835911a2 0xc943d684830daa 0x234e3d184890da6) (w 0xe04369847f0da9 0x234c36783610642 0x234e468888f0f46 0x13ca46bc17d0449))) (q (q (w 0x130c26c81a90bba 0x106444b83fd0766 0xd8419187b1070e 0x223c1ac87ad0682) (w 0x1b54469803111a2 0xff21acc7a31162 0xc6c16783b10832 0x223c3d684890da6)) (q (w 0x1e8c45886d511a6 0x1e8c1ac86ce8f47 0x106420f82ce86b3 0x9cc13586a68f47) (w 0x504342488f84de 0x1eac0178491112f 0x175c2e788768f57 0x1b4c245889691a3))))) (q (q (q (q (w 0x153a3d5c02f0f56 0x89c13648978ad6 0x1eae01587aa91a7 0x236624287ed0d09) (w 0x113246dc179050d 0x14442de48dd8662 0x23860dd86ba91bf 0x2122471c50b0db1)) (q (w 0x108432986df111e 0x1b7420084050846 0x100c1ac85cf076e 0x223e3f683629093) (w 0x21263d588491141 0x1214367888f0d09 0x1eac42486d50906 0x1b3c3d5888e9093))) (q (q (w 0x1b4c24586850912 0xf3c16748499092 0x1ecc24888aa911f 0x1eac45f48a18d0a) (w 0x230e23388c29157 0x1244472c0fd0d09 0x22ae36988ab0d9e 0x15ac473c5dd0dbd)) (q (w 0x2284254813a91d3 0x1b4c2338469059e 0x1b4c455844f1156 0x22e434248a18f56) (w 0x228424486cf0916 0xa7c35d48a18f56 0x88c0bc82209157 0x21241ab88ca8443)))) (q (q (q (w 0x1b4a111c6cf1142 0x113c111848901fa 0x1eac11184890da6 0xdec1d888a68447) (w 0x124436986cf0f62 0x88c34287b30916 0xd5c09f42239142 0x122424586cf0d0a)) (q (w 0x129c16784670da6 0x228417a8223066a 0x23640a042239092 0x1b4c242868501fa) (w 0x88c36a848308fe 0x22c403287e68447 0x120c36784850d0a 0x3f422882230daa))) (q (q (w 0x1b5424286851162 0xff422288c68f57 0x119c167834105ba 0x1eac3d9c4690f46) (w 0x1aec11382a28fcf 0x173c42e85c91093 0x228625a86d890bb 0x12cc26f850f0dae)) (q (w 0x177436f856b10ba 0x22c636e83590052 0x154a45cc4a90279 0x22c445c48c78452) (w 0x1eac1fd8445076e 0x1a1407e80b10d4e 0x88c3f386cf0922 0xc94450885c9163)))))) (q (q (q (q (q (w 0x1b7447484510062 0xac45c485d81fa 0xb8436b885d115a 0x1a9c07e88b107fa) (w 0x1b3c24886850162 0x11a416787a30fce 0x1f9e3d5822308ce 0x2176224802f0899)) (q (w 0x1132450c7e7076e 0xbc22448b18fce 0xd72458c7e71162 0x1a1424886cf0f62) (w 0x232e01780fd004e 0x212246cc4af0279 0x13425a85c90ba6 0x1b7c34d86d70ad6))) (q (q (w 0x18e42ee820709be 0x2c4353813d02ce 0x1b6426184910d0a 0xc401583250d9e) (w 0x173c465844f0642 0x1b743f387ab06b2 0xec411183fb1142 0x21f434d45c99162)) (q (w 0xb8c13982070dae 0xd7c1b086df0062 0xd642eb85cf0bba 0x11fc36a86cf0132) (w 0x2c435384890fda 0x122c34280ad0ca6 0x61446845d38446 0x17242e986d28f57)))) (q (q (q (w 0xd8c01788d88ba7 0x174c24586850fda 0x11fc36a84890d9e 0x1b523f3c5c90da6) (w 0x21f623f88498bba 0x584049859507bd 0x89409e817b094e 0x81410381c1005a)) (q (w 0x9cc27187ab0d36 0xd642e7887d0dbe 0x1a143f682230132 0xe243d886530916) (w 0x122436783870db6 0x81a049c47f0daa 0x24c36b4359839e 0x10643f383fb05c6))) (q (q (w 0x2b435385d30f62 0x1b3c36a86850162 0x1b4c244847f0916 0x1142049c2230b92) (w 0x24c3d64223864a 0x129e1c087ae8127 0x6522e4c06906c5 0x1d1c13645d3834a)) (q (w 0xc43586108f57 0x9442bd4611858e 0x1ebe02b813c8f5b 0xa8a3d8c23504d9) (w 0x17bc0bb47e7846a 0x15c0b3813c8bdf 0x21f617b82e490d7 0x11de23b82cd08f1))))) (q (q (q (q (w 0xd8a23cc379093d 0xedc1ff48a1805e 0x232e1ec855e9163 0xd6a468c3b5089a) (w 0x233c20148d9863e 0x1a640248634919f 0xcd419d807a8d33 0x237646e845091d3)) (q (w 0x1302475c2350acd 0x15f42ec48ed89ae 0x23c6186861091df 0x23ce17f82f509b9) (w 0x155247ac3390a49 0xf7a47bc4ff051a 0x13e247cc3fb07f2 0x13e62d585290a26))) (q (q (w 0x4aa47dc2fb0039 0x110247ec0ed057e 0xe9430848ff81da 0x10ac16743a58756) (w 0x394220442b885e 0x13fa480c5b7061e 0x94414e4903861e 0x12c0964905848e)) (q (w 0xafc071812a920f 0x18bc0a3864a9213 0x243617184029217 0x243e2d684590881) (w 0x22fa44ac895040d 0x183c30e48bf805e 0x187600183110bda 0x1582488c57f0bb1)))) (q (q (q (w 0x3cc09e4913846a 0x245e04f83f0922b 0xd3a48cc09907e1 0x4ba48dc04b06da) (w 0x2a41f8491d8096 0x248622d849a923f 0x248e16180a90255 0x1f9a492c0350065)) (q (w 0x13a426d492783a2 0xda424f4929831e 0x24b620b849a9257 0x127a497c4590935) (w 0x114c24d493186da 0x24d60d181949267 0x16f249bc2d507e1 0x119424d493988b2))) (q (q (w 0x185630a82c69277 0x132249ec5af0bb1 0xb0c44844c989c6 0x24fe03281409123) (w 0x4ba4a0c06506c5 0xd9424e4943808a 0x251e22c8498928b 0x2da4a4c5ad0bb1)) (q (w 0xac09e494b82ca 0xaac073828e929b 0x25462308440929f 0x16f24a9c2e707f9) (w 0xba41ad49558ad2 0x25660ca826692af 0x256e133817b0329 0x10fa4aec36b0931)))))))) (q (q (q (q (q (q (q (w 0xb9c200495f81da 0x258e24585d892c3 0x9aa4b2c0b112c1 0xb422749678356) (w 0x63c26d49698a1e 0x15824b6c4ed12d7 0x13624b7c5750462 0x1d3426f497185ca)) (q (w 0x1ccc287474d89b2 0x38421f49738646 0x25de23f894892eb 0xa4a2cfc59f04d1) (w 0x6a4278497981da 0x15d4118856292f7 0x100c057843692fb 0x184c163497f87fa))) (q (q (w 0x184e2d68962858f 0x157c2b382470af5 0x26060e8850a92c7 0x12724c1c04b069d) (w 0x101424d498588b2 0x26260808450930f 0x110247fc5bb11fd 0xf7a4c5c5bb01ce)) (q (w 0x10644a943df811e 0x263e0188504931b 0x3ec09d49918a0e 0x265620b84989327) (w 0xff24cbc4670e95 0x12f44c7499985c6 0x9c09f498f9012 0xb441a8499b8276)))) (q (q (q (w 0x267e1ec87ac933b 0x23f23cbc4850f2d 0x18c1ac49a18916 0x243e23f890e86b3) (w 0x1db2425c5af1095 0xaec12e47e58fca 0x269624083f09347 0x241a4d3c5ad0879)) (q (w 0x11fc49749078922 0x26ae242812a9353 0x247a4d6c47f087d 0x103448b491f8b1e) (w 0x26be2c785d8922f 0xa2f5c5eb0005 0x179c00145ed8bda 0xe2f480028bcf))) (q (q (w 0x5da2f4c5f902ed 0x17f40bb45f98bf6 0x5de2ff81768bf7 0x185a2fec62b0c41) (w 0x18b42f345ff8c56 0x17e631685f88bcf 0x17ea001c6290005 0x187c2fb45fb8c52)) (q (w 0x17ae30f85ea8bef 0x17b2163c61f058d 0x123c49145ed8c1e 0x185e15e884a8c1f) (w 0x1a8a30fc48b11fd 0x53c4834621805a 0x18ae247891e8c53 0x1762316c58f122d))))) (q (q (q (q (w 0x9843cc46a38a62 0x23fe2db85d89097 0x10fa48bc30f0879 0x247e2e087398e72) (w 0x110a145c28b09f9 0x17ac3064923861e 0x26c604f83ee8c1b 0x159a465c3cf1195)) (q (w 0x13e24d9c56107a2 0x14cc47f44f9861e 0x26d629985d891ff 0x29c4dbc0a30bd9) (w 0x4f24ddc12f1373 0x118448049bd81f6 0x260e1b78982937f 0x270608e824f0129))) (q (q (w 0x12cc27c49c38232 0x271e11a87e8938b 0x17624e4c3a30ac5 0x2a409749cb8b06) (w 0x273e25a854e939b 0x269a4e8c4b30a9d 0x13dc2de49d3861e 0x10fa27bc43d0a9e)) (q (w 0xba41b049d581ce 0x2741f749d78056 0x77c29349d98822 0x17624eec50f13b7) (w 0xb1c31249df8a5a 0x253422745198a32 0x25361d183ea8c4b 0x23ba4f0c5b10bb1)))) (q (q (q (w 0x8ec13348ef8b52 0x279629485d893c7 0x17624f3c01b01b5 0x5943ce49e98b6a) (w 0x27ae07e813c8f3b 0xd324f6c32106bd 0x21ca4f7c533061e 0x14542f7487388c2)) (q (w 0x27409745178a2e 0x17b430c82da8bdf 0x27c6070860e8c33 0x10fa4f9c3a307fd) (w 0x10f24fac0e508c2 0x58441549f78b66 0x27ee1d1891693f3 0x10f24fec0ad07fd))) (q (q (w 0x15ac2de49ff8746 0x280e1de83fc9403 0x281617084e709b1 0x1542503c1430939) (w 0xb8426c4a098966 0x283625e8a049417 0x258a507c0ad0801 0x12f42824a11897a)) (q (w 0x285617084009427 0x113a50bc0af0801 0x188c25b4a198056 0x146c18c8504896f) (w 0x287607b844e9437 0xb442004a1f864a 0x288e17083fc9443 0x22b2512c56b10b5)))))) (q (q (q (q (q (w 0xc942274a2781ee 0x143a515c1011453 0xc944b44a2d83a2 0x137c17c84da945f) (w 0x28ce1b5849e9463 0x256e2bd824d12b5 0x28d615082430471 0x3d41504a378546)) (q (w 0x280a51dc1d11473 0x99a51ec2cb05c2 0x25c06f4a3f846a 0x290e187834e9483) (w 0xb3a522c4650939 0x276a523c46f08da 0x276e282850f0672 0x1272514c0fd1451))) (q (q (w 0x64c26d4a4986d6 0x9ac120823a9497 0x101424f4a4d84da 0xb842128400949f) (w 0x1004022899c94a3 0xf343a8499d8282 0xeb405183f294a7 0x295628d8504875b)) (q (w 0x295e212841b059d 0x282a52cc4eb09b1 0x10b41674a0b89d6 0xcd43974a5b8862) (w 0x2f4097472f87aa 0x9442bc40bd80de 0x297e00980dc94bb 0x1582530c45312e9)))) (q (q (q (w 0xccc224459f8b3e 0x2644d54a638672 0x299e19a82ce94cb 0x26d2534c235053d) (w 0x8cc2b149b58b56 0xee42af4a6b8aea 0x29be11a895894db 0x1362538c4bd1415)) (q (w 0xea41f54a7385c6 0x1d2e1e6874a94eb 0xc4253bc05b06c5 0x26c2188c7cd0c36) (w 0x16c1af461b881a 0x1a8e2d886a29363 0xb8c3abc7570f51 0x29ee077813c94f3))) (q (q (w 0x113a53ec251053d 0x3c16d4a7f948e 0x280a007c3ef07d6 0x1d2a16dc2cb05ba) (w 0x16a4500474b87aa 0x2a0619188ba9403 0x113a52ac31514a9 0xc843d44a83917e)) (q (w 0x1f2e2b587ca950b 0xd6a543c3a30805 0xfdc2d34a898642 0xb1c31385709517) (w 0x15c619888b6858f 0x10fa313c05b13d9 0x40449349ed93e6 0x2a3e191835e951b))))) (q (q (q (q (w 0x15cc2af4a9180b6 0x1cd254ac3b31527 0xc541ad4735862a 0x21fe1be887e952f) (w 0x269a54cc3831189 0xbc09e4a9b8616 0x268254fc363153b 0xecc43f4aa18152)) (q (w 0x204a551c99914f2 0x2a9e1c18aa585ba 0x223a554c243046d 0xb441f8488f8662) (w 0x2ab61e683bc9557 0x2abe26c83030e99 0x64a52cc2df14b1 0xcdc1674ab18346))) (q (q (w 0x2ad619087309567 0x283a55bc3a907dd 0x11842e04a0f8e82 0x2aee16e83fc9573) (w 0x268a4fbc3a913ed 0xde45224abd8452 0x2b0623285c0957f 0x132a561c0ab027d)) (q (w 0x17442cc4ac58966 0x2b1e02f813e8b33 0x145e2b7856d0a2d 0x149a2b6c4bd0e99) (w 0x126a2b7c57b02fa 0x1aac3e08ac98902 0x2b3602b8a7a9597 0x2b3e28585410405)))) (q (q (q (w 0x142a499c933089d 0x72c1504ad1839e 0x2b560dc81f095a7 0x193a56bc4230801) (w 0x116c24e4ad9815a 0x120c52783fe95b7 0x2b760e682a2949f 0x1ae43e0841715b1)) (q (w 0x12f42874ad98926 0x2b262068ac895bf 0x2b862068481093d 0x1a92571c1d10545) (w 0x16ac2f24ae58b5e 0x2b9e033835e8bcb 0xac4574c2af02fd 0x2bb607585ea95d7))) (q (q (w 0x2bbe2398471059d 0x1cda4f4c58513d1 0x90c1514737862a 0x7ec5584af18542) (w 0x2bce22d89ac9563 0x2bd61eb83cd0abd 0xa8257bc2190405 0x150c1014af9839a)) (q (w 0x2bd625e8af495f7 0xee257ec06706c5 0x65c1034aff879a 0x152c4764b01912a) (w 0xaac2b48ac09607 0x2c1e10c8204960b 0x4f2584c18d09b5 0xd82585c0f102c2))))))) (q (q (q (q (q (q (w 0x6b447d4b0d80d2 0x65a47dc07900fa 0x12f44ee4b0f8352 0x15d42b049dd9426) (w 0x6341004b118466 0x2ade2c38ab69627 0x110230bc0e70c2d 0x122c0964b15861e)) (q (w 0xb7c1674b1781ca 0x2c6e0aa86669633 0x13fa58ec1bb09f5 0x9c2254b1f8966) (w 0xc841ad83630e5e 0x2c8e1c1835a9643 0x2c96167833712e5 0x22fa43dc87b09bd))) (q (q (w 0x90c15c4b27866a 0x502595c1e11653 0xf3c5334b2d81f6 0xbd4533c451089e) (w 0x3f42e488cd165f 0x151c4234b318642 0x157c12382369667 0xb45804b358ace)) (q (w 0x2ce625a84ce966f 0x294e1b08a530801 0xffc59dc2f705cd 0xedc2b34b3d8806) (w 0x157c1238566967f 0x8dc2b34b41876e 0x28da5a1c3b71682 0x43c0214b458396)))) (q (q (q (w 0x2d26031878a968f 0x17225a5c19104d5 0x694018819705c6 0x2d3603482050406) (w 0xd7c17180311601 0x176c1124b4f86c2 0x2a7e0328a9e96a3 0x136426f81a90325)) (q (w 0x2d561e980d896a7 0x137a5abc3390a4d 0xb442674b5985c6 0xd8c597835e96b7) (w 0x2d7617082ce965f 0x9a25afc2e316a5 0x6540bd81a50476 0x14fc2854b61949a))) (q (q (w 0x21b25b2c02d16c7 0x133a0c1c1870306 0xcd41d041878966 0x22ec529890c90db) (w 0xfd43a94a5385c6 0x1340f94b67879a 0x2dae27885a696d3 0x2db60ef81eb0065)) (q (w 0x222a5b7c1e90a4d 0x10142c94b718982 0x2a963c68aa496e7 0x113a5bac321165d) (w 0x2dde4c483bb079e 0xeea4b4c9db12d1 0x6143854b79879e 0xe0e1c182e896f7))))) (q (q (q (q (w 0x234a43bc09f10ed 0xbe417448d38302 0x2dfe17b82e896fb 0x143a5c0c4b50aa1) (w 0x18ca5c1c5070666 0x18ea5c2c04d00a6 0x2e1e5c286870092 0x2e2637289a90dc5)) (q (w 0x4ba3fac7f50d4d 0x26a43694b8b80a6 0x2dee5bd86ae971b 0x2e3e054858f07dd) (w 0x18e25c8c459087d 0x2e4e36a8685029e 0x141a30dc58f0c35 0x163c3784b958a3a))) (q (q (w 0x2dbc1504b978d5a 0x169a5b7cb830a0e 0x1a125ccc2fd05fe 0xa8a5cdc6cf00a6) (w 0x15ac4394b9d81fe 0x2e7e013820290e7 0xa825d0c3a91359 0x2e7c1504ba381f6)) (q (w 0x97c5cf82a2974b 0xf3c1de4ba78402 0x2eae23085e49753 0x2e7a25dc5fd0975) (w 0x1f6c35d45fd8426 0x9e40bf882b0f6e 0x9323edc76d04ea 0x1b74126c5611366)))) (q (q (q (w 0x1f6c0f08ba6975b 0x9e435d81cb02fe 0x1edc415876d04ea 0x2e9e0cb82008fb7) (w 0x1fd40e58063040d 0x1f6c35382bb0d76 0x2ec625a8902975f 0x2e025d9c5df0da9)) (q (w 0x9b25c0c6dd0ad6 0x7041004bb58156 0x1ec45c04bb78426 0x2e0634d82bd0d76) (w 0x2ac2e885cb0fe2 0x1ec42a986dc9773 0x1b4a5ddc5d10b96 0x2eec52683b71722))) (q (q (w 0x102c36889fd0746 0x2ac2eb85cb080a 0x2ee42e8859701c2 0x19b455f86388b2f) (w 0x4fc0a1815d02c6 0x1a6c5db80630db6 0x1b743d886bb057a 0x2ac2eb85970ad6)) (q (w 0x172c0318b808b2f 0x59436a4abf8ba2 0x89c55f8597027e 0x2ac0bf86df176a) (w 0x2ebc13a827d04f2 0x165e36b87db04de 0x1b742c8825f0499 0x9041264abf8ad6)))))) (q (q (q (q (q (w 0x15ac36e8abf050a 0x165c0d284f5097e 0x6940cb4abf8b22 0xb542674b818b2e) (w 0x153a5c8c5d50ba2 0x27f25d7c5d10b96 0x2ebc1d184031676 0x1b5c25a8b910da2)) (q (w 0x16445d683410302 0x2e0412f87db0156 0x13d425f8abf0b2e 0x27f43b286d09677) (w 0x17440b280d30daa 0x652069c7db04de 0x2ebe09f8b9180d2 0x11845c889750281))) (q (q (w 0x574069866d0746 0x172c59d86cf175e 0x6943ed80ab0bae 0x34e55f85971702) (w 0x65245ec0ab1179 0x34c36988bd00c6 0x165c0d287db1702 0x1b7c13e819681a7)) (q (w 0x34e2cb81a501a6 0xaec12082491155 0xa7a2cbc6a7050a 0xaf435d82a303b6) (w 0x97c0c8817f0d36 0x22ae0d2859704ea 0x694120825f0509 0x1a9c15d87e4917b)))) (q (q (q (w 0x3ec15e86ba8fcb 0x1aea4bac1910d36 0x1a9c15d8abf81f6 0xdb424e497592ea) (w 0x50423287f71677 0x32433686390daa 0x50c0ae816302ca 0x34c4ba85d70fca)) (q (w 0x9f445547e58fb6 0x34c3ed89750fca 0x1f963b486ba81a7 0x1fb40a08945117d) (w 0x2cec23285d70d9e 0x19b431c86d508ca 0x5740b181650192 0x3263ed85d70286))) (q (q (w 0x264a3fbca3105c9 0x22ae35d87db0192 0xaf44a2c0630d35 0x22ae3ed88ab1703) (w 0x2ac5c8c0630fe9 0x1aea5d7c7db1156 0x1a9c10382bb0396 0x243a5dac0ab0fea)) (q (w 0x2ed409f4bb7861e 0x1f6c06980c9175e 0x97c07d82a28193 0x2ebe23087ca81a7) (w 0x4ec0b28ac10da9 0xac433682a50b96 0x1b742b580fb0542 0x34c13e86df0f62))))) (q (q (q (q (w 0x32436c81c70fb6 0x1fd413c827502fe 0xaf634d82bd0d76 0x1b42560c4bd09bd) (w 0x1aea5dac6d705aa 0xaec0e188930542 0x9fc14086a702fe 0x12f426d4bb984fa)) (q (w 0x1f6c45581409777 0xaec13a86a69157 0x6ac5dec6bb02fe 0x81c10281cd0386) (w 0x141c2718ac4977f 0x5fc10981e50db6 0x1b642ea85d104ea 0x1b5c0d281810192))) (q (q (w 0x7dc3ed88ab12ea 0xa7435d4ac5857a 0x1a9c14282bb0492 0x69415e81f7158a) (w 0x2ef245ec8bd0dbe 0x19b2562c1cd0386 0x3c418586d312a2 0x79435d850b01fe)) (q (w 0x9fc353817f0576 0x175c2e588bd04fa 0x80c3ed88ab01c2 0x1b645df81a5158a) (w 0xaf403182bd0192 0x2ee42cb427f8fb6 0x2efc35d81a501f6 0x1fd435380630576)))) (q (q (q (w 0x32436c827f0156 0x92414e40c98fb6 0x6ac0d2820084ff 0x165e44c87f0857b) (w 0xee23edc5cb1741 0x224c15048ab879e 0x90413f48bd837e 0x6ac0d281fe84ff)) (q (w 0xdb41bc86ea92a3 0x2e8607d86c2958b 0x1f6a5dcc165027d 0x25d43d547db88b6) (w 0x172c5794bbd8162 0x2bcc25686d495e7 0x12b6369866d0746 0x1744266c8250999))) (q (q (w 0x2bcc36a48258baa 0x12b420082d1104a 0x38433686d30dae 0x9c09f80fd01de) (w 0x64459e83a30302 0x12b6058825f177a 0x2e7c03a84af02e9 0x3245de84ad117e)) (q (w 0x9c09f80ef005a 0x192a256c25f0162 0x1962412c67f082e 0x1f92579c709082e) (w 0x9c01684ad040e 0x24c62eb8930895b 0x12b63f284ad1691 0x1aec5dec2bb0d4d))))))))) (q (q (q (q (q (q (q (q (w 0x26f45e0c4ad177f 0x92414d49bd80c6 0x72c4a882830482 0x2f0406480b10266) (w 0x18c5968063137a 0xe8c49149bd9782 0x26b622c89ac9787 0x2f025e2c1350541)) (q (w 0x34e4de87f501a6 0x5fc15885dd02e9 0x2f1e3fa80c904f6 0x1b7436f84590f95) (w 0x2f2615286d30daa 0x5e45e489f90571 0x1ec402b8bc7050e 0xa5c0a0813b0482))) (q (q (w 0x2c4064826d1782 0xae25e3c9bd0fea 0x27e42ee828702f2 0x1fd4064826d0482) (w 0x5d40888a1893f3 0x15c09d8bc713f2 0x2c413682970282 0x26f43fa8bc10192)) (q (w 0x264c5e080d3178a 0x2f044de87f50162 0x264e07d878a81a7 0x26f43fa8bc101a6) (w 0x27e607f82a081a7 0x5025e2c0291325 0x2f260588bc78052 0x26f43fa8bc501a5)))) (q (q (q (w 0x119433940d39782 0x2f0624d89bd88b2 0x3ec09e80290541 0x2f2e16a86a8978b) (w 0xe925e6c02b1159 0x3c43ef430d861a 0x26161bc8984979f 0x11ea4e4c5691391)) (q (w 0x20fa5e8c2c90596 0x1794387483f937a 0x17943824bd38e1a 0x2f5e25984fa97ab) (w 0xffa3f1c7e30ed9 0xe441674bd98166 0x84c0bf4bdb871a 0x2e7a5efc21717bb))) (q (q (w 0x2f8614e82a303c2 0x425f1c1c31729 0xe7a002c2f3000a 0xe62008c39d0592) (w 0xa410242f3859a 0xe660d581a5057a 0x27521cec4891485 0xea42aa439f8b76)) (q (w 0x290e1c982ce93ab 0x13ca5f2c0f90899 0x16962d281b30606 0x1cf25f3c4590d15) (w 0x8da5f4c30305ee 0x13b426d4beb831e 0x2fbe274854897db 0x9a25f8c4f31495))))) (q (q (q (q (w 0x177c3464bf3849a 0x2fde135823697eb 0x2fe628d84e7059d 0x2d4a2f4c60b0bd1) (w 0xc7c1af460b83da 0xe24030835e97f7 0x2ffe2d7868297fb 0xad615a817d056d)) (q (w 0x196a15bc2ff09e5 0x1c4a600c40b0822 0x30066008665081a 0x1bce37984170cad) (w 0x8ea601c3b90acd 0x80a2adc2470ab6 0x13c617f84f10a8a 0xe6e16582cd0735))) (q (q (w 0x1bce60086f30df9 0x1b82602c45b073d 0x9a2603c655081a 0x254a2adc3ff0ab6) (w 0x802604c3fd05f2 0xbe44bd4c0b8052 0x9ac2ad81910b4e 0x34c2ed80b10802)) (q (w 0x105c20686df0da2 0x156e20286530daa 0x6040c884cd0dad 0x12b4200826b05a2) (w 0x1b7c20886d10162 0x1a142ad85dd0ca6 0x17542e88289080a 0xa243f28bbd057e)))) (q (q (q (w 0x1336031813e895b 0x17f436f897b0b4d 0xf740a0802d0ede 0x5fc03182cb07a6) (w 0x156e20282451062 0x102c36f8b050b4d 0xc1c17d8a0f0da2 0x156c06d801b0592)) (q (w 0x58c0ae86d50cda 0x9a40c58191099a 0x101435380ab04d6 0x12b43f280c90b96) (w 0x2ee215dc2890576 0x1f945df80ab00c6 0x1a1425682890576 0x2bc34442bb857e))) (q (q (w 0x13360338b4e895b 0x8122adc1cf0f25 0x6a4102476f9816 0x151c1014793835e) (w 0x5d22a3c8bf005a 0x2692507c0750e82 0x174459c4b0585aa 0xbec00d4b398baa)) (q (w 0x2ee619b850a969f 0x302e15580e3051d 0x1e0a606c08d01bd 0xb3421a47838a6a) (w 0xf6452e44358592 0x160cf800494bb 0x2ada0cfc48f171d 0x12244804ab7890e)))))) (q (q (q (q (q (w 0x27d624589f49203 0x26fa4a7c5ad129d 0x122c3bb49bf8912 0xeb624783ac8917) (w 0x27323bbc58714e9 0x120c51949cd891e 0x2c762dc8b1c9467 0x2892316c4810c59)) (q (w 0x12444c14a258b62 0x276624789d89307 0x12725c7c4870885 0x123c2f74c0f88fe) (w 0x3046299839c8bdf 0x26ea609c48d07d5 0x16d447b448f891e 0x21ee2c1887a91ef))) (q (q (w 0x1db24ddc47f0935 0x16b44fa4b919722 0x186e240861a93eb 0xeb215fc2bf0915) (w 0x121c3bb43ad8b0e 0xb6e21282da8917 0x29223bbc2c31399 0x14d458e49cd8906)) (q (w 0x240e29989029493 0x23fa241c48313bd 0x14b44c148ff8912 0x27662c089d89307) (w 0x27924efc48714e9 0x161435149e58b56 0x27de24389f68d47 0x15824f0c58713c1)))) (q (q (q (w 0x13222bdc9b30af6 0x114c22644c98a56 0x2c76172873c94eb 0x2c3a60ac31f165d) (w 0xdb43374c1789aa 0xad41294c198c62 0xad615587ca84a7 0x1eda60dc1cf0405)) (q (w 0x269436a4c1d8282 0xb5448c8c1c983f 0x1b5c15d85d70ba2 0xb43c586d10322) (w 0x18c5de8203040a 0x30763db82890fca 0xe0e46683830b91 0x30862eb85d107e1))) (q (q (w 0x9a2611c2d51825 0x7040bf4c258486 0x2e043db4c278462 0x1edc01681409703) (w 0x30ae018875c9853 0x30743678c290162 0x8140c882030f6e 0xa243f28bbd1702)) (q (w 0x2c449b86d09703 0x3f43db4c1d8132 0x30b60168b9e9853 0x13ca617c1530cd9) (w 0x2c12618c4db1462 0xaec2cc4b058ba2 0x30ce0318a7a8b33 0xd8c398878b05d1))))) (q (q (q (q (w 0x1e3a61ac031005a 0x1e2a3c7c5d50ba2 0xf3403183bd01fa 0x6440588b3d0802) (w 0x30e62ae84c0986f 0x4ea3a1c2bb0e85 0x286448a4c3b8156 0x9c09d491581e6)) (q (w 0x30f622987ca9433 0x19b419089210da5 0x175c54e814302be 0x1edc367805d0576) (w 0x18e436788cd0ed2 0xde41b587690f6e 0x2f44258492186ca 0x85403c801d060a))) (q (q (w 0x2334367836f0c72 0x3f407780210156 0xd9409e813f005e 0x30843684c3f80c6) (w 0xb443fd878b0132 0xdbc3678b0d117e 0x1b5461f81670c72 0xd945c08bbd0576)) (q (w 0x24863b480631242 0x30fe320836f0dc9 0x1eda5c7c3a9171d 0x8c426149219242) (w 0x141c5c185269883 0x311624f86d49887 0xaec2eb87671091 0x84431c80c90ca6)))) (q (q (q (w 0x2ef413b817f0ed2 0x137a3b3cb810356 0xc3c47147f78fee 0x1d9c36f4c478616) (w 0x3126191875c8ecf 0x175c2ee89470da9 0x251e36989210576 0x1142625cb310d9d)) (q (w 0x2122626c4c30aba 0x31343fb86d7160a 0x99c3c580990da2 0x7dc018802d04d6) (w 0x312c1a082bb03f2 0x2e043b487b7128e 0x24640a04b05977a 0x175c2e8806301fa))) (q (q (w 0xb543db87690576 0x312c582881b0dae 0x18c07e878b0da2 0x1edc3b48bbd128e) (w 0x1c419d8b469233 0x73c019844f03c6 0x3f409e8919064a 0x2e0436f894700c6)) (q (w 0x1c63b387b70ed2 0x142c2018bc30db1 0x89416a81e50da2 0x1b542e481670d9e) (w 0x50c369849f005e 0x50409f80e11852 0x62c0fb878f05a2 0x9ac36b818103f6))))))) (q (q (q (q (q (q (w 0xaec2eb85cb1696 0x14f43b48b81177a 0x78e03887b71242 0x138c13681910dad) (w 0x6ac14385990482 0x2ef40f1826f0192 0x1c42c887691702 0x1b5416889a483c7)) (q (w 0x1b5c43588190ecf 0x13842718225005a 0x98c2cc817d040e 0x174413781ab050e) (w 0x26429e8b810576 0x18c05580710b22 0x78c05886d10ed2 0x30c2143c7b7177a))) (q (q (w 0x20622cccc270986 0x17442cc81af1556 0x14f45c082bb0bae 0x99c05886d10132) (w 0x1c42c88207050e 0x1edc0f1835900c6 0x1b3a143c769177a 0x1b5c61a8599926e)) (q (w 0x175c2e88207050e 0x1da403180990576 0x2ef40f180b10da2 0x159436e42878f6e) (w 0x132c1d1854d0966 0x1d0c271856907de 0x6040c882650dae 0x17542e886d1050e)))) (q (q (q (w 0x1c43b482bb0bae 0x2ef40f180b10132 0x151446640718f6e 0x2aaa0f1c4db0fee) (w 0x1b4415d85d70ba2 0x2062143cbbd0f16 0xaec2e88287113a 0x26413b86df04de)) (q (w 0x84c0bf824104da 0x18c103802d042e 0x1da403886db0322 0x8c41338bbd1702) (w 0xb43c581e30986 0x18c1ac82070062 0x1b6c109821702fe 0x1da45c08bbd0322))) (q (q (w 0xaec61041e380e2 0x2ef43c586d105aa 0x9be44281e30dae 0x1b6c3b483830d9e) (w 0x2ef43c581e300e2 0x17441918598850f 0x1e2c36882bb0bae 0x1b5c0a08099177a)) (q (w 0xe1c60f454d83c6 0x1c436d82bb0ba2 0x207c1658c028acb 0x2ef459c86dd0aca) (w 0x31122b2c6d10ed2 0xb445868365070e 0xc8409e81430aca 0x604132826f0d9e))))) (q (q (q (q (w 0xc436c84bf040e 0xa1c0a080990a9a 0x2ef415d85d70f16 0x1c436d81e30dae) (w 0xbc2e4426f8ed2 0x36a143c26f0ed2 0x9140778175141e 0x34c0588269027e)) (q (w 0xbd41be83830036 0x78c5de838706aa 0x85c109817f0432 0x2e043b480710db6) (w 0x9a2143c28704de 0xa1c45f435581a6 0x277a143c26f0d9e 0x5d21c1c2bb0ba2))) (q (q (w 0x9a4064813f0bbe 0x5fc10c8bbd0462 0x1c436d82170426 0xb9a038cb810ed2) (w 0xefc1de8c370596 0xe0a2a6c769177a 0x2cf4368438385aa 0x1b742a683830acb)) (q (w 0x3bc10386d300e2 0x1b5c3b4802d01fa 0xa1c1a0826f03c6 0x175c2e88287183a) (w 0x78c36b8bbd0576 0x1c63db876900c6 0x9a20f1c3330a49 0x12b4326426f815e)))) (q (q (q (w 0x93611a824c850f 0x28fc2bd818f097d 0x11cc3d142bb846a 0x29bc0d18a3e8707) (w 0x1496117817e895b 0x1c8a2a6c3d10af1 0xbc15045998ad6 0x175c2e883f28e47)) (q (w 0x1d0e1db855e8baf 0x113a3b4c4651399 0xc944c4478f81f2 0x154e43785528f6f) (w 0x1302435cb570a15 0xac429248859036 0xa6a44ec2a30542 0xa8248cc2af045e))) (q (q (w 0x2a1c2aa4921804e 0x100c17b88b6926f 0x9c151494787fe 0x8d4117857893bf) (w 0x246607a8918941f 0x1932543c88b0ebd 0x7942834aab815e 0x8343194b059886)) (q (w 0x28962308a24961b 0x29d259cc19104cd 0x63c2924a758746 0x17025a3c26904d6) (w 0x1a1a4e4c43f1392 0xaf40bf4b8185aa 0x9ec0bf4bbd84fe 0x29f44894bc384ee)))))) (q (q (q (q (q (w 0xb401888ac94fb 0x307622283fc9807 0x4ba60fc02b08a1 0xafa1f4c5d107d2) (w 0x1c41484c218096 0x14e429a87149853 0x30de0718672986b 0x1e0a622c12d057e)) (q (w 0x14d427e478380e2 0xa42625c5b90376 0x16d442642918b72 0x21361c782ce8b73) (w 0x187a61bc0ed186d 0x103455b4c4f861e 0x16c43634c51813e 0x26c32b45b18b6a))) (q (q (w 0x162412c46578152 0x24b43284c538452 0x199a62ac0930d86 0x19aa62bc0e701da) (w 0x2743554c5981ca 0x1902327c6570c9e 0x197a32bc14b029a 0x53c15f492d925a)) (q (w 0x251c2264c5b8092 0x1ca262ec3b711ba 0x1ca2181c2f90606 0x302262fc2f505fa) (w 0x232c39484d10642 0x22b418182cf0ae2 0xc0e1db844d11ba 0x24f2604c49106a5)))) (q (q (q (w 0x2a412d493d80e2 0x241e5c9890698c3 0xa8a147c071051d 0x4040e8850f1872) (w 0x16744894c399312 0x61443b4c63849a 0x141c2a08b0490ef 0xcf619e8526960b)) (q (w 0x20da632c0530dc9 0x11d241bc53b00a6 0x319e08d81170082 0x1a12463c3a9118d) (w 0x1c42ec4c69858a 0x31b639586da98d7 0x31be29d85350dd1 0x2922638c1ab043d))) (q (q (w 0x6b410f4c738a26 0x158a63ac07d00f2 0x17457b4c77846a 0xb5429b835098f3) (w 0x236e0be88da98f7 0x31f60f581e500f9 0xafa63fc4530239 0x15c09f4c81808a)) (q (w 0x3216192850e9907 0x321e0e68b051749 0x2e92644c05d14f5 0x141c6218b0503d2) (w 0x7444824c8b839a 0x323648982350af6 0x2f82647c1910edd 0x5845e24be18396))))) (q (q (q (q (w 0x2416482857a9923 0x324e0c881cf0fb1 0x4f264ac04506c1 0x222c60d4c9780ba) (w 0x326e294893c9933 0x80a3dec0590f79 0x327e0e78c9d80ce 0x2642650c4bd0fed)) (q (w 0xc9461c4ca38a4e 0x32961c58a909873 0x329e46d81cb1779 0x113a42cc85917c9) (w 0x6345f64ca988d6 0x146c18a850a97db 0x159c4d983b89957 0x32be155828e995b))) (q (q (w 0x178a658c2ab1755 0x1c460540a5814a 0x121447e4c0b8b5e 0x23f629886f4890b) (w 0xd7a2dcc0710b71 0x1762436c73110da 0x12cc5244cb38a72 0x32d618a835e9493)) (q (w 0x292074c0e90bc5 0x14c0fa40a58142 0x17ae02785ea996f 0x16e265cc64f0d11) (w 0xb45974cbb854a 0x142a65ec50f1116 0x290a65fc1d903ca 0xfc03e4a43871e)))) (q (q (q (w 0x27a603889e8807f 0x25aa660c57d0df5 0x1014519496b8366 0x90c12482669987) (w 0x331e0c589e2998b 0x32fa664c08d0565 0x20e438a4ccb8056 0x16b438147758eea)) (q (w 0xdb440548398b56 0x202e24d840b0dde 0x1c9a383c5a90e0d 0x8b2666c5810b0e) (w 0x1164384460d8c1a 0x33464d48708999f 0x2ada669c1cb1471 0x3d444e4cd58132))) (q (q (w 0x250e4a1820499af 0x18324e4c5ad1391 0x19c44a460d8112 0x1c1e2d6870699b3) (w 0x336e2d585a90e3d 0xae266ec9cd0e39 0x10244954cdf845e 0x1a6c5cd812e9257)) (q (w 0x14ec3724ce18d0a 0x3396022877699c7 0x202c24d840b0c91 0x14cc29486ea9017) (w 0x19fc60c878499cf 0x191a3c2c80b08ca 0x202e562863b06d6 0x2b1629d85390dcd)))))))) (q (q (q (q (q (q (q (w 0x2ca260cc4ed09b9 0x283a674c2a103d2 0x1ddc3574ceb87b2 0x163c2c586b099db) (w 0x11641b686e299df 0x80a678c49b093e 0x33d60df8cf38422 0x1932451c8a30ca5)) (q (w 0x33de1f0864f013e 0x33e610a818b0409 0x1a1467dc60f0d4d 0xf8e1f1843e99fb) (w 0x1842446c5391119 0xebc1e18329009e 0xbbc21f8441162e 0x39422d849d0936))) (q (q (w 0x1c7c33c83c38b66 0x126c1f1812a99ff 0x4ac21d83ee87c7 0x16dc386443b8936) (w 0x14ec29786ea9a03 0x3416192850a9a07 0x341e367804d0c71 0x303a684c8ff0d21)) (q (w 0x116431f4c0f88b2 0x2c5e58b866c9a17 0x343633d80e50e09 0xf8a687c5830c25) (w 0x1a121f1c0ed0b76 0x278a688c6d31542 0x12415f49e3831e 0x345615f86d29a27)))) (q (q (q (w 0x345e37880a90d59 0xfa68cc18f147d 0xca4220403f8436 0x227210dc457093a) (w 0xf0c3384329838a 0x346e0e282a08ce3 0x19c637d86710de1 0x5fa68ec40b1351)) (q (w 0x12f43504d1f848e 0x3b43524d218d3e 0x349602081189a47 0x332608e8cc90231) (w 0x462693c02f067d 0x34ae2368d29811e 0x9ba52fc27914bd 0x1e2696c2750462))) (q (q (w 0x149c2854d2f806a 0xd946084d319086 0x349e693811c9a67 0x1bf66668cc10df9) (w 0x1c12660cc6f0bb1 0x144c3754ccd8b5a 0x16343554d358dd2 0x1c62355ccef0dea)) (q (w 0x1bd641d86f50b0e 0x20ee34b857f0d1d 0x34de216808f01b1 0x34e622b84550c29) (w 0x1c0a0cac1a70329 0x79c08c4d3b88b2 0x1fd42ec4d3d8566 0x350640085d89a7f))))) (q (q (q (q (w 0x17626a1cab70da5 0x14e44884d458fca 0x35260a4866c9a8f 0x27524bcc1bb12f1) (w 0x40415149d5896a 0x2adc092843e9a97 0x16d435d41258752 0x353e0ec817e9a9b)) (q (w 0x1ac26a8c5890d01 0x18aa6a9c5890b0a 0x17626aac40b05aa 0x53c3184d578efa) (w 0x64c6184d598292 0x2c3658686929ab7 0x1c8433f86170e11 0x16bc36346178d9a))) (q (q (w 0x10ce1e684329abb 0x6da6afc5ab0d21 0x2c6c31940c7818e 0x14c3414b1b9ab2) (w 0x161438a4d598d7a 0x358e2da86949ac3 0x24223d2c5af0f49 0x16a43654d658292)) (q (w 0x160c3664d678b5e 0x16b431f4d698d4a 0x35b62d687009ad7 0x194a6b7c1470ce9) (w 0x27421d4d71829a 0x14c2f7443b881a 0x195420b86ee9ae7 0x2c562db8b149aeb)))) (q (q (q (w 0x18ba6bbc4170d99 0x35d41b68649082e 0x284a6bcc49b093a 0x19426bdcadf03be) (w 0x11943374d779aee 0x35fe22c8d789afb 0x53e0a781570c99 0x53c319814d0c5d)) (q (w 0x1c242c086f0829f 0x1be42c087248de3 0x360e69a85c29b03 0x1b626c2c9cd0db5) (w 0x361e185830f1af6 0x45c08e83db0129 0x362e49384be9b13 0x32326aec5ab1ab9))) (q (q (w 0x15744ed4c8d897a 0x142a6c6c44f08a2 0x11644e64d8f908a 0x35dc2428af29b23) (w 0x342c5798cf09b27 0xca579cd791afe 0x35944124cf18662 0x2abc20048259aee)) (q (w 0x35de19a84749acb 0x35e6362857f0d99 0x12431f80ed0c6d 0x1c6231fc12f0256) (w 0x1c9a6bfc57d0afe 0x3dc2254d958b0a 0x366603a833e9b2f 0x366e3668c0b0cfd)))))) (q (q (q (q (q (w 0xd826b2c2e31ac9 0xc8c53b4d9d80b6 0xadc5428a3c9b3f 0xb8c5398aaf0e9a) (w 0x278e0bd89e2856f 0x2a166bf8d950e35 0x16143764d7f8bb2 0xb8c2004d958dce)) (q (w 0x1c7e6b0871e9b43 0x17626b0c1bb1851 0x36965428da3986a 0x21f26d3c2e30ea5) (w 0xf4c4184da987f2 0x2bc13783ff01b2 0x7cc26383509063 0x131e10685390bb2))) (q (q (w 0x242648489a10ce5 0x36ae0c781af09b5 0x336c5158b790f6d 0x10344984dad8e0e) (w 0x198420686f89263 0x1f1607787c49b5f 0x2a3a6d8c0ef0275 0x15c4f54db380ca)) (q (w 0x148419b8c7c93d7 0x15c54e45218a46 0x19ac5d786c0953b 0x15c058813e975f) (w 0x36d60328a5298fb 0x317262acc550d99 0x2c44cd4db781fa 0x1f4180801c9b73)))) (q (q (q (w 0xe8c1cf430180ee 0xcf60f5833c873f 0x31b21aac0b106a9 0x8443de4c6d83da) (w 0x33de12a8cf68f7b 0x253a149c0710525 0x1c4148494f80e2 0x12362468c7a8523)) (q (w 0x30124f7c48913dd 0x57c5664c0588fe 0x240e2db8902959b 0x29f2630c58f18c1) (w 0x173c1f44a7d845e 0x173e23f898487d3 0x231a4c2c2491849 0x1c462248c78b66))) (q (q (w 0x2236160888c984b 0x7c22dbc5b712f1 0x12445c549798a76 0xaee0bd82ba8923) (w 0x1e12622c48906a5 0x52c05e44818902 0x4962438124817b 0x157a1e1c47f0785)) (q (w 0x19c2a3447f897a 0xb0e1618c60890f 0x2c522a3c07118a5 0x36b46b344898912) (w 0x231e2c788c68f0b 0x16da58ac2c51ae5 0xb1424845b780e2 0x4962d9812498a7))))) (q (q (q (q (w 0x2dda1e1c1490785 0xb2c1794c618056 0x4d609a899285e7 0x19220efc1df02fd) (w 0x1e0a31ec63d0b02 0x202c24c4c7b841a 0x36b6289870c9ae7 0x1a3a27bc5a909ed)) (q (w 0x26843614b819702 0x14e44f44dbb8dfe 0x36fe0a586309b7b 0x1c4c388883f0f95) (w 0x242e485864c8e23 0x36fe48581451b7d 0x1b1a6e0c36f0919 0x1346e04dc38bca))) (q (q (w 0x310e0f48c429b8b 0x371e37b84110cbd 0x1c4a3f7c18b0fdd 0x102c3614cd199a2) (w 0x14dc37546bf8d7e 0x1764396c72d0e2e 0x366e6cd86969b93 0x1b9247ec8fd0ded)) (q (w 0x1a326e5c70b0a6e 0x2c6e58d86411ade 0x1c0a6b7c0671891 0x264a6e6c7010a62) (w 0x2d6c1b14dcf80c6 0x37462bf8c6a96b7 0x331a6e9c5cf0c6d 0x6a415b4cc782f6)))) (q (q (q (w 0x154215bca7316b2 0x288c1674dd58ad6 0x27ce20289f29447 0x30a26ebc09918a5) (w 0x1a2c15581bb18ae 0x357434186670d22 0x376646589628557 0x6226edc3b710ba)) (q (w 0x17e411586030002 0x7d40eb823f033a 0x6ec3c185b70522 0x62610487828003) (w 0xcfa0cec5330dcd 0x544319403d807a 0x75e6df890b0cce 0x8ae364852b0d89))) (q (q (w 0x1b3211fcd630d05 0x89c44d45f98d7e 0x155446984ce8c07 0xffc20083a305a2) (w 0x1afe0268978899f 0x6fc0bf47838c82 0x234e0c5876e9137 0x2a3a485c0210241)) (q (w 0x133a6b1c3231b1e 0x234c0bf4d8f896a 0x80c5cf8bcc9b7f 0x16460d4ddd9806) (w 0x377e1b5848c9837 0x18e26f0cd710d09 0x2e6c0fa4de382ae 0x379e158829a9bcb))))))) (q (q (q (q (q (q (w 0x37a625f8a7d0af5 0x1ec26f5c235124e 0x2f023a3c2350e8e 0x7944224bc181ea) (w 0x19c101850b06be 0x363a6f6c1cf0646 0x3d43364d8f815e 0x37be34281491bd6)) (q (w 0x31226f8c0f51bd5 0x3dc53f4df380b6 0x37de24985e09beb 0x19b26fcc0570281) (w 0x9941034dfb8fb6 0x194c064826e9bfb 0x37fe20584170da2 0x192c32c83c30cc5))) (q (q (w 0xf0c38c464b8c9a 0xf0e34786770e02 0x194a331c6710d11 0x30ec3d786719bc6) (w 0xffc3684e018286 0x194a701c4050816 0x4fc33680ab02a6 0x3816013814301de)) (q (w 0xa4a6a4cd490d09 0x20943264e07844e 0x1932412c099015e 0x364e04c80af1b26) (w 0xa1a642c1cf1909 0x45a143c0990256 0x3d46a44e0982d2 0x1b4c49186ce9c17)))) (q (q (q (w 0x21c406a49238db2 0x32fc112487181b2 0xddc02a4e0d912a 0xc30a85f31256) (w 0x15600380a30bda 0x112a2f9c01500f1 0x91408f444b87f6 0x101453289ec848b)) (q (w 0x27cc21f492b8936 0x16bc36649f38936 0x19466a81409c1f 0x1b3c5da8c129c23) (w 0x102c36883a91c22 0x304e36e86d30da2 0x30ea708c3dd023d 0x1dcc6094e1382ba))) (q (q (w 0x2f9c24d4c139bd6 0x1a2660986890816 0xef416583cd12c1 0x1943a38961967a) (w 0x1d1e3c58b490162 0xffc11383a30aa5 0x105c32680af0f56 0x1a5441d849b080a)) (q (w 0x105c55584ce8aa7 0x20b4298849b080a 0x3262267c6950d22 0x72c26785070a82) (w 0x1a3c41d8df70aa6 0x1d1c34244cf8982 0x2e5466f45538d12 0x1a260e882a30542))))) (q (q (q (q (w 0x1b4433680e50fb5 0xb4c69c47478dba 0x28c245849b0bda 0x1b442058ab7014e) (w 0x18423edc6d70dba 0x122c05380a305a6 0x37ac3ed42d3956e 0x19f23edc6d30aa6)) (q (w 0x105c072864b1b1e 0x26f424d892b080a 0x1a6c61a83c319fe 0xf0e54281231056) (w 0x2bdc109837d0085 0x19c41a835f0066 0x72c185830f0d9e 0x1b6422d80e50882))) (q (q (w 0x10e26086890cda 0x192e36b85310db1 0x37dc34480430785 0x10e26087db0aa6) (w 0x1a6a33ec0310e65 0x154c091882b1b4a 0x24bc42f8dfe8d13 0x1b7436c84b50ad6)) (q (w 0x16457b47338dae 0x80c0c58bdc905b 0x2640978045040e 0x20d466c8bdc90bf) (w 0x10041de82cb05ce 0x26a4202885f07fe 0x1f6c2a98df70e66 0x1a240e58919150a)))) (q (q (q (w 0x20ac6bf40438086 0x222c0e88b050406 0x154c09180430982 0x2c14101869b158a) (w 0x744445850f0646 0x1b4c6f584c10086 0xa8c0e68de88087 0x24443804553846a)) (q (w 0x1cce03886ba8d13 0xe923edc0b11b25 0xfc41f782d905da 0x1b5a16ccab70e32) (w 0x1a6c6bf83a58a72 0x1a5238cc0430e66 0xafa34ac6910d46 0xb4c365805580aa))) (q (q (w 0x1a5424d845708aa 0x15436242d383da 0x2643f882d30d1e 0x127c22a845705b2) (w 0x1b4420581ed0936 0x2a1439985d880ab 0x9d40bf42d38086 0x6c10980db05b3)) (q (w 0x279a06dc82d0406 0x19f40bf838b04ea 0xf4c0c580db0382 0x2a947018a4d077a) (w 0x1ba405780db80ce 0x101429885370cbe 0x36c3734695882e 0x1c5432e8533015e)))))) (q (q (q (q (q (w 0xb4c4d484050d2a 0x1ccc542849300aa 0x1566fb87190086 0x36e368840b125d) (w 0x19c1af8afb0a11 0x194a169c1cf0646 0x2584057892f082e 0x1c6402a80db05a6)) (q (w 0x351202acdf70982 0x1426021869b186a 0x1a5634287ed0f15 0x1424365c57f0dad) (w 0x1c6603889768a13 0x217e32e85310cbd 0x1a3c4f3c0ed13d9 0x279c34849ed8a62))) (q (q (w 0x1c6442f80af13da 0x10145a4849308b2 0x347436889a9082e 0x10c28486cb0d76) (w 0x10c3f289768a13 0x217e032878a8e33 0x1b2c34d83a50e31 0x2b9c2a1850a874b)) (q (w 0x150e0e78323193e 0x18dc35e84591675 0x1c662a181cf105a 0x3262469c21711a5) (w 0x24aa4f3c1cf160a 0x34b432680ed08b2 0x102c20b86d11692 0x5fc38c8071125e)))) (q (q (q (w 0x14241d288d30f2a 0x1560218df700aa 0x1b040388d470e01 0x1b040388688874b) (w 0x14dc16986e28a13 0x130438085091b9a 0xb4e6fb83a50d36 0xe9610b818b0401)) (q (w 0x14262bf80711965 0x193638086c10d36 0x1b8a284c5090d81 0x37446e685371ade) (w 0x1b0438085090d36 0x14dc2a186e28a13 0x19342ec87011b9a 0x1c04360857f00e2))) (q (q (w 0x10e6fb804300aa 0x10c3838deb0f49 0x1560188b768087 0x114c42c468993f2) (w 0x12d449d849b0cda 0x1b7436b8a850db2 0x1e561928b768e33 0x15ac0218c390e31)) (q (w 0x273c36c47198dba 0xffc1d18c390dae 0x105c3688653015e 0x15ac38c84050816) (w 0x1c6654280430dba 0x5fa02ac0550541 0xbec1734859917a 0x273e4f486ba925f))))) (q (q (q (q (w 0x27b635d8dbd0db9 0x141422785111105 0x192c29b86cf063e 0x1b742b586d7139e) (w 0x1c6638c80430982 0xc84441cbb50d9d 0x102c368877307d6 0x113c1d183b70da2)) (q (w 0x273e0218719089a 0x209425f846d12c5 0xedc1ff82230162 0x101420584170da2) (w 0x10c38c8deb0936 0x1c5238cc9cf08a6 0x102c499419d833a 0x336c5158d66904b))) (q (q (w 0x359c3db8cda9267 0x28b24e7c0430e32 0x359c49989cf088a 0x1304021871919b6) (w 0x1c646f58d5c9267 0x10c11187199266 0x273e43f835a8447 0xedc36883251049)) (q (w 0x1c6449980430446 0x198c14383fe8087 0x126c202840b082e 0x3d441589bd0d36) (w 0x1b4a111c0e101f6 0x26f41df84cf0786 0x10c07d80f50446 0x1f6c368422399b6)))) (q (q (q (w 0xa1e20584171c06 0x1f9434d8cdb1b45 0x1b4a111ca850446 0x10a1e1c6850e8e) (w 0xf0c41146639782 0xf0e20588fd0df6 0xf0c1ff80af0ca5 0x2a1402180fb01ea)) (q (w 0xf0e3318417080a 0x133c6ff892b0da5 0x234c2fe89bd0a4a 0xefc01680fb01ea) (w 0x10c07086630786 0xf0e6fb822319b6 0xf0c66d89a905a5 0x121c3ed896085a7))) (q (q (w 0xb4c20584170da2 0xf0c6fb82230086 0xb4e232866c8447 0x35fa1e1c0f70936) (w 0x404325873319b6 0x26b2111c0430446 0x221c02144cf8752 0x1ba2111c2230982)) (q (w 0x6760ce85310a6e 0x17f601780270eb9 0x8d4489802d1209 0x198e25f82230086) (w 0x198c3b880db0a11 0x17644d48dcc81b7 0x11644f945098ee2 0x142420b87db0da6)))))))))) (q (q (q (q (q (q (w 0x1dc402180e10e66 0x36e33186cb01b6 0x10c368840b0785 0x12fc06d8ddb01b6) (w 0x9fc53740db8446 0x1fa442182b902f6 0x8d4017802d01ea 0x1e944d4864c8787)) (q (w 0x10c1e186d10816 0x1eaa284c22301b6 0x221c14387db0aba 0x1e9432689a9082e) (w 0x88c06d85090786 0xb456742878086 0xa1c1e1c02f004e 0xa1e06d8df70086))) (q (q (w 0x35f42248bb51299 0x1b44205849b08a6 0x2fea284c7731892 0xb2c1ea89530a7e) (w 0x14241db844908fa 0xb407b850b0a36 0x10c249802f004e 0xa1c11180db1bee)) (q (w 0x36e700882a8087 0x1b7436984590249 0x4944bb868a824b 0x1b4a092c6d10816) (w 0x1a6c36b853912ee 0x88e542804301b6 0xa1e1118e050085 0x1b5c29c8a850249)))) (q (q (q (w 0x22fa092c82b0d36 0x124c5c989610716 0xa1c0928de1015e 0x4960218df70446) (w 0x14e42bf87a50bb1 0x1a6c6f786d70447 0x49402180db1c02 0x382c111869a81b7)) (q (w 0x36c702882b0dae 0x381470040db8086 0x2f941528c3c824b 0x29fa111c3bb00aa) (w 0x109c3a082878636 0x297c194817e8a13 0x2bc3d5822f0a12 0xd469586dd0446))) (q (q (w 0x50c6f084931726 0x2a22111c1251a92 0xca616888830716 0x88c34d89ed0dad) (w 0x258a111c04301b6 0x14262288325097e 0x102c368832907d5 0x14241d183b70da2)) (q (w 0x37840a180351a56 0x15fc6a484931726 0x4946fb82230dae 0x352407b804301b6) (w 0x36e02180db024a 0x1b4c36c8bb10d9d 0x232c23a42238dba 0x6741118cc90653))))) (q (q (q (q (w 0x12fc3b8838f0716 0x6e40e081cb00fa 0x20b401a80591836 0x1b5c6a48de10286) (w 0x38042498b930432 0x88e6fb80db0086 0x142633681550c71 0x38145c982191859)) (q (w 0x36c02184930446 0x5442642239bee 0x1644278d2b00fa 0x193610c882d006a) (w 0x378406d81431bee 0x4946a484931726 0x352407b80430446 0x10e0218223024a))) (q (q (w 0x2f244fc40db8dbe 0xe2c31341258d12 0x189e07e893e8447 0x30ea331c1cb0545) (w 0xecc453468981fa 0x2dda37dc37b094e 0x6ec14847198202 0x1d1e07e87dc8523)) (q (w 0xae23edc3211505 0x3ec3f5482583d2 0x129a3f5c993046a 0x25ac4f1484d8762) (w 0x23f625a8b5a914f 0x32e2482c3210e31 0x264486492b99ee 0x258c44789da9267)))) (q (q (q (w 0x13463d494d9196 0x278e05b81409327 0x1e724f6cb5d0e51 0x2c023cec0ad1432) (w 0xbd41fe49f38396 0x28660b389ea93f3 0x29be4a984bd1669 0x142a541c3250e9d)) (q (w 0x92c04b4a89867a 0x1aca552c0d701ba 0x24c2ec4aab8b06 0x2b9e45186a6959f) (w 0x1c7257bc331064d 0x1c0a57dcce70a5a 0x6ec4bc4b4997aa 0x24c21f8b4896bb))) (q (q (w 0x1b4c65886d89693 0x24225bbc6db0cda 0x32c434949098126 0x2ec634586910cce) (w 0x2ed63458d090d0d 0xe8c4afc09312bd 0x2f262c686d69783 0x24c48b4bd58d4e)) (q (w 0xbce1798d769827 0x126a63dc0931a81 0x18ec32a8d7502ae 0x23fa31dc0930dca) (w 0x24c50346558b1a 0x1abc4e58712940f 0x196c32b868c9397 0x514342414f829e)))))) (q (q (q (q (w 0x262a0a2c66d0ca6 0x24c49e46578126 0x262e0568db0927b 0x24c24d4c998286) (w 0x1aa42c189e4993f 0x2aac3904cb18dde 0xc3c14584889557 0x9ce139887a8517)) (q (w 0x21ee04980711291 0x12f419c88cb08f5 0x122436c4cb3931e 0x332604d89a09973) (w 0x337e16482cb08e9 0x2cea67bc15d1315 0x20044bb4cff8126 0x262c23b4d098daa))) (q (q (w 0x30ea4c5c47702ba 0x194c69cc15d01de 0x1c4684849b082e 0x1b4c29986df0daa) (w 0x262c3294d098126 0x23fa4c5c6d502ae 0x262c31c8c7d1002 0x1b4c36c8d090286)) (q (w 0x1c422986cf0bb6 0xb9a4c5c5df08ee 0xf3c23a8339131e 0x337c05883ff0802) (w 0x267405686529a13 0x18e24cac093132a 0x26541b6899d959a 0x1b5c29b843f01c2)))) (q (q (q (w 0xf3c23a8339131e 0x342436f8a6f0746 0x1b4c36786d50bb6 0xa243d284531316) (w 0x24c2ef8cdf08ee 0x1b3c29986d89317 0x1b5459d8638932b 0x2ed2537c0930d9e)) (q (w 0x2cee34786810b1a 0x34263428c4f0db1 0xce41944d458d9e 0x21ea194c98f097a) (w 0x15fc43d498f9076 0x1b3c29b86d69a8f 0x27fe4ff83fe9aeb 0x263a6a2c4531a89))) (w 0xca44a983a312be 0xa243d284531a8a 0x176c2ef898b19be 0x131f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271292218338184206718109773942146336792199182),(1,26642366470),(2,1188999232510689289),(7,6612357715470792692375182931247176),(8,1080987069898670224),(30,8707854109071898132653),(31,72845455256526777952116878),(33,9150620989087667724382),(42,8929210537654179291290),(56,516155),(73,95),(82,213858702843927),(94,1906766880251053822287523365396494),(99,574459795310133834048288792727),(100,12416393279),(105,118209916428351),(109,1117019163706794078),(116,1751932692720738310),(146,73148092607368896418406554),(154,7932942225441545248923),(162,86871888822305),(167,1008893188151312417),(187,222104838832168),(193,3800263492206267260946),(195,8375353294700218466342),(196,797195961876471822),(202,126455515504777),(206,128658297176175),(207,396364601467789343),(235,711654513233231905),(239,130304208887976),(241,130307833028780),(269,36875816589984887401087002),(272,131953275027600),(273,132505849684113),(277,1080990366889271354),(287,1089973375009251358),(290,66497856869826268782346380),(294,9150679559526753444023),(297,73751338014049648795418772),(311,968375087236792473),(313,571996609764109536384212213782),(319,102816753819818),(323,986401031759044762),(325,2474726351099091722590002824585275),(327,549472143847866394),(328,481918149437284378),(329,549471593488007194),(341,70730204065628346663690270),(346,544998783004925981),(347,74962330121229603585056975),(349,74962366987671961165291689),(350,101716571013289),(351,409860003831472142),(353,391843957598109727),(355,36272091640008665385730100),(361,10469777501),(364,833266547921584281),(365,9187568539678377894089),(377,8265136760400322871440),(384,53198934889711963091353740),(385,1094502817254269082),(390,27506272503543844001349638),(392,3911088088881178435656),(404,8966176092743901356250),(414,16108069005),(426,968374537145278527),(428,129204361674911),(449,1013431426757615773),(450,932355637073027214),(460,12416573609),(461,1080981022584717456),(462,4058765631409378418702),(463,7784949388054045876253),(466,1085468127255675049),(470,517961790601289747),(481,132506923163803),(495,73752592536779443454320793),(497,1967626492090249233019706968113183),(500,4390716941745265041422),(533,123709622419609),(537,9150593986187843231944),(538,1008925627905581208),(541,2393564522011632934011561415270425),(549,66499000721093873307435159),(571,123160135155868),(572,4169401061505165950993),(575,1099011915513651410),(576,74961001577306090384318496),(577,4501537040870077489214),(578,3579078210303484485654),(579,132505044115611),(580,481935743771074586),(581,517963990832963654),(582,463918595744325646),(583,15089828499549002653710),(584,2914864812663677116438),(595,123709286916303),(598,73450729886136926427553966),(603,222108463186019),(605,213862662881379),(611,20273019103049240501925114375601004558),(612,544997684231815238),(614,968388282986971311),(615,4501523521274699767834),(626,8338468814851498491950),(632,70428415436174596618125454),(635,292188912363351642918806577234),(636,508965588342366287),(644,85771571437601),(651,4464639049123836264488),(652,33853944816845430664527916),(656,8855504637145870639246),(658,842273747646120104),(673,132506923425967),(675,517946396499173398),(678,134706416476340),(681,74962366969657562588635290),(685,129758144102575),(690,1035943376841785430),(694,74962367014719950362837190),(695,9150688574425945243852),(696,121510599155912),(701,1117026313418735794),(713,1049405241550602328),(714,1103448437078949944),(715,788221204926480526),(716,1090003059340124272),(719,75264598406563314047271062),(722,131957033476281),(728,128655343706227),(731,3948013091778883608607),(732,517946946456313882),(740,932356186829086879),(743,508960090313981969),(745,126456253759655),(747,391858252256108566),(753,26105495558),(754,62129588371516),(755,26373931014),(756,168778524885032),(757,1823983689688825871),(758,27447672838),(759,3210012709596625575950),(761,62871558931738411075223692),(763,3318049),(764,9150593984536695742522),(765,218256548134952),(766,126458200187035),(767,3187015),(768,1013431426891784399),(769,7785332210516859183202),(773,1040455772025569327),(774,4206118886174890352646),(775,391843406298734618),(776,378344154972962822),(777,531485235276660767),(778,224306009833544),(779,74962034874220488720056367),(780,3763487111394866905094),(781,436896998114123801),(782,3911061066183835009030),(783,414381198463688735),(784,133056746512539),(786,990912325283471514),(787,120410416078998),(788,3579024168757156331537),(789,396364600662482975),(790,436896997308817433),(797,74961665885277126497370190),(798,1117010364996706320),(799,4422025850815476087144288507650070),(805,15705358447),(806,596753294081258281509414183057),(807,963870386016215063),(810,3948067152568544378935),(811,414381198463688733),(814,9150621011629736509529),(817,102816284008602),(824,83572548182049),(830,13960339627),(836,986388934446801049),(842,968374535534002206),(844,6715398548333900587023),(846,1053965469784858720),(847,131956831797359),(848,131957100232815),(849,517972787932676158),(853,126458199982199),(863,2914864813214439653393),(869,15436030071),(888,1117012568717582426),(889,1117015867252736089),(890,133056343752823),(893,8966131047950527881366),(894,136355683942519),(899,16242131067),(904,74962330049164858022953020),(908,1089991520709853371),(911,1089999768120123498),(913,111613048217770),(916,1094495120471548102),(917,95667176218673),(918,131956832059503),(919,14832836817),(920,113813011112078),(921,1523775),(922,1058459725644046478),(923,1058459725644292241),(924,463043376393134016744292761661),(925,8264979067335235330075),(926,1094503917638443206),(927,129758144315535),(928,119311441690777),(929,1099011914909573335),(930,8855473062466563088465),(931,120960977592479),(932,4501537040870480265278),(933,1058466323519676623),(934,9150666051479267770566),(935,1094495670428688586),(936,119311240405195),(937,977397681265098894),(938,116562125742280),(939,1040449725382910150),(940,116562259992721),(941,71334740879533037279838348),(942,1035945575932575886),(943,1058448728514674830),(944,1094477526137757846),(945,1094478076094898346),(946,4464643554371925893176),(947,8265037626224818184214),(948,508960089508675613),(949,10603716663),(950,12215107647),(951,11812593830),(952,128657491705979),(953,136354878636151),(954,131957100691567),(955,391843406298734606),(956,136351656632407),(957,136353804632183),(958,136354878374007),(959,120960977592518),(960,1040440377856114857),(961,554640662471487170415975325738),(962,16242098299),(963,8043712770668483002454),(964,1013397337400287374),(965,968374535870169230),(966,118211527385238),(967,990912328102273181),(968,129758144053391),(969,128104850071694),(970,8929282597998741119130),(971,436879402505281550),(972,102266998014131),(973,1044962122311065775),(974,1013428124397068441),(975,968361891486449817),(976,932341340871843994),(977,123709622509772),(978,14631256187),(979,86322065391674),(980,1040449725382910154),(981,1035928531555958934),(982,136355885252797),(983,87971601793169),(984,1094477526070509718),(985,1013431426891833551),(986,1117005969500332110),(987,129207314825403),(988,14362787959),(989,963870386419589150),(990,11745468561),(991,1040432131183337622),(992,9150593984536427307062),(993,1117015867252465760),(994,113810192195741),(995,113812004143263),(996,932341891634380959),(997,66528171753532),(998,213310893555784),(999,1117010367815278650),(1000,1117010365936230430),(1001,1116992773750186014),(1002,1080977170870689822),(1003,16107815023),(1004,113811198918822),(1005,120960977600719),(1006,120960977592474),(1007,96218006151322),(1008,87971601793070),(1009,102816552321087),(1010,12483674175),(1011,1094477526070542490),(1012,12617998514),(1013,1094492919501873311),(1014,10671480910),(1015,8670811988390934077609),(1016,96217939001494),(1017,102816082550934),(1018,12215238719),(1019,1040455773099507878),(1020,1062978718233223343),(1021,932341340804694166),(1022,16644980855),(1023,16643973175),(1024,16644489335),(1025,1117015865104982112),(1026,16241320023),(1027,16242098295),(1028,1094504467595583658),(1029,1080977169931051089),(1030,968388282987126926),(1031,36876480672772091640733722),(1032,14832607381),(1033,13960339654),(1034,10469482555),(1035,1080992564033478686),(1036,1044962120432017583),(1037,1040432130981970062),(1038,1040443126635159694),(1039,7896143326083057901743),(1040,8929260079443331440723),(1041,531487985331060798),(1042,130304812941468),(1043,13825335343),(1044,13825851503),(1045,11678236735),(1046,132502896590993),(1047,8634085096041432768608),(1048,65289927187904618030137497),(1049,8265123215508995563547),(1050,113812004274351),(1051,355810761995763743),(1052,15705260155),(1053,1117019162029252638),(1054,1053965465556877359),(1055,123159933321309),(1056,1058456975791464618),(1057,129206173802669),(1058,131957301846188),(1059,1080987070167130256),(1060,2039904),(1061,102266997989527),(1062,8302021239699354034383),(1063,792727553399988360),(1064,716158662750707862),(1065,968361341596418201),(1066,136351858475181),(1067,995399433578709153),(1068,6899893027718841974926),(1069,549502933797789788),(1070,14765744338),(1071,968387731620356250),(1072,6530642832140206948366),(1073,4501514521223344242730),(1074,113812742193233),(1075,102816753819802),(1076,33249407921889691792883726),(1077,8855495622802609111210),(1078,72543814313632103021019278),(1079,1116979576859156510),(1080,55616786528941771532173456),(1081,544998782937817117),(1082,4501550554418946654258),(1083,299617156619161784526542594073),(1084,1008927826727501980),(1085,64878568759355),(1086,119311374598343),(1087,132505379938511),(1088,33249260347934903093248014),(1089,126458200178759),(1090,8929246549407895470222),(1091,15772434587),(1092,1058466322848465038),(1093,15772434575),(1094,463901001410535438),(1095,121510196502728),(1096,4353683833214512390169),(1097,103915594293390),(1098,96218677321870),(1099,4501550554418946785362),(1100,96218408771726),(1101,842272098110234792),(1102,6899906535768945041562),(1103,120960977551519),(1104,113812742299790),(1105,136349642858551),(1106,5571448169104866164774),(1107,8929264587446643253417),(1108,13893197914),(1109,121510666354899),(1110,1094495120404332698),(1111,87421510402126),(1112,1094495120471548054),(1113,972895730905194646),(1114,1013428127551529110),(1115,121510599164104),(1116,1013431422864801934),(1117,1040449725315760270),(1118,842269349196808334),(1119,13960339611),(1120,968390482010407111),(1121,123709890977992),(1122,968388282987135177),(1123,4280162589091381600311),(1124,995413729243439254),(1125,133605831188693),(1126,936862535503962271),(1127,118211594494102),(1128,1094498968963555482),(1129,132503433502889),(1130,74959009157764261116952598),(1131,1080963428250878096),(1132,1058466322915647686),(1133,136351858401432),(1134,120410617782426),(1135,130300316123228),(1136,102261762416683),(1137,129755929460842),(1138,14698111006),(1139,1843320),(1140,8154384215269987958920),(1141,1094498968359362743),(1142,133056142303399),(1143,544998784213172286),(1144,27506161805062804009533446),(1145,127007620407462),(1146,130307833176236),(1147,2393609092689340831520927024373787),(1148,73752592532275843088703636),(1149,62871485144761566481203340),(1150,4198958958652987617283308887269414),(1151,531483586009358398),(1152,3948017612972643049501),(1153,481939042305957930),(1154,1089991520709894331),(1155,554644895482743252693062729745),(1156,8043483010116975058966),(1157,8117414157133615947924),(1158,1040449725517127830),(1159,53332421459994),(1160,4501550550020094935102),(1161,1099011914909311159),(1162,990912325283471517),(1163,36876185524866912287866959),(1164,842273747780321437),(1165,33249039131134402605867025),(1166,28412671625748202878320657),(1167,463043376393233097035673722962),(1168,103366643761295),(1169,70730204155680543841337370),(1170,7453250304037310570638),(1171,1094503914618151066),(1172,1085494518957400233),(1173,7896026205551489114135),(1174,579401882031292825292264669216),(1175,126457663250569),(1176,29319661214942590274838545),(1177,1040449725517127703),(1178,126455716888743),(1179,532374064255357168497080418354),(1180,549502933462163547),(1181,436900846807285789),(1182,7919747131),(1183,113810125045910),(1184,113813011087519),(1185,435807790457804401714437283862),(1186,10671480878),(1187,995413729243398294),(1188,531485235478224958),(1189,8301998703555919470743),(1190,74962367014719950027464904),(1191,50031738896413),(1192,833262149740863630),(1193,8486475169637500305608),(1194,134698362568796),(1195,8486466158589753508040),(1196,8486331036855090659496),(1197,74962440756647601322213550),(1198,4169401061505434845263),(1199,4501419935184131153951),(1200,8929260079450915717270),(1201,1117026313418997970),(1202,69521204589668203077492895),(1203,824256049930616982),(1204,1080993118353580234),(1205,1040455771153162409),(1206,1121523315976364201),(1207,1121529913046130869),(1208,8560329705974331457736),(1209,129207784571087),(1210,1040423333815083071),(1211,531485235679551550),(1212,2914864813214439653390),(1213,1080992019110232231),(1214,1121529911972389045),(1215,614085967264501865862003212471),(1216,129758144315579),(1217,508950193568473105),(1218,103916131229846),(1219,977334451762331680),(1220,120410617757883),(1221,4929222287587486753331813545140283),(1222,69521536631065378811396296),(1223,40380188979916691483294216558501126203),(1224,15839617250),(1225,4169446089253156413457),(1226,15705161839),(1227,8670983144970466771151),(1228,1040450275608510671),(1229,10738720918),(1230,10671595536),(1231,136355885326525),(1232,409860003831472150),(1233,4353697344013394558998),(1234,4353868498943659786262),(1235,423388948615282762),(1236,53332421574688),(1237,3578947591070816616470),(1238,549492486960726042),(1239,4501501001627026833463),(1240,114363102478481),(1241,133605831123122),(1242,531483586210684990),(1243,1842020078430904326),(1244,224855966605335),(1245,436899747497443360),(1246,119857237205085),(1247,481935193209561117),(1248,544757696257672149703024877708),(1249,66498742218954119836795020),(1250,1022379245001465935),(1251,133603280773303),(1252,73448811005867911578877978),(1253,614085966046611378048147898430),(1254,508960090381475872),(1255,1085484072322023622),(1256,8375371313497647243346),(1257,3948026620722459328591),(1258,302093037140544497380322107442),(1259,8486466158589753516232),(1260,544983389170819097),(1261,1080993118353596618),(1262,8966198612941531087050),(1263,102816283967631),(1264,4243246591742388658238),(1265,7896026206101379940494),(1266,531486885618106430),(1267,15772434607),(1268,517974437200117819),(1269,120407261962385),(1270,73450766923757856256327884),(1271,481935193277063238),(1272,698105774689484831),(1273,1035930730847658126),(1274,50033282244637),(1275,517964540790104138),(1276,972895731106586825),(1277,63775338472162517446254671),(1278,972895731106177177),(1279,534855082268661278025188073546),(1280,66528171884636),(1281,8929206035155875692742),(1282,1085494518957662409),(1283,88517196349520),(1284,8375371313497647243314),(1285,1121523315976626377),(1286,8966203116541158547657),(1287,1103498469489172659),(1288,9150679564477508780242),(1289,1094504467595583690),(1290,1040450275608436886),(1291,972895730301067417),(1292,123709756268689),(1293,1085496717980950733),(1294,120960977551517),(1295,129207382007965),(1296,118761685434439),(1297,8523368657785053659340),(1298,4464630041924447461405),(1299,1094495120404332701),(1300,129207382007967),(1301,129207382007995),(1302,129207784521915),(1303,129207784669403),(1304,127008761258150),(1305,508960090113040416),(1306,8929066404873313271962),(1307,1089973926376063130),(1308,103366643761309),(1309,129205234262173),(1310,8929264583050610270409),(1311,1094477526137757862),(1312,534854176828936409132123234440),(1313,132505379938449),(1314,436900846270414877),(1315,121510733349021),(1316,1022376496222134319),(1317,8560329705972183711912),(1318,1089973376687325334),(1319,64987511112390551941013536),(1320,1121523315238314134),(1321,1040449725315334286),(1322,1085496717980852429),(1323,136903762043084),(1324,1121523315976560841),(1325,136903761952921),(1326,134706416558269),(1327,65288746528717261354746001),(1328,8154159005598382514258),(1329,130306826453197),(1330,5571353593511147724826),(1331,986403230916870298),(1332,1094478076094898330),(1333,1121529911972421813),(1334,9003105606939157643476),(1335,1008919575893082144),(1336,9187573052624927908041),(1337,1044962122311327951),(1338,120406858768467),(1339,113813011087505),(1340,127008023118031),(1341,87971601817742),(1342,8966135536155247419546),(1343,986399382491603098),(1344,1058472920455176334),(1345,1094503916833038551),(1346,136355684073591),(1347,1058470169796796582),(1348,1080993116742566029),(1349,75264635327071961598066839),(1350,1094503916765667511),(1351,129206576603278),(1352,129206576603281),(1353,1121529913046376658),(1354,1121529913046393045),(1355,1058460275534569670),(1356,1085485721589465289),(1357,914282407577477202),(1358,111611168940177),(1359,113812742340767),(1360,3357699267022003896351),(1361,8966203114341128659151),(1362,65289816399338940839149704),(1363,132505581248713),(1364,103916332564659),(1365,1117021362663121002),(1366,133055538471123),(1367,9150666051479267909830),(1368,100067437764751),(1369,130306356682952),(1370,120410416423054),(1371,517963990832963606),(1372,549502932321009693),(1373,972895731106570441),(1374,4353949547791886106646),(1375,10671579194),(1376,1094503917571063974),(1377,824246703410585742),(1378,126457662529583),(1379,932333094467453073),(1380,436899747228549145),(1381,614085967227473207596107087904),(1382,10671595665),(1383,67078129041470),(1384,129758144315567),(1385,103366643802266),(1386,6309281903255759478798),(1387,1013428126947156118),(1388,74960116147105199498666038),(1389,3579091738697773875229),(1390,1058448728716075162),(1391,1094503917571096746),(1392,436896997979717657),(1393,129205167079578),(1394,102266796204086),(1395,136351656902713),(1396,851283145454321821),(1397,103916399558813),(1398,1824007878944710662),(1399,123709890822301),(1400,102816485294234),(1401,614084153543460798323030212640),(1402,1094503917571219669),(1403,1053963823470985419),(1404,1058449279075868826),(1405,1080992567254704207),(1406,113813011087535),(1407,119861331804371),(1408,1035927981598785678),(1409,124807925784691),(1410,129207784317098),(1411,1085463728604979342),(1412,1044962122311000233),(1413,1013412731167154318),(1414,8855148803289835233310),(1415,128108541165735),(1416,1121529913046163637),(1417,1040428282691272873),(1418,3210089279036695240729),(1419,5755794012650479017998),(1420,1040448076048335047),(1421,1008893188419747873),(1422,73450914556265487358607560),(1423,8375371309098996416554),(1424,986407629500309702),(1425,1085481323207401670),(1426,8744815161109802246344),(1427,121509928083611),(1428,103915862720668),(1429,103915862761628),(1430,102815008735374),(1431,986402131404865678),(1432,120410416210079),(1433,1008923428546551952),(1434,1094498968359354550),(1435,1035927981598662798),(1436,1040432681274720431),(1437,579425459663894067557100404766),(1438,1035946125889749142),(1439,1094498968963571890),(1440,1094498968963571893),(1441,8966135553749580988598),(1442,1089973926376104090),(1443,8523238036351483216022),(1444,594281949060759893633241939994),(1445,1040432681274695830),(1446,64987400589598832329089183),(1447,109412682432649),(1448,1121493625538412688),(1449,1040455772025569454),(1450,65289853522526062886723734),(1451,131957301944492),(1452,1040455773166624934),(1453,512568232257444774751155011622),(1454,32341680539510592244146190),(1455,8523413693780991590574),(1456,8929260061856581927062),(1457,1085496716839960746),(1458,1085496716839960731),(1459,977399330801049742),(1460,33248374904215516744040465),(1461,616567892894588971334980010152),(1462,1067464173972308110),(1463,8855495625550381531290),(1464,133056679428239),(1465,1049458018310078580),(1466,120410416038030),(1467,1080992568060379195),(1468,133055739773139),(1469,8486511180284925698087),(1470,128108541427911),(1471,126458401571015),(1472,8486430102296889712670),(1473,129207784546474),(1474,711647911263723535),(1475,927828394320977935),(1476,8265123242996249772064),(1477,28412671625756449282711574),(1478,119853277708320),(1479,4501523517975896342554),(1480,12214984767),(1481,123155906691105),(1482,1085496717980573866),(1483,981902378725728346),(1484,1121530461661241528),(1485,113260301246479),(1486,986391134678106271),(1487,96768768688283),(1488,1008893738108059706),(1489,103366643761311),(1490,846779546095444138),(1491,8486322025807343861928),(1492,133055739805907),(1493,508965587872350237),(1494,1117016964818419826),(1495,65893320060420780015976506),(1496,72544183234975837207355422),(1497,1974368),(1498,70730204155700336661086238),(1499,481938492550144026),(1500,1058460825156141226),(1501,1094503917638443174),(1502,842274846889312426),(1503,12483739711),(1504,7785075488843612250143),(1505,136901614297260),(1506,103366643679391),(1507,94018915745942),(1508,15436013623),(1509,7600878270131204579382),(1510,1094495120403939471),(1511,842269348324434077),(1512,121510666248348),(1513,8855491120845134987324),(1514,15436529783),(1515,8375371309099063795754),(1516,7969961829223346978968),(1517,123709286916241),(1518,1085466478122492072),(1519,132503232192687),(1520,102816284008621),(1521,1085496717980590253),(1522,990912328639144093),(1523,981871586695684126),(1524,1094503917571219657),(1525,8523233530552564129959),(1526,1121523315976298665),(1527,8892393620047616409769),(1528,614090803558139179633424580776),(1529,9150679559526484951190),(1530,132501755133982),(1531,6863017556719449718934),(1532,8892398125847945208020),(1533,1058466322915647630),(1534,1013423729169260689),(1535,102265185591326),(1536,1117015863091470423),(1537,133605361377451),(1538,436899197137412125),(1539,7896134288640320413774),(1540,4058639521273291726862),(1541,32438948716573),(1542,65288783476248604570755208),(1543,53332421509152),(1544,481935193277063182),(1545,4501487489728901693519),(1546,1058466322848104590),(1547,128106460790951),(1548,1121523314097201318),(1549,129204428857489),(1550,8154447287659701821638),(1551,120410617364623),(1552,3357663238223441420305),(1553,4353895520541424107599),(1554,65892212976519090115174414),(1555,8965941876972687024296),(1556,549472143847800858),(1557,1035945575932321934),(1558,11812593819),(1559,85768416796697),(1560,9150666051479267508390),(1561,96218006151325),(1562,128658296397871),(1563,981870484633411611),(1564,129208053096635),(1565,824246703410593945),(1566,121504155983932),(1567,8265069165717538734161),(1568,1053967119656853683),(1569,8855504637700055998634),(1570,4058693567217867997198),(1571,1062942976655351883),(1572,1058472370632253582),(1573,486447588594638895),(1574,8634098664021563957402),(1575,3948017612972643278879),(1576,4243188036150669795353),(1577,355810211233259542),(1578,74961665795205130460020768),(1579,711654509138894875),(1580,6862891406993494630427),(1581,3579078210304491118609),(1582,1094495120403939478),(1583,1094495120404390089),(1584,8929210537654111912079),(1585,1094498966815842487),(1586,8265069139324829949967),(1587,4543799557155107736773363735101585),(1588,10603716655),(1589,549504033107984443),(1590,131951059410991),(1591,128656685785135),(1592,1080965627274182828),(1593,508965588342104111),(1594,594274089419844137426158207116),(1595,1099011913835569335),(1596,1085463728873529489),(1597,1116992771334193214),(1598,968374535937319057),(1599,6936696433977169379421),(1600,644064778452729887),(1601,87971601760401),(1602,129207784661167),(1603,1058470169864003759),(1604,788217906391654545),(1605,1080993118353318063),(1606,9150679564477508575415),(1607,127005875372207),(1608,1013413282802032797),(1609,1058472919918108847),(1610,114363102445583),(1611,788217906391629969),(1612,968361341596409889),(1613,531486885618106427),(1614,113811266068650),(1615,53332488683552),(1616,8966176092743230144678),(1617,1080993118353457324),(1618,132506923425937),(1619,1116995524341653656),(1620,1013430326238879898),(1621,1085496716705767594),(1622,1094498968896454834),(1623,549471593487900698),(1624,614080525880382578170813595710),(1625,8966176092743700005020),(1626,1058460275534569614),(1627,33248374904214966652682271),(1628,1053892896447127578),(1629,851243555451494426),(1630,1058470171944542410),(1631,129206173704365),(1632,70729761055518207089557551),(1633,977343248056573984),(1634,103916131229862),(1635,8929061902373466005673),(1636,3357573164031870754841),(1637,129204495949967),(1638,131956026073200),(1639,1117012562409168989),(1640,9150593986731289804832),(1641,103366643802269),(1642,680106771759169623),(1643,842273747042107549),(1644,113811198918825),(1645,16242262139),(1646,72544182730539139542409248),(1647,123160135155913),(1648,62266099888711475753386006),(1649,1008919573678522415),(1650,644062579161038879),(1651,131955220668523),(1652,8744598962486346219674),(1653,1103503417291497651),(1654,67706560945655459191447566),(1655,126456051982423),(1656,8154384211972057055372),(1657,788225053955334286),(1658,842269349196734606),(1659,118208171581593),(1660,824254950418817166),(1661,819702963084976154),(1662,819741999438757914),(1663,436899746691678225),(1664,1053965466362183771),(1665,131955220668463),(1666,129758144454826),(1667,113259361722383),(1668,8633787845820837126203),(1669,981863890114289680),(1670,8855419025868774957083),(1671,4464607511828662509599),(1672,8043492032711204724768),(1673,3357573159633824243729),(1674,981817156507525134),(1675,8043744286519219970071),(1676,8966158054153451397289),(1677,103366643785882),(1678,544988887333396512),(1679,134702188298408),(1680,1094506666081501295),(1681,6863008500583537827867),(1682,66498483964537087903039633),(1683,584374197137547170308611612812),(1684,66498779112442267255906444),(1685,66196547657538609962229900),(1686,1094492919233421465),(1687,7674566196924947480712),(1688,8855495613456760414378),(1689,941311152100073486),(1690,1080992567254687822),(1691,75263491412736369298186390),(1692,100615985537177),(1693,1053962166686457949),(1694,544750745893543643508466991252),(1695,6715398536243568296030),(1696,9150404782769711071294),(1697,981847946591658006),(1699,544996034964316219),(1700,86871888371745),(1701,120409074057386),(1702,12483256435),(1703,98967926169768),(1704,819742001586921502),(1705,126456051982451),(1706,36573806509518714615291935),(1707,74961887138103124998996030),(1708,7600896314764337471503),(1709,74962256293718160368320680),(1710,15704998011),(1711,128653464657950),(1712,4501487472134567878682),(1713,8855495615104014434446),(1714,74962256293718162583183510),(1715,16241868923),(1716,1116994974384054330),(1717,119856432111632),(1718,126458467934310),(1719,1058472370632253615),(1720,83569393541151),(1721,72543149884007797781921880),(1722,15436726383),(1724,1117019163908300858),(1725,1094503917571096749),(1728,1117024663345487984),(1729,72544183180912846174797884),(1730,1080917243057528864),(1731,8966158046450628026443),(1732,56826155070416369027842188),(1733,8966153572544257908890),(1734,73451099037210425460940954),(1736,508960090314367008),(1738,1089997567486255182),(1739,990912328639266973),(1740,584374197026853189020225249420),(1741,9150422816962517073970),(1742,114363102445713),(1743,129206509420689),(1744,1040450275608486038),(1747,8523373161384681005198),(1748,119310837670039),(1749,1040455771018895529),(1750,1053965465691201632),(1751,8855401009271242760281),(1752,87971601817750),(1753,129206576603295),(1754,1040449725315408022),(1755,1094495120403980438),(1756,118209782218911),(1757,67707889516557680544833558),(1759,824257699667894444),(1760,4169428079254035374094),(1761,8633913958155342544954),(1762,4169428079254035619857),(1763,8634040080387332194393),(1764,72544035606960258243346494),(1765,1035951073422860384),(1767,968376736504209567),(1769,56220363783333575288897568),(1770,4501550554418946785330),(1771,680086977596620831),(1772,1117026313419071698),(1774,1094495120404119727),(1775,4169428084752130891790),(1776,86871619936289),(1777,79171347030041),(1778,62265509376710741741355046),(1779,6899884019420209848474),(1781,9150679561725776683162),(1782,131957167612079),(1784,9150679561725776683165),(1785,1058472370632253585),(1786,120410080870557),(1787,16644964449),(1788,87421510402193),(1789,47152350153006688483401754),(1790,6752314571529672384654),(1795,806211407468380186),(1796,56825306493165181198278796),(1797,842260002139545633),(1798,594282250702166730546974163086),(1799,136351925100664),(1800,74054823978158554413744268),(1801,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26541948bc112a5 0x1e94229898f0d0a 0x177c4c58cdf0512 0x1f4c5da498b8da6) (w 0x2ed62598dd8931f 0x36e25e0c58d0d59 0x274a6a2c8010952 0x351443d49d38126)) (q (w 0x274c1d18a229a8b 0x2ec4348847108e6 0x262c22986cf1a8a 0x3b465c86ce9763) (w 0x25925d8c4531762 0x5846d84cb997a2 0x32e60588cb91a8b 0x20ea6bbc6cb0dbd))) (q (q (w 0x21ec3be8cb912be 0x12fc46589630746 0xa243d284531762 0x2bec3744bb18da6) (w 0x339e43d8cb999ce 0x262c65c8bb10bc1 0xa2e289828a9763 0x276c54dc3a31535)) (q (w 0x1cb425e88cb12c6 0x31aa6bec09308a6 0x35fe04982890f4a 0x32cc4a9839f0ced) (w 0x35fc2bf845317a2 0x24c4c58bb11afa 0x288c54d89dc873f 0x11cc36b809308a6)))) (q (q (q (w 0x35fc2bf839f08e2 0x1b7c4c58bb11afa 0x24c3968c6a873f 0x1b2e14487a50d96) (w 0x1b7a54dc09318d5 0x262c1cf83290d96 0x1cb443d439f9762 0x21ee106888c8d97)) (q (w 0x339a1cfc39f0da5 0x2bbc1944bb19316 0xe7c5d88a711966 0xe7a365c98b0d96) (w 0x179436c439f8bba 0xa2c36c4a718db6 0x29c4145c6cf0db6 0xca414487a50b9a))) (q (q (w 0x1b2c4c58453073e 0x1b9c2c686a89317 0x1c542c686b29763 0x337c4b28bd48e2b) (w 0x1b2e365898b073e 0x254c1d1895f0d09 0x1b2c66f898b08a6 0xe7e14487a5073e)) (q (w 0x1ad2365c9cd0d19 0x18d24c5c7170b1a 0xe7c3694c6b8b1a 0x339e049849c873f) (w 0x33026bec4a1073d 0x33dc6844cc18f6a 0xca423b84530d9e 0x35f466f83d5086e))))) (q (q (q (q (w 0x1c3a684c6d3073e 0x179436d4d7f9b5a 0x363c4ae871c9b1f 0x1b3c369828b0daa) (w 0xca468485db1972 0x101414487a508a6 0xa2e0498d7d073e 0x1b5a09cc0570271)) (q (w 0x1b4c6ba86df1a8e 0x31f45ea495d8516 0x351e6f0849a9a13 0x176c36d8d090905) (w 0x364e2028b8c9a13 0x342431c4da3873e 0x194c6d1814302ae 0x10a436780710daa))) (q (q (w 0x35f4145895d0f4a 0x1b52145c289073e 0x2574214828b1a8e 0xe7c6be840508a6) (w 0xdac382428b8126 0x534349439f8dc6 0x24c24d84830cc2 0x25765e087008cc3)) (q (w 0x1c8221fc093087d 0x24c47f870d125a 0x24b448b8aaa925b 0x24b66a486d4922f) (w 0x257a095c0930255 0x19c436a495f8b76 0x2f062c686ae8ce3 0x12f4684c2e116a5)))) (q (q (q (w 0x2ec44fd855e9afb 0x27ee04984bf0e2a 0x256a3f2c7e511fd 0x1a124adc913046a) (w 0x1b3c36c866d1202 0x2ec62ef84769203 0x368e6dc87e318f5 0x29c2480c4531201)) (q (w 0x368c4804a71854a 0x2ec435d8cb91072 0x240623b84a90516 0x1af436384f90d91) (w 0x368e14586ba9763 0x34fa4c6c3cf1319 0xcc44c04d3f8efa 0x31b40f84da58672))) (q (q (w 0x26046d14dad970e 0x263423d83390662 0x24045e884771966 0x1df46e449018da6) (w 0x27d434349818126 0x1afc31c498d8cde 0x26fc34246bf98da 0x190c0c286349967)) (q (w 0x11dc2ee89009b63 0x2406031803288ef 0x176c48081cb18a9 0x18dc67f86c29b7b) (w 0x33fc3244dc98d7a 0x18ec2ec88030b06 0x1a9c3fa869b18de 0x36f46e487eb0bb6)))))) (q (q (q (q (q (w 0x176c21b463b8126 0x18ea21bccdf07aa 0xa2c229815d02be 0x42c0a18af71072) (w 0x43e23b85df021e 0x1b3435285331a1d 0x18ee35e86c70d06 0x2f7244dc2331135)) (q (w 0x18ec64788d31a5a 0x18ee0b98cd30e66 0x18ec0b48cd318a9 0x4440a1828b08a6) (w 0x18ee08784770bbe 0xa2c31d8cd30d81 0x18ee23b85db0222 0x1cce049849d0d19))) (q (q (w 0x5fa430c8610d35 0x21840e288f517de 0xa8414f81b90466 0x114c1798b871b92) (w 0x42c08881430516 0x1a6c63784770bbe 0x245a179c10f1056 0x8d45ec86cf0746)) (q (w 0xbcc0b48c55053e 0x50c41c828b08a6 0x177c2ed810b0222 0x18ec087882b08ee) (w 0x29ba085c6d30126 0x10dc0b4810f88a6 0x11dc2ef81430216 0xbce049891a8217)))) (q (q (q (w 0x18ca21bc219191d 0x24c579463b99fe 0xa8444d829e90c3 0x43e2ef810e9137) (w 0x9b451f80af194d 0x272a48bc2350322 0x20e43b689770126 0x5fc0c6876e9237)) (q (w 0x86466982b1055e 0x11dc6d1810f14df 0x2bcc5378b9295e7 0x177c0858da3179e) (w 0x24c0964a6f88ee 0x1b3c67f8638825b 0x24c63789ca95e7 0x20ac660869a9397))) (q (q (w 0x24c4ff4bef8126 0x2e2c04c898713ff 0x263c5678aab061e 0x1a6c4e58c6f17de) (w 0x177c0878acd1056 0x114c41c847714de 0x6c403b49878126 0x5fc01482bb043a)) (q (w 0xabc08a82b10546 0x261c11a89c7021a 0x368c087810b08ee 0x3502087c6d30bb6) (w 0x20e43fa869b18de 0x213a4c3c09314de 0xaec0d58b930362 0xac4151817f0fd6))))) (q (q (q (q (w 0x8d44e3810d055e 0x43c08586bb130e 0x176c14584770bbe 0x2f3c0888cd28217) (w 0x6743be891a821f 0x177c23b86bb021e 0x154a48dc10b0516 0x11dc35d891b01ea)) (q (w 0x1b622a9c10b0516 0x35e43f2491b91fe 0x1b3a3f2c6bd0d8e 0x256c3be87f51236) (w 0x232c14585530fca 0x167a085c10b097e 0x154e4b282350162 0x1a9a21ec0930879))) (q (q (w 0x167e36b86d90caa 0x214a085c5db0215 0x42c369465581e2 0x1f965e0870a8217) (w 0x11c423983831445 0xe8c5da84f89237 0x1af436386c913a6 0x1ce46c1496588a6)) (q (w 0x2aac2ec47398126 0x157439c85d99826 0x24c1d18cb908a6 0x6345758cd28e73) (w 0x288c39c8aef1462 0x245c25484a10fc6 0x1baa250c47308e2 0x176404986e91962)))) (q (q (q (w 0xe8c65c84530fea 0x213c6d645d98126 0x6e415d8c710362 0x44434d82a302fe) (w 0x20ac07a82af0562 0x10042ec80b1138e 0x2bbc48d82e10aba 0x6c62508cb90706)) (q (w 0x6c42508d0915dd 0x244c4cf89c68943 0x25942f081b10942 0xa2c23b88390216) (w 0x12861b5871c8363 0x1aec66982a51b05 0x13e438745d988a6 0x8544a144f98e1a))) (q (q (w 0x24c34982f30c8e 0xc3c66e4739939a 0x4c06f47398e72 0x1ce45c98de10502) (w 0xac4088817f09f2 0x26466984d70226 0x114c53583ff07fa 0x1ce608784b30bba)) (q (w 0x334c48bc10d0cc5 0x1db439c491b8aba 0x246c65c810f0bb2 0x3c4480410f8d76) (w 0x8544058a4e8bb3 0x13e458980b31bc2 0xac414a85d902fe 0xcec2b186cf19a6))))))) (q (q (q (q (q (q (w 0x43c2148a570b36 0x1aec48d8a6b0966 0x167451f410f8bba 0x246c0878c770322) (w 0x34d427d410f8d76 0x306227dccb90dd2 0x2fb40bf4739831a 0x43c5888cd30562)) (q (w 0x2bdc41c828b0d76 0x43e23b81b10216 0x3d415081b909f5 0x2b3435f44fb8966) (w 0x15642d3828117b2 0x1a6c535817f0fd2 0x28e40e281b90fea 0xff426884fb138e))) (q (q (w 0x43c2598bb11072 0x6c4145810b08ee 0x50c24d84f889f7 0x101425980f51b12) (w 0xc3c250449b8126 0x1286049835306a2 0x1774229849b0d9d 0x295c19d842914d6)) (q (w 0x6c42598bb109f6 0x126e145810b08ee 0x157414f809314c1 0x2ec441c849b0746) (w 0xa7e145810b0966 0x15741fe82d10941 0x4f402280290546 0x126e25984f91972)))) (q (q (q (w 0xa8c0dc89030db1 0xa2c5d88bd90aba 0x2e4c57944a18966 0x128414080df0026) (w 0x2ec46c184f90936 0x114c25988390516 0x2f0c0c782668937 0x12cc5d8849b046a)) (q (w 0x2b346b9449b8516 0x13e40498d470126 0x126c20284290d9e 0x444089810d054a) (w 0xa7c15882af02fe 0x11dc2ee84b31762 0x6c4229828b0216 0x1e0c4058a06853f))) (q (q (w 0x57c1508c6d0372 0x126e34d80f1178a 0x31b45c988370c75 0x6040d181a711d2) (w 0x7140bf84ed09b6 0x114c07a82a10052 0x126c36a8b110bba 0x114c2ee86bb0d9e)) (q (w 0x1aec4e387f50d36 0x232c23a845314e2 0x6c42ee810f053e 0x1b4c08584770516) (w 0x6c6070812c821f 0x114c35e89d30d8d 0x258c1d18cd3053f 0x11dc08784bf1196))))) (q (q (q (q (w 0x145c38e449b8516 0x66c2e185c10e42 0x2bbc0bf88ff05d6 0x244c3be87e31b06) (w 0xabc1588111133e 0x12fc41c8453054a 0x20ac4ad8d568337 0x66c6488cb90936)) (q (w 0x232c4b183a3053e 0x20e4085810f097e 0x66e04984770516 0x1f8c3be89770da9) (w 0x334c08681111bd6 0x258c1d1829f1972 0x66c14584770216 0x66e08784bf1196))) (q (q (w 0x32e40cd895b1a7d 0x232c4b183a3053e 0x20e4085810f097e 0x66e36980930516) (w 0x72c2ec429f8bba 0x255441c89fa8937 0x20e447f898b0a26 0x1c5433044a18eda)) (q (w 0x101421484a10e1a 0x184a250c76d1072 0xe8c59d8c130e2a 0x126c3b684a112a6) (w 0xcec66f8cb915ee 0x12fc46584750d9e 0x66c14586bb053e 0x11dc41c810b021e)))) (q (q (q (w 0x1fd42cf449b88a6 0x126e08786cf0936 0x128611a8917138d 0xa8c6c181b90d7d) (w 0x3d415281110102 0x28fc25689c7032a 0x1a6c11a845318c6 0x154c25f84a11056)) (q (w 0x42c0cd86bb0936 0x337c14584771072 0xa7c23a833b066a 0x1b4c08784bf1196) (w 0x10e04980428217 0x15745ec801701bd 0xa8c0bf8bbd0942 0xabc08982b116de))) (q (q (w 0x12a45e78cd3021a 0x11cc2ef87a3059e 0x42c0e6847708e2 0xce419887f8802f) (w 0xf3c1ea8952821f 0xca408784750227 0x368c085801719be 0x12f46be894c802f)) (q (w 0x1fd408585df1302 0x37c200bc5ad002e 0x42c23b8017191a 0x369423a40179b46) (w 0xca466f8da30226 0x17740858017021f 0x66e049891e802f 0x1b4c0858017021d)))))) (q (q (q (q (q (w 0x42e029812c802f 0x2da2087cd850d9d 0xef2145c63918da 0x44e00b89530226) (w 0xa7e2c185890e4d 0xa7c35b857d0d71 0x2bbc1c18a3c853f 0x24c1a1849c8653)) (q (w 0x4ba19dc0930882 0x24c1f5412f8126 0xf56049849e8687 0x1102098c0930261) (w 0x24c24c43eb8126 0xfc604983f08883 0xfba1f9c09307e5 0x24c22143ef8126))) (q (q (w 0xfb604983ec8887 0xd421a7c093069d 0x24c1a643518126 0xd4e0498352869b) (w 0x269a23bc0931045 0x24c23c44998126 0x126e04988ee88f3 0x291224ec093135d)) (q (w 0x24c4f4449f8126 0x3e049800e8943 0x1a8a256c09313c9 0x24c4f044f98126) (w 0x145e0498c2489f7 0x26d22a9c0931291 0x24c64d459f8126 0x184e04989c88bb3)))) (q (q (q (w 0xf8a31dc09315b5 0x24c67043e38126 0x86e049821a8cc3 0x2f2351c0931239) (w 0x24c21d40bd8126 0x1ade04989108877 0x203a35fc0930e91 0x24c26347158126)) (q (w 0x18fe049863e898f 0x13da38ec0931275 0x24c49144f78126 0x24e04980da8e4f) (w 0x1a0206dc0e30259 0x19b23a4c64f1256 0x118432b478382c2 0x1fe604f83f08caf))) (q (q (w 0x17ba407c2d107e1 0xc3c32b45ef8296 0x208e0a586388caf 0xd3a41bc2d507e5) (w 0xb541f848e98616 0x23fe022848c91df 0x3162480cb0f0401 0x4ba488c12b1342)) (q (w 0xc4c3d449178092 0x247616883509237 0x46248fc45319cd 0x8540bf4923806a) (w 0x2b44cd492b8422 0xca623583289277 0x12c4a1c14b025d 0x253622c8cfe9293))))) (q (q (q (q (w 0x130a4aac045025d 0x14940d5896b0fde 0x6445a5826d11b6 0x2596029835092b7) (w 0x153201ec51f0079 0x91e13483ff048e 0x227228fc36519cd 0x6ac663498181f2)) (q (w 0x263e1b283d4930f 0x22e1e2808b0c21 0x20e1e580830c21 0xf16078815f0275) (w 0x2b3a123c2470b4d 0x1cbc06f43cb8a5e 0x3b4098499b8232 0xb140298130933f))) (q (q (w 0x26be07d8ae2934f 0x2b3a4dac05b1a5d 0xac03e49c98a5a 0x7a409049cb867e) (w 0x2024f0c527067a 0x2796020811901a2 0x27a66b3878f0e0d 0x24ea4fdc17b09e5)) (q (w 0x14c604493b82c6 0x10ee634843a940f 0x37ea511c405131d 0x1c9a51cc0e101e2) (w 0xfcc1a085cb0252 0xb542eb41298ba2 0x50407087268baf 0x1a1404c84390b96)))) (q (q (q (w 0x29140228352948b 0x10e409483410baa 0x175c16a84f5061e 0x175e07f844e8253) (w 0x104420688490dbd 0x291605586531093 0x1b4c55b80b10da2 0x3ec49386dd0f2a)) (q (w 0x293e04c80b10da2 0xfba530cac90ca5 0x52c3294a6f8ba2 0x2b6e1d483f29557) (w 0xd4257bc41107e1 0xdbc48e4b0f86de 0x6bc26086391032 0x1fbc445804500b2))) (q (q (w 0x1b3c0c585d50ebe 0x72c1d286db19b2 0x1db441580710d76 0x114c15285e48fdf) (w 0xc3c369844f15a6 0xac31c836f069e 0x81c10a8045004e 0x1b3c0c585d50402)) (q (w 0x72c1d286db19b2 0x1db441580710d76 0x62c51f87ef0db2 0x1db441580710d76) (w 0x2cee5d586da8fdf 0x2b4c1328b2b0401 0x72c3b682a3113a 0x2da641580710d76)))))))) (q (q (q (q (q (q (q (w 0x2da407a8cb30cd9 0x1dba5b4c0710d76 0x2b4c1328b8b9656 0x1b4c08089810546) (w 0x72c3f7876d16d2 0x2da641580710d76 0x246407a8de702fd 0x81a5d5c0710d76)) (q (w 0x99429282011996 0x22144434bb18396 0x1b645d882a3004e 0x72c3f7876d16d2) (w 0x221641580710d76 0x15541d183a90ac9 0x1b4c28786d9096a 0x17442e58101005e))) (q (q (w 0x2d2c26086d70682 0x1b744428269044e 0x20ac03886bb0396 0x318444945658eda) (w 0x1b4c2aa83a3167a 0x156c36c84b51966 0x2b4c3368b2b03d2 0x17442e58565113a)) (q (w 0x89c5a586d70682 0x1b7444282690a4a 0x1fbc3b6882b0396 0x184a2b2c0710d76) (w 0x19b4369861388c2 0xa945d580e10202 0x15944e382350546 0x20ac03886bb0396)))) (q (q (q (w 0x4a22b2c7ef0eda 0x221636881298752 0x2eca57bcaf70dbd 0x1b7a5b4c5910086) (w 0x37b25b4cb690bb6 0x2cec3694bb18a86 0xa7408082a5090e 0x1b3c41581cb0546)) (q (w 0x2ec436c80710d76 0x81c1328bab0cda 0x1c435d81cb00ce 0x1b3c3f7876d1056) (w 0x23f436c4b3b8aca 0x79445e8507005e 0x9a436e84c10a4a 0x19c10381810ec2))) (q (q (w 0x17542e881cb106a 0x1b3c3f780710d76 0x2cec5a586d70aca 0xae22b2c76d1056) (w 0x113c4338ad308d6 0x1b4c4b088848ec3 0x1b5c02186d50ec2 0x1db403886bb12b6)) (q (w 0x19c367802b004e 0x32446d86df1056 0x1b623b0c6dd0aca 0x3243b0895b16e2) (w 0x1aec3b685651056 0x97c5c540c980e2 0x9ec1518ad3113a 0x20ac0e587e70192))))) (q (q (q (q (w 0x1aec013876d0aca 0x2d6c36740c980e2 0x1b7401784b5137e 0x174444987630536) (w 0x206c36b86850baa 0x97c5d5866d0302 0x3244a8876d040e 0x1c435d81cb0aca)) (q (w 0x9fc0bf47619056 0x254436987610fdf 0x1aec0e585650192 0x97c6a5882b00e2) (w 0x72c2b2876d040e 0x32441580710d76 0x97c5f0817e8ec3 0x1d8436c875f04fe))) (q (q (w 0x1aec0e580c912a2 0x15943b6882b00e2 0x1c44ef86ba8193 0x15943b680c904c2) (w 0x324131882b040e 0x1aec0e585650eda 0x2c02064c82b00e2 0x11843c1427f839a)) (q (w 0x10f22b2c4590daa 0x225442c47618752 0x72c15182330edb 0x1fd45a280710d76) (w 0x1aec3f181331722 0x1b523c1c0c900e2 0x72c3b6482b95c2 0xae4088844e8edb)))) (q (q (q (w 0x29a411a84bf195a 0x28fc13d8af6910b 0x22143c0818f05a2 0x2641f085d102fe) (w 0x8d452780ab0ca6 0x29a43f381db0062 0x1c435d80c901f6 0x26453747818f06)) (q (w 0x10442d386de910b 0x31dc1d18885080a 0x29f4128895909a6 0x1e040bd8cc510ce) (w 0x8d43f38a690396 0x194c03886bb01f6 0x1e0606487830156 0x22160648a450f05))) (q (q (w 0xf8409487190da5 0x1aec3c18a4f0db2 0x4a636e80c900e2 0xf8444287191a85) (w 0x1b7403886bb0132 0x335436e48858f02 0x2ac32988490f02 0xfc246dc0c90f06)) (q (w 0x9943fb88831092 0x236c36983210546 0x1e0426188850062 0x3ec04c83e10ba2) (w 0x1e0c52780ab0ca6 0x1e0606480710d76 0x4a413287f70dad 0xa43f382a30986)))))) (q (q (q (q (q (w 0x4f4032802b0fda 0x1aec07d8a4f07c2 0x1e04064878300e2 0x1e061b7834e8253) (w 0x1b6c36786391a0e 0x22162068a328f07 0x63c4c281db02fd 0x236e3d887e714d2)) (q (w 0x50446d83e118c1 0x1aec09480c901fe 0x3fc63048fd80e2 0x3fc094814107c2) (w 0x254606480710d76 0x1ec43f381fd0f55 0x50447e8951046a 0x4a403886bb01fe))) (q (q (w 0x3fc0a08b910192 0x32403886bb0da6 0x89c0cd48fd8252 0x172c2b2856b10ea) (w 0x23f41d480c90ba2 0x19b20cdc0710d76 0x384078843f08c2 0x1aec2e5819b0276)) (q (w 0xea409480c900e2 0x64426f419b91fa 0x1c459686ba8ba3 0x32243ac1290192) (w 0x3ec1a08129115e 0x22be06480710d76 0x3240388a390d75 0xdb4570495191fa)))) (q (q (q (w 0x194a4adc6390ca6 0xf1470986391262 0x50c36780710d76 0x4a436a87f50276) (w 0x50c53043c58192 0x116c06481290276 0x24c636a88fd0cda 0x116c498816315e5)) (q (w 0x4ec0a183c50cda 0x4a406488af12a2 0x1b521e2c6d511fa 0x18c06448af92a2) (w 0x3244578141078a 0x33a428543c58252 0x4ec015802902c2 0x32403886bb01f6))) (q (q (w 0x1b7c2ee83c4915f 0x25d446d419b8336 0x1ec411a80c90f56 0x4a403886bb0fea) (w 0x32403188748253 0x4a60cd86dd0252 0x2afa0cdc7f30fe9 0x5fa1e2c0c900e2)) (q (w 0x76c12487f3834a 0x1ec43f38a6904d2 0x1c435d8875846a 0x23f603a83a091b7) (w 0xf23f1cdb90fc5 0x27fc25187a30956 0x17542e5830f0f06 0x15945a3802b0d36))))) (q (q (q (q (w 0x373c05888db12c2 0x48c06986950682 0x1b4c1e2878b02ce 0x1aec09486d10fc6) (w 0x1b6201ec0c900e2 0x2c41aa803d115e 0x4a436883c50f16 0x12a4227403d8192)) (q (w 0xf143c5802b007a 0x32409486d10fc6 0x198a01ec0710d76 0x1aec01e87f5078a) (w 0x90c3b640d380e2 0x34c5c884a395a6 0x1aec1e2803d0fea 0x4cc251403d80e2))) (q (q (w 0x1c435d87e3026e 0x1b4406480b10fea 0x66c06440d38252 0x4ce06980710d76) (w 0x4de369845915e5 0xac0a1891f089d 0x50402b863906da 0x1f8c06981350d2a)) (q (w 0x4a436880710d76 0x1b5409980c90246 0x15c1a08137007a 0x4cc09a81410d2a) (w 0x1b443f181430246 0x1c435d80c90252 0xf6069803d0daa 0xf41aa86630fe9)))) (q (q (q (w 0x1aec06481290da2 0x1aec06480fb00e2 0x16cc567403d80e2 0x34e23087148193) (w 0x30aa094c30f0885 0x1a9a099c1d300ce 0x314432941359542 0xc2c5c741378d4e)) (q (w 0xd5601887188337 0x27e329809f0d4d 0x1a9a1e2c7810c71 0x12c1a744a38b72) (w 0xa4e11482928957 0x4b20e9c35503a5 0x30d456743558092 0x18fc34d45b38d36))) (q (q (w 0x339c419812a8b97 0x242448886c08bab 0x1c56298870c8d2b 0x1e0603885b5159d) (w 0x1cb23c1c58b159d 0x33ca3f1ccb9097a 0xf9c09547f58386 0x20ce01e8ace87cf)) (q (w 0x270a457c4731a49 0x14cc17948db8736 0xe3c04042f3861e 0x5f410f438f8082) (w 0xde4673421f82f6 0x11448e84dc9213 0x6345898207035e 0xd841898b189223))))))) (q (q (q (q (q (q (w 0xd8248fc75906be 0x14d456749319562 0x17e02f836092a3 0x18524bac5ab12a1) (w 0xd8a30ac4070812 0x118424449858062 0xdcc1bb87cc8913 0xd8417b857086ef)) (q (w 0x4b434942f786be 0x81c02c822493bf 0x29160e58a398ede 0x12c457780151369) (w 0x5fc04688af0856 0xc845e848af8712 0x94e1518252949f 0x94c13284cd0171))) (q (q (w 0x1d84369425381b2 0x13342b186d10dba 0x20e412982750482 0x5fc0188323040e) (w 0x223c16783d907b6 0xcc417b8a4f1186 0x1845fe830b08a6 0x94e45787a10712)) (q (w 0x94c25883170855 0xe2445f838917fa 0xf440b8ace84a7 0x854108825285ef) (w 0x19cc30f866a84a7 0x3941f543318cce 0x1c8c15586d30662 0x114c34d8c7503c2)))) (q (q (q (w 0x542ef84b115de 0xc8c03c842b1072 0xac0188025062e 0xc2c1298389153a) (w 0xe244d842538642 0x1604567425384a6 0xcc66b886d48557 0x187e40180b10f85)) (q (w 0x19ce4d781d11469 0x2a6a3b0c1e911e9 0x4bc58648038b12 0x85c58948af83e2) (w 0x1fe620887f891eb 0x1b7251ac2fd0741 0x12443d4a4f8b0a 0x29862058c9e90f7))) (q (q (w 0x2a6a537c19309b9 0x73c2874a9d8a6a 0xc7c65e4ab18646 0x2bce296834e957f) (w 0x1d7a57bc40b1465 0x2cb60e682030346 0x35406c8305116d 0x290c43f806a916f)) (q (w 0x2d6e0e88ba29677 0x11425b8c40b07a9 0x4ba43cc44f10f2 0x1bd45674b8b858a) (w 0x1a3c5278ace9723 0x2a1c66d803d025e 0x26411a84c10e5a 0x2e4c033804504ca))))) (q (q (q (q (w 0x72c1d2806300b2 0x283c1668526950f 0x130c6d485a70a16 0x2a1c5f6873909da) (w 0x98411a8179074a 0x2a1e033802b0396 0x2b4c3b781e11489 0x9c54385db04ca)) (q (w 0xe945ee8200948b 0x177452243a5845e 0x2a1e34f8ace948b 0x36b2457cb87115d) (w 0x27543704ba3807a 0x1b8c37686e90dce 0x1a32370c6f50e0e 0x1c2a373cde10662))) (q (q (w 0x314c37246ed905e 0x1034317482f8d1a 0x327c53a83ee8c5f 0x1b746a186d093ab) (w 0x2eae1978bb894eb 0x2ec652b8a5b0169 0x2ed66758e11141d 0x2086477882107dd)) (q (w 0x1c3a5dcc7751065 0x20843684bc19b5e 0x29d2370c6f50dc2 0x8d432986d11092) (w 0x208605580b10132 0x194c36788850da9 0x2f0447786ea910b 0x1fdc40288850e2e)))) (q (q (q (w 0x99404c85dd0da2 0x4f40a184c30156 0x1e542ed890518c2 0x3ec05882351042) (w 0x1e56103869a8e2f 0x2622410c3d10779 0x156080805507ee 0x2f9c34986cb0d0d)) (q (w 0x273436746cb8d1a 0x29d662986ea910b 0x1a325e2c4591109 0x314c3674bcf97ce) (w 0x2645f3c68517bb 0x248a604c71717df 0x50c4968b9301ea 0x72c52282069827))) (q (q (w 0x6dc0bf4a4584ca 0x309664f868c9833 0x30ae5228c090d35 0x23c0628a0f0b4d) (w 0x106c2d34c5184c2 0x314405a809507ba 0x314638b8261045e 0xe5c1668a031721)) (q (w 0x6d40d782e70102 0x168444e84ef09da 0x113c4f48c1318a2 0xf434d8d03046a) (w 0x7c013802b0bb6 0x24b40a18a4500d6 0x1ae38b85dd1856 0x29fc06f81130169)))))) (q (q (q (q (q (w 0x227427784ed036a 0x27a615088110b42 0x2e460138c610dc1 0x2dbc5c880af0dcd) (w 0x10146d484dd0982 0x1ac52e89e90b4e 0xa846158143125a 0x8d4113802b004e)) (q (w 0x176c13282610132 0xca035c5dd0e2e 0x24b460981150ae2 0x221424886e4822b) (w 0x221601e8c2514ea 0x124437284590dc5 0x2214229844d179e 0x101401e82a1022a))) (q (q (w 0x20fc4968884822b 0x25408a810101ea 0x2bc1fb84250836 0x45620285dd0132) (w 0x130408088870dc1 0x11342b889888923 0xeec2488b6f0dc2 0x45405a842d0862)) (q (w 0x10146d484dd0982 0x304a08ac69b0132 0x33ac5078c0907ba 0x1c5c522869b0bba) (w 0x6d40d780768777 0x2e4c07a889d006a 0x1c3a1eec143125a 0x1a6a218c80b187e)))) (q (q (q (w 0x1ac1ee8a4517de 0x169a248c7170bba 0x89c0358491022a 0x994130822f046a) (w 0xeec52287170bb6 0x88400c8c1880d7 0x1b2c6298b88822b 0x50c633892c8923)) (q (w 0x106c04a81150922 0x15437080af084a 0x2642d384db080a 0x2e4a02ac4c30d36) (w 0x339a08ac14300ee 0x2d44178169137a 0x299c1cb82cd1406 0x264427807b06ca))) (q (q (w 0xb9c01880230052 0x6d40d78115115e 0x16840bf84ef09da 0x744011803100aa) (w 0xa414a8299038a 0x340c1dd806b0372 0x177401e8a450d36 0x2641178235044e)) (q (w 0x1c5c2ed826504c2 0x293c673870a80ab 0xeee67386d480d7 0x1c2a212ccdb159d) (w 0x1094527878708b2 0x2df41f0803d0776 0x1a841b1836509da 0xc433e8b2f02fe))))) (q (q (q (q (w 0xa414c81c503a2 0x1542ed822f046a 0x1b42212ca450bba 0x130c402806b16b2) (w 0x124666d8acf00d7 0xd9445f8a710541 0x20fa248c03d0922 0x1e3a277c10101ea)) (q (w 0x114c16986d30642 0x1a8424886d508b2 0x7a415044918bba 0x13b41b1817f004e) (w 0x142c51684c109a2 0x8d421284910646 0x1542ed8265045e 0x4ac3424425948a))) (q (q (w 0x26415080e10923 0x462370c1d1007a 0x314419c8221018e 0xae40bf852700b6) (w 0x1b8414b88430066 0x130426e82e3016a 0xc8c2858a2d067a 0x984117823503a2)) (q (w 0x291402a85db04ca 0xe82063c4250e2e 0xd7c019803b006a 0xb6c00c433d8e62) (w 0x88437a81b7015e 0x227419e805b1066 0x1d1403540198bba 0xcc02d8833149e)))) (q (q (q (w 0x2ca441f81e717a6 0x177402a82610032 0x336c2ed8a450d42 0x8d406384c309b6) (w 0xa5c1528265084a 0x1c642a68a8a8033 0x8bc00c806b9312 0x6611a842504c2)) (q (w 0x34ec22c85130e09 0x15a42e085bf1afe 0xc8418b8bb10b4e 0x177413082a50032) (w 0x1540638cdb084a 0x6611a85db0e2e 0x13bc1b285d50e65 0xf408080f5117e))) (q (q (w 0x2ed441f83ba836f 0x1ac1b283f90b4e 0xc433e83630eba 0x8bc15080290046) (w 0x109426184db04c2 0x1542ee80c7036e 0x8d404c82650e2e 0x1ac14a801880d7)) (q (w 0x297439785a68033 0xf7463a8c511826 0x98411a82950562 0x16c0a18a450bb6) (w 0x24b45c9803500aa 0x1ae38b85dd0032 0x2bc1ed81d308e9 0x45c0e2867d066a))))))))) (q (q (q (q (q (q (q (q (w 0xa8451d811d1b12 0x2e4c07a803500d6 0x291400c8143125a 0x1c5c11782350bba) (w 0xc8c261401980aa 0x2dba02acb591176 0xdc180406b910e 0x6de2bf86be818f)) (q (w 0x1b020e9c72d159d 0x27d20f3c6c91ba6 0xf434280e507ce 0x1b3c17986d48443) (w 0xc062ed86da852f 0xbc08f433d8a26 0x11fc53683d3079e 0x10e41dc43a1897a))) (q (q (w 0xeec70385668777 0x1aec07683a10ae6 0x7760e381dd03b6 0x6e44b6896f02fe) (w 0x1b644048a13097a 0xf842e28511067a 0x160436f8439100a 0x163c35382210cda)) (q (w 0xcf62c586d70d0a 0x1a142e281b903b9 0x25b41f0817f1af6 0x160436f84bd12de) (w 0x1b5c21c858f0d4e 0x1a6a0eec8050b16 0x1e6c36782d1140e 0xb3c2758a590e7a)))) (q (q (q (w 0x7ac0f483a10ae6 0xc2c0ee85071706 0x25b44b7817f1af6 0x20141f085cd097a) (w 0x1a9c2c086df0872 0x162c36b86850b1e 0x7ae22c83e283bb 0x1b541d0c58111cd)) (q (w 0x2f5c65643bb83d6 0x17142e687630372 0xf6e402823507c2 0x1fa21eec27b1a31) (w 0xac41ed43e195d2 0x1aec11a83dd07c2 0xcf40ee86d90776 0x19b435386850dae))) (q (q (w 0x20142c7803d0dbe 0x88421c85810b16 0x88611a8cac83bb 0x5fa19ec27902fd) (w 0x1b5a1ddc1a510ce 0x1dac09843db8b16 0x35fc27e43e18246 0x35bc0e7881a87cf)) (q (w 0x17f2212c0690162 0x22fa21cc02d1036 0xd8227ecc2d00ea 0x25ea2a6c363065e) (w 0x6413544d589aa 0x5fc5f087aa8b7f 0x34b413780af04f2 0x8d455180430cca))))) (q (q (q (q (w 0x13bc705851e8b83 0xcf22e2c8bf01f6 0x26cc26b8a3f198a 0xa4018887f06c6) (w 0x17143f3867d03b6 0x17043798093138e 0x17062ed8235080a 0x9e433285811349)) (q (w 0x28fc662809902fe 0xb4426b86d10f62 0x21fc1b188bb1366 0x19f40ed80290062) (w 0x17564e385db046a 0x8d42ea85c50545 0x17062ed80930b82 0x175633e88bf0545))) (q (q (w 0x31da2e0c5c10da9 0x2a8c43f83d7079a 0xf521ebc2350baa 0xe2c31c815782ae) (w 0xf5c37985d506ca 0x170405d85db046a 0x362c4d943d78daa 0xf5c2ea887f0b8a)) (q (w 0x1b421ebc2350daa 0x1b3a2e0c36516e2 0xae21ebc5df07ae 0x22ec05a85e11616) (w 0x271c6628c63097e 0xc419e8a3f1786 0x28fc0ed81d10052 0x1b6219ec9c7198a)))) (q (q (q (w 0x1b6c36f8581095a 0xae405788430da2 0x124449681450bba 0x38407a80fb005e) (w 0x271c662833d0546 0x18e219ec099046a 0x51c49685c58712 0x3ec342866d0922)) (q (w 0x8d42ea80e101ea 0xfec47544918132 0x17561b1875d097e 0x63c26b8a7d02fd) (w 0xa401883630baa 0x12443f3892703b6 0xeea19ec9c7067a 0x174a0edc7e703b6))) (q (q (w 0x318c26b817f17c2 0x76c017802706c6 0x9b413481a50492 0x1b3c11a89c7067a) (w 0x18e20edc3d7007a 0x16fc133433d922e 0x49607f812484cf 0x18e21ddc5ab0db1)) (q (w 0xf5e3368685028e 0x2bea248cd010dfd 0x162436e45bf8682 0xcc605d83308ba7) (w 0x25922eac1c71729 0x1c406d46bf8a76 0x1b862968b0e81b7 0x31a129c16d04a5)))))) (q (q (q (q (q (w 0x275c4ab40c782f2 0x7c616281f08deb 0xa3a31fc2c50c7d 0x14e444047178b6a) (w 0x1dae0388b5c8e8b 0xfc2064c5870191 0x162c47747878b0e 0x20166818ba28f57)) (q (w 0xf8a21cc0270871 0xf46f243e380e2 0x10ee091843a9017 0x27923b6c0fb0ed9) (w 0xf4330482f82d2 0x131e1b784c68cc3 0xa2a326c1690c99 0x20e45a4428b807a))) (q (q (w 0x221601e8b169103 0x10a000c0710001 0xb043a240438b22 0x1d16297880a8583) (w 0x1db221dc14d0875 0x134263476d80c6 0x131e07b864c809b 0xa2a326c03d18f5)) (q (w 0x3b4000428b8a76 0x202e2d586b28003 0x198a428c0f310a1 0x2acc1af46638202) (w 0x182410748af8e62 0x264098420f8bf6 0x10f40708c7e8bf7 0xbe426a46098886)))) (q (q (q (w 0x13562d786c285f3 0x31a193c32f064d 0xac53348ef804e 0x212c2b14957804e) (w 0x221644286d292cb 0x196632c809b0d59 0x46a081c90b0205 0x6bc589490b9a7a)) (q (w 0x3b435e497b9612 0x4a2343c6870dc6 0x2e1c0f8412981da 0x70c5d341f198da) (w 0x275e6358642934b 0x259a4f2c5ad0da5 0xc243ad49678346 0x27a65e286d28eb7))) (q (q (w 0x8f430649f58db6 0x281e12e825b0c1b 0x24b2507c09b18a5 0x12aa522c143023a) (w 0x1b943878641187e 0x1b94386830f0d1a 0x223434744ab8dfe 0x194c04d8484949f)) (q (w 0x308435d4a598da6 0x297636986cf0c72 0x262c4eb85cf0fc9 0x2974342498b92ba) (w 0x299e632868c94bb 0x1a9c538c09b0ca5 0x29d601e8685025e 0x1bae34980530dd5))))) (q (q (q (q (w 0x1a2a545c4051351 0x9c08f4aa38b5a 0x40c08d4ab3803e 0x1bbc29b871a8207) (w 0x113c5bc84508237 0x2c265c9812e95f7 0x1fb425387590d0a 0xf41b1835b008a)) (q (w 0x100404c83fd0766 0x77c2874b0b8d9e 0x34c451d41df8a0a 0x37d2587c32303a2) (w 0xe1c33e4b138642 0xc842258afc962f 0x1b4c329840d0da2 0x19b4229856502ba))) (q (q (w 0x50c1ea849f19ce 0x112e34d83650ff6 0x60436e85d31579 0xd6435d8b0115be) (w 0x1a9c07d802f005a 0x4fc04c813d084a 0x50c3e245d380d2 0x18e40aa866d1726)) (q (w 0x14ac36b41558daa 0x1a47064abd8db6 0x70c4b382249693 0x1a409f80751692) (w 0xc8c6b78b010162 0x1dd4616802d1b66 0x2d2634f872d00d2 0x2d763fd80cb0f41)))) (q (q (q (w 0x2de635880a90d1d 0x1b520a6c14d1629 0x16bc35d45098a12 0x1b6c1b586ce962b) (w 0x289e1928a2696fb 0xd0a5c3c36b0d91 0x12f44434b8985a2 0x67c5e58b789723)) (q (w 0xd0c5c083ef0686 0x2e0621883d496f3 0x1f251cc1cf1471 0x177c3494bb1804a) (w 0x1c7e38f8ace976b 0x2f0e06e824b01ad 0x1b040728c570cd5 0x20e432640e5986e))) (q (q (w 0x2f4e6b086909797 0x1ab25ebc2d10d7d 0x1e8c51e4be19a46 0x2fbe4568016947b) (w 0x30261d9841d07fd 0x20a60cc4531211 0x2fc12d800905e2 0xcac3cb812b0182)) (q (w 0x105c01e83d5193e 0x194c04d84930662 0x2657386a70dbe 0x31e2041c8bf127d) (w 0x28da05fcc97005a 0xbc601480c18a96 0x2ab420182d11889 0x1b4c187856513fe))))))) (q (q (q (q (q (q (w 0xcc629d8cdb0db2 0x1f2c36f85db1b1d 0x175c0928453054a 0x1b74022813b0662) (w 0xac36c80b110ea 0x1e2c031869b0fda 0xa8c0888b288663 0x4ec43a85d7024a)) (q (w 0x15963c5802b0162 0x71c15081e90f21 0x14ec24d45d78a4a 0xf4031869b0fda) (w 0x2c4135827b0dbe 0x9b443a86dd0bae 0x2d1a2ebc78b0162 0xac4b0850b03d2))) (q (q (w 0xa8412f87ed0682 0x2c443a8bc70546 0x2d6a12fc78b0bae 0xa401585651082) (w 0x97e198825f0f16 0x2b7a198c0fd17dd 0xd0419888830052 0xdb42e3804506a2)) (q (w 0x15c01586d50c72 0xf43c186d68663 0x222a2ebc6d10acb 0x35d42eb4783897a) (w 0x175e3f683410f06 0x14323c8c0fd1799 0x2d6c2ae8b2903d2 0x11ac2d786bb135e)))) (q (q (q (w 0xac228844f0662 0x1e442eb87ed0052 0x35dc567433181fa 0x1e5e06d866c8baf) (w 0x230c0a2842f1549 0x10be0a1846708d6 0x1852420c027183d 0x308c1b38497091e)) (q (w 0xf402286cf091a 0x258636a858b0d0a 0x1a9c0ed8b15159d 0x2e4c34d85390eee) (w 0x25841a0805b00ce 0x21041d18a1f08d6 0xcc4342803d008a 0x5446148418b16))) (q (q (w 0x36c1eb892d085e 0x4c404c809d0ca6 0x19b4342803d01c6 0x10bc61c86ba885f) (w 0xcc4022802b089e 0xcc60138841098a 0xcc619887830dad 0x9c1988bcd0da1)) (q (w 0x10be01e85d68663 0x222c36b8539030d 0x1b5c353858d030a 0x19c6ba8552830f) (w 0x1b4c01e81870d36 0x1b5c353858d0662 0x31408c8b28830f 0x2cf41fe80b30196))))) (q (q (q (q (w 0x2be4168855d1086 0x7c493818715ba 0xac4458063004e 0x175e1988067002e) (w 0x1aec076803d0bf5 0x2b5c5558a5c8bf7 0x1b3c01e86290daa 0x1b4c35d80ed0c72)) (q (w 0x50c52e47838d0a 0xb9c17a89070962 0x17ec59e878307ea 0x18e42eb86bb01da) (w 0x16436780170d0a 0xf4022806700c6 0x154a1fac3310da6 0x14e401e84211aee))) (q (q (w 0x132447345d78dae 0x177c36d8b0b05a2 0x1a6c2eb83410dae 0x132619886d307ea) (w 0x2c2c0ed82d1030d 0x11e407684050d76 0xcc436986db06aa 0x18e401e83f50d36)) (q (w 0x1a9c0528376830f 0x176c0498ce7025e 0x2a6416783c108b2 0x1b545c981871956) (w 0xac44584b30992 0x1b4c02286390052 0xd04342803d0662 0x210c150418780b6)))) (q (q (q (w 0x276c19c85270a02 0xfd656a850e86ef 0x2aba264c32315f9 0xb3a26cc4d90b42) (w 0x1b7a280caf517d2 0xd9460745a196e2 0x194c20b83d48baf 0x1e0e36f80ad0bf7)) (q (w 0x55a420c0351381 0xf44a8415786da 0x25466ae89078db2 0x76a4b0c2751a9d) (w 0xf3406b49c18682 0x29762d1826693ff 0x2802543c1ed150d 0xf6c3684aab88b2))) (q (q (w 0x27fe1e989fe87b7 0xec428589cf06ed 0x28ac0e8810107f6 0x1c1c18f89051312) (w 0x2ca21bbc9c119b6 0x1ea40338b3b161e 0x305415181e90672 0xec428584c10542)) (q (w 0x74451681010c4e 0xc7c48289891456 0x270466d870706ee 0x359a4e0c7a506ef) (w 0x2b7c6244aaf86ee 0x113c01680271aba 0x2b5619083770e9e 0x232257ac3771ab9)))))) (q (q (q (q (q (w 0x30541af8c49088e 0x2bd455f84bd0662 0x2704557832115aa 0x2b461918ad0955f) (w 0x2afc25e83311891 0x18044d584d49617 0x2ffc0a280e1117e 0x2c405788ad144e)) (q (w 0xddc01e8ad51616 0x270418f8aaf0132 0xdde57a83771ace 0x15224e0c06713e5) (w 0x26324f9c3350672 0x5fc3de869b0d7e 0xb3c1d886d30d0a 0xd941c48391071a))) (q (q (w 0xf5c52f8ad705a2 0x20c413a83ff0746 0x24b42118143015e 0x2ea41ff4831828a) (w 0x20c425880af1186 0x24b40a181450846 0x26344d88016931b 0x12c41eb88c3111e)) (q (w 0x108c41880af07fe 0x223e4968143028a 0xf3c44782fb1549 0x2b5c21184b107fe) (w 0x24b40a18831015e 0x19f40194831828a 0x16c45f83170072 0x1f4012835e911f)))) (q (q (q (w 0x50c1c4805b04a6 0x26361eb8145125a 0x235a316c2d10c59 0x2bc43b648d782f6) (w 0x28da3b6c1cb01f6 0x6cc61849b18aba 0x6d427944db89b6 0x10c0cb4307860e)) (q (w 0x310c2834a37834e 0x2abe07781388a0f 0x2b565a983fb1669 0x14f41a785dd0861) (w 0xd3e1a087ff0b9a 0x24c257ac5db0ffd 0xb8c5398b590a8a 0x2c2e2a682ce9263))) (q (q (w 0x254a587cc8106c1 0x2ca6165841b0766 0x327a4fcc9f912a5 0x369a59dc405137a) (w 0x3f446e4b4780ca 0x2aa41224ba9876e 0x2b345c04245846e 0x2cec210840515ea)) (q (w 0x106c5a38a571752 0x163c3688bc90ffe 0x2aba554c5890dba 0x108436a4aaf82be) (w 0x2aa42c786d10ffe 0x2cee25e89e69553 0x1b4a585c2e31615 0x2bd44fa4b819b22))))) (q (q (q (q (w 0x18c58585dd0daa 0x2d0c3ff8a0b152a 0x163c36882891792 0x2ea62c486dd04aa) (w 0x2c2a1a7c30f069d 0x169a5e3c9990766 0x854008496592ca 0x15d4167817f067e)) (q (w 0x5c29189650ae6 0x300c0e080310046 0x135c268876f040e 0xffc1fe899905c2) (w 0x135c1fd8596979b 0x47c5bb459780c6 0xc40118b4d17de 0x13741db81f7005a))) (q (q (w 0x2b4141824b0492 0x169c1cc85970802 0x18c2ee8bcd0aae 0x2ea41448af51676) (w 0x163c3688bc90ffe 0x2aa42c486dd04aa 0x8945668b7683ef 0xa0c0be81f70406)) (q (w 0x155c1db85a70732 0x2f342cb8401015a 0x2bd459d80630bba 0x2f243ff8ba90512) (w 0x1b442c486dd1552 0x4f20fbc2550b1e 0x8c29182251b32 0x5c0e0802d0062)))) (q (q (q (w 0x2f1c167876f040e 0x7dc39c84eb09a6 0x2f341db83b30b2e 0x2cec5d480630bba) (w 0x2f243ff8af50512 0x1b442c486dd1552 0x253431c41f78b1e 0x134e0b38c968733)) (q (w 0x32b226ec1651875 0x101423c45978462 0x2aa60e78b00929b 0x4bc095804701d1) (w 0x179c2f8404780e2 0x6c4474845080e3 0x6c620b815681d3 0x2a6a2f3c15d1865))) (q (q (w 0xf941a845f18a52 0x1efa1f2ca3306d6 0x2ac5a548e98482 0x81460b83609537) (w 0x1724476850e9677 0x2c8e16f8b2291db 0x2ef25a6c37b152d 0x3ec12f4ba983c2)) (q (w 0x84c3f78b3884bf 0x64410083a511ea 0x2ce45d4829c874b 0x18e23f7c1910402) (w 0x32fc108830b1306 0x15ac36f8267177a 0x18c36786850aa2 0x12cc3f782270fb2)))))))) (q (q (q (q (q (q (w 0x8043af85a91916 0x7341d286db0322 0x84418583c49307 0x1140d58525197e) (w 0x1b3c29682010ebe 0xe9436d81910fb2 0x1ff44c143a5839a 0x8d436e83a504ce)) (q (w 0xe960e687ef0322 0x142c65f85410449 0x2ce415e81910402 0xf1640d802b00b2) (w 0xf12292c99f0da5 0x14b43c043c5839e 0x12cc6ea45418db6 0x324c2ed87f70dbe))) (q (q (w 0x261c11d817d1472 0x1b741e282270322 0x1a6c1d288071ace 0x20223f7c69b191e) (w 0x6bc6a7817f03ca 0x6445dd8231191e 0x250c31c43c5878a 0x26405780590ca6)) (q (w 0xf40318a4d0d0a 0x1141d283c50322 0xf143f781cf1036 0x121436943a58d36) (w 0x177436a86e708a2 0x1e2c05783fb0d0a 0x2642e881910fee 0x2d6427d86d0878b)))) (q (q (q (w 0x16442728529078a 0x1b64262803d04aa 0x6441d284c30dba 0x252432943c58d36) (w 0x1fdc3c580af0d0a 0x151431c835f0d9e 0x2641e28c310432 0x8140168031149a)) (q (w 0xf435d88a70052 0xe94261879b0322 0xa6456943c58d36 0xa6634d83c5052a) (w 0x1fdc3c589490d09 0x18e41af86530d9e 0x8642a2802904ea 0x136c3b780311a9e))) (q (q (w 0x25ac04c879b007a 0x130c14c87bf1672 0xf1634d8191074a 0x64413b8d4f0edd) (w 0x130c14c8b3912d6 0xf1214cc69b074a 0x53a14cc299005a 0x1a1435180af0bbe)) (q (w 0x19c03186cf0fee 0x18e404c881b007a 0x130c4bd8c310432 0x64414c8201074a) (w 0x1b8431c414f8d36 0x139403380590d9e 0x131412a814f0b22 0xe9426185d105a2))))) (q (q (q (q (w 0x1a6c14c881b008a 0x1a142f786d0829f 0x1b84367806916b2 0x136c31c827d0ca6) (w 0x5fc5ef82110db6 0x53c5a587bf0482 0x206c100897b008a 0x130c2e882d10532)) (q (w 0xe9434d8191007a 0xa66033869a829f 0x2fbc4568ab31109 0x1efc32980b50296) (w 0x8c4662824b04ea 0xac013821302fe 0x18c34288d30ede 0xa6434d8191029e))) (q (q (w 0x8c45ef424b8c72 0x92c1e2cb39191e 0x2e4a125c14f0d36 0x1b441f4858111ce) (w 0x2b3c1ce86d30e52 0xf42d286e105a2 0x18e436d836f0d0a 0xfa616886e0873b)) (q (w 0x1d8c6ae839d1032 0x7e40d5822503c2 0x18c1d289950db2 0x92c36d869b029e) (w 0x1dbc31c82990d9e 0x24421cec69b0322 0x1b3c1b783a5132a 0x323c0fc824b0db6)))) (q (q (q (w 0x7e634d86390532 0x19b46c38ca90da5 0x1aec36d8c0b15e6 0xac0fc817f1612) (w 0x89c1188099004e 0xe7459c8b4b147e 0x1a1412586db06de 0xf414c86cf00c6)) (q (w 0x18e40a7869b0322 0x1b7c4a685a683f3 0x1b541bc815516e2 0x1604256424b8c72) (w 0x1b4412585dd0dbe 0x15641f486cf05c6 0x6bc0d588191672 0xf436d82251b56))) (q (q (w 0x18e40a783a50db2 0x7e4102881b03b2 0x1d9a1cec69b0322 0x160420885c9162e) (w 0x194c45d86d1016a 0x2eca1f4c0310132 0x18e41f486cf0362 0x9d432985db0dbe)) (q (w 0x5fc11887bf078a 0x206c0ec839d042e 0x53c0c881f9040a 0x12c36741b18d36) (w 0x85e0d582d883f3 0x85c1e285f10db5 0x8140ec86d9016a 0x53c0e58d5d0d76)))))) (q (q (q (q (q (w 0x6c4022881b0322 0x206210bc3a50d36 0x2ce461381af101e 0x644102881b029e) (w 0xd241f842758d36 0x1b3c3fb84b309fe 0x6ac11283e9132a 0x2ac329841104ea)) (q (w 0x6e436c8099042e 0x72c6ae820503b2 0x6c4022881b0322 0x1b442c083a50d36) (w 0x1efc4b38c26842f 0x644102881b029e 0x92c43e42758d36 0x15642ae85dd12ca))) (q (q (w 0x6ac39c86db1672 0x2d446d588d3035e 0x72c13a82170dbe 0x206c0ec814f0da2) (w 0x6440d88045040a 0xb8c0fc42178d36 0x6bc05888190d0a 0x644022820512ce)) (q (w 0x1b3c025868483f3 0x1b7c3df83e90162 0x8945a882311a5a 0x76410b81f902fe) (w 0x6c4022881b040a 0x53c34d81910c72 0x1b4c48186ce8363 0x6e40188c031176)))) (q (q (q (w 0xe9436c80591036 0x9dc0c884db0966 0x5fc0a782311672 0x1a6c10c8211042a) (w 0xaac36841d98362 0xeec13b86df03b2 0x5fc29482311672 0x86410882150db6)) (q (w 0xe9436c869b007a 0x1a6c64781b1029e 0x1aec01e85248363 0x7e61858b1e83b3) (w 0x85e208858107e1 0x2af2073c0e70cd9 0x92e29e852f0362 0x41e08481070f95))) (q (q (w 0x158a084c57d0959 0x2802155c3d9079e 0x162456742d98a22 0xe7656086dc8693) (w 0x102424b830d0699 0xc3616a87ab07e6 0xd3622a84570f99 0x17a1f4c0b7155d)) (q (w 0x17e3ac82cf05ba 0x11bc2368a5713d9 0x115e59f86dc88ab 0x36a24bc3a90da1) (w 0xd7a06dc049028e 0x159c36e4147870e 0x125e24b843e89cb 0x1f7a27dc1811345))))) (q (q (q (q (w 0x7b40d844ff81fa 0x2bc459688588a4b 0x42436d41cd839a 0x94c5d845678db2) (w 0xf5c0308bfd0712 0xe8436842538286 0x20022f7c92d1062 0x17be49685ef0bba)) (q (w 0x14b434d82530d9d 0x94e49681450a5e 0x2b3a2f8c5df1259 0x17c436d82530bde) (w 0x24b22f8c5af007a 0x6cc06f46a38bba 0x2b3a0d9c30709e6 0x17bc01e86db04a6))) (q (q (w 0xc946c682a284a7 0x5403c80210046 0xcc451584a51186 0x16ac2d686d90da6) (w 0x50c2f886bb04a6 0x177c496814507ae 0x2b7434d4253925a 0x17be2d5865e860f)) (q (w 0x34a232fc4ad0db5 0x1d9e0128bdb005e 0x1aea2f8c5f10d75 0xea444b47ab96ee) (w 0x117c28a85bc8f7f 0x28442bb847e8a2b 0x15de02c892488ff 0x16f61908a471b2d)))) (q (q (q (w 0xc843ed884d0891 0x202436e47b38f66 0x18c624f86308f97 0x8ea1dbc3b70db9) (w 0x8c436e423b8a96 0x8ce11986dc8463 0x1b722bac5750db9 0x157c36e45618ac2)) (q (w 0x158e2b186dc8abf 0x15e225ec4bd0db9 0x152c26145798a96 0x15662ac86dc8987) (w 0x1b722aec55d0db9 0x152c11c45578aae 0xef62a583bc8473 0x1b721d9c3b30db9))) (q (q (w 0x152c1df43b5876a 0x8d611a86dc877f 0x201a2b9c5730db9 0x152c3fe47db8a96) (w 0x18862a586208fdf 0x13023fec8ad0db9 0x23ac36e44c18a96 0x202646886dc900f)) (q (w 0x1b7240cc9630db9 0x1ec436e484d924e 0x21664be86dc8f63 0x280a44bca110db9) (w 0x8a78a96 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943730269941452245670600162125537294),(1,26642366470),(2,1188999232510689289),(4,9150404799262922383391),(7,807172572689278726433099333704),(8,1080987069898670224),(11,1094496220117393614),(12,1121499123834839191),(30,63),(31,72845455256526777952116878),(33,126456119107681),(35,14351832619318312615953),(38,36876406926321044676796433),(42,8929264581400738447502),(47,7933054828629254725777),(53,1080993118353318058),(56,17783996422),(65,114363102126230),(69,3431468238265322266630),(73,136354878382177),(79,100065759387671),(82,213858702843927),(94,220377507796802436481744510990),(95,1085463728202440849),(96,842273197286178931),(99,6494033124652429222030),(100,517974436394754110),(105,4501523517975895973914),(109,265738218618724369),(114,8043618172539943247899),(115,85768014356507),(116,4442367671264627556832459066957838),(129,544759510679549847462653173908),(131,544998779045257243),(132,544998784414605374),(133,2914864812663677116442),(135,1080977166776893472),(137,69521389070625237620080840),(138,67706339863979995392180257),(141,1117019165250486383),(146,8929210523360460988575),(148,36876185511350615042121759),(149,279240771163602966),(150,279240771163602958),(151,279240771163570190),(152,279240221072211982),(153,70730646913613845308473515),(154,6715024718229082996767),(155,6715299453202066006103),(156,720663361889681553),(162,86871888822305),(163,1085491219147604110),(166,3579060206901097914393),(167,133056410607662),(170,123159195025441),(171,436897547668365329),(187,222104838832168),(193,3800263492206267260946),(195,73450914547249491540689039),(196,797195961876471822),(202,126455515504777),(205,7489927596308643373082),(206,128658297176175),(207,396364601467789343),(216,15503646766),(217,614090803631881119930512515220),(219,549505682576826430),(230,1058448728514576526),(233,8855473096552765898814),(235,711654513233231905),(236,981886975428706318),(237,133603213631566),(238,711634168174010400),(239,1058470170803470504),(241,130307833028780),(243,72543592795042589885022240),(245,29319808824923429026398239),(248,594273484366512391468930646047),(251,6457076563563996700704),(252,8375736107266084790314),(263,4132304886632550826000),(267,544983388365463574),(269,4501442453181932240922),(271,131953543487662),(272,8966135553199758074039),(273,132505849684113),(277,1080990366889271354),(280,100617462112370),(281,102816485367922),(282,102816619585650),(284,100067639189619),(285,102266662445171),(287,1089973375009251358),(290,66497783087353573571510412),(291,616567288136468207895427080342),(293,12281847919),(294,9150679559526753444023),(297,133601267253281),(303,118210050842783),(307,1121499123901980838),(311,968375087236792473),(313,571996609764109536384212213782),(314,1040432129304018990),(319,8671005645374336917646),(323,986401031759044762),(325,1080943080708104230),(327,549472143847866394),(328,481918149437284378),(329,4501523500381562552346),(331,8265069145375096692753),(332,13892706350),(335,136355683680375),(341,133605495578802),(346,544998783004925981),(347,74962330121229603585056975),(349,74962366987671961165291689),(350,101716571013289),(351,409860003831472142),(352,463901001343385614),(353,391843957598109727),(355,36272091640008665385730100),(361,10469777501),(364,130300249006172),(365,9187568539678377894089),(376,842273196212346995),(377,3948040130970779901969),(379,8855491084562996314142),(380,131957033328807),(384,2039920),(385,1094502817254269082),(387,1058448728715903022),(390,19608344257928878710691057739126456326),(392,3911088088881178435656),(403,1053962173599563979),(404,8929264586899236511901),(408,133606435152015),(413,302090920856209824533436432410),(414,5312941542245918826518),(417,531473140380483654),(420,549502383840280631),(422,1747449987975569480),(423,356562701026769150240463708174),(424,495439944778039310),(425,495439394686681102),(426,2287607951916737445905),(428,129204361674911),(443,13893034107),(449,1013431426757615773),(450,932355637073027214),(455,72845344589573134576918664),(460,648571678762852384),(461,1080981022584717456),(462,1058472919313989746),(463,8855419053355559501905),(464,15100469335),(466,129208119910446),(470,517961790601289747),(473,118211795902578),(474,120410819158130),(475,120410953375858),(477,1917051),(478,119860996235379),(479,119861130453107),(481,132506923163803),(482,8966203114338980913327),(485,549504033309048879),(490,53332220182560),(491,86871888756769),(493,15436791927),(494,9187573050422951600297),(495,73752592536779443454320793),(496,247715023680618510),(497,29319845736439718850330655),(498,279807697917595551329597710350),(499,4868357728519133859144001338818602),(500,7896026206101581267089),(501,549489738181591066),(502,396364601467912214),(503,531473140380483606),(504,531473140380385302),(505,531472590289027094),(506,581900130225916991576710963214),(530,8670902060383414247575),(533,123709622419609),(535,136354877882478),(536,1080987069696835665),(537,9150593986187843231944),(538,1008925627905581208),(539,1085494516071653521),(540,963884131993116827),(541,35666890756857258307739673),(542,549489738181656650),(543,549489738181656602),(544,53332488683600),(545,549489187821797402),(549,63174011752077851649384494),(554,75264598429083513623601309),(555,1017933926738837618),(571,64878904459326),(572,508960090112655377),(575,9150679564477508763829),(576,74961001577306090384318496),(577,4501537040870077489214),(578,3579078210303484485654),(579,132505044115611),(580,481935193209544730),(581,517963990832963654),(582,463918595744325646),(583,15089828499549002653710),(584,1053965472737747040),(587,7895755965930320650266),(588,50583642456138),(589,66528171900990),(590,549499633517707319),(591,53331682918429),(592,63229301415995),(593,819718358127042586),(595,123709286916303),(597,4868357728522676066379758568325216),(598,64878770217022),(603,222108463186019),(605,213862662881379),(606,129208120270962),(608,15436898419),(609,15705333875),(611,8892317028064202793105),(612,129206509420719),(614,968388282986971311),(615,4501523521274699767834),(617,1013406134097363089),(618,123157785567328),(620,1080990919330308294),(621,9150666051479267647654),(622,1013410532143874201),(626,124258908258418),(631,123157852938333),(632,70428415436174596618125454),(635,35667591841229448464261202),(636,63229100089406),(637,6161743977814304374806),(638,932341340938920081),(639,120408268603551),(640,1094503917571219660),(643,1080993118353334442),(644,123155772473377),(650,549502933797658701),(651,8043483010116975058958),(652,33853944816845430664527916),(655,114905475416096),(656,8855504637145870639246),(658,15503646895),(672,1080928789473124411),(673,132506923425967),(675,517946396499173398),(678,113813212414094),(681,64878568759358),(683,134705409843314),(684,134705409581170),(685,129758144102575),(686,124808731189362),(687,134155586912370),(688,134155586650226),(689,134154512908402),(690,126452025376855),(691,1080992561550483518),(694,74962367014719950362837190),(695,9150688574425945243852),(696,121510599155912),(697,136905641074802),(698,136905640812658),(699,7453272829182474403985),(700,134704402956403),(701,1117026313418735794),(713,1049405241550602328),(714,1103448437078949944),(715,8966135553199758041269),(716,1090003059340124272),(719,64878367334462),(720,1116946039740956704),(722,131957033476281),(728,128655343706227),(729,8634112150076065235006),(731,3948013091778883608607),(732,517946946456313882),(734,986403781008228509),(735,131957099716687),(736,963885227343355936),(738,123709085573136),(740,932356186829086879),(741,539798078599153370196915511318),(743,508960090313981969),(744,1040455772025577647),(745,1058459723630903455),(746,1085496717980688557),(747,114905475407904),(748,64878770217019),(753,26105495558),(754,62129588371516),(755,96217939026073),(756,168778524885032),(757,1823983689688825871),(758,27447672838),(759,128653062004760),(760,102265185861665),(761,62871558931738411075223692),(763,3318049),(764,9150593984536695742522),(765,684613670324011040),(766,126458200187035),(767,3187015),(768,1013431426891784399),(769,7785332210516859183202),(772,465513817596995778698006904906),(773,1040455772025569327),(774,4206118888923669422086),(775,391843406298734618),(776,378344154972962822),(777,8965919310588319866906),(778,1837521980254511180),(779,74962034874220488720056367),(780,3763487111394866905094),(781,436896998114123801),(782,3911061066183835009030),(783,9150593954297777414240),(784,129757607059571),(786,990912325283471514),(787,120410416078998),(788,3579024168757156331537),(789,396364600662482975),(790,896269657999597593),(791,5608458770086332391440),(792,5756032722675404374032),(797,436899197002973213),(798,1117010364996706320),(799,65893320006336896987029526),(805,15705358447),(806,136351656657006),(807,963870386016215063),(810,968376734893449369),(811,481935193209790493),(812,8043600154838469697559),(814,9150621011629736509529),(815,131949315055678),(816,927837191353401366),(817,120409074057391),(824,123155504037921),(825,8929282580404407361690),(830,13960339627),(835,8043708259925788049435),(836,986388934446801049),(842,65893320060388338852683798),(844,6715398548333900587023),(846,1053965469784858720),(847,131956831797359),(848,131957100232815),(849,136899802136609),(853,126458199982199),(859,549505682375499838),(863,360331405596942367),(869,72543814300120751429386270),(880,508950193299922958),(883,123155906756641),(885,8855364983772758269967),(886,8634112177563386011744),(888,1117012568717582426),(889,1117015867252736089),(890,1035945575999725768),(893,8966131047950527881366),(894,136355683942519),(899,16242131067),(904,74962330049164858022953020),(906,1053965465556934752),(907,517946946456272922),(908,1089991520709853371),(910,53332219789341),(911,73148646198806553027231806),(913,111613048217770),(915,8634058124472722538522),(916,1094495120471548102),(917,95667176218673),(918,131956832059503),(919,14832836817),(920,113813011112078),(921,8264852964345907511326),(922,1058459725644046478),(923,1058459725644292241),(924,1121523314097250473),(925,8264979067335235330075),(926,1094503917638443206),(927,129758144315535),(928,119311441690777),(929,1099011914909573335),(930,7600770189235021234214),(931,120960977592479),(932,963870386419859479),(933,1058466323519676623),(934,9150666051479267770566),(935,1094495670428688586),(936,119311240405195),(937,977397681265098894),(938,116562125742280),(939,1040449725382910150),(940,116562259992721),(941,39216931939441972540383522010923368584),(942,1035945575932575886),(943,1058448728514674830),(944,130307833176253),(945,1094478076094898346),(946,4464643554371925893176),(947,557139516310153269815631093905),(948,508960089508675613),(949,3947959048583220944910),(950,12550791327),(951,11812593830),(952,128657491705979),(953,136354878636151),(954,131957100691567),(955,391843406298734606),(956,136351656632407),(957,136353804632183),(958,136354878374007),(959,120960977592518),(960,64878904459323),(961,74961333632214064328998944),(962,16242098299),(963,517962341498273814),(964,1013397337400287374),(965,968374535870169230),(966,118211527385238),(967,990912328102273181),(968,1094495120403980431),(969,128104850071694),(970,93469629595694),(971,702593979610554382),(972,102266998014131),(973,1044962122311065775),(974,1013428124397068441),(975,968361891486449817),(976,932341340871843994),(977,123709622509772),(978,14631256187),(979,86322065391674),(980,1040449725382910154),(981,1080992568060625052),(982,136355885252797),(983,87971601793169),(984,842273746773524594),(985,123709756727503),(986,1117005969500332110),(987,129207314825403),(988,14362787959),(989,963870386419589150),(990,11745468561),(991,36876702141800012065759319),(992,9150593984536427307062),(993,1117015867252465760),(994,113810192195741),(995,113812004143263),(996,932341891634380959),(997,1062978720179241074),(998,213310893555784),(999,1117010367815278650),(1000,1117010365936230430),(1001,1116992773750186014),(1002,1080977170870689822),(1003,16107815023),(1004,113811198918822),(1005,14362271859),(1006,120960977592474),(1007,96218006151322),(1008,87971601793070),(1009,1094506666081763439),(1010,1035951071812313184),(1011,1094477526070542490),(1012,12617998514),(1013,1094492919501873311),(1014,10671480910),(1015,16643973235),(1016,96217939001494),(1017,101716906573991),(1018,1058442131310518414),(1019,1040455773099507878),(1020,4464643538427195088921),(1021,932341340804694166),(1022,986406529451376754),(1023,16643973175),(1024,16644489335),(1025,549502383840256055),(1026,8855364983774905753642),(1027,1017928977057505394),(1028,1017933926604423282),(1029,128655075270710),(1030,968388282987126926),(1031,896281202939060246),(1032,14832607381),(1033,13960339654),(1034,10469482555),(1035,1080992564033478686),(1036,1117016966630621298),(1037,1040432130981970062),(1038,1040443126635159694),(1039,7896143326083057901743),(1040,134706416533715),(1041,79167052046361),(1042,130304812941468),(1043,13825335343),(1044,13825851503),(1045,1008854150655770649),(1046,132502896590993),(1047,4462667441652123926058495919726737),(1048,968374535803076641),(1049,8188248174),(1050,113812004274351),(1051,4353895519991332724758),(1052,15705260155),(1053,1117019162029252638),(1054,1053965465556877359),(1055,123159933321309),(1056,544757696257672149703024877713),(1057,129206173802669),(1058,131957301846188),(1059,1080987070167130256),(1060,5973401625),(1061,102266997989527),(1062,1058448729051447410),(1063,792727553399988360),(1064,986375740105891990),(1065,968361341596418201),(1066,136351858475181),(1067,995399433578709153),(1068,1121511768218574962),(1069,549502933797789788),(1070,14765744338),(1071,968387731620356250),(1072,74961444524348241982791712),(1073,4501514521223344242730),(1074,113812742193233),(1075,102816753819802),(1076,33249407921889691792883726),(1077,8855495622802609111210),(1078,72543814313632103021019278),(1079,1116979576859156510),(1080,55616786528941771532173456),(1081,544998782937817117),(1082,1094477526070411414),(1083,299617156619161784526542594073),(1084,8265127745504016564378),(1085,4169428061659701960721),(1086,119311374598343),(1087,132505379938511),(1088,72544183234939548357591066),(1089,126458200178759),(1090,981870482821472270),(1091,15772434587),(1092,1058466322848465038),(1093,15772434575),(1094,463901001410535438),(1095,114363102503057),(1096,4353683833214512390169),(1097,103915594293390),(1098,96218677321870),(1099,9150643533480191475826),(1100,96218408771726),(1101,8965964399368870363290),(1102,6899906535768945041562),(1103,120960977551519),(1104,113812742299790),(1105,136349642858551),(1106,5571448169104866164774),(1107,8043753311868605218931),(1108,13893197914),(1109,121510666354899),(1111,1067469673812541582),(1112,1094495120471548054),(1113,972895730905194646),(1114,1013428127551529110),(1115,66800678634040638034854036),(1116,1013431422864801934),(1117,1040449725315760270),(1118,842269349196808334),(1119,13960339611),(1120,968390482010407111),(1121,123709890977992),(1122,968388282987135177),(1123,4280162589091381600311),(1124,995413729243439254),(1125,133605831188693),(1126,936862535503962271),(1127,118211594494102),(1129,132503433502889),(1130,74959009157764261116952598),(1131,131953543487632),(1132,1058466322915647686),(1133,39881302521181481559271841915175305356),(1134,120410617782426),(1135,130300316123228),(1136,102261762416683),(1137,129755929460842),(1138,14698111006),(1140,8523229028602338467990),(1142,599234011043888282374350626975),(1143,6494033124652630605969),(1144,27506161805062804009533446),(1145,127007620407462),(1146,1085494515534741673),(1147,2393609092689340831520927024373787),(1148,73752592532275843088703636),(1149,62871485144761566481203340),(1150,72543814259587258091184289),(1151,644071377401937999),(1152,8597218666330316988586),(1154,1089991520709894331),(1155,128651048697903),(1156,508960090381090833),(1157,66497783078335928956305556),(1158,1040449725517127830),(1159,53332421459994),(1161,1099011914909311159),(1162,990912325283471517),(1163,2287607951916737413137),(1164,842273747780321437),(1165,8523382168583667310797),(1166,896276804355612686),(1167,8523382166934332252302),(1168,103366643761295),(1169,8117288054694580748433),(1172,1085494518957400233),(1173,98967926202513),(1174,123155906789409),(1175,126457663250569),(1176,72846304045475188767637681),(1177,1040449725517127703),(1178,126455716888743),(1179,532374064255357168497080418354),(1180,549502933462163547),(1181,118208171548817),(1182,7919747131),(1183,113810125045910),(1184,113813011087519),(1186,10671480878),(1187,995413729243398294),(1189,8301998703555919470743),(1191,50031738896413),(1192,128655343665199),(1193,8486475169637500305608),(1194,644048833722179606),(1195,120410550632591),(1196,8486331036855090659496),(1197,5608458770086198108192),(1198,1035947773277429850),(1199,414381199000559647),(1200,6826119563322598949017),(1202,616567893005278442977163165847),(1203,100617193595030),(1204,1080993118353580234),(1206,1121523315976364201),(1207,1121529913046130869),(1208,8560329705974331457736),(1209,129207784571087),(1210,64878367195183),(1211,531485235679551550),(1212,2914864813214439653390),(1215,614085967264501865862003212471),(1216,8080516178031825715357),(1218,113812742430862),(1219,8929061901823307538601),(1220,120410617757883),(1221,594280740356733602934993903648),(1222,113810057953313),(1223,114905475383328),(1224,15839617250),(1225,4169446089253156413457),(1226,15705161839),(1227,8670983144970466771151),(1228,1040450275608510671),(1229,4239479217460481894408915371786376),(1230,10671595536),(1231,3357586677029708939278),(1232,409860003831472150),(1234,71032878224385271357874344),(1235,355810211166109718),(1236,53332421574688),(1237,3578947591070816616470),(1238,549492486960726042),(1239,129205167079583),(1240,68614325631402508985647258),(1241,133605831123122),(1242,7674777867757506666632),(1243,1842020078430904326),(1244,224855966605335),(1245,436899747497443360),(1246,119857237205085),(1247,481935193209561117),(1248,1035941726299537583),(1249,66498742218954119836795020),(1250,1022379245001465935),(1251,133603280773303),(1252,549504033309188158),(1253,584374197137547163711541747852),(1254,508960090381475872),(1255,1085484072322023622),(1256,8375371313497647243346),(1257,481935743771099215),(1258,542264285204920222572702072854),(1259,1035927979517992976),(1260,544983389170819097),(1261,1080993118353596618),(1262,8966198612941531087050),(1263,72541378852442287974334478),(1264,72544293924472767756083348),(1265,7896026206101379940494),(1266,1785979),(1267,15772434607),(1268,981897976048525344),(1269,120407261962385),(1270,73450766923757856256327884),(1271,481935193277063238),(1272,698105774689484831),(1273,1085495068377850032),(1274,1080983771161567264),(1275,517964540790104138),(1276,8486475169637500330190),(1277,1117024664621220021),(1278,972895731106177177),(1279,7859263322892843270280),(1280,66528171884636),(1282,1085494518957662409),(1283,2393606602300344450786627206430726),(1284,8375371313497647243314),(1285,1121523315976626377),(1286,8966203116541158547657),(1287,2914833287466285522969),(1289,1094504467595583690),(1290,1040450275608436886),(1291,972895730301067417),(1292,123709756268689),(1293,1085496717980950733),(1294,120960977551517),(1295,129207382007965),(1296,118761685434439),(1297,119311038160928),(1298,4464630041924447461405),(1299,1094503916765896861),(1300,129207382007967),(1301,129207382007995),(1302,129207784521915),(1303,129207784669403),(1304,127008761258150),(1305,508960090113040416),(1306,8855446081008154804368),(1307,1035919732711039073),(1308,8855495597511828373670),(1309,129205234262173),(1310,73148535495876896238436553),(1311,1094477526137757862),(1312,534854176828936409132123234440),(1313,132505379938449),(1314,67707963312575267686416417),(1315,121510733349021),(1316,1022376496222134319),(1317,8560329705972183711912),(1318,1089973376687325334),(1319,69519064046692840702722062),(1320,1121523315238314134),(1321,1040449725315334286),(1322,1085496717980852429),(1323,136903762043084),(1324,65892065416077300864385055),(1325,136903761952921),(1326,1121524412870746278),(1327,65288746528717261354746001),(1328,544988887400505376),(1329,130306826453197),(1330,5571353593511147724826),(1331,8265069173412978876431),(1332,1094478076094898330),(1333,1121529911972421813),(1334,9003105606939157643476),(1335,8560329690579020923048),(1336,83566574952471),(1337,1044962122311327951),(1338,819742003800834062),(1339,113813011087505),(1340,127008023118031),(1341,87971601817742),(1342,8966135536155247419546),(1343,986399382491603098),(1344,1058472920455176334),(1345,1094503916833038551),(1346,136355684073591),(1347,8855473050373008637999),(1348,1080993116742566029),(1349,119303521919008),(1350,1094503916765667511),(1351,129206576603278),(1352,129206576603281),(1353,1121529913046376658),(1354,1121529913046393045),(1355,1058460275534569670),(1356,1085485721589465289),(1357,8523224525002308313241),(1358,549504032906371119),(1359,113812742340767),(1360,3357699267022003896351),(1361,119857371635742),(1362,65289816399338940839149704),(1363,132505581248713),(1364,1058472368484507790),(1365,544998784078979163),(1366,133055538471123),(1368,129207784562863),(1370,120410416423054),(1371,517963990832963606),(1372,549502932321009693),(1373,972895731106570441),(1374,16108011631),(1375,129207784661199),(1377,824246703410585742),(1378,126457662529583),(1379,932333094467453073),(1380,436899747228549145),(1381,614085967227473207596107087904),(1382,10671595665),(1383,67078129041470),(1384,129758144356527),(1385,103366643802266),(1386,601708682897674255939212263575),(1387,1013428126947156118),(1388,74960116147105199498666038),(1389,4353949565386219896854),(1391,1094503917571096746),(1392,436896997979717657),(1393,129205167079578),(1394,102266796204086),(1395,136351656902713),(1396,851283145454321821),(1397,103916399558813),(1398,1824007878944710662),(1399,123709890822301),(1400,102816485294234),(1402,16174211127),(1403,4464621025927757422624),(1404,1058449279075868826),(1405,1089991520709853338),(1406,113813011087535),(1407,119861331804371),(1408,1035927981598785678),(1409,124807925784691),(1410,129207784317098),(1411,1085463728604979342),(1413,8523364152535823220878),(1414,8855148803289835233310),(1415,62871780463769990797197343),(1416,1121529913046163637),(1417,120410416414877),(1418,1523835),(1420,1040448076048335047),(1421,1008893188419747873),(1422,73450914556265487358607560),(1424,986407629500309702),(1425,1085494517682487497),(1426,8744815161109802246344),(1427,121509928083611),(1428,9187573049875075080398),(1429,103915862761628),(1430,1058448728514699406),(1431,986402131404865678),(1432,120410416210079),(1433,1008923428546551952),(1434,1094498968359354550),(1435,1035927981598662798),(1436,1040432681274720431),(1437,70427603770432002836521102),(1438,1035946125889749142),(1440,1094498968963571893),(1441,8966135553749580988598),(1442,1089973926376104090),(1443,8523373161384681005215),(1444,1080990365077692527),(1445,1040432681274695830),(1446,1058469621383405766),(1447,109412682432649),(1449,1040455772025569454),(1450,65289853522526062886723734),(1451,131957301944492),(1452,1040455773166624934),(1453,129205234262175),(1454,8006819269330750095513),(1455,8523413693780991590574),(1456,8929260061856581927062),(1457,1085496716839960746),(1458,1085496716839960731),(1459,977399330801049742),(1460,16175120567),(1461,616567892894588971334980010152),(1462,1067464173972308110),(1463,8855495625550381531290),(1464,544988887064903712),(1465,1049458018310078580),(1466,120410416038030),(1468,569514684466311556304588169298),(1469,8486511180284925698087),(1470,131955220553809),(1471,126458401571015),(1472,981846847683944480),(1473,129207784546474),(1474,711647911263723535),(1475,8855274878243026100282),(1476,896281202939060306),(1477,211686776753012750),(1478,119853277708320),(1479,4501523517975896342554),(1480,133606435250331),(1481,123155906691105),(1482,1085496717980573866),(1483,981902378725728346),(1484,1121530461661241528),(1485,113260301246479),(1486,986391134678106271),(1487,96768768688283),(1488,1008893738108059706),(1489,72543149947084032161734698),(1490,846779546095444138),(1491,8486322025807343861928),(1493,129206643695786),(1494,1117016964818419826),(1495,65893320060420780015976506),(1497,1974368),(1498,123705662242846),(1499,481938492550144026),(1500,1080992568865407094),(1501,1094503917638443174),(1502,842274846889312426),(1503,12483739711),(1504,8855446079355061403737),(1505,7969808679346279465096),(1506,927803652155596832),(1507,73450766910246507081433230),(1508,15436013623),(1509,1117021365079556206),(1511,1008926173902381086),(1512,121510666248348),(1513,579403695456708548906711236634),(1514,15436529783),(1515,896260311613825055),(1516,7969961829223346978968),(1517,123709286916241),(1518,927767363909312534),(1519,132503232192687),(1520,8043618185727237677083),(1521,1085496717980590253),(1522,990912328639144093),(1523,927828387811295254),(1525,8523233530552564129959),(1526,1121523315976298665),(1527,8966113033551817031834),(1528,614090803558139179633424580776),(1529,9150679559526484951190),(1530,132501755133982),(1531,6863017556719449718934),(1532,8892398125847945208020),(1533,1058466322915647630),(1534,1013423729169260689),(1535,102265185591326),(1536,1117015863091470423),(1537,133605361377451),(1538,436899197137412125),(1539,7896134288640320413774),(1540,1094492921246458006),(1541,32438948716573),(1542,65288783476248604570755208),(1543,53332421509152),(1544,481935193277063182),(1545,8265132239754842243105),(1546,1058466322848104590),(1548,995357646565670929),(1549,129204428857489),(1550,8154447287659701821638),(1556,549472143847800858),(1558,11812593819),(1559,85768416796697),(1560,9150666051479267508390),(1561,96218006151325),(1562,128658296397871),(1564,129208053096635),(1565,824246703410593945),(1566,121504155983932),(1568,1053967119656853683),(1571,1062942976655351883),(1572,1058472370632253582),(1573,486447588594638895),(1574,8634098664021563957402),(1575,3948017612972643278879),(1577,355810211233259542),(1581,3579078210304491118609),(1582,1094495120403939478),(1583,1094495120404390089),(1585,1094498966815842487),(1590,131951059410991),(1591,128656685785135),(1593,508965588342104111),(1598,968374535937319057),(1600,644064778452729887),(1601,87971601760401),(1602,129207784661167),(1603,1058470169864003759),(1604,788217906391654545),(1605,1080993118353318063),(1607,127005875372207),(1609,1058472919918108847),(1610,114363102445583),(1612,968361341596409889),(1614,113811266068650),(1615,53332488683552),(1616,8966176092743230144678),(1617,1080993118353457324),(1618,132506923425937),(1622,1094498968896454834),(1623,549471593487900698),(1626,1058460275534569614),(1627,33248374904214966652682271),(1628,131957100494959),(1629,851243555451494426),(1631,129206173704365),(1633,977343248056573984),(1634,103916131229862),(1635,8929061902373466005673),(1636,3357573164031870754841),(1638,131956026073200),(1639,1117012562409168989),(1640,9150593986731289804832),(1641,103366643802269),(1643,842273747042107549),(1644,113811198918825),(1645,16242262139),(1647,123160135155913),(1649,1008919573678522415),(1650,644062579161038879),(1651,53332488618016),(1654,67706560945655459191447566),(1655,126456051982423),(1656,8154384211972057055372),(1658,842269349196734606),(1659,118208171581593),(1660,824254950418817166),(1661,819702963084976154),(1662,819741999438757914),(1665,131955220668463),(1666,129758144454826),(1667,113259361722383),(1669,981863890114289680),(1670,8855419025868774957083),(1672,8043492032711204724768),(1673,3357573159633824243729),(1674,981817156507525134),(1675,8043744286519219970071),(1677,103366643785882),(1678,544988887333396512),(1679,134702188298408),(1680,1094506666081501295),(1683,584374197137547170308611612812),(1685,66196547657538609962229900),(1686,1094492919233421465),(1687,7674566196924947480712),(1689,941311152100073486),(1691,75263491412736369298186390),(1692,100615985537177),(1693,1053962166686457949),(1697,981847946591658006),(1698,123705729720470),(1700,86871888371745),(1702,12483256435),(1703,98967926169768),(1704,819742001586921502),(1705,126456051982451),(1706,36573806509518714615291935),(1708,7600896314764337471503),(1709,74962256293718160368320680),(1710,15704998011),(1711,128653464657950),(1712,4501487472134567878682),(1713,8855495615104014434446),(1714,74962256293718162583183510),(1716,1116994974384054330),(1717,119856432111632),(1718,126458467934310),(1719,1058472370632253615),(1722,15436726383),(1723,16644882551),(1724,1117019163908300858),(1725,1094503917571096749),(1728,1117024663345487984),(1735,131948576735292),(1737,119861330845728),(1738,1089997567486255182),(1741,9150422816962517073970),(1742,114363102445713),(1743,129206509420689),(1744,1040450275608486038),(1749,1040455771018895529),(1752,8486322008206566809616),(1753,129206576603295),(1754,1040449725315408022),(1755,1094495120403980438),(1757,67707889516557680544833558),(1759,824257699667894444),(1760,4169428079254035374094),(1761,8633913958155342544954),(1762,4169428079254035619857),(1763,8634040080387332194393),(1765,1035951073422860384),(1770,4501550554418946785330),(1771,680086977596620831),(1774,1094495120404119727),(1775,4169428084752130891790),(1777,79171347030041),(1782,131957167612079),(1785,1058472370632253585),(1787,16644964449),(1788,87421510402193),(1790,6752314571529672384654),(1796,56825306493165181198278796),(1797,842260002139545633),(1799,136351925100664),(1801,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b72456ca0d0db9 0x232c36e473d8e7a 0x23464d986dc9197 0x1b72473ca950db9) (w 0x1ca436e48eb9426 0x240e53686dc8e53 0xb6a2b6c56d0db9 0x2d0c36e42db8a96)) (q (w 0x24962a58b609223 0x2932493cb410db9 0x277436e49438a96 0x253658886dc9293) (w 0x1b724b1c54b1689 0x15ec36e424d849a 0x25ae58e86dc8af7 0x16623a1c7430db9))) (q (q (w 0x244c36e45998a96 0x1d8e3b186dc9227 0x1b724bdca3f0db9 0x29ac36e42bb8576) (w 0x260e59a86dc92fb 0x1b724d1cc030db9 0x22c436e49b394fa 0xc0e18186dc9163)) (q (w 0x1b724eecc5f0db9 0x318c36e4a0398ba 0x25be4b786dc941b 0x1b72508ccad0db9) (w 0x2fcc36e4a1395be 0x293669686dc947f 0x1bf2535cd210db9 0x35ec36e46fd8a96)))) (q (q (q (w 0x29f62a58a8494db 0x365215bc54b056d 0x152c3884a858a96 0x1e162a587848e23) (w 0x331a54acdb70db9 0x1bec36e4aaf8a96 0x8fe2a5823e8df7 0x492559cddd0db9)) (q (w 0x1fac36e41258a96 0x1c662a587188fd7 0xa7a482c54b1209 0x5c36e429f8a96) (w 0x1d3e3a786dc802f 0x1b724e3c9c70db9 0x27b436e489b9136 0x1f9e3f386dc93db))) (q (q (w 0x91a4c3c54b130d 0x2eec36e42478a96 0x29a653486dc9583 0x1b72339c54b0ce5) (w 0xf7436e41db83b6 0x184e30986dc87bb 0x2ab243ac8750db9 0x152c3834aad8a96)) (q (w 0x2b762a58cda8e0f 0x208202ac54b00a9 0x2a4c36e48218a96 0x2b7e2a58afa9527) (w 0x1b72541ca830db9 0x152c51e4af397de 0x1c7e2a5871e947b 0x1b72513ca270db9))))) (q (q (q (q (w 0x140436e45978b2e 0x2bee5c886dc8a03 0x1b72198c3310db9 0x259436e4ad595aa) (w 0x2c265e386dc92cb 0x1b72546ca8d0db9 0x2ca436e4b119812 0x88611086dc962f)) (q (w 0x1b723c8c7910db9 0x152c4764187830e 0xca62a5832891db 0x1b720a7c54b029d) (w 0x328436e43c5878a 0xaae15586dc8a97 0x1b7222ac4550db9 0x1f8c36e425384a6))) (q (q (w 0x11fe23f86dc8fc7 0x1a1435d85b70db1 0x161456745b78da6 0x197e32f86d88dbb) (w 0x1aec2d78bbf159d 0x112c36a4b1d8eda 0x22ec54f8387005e 0x2c744ca84cd05c6)) (q (w 0x1db45df81ed0cbe 0x1db435d81f700c6 0x1b4c4a7866c8897 0x8a43f880fd01de) (w 0x8a4452876d0d76 0x6043b686bb03ee 0x12f44f344cd86b2 0x1db45df844b099a)))) (q (q (q (w 0x13360318aa88897 0x1f2232fc0ef0fe1 0x1fc603488bb0062 0x1a6a452c707159d) (w 0x195c3364aa98a6a 0x2c7636c86cf0caf 0x19fe3898c050cfd 0x1ad222dc45b14c1)) (q (w 0x219258fc6b30a52 0x161c5674865808a 0x2cd602881309653 0x1b42232c4650569) (w 0x161c4524b299652 0x2d060688078967f 0xaca5a1cbdb0961 0x9241424b4583c2))) (q (q (w 0x11de01e8476850b 0x292a5a8c46b002d 0xc643c74b619916 0x2dde25e8c8a8f1f) (w 0xd7c59d81e30a91 0x2b3a0f1c0610716 0x1ddc36844918922 0x2e460e08c9c9677)) (q (w 0x6fe0bc81bf174d 0x200a073c0e70da5 0x30bc36a4ba98a5e 0x1f6c4524bb18ca6) (w 0xf412f87e70e32 0x20ca38cc0fb0a76 0x2eee34d88a58a76 0xac0608a130775)))))) (q (q (q (q (q (w 0xd3c3694bbf8052 0x1ee450987910db2 0x3ec5df8bbb0b12 0xa402b87190d4e) (w 0x1fb4031869b0056 0x223436b434f808a 0x31b438c86a7069e 0x1a6c02b802b0052)) (q (w 0x11429e80630fda 0x3e1d4800e869f 0x5fa38ccb5f1aa5 0x347437747918f26) (w 0x327a371c6e30dca 0x15ac46347938de6 0x1b9660386e4977f 0x1c4a317c62f0c81))) (q (q (w 0x159c36f4bc7999e 0x2b7401e8b28979b 0x2fa618787089653 0x2f924fec42313f9) (w 0x16c5c94be588d6 0x76c48283be97df 0x1d544e74bf38682 0x1d646ce4755954e)) (q (w 0x16c3ac835c954f 0x300e01e895486bb 0x26425386e71715 0x1a6c1ad8045015e) (w 0xf5a5c5c68500ce 0x4bc602c1430232 0x26401e8027003e 0xf4c022868514ee)))) (q (q (q (w 0x2e2e1b18b8b079e 0x301e0ed826714f9 0xcf2604c3231869 0x208c329433d807a) (w 0x1544798b089047 0x2bc411833c80ab 0x129a19ec0990d0a 0x182408f817307a6)) (q (w 0x110c21e80e508a6 0x1b4c304c3770746 0x5fa60bc2a50536 0x35e44498c1f92de) (w 0x20cc30486c50b0a 0x18261bb88231342 0x24c48c85df0e21 0x224c2d3817f044a))) (q (q (w 0x18240ed829b1042 0x13c40128c170da6 0x98c25f836119b2 0x206c101820704ca) (w 0xc841918031005e 0x2bc19e869b07ee 0x2643428b8b0616 0x1c54385429b8682)) (q (w 0x176c304c09309e3 0x206c14d8775070e 0xcf434d83230062 0x2e2c0158b8b06c2) (w 0x1b142c283ca8537 0x2684369433d8d92 0x98404c82a3067a 0x15434d83b30dce))))) (q (q (q (q (w 0x81c1c487590716 0x1a141bb803d06c2 0x16c13180af07ee 0x2e2c01783210536) (w 0x1b12130cb8b0062 0x161460387011342 0x81c02a869f159e 0xddc04c8341007a)) (q (w 0x1b0a131c3b307ee 0x1b4c4d0843d08b2 0x26413182650546 0xe2c37383770746) (w 0x1a141b083890eb2 0x16c130830b015e 0xbc01883210536 0x325409742619716))) (q (q (w 0xa6e235877e84c7 0x263414d8bef06c5 0x228408c433d8642 0x50c5f78b93006a) (w 0x7c602443d84a6 0xbc08c4701804e 0x1c041b14711804a 0x1c4421e84b10712)) (q (w 0xefc1e9814304a6 0xcf457f88ab0772 0x10f61328a10867b 0xefc40d8207097e) (w 0xac018832304c2 0x1c440b4863e8e03 0xf4380869b0d2a 0x1a1405a833d0132)))) (q (q (q (w 0x2fcc1dc83d31156 0x29dc31f470184c2 0xd8a38acafd0d36 0x1c0438a477f92aa) (w 0x98419e809917e6 0xf43bf47018d0a 0x984342833d0132 0x2cba130c7010642)) (q (w 0x111e22383211806 0xbd417d89b51725 0x50c4c68b1308d6 0x94c0954447888e) (w 0x111c22780e101ee 0xfca223c321007a 0x26436884470b0e 0xfec16886850746))) (q (q (w 0x5a4491470184c2 0x5a40ed869482d3 0xd0401e812b01c2 0x1c561a081da8d2b) (w 0x5b61c4816d0961 0x1a6c50882270b6d 0x169c4a4843909a2 0x1c440b4827d0bb6)) (q (w 0x1a540a1898d0dbe 0x1b441e883d30b02 0xb2c1748715059a 0x2bfc45583bf0772) (w 0x1b441d182d107e6 0x18f631e83f28b6f 0x6c435d8049133d 0xe8c01e86d30c7a))))))) (q (q (q (q (q (q (w 0x18f62ee8bf30da2 0x211c01e881f0b95 0x172a34acb930596 0x25841e24821807a) (w 0x206c0c8820511a6 0x2e4c34a882100ce 0xba42db863d0e2a 0x1c041dc83bf0596)) (q (w 0x2d416886850132 0x1b52130c26107f6 0x205435d45a18b42 0x18f613080b88b6f) (w 0x1f322b7c56f0ac1 0x116423186c1008e 0x339c1ea83c71a16 0x36ec07289aa808f))) (q (q (w 0xf4191877e878f 0xc8c2eb835a88c7 0x2e4c231868d0d16 0x367c31e83fb0132) (w 0x2112231c63d07f6 0x142c479819302f2 0x132401489570982 0x2364444831f157e)) (q (w 0xedc1d8831f139e 0x18f41fd826108c6 0x1a8438c8ace88c7 0x98401e89cf15fa) (w 0x130c56e83b107f6 0xc84231863d076e 0x19c4c28c9c8763 0x1a562618b5f1262)))) (q (q (q (w 0x19c380c9851601 0x66234ac6950332 0xf1a0ccc96316be 0xbc0b48199125a) (w 0x1a54423805b06c6 0x26401e80b31026 0x118c261868504c2 0xfec45383cf07a6)) (q (w 0x6661d8863d07ee 0xf1e0a187111259 0x16cc0338985040d 0xec41fd8839007a) (w 0x18f40cc8b591aa6 0x66613084630986 0x1240278db1140d 0xf44e0869b0d32))) (q (q (w 0x245c4eb44638512 0x4ac231812e8b67 0xf44e0869b0b66 0x16ce2ae82a288c7) (w 0x2c2401882ff14e6 0x2d7a34ac75706c6 0x1a5403380290b66 0x16cc01388a08b67)) (q (w 0xfdc04c8aa708c6 0xfec0cc83b30d0a 0x98a231c2610c7a 0x1a6a131c099007a) (w 0x4bc022863f0e02 0x11c6dd45b3807a 0x16cc0338b0b05d6 0x172c1d983650eb2))))) (q (q (q (q (w 0xf423182630eb2 0xecc34283b10132 0x98431e83fb0332 0x942f982ce808f) (w 0x1d6402d835d062e 0x11c0a18b93004b 0xecc1fd82610166 0x20ca023c63d0332)) (q (w 0x66614f83870d42 0xd8a131c69f1065 0x29ba175c3230e7e 0xbac422826302f2) (w 0x6cc383829f0332 0x129c25783b307a6 0x17742ef88130702 0x18f41fd83f70f66))) (q (q (w 0x66613080b3008e 0x130c2ee82b71601 0xc425383870766 0x13240338afd06c2) (w 0x18f41fd80470332 0x1d1c1df404784c2 0x12bc54f80468333 0xb442c783f284c3)) (q (w 0xe8c04c82610d4e 0x98625383b30da2 0x98e25787c7008d 0xbae45185470d75) (w 0x26417580ad0331 0xfec54f4199808e 0x17740cc42eb816e 0xf3c13082630d4e)))) (q (q (q (w 0xfec4a54199894e 0x19445f8361027a 0x1b7a0ccc199008e 0xb4410bc653042e) (w 0x1b44032836104c3 0x2c405580990bba 0x2a7a131c0470332 0x177425786d104c2)) (q (w 0x11c05886d084c3 0x2e440c881328763 0x9841314133840a 0x2640cc80ab0162) (w 0x4cc3e44199808e 0x2dd41dc413380d2 0xb3447e881e84c3 0x4f409982610596))) (q (q (w 0x1a42128bf30872 0x4ce02380b10332 0xd94131c49f0da9 0x664566866d1762) (w 0x19b2231c0470156 0x30041f6454784c6 0xee407e82608b67 0x2c40cc8463108e)) (q (w 0x9860238065008e 0xb441f6840d0ca5 0x2ac1d1809906c2 0x11c13080650762) (w 0xd7c18583e687db 0x6ec350806506ee 0x1a6c0588bf30d86 0x36cc1f6870d0266)))))) (q (q (q (q (q (w 0x4ce0cc804704c2 0xe2c338862f07a9 0x176c2d9426186ca 0x264130836105a2) (w 0xec405581990746 0x98602380650266 0xc8436984591591 0xf9c4c7835e87cf)) (q (w 0x1b43388653081a 0x2ac0cc806504c2 0xfba130c3b1008e 0x9842ed8c010c3e) (w 0x26405583b10266 0x4ce0cc80470746 0x1b52130c4451155 0x176c3c143b18332))) (q (q (w 0xec41fd836106ca 0xf9e02383410fda 0x1a9c1f3861b0da1 0xec409983a30ca6) (w 0xfb641c8bb887cf 0xbfc3f888fd0fbd 0x2352231ca7316be 0x235c35382831732)) (q (w 0x19401e87f1112a 0x16cc5358ace8b67 0x155c1d98b0900be 0x1540c084630986) (w 0x26401e83ed14f2 0x1941fb81330332 0x20022d9c839008e 0x64e0c981a51732)))) (q (q (q (w 0x1a9c1418b990ffd 0x64c3f8889511ae 0x155c1d98b0900be 0x29e402a84630986) (w 0x116424c405580ca 0xc42d9805512ba 0xc84191802f062e 0x66402383a307ee)) (q (w 0xf9c1d8830b0266 0x1bd202ac133016e 0x124441f8ce706ca 0x1aac580869b1812) (w 0x17e0188065007a 0xb44409883f0a3d 0xe8c01e83f30922 0x9741138560816f))) (q (q (w 0x204a0c9c18109ae 0x1f2435381931666 0x1941e8803d040e 0x116c39041938062) (w 0x2aa42ed87030cf2 0x2dc0c986a10d3a 0x58c0ae805f0f72 0x1b440cc8099027a)) (q (w 0xee416583bf0266 0x154056802f00ca 0x1561908323008e 0x17e0238065165e) (w 0xb441fd83f30da1 0x17a05bc3a30132 0xd7a02fc04701fa 0x1abc22c80650a3e))))) (q (q (q (q (w 0x1b4405b8b970b1e 0x4cc0cc804707f6 0x1544a0805f00aa 0x4cc1754055808e) (w 0x17e02380550286 0x163c05b8143153d 0x11c02f80ad0da2 0x11e09980550d4e)) (q (w 0x1561fc841d0ea5 0xff202fc0471575 0x8c54440b7808e 0x64e1de80168267) (w 0x66601d8cf10239 0x2eb20d2cd4d159d 0x23408b42418482 0x21403880048507))) (q (q (w 0x4bc096806f001a 0x83423c80bd03e6 0x7b45548005858a 0x11c6d0400d808a) (w 0x1c652b806f9332 0x273a042c45912bd 0xf6454140bd8e96 0x22b450d8743059e)) (q (w 0xb8c05e420d897a 0x217205ec31f00de 0xb161db88191196 0x1652175ca651191) (w 0x12f455f431789c2 0xefe210806e8763 0x1e8a1e8c4bd1561 0x2ddc48843e7969a)))) (q (q (q (w 0x2c454a43f7897a 0x1bc39787a887f3 0x1bc556890c8843 0x1bc20c875288b7) (w 0xee444b446385c6 0x279c5a944918596 0xb2c44b4499897a 0x347c5ca85dd0ada)) (q (w 0x6a425e855f09ca 0x15b2270c39d0e7a 0x165c0bf85dd172a 0x6a425e82cb0766) (w 0x1264270839d0e7a 0x13ac132856e8a3f 0xee41678bf90802 0x2e0c28084e10a3e))) (q (q (w 0x1cf41ce84bd0f96 0xb244a444e18932 0x25bc4688bf909e6 0xc447581df0462) (w 0x1cf40d484bd09c2 0x225a0d4c499073a 0xb3c17083b90bba 0xe760d484bd1706)) (q (w 0x5e4279832312d5 0xecc2ef84998a4e 0xb2c5c18a130f96 0x13862ee84bd073a) (w 0x13cc1328b611305 0x12640bc83ff1862 0x284c3e585df0a4e 0x23441658b830a02)))))))) (q (q (q (q (q (q (q (w 0x13842ee84bd073a 0xe7401888ea873b 0x13862ef89488933 0xe7424c8503059a) (w 0x5ec1188a4a89d7 0x2fac0ef451f897a 0x147e25e8ac10a3e 0x13cc26d817b17ed)) (q (w 0x136e25e851f05f2 0x15ec51f817b17e1 0xfec4f381d109b6 0x146c2ee889705ca) (w 0x140c0d484bd059e 0x6a6275839d0932 0x126428182c909c1 0x12f4592439d873a))) (q (q (w 0x13ac24c839d0352 0xe7623e885c8353 0x4fa24ccae91135 0x57e0228d0702be) (w 0xd4a094c5bb0251 0x4a434280b102be 0x13d458e830f0a76 0x243c5d941298682)) (q (w 0xd4e23584b082bf 0x136e23a83cf128d 0x2b02270c1791349 0x52c34244eb89da) (w 0x27320a5c6530c72 0x102c5c644f3907e 0x18ac36845038daa 0x15ea2abc2d105c6)))) (q (q (q (w 0xc5c2b0456f897a 0x6041dd84bd1582 0x160c12c825b044e 0xb3c2808a1484b3) (w 0x8dc4fd851e862f 0x15ec0bd8d5a8b2b 0x2e0c19981cf0b2a 0x260c1d983170592)) (q (w 0xecc1ff4595897a 0xc5e28083170b67 0x146c1998a2d0b29 0x7c2199c317097a) (w 0x147c6d581b500f6 0x12f4445857b02fe 0x6d6342869b1a06 0x30c40c08cb70d9d))) (q (q (w 0x1e2c34281b502f6 0xf428d83331a06 0x25cc44580230d36 0x7240e888eb066e) (w 0x6e40168031039e 0x6d625e83171706 0x7c625e896d183d 0x69c0a0807b1745)) (q (w 0x221c0bf84eb0346 0x1ee68184bd1116 0x2e6c28b843f0d81 0x1a1441f86a301ca) (w 0x15d42b08141048a 0x7c44c183a300f6 0x141434d851b066e 0x7240e88a5315e6))))) (q (q (q (q (w 0x222c011831d039e 0xc5c5c181b9110e 0x1ee0da81a9097a 0x268c03d81d10f49) (w 0x1ee25e83171706 0x68e36a89ad0da5 0x1024075800b0c31 0x2adc097812b07e6)) (q (w 0x20ca0dac3a90b0e 0xf42a941f1932a 0xc5e2c584ca848b 0x327c1b480a50699) (w 0x3840e6433387aa 0xda63bb860f008a 0x28d2265c7591521 0xd6c1fe805b0f46))) (q (q (w 0x10a415b435b86c6 0xbc5b744eb80de 0x145e0e88a13097a 0x277a035c1d100d5) (w 0x14e4419451b807a 0x16fc29d83068a3f 0x13e601e84f88aa7 0x2022bacce51829)) (q (w 0x74a2cac3650412 0xf424e41d3807a 0x1a840d4869e893b 0x16fe5e089a88b77) (w 0xf822e5c03d10ed 0x4aa2f9c6930dd6 0xf40f9412b807a 0x7be01e81ee83e7)))) (q (q (q (w 0x4ba0fac03d03e9 0xf4096412f807a 0x4c601e8130825b 0x95a12dc03d04b5) (w 0xf412e4257807a 0x186601e897684bb 0x18a224dc03d0935 0xf44d5461b807a)) (q (w 0x120e01e84828c3f 0x12b2247c03d091d 0xf44bc44ad807a 0x167e01e859e8c53) (w 0x6da31ec03d0d6d 0xf402641b7807a 0x9ce01e8272809b 0xd52064c03d0191))) (q (q (w 0xf44ba4355807a 0x7ae01e81ea8c7f 0xf2a33cc03d0e3d 0xf41fa43cb807a) (w 0x3a601e80e887eb 0x42a34ac03d1391 0xf42b3410b807a 0x42601e81088acf)) (q (w 0x69234ec03d0db9 0xf459f41a5807a 0x1b7601e8b348d6f 0x2f3237ac03d10d1) (w 0xf41754701807a 0xd2601e834885d7 0x2a1a12cc03d04b1 0xf40da4715807a)))))) (q (q (q (q (q (w 0x6d607a87e6807b 0x39238cc9c10d35 0x48c41840e58246 0x1cbe091898c8e3f) (w 0x22aa39fc0fb1c15 0x16043fc41938326 0x1d1e2c087648e87 0xfba092c125138d)) (q (w 0x162454e474b8b02 0x172e2bf85ca8ea7 0x1efa3abccef16f1 0xa7c00447658b02) (w 0x112e12a844a8013 0xf923bfc7d305ed 0x14cc41943e58a5a 0x17b602785ec8f07))) (q (q (w 0x20ca3dfc32303bd 0x11c22847c98b0e 0x189e19080fd0c4e 0xd543238759117d) (w 0x10e434d80e10d26 0x1b5402480048c8f 0xd9425386390d0a 0x162c36b835f123e)) (q (w 0x14bc01386d10642 0xed407b82530c8e 0xedc21c869b0c4e 0x94c323852f1066) (w 0x1a6c31383b501ee 0x161bb83b70872 0x9c002887f06bd 0x19b2002c3b50642)))) (q (q (q (w 0x18e434286bb01b6 0xd040ed82df1626 0xed44e782230c4e 0x2cbc033869b08a2) (w 0x1e5c35d40db8642 0x36c5b446478d0a 0x111c00389b681b7 0x185431c848f06ba)) (q (w 0x339c64f837106f2 0x113c2298451076a 0x1a1419087fd0da2 0x1b5406d86db0c4e) (w 0xddc1d08832800f 0x92c19087fd0da2 0x1e206dc0db0db6 0x1d64589803505f6))) (q (q (w 0x2e4c129833d17de 0x189c06d80070286 0xc8422883b50ffa 0x36e16f8812800f) (w 0xb7e00380271569 0xa3e1478dc30d91 0x1c0028b2710b9 0x21b465f88ee867b)) (q (w 0x2bc0b7853f1ac6 0x31245fd850b128e 0xcf416788cb097e 0x230c1908027005a) (w 0x1407b885d05be 0xa3a0b7c627000e 0x16dc22980e106ee 0x158c113802d1426))))) (q (q (q (q (w 0xd7c19a82cf07b2 0xb7c190802702de 0xd040ed80f710ba 0x1912147c007000a) (w 0x1b0a19ec69106aa 0x160419e8a9d16e2 0xa3c11185db1b36 0xb3c1ec8563044e)) (q (w 0x1a6c3688365066a 0x284c40d88bb06be 0x94c16f88c302de 0x3dc013800510ba) (w 0x189c00380e1005a 0xddc190834103b6 0x1dbc2a2835e800b 0x1e0c880670f36))) (q (q (w 0xc840038aa91065 0x176c390400786ee 0x130c00386d882df 0xf345904007800a) (w 0xa3e171806f0eaa 0x1414787db000d 0xb7e2ef8b92800f 0xddc19ec64b1065)) (q (w 0x161436b435d800e 0x1c002835d0743 0x19041aa868c800f 0x111e24f866686bb) (w 0x1a6c1ae863106aa 0x10e41eb814706ca 0x38407b8027117e 0x189c260828f15be)))) (q (q (q (w 0xc841118007157e 0x92c49e4007800a 0x1f6c45d86d6851f 0x1b6c35d828f0b0a) (w 0x9c00380050642 0x17740848696851f 0x4f436d892d0d22 0xd763978143182a)) (q (w 0xd7402d806507ad 0x191a1aec007000a 0xa3c1ae804500ca 0x10e64c3822486bb) (w 0xa3e147835d16e9 0x2cba1aec0471249 0xa3c07b832100ce 0xb2416e835a891f))) (q (q (w 0xd741adc3210b7a 0x141908adf000a 0xc8456f435d81ee 0x151614780f7000a) (w 0x9a408e82430475 0x29cc27585a502e6 0x287c25380470986 0x16c00f8065079a)) (q (w 0x1bc21087a906b6 0x123c1ae85451176 0x14190828f01ee 0x363c33c4173800e) (w 0x2cbc01482a1054a 0x1c3ba845306ee 0x1448284211872 0x5cc0808321089e))))))) (q (q (q (q (q (q (w 0x1e53e8832800b 0x2cda0b9c4a30d75 0x1403383211176 0x8ee0338321165e) (w 0x98a121c64f0255 0x3f41af8365125a 0xc8403380f70cda 0xbdc4ff824284c7)) (q (w 0x1de42248d5d07ae 0x230c25384af0036 0x2afc1318bfd0bba 0x2254103848709ae) (w 0x1b441af873115fa 0x38419080670eba 0x2e408080f7005a 0x2cbc11d800501fa))) (q (q (w 0x20ca11dc32100ce 0x242431a42438b56 0x20ca131c6b50d5e 0x3574419428f95ba) (w 0x2dd40328bee85ef 0x50c55281d686b7 0x75c1a9835a83af 0xba45bf82cb05f6)) (q (w 0x2e40a1805b06ae 0xa6c5ba8065000a 0x19402d83d706b6 0x180406d41d796ea) (w 0xc8422780db9186 0x2dd403281d717de 0x75c3d9835a83af 0x1a045868a4e83af)))) (q (q (q (w 0xa6c3bb86a68537 0x1a6c00286d10bbe 0x75c02d80450476 0x2dd403287dd01b6) (w 0x1f744618601118a 0x30d414740db8642 0x8ec34d84c1157e 0x1419087fd1aa6)) (q (w 0xa6e190844f0842 0x1ad435983790019 0x2b2a006cce50c6a 0x11400685db0eee) (w 0x36c0eb8b7500b6 0x113c229829b0da2 0x8ec34d80050642 0x75c5ba804519da))) (q (q (w 0x1414d86d101b6 0x1eec31f8690801b 0x19411d869b001a 0x3614d800516ea) (w 0x15d42ed8a610d71 0x114c00686850da2 0x1940eb829b089e 0xba6190800516ea)) (q (w 0x1b44174857504c5 0x113c229800d0d0a 0x1940eb80db0536 0xc840028b7500b6) (w 0x98c2ba86ae84c7 0xa6c368800d0d0a 0x2dd403281d701b6 0x124098400d800a))))) (q (q (q (q (w 0x2c6c39982eb0c82 0x2640be88450446 0xaac2298947046e 0xcdc3a783b7132e) (w 0x312426088af06ca 0xc8455f850b17f6 0x38411d869b000a 0x40401380f7005a)) (q (w 0x1a3206dc00d01fa 0x13e432141d7888e 0x24440eb83550c8a 0x2c6c1af875d06ca) (w 0x141908223028e 0x40401380f701c2 0x36c25f800d01fa 0x4b20ebc23b0d36))) (q (q (w 0x13e436242638d32 0x17f214dc5b10ea6 0x40406d84bf1222 0x1b1a155c005001a) (w 0xaac2d88ba90536 0x36c0eb86a70db6 0x40411d869b000a 0xe2436140db801a)) (q (w 0x12433586370292 0x2c6a0ebc3e11006 0x3dc1908223028e 0x51e00680fd004e) (w 0x4040708d4d03ad 0x51c36d852f06be 0x2a411d869b01ee 0x36c45d86d10d4e)))) (q (q (q (w 0x1400680270642 0x3f407b8252828f 0x8a465741d7801a 0x51c3338683047e) (w 0x3dc07086a703ae 0x1400680fd0202 0x75e472800c828f 0x1b440eb814713e1)) (q (w 0x3401383211176 0xe2413140db81b6 0x88c24f86ae8447 0x51c0eb80db0cd2) (w 0x3dc013835f06ca 0x1411d800d01c2 0x2c5441940058642 0x4bc1a383f0801b))) (q (q (w 0x51e1db844c81b7 0x4b20ebc7a51065 0xcac045422381c2 0x38430f408b85da) (w 0x6440308b068477 0xa6e3ea883284c7 0x20ca155c5371065 0x1c1c41942e998de)) (q (w 0xc862378a1e85d7 0x20ca195ca530da1 0x238436c43479972 0x378c0a18c8886ab) (w 0x1b3a0a9c1530cda 0x54c37343578ba6 0x1b620a9c0bb0926 0x2aa441486db194a)))))) (q (q (q (q (q (w 0x19c40a9869b0a5e 0x1b620a9c4930176 0x14a4296869b06ae 0x20a21abc6db0a5e) (w 0x2e4c28487c50bce 0x54c24981430ca6 0xd5c05f882886b7 0xde625e898286bb)) (q (w 0xd761ad814306b9 0xd74652814306ad 0xfc6342835d86b6 0x2a43698adb1425) (w 0x1b440e780050646 0x13242e682d105c6 0x1a6c1f8824b0d4e 0xd6c65286db0a5e))) (q (q (w 0x1b6c10c8c1a87e3 0x14ec34d835b0a5a 0x37a1f8c3f10d9e 0x1a9a140c28114b6) (w 0xd403e44479006 0x2e4c02c8d490286 0x124c5c98a430926 0x3a61b580e88893)) (q (w 0x20ca247c5890959 0x11409e44a386ee 0x35421180b889f3 0x341206ac08d181a) (w 0x2db45ab4537839e 0x14dc19280fd00c6 0x23a45a540639452 0xdd61ba834c8a8b)))) (q (q (q (w 0x1a6a075c0eb0255 0x3b435d4575991e 0x104c3e645a58da6 0x1a6a052c0a50666) (w 0x1a74385410b8216 0x104e1088b928667 0x11222dec08f059d 0x2ffc41944498432)) (q (w 0x18060c2825a8ba7 0xa24313c5890349 0xa245d087ae8c6b 0x191e3ff88328c87) (w 0x193e20c83831385 0x972335cb7b04b5 0x20ca33cc7e516f6 0x340c41946999072))) (q (q (w 0x2ea46ac83e08d3b 0x1a7434d45f38be6 0x1dc040837f00b2 0x4c3a08041071e) (w 0x1cc629787808d8b 0x1ba399c18104b9 0x100a02aca5300aa 0x1b3a3a9c401155a)) (q (w 0x342c3204779914a 0x1ece5e488328c83 0x1aec3ddc76b0db1 0x1f2e63680450fda) (w 0x19b23e6cd53051d 0x353a3e9c63902a2 0x1f7610282070356 0x24b2247c48f0d4d))))) (q (q (q (q (w 0x290c18447df943a 0x372c38784e705c2 0x5435d87810a5a 0xc263678b930dce) (w 0x14ec36d84490d35 0x1aec18487810a5a 0x1d0423686cf1726 0x2bcc3738a4708de)) (q (w 0x24b407b87df000a 0x1a9c0578a508613 0x16142c486df0dae 0x3dc57983090afa) (w 0x24b43738a47000a 0x2345a243098fbe 0x112601a8169023a 0x1e403b82f5183a))) (q (q (w 0x34ac3a082cf002a 0x50c01a802b0636 0x3dc5c9892d0dce 0x1c02184c92d0612) (w 0x177c07b81470bba 0x17c4184846b143e 0x5444f586388613 0x50c336879f0ca6)) (q (w 0xc6e235862482a3 0x542312c0ad10a1 0x5460a180fd0636 0x194c31a815319c5) (w 0x140a18c330d36 0x27b418280788637 0x11bc52384bf13ba 0x51c4888a2708da)))) (q (q (q (w 0x15c01a86a70636 0x189433886bb18fa 0xc1618481510286 0x2ec428480ad0271) (w 0xc240a88143060a 0x7ca09cc30901fa 0x54629d83510b2a 0x14220f9c6570db1)) (q (w 0x50c5d880ad1906 0xc26202806e860b 0x7218dcacd0609 0x7603c807d035a) (w 0xc1418d8c990ce1 0xc163e98652835b 0xc6e23d83cf13fa 0x1f2c51e84c107e9))) (q (q (w 0x1cac00b8d070056 0x30cc3e28a7b0d36 0x2bbc0a186db06ae 0x1e8c2ef84b10636) (w 0xec327431b8286 0x11cc258842301de 0x1e74182403b8286 0xc6a1a8c143060b)) (q (w 0x236a01dc3510076 0x7c25288530bbe 0x50c07787c514f6 0x4e40a183050076) (w 0xad436f403b835a 0x254a15ac6bb0cda 0x39c0b983b30352 0xe5409c87ab0d76))))))))) (q (q (q (q (q (q (q (q (w 0x2b342db8bdb0722 0xe343d1814318fa 0x1e22182c1ad0076 0x8400e431b815a) (w 0x15c25888b917a2 0x1e8c01c801c8043 0xc6c5668021083e 0xc12010c14300ae)) (q (w 0x6b401d80210712 0x264438040218272 0xf4c4f081190c42 0x5140a18bd90766) (w 0x143438040398042 0xecc1e989e10c42 0x8401781450286 0x269c342403b805a))) (q (q (w 0x254c04c881b0d36 0x384016803b07fe 0x31a01dc0210d9e 0x46412782b3168a) (w 0xd40a1803b023a 0x1a1201dc021028a 0xf4c1ff809903b2 0xec02280270232)) (q (w 0x11c42ee80350072 0x8409c8143028a 0x1e8c5ed8391072a 0x1afc3744039871a) (w 0x1af46ac8c108077 0x31e0708d610f4e 0x1a6c063803b0d21 0x100416882e71036)))) (q (q (q (w 0x23c08182a5015e 0x4e423880210286 0x35c0098284818f 0x17cc34140d781b2) (w 0x2f4c34141ad8b72 0x1e9c4f786bc83b3 0xb440ec803b1ac2 0x840d683b307fa)) (q (w 0x35201dc6a701c2 0x30b415980730492 0x11c404781690f7a 0xec34d40d597b6) (w 0x31c06b809901aa 0xa94013802d0a16 0x1d9c081816913c2 0x50c23885dd011e))) (q (q (w 0xe541b280210272 0xe343d18bdb0722 0xe601085f10072 0x26437082d115ad) (w 0x169431c804b07c2 0x177c36d81390d0a 0x8401c86cf0296 0x6c409486d88077)) (q (w 0xe8c1de81a90d76 0x10041ff82d105ce 0xec35380af0f1a 0x1b3c21185df0736) (w 0x4e401c814b0da6 0x27bc36c40398042 0x31e1d983fc8077 0x6c206ac1ff0d35))))) (q (q (q (q (w 0x1fbc24140d78d7e 0x1b9c21486d50253 0x15b439341ad8042 0x1b7c0db86d683b3) (w 0x25fc400848283ff 0x6b40ff81d90746 0x1a1409c85a50daa 0x2e4c3678a430db6)) (q (w 0xe43738429084e 0x23ac01d41ad8042 0x4a436786d30077 0xcdc0d682d105ce) (w 0x109c21487510e82 0x1b3c09c86e706ca 0x2e4c52186db0daa 0x111a094c0210072))) (q (q (w 0x4e41de83ff015e 0xcdc01d86db0a5a 0xbd417382cf065e 0x1aec373836505a2) (w 0x290c09c86cf0da6 0x4a401080391726 0x1b4c04286ba8077 0x8401c86850daa)) (q (w 0x4a41fe83a30272 0x1b74478403b8076 0x1b7c04c83af082a 0x136c4af83eb0882) (w 0x21636984530bb6 0xe8c1ff80af02e5 0x1a1435d86e712be 0x50c08182a508b2)))) (q (q (q (w 0x4e42d286d50da6 0x214010892d0d0a 0x4e42d286d50d76 0x2652042c0210d0a) (w 0x214367412987e2 0x23c20e83c1059a 0x216010892d0dce 0x4a42b988010c31)) (q (w 0x2c441ef8953015e 0xe5c04280170766 0xec16582cd083a 0x1b9c49686d30daa) (w 0xd9401081390072 0xee41d88328073 0x2c42042c52b0c31 0x16342c286a7015e))) (q (q (w 0x1b4c04286da82e7 0x1b9c03786d702e6 0x1c3c2958832810b 0x1bc36b8173010a) (w 0xdfc1c587590e82 0x8409c86e71726 0x12b447140858072 0x16946bb8c290372)) (q (w 0x177415286850d76 0x23c08189e10e22 0x108c03784a715de 0xe040a583d70db6) (w 0x2141c4838706f6 0x8409c81430072 0x17e02f88b48073 0xf5c21184b115de)))))) (q (q (q (q (q (w 0x2160a1814b1726 0x1b620d6c0610d35 0x21421785311522 0x76601086d70072) (w 0x9c0ffc8410231 0x1a6a00ec041003a 0x2aac36a404180b2 0x1b7c2bf82aa849f)) (q (w 0x7660ec86cf0dae 0x24ac022888d0d35 0x30c04080790412 0x1f2159c035011a) (w 0x40c0b48b45004e 0xacc35342cb806a 0x1122159c143015e 0xd40408079004e))) (q (q (w 0x4641598400860b 0x1b5c5f7802705ce 0xc1400a80350852 0x17745c986e7125a) (w 0x840a1803903b2 0x81c10f82ca8567 0x285c20081970186 0x112445f802d05ce)) (q (w 0x4c00a82b300fa 0x1b9c2148139060a 0x2e4c49680350bb6 0x50c01c81d90bba) (w 0x3345b541978042 0xb3c26d801307b2 0x337c089888f136a 0x2e4c4968139032e)))) (q (q (q (w 0xe42ee86e70852 0x7642ed80210286 0x10142c98548819b 0x15ac2f082190afa) (w 0xca42f841138dbe 0x4e40a184b1002e 0x33403780390042 0x766416869a832f)) (q (w 0x9f412382f91285 0x178422380af142e 0x4a409c80170d76 0x33403781970daa) (w 0x87e3f78832840f 0x4a410f85db040d 0x65c09c80170daa 0xb2a094c0cd00de))) (q (q (w 0x23c06c81030492 0x50c05783ff077a 0x2e4c49680390272 0x81e0948021032e) (w 0x46408180e11975 0xffc0618304848f 0xe40a1808f077a 0x840cb8b93125a)) (q (w 0x1a9c12381390252 0x1aec09c8143040e 0x65c5c9892d006a 0x31a103c1290042) (w 0x86434d424791f2 0x1484165cc4b0567 0x91c167833f0a22 0xc3c128824901b2))))) (q (q (q (q (w 0x540f086d902fe 0x1e403e8a130026 0xf1c0818027005a 0x1aec01c81430232) (w 0x1bc36781390da6 0x2e4c4968035019a 0x81c0948021032e 0x1a6c50987ba8207)) (q (w 0x24ac022802b0052 0x30c04080790412 0x1b3c35d80390286 0x2e4c01a80cd00de) (w 0x24b4081808d040e 0x372061c021032e 0x81e00980810356 0x5fc5a281e91395))) (q (q (w 0x100417082cf040e 0x33401c81430186 0x2340948b93006a 0x65c4968103011e) (w 0x79469340c38042 0x4c00a817f059e 0x2914013807900fa 0x40c046808f0186)) (q (w 0x24b45c980350252 0xe40108143032e 0x4840138b408187 0x2e4c4968143148a) (w 0x2e4c0898bba8207 0x1b3c20e82cf0672 0x15f421385710842 0x5c21184290dbe)))) (q (q (q (w 0xe408185710842 0xd409c8427019a 0x30c2118b93125a 0x112441741038042) (w 0x2e4c4968143187a 0x20bc0c486d88227 0x1a6c08980171426 0xac0148059004e)) (q (w 0x33401c804517de 0x109c16781390d76 0x24b421486df083a 0x8406184231726) (w 0x148a02cc103054a 0xcfc18785110596 0x5c03d83c70db2 0x2e4c49680350da6))) (q (q (w 0x144412741218d9e 0xd41e3833e8253 0x44a0c4cb93125a 0x4840948189021a) (w 0x1f406780d103c2 0xa9402c8b0b00f2 0xb3c36f80350206 0x24b45c986bb0da6)) (q (w 0x108c20e84270852 0x8409c81430186 0x7202cc0cd0072 0x1e8c20c841f0706) (w 0x1b9c0a2814b032e 0x50c010803900b2 0xac697401d962a 0x1ff4523801513ba))))))) (q (q (q (q (q (q (w 0x1b9c0a180f9028e 0x8600e8b93125a 0x132c01a80170239 0xe600e814301ea) (w 0x7449680f515c5 0x17dc050815880b3 0x1814303825d0006 0x5440ea81bd05ae)) (q (w 0x6142c6888d0582 0x284c34d80450dae 0x2ec0a185770066 0xd403681050dce) (w 0xe27a8b93125a 0x19e436b858d0c31 0x290c29d80990a2e 0x2cb403c869b0f1a))) (q (q (w 0xc18e802b059e 0x5fc0098059044e 0x132c15882af0d9e 0x1b9c14481430072) (w 0x2e4c01a80210da6 0x3d442686a703a2 0x21aa001c01d125a 0x5c1588323194a)) (q (w 0xc0478c13022e 0x84373814303a2 0x24b401a801d01ea 0xb8436b40039726) (w 0x1d04167888d0eb6 0x20419f8209035e 0x1a6c0da86a70286 0x304c04780450aee)))) (q (q (q (w 0xac4157817f0026 0xcc5f78017148a 0x24b401a80f50042 0x34cc5c986e7003a) (w 0xc36c86d30a46 0x291415886cf008a 0x840198bef002e 0x745c9803501ea)) (q (w 0x8740404039925a 0x5fc00980391486 0x304c15882af011e 0xcc5f78017148a) (w 0x3d401086e70286 0x2e4c4968035003a 0x23415781168067 0xa945e785e48073))) (q (q (w 0x5c3148a4500a6 0x266c04787590d9e 0x82410e81ab0db6 0x5fc009884f00f2) (w 0x7140e580290d36 0xc36c80210372 0x3d45c980350072 0x50c00e86e7125a)) (q (w 0x1d64047899a80b3 0x1e403b83270356 0x230401240778026 0x45c0cc8017011e) (w 0x1dc0bf82b1023a 0xe402c80330056 0x8407a80350006 0x24b4373801d0286))))) (q (q (q (q (w 0x3d468d40039726 0x86496801d0562 0x50c05789670d89 0x15f449685a91726) (w 0xc37384290dbe 0xce10e838e804b 0x132c36785530935 0xcc36d81090db2)) (q (w 0x1d0436f80250472 0xc0a1841d0852 0x840bf801301ea 0x24b400e8b930dce) (w 0x3d40608002804b 0x297a019c01d125a 0x5fc0198059815e 0x50c3738b930042))) (q (q (w 0x24b407a8039004a 0x960a1801d0dce 0x50c17e8059091d 0xce0018b930dce) (w 0x291414a826f091d 0x23c01982cf066a 0x8740d5899b0db6 0xa442786d900f2)) (q (w 0x5fc009802503a2 0x740a180f50072 0xc5c9892d0dce 0x24b45c980350042) (w 0x10641c181fe8007 0xf4c5ed4013806a 0x64a010c4b10232 0x2bbc235847100be)))) (q (q (q (w 0x1e0c36c40218042 0x5c2608a7d0a1e 0xb8401580290d9e 0x129457788fb00be) (w 0x1b4c2d683fd0bba 0xd4009802117ca 0x52c00e814301ea 0x9600180bb028a)) (q (w 0xe244fc80d70d9d 0xb4401284b106ca 0x4c0108bd907fa 0x5140a580f5006a) (w 0xc00e81430176 0x23c5ed40138d0a 0x5a012c1690962 0x5402f807905e2))) (q (q (w 0x2bc01284a515de 0xd40108be507fe 0x108c00e814301ea 0xb6431040158006) (w 0x1b640e8806b0182 0x1b7c36d856b10b6 0x16a400e85dd0bbe 0x5412986850e3e)) (q (w 0x114c00180130ca6 0x28042888c468043 0x404369846107d6 0x74438040258182) (w 0x1b3c36f8107004a 0x842ef816d0bba 0x94c38f866d0b52 0x108c342801d002a)))))) (q (q (q (q (q (w 0x5600180130ca6 0x6e40e588050d35 0x51c60886d28043 0x12c36c856716a2) (w 0x1b7c36d863906de 0x1a142ef86cf0bba 0x541eb80f50006 0x26c41fe4025803a)) (q (w 0x1ac48e82a3142e 0x14b407a8423004a 0x1b6c31c836f0096 0x4c32986cf0042) (w 0xf5c00186850bbe 0x1b62010c01d002a 0x1c4408c84ad0266 0x129436b808f02e6))) (q (q (w 0x84042806f094e 0xf5c2ef80f50db6 0x4c3298423002a 0xe001801d0286) (w 0x3ec09e834f0db5 0x177c00e80030286 0x190c39f813a8027 0x50c5d88509015a)) (q (w 0x56009801d0006 0x1954010cacd0ce1 0x740018013002a 0x4e2028a208007) (w 0x562008b670805 0x12541b082d10f0d 0x15ac3a3401d86ca 0xce07089d4804b)))) (q (q (q (w 0xd2201cc09b0c3d 0x12c317405995ba 0x84c34d405f825e 0x1e645e869a80ef) (w 0x1a6a03ec6fd1065 0xda434d40818e72 0x2865518832810b 0x1a12061c5811065)) (q (w 0x20ca004c6d50012 0x18b413940cd8ee2 0x36c1ea40cf897a 0x35e0e6869a81a3) (w 0x36e24c82b11135 0xf52081cb770d35 0x4bc0058c9f0116 0x2e3c383ef0256))) (q (q (w 0x772045c3b51525 0x17fc1a641078246 0xf5424582ed001e 0x26fc334400f993e) (w 0x43639d86fe8213 0x1b04089c5f91351 0x46611f8832822f 0x185208ec22b1065)) (q (w 0x3c01e821b1372 0xf610981be801f 0x1b0a090c7dd1695 0x8442704117822e) (w 0x4ce55e88328253 0x1c2c38981b70e1d 0x51613e8a9a8273 0x1a9a0acc17110e1))))) (q (q (q (q (w 0x80c34d41698152 0x5ce24e86d082db 0x4860c885450241 0x626673834507d5) (w 0x87a085c5250215 0x212c5d641938e0e 0x1dba0cbc4bd00f6 0x1b1c17986370432)) (q (w 0x1f3c0c883c5032e 0x2bd408680ed17c2 0x4b40228b068333 0x35a40c8861b0c6e) (w 0x65c17241af8d86 0x6441e285d11462 0x19046274197897a 0x1140258b070c8a))) (q (q (w 0x20040c88197025a 0x64c1a08199035e 0x14c2d2812c832f 0x65e0eb81970d36) (w 0xc061c0c30da1 0x65c3d286df0333 0xcea0cbc5df0da6 0x1aec07686d508b2)) (q (w 0x4c20d7c1970b8e 0x1a9c05484430696 0x1aec1d480ed086e 0x6bc00186d105be) (w 0x14ec34d85c70246 0x1b420dbc5df032e 0x6f604c80a900f6 0x3620d7c5df035d)))) (q (q (q (w 0x23412084330172 0x25ac274817f08fe 0x1b6425e8be30922 0x94c00181430dce) (w 0x6bc16f84370bbe 0x14cc1a08123036e 0x1b4c0cb853b0d36 0x1b4206cc6cf011b)) (q (w 0x26430f41978612 0x177c08986c2835f 0x4d609a86d08227 0x2a720dbcaa10da1) (w 0x29b40bf41bf8b02 0x71625e83230b2e 0x24a452a850100de 0x261440d41cd897a))) (q (q (w 0xb8c587406780ce 0x18e462d86d483cb 0x1a6c2ef81e50716 0x1aec06c82e300ce) (w 0x1b440f58bb283cb 0x1b0a0f2c6bb03ca 0x187a0f5ca8b0bbe 0x1b540d183a31266)) (q (w 0x332432941a381da 0x7ac35381a30846 0x79406c87a500de 0x44c0f2813481b3) (w 0x11437a40d981b2 0x44e26f83610302 0x1b4a033c2e300cd 0x133c36a40d981b2)))))))) (q (q (q (q (q (q (w 0x16942ef80030da2 0x4d606c86d30e0e 0x1141af830b02bd 0x73436c85350002) (w 0x1a6c09a85a50d76 0x1b4c262825504c6 0x1b3c09182df0716 0x78a000c08d01b2)) (q (w 0xe2c0308219007e 0x155c64a83e0807f 0x1b7c07686d50816 0x1a9c05485df0d76) (w 0x1b4c367838b0002 0x36400186d105be 0x1b42000c123011a 0x2640228a53001e))) (q (q (w 0x101403785f8801f 0x366649869a811b 0x131415f800f1341 0x1b42007c0ed0682) (w 0x4d6202840b00de 0x57e03782e307cd 0x118c1af819b0da1 0x66e07682bf008a)) (q (w 0x1b3a0d1c52f0191 0x1b520f1c7070d2a 0x1aec3698707001e 0x1242e241e583c6) (w 0x1aec0a782bf0336 0x2a423186d08093 0x1a9c15f89a1008a 0x1c1c0f181e50092)))) (q (q (q (w 0x322024c6bb0da6 0x12400186d10496 0x1fbc00086db0da6 0x66c5df86a68337) (w 0x1b6c02480030da2 0x1b4c35d86df0fde 0x2a419540498002 0xafc4d080450132)) (q (w 0x19342d2810a8337 0x1b6c3d286cf0a5a 0x6bc36a41e38002 0xafc022846314a6) (w 0x16841ba83e2835f 0x31cc36c41e58daa 0x188c25c81e50352 0x13c05185eb0bc6))) (q (q (w 0x6bc36882bf1342 0x1b4c02484c50362 0x436d86bb0b4a 0x66c35340a383c6) (w 0x1b4c35d81e30146 0x2d466282828147 0x484495802d006a 0xb60c882051036)) (q (w 0x2b0451885bd0365 0x223a090c501097a 0x184016419b86fe 0x1b442c08694805b) (w 0x1b6c3d286cf0006 0x6be05186df0002 0x66c090818f0389 0x1b9c12980030286))))) (q (q (q (q (w 0x1d32090c1a91726 0xf842ab8045070a 0x102c09086a70152 0x6a425e8b930daa) (w 0x42d280490246 0x28c00186d10dbe 0x1d0c3294049835e 0x1b6429481988243)) (q (w 0x1e9436f86db0092 0x2292000c0010146 0x15f434a40498b6a 0x1b2435e8d4d0d9a) (w 0x66e642869a8147 0x99456088870605 0x6be25e807b08ae 0x1fbc36780490d75))) (q (q (w 0x291c5048a048367 0x35342b58c0b0cda 0x78e35d86a70452 0x78c6058a1f0cd9) (w 0x8a43f786df0002 0x2a0f1c6bb0d4e 0x78c368840b0152 0x1b7c0d9814f0d4e)) (q (w 0x1de2005c7ef0daa 0x5a406841b38b5e 0x160420581b30362 0x4005820d0da2) (w 0x1b3c36a86df0d76 0x53c5eb8a168017 0x105c3688653088e 0x353451985a1080a)))) (q (q (q (w 0x1b545be86df0d76 0x1b3c00586db0a5a 0x53e2d086d081a3 0x1b545be8001035e) (w 0x53a0b4c0d10016 0x34425e81691222 0x1b54000800b16fa 0x177c005c001000a)) (q (w 0x276c130889681a3 0x28bc0a7c4bd08ce 0x400581af01a2 0xed41bc40d1897a) (w 0x2c2ef854082d3 0x2e36786bb0fde 0x321433040d181a2 0x12f406886a7037a))) (q (q (w 0x1409180010016 0x11ac50f400b8002 0x6be2c0878081a3 0x20a410c88df0a91) (w 0x15ac2738393035e 0x114c52384830db6 0x1b540918b930b02 0x287c36780030da2)) (q (w 0x1b7c2f886bb0002 0x1400581231a9a 0x2e2439e41af8002 0x1114475894917f2) (w 0x11b423788970746 0xc368840b0b02 0x17c40008a1f0dbe 0x6bc00586d50246)))))) (q (q (q (q (q (w 0x48c00585f101a2 0x265410f400b8002 0x1f2068c00b15ba 0x14068407d856e) (w 0x3840a340d18002 0x26464f812b08a6 0x1bc1db8405121a 0x291c6eb88ce835f)) (q (w 0x1a6a0d9c3b710ba 0x280c36841e3886e 0xce019812a83cb 0xca0f5c5830d4d) (w 0x1e5a0ffc0a90816 0x1aec00080d10366 0x6c40918b9b0d9e 0x14d46ae86df0186))) (q (q (w 0x6ce0d8800b0db2 0x6cc00181bf0da1 0x1aec0d88d5d0dbe 0x4002800b0db2) (w 0x20046ae81f08367 0x1b420dfc00b0366 0x6fc0d781ff83fe 0x1b540d986a71002)) (q (w 0x600080d10dbe 0x6cc400800b05ed 0x14a401f86da81a3 0x24b45c980d11552) (w 0x6cc0df80010286 0x177c00581230db2 0xfe37e84a28003 0x436d85290c99)))) (q (q (q (w 0x6cc00586d91aba 0x1b642ec86da8003 0x29f408e40d18d76 0x6ce0708c14823b) (w 0x69208ecd4d0239 0x80e00081bf94fa 0x2a64103cb3b0d4d 0x19b40228a7f0126)) (q (w 0x16940718c15063e 0x35d455e86bb01c2 0x38e00082030c96 0x327c19682ef0a31) (w 0xaa41d3893919ce 0x1a9c1148717087e 0x353435d84590086 0x1b5c29585310ad6))) (q (q (w 0x10c14986a68413 0x1b4c18f850f0372 0x1aec26080e30412 0x192c6ba86df1a9a) (w 0x2af45d980010406 0x1c2a071c2030002 0x2a40f242038bbe 0x20dc37741e58132)) (q (w 0x203416742098152 0x1df4419420d8eb2 0x86e65a82ce8427 0x8763a088b3059d) (w 0x2c4416e887f0435 0x8ae2a1869a8437 0x5fa11ccd6f0d35 0x9a413582310316))))) (q (q (q (q (w 0x91e0218dca8483 0x1ddc07080451829 0x62415f42498c1e 0x86c32941898d9e) (w 0x121404c809b002a 0x1a9c0db8123030e 0x1aec22c81890086 0x2ecc3d285a50da6)) (q (w 0x4cc07180010dbe 0x560008d770f4a 0xcf2071c6fb151d 0x46bb87a5002a) (w 0x16bc000842e802b 0x146ba81898d76 0x1b5200ac0150002 0x2c1c2ef807f146e))) (q (q (w 0xe2c34d80610432 0x2af46ba853905be 0x50c36f86d70312 0x60918001002a) (w 0x39200acb870d79 0x303a030c0e11216 0x33e40bf4015802a 0x54360407f8fea)) (q (w 0x3964ed844e802b 0x25b44b7832503bd 0x3dc1434189897a 0x86613d8aae836f) (w 0x37f210dc3e5025d 0x289c25f84571346 0x113450188dd08fa 0x93e02283b7162e)))) (w 0x1fc51384310c61 0x7f808a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1761313),(2,1794255),(3,1117019159613300846),(4,9150593966942631166067),(5,1117021915707818015),(6,12483215470),(7,38385657139170438866374640731441856543),(8,1080987069898670224),(9,118207567044679),(10,72543592885137672176615456),(11,995415378846400626),(12,1121499123834839191),(14,512550097373931790394121134102),(16,1008893738242736161),(18,544998783340699704),(22,4685766519349013472295415683719313),(25,542253404097739906864235405334),(28,3578916065873425023001),(29,9150620975343839592478),(30,8892366574258851537069),(31,9150548944691930226798),(32,9731956782),(33,126456119107681),(35,14161666199),(36,531487983250399279),(38,4501514517373174276113),(42,1040449725315358862),(44,128650578870327),(47,4543636128514530348996124649709590),(48,544759510605735849569378623515),(49,1080993117883457695),(51,1040449725315604655),(53,131957167767739),(55,127008090284239),(56,1121523315238363340),(59,132503030833198),(60,842268248410013742),(61,1058472920454709362),(62,614090803558139183477688262766),(63,179610789498501233541513459049580566157775194078445583),(64,1121523314097201198),(65,114363102126230),(66,71031291376486438624559135),(69,1121520566727778418),(70,74961924220789191112073274),(73,136354878382177),(79,100065759387671),(80,981871588105109534),(81,9150666037732687372346),(82,20106541055307373028807192243696033815),(91,972895730905170071),(94,8892389116448727556303),(95,1085463728202440849),(96,842273197286178931),(97,117655932444782),(99,972895731307823218),(100,63229301317719),(102,1053962172055339118),(103,4766938221730504733202942062174230),(104,131957100331126),(105,4501523517975895973914),(106,792727004046802990),(107,1058448727105191982),(108,1058472919918108718),(109,6899870505871676227698),(113,71032693905580362717839474),(114,8855495625552529277082),(115,119857236893723),(116,4442367672172428807261992662589454),(117,409845160357314579),(129,8855495628299160141870),(131,535978389274886175),(132,55011880658551818038984735),(133,8523219964218478682138),(134,8265123232001669980187),(135,1080977166776893472),(137,4685796230213073323596508830326831),(138,67706339863979995392180257),(139,74961665939354409704570912),(140,6862900429039982198814),(141,1117019165250486383),(142,9150666050926826905658),(144,684613669652840503),(146,986391685038006431),(148,8671005642625088069777),(149,17594266632214),(150,17594266632206),(151,17594266599438),(152,17044175241230),(153,131956831371382),(154,1040445321497026649),(155,6715299453202066006103),(156,9150666050929377099872),(162,9187518980838338584729),(163,990912328974418034),(165,86871620321313),(166,3579060206901097914393),(167,5030631863957386559223814617219186),(168,3245544581513081584834207688212494),(169,61029405171737),(170,123159195025441),(171,436897547668365329),(172,4543715363933145492492729298616464),(175,1058472921126330575),(180,71032915284526946693070962),(182,96768432914478),(183,132506855604330),(185,117655932354615),(187,222104838832168),(193,3800263492206267260946),(195,71032878373021100350234738),(196,9187537021628080119922),(201,136354072518766),(202,126455515504777),(203,127007485272150),(204,67078330368033),(205,129207784661038),(206,128658297176175),(207,396364601467789343),(209,517976085662195759),(210,102262501171310),(212,1058472921126355058),(214,113809185431598),(215,571994494771501847447356047391),(216,15503646766),(217,1058466322848006171),(218,842273747042017394),(219,120410282197149),(222,8671010108833265868823),(223,1117019163908268142),(226,581901641973955774306785230962),(230,72846451641947425848352882),(233,1080990368231538806),(235,119859250643054),(236,132502560841774),(237,102816619053134),(238,711634168174010400),(239,1058470170803470504),(241,1085494516071407662),(242,8080367521303252688919),(243,72543592795042589885022240),(245,12214804599),(247,495422350444281894),(248,128656685875318),(249,1053928080819216443),(250,495421800352890894),(251,6457076563563996700704),(252,8375736107266084790314),(255,542282419202989486990409596959),(257,132506587021408),(259,963870377963151374),(260,5030547649273928325771043331825695),(262,7933054828629254611086),(263,4132304886632550826000),(265,1117019163639890030),(267,1116976276310638614),(268,9187316318855106994291),(269,34155733464320174276730894),(270,7933054828629254676630),(271,136347630067822),(272,8338910223695779127410),(273,85214298890254),(277,132506923425838),(280,100617462112370),(281,102816485367922),(282,102816619585650),(284,1058472370632253486),(285,698111270704111638),(287,837756400364838942),(288,6789226074075735179378),(289,7919747179),(290,7919747163),(291,8486511193484904308847),(292,71032472508556704110346271),(293,12281847919),(294,9150602976892477169778),(295,338959457301935559883411952079250190647311),(297,86871888511009),(299,531455546046693414),(300,69820004526785198222139414),(301,531455546046595094),(302,531454995955236886),(303,118210050842783),(307,1121499123901980838),(311,968375087236792473),(314,1040432129304018990),(319,8671005645374336917646),(320,75263159303789047847223432),(322,1116996623853338792),(325,1080943080708104230),(327,128650780237934),(328,481918149437284378),(331,8265069145375096692753),(332,13892706350),(333,8855364983773429940254),(335,136351656632435),(341,67078128984143),(345,132503030603822),(346,1116994972639191132),(347,74962256293718162583183475),(349,74962034734607802572284018),(350,101716571013289),(351,409860003831472142),(352,463901001343385614),(353,391843957598109727),(354,1117016967100424306),(355,36272091640008665385730100),(361,10469777501),(365,9187460451637516640371),(367,132501755527201),(372,1053955570690605103),(373,119854687215726),(379,128655343665262),(384,2039920),(387,1058448728715903022),(390,19608344257928878710691057739126456326),(392,3911088088881178435656),(395,4058752127208774098982),(400,129207314784413),(408,129207314276466),(409,8486511147300852449376),(414,128658296488054),(417,531473140380483654),(419,1080992567254794358),(423,102815008678001),(425,8302021240248908120221),(426,128655343083563),(427,131952134053999),(428,129204361674911),(429,79172287078433),(430,1058433331056353313),(443,13893034107),(444,8671010161618616500338),(460,648571678762852384),(462,8265127749902600339612),(463,8855419053355559501905),(464,15436013683),(466,129208119910446),(470,517961790601289747),(472,1058472920723611762),(474,120410819158130),(475,120410953375858),(477,1917051),(478,119860996235379),(479,1121523315909517519),(481,132506923163803),(485,67078129066031),(488,1058472919918043250),(490,53332220182560),(493,15436791927),(494,9187518983037898793074),(496,247715023680618510),(500,7896026206101581267089),(501,549489738181591066),(502,1080992568866193526),(505,531472590289027094),(507,594282251772267059997515833458),(508,986406528176349298),(521,8264938578374802260001),(530,8670902060383414247575),(533,123709622419609),(536,1080987069696835665),(538,1008925627905581208),(540,594267440659900176538755268723),(541,35666890756857258307739673),(542,68312352552513622515048562),(543,549489738181656602),(549,8523364132191635693600),(554,75264155662188648540119154),(555,1017933926738837618),(557,8523377664983972364403),(562,544998783340470301),(571,7919788142),(572,508960090112655377),(575,9150643533480057020530),(576,74961001577306090384318496),(578,3579078210303484485654),(579,132505044115611),(580,481935193209544730),(582,463918595744325646),(584,74962071826273027373998194),(587,7895755965930320650266),(589,8121114734),(590,67077591982135),(591,53331682918429),(592,63229301415995),(593,113811735363694),(597,4868357728522676066379758568325216),(603,222108463186019),(605,213862662881379),(606,129208120270962),(608,15436898419),(609,15705333875),(611,8892317028064202793105),(612,129206509420719),(614,1058472368484507807),(617,1013406134097363089),(618,123157785567328),(620,1080990919330308294),(622,1013410532143874201),(624,8671005642625155195053),(626,124258908258418),(629,72544072590571531473723507),(631,123157852938333),(632,1053968771675185248),(633,67707889381459041935024160),(635,35667591841229448464261202),(636,87971601793039),(637,6161743977814304374806),(638,932341340938920081),(639,120408268603551),(640,1058472920589369458),(641,1008926171419303968),(643,1080993118353334442),(644,123155772473377),(650,549502933797658701),(651,1080993118688862322),(653,8855148785696508166158),(655,67078128984111),(667,129758144454831),(675,123155771949088),(677,8671010163818981802098),(678,113813212414094),(684,134705409581170),(685,129758144102575),(686,124808731189362),(687,134155586912370),(688,134155586650226),(689,134154512908402),(690,126452025376855),(695,9150643533478043730034),(697,136905641074802),(698,127005875372078),(700,134704402956403),(701,1117016964482875506),(715,8338910223695510675570),(716,1080930438875078768),(719,7919722575),(722,119859249930267),(728,128655343706227),(729,972895731307430002),(731,12483526717),(733,8855450585155188441199),(735,594278926598772023455573041184),(736,963885227343355936),(740,932356186829086879),(741,4464575984431777832985),(743,508960090313981969),(745,837756400029253662),(746,1085496717980688557),(747,114905475407904),(754,62129588371516),(755,96217939026073),(756,168778524885032),(757,1823983689688825871),(758,1841998088198307855),(759,128653062004760),(765,684613670324011040),(766,126458200187035),(768,4353895502947090292758),(769,7785332210516859183202),(772,9150639029331613376623),(773,1040455772025569327),(774,4206118888923669422086),(775,391843406298734618),(776,378344154972962822),(777,6567554350629926445082),(778,1837521980254511180),(779,74962034874220488720056367),(782,3911061066183835009030),(783,436866758121570326),(784,129757607059571),(787,102262299803703),(789,396364600662482975),(794,63229301055543),(797,436899197002973213),(798,67078330368103),(799,7919722543),(803,136347630026807),(805,15705358447),(806,136351656657006),(811,702620371849437243),(812,8043600154838469697559),(814,9150621011629736509529),(815,96217939026070),(817,120409074057391),(821,4665508860987962704314399751266326),(824,123155504037921),(825,8670811987840037240947),(830,13960339627),(831,74961665660079549385949243),(835,8043708259925788049435),(836,986388934446801049),(844,128657491148910),(846,1080977168454828079),(847,131956831797359),(848,131957100232815),(849,136899802136609),(853,126458199982199),(859,119854485848151),(863,360331405596942367),(869,72543814300120751429386270),(881,74961665939350005014446112),(882,8265105228602035347534),(883,123155906756641),(885,8855364983772758269967),(886,8634112177563386011744),(888,1117012568717582426),(889,1117015867252736089),(890,4058765613814977445902),(893,8302003222002040750194),(894,136353804116083),(899,14630740083),(906,1080990362594361391),(908,1035941726299537454),(910,53332219789341),(913,111613048217770),(916,986407080079966322),(918,131956832059503),(919,113809922727967),(920,531487985532100655),(921,752166012648308758),(922,1058459725644046478),(923,1058459725644292241),(926,1058473471284658290),(927,102814739865633),(928,119311441690777),(930,7600770189235021234214),(932,963870386419859479),(933,544983939262595094),(935,990912328974811250),(937,981902929555538035),(938,1085485721925050566),(939,69520835506141545387188306),(940,116562259992721),(942,1035945575932575886),(943,1058448728514674830),(944,130307833176253),(945,846779546565165170),(946,4501550552768538435671),(948,508960089508675613),(949,3947959048583220944910),(950,12550791327),(952,128657491705979),(953,136354878636151),(954,131957100691567),(956,113257885909039),(957,136353804632183),(958,136354878374007),(959,74962256307204768383582238),(960,64878904459323),(962,14362304627),(965,968374535870169230),(967,8670960626971792859293),(968,1049437680969285774),(969,74961665921305920362217504),(970,93469629595694),(972,102266998014131),(973,1044962122311065775),(976,932341340871843994),(977,123709622509772),(978,14631256187),(980,1040449725382910154),(982,136355885252797),(983,87971601793169),(984,842273746773524594),(985,126452025376823),(986,1117005969500332110),(987,129207314825403),(988,14362787959),(991,1058470171139014824),(992,9150593984536427307062),(993,1117015867252465760),(994,113810192195741),(995,113812004143263),(996,67077927714903),(998,1053968768856645742),(1000,1117010365936230430),(1001,85771570913305),(1002,1080977170870689822),(1003,16107815023),(1004,113811198918822),(1005,14362271859),(1006,833264898855452814),(1008,87971601793070),(1009,1080988718964031599),(1011,842273747041992818),(1012,12617998514),(1013,968376736504078450),(1015,16643973235),(1017,101716906573991),(1019,1040455773099507878),(1021,932341340804694166),(1022,986406529451376754),(1023,16643973175),(1024,16644489335),(1025,549502383840256055),(1027,1017928977057505394),(1028,1017933926604423282),(1029,128655075270710),(1031,896281202939060246),(1032,14832607381),(1033,13960339654),(1035,1080992564033478686),(1037,1040432130981970062),(1038,1040443126635159694),(1042,130304812941468),(1043,13825335343),(1045,1008854150655770649),(1049,8188248174),(1050,113812004274351),(1052,15705260155),(1053,1117019162029252638),(1054,1053965465556877359),(1055,123159933321309),(1057,129206173802669),(1059,1080987070167130256),(1060,5973401625),(1066,136351858475181),(1067,995399433578709153),(1068,1121511768218574962),(1069,549502933797789788),(1071,968387731620356250),(1072,74961444524348241982791712),(1073,4501514521223344242730),(1074,113812741693455),(1075,102816753819802),(1078,72543814313632103021019278),(1079,1116979576859156510),(1081,544998782937817117),(1082,842273745968218226),(1084,8265127745504016564378),(1085,4169428061659701960721),(1086,119311374598343),(1087,132505379938511),(1088,72544183234939548357591066),(1089,126458200178759),(1090,981870482821472270),(1091,15772434587),(1093,15772434575),(1094,463901001410535438),(1095,114363102503057),(1096,4353683833214512390169),(1098,96218677321870),(1100,96218408771726),(1102,6899906535768945041562),(1103,120960977551519),(1107,8043753311868605218931),(1108,13893197914),(1111,1067469673812541582),(1112,986407080079573106),(1115,66800678634040638034854036),(1117,1040449725315760270),(1119,13960339611),(1123,4280162589091381600311),(1126,936862535503962271),(1128,124259109585010),(1129,132503433502889),(1131,131953543487632),(1134,120410617782426),(1139,1121520566459342962),(1142,581894387828566615445524963443),(1146,1085494515534741673),(1147,2393609092689340831520927024373787),(1151,644071377401937999),(1152,8597218666330316988586),(1153,9003029041347177382002),(1155,128651048697903),(1158,1040449725517127830),(1160,8338914727845095194738),(1161,1099002566443196530),(1162,990912325283471517),(1165,8523382168583667310797),(1168,103366643761295),(1171,1017933926738862194),(1172,1085494518957400233),(1173,98967926202513),(1174,123155906789409),(1175,126457663250569),(1178,126455716888743),(1179,532374064255357168497080418354),(1181,118208171548817),(1182,7919747131),(1183,113810125045910),(1186,10671480878),(1188,8855495628300301713522),(1190,1121520564580032626),(1191,50031738896413),(1192,128655343665199),(1196,8486331036855090659496),(1197,5608458770086198108192),(1199,414381199000559647),(1201,842273197621723251),(1202,616567892599378012461369319538),(1204,1080993118353580234),(1205,71032952232058840738758770),(1206,1121523315976364201),(1207,1121520564311597170),(1208,8560329705974331457736),(1213,842274297670320242),(1214,1121511768487010418),(1216,8080516178031825715357),(1220,120410617757883),(1221,594280740356733602934993903648),(1224,15839617250),(1225,4169446089253156413457),(1226,15705161839),(1230,10671595536),(1232,409860003831472150),(1235,355810211166109718),(1236,53332421574688),(1239,129205167079583),(1241,8338770595064497520754),(1245,436899747497443360),(1246,119857237205085),(1250,1022379245001465935),(1251,103366643867762),(1254,508960090381475872),(1256,8375371313497647243346),(1257,481935743771099215),(1258,542264285204920222572702072854),(1260,544983389170819097),(1265,7896026206101379940494),(1266,1785979),(1267,15772434607),(1268,981897976048525344),(1270,69823546729544850863652978),(1273,1085495068377850032),(1274,1080983771161567264),(1275,517964540790104138),(1276,8486475169637500330190),(1281,986406526230118514),(1285,1121523315976626377),(1286,1017916332539568242),(1287,2914833287466285522969),(1288,1017933376915914866),(1291,972895730301067417),(1292,123709756268689),(1293,1085496717980950733),(1294,120960977551517),(1295,129207382007965),(1297,119311038160928),(1298,4464630041924447461405),(1300,129207382007967),(1301,129207382007995),(1302,129207784521915),(1304,127008761258150),(1305,508960090113040416),(1308,8855495597511828373670),(1309,129205234262173),(1312,534854176828936409132123234440),(1314,67707963312575267686416417),(1316,1022376496222134319),(1317,8560329705972183711912),(1318,968374537346556018),(1321,1040449725315334286),(1323,136903762043084),(1324,65892065416077300864385055),(1326,1121524412870746278),(1328,544988887400505376),(1329,130306826453197),(1331,8265069173412978876431),(1332,846779546565034098),(1336,83566574952471),(1337,1044962122311327951),(1338,819742003800834062),(1342,136354877857907),(1343,986399382491603098),(1344,1058472920455176334),(1346,1035941171979771982),(1350,1058466321506164850),(1351,129206576603278),(1354,986406526565662834),(1355,1058460275534569670),(1361,119857371635742),(1362,65289816399338940839149704),(1364,11677851755),(1368,129207784562863),(1369,986406527706718322),(1372,549502932321009693),(1374,16108011631),(1376,1058473471284396146),(1377,824246703410585742),(1378,126457662529583),(1379,932333094467453073),(1382,10671595665),(1384,129758144356527),(1385,103366643802266),(1386,571996610391591634844800704626),(1388,74960116147105199498666038),(1390,15704481907),(1391,986405979695562867),(1392,436896997979717657),(1394,102266796204086),(1395,136351656902713),(1397,103916399558813),(1398,1824007878944710662),(1400,102816485294234),(1401,8154429267762761384050),(1403,4464621025927757422624),(1404,1058449279075868826),(1405,129208119681138),(1406,113813011087535),(1407,119861331804371),(1409,124807925784691),(1410,129207784317098),(1413,8523364152535823220878),(1416,968391028141899890),(1418,1523835),(1419,9187514494833447780466),(1420,1040448076048335047),(1423,1080992565644091446),(1425,1085494517682487497),(1428,128657222688878),(1429,103915862761628),(1432,120410416210079),(1436,1040432681274720431),(1438,1035946125889749142),(1441,8302025743848803926161),(1442,103916332548273),(1443,8523373161384681005215),(1444,1080990365077692527),(1447,109412682432649),(1449,1040455772025569454),(1450,65289853522526062886723734),(1451,131957301944492),(1452,1040455773166624934),(1453,129205234262175),(1454,8006819269330750095513),(1455,8523413693780991590574),(1457,1085496716839960746),(1458,1085496716839960731),(1465,1049458018310078580),(1470,131955220553809),(1472,981846847683944480),(1474,711647911263723535),(1478,119853277708320),(1479,4501523517975896342554),(1480,113811266068653),(1481,123155906691105),(1482,1085496717980573866),(1483,981902378725728346),(1485,113260301246479),(1486,986391134678106271),(1487,96768768688283),(1488,1008893738108059706),(1490,846779546095444138),(1491,8486322025807343861928),(1493,129206643695786),(1495,65893320060420780015976506),(1496,123155772538913),(1497,1974368),(1498,123705662242846),(1499,481938492550144026),(1500,1080992568865407094),(1502,842274846889312426),(1505,7969808679346279465096),(1506,927803652155596832),(1507,1117015867520909405),(1508,15436013623),(1509,1117021365079556206),(1514,15436529783),(1517,123709286916241),(1518,927767363909312534),(1519,132503232192687),(1523,927828387811295254),(1524,9150566911256583331915),(1526,1121523315976298665),(1530,132501755133982),(1537,78617229123606),(1543,53332421509152),(1546,1058466322848104590),(1548,995357646565670929),(1556,549472143847800858),(1558,11812593819),(1561,96218006151325),(1562,128658296397871),(1564,129208053096635),(1565,824246703410593945),(1568,1053967119656853683),(1574,8634098664021563957402),(1577,355810211233259542),(1590,131951059410991),(1591,128656685785135),(1600,644064778452729887),(1603,1058470169864003759),(1605,1080993118353318063),(1615,53332488683552),(1617,1080993118353457324),(1618,132506923425937),(1628,131957100494959),(1633,977343248056573984),(1638,131956026073200),(1639,1117012562409168989),(1640,9150593986731289804832),(1641,103366643802269),(1643,842273747042107549),(1651,53332488618016),(1658,842269349196734606),(1659,118208171581593),(1660,824254950418817166),(1661,819702963084976154),(1662,819741999438757914),(1665,131955220668463),(1667,113259361722383),(1670,8855419025868774957083),(1672,8043492032711204724768),(1673,3357573159633824243729),(1674,981817156507525134),(1675,8043744286519219970071),(1678,544988887333396512),(1691,75263491412736369298186390),(1692,100615985537177),(1693,1053962166686457949),(1697,981847946591658006),(1698,123705729720470),(1702,12483256435),(1703,98967926169768),(1704,819742001586921502),(1705,126456051982451),(1706,36573806509518714615291935),(1710,15704998011),(1711,128653464657950),(1713,8855495615104014434446),(1714,74962256293718162583183510),(1717,119856432111632),(1718,126458467934310),(1722,15436726383),(1723,16644882551),(1728,1117024663345487984),(1737,119861330845728),(1753,129206576603295),(1754,1040449725315408022),(1759,824257699667894444),(1760,4169428079254035374094),(1762,4169428079254035619857),(1763,8634040080387332194393),(1770,4501550554418946785330),(1771,680086977596620831),(1775,4169428084752130891790),(1782,131957167612079),(1785,1058472370632253585),(1787,16644964449),(1788,87421510402193),(1796,56825306493165181198278796),(1799,136351925100664),(1801,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc4f6823b11b9 0x1ca404c84d112ca 0xf5211dc3b71162 0x1942130c12f10ca) (w 0x10a40228659057e 0x26c368806f14a6 0x2c2a131c0990152 0x812132c06f0836)) (q (w 0x287a135c0450e66 0xb240db427388a6 0xa0e264869a836f 0x279a143cab10d35) (w 0xa4e34d8cb90fc6 0xa56368858f0f01 0x2aa436c42af8006 0x97414681f48597))) (q (q (w 0xc641678a310302 0x2a4070812701ca 0x7d600186d10b1e 0x19bc19281b71291) (w 0xf844d38a670292 0x1a6c054812303ea 0x52600186d1097a 0x1a9a0dbc2d116a5)) (q (w 0x1afa0a4c1690292 0x1a1c086839f036e 0x43634d812301da 0x12f40b48a1b059d) (w 0x6de135812e82d3 0x96a0fac2ab0d51 0x614027825d0c1a 0x75410585e884b7)))) (q (q (q (w 0x224160888d045a 0x2dc10e4089824e 0x2de16782dd0e82 0x49e095825b025d) (w 0x1b0c360808d1351 0x327c5308196811b 0xc4c19a874e832f 0x18c34d421d9236)) (q (w 0x8b627f869a80c7 0x96e07e832515bd 0x18ca135c7ff0535 0x1bc32e428d8b9e) (w 0xb6c132429b880a 0xaae466869a84cb 0x1a6a16bc7d50231 0xf4434d42d993ce))) (q (q (w 0xb7658a87b285b7 0xb1a14dc29b0de5 0x62c34d42ed855a 0x73e0e7869a8317) (w 0x1a6a0e1c1c30d35 0x81434d42018402 0x72e0e5869a840b 0x1a7a0c8c1910d35)) (q (w 0x17434d42f183da 0x7f60fe869a80bb 0x1a6a0fdc1fb0d35 0x63434d406980d2) (w 0x85610a869a831b 0x1a6a108c2110d35 0x20d434d41c18382 0xbe60f686a085e7))))) (q (q (q (q (w 0x1a6a181c5c90d35 0x225434d430586b2 0xc3e0f68a4a8613 0x1a6a189c7370d35) (w 0x7b45af431b92c6 0xca65d2869a864f 0x1a6a195cb9f0d35 0x1d7c34d42bd857a)) (q (w 0xcbe569869a865b 0x1a6a19ac7fb0d35 0x206c34d4337890e 0xcee2ad869a8673) (w 0x25621a2c79b0d35 0x2ef434d434983da 0xd3667c869a8697 0x1a6a1a8ccf50d35))) (q (q (w 0x37b434d435995fa 0xda6559869a86bf 0x1a6a1b7c3c30d35 0x131c34d437591a6) (w 0xdfe0f6893486f7 0x1a6a0cac1ed0329 0x2fb434d438199a6 0xe16480869a8707)) (q (w 0x1a6a1c4cc870d35 0x30b434d438d95f2 0xe463d0869a871f 0x1a6a1c9cba70d35) (w 0x198c34d439591ea 0xe6e27e869a872f 0x1a6a1cfcdbf0d35 0x109434d43a79672)))) (q (q (q (w 0xece5ae869a875f 0x1a6a1e0cb310d35 0x28e434d43c38fb2 0xf1e5ef869a878b) (w 0x2b521e7cad10d35 0x7dc34d43d183da 0x2fe05f869a83ef 0x1a6a1e9c76d0d35)) (q (w 0x322c34d43d79866 0xf7e269869a87b3 0x1a6a1f0c8ed0d35 0x1e4434d43e38bce) (w 0xf9e495869a87cb 0x1a6a01ec03d0d35 0x112c34d43ef9722 0xfd6266869a87e3))) (q (q (w 0x1a6a1ffc65f0d35 0xfdc34d441b9132 0x36e06d869a87ef 0x1a6a13fc27f0d35) (w 0x7b42dd441f89c2 0x109621c869a8843 0x1a6a0a2c1450d35 0x14dc34d44278fba)) (q (w 0x104e209869a885f 0x522165c1ed0595 0x6dc34d414983da 0x86610c869a836f) (w 0x1a6a086c1ed0219 0x90434d41ed903a 0x4a6094869a8483 0x1a6a033c0670d35)))))) (q (q (q (q (q (w 0x93c34d407f80fe 0xb6016869a849f 0x231a219c0030da1 0x12ec18b443790de) (w 0x434243178bea 0x11060ae87c48873 0x2af431e80050f49 0x1842221c6d70dbe)) (q (w 0x264201440f881e 0x111e2eb86d2888b 0xfd205bcb11016d 0x10e412a82dd0a72) (w 0x220c09043f58dae 0x112608d88328243 0x2f24225cb150265 0x118e58a880288c3))) (q (q (w 0x4ac02281b30da5 0xc320d9c12f1342 0x1a146ef80a900a2 0x14621986d50db6) (w 0x4da186ca590da9 0x118209bc66d0882 0x2fa1fac3f50bb6 0xf0434240bf82c6)) (q (w 0xa0e17182828783 0x194c04f801d15c1 0x102c4dd89bd0882 0x95436f86d50da6) (w 0x14368868500d2 0xfd414183f50016 0xfd4005826a803b 0xf8c329426b8b6a)))) (q (q (q (w 0x28cc31d84170cda 0x1b6c5be86cf0da6 0x9ac03186df0daa 0x1b3a00ec01d0d76) (w 0x1b7c36a86db15ee 0x2c3ff82d684d7 0xfd41f883f502be 0x10dc3454283803a)) (q (w 0x1f5436882d7800a 0x1ffc341823f1066 0x8fe14183f50016 0x27c00284111a85) (w 0x14b40b286cf0ca6 0x1b7c36d829506ae 0x8fc35d82550da2 0x10ca00ec283003a))) (q (q (w 0x1a0c08c87d505ae 0x741fa800b0ffe 0x73c1f083048233 0x28c1c8823f805e) (w 0x28e00e81430232 0xd5c05182af0039 0x7600e81430232 0x28e1fa800b0d09)) (q (w 0x961f880250da1 0x95401283e315cd 0x119433640258dbe 0xfd436f86d5004a) (w 0xf5a012c0a30d76 0x2fc5d841198286 0x9408c82838a12 0x72012c0a3003a))))) (q (q (q (q (w 0x1b6a00ec0250bbe 0x1aec00e87ff0e62 0x28e3ff8780804b 0x2f45c641198d76) (w 0x3cc5918a7e817b 0x1194369866d063e 0x4d405e86d11a3a 0x7436a8119104e)) (q (w 0x1a1436f86bb004a 0x942ef83f50016 0x1a141ae86d4803b 0x7435d80a3017b) (w 0x942ef83f50016 0x12f41e8807a803b 0x28e25e82d8804b 0x1b545c683b104d5))) (q (q (w 0x1b5401286d10816 0xfd400e82550146 0x8dc2b741198dbe 0x5a4273830f02f6) (w 0x1b420b4c0a3097a 0x5a405180250a06 0x9541fa801d0232 0x53c51441198dbe)) (q (w 0x4640a7c1a902d2 0x2c34280a3004a 0x46600e825507ea 0x3745e188550fe5) (w 0x19c41f48bb082d3 0x2c5405e883284d7 0xfd408c800b0ffe 0xde43cc8b54817b)))) (q (q (q (w 0x2f214ac4bd11a2 0x1a1408c8003029e 0xfd412a800b003a 0x761e586c88017) (w 0x176c65140bd962a 0xc644b441198016 0x340a08cc1191436 0x149c313842f000a)) (q (w 0x1aea0a7c00b0bb6 0x162458a85550452 0x12cc2178a630746 0x189a08cc14f0232) (w 0x176c08c80051a06 0x149c1e741198016 0x5600a86c2829f 0x52157c9f50da9))) (q (q (w 0x189a00ac7d708c6 0x53e0a782d78fae 0x1b520f3c1e70d85 0xfd403787a91446) (w 0xc1468886d0860b 0x53c18981e7062a 0x16dc614430f8232 0x10d41d9844101c2)) (q (w 0x235c0d585790b4e 0x134426b8205044a 0x2c545d585050372 0x99415583030626) (w 0xc541668069115e 0x46400581e7061e 0x5541fa814f0626 0x1ada0a7c14f0626))))))) (q (q (q (q (q (q (w 0x540aac4330fae 0x6ca08cc119029e 0xfd412a868504c6 0x14bc36d414f8016) (w 0x4640d9c6270357 0xc1208cc00b0bb6 0x2c1fa8071062a 0x34444a7813683cf)) (q (w 0x1b4c11481e70da2 0x1412a86bb0daa 0x339c139866c826f 0x1b6c3678b7d0ed2) (w 0x4dc00a81370daa 0xb5a00ac00b0bb6 0x4de00585db000a 0x2e4c20981ad02d9))) (q (q (w 0xd7431a41e78386 0x13ec06a41e783ce 0x104c34681ad0152 0x1aec0e184331726) (w 0x1bfc4a7867507ae 0x162435d822903ce 0x4dc00a81430232 0x3542ed81b281ab)) (q (w 0x55400a40d58016 0x2c2ed80d5026e 0x53a00ac00b0bba 0x24f206ac6bb000a) (w 0x121436983f70f72 0x6f412a86d50fae 0x5434280d50d76 0x6f406a8be707ea)))) (q (q (q (w 0x3561fa80150d0a 0x19ea05ec58f0179 0x89c4a7829502ba 0x284402383b915fe) (w 0x14bc38285bf06f2 0x1b4436a80bd093a 0x2c5400282db004a 0x5412a83f5097a)) (q (w 0x28c1fa40bd81aa 0x340c0b940a3802a 0x2c5405e80a3004a 0x177412a83f5002a) (w 0xb3465140258016 0x284411b83b902fa 0x12f400280bd86f2 0x269c0a4810c81ab))) (q (q (w 0x1a1435d86cf037a 0x3540518d03097a 0x9541fa80150006 0x3f407240a3804a) (w 0x2f206ac4bd064a 0x177405140bd897a 0x9400180bd01aa 0x5412a83f50016)) (q (w 0x1b62005c00b0bb6 0x189c00ac6db0a52 0xbe441940258016 0xb8c2a680708147) (w 0x3565a3806e817b 0x1c403782cd168d 0xe601c865281cb 0x2e32086c42900dd))))) (q (q (q (q (w 0x1b5436f83c1026a 0x2c3ff80d08233 0x34600580d0826f 0x1c4086821d0619) (w 0x10a407080388293 0x244422a823b028e 0x16945db403984aa 0x2df42a380390da6)) (q (w 0x1ee434281490d9e 0x95423080d103ee 0x1b6409b86bb004a 0x20ca068c6d50016) (w 0x53e00181498f72 0x546ae825501a2 0x8746c940d18016 0x34520aac07100de))) (q (q (w 0x2df45cd85470072 0x20cc3dc812302aa 0x5436a80d108c2 0x1aec0058d5d026e) (w 0x151a012c255004a 0x2df401cc993133a 0x9434280e50d9e 0x95423088330f72)) (q (w 0x1b6c09b8d5d0d76 0x1b5400580150db2 0x95400a814f01a2 0x4da012c00b1aba) (w 0x191a012c0250bba 0x192a068c00b1aba 0x342091c2dd0016 0x194a068c0250bb6)))) (q (q (q (w 0x1b540a9835b017e 0x265205fc2cb0d0a 0x344091800b0232 0x34400582cb0002) (w 0x344012800b017e 0x176c01285df0002 0x1304143400b804a 0x2fe53e8bb8804b)) (q (w 0x37dc09c40d18b62 0x46600586a706ee 0x6c4091c00b0d4d 0x2e3a09cc119026f) (w 0x320a7c3a911ee 0x361d0835f0eea 0x1b4a0a9c3ef073d 0x1b5436d86390b9e))) (q (q (w 0x144b7815307ce 0x4e4006835f097e 0x36409141558246 0x10b406f40d982aa) (w 0x9f4048807300ea 0x2d46a784250eb2 0xce410281c10cfa 0x130c5ac821904ea)) (q (w 0x48c06c82990322 0x1092039c13902aa 0x7041c8867d00ea 0x64419c841b040a) (w 0x55403980690246 0x32c030812a80e7 0x21b42ac8965018a 0xf9c1f283830d0a)))))) (q (q (q (q (q (w 0x9f41d3823102fe 0x26402381c1016a 0x9d419c820503da 0x48c0c8800500ce) (w 0xa6409c807302aa 0x2545a2811e80c3 0x211c46b886d02ea 0xe4433e802300ea)) (q (w 0x106c3ca820503da 0x6440308069028a 0x8e09c81550246 0x18601180030471) (w 0x22a2033c5fd0fc1 0x12d43ae830b029e 0xc5c986d7035a 0x1ce219858706ee))) (q (q (w 0x19e001814300cd 0x25bc0bf841307dd 0x2e4c0d6834d00e6 0x1b6408c8067097e) (w 0x1a9c35d80610eea 0x24b2030c00b0046 0xc0a18b93005a 0xe42016c00b0d4e)) (q (w 0x64401689450836 0x8c0a186a700c2 0x177421c40238016 0x1a030c023005b) (w 0xcd45a4812306ee 0x17740308123075e 0x38c11c40678046 0x18403483af00ce)))) (q (q (q (w 0x20a033c0230246 0x1dca039c0b10df6 0x18403988330bba 0x8c0918377001a) (w 0x3609b80670eea 0x434b80430245 0x176c006800117ea 0x53c3864023801a)) (q (w 0x1b0c27886ed0dfe 0x1b443ae830b0126 0xcd2030ca7d06ee 0x48c01183af047e) (w 0x18419b878a80cf 0x3403385df000a 0x176c01180690246 0x1dc0a94061801a))) (q (q (w 0x19e006837502fe 0x4fc1ff839b02e9 0x1a4058878b149a 0x177c00280670b2e) (w 0x8c006822b097e 0x48c0d8812300c2 0x1a3c29c84a2801b 0x2c340883b001a)) (q (w 0x14e410940238002 0x186006800b0d62 0x186030800b15c9 0x2d9449f40678946) (w 0x1dcc05883231b66 0x1c6c021820280d3 0x3403480670a72 0x1a601180610886))))) (q (q (q (q (w 0x340348c3500cd 0xdf405b817480cf 0x3bc2ef813f0716 0x2c449f80650106) (w 0x110c0338a7d0ee6 0x44a011c02300c2 0xddc17187a903f2 0x1702030c1bb0a6a)) (q (w 0xc8c6d980651176 0x36d2033c4390046 0x10e401180698162 0x19e03386d480e7) (w 0x26ec14d8d390cfd 0x1c243898ccf0752 0x1cc368811700ce 0x48c21c84c5000a))) (q (q (w 0xec40e640678046 0x178409180670046 0x1ce31f86d880cf 0x1d61bb80a30019) (w 0x203a048cd3b032d 0x19404183610132 0xd9403086d100cb 0x4d4048808d07aa)) (q (w 0x48c0118067001a 0x1b5436f80050872 0xa6c69c861680c3 0x10e401184c5001a) (w 0x1437889a90b02 0x18403486d10f86 0x10e401180670246 0x19b40b087c480c3)))) (q (q (q (w 0x19e21c86d310e6 0xddc0068005003a 0x1842ef812300c2 0x741d881a8803b) (w 0x48c03a80610046 0x7636f80610bbe 0x1b44037841901a9 0x18421c80230b02)) (q (w 0x2ec200ec6df003a 0x2b1a030cacd1586 0x50c2848bb10156 0x2eba034c1430f8a) (w 0x9c56140758b6e 0x19c03a408d89ba 0x50c3e280050352 0x74353843900d2))) (q (q (w 0x1c92033c0230016 0x3403387090346 0x1a400281a90866 0x10e400e800b0d4e) (w 0x1a9c03485df0046 0x8e21c801d0016 0x3417c83770331 0x7400586a70046)) (q (w 0x1a9c03485df0dbe 0x760058439003a 0x8e36b85850265 0x16cc1064067962a) (w 0x344c31c873514ae 0xf6c0c384850132 0x1a1436a88330da6 0x1400e8b15001a)))))))) (q (q (q (q (q (q (q (w 0x3417880670d76 0x1b5400786d280cf 0x3e58a86bb0d0a 0x3c3ed8c8104c9) (w 0x7435d86850da6 0x1efa007c00500ce 0x3c25e896d12de 0x177400e812300ce)) (q (w 0x128436b400f803a 0x1d62ee801c80cf 0x2465c980031be5 0x24e36d824b0d6d) (w 0x3c0918433000a 0x12f44b681c4812b 0x48c0488005012a 0x17740078003003a))) (q (q (w 0x82c0bb400f803a 0x60c37a81ef0bd6 0x1aec043895e8123 0x2442d2812b0da6) (w 0x11642e182a9054e 0xd5436a86d30a26 0x1aec36d86d70db2 0x1400682f9162a)) (q (w 0x2542043c685001e 0x1b42048c00d001e 0xafc02280bd020e 0x1aec04880050da6) (w 0x2c62043c087003a 0x2463ac8361111e 0x1d603a80870d09 0x1d421980930245)))) (q (q (q (w 0xbe42b24087800a 0x13441b140938866 0x11c704855f005e 0x10b469b808f0b4e) (w 0x16c01a80910ae6 0x1b9c13e8b930286 0x11e091801d00ea 0x3b402382a50521)) (q (w 0x21c04980050da6 0x2c5400686bb0db2 0x177403a872f001e 0x742ed8685003a) (w 0x142238db2801f 0xa42023c6d5001e 0x18e456685b701ce 0x1b6436a86d30b9e))) (q (q (w 0x3c00286bb0db6 0x742ed800d008e 0x1a2006c01d0bba 0x3400586a70bba) (w 0x8a006c01d001e 0x3e0918d4d074a 0x2164074804b00fd 0x24f42c586d1076e)) (q (w 0x35d436d86bb0bc2 0x1b5400686cf0d0a 0x3c09183a50dae 0x3e00686d513ea) (w 0x101416884010da1 0x28cc35f821b0132 0x2e6c367868517ce 0x1b5400ecb7d001a))))) (q (q (q (q (w 0x3400780238db6 0x11e0d88066801f 0x1b6a025c00d1972 0x1aec36a804b003a) (w 0x760078123001a 0xedc07480f7049d 0x6c436a86cf0002 0x162c3688b81001a)) (q (w 0x6c436b85470896 0x1b6c36786d516fa 0x48c006800f1972 0x8a007c685003a) (w 0x11a007c00f001a 0x1aec36d86a70496 0x306431c401d8016 0x3f43c580571452))) (q (q (w 0x11e0068bc48047 0x1b4c01180390db1 0x1aec3678b7d008e 0x48c007800d003a) (w 0x16c412d87068047 0x3400e800f0d3a 0x1b6c01186d10b0e 0x3cc169401d8daa)) (q (w 0x2df40078ce7055e 0x251413a4023801a 0x11e1db8b3c8073 0x1b3c0588cc31161) (w 0x3400782af001a 0x11a00ec01d0246 0x384c32940478162 0x339c011840d05a6)))) (q (q (q (w 0x340078b7d07aa 0x3e091801d0da2 0x2b346368d070ed5 0x3436786bb0cae) (w 0x3e00786da803b 0x152a011c0fd1bf1 0x12e25e8189087a 0x1b52033c1630d11)) (q (w 0x1e0408e400f801e 0x177453e800d0e5a 0xb40074069801e 0x2c02386a6805b) (w 0x18c17b4075801a 0x1d43b9800d0e5a 0x1774016806900eb 0x1cb40664069801e))) (q (q (w 0x1cb40eb407f801a 0x35dc0348087801a 0x132034c00f0bba 0x1b5c50c86390b5e) (w 0x3435d86db0d9e 0x5842358914809b 0x1a4026800e811f 0x17746bb8087005a)) (q (w 0x17420d402d801e 0x48c0d8802c80bb 0x1b4c0d481f280d3 0x1a2048cacd1432) (w 0x24e58a800d0d3a 0x1b62046c1650119 0xfe436981a9003a 0x1fbc36f85810da2)))))) (q (q (q (q (q (w 0x24c03484390246 0x3c2ee800f005a 0x18e44c986d8801f 0x7600686bb0d9e) (w 0x400187d10ba5 0x3c000800d0faa 0x50c02b80608003 0x3c3538001005b)) (q (w 0x23fc56140618016 0x1b3c33886d70862 0x1a9c2198143001a 0x4030800b001e) (w 0x1dcc026808680d3 0x75a026c00f0006 0x34396800100c6 0x18e00780030ee6))) (q (q (w 0xc3b9807500fd 0x403180d1001e 0x1360008069009a 0x1761ef819100b9) (w 0x6a4031c5870349 0x1746818a190866 0x1a9c000804d00c2 0x1a6006800b001e)) (q (w 0x17468187c90865 0x28640348771001a 0x3c353804d00c2 0x1b3a02ec0010016) (w 0x17400686bb0122 0x176026800100c2 0x384c2c080f303ad 0x142433886df0a5a)))) (q (q (q (w 0x1a9c219800d0d9e 0x174000800b001e 0x1a9c000808d00c3 0x18c21940698016) (w 0x6c40068d0300c7 0x3c00586a7009a 0x7404781a880eb 0x1d400786530fa6)) (q (w 0x17403081b100d2 0x2c3538001009a 0xdfc08a40018db6 0x1140a8401d832a) (w 0x50c0c08195003a 0x7621986d705aa 0x3c026c5650865 0x176006872d162a))) (q (q (w 0x3c00085dd1725 0x5fc1e28c4080c3 0xe9c3fb8413042a 0xc00681910aea) (w 0x1b9c13e806100ba 0x4005800f0d4e 0x1b3c296806280d3 0x18e00786db001a)) (q (w 0x34dc28384751489 0x221c01b81c9063a 0x25bc0bf81df0096 0x152c0c484bd031e) (w 0x9f40018143001a 0x174373892d00c6 0x2c00786a700c2 0x292436c40378002))))) (q (q (q (q (w 0x3400187f70d76 0xdc36c851300d2 0x12e00786db00ba 0x6ec02581810e89) (w 0x3435d80370db2 0x42ee86db00d2 0x12e69c8670806f 0x2c353802d0a12)) (q (w 0x3c00080370bba 0x10e2007c5df0003 0x6fa016c0010bb6 0xde09b800d1aea) (w 0x1a94354829f0091 0xdc024c00d0016 0x1b5416982b480bb 0x8e058802280c3))) (q (q (w 0x8c379871d0da9 0x1740338acd0cda 0x384c2fd4023805a 0x18e407e806106da) (w 0x12400686cf0dbe 0x1b5401b8023005a 0xdc00688270326 0xb2011c0010bbe)) (q (w 0x201bc14307ae 0xde01b802d0506 0x3f40078e130ce1 0xb400586a7159a) (w 0x1a9c566804a8093 0xb400085df0016 0x3e00780610046 0x34367895b0da9)))) (q (q (q (w 0x42ed800e8047 0x8e5668022801f 0x10e707804309a9 0x48c41982470235) (w 0x48c021804b801a 0x10c02387728087 0xb4091800f001a 0x11e566802c8087)) (q (w 0x10c3d28d770095 0x8a021c0010bbe 0xfe436880f31c26 0x8e016800f0246) (w 0xe405581750459 0xe6016800103c6 0x1b7c36a82d314c1 0x221c19288788097))) (q (q (w 0x8c02ec4bd1436 0xba40008043001e 0x10c0118039001a 0x1746ae40398246) (w 0x10c00780230072 0xe6436940238002 0x11c00686cf0daa 0x48c0d880428073)) (q (w 0x14742cb817e808f 0x24a444589910f16 0x3c00084bd15f6 0x8c0eb405d805a) (w 0x18402e8c6e80c3 0x10c0068023008e 0x160436f40238246 0x48c00783f90da2))))))) (q (q (q (q (q (q (w 0xe4023c023005a 0x1b44058807a8073 0x1b4c32b85810db2 0x3435d86cf0dbe) (w 0x11c01c800f005a 0x177c02181230046 0x8e024800f8002 0x8c28480671761)) (q (w 0x2c00786a7005a 0x1de2005c0010bbe 0x10cc36f8581001a 0x3c01b800b0f4a) (w 0x42ed80010bbe 0x2005c2890003 0x30e4000400d8e32 0x8e3ba87cc801f))) (q (q (w 0x2016c31b0001 0x8cc0004037845e 0x10e0e380008073 0x2023c1d10001) (w 0x3e400040498202 0x18607f800080bb 0x2031c0fb0001 0x3c4000406781ea)) (q (w 0x1d614e800080d3 0x203fc2a10001 0x8d400040878546 0x23e0e58000811b) (w 0x2048c2b10001 0x201c000409385e6 0x28e3f48000812b 0x205bc7b10001)))) (q (q (q (w 0x28ec00040c59456 0x3364c480008197 0x2e82068c94d0001 0xca400040d98016) (w 0x39e196800081bf 0x203cc0790001 0x93400040e990ce 0x3be197800081db)) (q (w 0x2078c89d0001 0x244c00040f38f6e 0x3de391800081eb 0x207cc7630001) (w 0xaec00040fb92f6 0x3fe4be800081fb 0x2080c9b30001 0xd2c0004107941a))) (q (q (w 0x4561a880008227 0x208bc3810001 0x28b40004119938e 0x4763f380008237) (w 0x208fc3890001 0x26bc0004123871a 0x4d618380008267 0x209bc9810001)) (q (w 0x29a4000413995d6 0x5163398000827f 0x20a7ccd70001 0x76c000415196b6) (w 0x5561cb800082a7 0x20aec3dd0001 0x64000416184ce 0x5ce43a80008033))))) (q (q (q (q (w 0x2060c0c10001 0x1754000417589de 0x5f6490800082ef 0x20c1ca8d0001) (w 0xf64000418987a6 0x65652e80008327 0x20cbc2210001 0x97c00041998fd6)) (q (w 0x69657880008347 0x20d9cb9d0001 0x1cfc0004125824a 0xf601e80008377) (w 0x20dec7c70001 0xd3c00041bf8f1e 0x40e08180008387 0x206dc0db0001))) (q (q (w 0x9fc00041b5836a 0x35e06b8000838b 0x2042c0850001 0x1ac00041c78a2e) (w 0x1ae00581268003 0x5fa005c00b0111 0x69403c80898612 0x49e007802280f3)) (q (w 0x1c820e4c77d1771 0x1aac5dc41cb90c6 0x5fc17d8280839b 0xb3c04881110e52) (w 0x2cc408839d14ae 0x1fc501814711ba 0xb140458049076e 0x49c00784bf124e)))) (q (q (q (w 0xeec00781cd011e 0x1dd4121408b801e 0x2fa093c00f0db2 0x2340aa40bf8776) (w 0x3c04580bf039b 0x9ec0c5816083a3 0x2a143b486768317 0x4dc36d81270b0a)) (q (w 0x74404780050316 0xeec3ba83330116 0x13404581cd001e 0x13600787750776) (w 0x102c34b82090e35 0x1df436887570f82 0x2b7432582128117 0x33f43684127801e))) (q (q (w 0x21c22b80e1026f 0x5a432d41cd897e 0x4444ec808b05fa 0xb3c23e86850a92) (w 0xe8c1da89f30ec2 0x1b4405c80cd089e 0x1b7c00683690056 0x37c0b68385034e)) (q (w 0xf1c0bf82010656 0x3c09381cd0072 0xf6026803d011e 0x1b9c496837b1725) (w 0x13201ec04d007a 0x66a01ec03d0bb6 0x1240e7811d0982 0x29f4304828e8117)))))) (q (q (q (q (q (w 0x22c2ed834102a6 0x1a06fc04d007a 0x22c1dd819d0bb6 0x234080857a8223) (w 0x22c25f81110bb6 0x12401e804d01be 0x1bbc5f48720807b 0x324345404d8396)) (q (w 0x32601381c48117 0x37e01e800d055d 0x4bc070804501ad 0x3436741018256) (w 0x1b5c3698abd00a2 0x37c00186a70d56 0x2940804051807a 0x1b3c607841506ce))) (q (q (w 0x1df43698449171a 0x2940fa86b0814b 0xf400686850efa 0x176c36a803d13ca) (w 0x7645c940a580a2 0x29602881cf014a 0x1a9c3678d550dad 0xf434c40df8dbe)) (q (w 0x1df4052800d033a 0xb62028c0510bb6 0xdbc2f040a58982 0x1440e780a5023a) (w 0x4461dd88328203 0x29f402881010c12 0x23443d68118824f 0x12fc093808d01ea)))) (q (q (q (w 0x452080c0510202 0xe844194115835a 0x130416c87750e0e 0x49e01e81010bb6) (w 0x7f40bf827702c1 0x13ca0b4c18b0382 0x1b6c0a981cf036a 0x20fc440416d8bb6)) (q (w 0x3e40da80e1054a 0x2541d1808f023a 0x176c01e816d097e 0x5b60288101024e) (w 0x19b407082a50c25 0x73c09a80f9036a 0x5d44e9419b811a 0x5fc1d181c1023a))) (q (q (w 0x12fc38680d1012a 0xf40b686ff0336 0x40409381530316 0x19c06d403d80a2) (w 0x62c093803d125a 0x36201ec0510202 0x845d840518376 0x256031813c8043)) (q (w 0x8a01ec1890079 0xed422640d18bbe 0x5e41c940d988ce 0x113c23582b91656) (w 0x21c0d280790056 0x36e01e80ef011e 0x8c26085df0325 0x8e01e85df007a))))) (q (q (q (q (w 0x36c41c81cf0391 0x1eb42b040ef839e 0xf42ef80ee8203 0x6dc222820681df) (w 0x149c16482e70d0a 0x107c353800d0676 0x35c02282270efa 0x3bc04381930aba)) (q (w 0x27e425841278046 0x2cf4059842302d6 0x2143424017802e 0xf0c35380170da2) (w 0x157409381fb1656 0x36c01e80d70326 0x8c077807f010e 0x177c06d877d07da))) (q (q (w 0x8540bf4017807a 0x12400b40238252 0x5e0648016810b 0x1a62064c10100e9) (w 0x3400b819d010a 0x37046b540178efa 0x60410080230d9e 0x74c6b68ccd04ba)) (q (w 0x89c0e786a70866 0x8c05486848047 0x69400680450bbe 0x1df401e80d7026a) (w 0x73c00b86a70866 0x19c1294023801e 0x5c0528023010b 0x29601e80d10047)))) (q (q (q (w 0x6743be80db0d31 0x1a62068c023001a 0x294068825300ba 0x5c011800d033a) (w 0x62401e85dd0efa 0x5e09086de801b 0x1b3c36984890cd9 0x940a940238db2)) (q (w 0x222a012c00d0682 0x3406b811d0982 0x34602480a5839e 0x20ca06bc12b1075) (w 0x26406b80db93ca 0xe3c0f081130482 0x19c07c85dd04a6 0x1cb406888870982))) (q (q (w 0x940e7800d007a 0xf42ef80a501c2 0x322052c0bf004b 0x34052808d11a2) (w 0x177c0478025097e 0x1143ca400d807a 0x17740064025825a 0x21a006c189007a)) (q (w 0xa7c1a3403d811e 0x22442f740a595ba 0x20cc5738d5f1016 0x25c05c84a9116e) (w 0x3643fe844f08d2 0x40c11386990bc2 0x24442a803d0072 0x24c14980790056))))))))) (q (q (q (q (q (q (q (q (w 0x23c03f81e1001a 0x24e36f81eb005a 0x1b6404bc59f0d9d 0xf0c3538583017f) (w 0x40c049817f031a 0xb436f803d0072 0x1ab201ec00d011e 0x24e35986a90212)) (q (w 0x1a2c4378ab90ccd 0x18e414b86d28193 0x1bcc3a540d18db2 0xe8c40881590e92) (w 0x114422786d10172 0x1a1206bc28506d2 0x76401580d7110a 0x11436f809104a6))) (q (q (w 0x69403c817f078e 0x177c047839500fe 0xf6006803d005a 0xd8a045c8170115) (w 0x5f407b83c31606 0x9c6b140d7823e 0xf2077c32b03c2 0x26449b40f78092)) (q (w 0x108c05940f98256 0xb341de88a70806 0xcac0f086210a4e 0x3842f080251606) (w 0x23c03388870192 0x3dc38382a5007a 0x9601e80e1026e 0x1a1467d80f90da1)))) (q (q (q (w 0x5f411380e71606 0x23c070802500ea 0x221c2598707053e 0x1ab2012c03d01ee) (w 0x183c35a86b3144a 0x1b44033866d0116 0x38400686df056e 0x3dc01284c3007a)) (q (w 0xf2012c025014a 0x375203ac02506de 0xf2045c2270e0e 0xf2012c025066e) (w 0x8a052c08f0656 0x1d401280f700ce 0x1b4a011c03d01c2 0x16a43b280258092))) (q (q (w 0xf40c986df0966 0x9203ac0230866 0x384033866d01a6 0xf403a8add0866) (w 0xacc19540258046 0xf4011802505be 0x33ec3684023811e 0x38401780271176)) (q (w 0xf402488390efe 0x9600680230206 0x40c01e80491795 0x8c0128293001a) (w 0x96011803d010a 0x3425e8b050655 0xf419b802480eb 0x1a140aa80d0810b))))) (q (q (q (q (w 0xacc03b817f0072 0x1d42ef8395014a 0x23c011800d004a 0x340d88085007a) (w 0x1abc4e686a88047 0x24c6a840258d6a 0xf656e83470b12 0x1d622d84eb0165)) (q (w 0x1a4c346828d0d15 0x2c7c307881680ef 0x23c07780d6810b 0x1adc3684093805a) (w 0x1d43688085014b 0x3402480930986 0x1d4a03ac02d01c2 0x4b402280e71606))) (q (q (w 0x216070812b0132 0x4ac04284971a2d 0x64c38380e10d96 0x19c01e85dd107e) (w 0x8c01680750092 0x4540d68088807b 0xb403386a280eb 0x2e5a016c023007a)) (q (w 0x2bcc19f403d83ba 0x15642d3887d14ae 0xe0c04084ed057a 0x1fc04881390a46) (w 0x104008801f0056 0x1e404382990bba 0x15745054067801a 0x3406383fd059e)))) (q (q (q (w 0x239c167408194ae 0xcfc04084d705c2 0x1b92040c00d15e6 0x1a140cf874900be) (w 0x6c26c85a301ba 0xb2401282e512e2 0x113c43c83a308a6 0x6e3688c4d019a)) (q (w 0x20fc1a3858f0049 0x1b4405c801b1072 0x5e40f482010102 0x19c0b882b91656) (w 0x104015801f0022 0x40c01185dd0532 0x23c03c807f010e 0x222008c02d001a))) (q (q (w 0x24408b401b804e 0x9601380bc803f 0x29043a4861f0da9 0x2d3c481859b0b3a) (w 0x1dc1ac884709ae 0xf0c024802f117e 0x5e400f8171004a 0x8c2ee80750036)) (q (w 0x44070800d005a 0x339c255401f811e 0x844218804902ea 0x8c2ee801b0656) (w 0x23c008800d0206 0x46016801f0526 0x1a9c00a858f0221 0x40c00880158866)))))) (q (q (q (q (q (w 0x1b42008c00d005a 0x23c0d2401b807a 0xa94440401f8022 0x177402480a302ea) (w 0x3fc07083a30072 0x40c0118011003e 0x8c2ed800d005a 0x48c0788b2a8023)) (q (w 0x6541a2401f826a 0x62c100801f0986 0x9dc2138169023a 0x34011819102c2) (w 0x9dc21380270022 0x440c8802302c2 0x83a006c189001a 0x223416081a103aa))) (q (q (w 0x3428f86d68023 0x3200fc5a91aa6 0x11c28540238796 0x314c0064025864a) (w 0xb62c48476804f 0x22017c00d104e 0xbc0af80bd00aa 0xb2004c045003e)) (q (w 0x1c1a016c00d0356 0x15ac332403d800a 0x12cc54b854f0e82 0xe8c1e6832710fe) (w 0xb8c03785db121a 0x26404d80a90da2 0xf42c4800d025e 0x7e00f802f005a)))) (q (q (q (w 0x1b7a017c005005d 0xf636986d51a3a 0x1b442ed802f0bbe 0x26016801f0012) (w 0x2400682cb00b1 0x4a004c6a70d0a 0x314c51986bf0132 0x7a45ab401386d6)) (q (w 0x124023802500fe 0x63c0b0401f818a 0x27a436a402584f6 0x343428d402d803e) (w 0x11c0a7802d0dd6 0x1784012801f001a 0x10c0bf402d8012 0x9b404380e9031e))) (q (q (w 0x12cc000402f84d2 0x38401782270aa2 0x2f9c085856b0132 0x3436786df0fde) (w 0x1c1c004802d0bba 0x1b52016c685003e 0x10636d86cf0026 0xb601684c10001)) (q (w 0x2e6c36a821b0da1 0x3402086db0d9e 0x340c10f40418bba 0x1040168add001a) (w 0x11da016c5db0d0a 0xb43f7800d0a76 0xa45d5402d8d9e 0xb8c05e80711026))))) (q (q (q (q (w 0x128c0164041805a 0x16c31c40438012 0x1b5436d840508f2 0xefc2ed806f017a) (w 0x10c2c287db0dae 0x4e40654043805a 0xea41bb843f1a1a 0x1438284590df2)) (q (w 0xbe402085dd0e1e 0x10c006852f005a 0x962ed8009004a 0x10c01285db05e1) (w 0x12cc3014025801a 0xddc6b2802f121a 0x1d9457684b68083 0x29c00286df0da6))) (q (q (w 0x4b407080410da2 0x941bb812f0132 0xb400484f5098a 0xfa020c0250fde) (w 0x9402080451502 0x1f2020c02d0012 0xb402083770986 0x46a020c0250012)) (q (w 0x10400340438646 0x94004802d06ee 0x1bc2028cd08083 0x142ef857d0dfa) (w 0x10401280090946 0x13040214041805a 0x9402080068093 0x1e004802d06ee)))) (q (q (q (w 0x94016815f0bc1 0x1c00682f105f2 0x42cc89d08083 0x1be400287050752) (w 0xddc17c87250082 0x17340128009005a 0x600680070a5e 0xc8c0238b631025)) (q (w 0x124016800105c6 0x15ac5b94009805a 0x30d43908a7300de 0x9401680090986) (w 0x3400385350b9a 0xdcc18889f68013 0x10246528649181e 0x2f1c38489bb080e))) (q (q (w 0x14d401283410e26 0x1b4400085df001a 0xb40038009000a 0x22fc04580868083) (w 0x10c28584b30a7e 0x140208323008e 0xb400080070b9a 0x34742ef883c8083)) (q (w 0x1c8437b80050e06 0x14d400080090082 0xb40068025000e 0x161c23b40018d0a) (w 0x4367853b0866 0x260028007801a 0x161c00683cb0db5 0x2438380010866))))))) (q (q (q (q (q (q (w 0xd0c053840e804b 0xb62c383f3075a 0x117c01682d11025 0xea42c384f708ba) (w 0x329436c856b0866 0x176c36f80090da6 0x9400382df0716 0x278a000c6850002)) (q (w 0x1e3d7816300ae 0x1a9a004c1450001 0x9656e88330b12 0x4031802d8012) (w 0x1c1c00f8adc8083 0x70c36d40499066 0x40d187da80ab 0x512020c0490082))) (q (q (w 0x64099404980c6 0xbe40248063127e 0x400680411a06 0x30ec01040418bc2) (w 0x176c02040218286 0x2b64300865c8093 0x1aba02cc099193e 0x2b9c30580590cd6)) (q (w 0xfec2298099015a 0x114444f81410986 0xc4014814515be 0xa7c000800d0182) (w 0x166024829f05d6 0x215a02dc49b0e25 0x4941928a291086 0x2c409d802f006e)))) (q (q (q (w 0x96c02c8001001e 0x68c000402f8002 0x58c41f8792806f 0x120202fcacd0f5e) (w 0x1b4402f88611c26 0x10400085db006e 0x176c02d802f00b2 0xdc02c402f8082)) (q (w 0x12437e8110806f 0x2d8a017c02f006e 0x40238db30646 0x176c01f40378082) (w 0xbc02080010162 0xbc000893f00b2 0x209c017c00100c6 0x2436c403f801a))) (q (q (w 0x126006802f0a6a 0x5ba01bc037007d 0x1437b87031a3a 0x12442f8037107a) (w 0xbc29a80410002 0x2017c03f001a 0x19c2017c02f00c6 0x30201bcc3b00ae)) (q (w 0xbc0a1813d0052 0x50c09e80370002 0x40318001005e 0xde0a181bc805f) (w 0x7e01785df003d 0xac0d288250a15 0x243c5804702a2 0x177c681402b8002))))) (q (q (q (q (w 0xac017800d014a 0x1bf434e401f803e 0x4cc3c280190bbe 0x7c6a280090162) (w 0x260178001001a 0x240de84af1b65 0xba004c02f0002 0x31bc01240198bba)) (q (w 0x1b6200fc00d0012 0x68c36787db0b3e 0x7e0008009003e 0x2400682cb0059) (w 0xae42f8000804b 0x2400f80251652 0xe1c6e38064805b 0x14d417c86f70e42))) (q (q (w 0xac00c86fd005a 0x34004801f004a 0x7a004c02f0002 0x40048165037a) (w 0x60008063005e 0x1b5c31c8dc50db5 0x1ea004c6d10d9e 0x283c36740198166)) (q (w 0x7e32986850d4e 0x4b404c80e102e5 0x40a9800d18a6 0x40a9800d00a6) (w 0x1b3c0a68652804b 0x1b44342800d0daa 0x32015c0010032 0x14045a1402d97ce)))) (q (q (q (w 0x17423581bf1012 0x12f40a182530296 0xb4017c0010352 0x400c87490056) (w 0x34373801e8033 0x7e00f800c8057 0x10cc35385dd002d 0x64015801f0006)) (q (w 0x141c5ca817e8033 0x464023818f04a2 0x12f407a810701f6 0x94342401f8002) (w 0xb6373802b8032 0x194c441809d042d 0x10cc001801f0d0a 0xac01685dd0032))) (q (q (w 0x1b3c53880268033 0x163c05f40278d4e 0x6401384330d4e 0xc01240198d0a) (w 0x5ca013c6850032 0x269a015c001016a 0x1a1432986d1013a 0x3840008153001a)) (q (w 0x6600c80270056 0x9e00085db038d 0x51a015c3b701e5 0x184673802d88a6) (w 0x45be800313ea 0xb2020c5db007f 0x45c68c9f00c2 0x10436f84170006)))))) (q (q (q (q (q (w 0xb636a86530032 0x2df2020c82b0ca5 0x6413580410bb6 0x10636a802d0da2) (w 0x1b7c00b80cf0221 0x1b443dc809f0082 0x209c00086d5005a 0xb63538653001a)) (q (w 0x15404a40418bba 0x61414581670093 0x3401581a90dae 0x71c00b40538002) (w 0x6400080530da2 0x10401686a70d9e 0x3200bc02d0bbe 0x2004016c6d90c7e))) (q (q (w 0x6200bc0170082 0x10600080170332 0x5c04681330031 0x114c44f40538002) (w 0x6cc0108031139a 0x86000808d00c2 0x840cb89c50da5 0x436d80530db2)) (q (w 0x10400b86cf0032 0x12a010c5db0daa 0x55c31c8acd1762 0x1b7c20b81990da2) (w 0x1b3c00c86d50042 0x8600080170ca6 0xc6000808d0265 0x1b7c00081990185)))) (q (q (q (w 0x8401883bb0bba 0x3441380170032 0x6600081c6802f 0x46a010c06113a9) (w 0xc600084bd064a 0x5fc274849112d5 0x5dc0188a110072 0x1aa01cc001097a)) (q (w 0x1a9c36b809b0b1a 0x1b4a020c6850ca6 0x1b543dc843b0492 0x3434286530d4e) (w 0x5c1a081530da2 0x12f4021404b8002 0x1b7a02ac00100a7 0x194c35386d70b96))) (q (q (w 0x1b5404d826080af 0x54c34286530d4e 0x1bc20282e30682 0x54c020800c80b3) (w 0x10600080170682 0x1660008059002d 0x54c05e804514e9 0x16e00080170682)) (q (w 0x12a02fc005002d 0x402d805f0352 0x12c17c86988097 0x3402d805f0036) (w 0x400b834102a6 0x153200dc0410bb6 0xb8c02c87a31806 0x54c353809b00de))))) (q (q (q (q (w 0x1a1432980010682 0x964353404b802e 0x166000834102a6 0x1b6436d80cf1765) (w 0x16441985350a5e 0x2b9c006804b0da2 0x26c00d88010dbe 0x5c1a081530d4e)) (q (w 0x6e34286530002 0x102025c3311829 0x14c00b401b8036 0x10602f86990002) (w 0x1dec006802f00e5 0x5c1a081530006 0x6c37385dd0002 0x54c219800d00ae))) (q (q (w 0x177400080170682 0x2e3200dc01b0dce 0x212436a809f0042 0x54c353858f0ca6) (w 0x39436885dd0682 0x8600080170036 0x54c35387ff0081 0x5c01080010682)) (q (w 0x5c00680550596 0x4030804a8043 0x1b4c2d68714805f 0x3436b858d005e) (w 0x54c2ed86a7005f 0x8400d80170682 0x163403940418002 0xd040a986a70dae)))) (q (q (q (w 0x84020800d0002 0x20e419e4041802e 0x95c11381328097 0xd040a986a7030a) (w 0x1b5c039800d0002 0x1df4573801b001a 0xd040a980210082 0x6c01b8001002e)) (q (w 0x1ac0064017802e 0x89c12e401b8002 0xae000802a8043 0x10636782d31399) (w 0x6a007c031001d 0x14e35386d70152 0x4bc1b885ed0c29 0x2a460789a901d6))) (q (q (w 0x1a9c36a86db0da6 0xd940c38a8e80af 0x1b4c0298c0f0da2 0x3c00086d513ea) (w 0x1a1400c8bd50032 0x15e02b86d080b3 0x5ec0bc81b50571 0x9f408c8349008e)) (q (w 0x40468017001a 0x94365405b803e 0x402c81530682 0x2f541224059801e) (w 0x91202fcac50da6 0x1b5c3698bd50a72 0x176c02c4061801a 0x13a43998ac080cb)))))))) (q (q (q (q (q (q (w 0x11fc272817f044e 0x1ec04c860b07f6 0x425e8177001a 0x2a462986e280cf) (w 0x3c00680670da2 0x912033c06500b2 0x19c35686a90a76 0x1ea033c00f001a)) (q (w 0x19c3bd87b51bae 0x10c0008065001a 0x182021c001097a 0x10e3428043001e) (w 0x2a8c01d4061804a 0x176c29d801f00c2 0x3c02c804302a6 0x177401dc001001a))) (q (q (w 0x1a9c0548bdc8087 0x1401586d1001a 0xac0d4805e8057 0x166006803b0002) (w 0x6c0c3809901c5 0x1b5c02c80530da2 0xac0d4877d0d4e 0x1a14021803b0002)) (q (w 0x28400081828057 0x7c02d80251076 0x3401581530a76 0x2e6c246401f8002) (w 0x1b5421986cf16fa 0x10cc413849c8057 0x6401889e5194a 0x7c3538b93001a)))) (q (q (q (w 0x1b3c5cd8dde8063 0x1b5c36a8433001a 0xcc402e8c148077 0x15a428a40438002) (w 0xe8c1d5861d0ac6 0x4c421f83eb009e 0x974113823d0016 0x1b4c4f284590586)) (q (w 0x13d401d83410086 0x10cc054858f04a6 0xc436b81850daa 0x4006801f0d4e) (w 0x10c015400b8602 0x4129883313ca 0x1a9c29c84330b1e 0x10ca015c00d003e))) (q (q (w 0x4201dc01f01be 0xb0c1b08271008a 0xec1c5862b05a2 0x1b7c205802b0a7a) (w 0xc436b81850016 0x2e4c036800d0daa 0x1a1400f84330d4e 0x402381b48017)) (q (w 0x442ee800a8023 0xae000801f04a6 0x1b3c5c2848d0dad 0xbd41b28bdb0e7a) (w 0xc7c167835305fe 0xc8450e80d90856 0x50c006846b00ba 0x5c008800b0866))))) (q (q (q (q (w 0xc6000801f04a6 0x614271831702b5 0x1b6c36b86df10f6 0x5c05d8001001a) (w 0xc40d484210866 0x1a9c08284f5001a 0x4400585df0926 0xac000801f04a6)) (q (w 0x10436d400b8d0a 0xab41b882c68023 0x17946738409080e 0x1ee4054803310b6) (w 0x16ac008810d0da2 0x5c00086db05a6 0x19b400586d90b22 0x11540a340118bb6))) (q (q (w 0x1ca00fc05d0002 0x1ee4015c00d0016 0x4636a8011003e 0xbbc1b883c905d9) (w 0x1c7424f885b0bca 0x436d82d30b56 0x19b400586d90b22 0x79400d401f8bb6)) (q (w 0x2f5436b801f00ba 0x1a9c00086d50022 0x5c086810e8023 0x1b54369845900ae) (w 0x462ed8011001a 0x2c0088bd50059 0x4c36740118d0a 0x7fc000800d035e)))) (q (q (q (w 0x1b5440086df0db6 0xbe40088bca8027 0x44009800b001a 0x88c0f240138d4e) (w 0x340008be71736 0x7ac419401b800a 0x1acc35c880b0a6a 0x44005800d0036)) (q (w 0x6c41c81f08037 0x10743aa401f8016 0x5c00f806f05c6 0x4e00888010026) (w 0x44009803d0da1 0x2c02540138036 0x6c00880130efa 0x4634280250d0a))) (q (q (w 0xaa009c00b0775 0x4421986a70b1e 0x57413c80fc8037 0x3ea00fc0170002) (w 0x5c13c801f003a 0x3400d803502a6 0x2e4c00082530016 0x4e408c401d8022)) (q (w 0x400d801104a6 0x6e2ee8011803a 0x2004006800b120d 0x94009c01b0026) (w 0x17409c813e8037 0x36042c0804c803b 0x7c0dc801d0056 0xc2198253036a)))))) (q (q (q (q (q (w 0xd041dd85df0036 0x2c00885dd0a76 0x40098153001a 0xc3b9802a803b) (w 0x442ee801d0036 0x2dc26b80ec8037 0x108c057826f142e 0x1774000808d002e)) (q (w 0x743e88022803b 0x17741dd85df0d26 0x6c00580110026 0x20ec0118bb48027) (w 0xeec2ee801b0026 0xeea005c00b0022 0x2b403d4011804e 0x402a85e10072))) (q (q (w 0x2a52009c00b002e 0x6e00b8001015a 0x4600880130775 0x6c00682f90291) (w 0x6e00580190022 0x173c31c81630091 0x5c36a86db0da6 0x18c3d7401d8016)) (q (w 0x6e00d801c803f 0x7c200ec063000d 0x2c4406a80238ffe 0x1a9c00b8001015a) (w 0x8e01186a6804b 0x20f43908d3b14c1 0x8c002864d0a6a 0x176c00980250da2)))) (q (q (q (w 0x2c00680110036 0x4400c80148023 0x14400340158bb6 0x540098072800f) (w 0x4421986a70b1e 0x24ec0054011801a 0x4e005801d002e 0x2c00b8163003d)) (q (w 0x10044978aa4802b 0x2b467b8429162e 0x7400b81630002 0x2c00b8163037a) (w 0xbc01f80088033 0x2c00686a70daa 0x262f080110032 0x6636c8bd5012d))) (q (q (w 0xbc441c898b1065 0x3400a80090022 0x540028018802b 0x1a004c0110012) (w 0xe00580090006 0x10c4246806909f1 0xc36b85090d9e 0x240a18433006e)) (q (w 0x36a001c0110016 0xc2ed877d001e 0x1e008800d158a 0x442004c5db0005) (w 0x2b1400380090efa 0x20a003c011001a 0x303c3688365015a 0x5c36a86d3007a))))) (q (q (w 0xc00385db000a 0x8404340038016 0x4ec09e80990052 0x1a9c2c58069030a) (w 0x1b5c28481430866 0x3400880130006 0x59402440038016 0x177c0058003002e)) (w 0x18c0b940038006 0x400580030156 0x2e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h69 h95 h96 h126 h128 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z405,Z1440,(R u63 Z2388 63),Z3964⟩,⟨(R u69 Z664 69),(R u98 Z1838 98),Z2733,Z4127⟩,⟨Z917,Z2042,(R u63 Z3024 63),Z917⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1232 u96 96),Z2255,Z3765⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),(R u128 Z2473 128),Z4029⟩,⟨Z723,(R u69 Z1893 69),(R (R Z2800 u114 114) u126 126),Z4160⟩,⟨(R u18 Z981 18),Z2063,(R u128 Z3114 128),(R u18 Z981 18)⟩⟩,⟨⟨Z288,(R u82 Z1316 82),(R Z2300 u173 173),Z3909⟩,⟨(R Z590 u140 140),(R u63 Z1571 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4055⟩,⟨(R (R Z776 u95 95) u111 111),Z1958,(R u128 Z2900 128),(R (R Z776 u95 95) u111 111)⟩,⟨(R u69 Z1052 69),Z2117,(R (R (R u62 Z3200 62) u64 64) u190 190),(R u69 Z1052 69)⟩⟩,⟨⟨Z336,Z1370,(R u62 Z2339 62),Z3936⟩,⟨Z618,Z1780,Z2647,Z4103⟩,⟨Z807,(R (R Z2009 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z807⟩,⟨(R u82 Z1113 82),Z2170,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,Z2228,Z3547⟩,⟨(R u1 Z423 1),Z1447,(R u63 Z2396 63),Z3970⟩,⟨Z675,Z1850,(R Z2749 u119 119),Z4131⟩,⟨(R Z941 u17 17),Z2046,(R u63 Z3031 63),(R Z941 u17 17)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1248,Z2259,Z3854⟩,⟨Z531,(R u62 Z1509 62),(R u128 Z2477 128),Z4038⟩,⟨Z736,(R u34 Z1906 34),(R u63 Z2808 63),Z736⟩,⟨(R u82 Z1000 82),Z2076,(R u63 (R u62 Z3125 62) 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3916⟩,⟨Z597,(R u98 Z1735 98),(R Z2615 u179 179),Z4061⟩,⟨Z781,Z1971,(R Z2908 u119 119),Z781⟩,⟨(R u69 Z1059 69),(R u34 Z2131 34),(R u63 Z3239 63),(R u69 Z1059 69)⟩⟩,⟨⟨Z346,(R (R Z1390 u95 95) u123 123),Z2357,Z3944⟩,⟨Z630,(R (R Z1796 u67 67) u97 97),Z2680,Z4109⟩,⟨Z814,Z2016,Z2965,Z814⟩,⟨(R u82 Z1120 82),Z2190,Z3321,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1211,Z2233,Z3632⟩,⟨Z501,(R Z1471 u157 157),(R u63 Z2402 63),Z3976⟩,⟨Z713,(R (R Z1875 u5 5) u33 33),Z2753,Z4138⟩,⟨Z961,Z2055,Z3071,Z961⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1265,Z2269,Z3896⟩,⟨Z557,Z1534,(R Z2483 u111 111),Z4044⟩,⟨(R Z750 u143 143),(R u98 Z1936 98),(R u63 Z2817 63),(R Z750 u143 143)⟩,⟨(R u82 Z1010 82),Z2091,(R u63 Z3135 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z318,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3924⟩,⟨Z606,Z1746,Z2623,(R (R Z4068 u32 32) u96 96)⟩,⟨Z788,(R Z1983 u167 167),(R Z2934 u185 185),Z788⟩,⟨(R u69 Z1069 69),(R u98 Z2151 98),(R u63 Z3243 63),(R u69 Z1069 69)⟩⟩,⟨⟨Z393,Z1398,Z2368,Z3950⟩,⟨Z647,(R u34 Z1812 34),(R Z2696 u114 114),Z4114⟩,⟨(R Z827 u96 96),Z2025,(R Z2989 u50 50),(R Z827 u96 96)⟩,⟨(R Z1153 u151 151),(R Z2195 u171 171),Z3352,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1218,Z2250,Z3651⟩,⟨Z512,Z1490,(R (R Z2456 u64 64) u176 176),Z4017⟩,⟨Z719,Z1886,(R Z2776 u50 50),Z4155⟩,⟨(R (R Z969 u67 67) u81 81),Z2059,(R (R Z3096 u64 64) u188 188),(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1285 u73 73) u81 81),Z2276,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1552 u96 96) u126 126),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4048⟩,⟨(R Z772 u111 111),(R u98 Z1948 98),(R u63 Z2824 63),(R Z772 u111 111)⟩,⟨Z1023,(R (R Z2112 u73 73) u97 97),(R u63 Z3139 63),Z1023⟩⟩,⟨⟨(R u69 Z329 69),(R Z1364 u155 155),(R u62 Z2332 62),Z3930⟩,⟨Z614,Z1766,(R (R Z2641 u119 119) u123 123),(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z798 u32 32),Z1997,Z2947,(R Z798 u32 32)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z1103 82)⟩⟩,⟨⟨Z401,Z1428,(R Z2379 u126 126),Z3956⟩,⟨Z654,(R u98 Z1828 98),(R Z2721 u181 181),Z4120⟩,⟨(R u82 Z906 82),Z2031,(R (R Z3016 u114 114) u126 126),(R u82 Z906 82)⟩,⟨Z1158,Z2205,Z3488,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨(R u1 Z411 1),(R Z1441 u96 96),(R u63 Z2390 63),Z3965⟩,⟨(R Z667 u73 73),(R u98 Z1839 98),Z2736,Z4128⟩,⟨Z924,Z2043,(R u63 Z3025 63),Z924⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1233 u96 96),Z2256,Z3773⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),Z2474,Z4030⟩,⟨Z724,(R u69 Z1894 69),(R (R Z2801 u114 114) u126 126),Z4162⟩,⟨(R u82 Z997 82),Z2064,(R u128 Z3115 128),(R u82 Z997 82)⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1319 82),(R Z2302 u173 173),Z3912⟩,⟨Z593,(R u63 Z1572 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4056⟩,⟨Z777,Z1961,Z2901,Z777⟩,⟨Z1053,(R u34 Z2119 34),(R (R (R u62 Z3201 62) u64 64) u190 190),Z1053⟩⟩,⟨⟨(R u69 Z340 69),Z1375,(R u62 Z2343 62),Z3937⟩,⟨Z621,Z1789,Z2652,Z4104⟩,⟨Z808,(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z808⟩,⟨(R u82 Z1114 82),Z2174,Z3317,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,Z2229,Z3553⟩,⟨(R u1 Z424 1),Z1455,(R u63 Z2398 63),Z3971⟩,⟨Z701,Z1852,(R (R Z2750 u119 119) u125 125),Z4135⟩,⟨Z948,Z2047,(R u63 Z3035 63),Z948⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1259 u17 17),Z2262,Z3866⟩,⟨Z544,(R u62 Z1510 62),Z2479,Z4039⟩,⟨(R Z747 u143 143),(R u34 Z1916 34),(R u63 Z2811 63),(R Z747 u143 143)⟩,⟨(R u82 Z1007 82),Z2077,(R u63 (R u62 Z3126 62) 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z309,(R u82 Z1328 82),(R Z2324 u111 111),Z3918⟩,⟨Z598,(R u98 Z1736 98),(R Z2616 u179 179),Z4062⟩,⟨Z782,Z1974,Z2912,Z782⟩,⟨(R u69 Z1063 69),(R u34 Z2135 34),(R u63 Z3240 63),(R u69 Z1063 69)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1392 u95 95) u123 123),Z2359,Z3945⟩,⟨Z631,Z1799,Z2681,Z4110⟩,⟨Z816,Z2019,(R u62 Z2966 62),Z816⟩,⟨(R u82 Z1121 82),(R Z2191 u171 171),Z3325,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z184,Z1212,Z2235,Z3639⟩,⟨(R (R Z506 u66 66) u73 73),(R Z1473 u157 157),Z2435,Z3977⟩,⟨Z716,Z1880,(R u62 Z2755 62),Z4139⟩,⟨(R (R Z964 u67 67) u81 81),Z2056,(R (R Z3092 u64 64) u188 188),(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z244 69),Z1268,Z2270,Z3897⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1548 u96 96) u126 126),Z2488,Z4045⟩,⟨Z751,(R u98 Z1937 98),(R u63 Z2820 63),Z751⟩,⟨(R u82 Z1011 82),Z2093,(R u63 Z3136 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z320,Z1337,Z2329,(R (R Z3925 u32 32) u96 96)⟩,⟨Z610,Z1754,Z2624,(R (R Z4069 u32 32) u96 96)⟩,⟨Z790,(R Z1984 u167 167),(R Z2935 u185 185),Z790⟩,⟨(R Z1071 u81 81),(R u98 Z2152 98),(R u63 Z3244 63),(R Z1071 u81 81)⟩⟩,⟨⟨Z398,Z1404,Z2370,Z3951⟩,⟨Z648,(R u34 Z1814 34),(R Z2699 u114 114),Z4115⟩,⟨(R Z828 u96 96),Z2026,Z2994,(R Z828 u96 96)⟩,⟨(R Z1154 u151 151),(R Z2196 u171 171),Z3385,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1224,Z2252,Z3661⟩,⟨Z518,(R Z1494 u95 95),(R (R Z2458 u64 64) u176 176),(R (R Z4019 u32 32) u96 96)⟩,⟨Z720,(R u69 Z1887 69),Z2782,Z4156⟩,⟨Z970,Z2060,(R u128 Z3109 128),Z970⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1286 u73 73) u81 81),Z2283,Z3906⟩,⟨Z565,(R u63 Z1566 63),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1949 98),(R u63 Z2826 63),(R (R Z773 u95 95) u111 111)⟩,⟨Z1038,(R (R Z2114 u73 73) u97 97),(R u63 Z3140 63),Z1038⟩⟩,⟨⟨(R u69 Z330 69),(R Z1366 u155 155),Z2333,Z3931⟩,⟨Z615,(R Z1769 u33 33),(R (R Z2642 u119 119) u123 123),(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z803 u32 32),(R (R Z2005 u111 111) u119 119),Z2948,(R Z803 u32 32)⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),(R u128 (R u127 Z3295 127) 128),(R u82 Z1107 82)⟩⟩,⟨⟨Z402,Z1429,(R Z2380 u126 126),Z3957⟩,⟨(R u69 Z658 69),(R u98 Z1829 98),(R Z2722 u181 181),Z4121⟩,⟨(R u82 Z907 82),Z2039,(R (R Z3017 u114 114) u126 126),(R u82 Z907 82)⟩,⟨Z1161,Z2211,Z3489,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z1180 u95 95) u119 119),Z2223,Z3521⟩,⟨(R u1 Z417 1),(R Z1442 u96 96),(R u63 Z2392 63),(R (R Z3966 u32 32) u96 96)⟩,⟨Z671,(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z4129⟩,⟨Z935,Z2044,(R u63 Z3029 63),Z935⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1234 u96 96),Z2257,Z3816⟩,⟨Z529,Z1500,(R u128 Z2475 128),Z4034⟩,⟨Z725,(R u69 Z1898 69),(R (R Z2804 u114 114) u126 126),Z4163⟩,⟨(R u82 Z998 82),Z2065,Z3117,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2307,Z3913⟩,⟨Z595,(R u63 Z1573 63),Z2594,Z4059⟩,⟨Z778,Z1962,Z2904,Z778⟩,⟨(R u69 Z1057 69),(R u34 Z2122 34),(R u63 Z3237 63),(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z341 69),Z1381,(R u62 Z2345 62),Z3938⟩,⟨Z622,(R (R Z1794 u67 67) u97 97),Z2678,Z4105⟩,⟨Z810,Z2011,(R Z2962 u123 123),Z810⟩,⟨(R u82 Z1115 82),Z2179,Z3318,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2230,Z3560⟩,⟨Z497,Z1464,(R u63 Z2399 63),Z3972⟩,⟨Z707,Z1854,(R Z2751 u125 125),Z4136⟩,⟨Z950,Z2052,(R u63 Z3036 63),Z950⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1260 u17 17),Z2265,Z3868⟩,⟨Z545,(R u62 Z1519 62),(R u128 Z2480 128),Z4040⟩,⟨(R Z748 u143 143),(R u34 Z1917 34),(R u63 Z2814 63),(R Z748 u143 143)⟩,⟨(R u82 Z1008 82),Z2080,(R u63 (R u62 Z3127 62) 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z310,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3919⟩,⟨Z599,(R u98 Z1739 98),(R Z2619 u179 179),Z4063⟩,⟨Z784,(R Z1979 u167 167),Z2920,Z784⟩,⟨Z1064,(R u98 Z2145 98),(R u63 Z3241 63),Z1064⟩⟩,⟨⟨Z353,(R (R Z1393 u95 95) u123 123),Z2362,(R (R Z3946 u32 32) u96 96)⟩,⟨Z634,(R u34 Z1800 34),Z2682,Z4111⟩,⟨Z821,Z2020,(R u62 Z2977 62),Z821⟩,⟨Z1129,(R Z2192 u171 171),Z3327,Z1129⟩⟩⟩,⟨⟨⟨Z185,Z1214,Z2240,Z3641⟩,⟨(R (R Z509 u66 66) u73 73),Z1478,Z2446,Z3978⟩,⟨Z717,Z1881,(R u62 Z2767 62),Z4153⟩,⟨(R (R Z966 u67 67) u81 81),Z2057,(R (R Z3093 u64 64) u188 188),(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z275 69),Z1274,Z2271,Z3901⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1549 u96 96) u126 126),Z2499,Z4046⟩,⟨Z752,(R u98 Z1942 98),(R u63 Z2821 63),Z752⟩,⟨(R u82 Z1012 82),Z2096,(R u63 Z3137 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z323 u5 5),Z1341,Z2330,Z3928⟩,⟨Z612,Z1763,Z2630,(R (R Z4070 u32 32) u96 96)⟩,⟨Z792,Z1985,(R Z2938 u185 185),Z792⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),(R u63 Z3245 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z399,Z1423,(R Z2376 u126 126),Z3952⟩,⟨(R u69 Z652 69),(R u98 Z1826 98),Z2700,Z4118⟩,⟨(R Z829 u96 96),Z2028,Z2995,(R Z829 u96 96)⟩,⟨(R Z1155 u151 151),Z2198,Z3469,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1227,Z2253,Z3670⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u64 64) u176 176),Z4025⟩,⟨Z721,(R u69 Z1888 69),Z2783,Z4158⟩,⟨(R u18 Z971 18),Z2061,(R u128 Z3110 128),(R u18 Z971 18)⟩⟩,⟨⟨(R u69 Z283 69),(R u18 Z1290 18),(R Z2297 u173 173),Z3907⟩,⟨Z574,(R u63 Z1568 63),Z2525,Z4053⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1950 98),Z2859,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2115 u73 73) u97 97),(R (R (R u62 Z3198 62) u64 64) u190 190),(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z334,(R Z1367 u155 155),(R u62 Z2335 62),Z3934⟩,⟨Z616,Z1777,(R (R Z2645 u119 119) u123 123),(R (R Z4076 u32 32) u96 96)⟩,⟨Z804,(R Z2006 u111 111),Z2958,Z804⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),(R u128 (R u127 Z3296 127) 128),(R u82 Z1108 82)⟩⟩,⟨⟨Z403,Z1430,(R Z2381 u126 126),Z3958⟩,⟨(R u69 Z659 69),(R u98 Z1836 98),(R Z2724 u181 181),Z4122⟩,⟨(R u82 Z910 82),Z2040,(R u63 Z3019 63),(R u82 Z910 82)⟩,⟨Z1167,(R (R Z2217 u111 111) u123 123),Z3491,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1181 u95 95) u119 119),Z2224,Z3524⟩,⟨(R u1 Z421 1),(R Z1446 u96 96),(R u63 Z2394 63),Z3969⟩,⟨Z674,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z4130⟩,⟨Z936,Z2045,(R u63 Z3030 63),Z936⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1235,Z2258,Z3848⟩,⟨Z530,(R u62 Z1507 62),Z2476,(R (R Z4035 u32 32) u96 96)⟩,⟨Z726,(R Z1899 u97 97),(R (R Z2805 u114 114) u126 126),Z4165⟩,⟨(R u82 Z999 82),Z2070,(R Z3121 u123 123),(R u82 Z999 82)⟩⟩,⟨⟨Z305,(R u82 Z1323 82),Z2309,Z3914⟩,⟨Z596,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2614,Z4060⟩,⟨Z779,Z1965,(R u128 Z2905 128),Z779⟩,⟨Z1058,(R u34 Z2128 34),(R u63 Z3238 63),Z1058⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1389 u95 95) u123 123),Z2356,Z3940⟩,⟨Z628,(R (R Z1795 u67 67) u97 97),Z2679,Z4108⟩,⟨Z812,Z2013,(R (R Z2964 u123 123) u125 125),Z812⟩,⟨(R u82 Z1119 82),Z2186,Z3319,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1208 u32 32),Z2231,Z3613⟩,⟨Z498,(R Z1470 u157 157),(R u63 Z2401 63),Z3975⟩,⟨Z712,Z1866,(R (R Z2752 u119 119) u125 125),Z4137⟩,⟨Z952,Z2053,(R u63 Z3037 63),Z952⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1262,Z2267,Z3895⟩,⟨Z548,Z1532,(R u128 Z2481 128),Z4041⟩,⟨(R Z749 u143 143),(R u98 Z1932 98),(R u63 Z2815 63),(R Z749 u143 143)⟩,⟨(R u82 Z1009 82),Z2083,(R u63 (R u62 Z3128 62) 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3923⟩,⟨Z600,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2620 u179 179),(R (R Z4067 u32 32) u96 96)⟩,⟨Z786,(R Z1982 u167 167),(R Z2933 u185 185),Z786⟩,⟨(R u69 Z1065 69),(R u98 Z2148 98),(R u63 Z3242 63),(R u69 Z1065 69)⟩⟩,⟨⟨(R Z378 u136 136),Z1394,Z2364,Z3949⟩,⟨(R u69 Z646 69),(R u34 Z1810 34),Z2693,Z4112⟩,⟨(R Z826 u96 96),Z2021,(R u62 Z2978 62),(R Z826 u96 96)⟩,⟨(R Z1151 u151 151),(R Z2193 u171 171),Z3328,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨Z187,Z1215,Z2242,Z3642⟩,⟨(R (R Z510 u66 66) u73 73),Z1479,Z2453,Z3979⟩,⟨Z718,(R u69 Z1882 69),(R u62 Z2768 62),Z4154⟩,⟨(R (R Z967 u67 67) u81 81),Z2058,(R (R Z3094 u64 64) u188 188),(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1282 u73 73) u81 81),Z2275,Z3902⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1550 u96 96) u126 126),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4047⟩,⟨Z755,(R u98 Z1943 98),(R u63 Z2823 63),Z755⟩,⟨Z1021,Z2102,(R u63 Z3138 63),Z1021⟩⟩,⟨⟨(R u69 Z328 69),(R Z1363 u155 155),Z2331,Z3929⟩,⟨Z613,Z1765,Z2636,(R (R Z4073 u32 32) u96 96)⟩,⟨Z795,Z1991,Z2946,Z795⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),(R u63 Z3246 63),(R u18 Z1087 18)⟩⟩,⟨⟨Z400,Z1424,(R Z2378 u126 126),Z3955⟩,⟨(R u69 Z653 69),(R u98 Z1827 98),Z2706,Z4119⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2029,Z3001,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,Z2200,Z3473,Z1156⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1230 u96 96),Z2254,Z3756⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u64 64) u176 176),Z4028⟩,⟨Z722,Z1892,Z2795,Z4159⟩,⟨(R u18 Z973 18),Z2062,Z3113,(R u18 Z973 18)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R Z2299 u173 173),Z3908⟩,⟨(R Z588 u140 140),(R u63 Z1569 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4054⟩,⟨(R (R Z775 u95 95) u111 111),Z1955,(R u128 Z2899 128),(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,(R (R Z2116 u73 73) u97 97),(R (R (R u62 Z3199 62) u64 64) u190 190),Z1051⟩⟩,⟨⟨Z335,Z1369,(R u62 Z2337 62),Z3935⟩,⟨Z617,Z1778,(R (R Z2646 u119 119) u123 123),(R (R Z4077 u32 32) u96 96)⟩,⟨Z805,(R (R Z2008 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z805⟩,⟨(R u82 Z1109 82),Z2166,(R u128 (R u127 Z3298 127) 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z404,Z1436,(R u63 Z2385 63),Z3959⟩,⟨Z660,(R u98 Z1837 98),(R Z2726 u181 181),Z4124⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2041,(R u63 Z3023 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3495,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
