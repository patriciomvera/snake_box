import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570234 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (lf 12416524455) (lf 99135754527527676485877768) (lf 13577380161132188991568)) (node (node (lf 43433863553039) (lf 95667980976156) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 63228026183699) (lf 66528306077785)) (node (node (lf 84022336846697872777953286) (lf 126455514972206) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1515577) (lf 51133398278219) (lf 3383707)) (node (node (lf 2080563215) (lf 136353804124246) (lf 2080563215) (lf 2080563215)) (lf 68723839311901) (lf 827491) (lf 3424585))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 12550774955) (lf 13758980235) (lf 64329148555315)) (node (node (lf 97316511015053) (lf 1335326) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827363070096) (lf 1744981) (lf 1121530463204868280)) (node (node (lf 828746454143238280) (lf 136351656640566) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719513) (lf 990912328639266970) (lf 3260709)) (node (node (lf 532497) (lf 16912449637) (lf 532497) (lf 532497)) (lf 139101174472861) (lf 15638257891) (lf 3424599))) (node (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 14027432077) (lf 2007157)) (node (node (lf 5570256915) (lf 11677319203) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 48934106587159) (lf 114852675792889672658288700)) (node (node (lf 50031738707979) (lf 117660629778496) (lf 50031738707979) (lf 50031738707979)) (lf 67624059232307) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 1482921) (lf 12953551024) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 62127843434513) (lf 139104664330421)) (node (node (lf 117108257235091) (lf 15436374118) (lf 117108257235091) (lf 117108257235091)) (lf 12685090997) (lf 5973401673) (lf 1056889)) (node (node (lf 4093878299) (lf 16912449603) (lf 4093878299) (lf 4093878299)) (lf 103366643826858) (lf 6376087631) (lf 3309885)) (node (lf 96218610196615) (lf 125358554317000) (lf 1941613) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 14564335817) (lf 132507057856721)) (node (node (lf 25840603750407) (lf 10469531676) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783057) (lf 102158438020455122562727954) (lf 13872528070710125199448)) (node (node (lf 100615582834823) (lf 138550143057966) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558553) (lf 51133398212635) (lf 3211543)) (node (node (lf 4362330141) (lf 126458467762266) (lf 4362330141) (lf 4362330141)) (lf 106115557187757) (lf 1876195) (lf 3342667))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (lf 12550758539) (lf 5436448843) (lf 13651140117479000129618)) (node (node (lf 114910844559501) (lf 12885426206) (lf 114910844559501) (lf 114910844559501)) (lf 32439284424723) (lf 7852499029) (lf 8255332443)) (node (node (lf 972878684850651272) (lf 12482887738) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184565) (lf 120410617757850) (lf 3260711)) (node (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 9298023808194401697964) (lf 1908841) (lf 3359067))) (node (node (node (lf 2885804043) (lf 15369109520) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 43435743043599) (lf 68727329415253)) (node (node (lf 10403094675) (lf 12482723875) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 12617996333166656798742) (lf 139104597410012)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 32439015923739) (lf 121510733389981) (lf 3424567)) (node (lf 1876149) (lf 614467) (lf 132506789159081) (lf 3260771))) (node (node (node (lf 86321394720907) (lf 117657945423896) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622125) (lf 132505178579089) (lf 2040051)) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (lf 16443220149) (lf 66526426882073) (lf 3187075)) (node (node (lf 121506572230797) (lf 1876046) (lf 121506572230797) (lf 121506572230797)) (lf 102816283967642) (lf 6375989279) (lf 3522881)) (node (lf 100617059360903) (lf 56630687948871) (lf 13429734148748914294828) (lf 3375473)))) (node (node (node (node (lf 89070240874630) (lf 3473785) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 15638012041) (lf 132506990739632)) (node (node (lf 81605370651179753903570950) (lf 10469810204) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 132504104607917) (lf 120410819158163) (lf 16712114409)) (node (node (lf 963870385950048390) (lf 12214452278) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023605) (lf 104576584825608357357961242) (lf 3440927)) (node (node (lf 253969) (lf 138553095848026) (lf 253969) (lf 253969)) (lf 139100906021045) (lf 1892455) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 7315529805) (lf 16443662563)) (node (node (lf 936845489248256140) (lf 14630469662) (lf 936845489248256140) (lf 936845489248256140)) (lf 102816619602099) (lf 14295916693) (lf 2072701)) (node (node (lf 32437539397651) (lf 15369453626) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 8389369947) (lf 3359023)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 4362575929) (lf 66527500755017) (lf 3539291))) (node (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 12322848423038629232654) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 639011) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 14564384919) (lf 1139544861982818492)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 1135028616763703500) (lf 3211577)) (node (lf 56628540153895) (lf 696397) (lf 15906660555) (lf 3424615))) (node (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 131955422757008) (lf 1990887)) (node (node (lf 47832447000599) (lf 102266258800686) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796951) (lf 119311441764505) (lf 3285391)) (node (node (lf 121508719730829) (lf 16643981390) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026781) (lf 729169) (lf 3227973)) (node (lf 8486285992611741450374) (lf 98531217821732469624815622) (lf 16175177901) (lf 3506545)))) (node (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (lf 10994520700901422022666) (lf 50033081278475) (lf 1990771)) (node (node (lf 95667176464522) (lf 133051376877596) (lf 95667176464522) (lf 95667176464522)) (lf 132503030800529) (lf 133605361344659) (lf 16712016057)) (node (node (lf 101715094462601) (lf 15369420854) (lf 101715094462601) (lf 101715094462601)) (lf 94300641436780481642561560) (lf 121510733439131) (lf 3293473)) (node (node (lf 237585) (lf 16241279077) (lf 237585) (lf 237585)) (lf 106115557138589) (lf 1612345848116297798) (lf 3293523))) (node (node (node (lf 110511187370119) (lf 95667175669776) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 15906480331) (lf 16309313715)) (node (node (lf 1812127763) (lf 16107044894) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 16443482325) (lf 68727329366109)) (node (node (lf 32437673615371) (lf 136351925076026) (lf 32437673615371) (lf 32437673615371)) (lf 9150418326558640242840) (lf 8389369941) (lf 3506479)) (node (lf 1384611) (lf 106115557171377) (lf 108807456308923179341512744) (lf 3375457))) (node (node (node (lf 13624254603) (lf 10200834072) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 5436465225) (lf 139104664576181)) (node (node (lf 14161436819) (lf 14630469667) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 972895731106496662) (lf 8658067569)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 11585104749883086422042) (lf 778327) (lf 3391803)) (node (lf 56628540137479) (lf 1876169) (lf 15839543466) (lf 3178857))) (node (node (node (lf 25839664226311) (lf 138548666662936) (lf 25839664226311) (lf 25839664226311)) (lf 62126769446957) (lf 63227757764691) (lf 1892535)) (node (node (lf 30238650327047) (lf 117659421818926) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501730326) (lf 136903761928345) (lf 3449251)) (node (node (lf 990895282651873420) (lf 15369683030) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570860077) (lf 13060808269526108487714) (lf 3162439)) (node (lf 2751782921) (lf 1646665) (lf 139104396091565) (lf 3473779))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309941) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14027399367) (lf 13577380161132188991536)) (node (node (lf 25840603750411) (lf 100066027552796) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783081) (lf 102158438020456222141603906) (lf 66528306077753)) (node (node (lf 84023517438318590189256710) (lf 131953073193006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558581) (lf 67626206978131) (lf 3211535)) (node (node (lf 17044242358287) (lf 138552827412566) (lf 17044242358287) (lf 17044242358287)) (lf 95507501207548606221221916) (lf 860261) (lf 3162443))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 14698504331) (lf 64329148424243)) (node (node (lf 114910844559503) (lf 11677319198) (lf 114910844559503) (lf 114910844559503)) (lf 1466419) (lf 5973385299) (lf 8389615731)) (node (node (lf 972861642219094152) (lf 138550679928886) (lf 972861642219094152) (lf 972861642219094152)) (lf 136902151184567) (lf 120960977617050) (lf 3309861)) (node (node (lf 10625612833327407104016) (lf 16913309820) (lf 10625612833327407104016) (lf 10625612833327407104016)) (lf 139100905971869) (lf 15638257863) (lf 3473751))) (node (node (node (lf 900812294115631238) (lf 9664315408) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 15906611405) (lf 68727597867123)) (node (node (lf 5570453523) (lf 11678277678) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 48934106488855) (lf 114852675792889672121417788)) (node (node (lf 85232590831888008332066826) (lf 119859653066816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 33539064422427) (lf 139103053766869) (lf 3424565)) (node (lf 1876137) (lf 12953518256) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 13624369291) (lf 105563317338136) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 7583965261) (lf 9298276040563618513108)) (node (node (lf 99516339658901) (lf 16107462768) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 8120901719) (lf 1056881)) (node (node (lf 86322065875085) (lf 14362001486) (lf 86322065875085) (lf 86322065875085)) (lf 103366643826842) (lf 6376087583) (lf 3326269)) (node (lf 127005338443943) (lf 1630279) (lf 68727060930637) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 15638077641) (lf 132507057856689)) (node (node (lf 43432789794823) (lf 10469621788) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607919) (lf 120410953392339) (lf 13872528070710125199416)) (node (node (lf 118207768879239) (lf 102266795671606) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023607) (lf 50033349713947) (lf 3277079)) (node (node (lf 253981) (lf 131956025983066) (lf 253981) (lf 253981)) (lf 106115557187741) (lf 1908965) (lf 3359055))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 6241755211) (lf 13651140117479000129586)) (node (node (lf 792713258540826760) (lf 548894) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225878470707) (lf 14564368595) (lf 8255332411)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 1810525) (lf 3162411)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 9298010295745849426076) (lf 66528037642343) (lf 3391835))) (node (node (node (lf 5033287691) (lf 126453501706256) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 12322848423588720623686) (lf 68727329415221)) (node (node (lf 12013707411) (lf 12483584058) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 12617996332616565440534) (lf 139104597409980)) (node (node (lf 102814874558603) (lf 131954281152576) (lf 102814874558603) (lf 102814874558603)) (lf 67623924949035) (lf 139103053766813) (lf 3473719)) (node (lf 1026919682631073954) (lf 680003) (lf 136904835670185) (lf 3309923))) (node (node (node (lf 95118293049483) (lf 119856968712216) (lf 95118293049483) (lf 95118293049483)) (lf 26941189365777) (lf 132505178546321) (lf 2040039)) (node (node (lf 30238247673875) (lf 16912449571) (lf 30238247673875) (lf 30238247673875)) (lf 9002857885867424759956) (lf 8120901717) (lf 3195139)) (node (node (lf 103914386137229) (lf 15435874382) (lf 103914386137229) (lf 103914386137229)) (lf 1548349) (lf 6241853521) (lf 3547567)) (node (lf 127005875364007) (lf 47834057990151) (lf 13429788191944442740780) (lf 3441009)))) (node (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 8560262142083443769480) (lf 1085497268139327664)) (node (node (lf 96216999387275) (lf 15369207836) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 133604958691475) (lf 16712114393)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 104576584825608357357895706) (lf 3473695)) (node (node (lf 532511) (lf 15435874405) (lf 532511) (lf 532511)) (lf 103916399599773) (lf 57731273482311) (lf 3539279))) (node (node (node (lf 92918464454791) (lf 85771570872336) (lf 92918464454791) (lf 92918464454791)) (lf 7315234859) (lf 7315628109) (lf 16443662547)) (node (node (lf 936845489248256136) (lf 827422) (lf 936845489248256136) (lf 936845489248256136)) (lf 100617462112403) (lf 14832836821) (lf 68727732084845)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 6241869853) (lf 3408175)) (node (node (lf 1859747) (lf 136355683172466) (lf 1859747) (lf 1859747)) (lf 4362575921) (lf 66527500754985) (lf 3244381))) (node (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (lf 25841409253391) (lf 1712209) (lf 112434676557187076642734132)) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 14430134471) (lf 1056891)) (node (node (lf 120409073868939) (lf 639043) (lf 120409073868939) (lf 120409073868939)) (lf 11585104750433446281258) (lf 995415378645057692) (lf 3277113)) (node (lf 30239724199943) (lf 11953940565911115726914) (lf 15906660523) (lf 3457383))) (node (node (node (lf 918828891648401546) (lf 131951596797976) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622097) (lf 131955422724240) (lf 1990871)) (node (node (lf 30238650327059) (lf 105564793733166) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 119311441666201) (lf 3293443)) (node (node (lf 846763051944411276) (lf 16912449614) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311931) (lf 12987084340327049003088) (lf 3260741)) (node (lf 8486322021408760414342) (lf 118210990497927) (lf 16980484301) (lf 3539313)))) (node (node (node (node (lf 2617434119) (lf 3244411) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 12175256454401242972170) (lf 67627817787491)) (node (node (lf 95667176464518) (lf 136349911810076) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607889) (lf 981902380739747986) (lf 16711884985)) (node (node (lf 101715094446217) (lf 126456051843126) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 121510733373595) (lf 3178789)) (node (node (lf 532509) (lf 16242221170) (lf 532509) (lf 532509)) (lf 139101174472885) (lf 1612345848116297766) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 13758980237) (lf 16309182643)) (node (node (lf 3422740499) (lf 16241279006) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 14832803989) (lf 68727329235005)) (node (node (lf 50029859659787) (lf 138550948364346) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 6241820701) (lf 3522863)) (node (lf 1417379) (lf 106115490054320) (lf 108807751488355205353373736) (lf 3408225))) (node (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 62127843434569) (lf 134706483601589)) (node (node (lf 7748434236364146507923) (lf 1876003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 1777753) (lf 1056893)) (node (node (lf 981886983818403978) (lf 16107044931) (lf 981886983818403978) (lf 981886983818403978)) (lf 103916399648939) (lf 778319) (lf 3522875)) (node (lf 88858040197222780681601030) (lf 1745101) (lf 15839346858) (lf 3211625))) (node (node (node (lf 43431850270727) (lf 10469228572) (lf 43431850270727) (lf 43431850270727)) (lf 91882494649641645356941328) (lf 63228026216531) (lf 1761463)) (node (node (lf 47830836371463) (lf 119858445107246) (lf 47830836371463) (lf 47830836371463)) (lf 1396146124410372118) (lf 1117012018962530504) (lf 3482023)) (node (node (lf 990895282651824268) (lf 126458199326806) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570860061) (lf 16309346531) (lf 3211591)) (node (lf 3825606697) (lf 7047028807) (lf 9298240007367613317292) (lf 3506547))))) (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 15638012103) (lf 13577380161132188794928)) (node (node (lf 43432789794827) (lf 102265050841116) (lf 43432789794827) (lf 43432789794827)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 66528305946681)) (node (node (lf 100615582834835) (lf 133052584837166) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136309) (lf 51133398278171) (lf 3326223)) (node (node (lf 10551960965571011592206) (lf 14630559834) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 95509714830349899516968988) (lf 893029) (lf 3244363))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 12550791339) (lf 119860459298954) (lf 67627683307571)) (node (node (lf 97316510998665) (lf 12214255646) (lf 97316510998665) (lf 97316510998665)) (lf 32439284441139) (lf 6241820755) (lf 8389615707)) (node (node (lf 972878684850667668) (lf 105565599039546) (lf 972878684850667668) (lf 972878684850667668)) (lf 101717107875993) (lf 120960977551514) (lf 3326245)) (node (node (lf 319523) (lf 131956831289446) (lf 319523) (lf 319523)) (lf 139100905906333) (lf 15504007335) (lf 3490135))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 15906480269) (lf 66528306159701)) (node (node (lf 82814444134824463330082835) (lf 12214255651) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8929061900174174208146) (lf 12617996333166656897094) (lf 139104664527037)) (node (node (lf 85232590957988797898440714) (lf 12885729344) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 67624059232299) (lf 121510733455517) (lf 3359031)) (node (lf 1482925) (lf 106115490054320) (lf 136905372803273) (lf 3162467))) (node (node (node (lf 13624500363) (lf 10201096216) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 7583965257) (lf 9298276040563618513076)) (node (node (lf 117108525703317) (lf 16241680498) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 5973401625) (lf 1056833)) (node (node (lf 103914386186389) (lf 14630469710) (lf 103914386186389) (lf 103914386186389)) (lf 103366643761306) (lf 6376054863) (lf 3350935)) (node (lf 100616656707719) (lf 47834058006599) (lf 68727060930605) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 15638143177) (lf 132507057660081)) (node (node (lf 43433863536647) (lf 117658213859356) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849681) (lf 118211795902611) (lf 13872528070710125068344)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 67626072694811) (lf 3293463)) (node (node (lf 253977) (lf 133055537627226) (lf 253977) (lf 253977)) (lf 139101174472891) (lf 1941733) (lf 3440975))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 7315497035) (lf 13651140117478999998514)) (node (node (lf 936828446616682632) (lf 639006) (lf 936828446616682632) (lf 936828446616682632)) (lf 63225610002451) (lf 14832804051) (lf 8255135803)) (node (node (lf 32437673631771) (lf 119859250413626) (lf 32437673631771) (lf 32437673631771)) (lf 106115288604825) (lf 6241869909) (lf 3309867)) (node (node (lf 1368227) (lf 133057014022256) (lf 1368227) (lf 1368227)) (lf 9298023808193998979228) (lf 62129454243913) (lf 3440987))) (node (node (node (lf 2885902347) (lf 131951059927056) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 12322848423588720623630) (lf 68727597867093)) (node (node (lf 14161191059) (lf 12885426211) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 14564384979) (lf 139104597278908)) (node (node (lf 120407060603019) (lf 133053792796736) (lf 120407060603019) (lf 120407060603019)) (lf 67623924949019) (lf 139103053717661) (lf 3506487)) (node (lf 1368103) (lf 811075) (lf 9150634525732254580904) (lf 3342691))) (node (node (node (lf 95118293082253) (lf 10201374744) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 131955422757064) (lf 2040023)) (node (node (lf 30238650343447) (lf 16912769148) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 8120901705) (lf 3227907)) (node (node (lf 121506572181645) (lf 16107044942) (lf 121506572181645) (lf 121506572181645)) (lf 35738222026805) (lf 761945) (lf 3178821)) (node (lf 127005338427527) (lf 56630151012359) (lf 16980517101) (lf 3457393)))) (node (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (lf 32438747504683) (lf 1663051) (lf 132506990543024)) (node (node (lf 96216999387271) (lf 126454307012636) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 133605361377491) (lf 16712114361)) (node (node (lf 84122774184073) (lf 119858981978166) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 104576584825607806998102042) (lf 3490079)) (node (node (lf 4362313753) (lf 15436914790) (lf 4362313753) (lf 4362313753)) (lf 139100906021037) (lf 57731273482279) (lf 3162451))) (node (node (node (lf 110510650499207) (lf 9663922192) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 14027432139) (lf 134706483716307)) (node (node (lf 936845489248239752) (lf 1875998) (lf 936845489248239752) (lf 936845489248239752)) (lf 102816485367955) (lf 16443449557) (lf 68727732084797)) (node (node (lf 32437673615379) (lf 131953878499386) (lf 32437673615379) (lf 32437673615379)) (lf 7084382990303170461848) (lf 68725718605901) (lf 3440943)) (node (node (lf 827437) (lf 138554706460786) (lf 827437) (lf 827437)) (lf 4362543153) (lf 66528037642313) (lf 3342685))) (node (node (node (lf 10403029131) (lf 85772107743256) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 5436465229) (lf 139104933028083)) (node (node (lf 12013756563) (lf 14362001443) (lf 12013756563) (lf 12013756563)) (lf 7852171285) (lf 118211661586583) (lf 210015311839326)) (node (node (lf 837755303000948874) (lf 14362001475) (lf 837755303000948874) (lf 837755303000948874)) (lf 11585104750433446281242) (lf 1135028616360984732) (lf 3309881)) (node (lf 56628540203047) (lf 1679561) (lf 15906463915) (lf 3506535))) (node (node (node (lf 918828892453707914) (lf 133051108442136) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446959) (lf 1728595) (lf 1990839)) (node (node (lf 47830836371475) (lf 11677491246) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 136903762043033) (lf 3326211)) (node (node (lf 990878240020267148) (lf 119861129461846) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570860085) (lf 1859683) (lf 3293509)) (node (lf 1384489) (lf 127007083520135) (lf 16980484269) (lf 3391859)))) (node (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 11745468587) (lf 14698520779) (lf 67627817787475)) (node (node (lf 95667109314694) (lf 138548935098396) (lf 95667109314694) (lf 95667109314694)) (lf 8855301943827497320616) (lf 1089988771796639890) (lf 136905641238745)) (node (node (lf 119307280490633) (lf 131953610063926) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974297) (lf 120410684874907) (lf 3195173)) (node (node (lf 204817) (lf 16643981413) (lf 204817) (lf 204817)) (lf 106115557073053) (lf 1612345848116068390) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 102264245534736) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 14832771277) (lf 133605898215603)) (node (node (lf 5570224147) (lf 16643981342) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 16443416725) (lf 114852675792889672658419804)) (node (node (lf 50031738740763) (lf 12885450816) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 8389369933) (lf 3244337)) (node (lf 1482915) (lf 106115490054320) (lf 136905372803303) (lf 3440993))) (node (node (node (lf 11476787339) (lf 95667712540696) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 7583965263) (lf 139104933028053)) (node (node (lf 1220629) (lf 1876131) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 5973401685) (lf 8658067521)) (node (node (lf 981886983751221386) (lf 16241279043) (lf 981886983751221386) (lf 981886983751221386)) (lf 103916399648923) (lf 778271) (lf 3244349)) (node (lf 88859811084653856798556166) (lf 1876173) (lf 129757540335786) (lf 3309929))) (node (node (node (lf 25840603766799) (lf 10469269532) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783085) (lf 50033618214931) (lf 1117025763931635894)) (node (node (lf 47832447049751) (lf 11677769774) (lf 47832447049751) (lf 47832447049751)) (lf 12416639155) (lf 977398781112287384) (lf 3514795)) (node (node (lf 2080595991) (lf 131955757547606) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 1089997568963535010) (lf 3293511)) (node (lf 7046897705) (lf 5973352521) (lf 1974385) (lf 3539315))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 13490512009) (lf 13577380161131920359472)) (node (node (lf 43433863536651) (lf 105563585773596) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 66527500640313)) (node (node (lf 118207768879251) (lf 136351119769646) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 67626206978123) (lf 3391763)) (node (node (lf 2080612369) (lf 15369715802) (lf 2080612369) (lf 2080612369)) (lf 106115557187765) (lf 958565) (lf 3293515))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (lf 11745452171) (lf 1679437) (lf 63228563054643)) (node (node (lf 114908697043081) (lf 12482723870) (lf 114908697043081) (lf 114908697043081)) (lf 63225610018867) (lf 7852433491) (lf 8389615675)) (node (node (lf 972878684850667656) (lf 12482797626) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703129) (lf 990912328639266970) (lf 3211559)) (node (node (lf 352291) (lf 133056342933606) (lf 352291) (lf 352291)) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 1812062219) (lf 119856431841296) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 44535523139655) (lf 66528306159669)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 8929061901273685835922) (lf 12617996333166656897046) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 15369502784) (lf 102814874558611) (lf 102814874558611)) (lf 67624059232283) (lf 139103053766861) (lf 3408183)) (node (lf 1876141) (lf 581699) (lf 136905372803241) (lf 3228003))) (node (node (node (lf 7453250302387237781643) (lf 10201186328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 7583965201) (lf 9150688575524852891828)) (node (node (lf 954862087519248530) (lf 16643981347) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058197) (lf 66526426882121) (lf 3162371)) (node (node (lf 103914386186381) (lf 827470) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 6376054815) (lf 3375425)) (node (lf 127005875314855) (lf 56630687899719) (lf 68726792233005) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 14564270217) (lf 132506990739664)) (node (node (lf 43433863667727) (lf 119857237147676) (lf 43433863667727) (lf 43433863667727)) (lf 106114751766673) (lf 133605361361107) (lf 13872528070709319761976)) (node (node (lf 819738705199775878) (lf 12214362166) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136281) (lf 104576584825608357357961290) (lf 3244315)) (node (node (lf 4362330129) (lf 136354072559706) (lf 4362330129) (lf 4362330129)) (lf 103916399665309) (lf 2007269) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 6241787981) (lf 13651140116928103333938)) (node (node (lf 7674638247921714299016) (lf 14362001438) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031319405306755432466) (lf 16443416787) (lf 13946297033705831219258)) (node (node (lf 50029859676187) (lf 12483076154) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 6241869901) (lf 3326251)) (node (node (lf 1400995) (lf 136355548954736) (lf 1400995) (lf 1400995)) (lf 1581121) (lf 62129454243881) (lf 3490139))) (node (node (node (lf 5033385995) (lf 133050571571216) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 12322848423588720590862) (lf 68727597867061)) (node (node (lf 10403111059) (lf 12886237248) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 14564384967) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 136352327729216) (lf 120409073885339) (lf 120409073885339)) (lf 67623924883483) (lf 139103053652125) (lf 3522871)) (node (lf 30239724216359) (lf 630857) (lf 9150666052578913616040) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 15369175064) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 114912656949392) (lf 2039991)) (node (node (lf 47830836387863) (lf 100067235512366) (lf 47830836387863) (lf 47830836387863)) (lf 31339772796967) (lf 8120901657) (lf 3260675)) (node (node (lf 121508719730837) (lf 16241279054) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026797) (lf 761937) (lf 3195205)) (node (lf 8486322024707362447522) (lf 98530627489893313900199942) (lf 16175177933) (lf 3482023)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 50033081294923) (lf 132506722107568)) (node (node (lf 79174434898054) (lf 131951865233436) (lf 79174434898054) (lf 79174434898054)) (lf 132504104607913) (lf 120410953375891) (lf 16712016089)) (node (node (lf 101715094462613) (lf 12214640694) (lf 101715094462613) (lf 101715094462613)) (lf 94298575369917379513745432) (lf 121510733439179) (lf 3522847)) (node (node (lf 237593) (lf 16108003440) (lf 237593) (lf 237593)) (lf 139100906021021) (lf 57731273252903) (lf 3277139))) (node (node (node (lf 92919001325703) (lf 10939924496) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 14832738507) (lf 16309313747)) (node (node (lf 1204243) (lf 15435874334) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 14564368533) (lf 68727732019293)) (node (node (lf 50029859659795) (lf 133053390143546) (lf 50029859659795) (lf 50029859659795)) (lf 9150449853405433594024) (lf 68725718605853) (lf 3457327)) (node (node (lf 10773348927599370633250) (lf 138555109113976) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 11806492703664571351088) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 11476770955) (lf 10200793112) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 62127843434573) (lf 139104664576213)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593337364) (lf 14430134423) (lf 8658067577)) (node (node (lf 981870491076804746) (lf 1876035) (lf 981870491076804746) (lf 981870491076804746)) (lf 11585104750433446215706) (lf 778331) (lf 3359035)) (node (lf 56628003266567) (lf 1745097) (lf 15839543498) (lf 3539303))) (node (node (node (lf 1171471) (lf 136349643374616) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 50033618231379) (lf 1892567)) (node (node (lf 47832446984211) (lf 11677581358) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 136903762026649) (lf 3350935)) (node (node (lf 990895282651873428) (lf 14362124374) (lf 990895282651873428) (lf 990895282651873428)) (lf 33539064438813) (lf 13060754226330580041762) (lf 3342661)) (node (lf 3825541159) (lf 126457260597382) (lf 139104396091597) (lf 3424627)))) (node (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 120410282221707) (lf 64329148555347)) (node (node (lf 1187857) (lf 286750) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 136905641238713)) (node (node (lf 119309428007061) (lf 133053121708086) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719529) (lf 120960977617098) (lf 3227941)) (node (node (lf 532505) (lf 16644874360) (lf 532505) (lf 532505)) (lf 139101174472877) (lf 1612345298024710182) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 105562780467216) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 15906513101) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 16912449566) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 1761367) (lf 114852675792889672658419772)) (node (node (lf 50031738707987) (lf 12885540928) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 8389369885) (lf 3277107)) (node (lf 1417385) (lf 12953551032) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 5436465169) (lf 139104933028021)) (node (node (lf 86321931657363) (lf 15435874339) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 66526426882133) (lf 8658034801)) (node (node (lf 1286173) (lf 16643981379) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 6376087639) (lf 3277117)) (node (lf 100617059377319) (lf 1876181) (lf 15168258218) (lf 3178861))) (node (node (node (lf 43432789811215) (lf 10940022812) (lf 43432789811215) (lf 43432789811215)) (lf 97318524526737) (lf 63227757748243) (lf 2039929)) (node (node (lf 47832446984199) (lf 15369355310) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 1794139) (lf 3547567)) (node (node (lf 2080595983) (lf 133055269191766) (lf 2080595983) (lf 2080595983)) (lf 68723839311917) (lf 1876069) (lf 3342663)) (node (lf 11879653543) (lf 7047094345) (lf 62129722695761) (lf 3178869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a4dcc5850bd5 0x26f622e89bb8ab6 0x26fe1e383cd0b31 0x95a4e0c40907c1) (w 0x20943e749c380fa 0x271e4078734938b 0x27262d584ef10e1 0x20323b4c6ff0ed1)) (q (w 0x203c3f549cb901e 0xf824e7c80d139b 0x209439849d189e6 0x203440787bc8e63) (w 0x27562d5868893a7 0x275e4c4813d1265 0x1c0638088230da9 0x1ee24ecc8251011))) (q (q (w 0x209441149db904a 0x277e4e2880893bb 0x27862d589d50b32 0x20d23abc8250ead) (w 0x1f4a4f1c8b908ce 0x277440449e58df6 0x1d124f3c6d513bb 0x10d44e049e993b2)) (q (w 0x27b641287e893d7 0x274c34649ef9046 0x1c5e37f871693e3 0x1f824f9c2130bb1) (w 0xf4c2f58771100e 0x27d611282648bd7 0x175a4fbc1d504a9 0x20b436a49f98c6a)))) (q (q (q (w 0x1cdc3f7871293f7 0x228c11288a693fb 0x155c2ac897493ff 0x6c415f80109403) (w 0x281618582f49407 0x1b2a503c9ed0f9d 0x183a504c23d047e 0x17b42eb4a0b8bda)) (q (w 0x25441c5893a941b 0x284619381ca941f 0x283c1d083971249 0x207c41087ba941f) (w 0x285619281209427 0x285e45483a1117d 0x1e3a50cc7c10f7d 0xa5c1e1478f8fde))) (q (q (w 0x1e463e087909437 0x1be43a44a1d8e72 0x5240a68010943f 0x1ea641287a89443) (w 0x288e49686a51275 0x423acc8210eb1 0x233c0084a2591da 0x232e4658010919f)) (q (w 0x1c941e986f70eed 0x20a641486d4944f 0xe7c36782450781 0x28461968a109453) (w 0x97a4e8c4f113a1 0x1bec39b4a2b83d6 0x28be2ac88f8945b 0x5660ad800b02b1))))) (q (q (q (q (w 0x1d120adc8dd0021 0x1bf43a64745904a 0x16342c786c891bb 0x28ce40787a09463) (w 0x20943ce4a358e22 0x1fca51cc809146f 0xbea51dc6070dfe 0x44251ec71511ba)) (q (w 0x231c0084a3f819e 0x29063f7882a918f 0x96439bc6d50e6e 0x291637f873a9487) (w 0xf02523ca330f19 0x292e1cf8a4984fa 0x1ee2526c54707c1 0x208440f4a4f946e))) (q (q (w 0x1bf637e871494a3 0x6dc3a888190e39 0x268c4768a108e2b 0x1b02529c389071a) (w 0x1bc439f4a558d46 0x72a378c721055e 0xf4a39fc97911ae 0x6c41b048d78eda)) (q (w 0x163c3654a57835e 0x295c5088a598b1a 0x268c47681ca94af 0xc9c1968a5711db) (w 0x6dc37b872494b7 0x1c961c683628def 0xef252ec22504bd 0x1d643a34a5f8516)))) (q (q (q (w 0x298e2bd85d894c3 0x1eaa532c8250f15 0x1e7e3cf87ab9042 0x1be637c87d10b39) (w 0x253a533c6e11179 0x2482534c6e50dc2 0x27943d14a6b8dc2 0x1d264e3874894db)) (q (w 0xe7c4e3c2910781 0x12ec0b780e694df 0x1e32173c0c705ce 0x15a44514a71901e) (w 0xdc444e456991ee 0x11ec4a6437186e6 0x16ac2ce4a739286 0x29de461801094eb))) (q (q (w 0x5d2469c8d30021 0x1b844d44a798a92 0x29f6111826094f7 0x17320f8c1ad03e1) (w 0x29fe30a86110816 0x24cc45b812d1129 0x20b63e0882c9503 0x2a0e37186e1135d)) (q (w 0x2a161c382b106c1 0x2a1e1ec83df09f5 0x2a26204840d0c2d 0x241a545c6fb0fd9) (w 0x176a546c8f909c6 0x17ea547c23d0492 0x1a3a548c58d087e 0xce24e7c601139e)))))) (q (q (q (q (q (w 0x1fda549c1bf038a 0x17405547f7901e 0x122c26c405780ae 0x24540ea8988952b) (w 0x2a661068412952f 0x1a3a54dc2e10755 0x19cc4d34a9d9012 0x19c44bf4a9f8cee)) (q (w 0xd8a54fca9f12f6 0x202a550c2d905c2 0x2a8e34586bd14a2 0x1b9a552c74904b5) (w 0xc38d8aa7902e 0x19143464aa9836e 0x2ab6277868c9557 0x1fd2557c6431179))) (q (q (w 0x103c02147f59042 0x26a433b89809563 0x19ac336897a9567 0x2abc45f4ab39566) (w 0x1ba43738002955f 0x1ba6321862c8dcf 0x9922aac4ad0aa9 0x7ba55ac1ad035e)) (q (w 0xc2c47941ef835a 0x1942944ab791de 0x2aee1f184d89573 0x22b237fc6ff0eb5) (w 0x25c22aec55d0ab6 0x2ab23adc9630cda 0x7542cf4aad861e 0x6cc2c4857c957b)))) (q (q (q (w 0x1d5e3ab881c957f 0x1d2a560c53f0d79 0x18c2ef46fb8df6 0x17842ec4ac380c2) (w 0x17c2ef4ac58426 0x17b42ec4ac780ba 0x27b64f6878a9593 0x982565c6410d91)) (q (w 0x298417a4acd844a 0x2b3e2f686c894c3 0x18ba568c30b1151 0x19a42be4ad38556) (w 0x19e42be4ad58cd6 0x150c5264ad78cea 0x14a256cc51f149b 0x136256dc151092e))) (q (q (w 0x2b2a56ec9d1020e 0x19043664acb8bc2 0x2b860a8852295bf 0x2b8e36782e90d91) (w 0x2b9611e824104c1 0x9940ff802b03e5 0x1bec3e94ae784c2 0x2ba615583548df7)) (q (w 0x147a575c6410d95 0x2aa576c543091e 0x17843674aef852a 0x2bce37f835295e3) (w 0x183a57ac5bf0c1d 0x12e43674af78bc2 0x1e5640b879495f3 0x205c3c14afb8eda))))) (q (q (q (q (w 0x2bf632189728f07 0x181257fc38d0d99 0x185c4a54b0184ce 0x2c1651b87e89607) (w 0x1f4224ac4950a51 0x12cc1f04b07901e 0x27664ec878a9613 0x1732585c1c50541)) (q (w 0x2c3630786150416 0x2c3e25a840f07c1 0x1cea3a4c74904a9 0x216c008473b9476) (w 0xf0c17083c090b7 0xc553876c9477 0xaa45544aa787a6 0xe740b94b11854a))) (q (q (w 0x6e40084b1380d6 0xefc10383388373 0xaec1b44b158782 0x2c661c48364962f) (w 0x1b22513ca27036d 0x1d2417d4b1b896a 0x23e42af88fa8e93 0x70c01f83e0963b)) (q (w 0x1b6c3728950807f 0x2c863e087f0963f 0x2c8e2a3841d0a49 0x6da592c6cd1211) (w 0x10dc29146f18de2 0x27743464b278a52 0x2ca632189dd8daa 0x143c595c7ab104d)))) (q (q (q (w 0x155c36d85310daa 0x19cc33b857c965b 0x105c20c8aa68afb 0x2cc614b8610965f) (w 0x2cce23e8477154d 0x1a3259ac5a90c2d 0x122c2124b378762 0x14c42894b3987c2)) (q (w 0x2cdc3604b3b8d4a 0x175a59bc4e30c86 0x2c843df4b3d8be6 0x2cfe22e88f69643) (w 0x242246ec8dd0f49 0x2d0e4818b418bda 0x2d0a5a2c6df0dae 0x18025a1c6e30db6))) (q (q (w 0x3f44514b4788ba 0x2d2e03480669693 0xf0a5a6c229162d 0x62c4404b4f852a) (w 0x1f2c2bc859896a3 0x2d561d083be96a7 0x20b636a882d0f49 0x209c36a4b578992)) (q (w 0x24241cb888096b3 0x2c945adc5310a66 0x3a40924b258a62 0x14ac5924b5d90ba) (w 0x2d7e1c583be964b 0x209e40f8821104d 0x2d8e35e8b618daa 0x21723bbc77707a5))))))) (q (q (q (q (q (q (w 0x53c5a84b65824a 0x2da62a28b5096cf 0x1f4a5b5c5750bbd 0x16ac2cc86d51482) (w 0x43442e47d39206 0x15cc50986bc9483 0x195c48486a50a62 0x11744e74a138c82)) (q (w 0x276c2b949cf8b56 0x281c2cc48239046 0x16ac22e89db8c02 0x2db63e087a4940f) (w 0x209e36a88270d85 0x1ffc4ea86b10ca1 0x8fc40b88110bf6 0x1fb42ef87c50fde))) (q (q (w 0x180418285750af2 0x16ac22e89cf140e 0x23f446088f51206 0x12841ed85e111fe) (w 0x1fbe07e8b568fdb 0x242435288119146 0x19d447787ed0bda 0xfa42b08619151a)) (q (w 0x20ba3f6c90711f2 0x1b541ac8b578dfe 0x284650883c286b3 0x23dc33986690fd9) (w 0x228a3f6c90111f6 0x14a45108b6f96a2 0x72a3f6c8c30fda 0x17c430b81290412)))) (q (q (q (w 0x240c18085a910ba 0x27543468689155a 0x1af440f88211016 0x230c509853108a6) (w 0x196c32085e111fe 0x242435284bd096a 0x19d447789010cae 0x2c7447d8669120e)) (q (w 0x19a43398a8d0ce6 0x23dc1f488108cb7 0x23bc48086a51017 0x19cc47c88118cea) (w 0x2adc4e788f6903f 0x202c47749cf871a 0x202e33988f90cea 0x19cc58e881f11f5))) (q (q (w 0x2b0c4e78364903f 0x202c35688f11406 0x207c48485ed1206 0x19d42ea89010bc2) (w 0x2c7447d8669120e 0x174432d863f0ce6 0x1dac3a7480b8fda 0x1b5417b882f0e9f)) (q (w 0x207e078830f0ed7 0x19a43398a8d1015 0x23c435387ee9017 0x284e0a889cf9146) (w 0x23c4353837b104d 0x12e4440863f1406 0x284a413c52b0a8a 0x23e44138523151a))))) (q (q (q (q (w 0x209e4618011145e 0x195c29180d50c7d 0xfa441389090a86 0x202c21188f70022) (w 0x19cc33488ef11f2 0x230c3f685d10cea 0x1a2a2e8c9010bc2 0xfa450347ed8602)) (q (w 0x2dba405c90311ee 0x284e4e78827829e 0x23e41f48909151a 0x148c47b8a2f1202) (w 0x23bc32b84b90cb6 0x196e33486730cea 0x28863008b210ae5 0x8fc1158b25167e))) (q (q (w 0x202c2d585750bbe 0x24042f088c31206 0x2044484480b800a 0x2c74546880b0bda) (w 0x23e433489070cb6 0x109447d85d10ce6 0x17462e8800507b6 0x174428f8b691145)) (q (w 0x26f44f686008cb7 0x240c2d5880b88ba 0xfa433489070bc2 0x204633988f911ee) (w 0x228c5b48b670a45 0x23e44778a8d139e 0x20442f689cf9212 0x105447b8a2f07d2)))) (q (q (q (w 0x19a447c85d10cb6 0x174648086750ce6 0x174232dc74f05f5 0x27522e8cb430ce2) (w 0x1174510481193ce 0x16ac36c8531151a 0x2c7448388fb11ee 0x240433986690a3e)) (q (w 0x240c22184390bc2 0xf842f989090bde 0x174633888ff0ba2 0x1312510c1931145) (w 0x11741f48601160a 0x2a3447b8b058dc6 0x5840bb88809643 0x1b0c288836b0256))) (q (q (w 0x2094407881d0f5a 0xfa4262879d0f42 0x27bc36a416191ee 0x1f1440b876c93df) (w 0x116c326857907a6 0x1f5430089d50b32 0x20943e087e91012 0x16ac262879d0f4a)) (q (w 0x16ac2cc476d87d2 0x1e844e686008f4b 0xfa43b684c508ae 0xa6c508476d8b56) (w 0x634479883910ba 0x23fc46181930322 0x273620a85de8f43 0x1db23b8c77107a5)))))) (q (q (q (q (q (w 0x242447b8a2f151a 0x23f446088f50be6 0x2d1447c89010bc2 0x2c823b6c903120e) (w 0x240c2d588f90bc2 0x123c58e8901120e 0x186447f876d07c2 0x19cc33885d108ea)) (q (w 0x14c40b0476d8cd2 0x23e448085e1151a 0x2c743528907168a 0x123c25884ad11f6) (w 0x17b42f7890907c2 0x19c433986690eda 0x58647f85d108ea 0x174610984150bb5))) (q (q (w 0x2d4a3b6c1a11071 0x2ccc37985ad0f6e 0x106423e80170006 0x26f422784c50992) (w 0x20943ea878b0f3a 0x15cc3df87b90f82 0x284622e83e90ab2 0x4f42894a2f91ee)) (q (w 0x13245278572963b 0x1dd63ba83d2949f 0x1e342b985071379 0x1f44412880f0f72) (w 0x1f3e22e85570f9e 0x17aa590c41d15b1 0x208c36a45eb846e 0x11f423b8b2e9047)))) (q (q (q (w 0x112c26285b10036 0x1e2c3ce85990b3e 0x1ee43e088250faa 0x1b842b98a4f0f7e) (w 0x2bec1e9478b87d2 0x23cc14d88388f3b 0x1eba3dfc1930322 0x54c29447af8f82)) (q (w 0x20965ab86d48f83 0x240a57dc0fd05ed 0x1f4c4804b3f9022 0x2cfe59f89008fa7) (w 0x27664de89d913a9 0x11744ed86b313c1 0x240448187d30b56 0x276e2a186c88d67))) (q (q (w 0x17642eb80650849 0x2096412835493c3 0x2d0e48087a51205 0x23cc55b83151481) (w 0x26f453887d09483 0x29c64818b430fa3 0x14c45a2c6c91211 0x23d43c58b538a56)) (q (w 0x175a5abc8fd1182 0x6fc53f4b69882a 0x2dc647f87a10f7e 0x2cae36a8b2b0a21) (w 0x11745b9c57516ad 0x2dd627f88f713c2 0x194504835b0455 0x1b2c2ec85d70c7e))))) (q (q (q (q (w 0x5845ba890296ef 0xf6c48388f91202 0x2dd63398669151a 0x13fc47b8b7313c1) (w 0x2de61c5836296e7 0x2dd4586845316e5 0x23e4480816111fe 0x19a454683db120e)) (q (w 0x10545764b738ce6 0x241c3598a711212 0x23e41f48669151a 0x273a538c9010ce6) (w 0xfa4538857516ee 0x19cc47c86691186 0x58447b86751202 0x228a461cb7311f6))) (q (q (w 0x584461866916e2 0x23d45a98a2e9187 0x109c47c88fd1182 0x1aca213c9011206) (w 0x24242ba88f707d2 0x23ec20e8b210bae 0x23e448088ff084e 0x15d45ab88fa884f)) (q (w 0x10f447b85d70a3e 0x109c5868453086a 0x23fc46183e1151a 0x23e448081610c32) (w 0x109e33489070ce6 0x23dc359c3e91379 0x2754406880f0f1a 0x148a406c4150c82)))) (q (q (q (w 0x23dc21283e91426 0xf8432b84b91212 0x20344818b0d086a 0x17642eb8065151a) (w 0x58447f84270c62 0x23e433a88ef1202 0x19cc2ae8669120e 0x19c433489070dc2)) (q (w 0x203651c84c4884f 0xb12461c35711e1 0x163c33142c58362 0x199e2c786668cc7) (w 0x8aa161c1b10585 0x6b40f9422b835e 0xb1e0d882c683e7 0xb02332c58f0cc9))) (q (q (w 0x162c2e742c18362 0x17ee2c685fa8b9f 0x2c3a2e6c58b0b99 0x6cc56a49cf8b1e) (w 0x28be0d98ad69427 0x27522bec1b30af9 0x160c2dc49d58dbe 0x19462c386508b73)) (q (w 0x106a1f8c3c707e1 0x69c10c441b8792 0x16ee2c185ba8433 0xaba329c5870ca5) (w 0x6940ed42af8352 0x17a62c285e883b7 0x120a244c3cb0911 0xf2c24244838796)))))))) (q (q (q (q (q (q (q (w 0x121e1e58486890b 0xfba0eec1a503b9 0x6ac2bb43ef878e 0x15e60d585788aef) (w 0x2cea538c6e11559 0x294c52d45578aae 0x296e55a8ae694a7 0x202a556c6a51659)) (q (w 0x1b8c3e7480b8dc6 0x2ad61e48b2e8f9f 0x2cca4ecc6e313b1 0x15645274ad58796) (w 0x281e3718a06949f 0xa3c5c4e30f15 0x1bd400146f38de6 0x1bae37580028deb))) (q (q (w 0xa376c6ed0005 0x1c1c06240038dde 0x1bbe38d81b6818b 0x6da383c71d036d) (w 0x1c840db471b8e3e 0x6de39181b68e3b 0xf4a16bc74305ad 0x1dcc1e9471f8ede)) (q (w 0x10063c0840087a7 0x1b52357c81b0d5d 0x20ac36a4721905e 0x31641080c48dab) (w 0x100216bc80f05ad 0x205c3e24401901e 0x1d0e40b87788e47 0x1baa395c8170e55)))) (q (q (q (w 0x206438346eb9032 0x1c7e40c871e8e0f 0x1bb23b7c8070f8d 0x201c38d46ed900e) (w 0x1dc640387708e37 0x1ca23b9c7e70f91 0x1f9c00147298fce 0x1c763f3871c8007)) (q (w 0x1c321e9c7e707a5 0x1edc38c470d8f6e 0x1de63db877c8e33 0x1e623bec7b70f0d) (w 0x1edc37947818f6e 0x1dd63db87748de7 0x1cba382c7650e09 0x1d943b1472f8eca))) (q (q (w 0x1bd63b286f48ec7 0x420d6c1ad0021 0x6cc00841bd837a 0x6be0d780108367) (w 0x420d8c1b10021 0x228400841bb8376 0x1e1e47080108ecb 0x423ccc8e50021)) (q (w 0x21fc00847b791c6 0x1f1e47480108f8b 0x72a008c8370021 0x340e540098012) (w 0x3e00781ca801b 0x15e20e5c3cd0aed 0x16040e54577879a 0x15de2c085768397))))) (q (q (q (q (w 0x1fba2bcc38d14ad 0x159458247c98ace 0x1e2e2b2878a8fcf 0x6c23f7c80d13a9) (w 0x289a403c00d0012 0x16cc51343fd87fa 0x1bcc3a0480d8b62 0x1a3451c84c6901f)) (q (w 0x20661bf86f6902f 0x206e1f583e5154d 0x1f32410c39d0781 0x2453b482b8dea) (w 0xa44417c00d001e 0xefc1e0832d064e 0x11d4291483791fe 0x3c440b487f8256))) (q (q (w 0x228618083be902f 0x23fc194832f105d 0x18044f6844a91c3 0x23962f08b0091c7) (w 0x1b32474c5e10bad 0xe5c3664a39895e 0x2b5e11f85fa94af 0xc04520831516c9)) (q (w 0x3c42634a4191e6 0x1b242f0860095cf 0x190c3d189091516 0x16ac1f487ef098a) (w 0x2c0601481ac95db 0x2c1622680470a29 0x2ad240bc30f102d 0x2782587c3eb07ca)))) (q (q (q (w 0x1dd43f14b218bda 0x2cb611c87e38bd2 0x2cbe56e810b14ed 0x289e2f285e3144d) (w 0x2cce14883890781 0x2cee20a812b0a49 0x147a5b2c65d0d91 0x132c2258475082a)) (q (w 0x20a44fd8a330f22 0x2dd61af822a96e7 0x14425bbc5f10c21 0x2d1229bc12f0a6e) (w 0x1b3a5a2c6410c86 0xba43334b7b85d2 0x4ac151836296fb 0x2e0619083be96ff))) (q (q (w 0x2df63648b7d0d9d 0xf8432b816116a5 0x1dec1f84b8391fe 0x11342da80190e3e) (w 0x272c3c88689137a 0x2e1622e882913f6 0x1db25c3c4370bad 0x17623b6c60f08d2)) (q (w 0x18d45ad83a50456 0x14cc5a986cf1102 0x114c5ab4b898a56 0x15ec31a8901161a) (w 0x58448388ff0aea 0x2e1c4f04b57884e 0x20be47f882e9717 0x23cc41785c10ed9)))))) (q (q (q (q (q (w 0x1b3c32c83a1074a 0x220429585f716a6 0x904417476d8a66 0x18d421085d6971b) (w 0x1b3a5c4cb531712 0x20ba5c7c52b16b6 0x183c56785c10cb2 0x10d421b8221161a)) (q (w 0x23fc4f085d70bb2 0x2e2c3644b9182c2 0x58421386330c6e 0x1bd2319c909120a) (w 0x18bc05d8ab5160a 0x1dd43bb87cb0396 0xf941f5852f0a5a 0x1314263857307d2))) (q (q (w 0x1fdc3d587911432 0x20a45ac89fb1466 0x23d447e890308ba 0x11ec35488f71182) (w 0x131a582c8f90c6f 0x28cc180831516ba 0xe84479882913ba 0x2d143678881097a)) (q (w 0x14ac2998b5316fa 0x1aa423d85ed0c32 0x111c2b94315920e 0x1eac50c84c50a1e) (w 0x20a45ac89fb1466 0x11ec582831516bb 0xc5635488f711f2 0x26f41f8c01907e1)))) (q (q (q (w 0xd5a582c45d089a 0x6dc478836b045e 0x19043238b250d9a 0x14ac35488c111fa) (w 0x2c942808628964b 0x1f2c58285090396 0x16d438f87750ef6 0x180430285ab0b6e)) (q (w 0x14b429788f511fa 0x1fdc39086ff08ba 0x1fa44fd87911052 0x2902592c6a90e02) (w 0x1b3c25e89dd0742 0x12f65a98b7d168a 0x241c30c8b250bc2 0x220429584bf0d52))) (q (q (w 0x186425e4a418a66 0x220429586a9120e 0x290448185ed0a66 0x208a18ac31511ee) (w 0x7f42dc44bd88ba 0x29064ee86891047 0x18545c5c7bf1145 0x15cc2298b938bda)) (q (w 0x240c48489fb1432 0x23dc18a86a9097a 0x2adc34743159212 0x2d725cac29b0b52) (w 0xc543194b9788f6 0x1bd43bf431591f6 0x2c1424080470032 0x143c28989bd089a))))) (q (q (q (q (w 0x612319c45d0d52 0x228c045844f003a 0x18a4240850b156a 0x105c3ba87cb0396) (w 0x180434085ab0c66 0x13b446088f511fa 0x1c8438b84eb09c6 0x2d643d588290fee)) (q (w 0x1c043f489fb0f22 0xf82240c45d0d52 0x1b3c285c54d0a9e 0x64c44088f30742) (w 0x18ce45188ff0316 0x18ca582c4810bc2 0x23dc58289030bda 0xf0c196882e960b))) (q (q (w 0xf041cf8b998736 0x181c510826711e6 0x2c125cdc45d0b56 0x2c1648388fb0ada) (w 0x11d42eb84150a1d 0x2a325cec4270af6 0x2c145cfc9050ce6 0x19cc4824b059212)) (q (w 0x17dc5c484269743 0x2c1418a4b8987c2 0x2c1635489fa862b 0x109c25584cd09f5) (w 0x15cc50c8b05120a 0x2e8e481845d09b6 0x241c26d86371649 0x2df231bc8f71206)))) (q (q (q (w 0x18dc2f08b53096a 0x241231bc52b0c32 0x84c5314b2582c2 0x2e1437f850906ae) (w 0x14bc47a88fd0e42 0x2cfc2c886ad0a5a 0x23c4320836b0d5a 0x2c945c78b530d9e)) (q (w 0x2e0c1ed84fb097e 0x2e8c2958637120a 0x242447b89071206 0xe8c365450989b6) (w 0x1a240cd86411102 0xa6c2d4882f11e6 0x185430782990526 0x15cc229845f1072))) (q (q (w 0x2c144148a191396 0x2c6a31bc6a91212 0x2d0431b4b1b8966 0x2cfe26d89070c6f) (w 0x2d4e47f8b9d1619 0x2e0e14c8293105d 0x2cfc48281610c65 0xc54284890911ee)) (q (w 0x2c6c5be463391f6 0x2e1630c85ed167f 0x24145928b1b1711 0x1424319852b170a) (w 0x242447d88ff062a 0x112c3bd83f0862b 0x13b42b5871f089a 0x181c0fd868a8a13))))))) (q (q (q (q (q (q (w 0x16ac0e546338b6e 0xb34167862b0d16 0x1dd43e58633036e 0x1af452a85e50bc6) (w 0x294454584ed09d6 0x1b5425e87f71396 0x1174321882916b2 0x1422592c5310ef7)) (q (w 0x18a44ee847b0a02 0x6dc0e586470622 0x16d413c87750f96 0x180430285ab0b6e) (w 0x1fdc582879108ba 0x14bc36a8a8b1052 0x13fc18a45098a5a 0x23d44608907164a))) (q (q (w 0xc9c3334b8591fa 0x23cc1d083bf0d96 0x2df42a988a30326 0x242430c84ff1713) (w 0x13bc42e83d707aa 0x230459285e1120e 0x12045c288fd11ea 0xf02240c907097a)) (q (w 0x142413388f30742 0x18645be85e10c0a 0x2e141eb86d51516 0x14cc440852b08ba) (w 0x241c59289090902 0x120647e88f51182 0x2e22284ca2111e5 0xc542f683d507ae)))) (q (q (q (w 0x241c277885d1212 0xf142d487ec964b 0x64c3df88f30c22 0x288441b88f28fdb) (w 0xdac3f688a29443 0x190c35e8a550bc2 0x20a44e58619164a 0x240c4838b5914a2)) (q (w 0x2c963f085e88fdb 0x1fb624084ff0fd9 0x1a2435e85a915ed 0x20a44e586370c86) (w 0x15cc2298b5914a2 0x241c3f68b051432 0x228a31bc4811206 0xa6c1e047ed8f42))) (q (q (w 0x22045c2c3a115ef 0x6740cb88f31072 0x72c3154b89833e 0xc541eb8b7c973b) (w 0x186427f8b411212 0x240c31b85310a56 0x2e6c48043158902 0x18de18a8b9e8903)) (q (w 0x20ba5a0c3d513c1 0x121a5cdc32d064e 0x100c30744878182 0x102c3084b9f880a) (w 0x2e965c58ba38c2a 0x143a5d3c7810f95 0x112a243c557090e 0x12f21f8c44d07e2))))) (q (q (q (q (w 0xa6c30b4ba98c6e 0x6dc1bf88f31757 0x111c2cc85a90b66 0x1e5c3e584870aee) (w 0x117c1e987751072 0x193c326845308aa 0x286435e86c30ae6 0x27ec58387ab14a2)) (q (w 0x24041fc882916b2 0x17b433b81611212 0x241446088f511fa 0x2d4a243c5e1097e) (w 0x1eac50c857308a6 0x18dc2438b5913f6 0x240c18a8905120e 0x240c2438ba51752))) (q (q (w 0x241c18a86371752 0x144c0238450890f 0x167c00d8ab50dce 0x235c3e585770992) (w 0x28642b984550eea 0x28cc58387ab0f22 0x11f44148b5913f6 0x2d4e1f48b5d08ee)) (q (w 0x5841fc86711202 0x241446088f511fa 0x18dc24388f9062a 0x132400b845082c3) (w 0x15ec4804ba587d6 0xf541fc89e116a6 0x230447a88fd084e 0x2d7423a890509fe)))) (q (q (q (w 0xc5424388f902c2 0x15ec2eb41618c6e 0x1a3c1688650890f 0x2d7618a8ba096a7) (w 0xf125a9cb530d11 0x14044de4ba98742 0x19c44804bad898a 0xfa45d8c905175f)) (q (w 0x27ec5198791175a 0x15ec5904bad9052 0x241427f89010eda 0x2d7447c8bad1206) (w 0x14c448483150c6e 0xdac461476d82c2 0x1242f686cf171e 0x112c228845915aa))) (q (q (w 0x13142808505174a 0x27ec37f8a330f22 0x1db41f487211052 0x2d7447c8bad1206) (w 0x14bc29588c111fa 0xc540b085311212 0xbcc0ed41618c6e 0x167434781f9002a)) (q (w 0x11642d88401089e 0x23d447e872907a6 0x23ca00ac9cb160e 0x1dd40db837f077e) (w 0x7f42d8836b059e 0x2ca434486bf0602 0x543cb84890c86 0x17842f689090a7a)))))) (q (q (q (q (q (w 0x272c46088f511fa 0x27ec3c88b5914a2 0x131426480bd094a 0x76e1f488291466) (w 0x7e6217842b0895 0x183c3088b8308dd 0x16a45be83d707b6 0x1b2432082e90d12)) (q (w 0x1bd2179c9070d9e 0x112c41c804b00f6 0x183c229846b089e 0x2c3203dc8c111ea) (w 0xc562c888ff08a6 0x112c02580170de9 0x1ec18a4401889e 0x132426280bd0802))) (q (q (w 0x230447c83e9151a 0x16a42d8877711ea 0xbcc48486430d12 0x543cb84890c32) (w 0x129405e81db03f2 0x272c3c884c50992 0xfa441489fb1466 0x58448388f511fa)) (q (w 0x5654688f90a56 0x131426480bd0911 0x76e338890480f7 0x20e414d8b99106d) (w 0x21740cd819911e6 0x11fc20043159712 0x1dc41f284c50992 0x14062a087b30f6a)))) (q (q (q (w 0x1e6a282c1811145 0x132405e84890802 0x2e2c1e24637898a 0xc041b583b111e6) (w 0x2ec43218b290d7e 0x2a3448385ed1212 0x17845ac8a51002a 0x20a44e58a408e53)) (q (w 0x113a3b6c71f0fb6 0x11641f284c90a0a 0x242429e86430eda 0x23f45d8861905e6) (w 0x23e4295890711ea 0x28cc00a85fd151a 0x27ec3c888291396 0x19c4179476d8e52))) (q (q (w 0x1ca43b685391212 0x2a3429588291396 0x1ea00ac0151202 0x123c213407b8f3a) (w 0x1a32247c8ff07c2 0x20ba394c6891046 0x8d435f476d8732 0x6dc2f287978c0a)) (q (w 0x1f2c0e5862b0596 0x18cc34485b50eea 0x272c3fb86431652 0x2a2c5ac8a511052) (w 0x1ae4344479d8daa 0x1e740ed47b58c02 0x240446088f511fa 0x14e43da85ab1206))))) (q (q (q (q (w 0x2a2c41489cb0a7a 0x1e76481845d0daa 0xf0c1cd8295105d 0x23cc41c8a29077e) (w 0x23ca3dac19b0332 0x181413383b51752 0x1404461c4331047 0x23f418087b51102)) (q (w 0x117429588c111ea 0x8b45cd4a419212 0x1ed40db88f310ba 0x14043ba819b032e) (w 0x14ac46088f511fa 0x19e447745019212 0x1414263862305ee 0x1402282c42b089a))) (q (q (w 0x191c2db85050b6a 0x1d3c52089dd0d1e 0x20a44e58a330e42 0x27ec36a8a8b0f22) (w 0x1e7448181db08ba 0x241c47c8a8d002a 0x1ecc2a0450182c2 0x140448045058ee2)) (q (w 0x131430f86368a03 0x16441f489d50fa6 0x241c46088f50a02 0x117454688f902c2) (w 0x1e4441489cb1466 0x140600a890313f6 0xc04284cb550a11 0x14ec254888113ba)))) (q (q (q (w 0x543ce89090a02 0x121200ac907151a 0x12a631586290186 0x175a280c7cb0395) (w 0x322a0c5ef083a 0x19dc00a479d8732 0x1f4e14d83c28f67 0x113c225804b0835)) (q (w 0x15bc25485931483 0x1dc446b87850f2a 0x23f432186890b62 0x20a44e587f711ea) (w 0x14e429e89fb0f22 0x12fc48387b31202 0x58400a8673120a 0xbce2f682f28f67))) (q (q (w 0x242441489cb0a56 0x14125aec6190f66 0x16d43da88811186 0x23f44ee86890602) (w 0x20a44e5852b11ea 0x230e48486d51516 0x1ed44798b9b10b9 0xfc25c1c19b032e)) (q (w 0x9e40db85ab0ef2 0x14141d0842b11e6 0x16dc2da8b831102 0x178412486010c0a) (w 0x19043238b450d9a 0x230447a88fd1186 0x1b5454587910a56 0x9e64fd845d1212))))))))) (q (q (q (q (q (q (q (q (w 0x220418085e11045 0x128429d8aab16fa 0x2d74481845d04f2 0x12fc29589070c32) (w 0x2a2c41489cb002a 0x5843d989090daa 0xfc62d48a0a84f3 0x9e600a82791741)) (q (w 0x20da282c6771201 0xf0c14b82910eda 0x1a2c180867b156e 0x15ac2828a410b26) (w 0x23d447e87710f0a 0x13bc42e84ed09d6 0x14fc44086430a7a 0x14f43ba85008a77))) (q (q (w 0x13b427588f511fa 0xc1433d88ee8a03 0x180434585e5036e 0x240c31985010b56) (w 0x1e4454584a90a76 0x27ec36a87f71396 0x1dd446b87951052 0x23d447e853d0c86)) (q (w 0x13ac27684bf1182 0x141400a45018ad6 0x181c21985ea8a0b 0x148a29dc5ab0c02) (w 0x12bc11e842316ea 0x2df436785d70bb2 0x14ec48185ed159e 0x14ac48388f511fa)))) (q (q (q (w 0x14142c88abf1212 0x186428086d51516 0x13b40b088fb002a 0x241c13c856b09d6) (w 0x5600a8673120a 0x23cc13cc29b0789 0x2cdc180850186d6 0x1416594864314aa)) (q (w 0x20e428282f31211 0x294450c857308be 0x20a45ac89fb1396 0x12f448188f9120e) (w 0x2dba179c619002a 0x17ae48485938a96 0x15cc22f88390a0a 0x27ec4e58a511432))) (q (q (w 0x241c179882916b2 0x240c47c816111f6 0x2ec4179c015097a 0xc041d885008a0b) (w 0x2d6452889dd0d82 0x1404326807a8a03 0x23d447e850507d2 0x240c47c8161120e)) (q (w 0x20a451982f3097a 0x117c41c845508b2 0x544fd8a190ae6 0x1ed4284888080f7) (w 0x14163208ace85e7 0x2424179830113ba 0x20da179c4bd1206 0xc540cd88f3073e))))) (q (q (q (q (w 0x2174179854b1102 0x240c03d89091712 0x58447d8907097a 0x190c5d0407b802a) (w 0x16fc52642f38a02 0x242218acacf1416 0x117c41c82f31726 0x27ec50c857308a6)) (q (w 0x5448384bd1206 0x288442e407b80f6 0x190c360836b09de 0x19cc4828b5914a2) (w 0x241c03d8a8d002a 0xd7c11e822a85e7 0x1362280c5230d9e 0x14045268b9f165e))) (q (q (w 0x145c5be450991fe 0x107421185090916 0x19dc55f85d70bb2 0x217454684db0bda) (w 0x23ec483807b09de 0x19cc179890902c2 0x2a320b0c07b151a 0x1dec48484810cee)) (q (w 0x217446088f511fa 0x2a2c483807b09de 0x58448180150daa 0x1ec5468673120a) (w 0x1ee4138522802b 0x108c29241618a56 0x2752240c15305e7 0x28dc4e584c50c3a)))) (q (q (q (w 0x2df2284c7b90f7a 0xa4c526882f0cc2 0xefa30ec5bf0b82 0x28a41c685798af2) (w 0x8423b6c19311e6 0x187430a47798076 0x20e42f683151416 0x114c22e845f1206)) (q (w 0x1db4451431591fe 0x131c23a807a8c3b 0x1db63dc8a371692 0x205c479864115fd) (w 0x58442e8475033e 0x164c3b685730c3a 0x241c33c88ef062a 0x1a8c4848a8d11f2))) (q (q (w 0x5448286ab11e2 0xe4428d8362862b 0xf5c4178b7d0562 0x185414c82930bae) (w 0x240c41c85ed161a 0x23fc229845d08be 0x12bc280461d957e 0x17b456785d916fa)) (q (w 0x2bb432087ee8edb 0x14242b9816108ea 0x241c240876d1206 0x24041f48abf151a) (w 0xc5433e861d11f2 0x1a8c48486ab11e2 0x2da20b0c015120a 0x2994481844b0bda)))))) (q (q (q (q (q (w 0x14ac2b987b90a12 0x19f41f4861d02c2 0x23c418a8901157e 0x241435186ab1212) (w 0x2a3447c8015120e 0xd9218ac67102c3 0x18c42ec4509871a 0x108c2f68acf0a02)) (q (w 0x2b2c47145018a3e 0x240c22e85ab13b2 0x240428f84150a02 0x19642e48b8c8a03) (w 0x2b3c50586cf1746 0x114c22e89030bda 0x1a9c28089088c3b 0x1ec48083e911e2))) (q (q (w 0x23e45468161062a 0x1b3a280c907002a 0x129c4ea476d8bda 0x28dc4e58637098a) (w 0x15cc3dc87bd14ca 0xd8a3bdc3e908ba 0x17c43d047b3829e 0x1dec48188a316e2)) (q (w 0x186418a89010a56 0x241c47c8a8d09fe 0x14040b088f51182 0xedc13380b28a03) (w 0x23cc55b868d0d6a 0x28dc40487a70ed2 0x1ad414d80b28d6b 0x114c22f8839006a)))) (q (q (q (w 0x112c247890300ee 0x105420e86b308a2 0x120453b85250cea 0x1e3c0b08499120e) (w 0x1a9c47888270f46 0x140423a84c51212 0xc5448083e9002a 0x112a35aca8d11f2)) (q (w 0x2c8c20a848f0c3a 0x2b3a247c3e90a4a 0x29023d0c5ed13f2 0x15dc0fc87cb0efa) (w 0x240c5a1845d0ef6 0x23d4247851d0f42 0x1e3c30c84ff1182 0x11d426287a313ca))) (q (q (w 0x241c35a890107d2 0xc54546850102c2 0x2a3c3f6448f91f2 0x1a9c478863b06c6) (w 0x1dec48185931212 0x123c29585170a32 0x186418a89010a02 0x230447a84ff02c2)) (q (w 0x2a3447c8015120e 0x15d43c5890082c3 0x2e3c30e89e10ce2 0x230447a88fd0bda) (w 0x2d4a18ac3d511f6 0x140c23b857313a6 0x15ca23bc6a50d52 0x17843de86d116b6))))) (q (q (q (q (w 0x1fbc3f38a330c82 0x1c8c3ff8477098a 0x16ac3e785990aee 0x1174338890107d2) (w 0x23c421383151206 0x242435489050d5a 0x2e4223bc8fb0d4a 0x23e4483831516ae)) (q (w 0x241435688f1151a 0x23ec35289090d52 0x15ca18ac01502c2 0x1e3c3de844b0a0e) (w 0x123e26287a31466 0x58447d86a903b5 0xfa448041db802a 0x240c22e848f03b6))) (q (q (w 0x241c23b8475062a 0x23ec54688f9002a 0x18c436541db82c2 0x1aca18ac5ed13c2) (w 0x19c44808a11082e 0x11742b987b914ca 0x154c1cb83151206 0x23f421383d507ae)) (q (w 0x2a3447c88c111ea 0x1aa448286ad11e2 0x58447d86a51212 0xc560ed852b002a) (w 0x15ec243843713c1 0x20e44048b94884f 0x117c51b8a0b0c2a 0xfa424784c508a6)))) (q (q (q (w 0x17b433a84271202 0x1a9448486a9120a 0xfa45d7442791f6 0x109c481845d091e) (w 0x23e4483831508ea 0x23ec3548905151a 0x5860ed801502c2 0xd940edc2db0585)) (q (w 0x14942ea831586d2 0x23c433d88a316ce 0x122c5be89050d56 0x2424478807b092e) (w 0x5448286a30d56 0x1ee0b0867302c2 0x109e204840d1415 0x1ec48286a30bd5))) (q (q (w 0x108c24a407b802a 0x584339807a88ef 0x23ec3548ba080f7 0x560b0801500f6) (w 0x8a403dc14b06c9 0x149406b849c82c3 0x123e07d8ab4890f 0x123a24ac3e90989)) (q (w 0x1444265850f026e 0x49c1738128891f 0x8841b242e7877e 0x178c30045018712) (w 0x148c23a862c8b27 0x187620a85248bd7 0x2afa35ac6ab0e01 0x17b450589e10b7e))))))) (q (q (q (q (q (q (w 0x4a406380e68ef7 0x15141f040e7824e 0x110c56b477d8a92 0xd923c5c5d70bbe) (w 0x3d426547a18d8e 0x19ac00a47b588fe 0x14e426e85728f7b 0x13e427b83e08f9f)) (q (w 0x1f242b88b728fcf 0xfa433788ef01fa 0xf0a3f6c8fb002a 0x19b447c47ff8662) (w 0x228c00a87ed102f 0x27023f6c7bd1202 0x4a2411c4b3087a 0xf419883c502de))) (q (q (w 0x20e442e88f30efa 0x6340c987bf1102 0x5447f818b0322 0xf843df8a88878b) (w 0x2afc2a083c50966 0xb9a1e2c8ff0f7a 0x23cc3be803d0662 0x64c440883910ba)) (q (w 0x136c0c58191031a 0x23fc1e28903097a 0x228c3f6852b002a 0x121c28f42e791f6) (w 0x121e19883be878b 0x1b3a3dfc1490a45 0x107459e47ed8742 0x17d41ca86ce904f)))) (q (q (q (w 0x20e61c886cc906f 0x67c42e48c38cbe 0x238e470833311e6 0x22044798a0f077d) (w 0x20bc471818b0326 0x242447888c3106e 0x3541614881802a 0x2202461c36106ca)) (q (w 0x220648286a30d56 0x220447d854b16a1 0xb9c35189091146 0x1fdc31442e7920a) (w 0x4dc55a48819052 0x1ebc247851107d6 0x27ec55688a316da 0x138423d88c111fa))) (q (q (w 0x24242988b9709ba 0x123e48282e70d52 0x238e300841511d1 0x123e00a848f102d) (w 0x17d4474c3a50d9d 0x3dc33788ee91e3 0x15ac27087770802 0x11ec1f484c50996)) (q (w 0x14bc46088f511fa 0xec09348fb8a5a 0x5447d88169383 0x1aa44fd8b6d0f22) (w 0x1ef4480890505ce 0x16741f8890291f7 0x100400d845308ba 0x2e420b8777156a))))) (q (q (q (q (w 0x143c26584e109ba 0x11ec1f48b970a22 0x1e4446088f511fa 0x2c1c4fd87af16da) (w 0x241417386a91052 0xb9e32f882e8037 0x240447d801b102d 0x6e00a848f0f7a)) (q (w 0x12521f8c4150bb9 0x1006354882d08f6 0x123e15d822106c1 0x2aa24ac43d07c1) (w 0x17e436545dd80da 0x54334801a8f7b 0x6e32e83e0802b 0x2b9a40bc5f50d95))) (q (q (w 0x2d941f0482d89ca 0x1df429248c1949a 0x23f607080da91f7 0x20ba480c64314a9) (w 0x166a4e9c39f0736 0xbda4ecc5b303a2 0xc8c1df46238c46 0xf041478a5293f3)) (q (w 0xf82508c38d077e 0x28862f684271636 0x13ea53bc5e10c25 0x1704598440d881a) (w 0xafe15f8368951b 0x1efa401c7751005 0x202434447bf8932 0x1fee5b687fa956f)))) (q (q (q (w 0x2b2e1ed85f716f9 0x131a56bc2d30d15 0x16ac3034ae788f6 0x2cbe1cc817295db) (w 0x1b2a00ac01511ed 0x17b42e3869d13a6 0x241c37288f31416 0x242437189030dc2)) (q (w 0x17dc00d48f78db6 0x171c4e986cf0d9a 0x1a8200dc8ff0b8a 0xa5c470882f0cbe) (w 0x2cde30786170bf2 0x1854365829105cd 0x23841de42e793a6 0x274c17385f90c16))) (q (q (w 0x23cc47b8b370b8e 0x240c37089070dca 0xb9e36d89090dc6 0x17b43678b3113a5) (w 0x23cc47f88230036 0x240c37089070dca 0xb9c36d89090dc6 0x1b2c25c83e091ef)) (q (w 0x171c00d89d3087a 0x6e47f840b0c12 0x274c417865f0d95 0x18263088b310522) (w 0x238435086c50779 0x6c304860d0bf2 0x1b9447982e711ee 0x1b8c48186e1120e)))))) (q (q (q (q (q (w 0x1b3200dc6db1212 0x196436542e78cb2 0x238637f83568c13 0x127200ac01b0029) (w 0x1934513401b81b2 0x10ec03948f38c9e 0x23fe099851091ef 0xda2481c1931149)) (q (w 0xdec3614907844a 0x16d42db8a269213 0x4d409c86f493a7 0x9a413786ee966f) (w 0x2c763568b1c84df 0x2cf609b813b0de5 0x2d0e1b282db06d1 0x2464007800d118d))) (q (q (w 0x2d260a78364968b 0x98a5a2c0091689 0x8941b24b51812a 0x2d6e140826096af) (w 0x147a5aec2db0d99 0xd825b2c52501ae 0x10e42124b67856e 0x2d4a5b4c5df0bb2)) (q (w 0x24645a248039006 0x2d4e0c688a4968b 0x2dbe14a832d0785 0xe645b8c327077d) (w 0x2086147882096e7 0x2d125bac399077d 0x16725c1c39d0732 0x7ca4efc68f13be)))) (q (q (q (w 0x272c4ea4205840a 0x1a0634086bc9713 0xd825c5c1e304bd 0x18525c6c36501aa) (w 0xcb45a24b8f8482 0x10b43004b91864e 0x1f543c884570896 0x21ea216c9c50fd2)) (q (w 0x29342914b938332 0x2e5e155862a972b 0x2e660df828114fd 0x9625cdca4504ad) (w 0x10d4237473b8e76 0x2e8616d83ac973f 0x12525d2c0d10361 0x12562948525095a))) (q (q (w 0xc525d4c2311551 0x6b41324bad8446 0x37c0924baf835e 0x298653083549763) (w 0x18b25d9c2771079 0x1cac3774bb58556 0x2ee63fa862c976f 0xbd25ddca4504a9)) (q (w 0x16045544bbd8556 0x7540e54bbf879a 0x2f0e12485fa9783 0x1f0424e84ad0a49) (w 0x2f16256849c8f83 0xf5c2a18a391729 0x2cd62298b349473 0x2f1e152837506a5))))) (q (q (q (q (w 0x10e62ec84390bbd 0x2f26040808f1069 0x2f24456807d1085 0x15a62b4801480fb) (w 0x131a5e4c3e9089d 0x64441f4bcb81fa 0x22ba5e7c8a9179b 0x6344574bd1811e)) (q (w 0x21ac0c688b097a7 0x22b4096888a97ab 0x17c42ec4bd79252 0x2d40c98bce97b3) (w 0x2f7622e844c97b7 0xd925a3c6e3168d 0x2f0e21c85d91786 0x1c8237cc6f90f19))) (q (q (w 0x2bce353837315e6 0x2f7e49f808f1151 0x2f8642782891299 0x266c00680090f31) (w 0xa0c13e800897c7 0xa0c13e880697cb 0x3400488ca97cf 0x6b412f4be99262)) (q (w 0x2fae0068009035e 0x225f6c8b50019 0x2fb43b24bef916a 0x16c5804bed97de) (w 0x2fa2580c26104be 0x2e345804be9801e 0x2fae0078bea97df 0x127a5f7cbef06c9)))) (q (q (q (w 0x2fb25f8c519095a 0x199a5f6c8b5001e 0xd825f9c6cb0972 0x3c46742fd85fa) (w 0x2fde12285d897eb 0x251c004800d17e9 0x2fe6271894097eb 0x25025fdc0d90a51)) (q (w 0x19cc5fec94907d2 0xb841b04bff8ce2 0x81c100825e9803 0x17d45f988369807) (w 0xe544614837872a 0x126e256849a97e7 0x48a256caf90ccd 0x17e45cc4af98072))) (q (q (w 0x301e2fa85d8980b 0x2b941b24c09843a 0xb646004ae58436 0x12b625686649803) (w 0x199622f846712d9 0x14ce29885331139 0x25ba605c5ed0c21 0x19543654afd95fa)) (q (w 0x30361f489108cab 0x2ac059844100e9 0x30461c383be981f 0x304e20c841715a9) (w 0xd8260ac2251801 0x8945b44c178722 0x306e11285de9833 0xe241c38c0317d5)))))))) (q (q (q (q (q (q (q (w 0x307e2728a4e983b 0xefa610c32f0785 0x126a60ac387182a 0x126e31f86730a32) (w 0x2fb428cc1e116a1 0x2d4610d8223035e 0x97c04a80930359 0x1d925a8cb5104c2)) (q (w 0x972611c0950126 0x97614281e1012a 0x3096143828117d9 0x142c21e8a4d0aa5) (w 0x17c42ed45538972 0x30a610e8bd8984f 0x7ec167842f07f9 0x1afc35e8601046a))) (q (q (w 0x14921fec6d90c06 0x11ca217c423029a 0x180a238c47107aa 0xa645f644738b56) (w 0xf40914c2b8526 0x1314523844a985b 0x291e1cb8b488897 0x30be45d86a91161)) (q (w 0x2dee2f68b7b159d 0x154e36585530d9d 0x23fa2dec5bd0c21 0xe4436548ff8d5a) (w 0x282a618c5ed0cbe 0x22a2619c8b51046 0x30ac14b88350342 0x302a61ac5c71816)))) (q (q (q (w 0x67c42b4c378b8e 0x30d661a8bec9873 0x30941154c319862 0x17642eb8c0b00ca) (w 0x70445a8a130bda 0x1b2a612cc310b8e 0x1a841708c3b8bda 0xdac61d4c3d8cbe)) (q (w 0x23fc3d886ff06aa 0x22c443d847b0266 0x22d42958a4d0a16 0x156456788bb0d56) (w 0x229445788bb0556 0x1714337866d0cd2 0x30945f6865f187a 0x2b3a612cc31114e))) (q (q (w 0x66c4544c318d3a 0xf842fb86cb0736 0x30c428584b310f6 0x171c2e2869d17da) (w 0x3092618cc25116a 0x2b3a612cc311866 0x30966128c350cbe 0x30ea618c46b07c1)) (q (w 0x53c2914c338722 0x30f61d186cc986b 0x22c261fc1a11069 0x287412c4c418a62) (w 0x311635386d49887 0x311e45386a7117d 0x312636d86e1136d 0x312e42f867b10d1))))) (q (q (q (q (w 0x21da205c40b0b9d 0x21a2626c4e309ca 0x13bc42b4c4f89de 0xa0c18f83c298a3) (w 0x3134627898098a7 0x313e3f48600989b 0x253a62ac9e50b35 0x2fe6337867b17f2)) (q (w 0x19ec45e84e3115d 0xe645f64c578cde 0xa943b54c59873a 0x42c0934c5b860a) (w 0xa445f64c5d806e 0xca45f64c5f852e 0x19c445d4c61865e 0x15cc35b860498c7))) (q (q (w 0x1e3c3dc87e90daa 0x95a632c6e314ca 0x1b5420d8a2d00a2 0x235c29886b70f06) (w 0x1ade1e487cf0ae6 0x106c10c872f0f11 0x95c35286a700a2 0x1f0c3dc8a450e02)) (q (w 0x160c2f185e50d6e 0x1ade37186070c0a 0x1dc439781b50431 0x14f420d87850f12) (w 0x1a9c3e7857300a2 0x1c0450c82570d4a 0x1fcc3f487f1148a 0x113c1e483e50d6e)))) (q (q (q (w 0x1b8c2ad8c65089a 0xcc45af405188ba 0x1ade2038042836b 0x1812397c193187d) (w 0x12f43f4852b15e2 0x24423b8c45d0e02 0xa545a24783811e 0x38c09447f3851e)) (q (w 0x30fe0c888a495e3 0x31963f3832b15e1 0x28ba509c5891425 0x16242be4a2f8b12) (w 0x2fc606b8bf08afb 0x2e4202cc05911ed 0x1cbc5e748f78642 0x276e32b89da8e5f))) (q (q (w 0x201a58ec5631639 0x1a9c5e34807801e 0x240636b89009723 0x2b9a5e3c5671795) (w 0x71c6024ae78abe 0x14de2b185369797 0x1ed22b1c5590f9d 0x6ac5df45678ace)) (q (w 0x1f3e0e288368f6b 0x28e2200c5610801 0x1b7c408483787be 0x28e60e48c649023) (w 0x12f2594c6d71651 0x1b7c31944bd8dc6 0x289e2c28a268c67 0x23ca4e9c58313a5)))))) (q (q (q (q (q (w 0x160c40648f38b0a 0x112e2b2844a901b 0x26a3b8c55b0ee1 0x14da04cc099000a) (w 0x1b6c2b1409b8d4a 0x158e2ac882c8a6f 0x2e62416c55b17b9 0x2c5d64b99838e)) (q (w 0x2ca63518b28975b 0x1dea25ec55b0979 0x1b74579455b87aa 0x14ee36f853a8ef7) (w 0x113a3b8c6e30ee1 0x15641f4845f0102 0x2bce0c5889c8ab3 0x5525dfc93117d1))) (q (q (w 0x16720aac005000e 0x1f342bb4bcf87d2 0xf742c689e097bb 0x16343084be98b12) (w 0xfa44d54c058b16 0x77c53f4c6592e6 0xfa44564c6783d6 0x31ae10e825e98d3)) (q (w 0x31b63838751062d 0x26da637c3010785 0x2fb2638c9ab0b56 0x1941154c738736) (w 0x1b2a63ac5d90bae 0xf9c56a4c778772 0x31ee62c83be98f3 0x17ea63ec679116d)))) (q (q (q (w 0x26ca63fc5d90872 0x2eba640c9a70b56 0x2f940068c83801e 0x1e1a642c27d0506) (w 0x9f45f2800d001e 0x3c3e34c878506 0x32264cf8009001a 0x322e4bf86431305)) (q (w 0x30ca646c22517dd 0x33c0ab4c3385ca 0x32460ef8a5c991f 0x24a2649c44500e9) (w 0x17c45cc4c9587d2 0x33c0f882fe9733 0x11ec31441f1800e 0x325e41185228c53))) (q (q (w 0x32662fc84ad0f79 0x267c4cd86431345 0x28943218be29347 0x24006800f0f8e) (w 0x3c0d949a39346 0x326e2c48009001a 0xe0a64ec2b1100d 0x24823aec71b0eba)) (q (w 0x2abc45d4c9f8c86 0x328e2d5868a9943 0x2fee0a88bfb06c5 0x1492652c1ed157d) (w 0xa545f64ca7829e 0xf0c1c483871953 0x66441a8cab877e 0x402656c19b1152))))) (q (q (q (q (w 0x3282384c6eb0e12 0x982650c6750cde 0xe4c64e4caf851a 0x992658c36906ca) (w 0xaec1b04cb3812a 0xaee1c482210f9e 0x18b265ac4e915cd 0x2b1c4fa47fb8ff6)) (q (w 0x2fde5fb8c7e996f 0x240265cc2771069 0x2d8636b86a316c2 0x2d8265dc5ab0b35) (w 0xa0c5c54cbd8aba 0x32b41968856997f 0x2fb41c5887b032e 0x2c02656c389070e))) (q (q (w 0xfa431b4cc182a2 0x274c27386888c6f 0xbda661c6d7144e 0xa445bb42f78556) (w 0x30046018c9a96ef 0x331e1c88362998b 0x3326582879108a1 0x21bc006800f10b5)) (q (w 0x2e32665c86f0012 0x240d74ccd8436 0x244694ccf801e 0x33464b4800f001a) (w 0x2442669c1e104bd 0x30da66ac96b03aa 0x154c30a4c37852e 0x3366096888e99af)))) (q (q (q (w 0x2466dc1af1591 0x197c64d800f001a 0xa4461b8c3b0b1e 0x326c66d4cdd877a) (w 0x337e1cd839f19b7 0x3014307829b08dd 0xf641ee858b0b1a 0xe7c1cd800907bb)) (q (w 0xf740064ce199ba 0x33741cf839b19be 0x6644244cdf99c2 0x3c60288930536) (w 0xe6c1d0839f19be 0xf8261bcc3719ba 0x4f466c4cdd88d2 0x337e14b8c0a99b3))) (q (q (w 0x336a670c38d06c1 0x336e61b8329065e 0x326c19d822b1591 0x93c61b8329065e) (w 0x338e1c686ca8457 0x242c7822b1262 0x30dc197832919b6 0x31dc605422b8bda)) (q (w 0x8ac006858f0b16 0x30dc194832f0bda 0x162c1dc8c0a8457 0xca4197822b001e) (w 0x3c2c786cb186e 0xcbc19485ed0456 0x30145f5422b986e 0x8ac417828b0773))))))) (q (q (q (q (q (q (w 0x8ae61b832f0652 0x21a234fc69f1815 0x1b2a076c0fd01da 0xe7c1488c370d3e) (w 0x21ea115c5ed0456 0x244a34fc133027a 0x3b6076885f01de 0x1e32077c00d0021)) (q (w 0x243c3482f943e 0x1e1e4ca800d001e 0x2f8a61bc39b077d 0x28742264be3801e) (w 0x2eec3904a1d84ae 0x311636c8c449777 0x31de1f4808f08a1 0x2ea266dc0fd05f1))) (q (q (w 0x2ea612c82550092 0x287c17a83010775 0x33961b583451052 0x301a30dc61b0b35) (w 0x1bec2cd4c078442 0x2dae20a8b6a8df7 0x84c12a4ce78b3e 0x33ae15482fa99d3)) (q (w 0x11142fd4ced8172 0x7dc16881b6888b 0x42c0d745fb8b0e 0x197c5344cef820e) (w 0x1bc2a84cf1963e 0x962679c17702e6 0x11ec5da4cf5839e 0x1a2c2ca8bbc976b)))) (q (q (q (w 0x1c0439088090e9e 0x33de2a586cc8b2b 0x2c405682090539 0x33e614483c0853b) (w 0x1a2a67dc28f0781 0x64c45749e793ce 0x14e43ba4cfd9282 0xdf61be881899ff)) (q (w 0x1c0240cc225148d 0x118c2c94d018aba 0x340e29e880c8b27 0x341629e85390eed) (w 0x33fa683c4230bbd 0x8cc4dc4cff8a7a 0x3426303860308c6 0x1bda340c6810ae5))) (q (q (w 0x258a685c30d060a 0x258a5e8c25717a2 0x258a686c415105a 0x1a0c35f4d0f811e) (w 0x1a40b946838c06 0x344e0a383629a23 0x1a9c4bf8c8b172d 0x24c53e4b979306)) (q (w 0x34560c888ae94fb 0x2c9268bc1390dcd 0x23843904b258e36 0x280409e882491c3) (w 0x1cfa500c8af12ea 0xcb439f4d19873a 0x2dcc1e083c3073a 0xa0c13e873e9a37))))) (q (q (q (q (w 0x346268ecd1b16e6 0x34744344d198732 0x22bc0c5818d111a 0x3e43734d1f99fa) (w 0xb6c16c8a5e9a43 0x34962e08c0a9a47 0x349e39f86591875 0x5ca694c5ed1745)) (q (w 0x37c0884d2b8486 0x34be5d18a4c9a5b 0x1daa102c0290409 0x97a1a3c33f068e) (w 0x25f2698c213039a 0x129c3294d339816 0x1fd409585ea8ca7 0x1aac5008b59104a))) (q (q (w 0x28060a083588bd7 0x302a574c6ab15d1 0x1b7c6514d35841a 0x335e5d18cd69a6f) (w 0x25fa69cc6ab12fd 0x34f63558d3b8cd2 0x16ea69fc39f0e7d 0x16ee2cd859f07f6)) (q (w 0x1d3c1548ced1049 0x15dc4ec4d418e42 0x1b9c37986ef0f96 0x72c325862a9a87) (w 0x1bd437987cd036e 0xbdc0e981cf0172 0x192e15586a7177a 0x2a7a6a2c30d1551)))) (q (q (q (w 0x351e30c825b03aa 0xd240c280f91a85 0xc146a24d43854a 0x350c17d82f501f2) (w 0x27ec37e81d51a82 0x20a458387210e9e 0x351c54f8215042e 0x25dc4aa8963011e)) (q (w 0x260447c891311aa 0x15743538721148a 0x350e30c89830db6 0x95c68dc2671a35) (w 0x351667e8d1f11f2 0x351e18681cf05e9 0x3cc07c86e70dde 0x85c1a1833d030a))) (q (q (w 0x23c0c688691a8a 0xde41ba888d12c6 0x25dc4aa8d4306f6 0x347c47c891311aa) (w 0x29144fd86fd1302 0x157435387210e9e 0x350e49589830db6 0x351609a82a906b1)) (q (w 0x352612d818305f5 0x35240e981cf0f69 0xd641a9813906f2 0x1d3c5228b911a8a) (w 0x351635387210dfe 0x17ae5b0852b0bd5 0xc3407980f90f69 0x1d3c0ea859505f6)))))) (q (q (q (q (w 0x2ef22cac2ab0e42 0x1f3468586f7039e 0x17ac1ba85950396 0x1c843a788d512ee) (w 0x351410a82170d4e 0x322c5cb88af0556 0x20a43fb8d4312fe 0x347c47c89131302)) (q (w 0x1574457892b0d4e 0x345a2cac9830db6 0x99c67a45eb826a 0xcc437383bb0dde) (w 0x61443480f301f2 0x23544bb8955031a 0xdac1ba83431a1e 0x73c2f586ee8f6b))) (q (q (w 0x2e446a4837903a6 0x1d3c522835906a6 0x2e4635387210dfe 0x22345228d1b04b1) (w 0x1c8437f8ae9025a 0x2e725cbc8af0d4e 0x2cdc37987cd0bf6 0x2e5c0ea81d30c96)) (q (w 0x4d4687818d10d2 0x1c8437f874f15d2 0x85c35388290fee 0x1b6c1558b91042a) (w 0x25544bb88d5115e 0x2e4410b82150f6a 0x27ec39086fd148a 0x1654334897f0556)))) (q (q (q (w 0x25dc4aa855d0db6 0x347c47c891311aa 0x33f449589830d4e 0x3cc6904595915e) (w 0x1ed62bb859a8c97 0x85c0e981cf1621 0xca41df4b91842a 0x1bd45ee89d8972f)) (q (w 0x72a4ecc2a91622 0x18ba5cec6ef0e46 0x20140e5862b0ca6 0x1bbc37b87230ca7) (w 0x201604389628e47 0x28024bdc67112f5 0x2f424286f3042e 0x1fd4315862f0c8a))) (q (w 0x22ba500c78116b2 0x4b445741838306 0xc041dd83a1111a 0x96c133818305f2) (w 0x4b60ea835704aa 0x99c2d485ab1a65 0x5c00e82590b3a 0x1917))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(13,1089988771796639923),(31,954875282531164297),(40,309519165222767995573359730702),(43,792727552393306248),(44,111611974123661),(61,846779545692643467),(62,9664061455),(76,11678122127),(77,12765709898993713274909),(98,126033542186047456325828627),(115,65289816507438526236926088),(118,963870386016215063),(119,564555065922452710034360025104),(150,234991015192394812892021978065190631926927887197134890),(170,102265051635847),(172,119859250954395),(173,125903880405126),(176,103366643654795),(193,963817601069408271),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,1121502422637977753),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,23757373539),(237,1089975025887764626),(238,10847144907794660253702),(247,1035927981531660455),(248,569508035411287266775788642451),(249,1035927981128999046),(252,12322848430735546228806),(258,1049465169229701263),(268,1342104577746755594),(277,139104932995265),(302,788223404620783751),(311,117269494144196338226946082),(316,1085473625686343825),(334,594274090083935937876026572940),(343,11289920815357093109778),(349,9335169500120043937965),(351,1094477525197996179),(352,837769598330101906),(353,1089971177462849682),(354,1089973376486105234),(355,1089973376620322962),(363,127243722429311588778786836),(371,1139544311153000629),(377,120960977158283),(379,11437499272096421175318),(382,846779546699489450),(394,8929066404872709161106),(419,316941062064586814320378339350),(428,38690127656592922642825242),(440,1134992872366907451),(446,123617277192009961460531234),(476,8892141388229699272872),(482,8929215044004330766538),(489,14794739153262386675778),(494,16175112385),(503,12027664488512367419398),(504,129757540073547),(510,284383374490721734512147088713562060227569061898690594),(512,38689869442725882091987023),(517,1117024664621293736),(518,1117020815256895700),(525,1486237360156401674),(531,139104395927753),(534,888879638002563292213115723846),(535,120960977182859),(540,15168282794),(546,1135039063398908045),(549,26599578134329822517215302),(568,16107839632),(569,111225898316026438285582384),(571,1094495120403939467),(576,120960977428619),(577,12470512453668972429395),(578,12470404365078758055954),(579,136902151209113),(580,12470512453668838203410),(583,1094478076094898349),(586,8412701700842472407194),(589,73753441132047226266411154),(596,7505328437694192634765444486185044),(598,9150688575525389566132),(606,549501283120906319),(640,106115422855322),(642,139104395952245),(644,1139516821147566234),(645,1139536064882999453),(652,792729753027223687),(665,138548934844507),(667,1585335794150318160),(669,500916249596007452038377671161135122415682),(672,132506319544525),(681,9335115476167445512380),(682,1135028616293875868),(683,1558314196654440474),(684,12322888959833657434129),(685,9335142504912639361225),(686,95),(689,1540278906819895321),(691,12618090908207934595091),(692,1425454),(699,23757471843),(700,9334921799391759401113),(702,1859799),(713,13577380167729594302541),(714,1135024766325276758),(732,13282160193960348811304),(733,891425031574052344718489354278),(734,1121528814205984944),(742,1117020816129196200),(743,1117024664621220008),(744,15838306347),(750,6494033123002691993736),(756,1639371844329504812),(757,117570471193471488694116358),(765,14905496164052754554914),(772,1139544312226742453),(781,108203399281535828987011110),(782,120960977158219),(785,93696068076206599713513494),(788,111830139842387969061904471),(793,113652604392412726822567977),(795,31243321877582079523831428445331070963849705832482),(805,117570471175457090184601610),(808,13724936101522781667380),(809,67798133153083089652154357859448422450),(810,1139547611231781052),(813,1950088878576943126),(817,1135043461982863572),(818,16106790929),(819,1117027414004367540),(832,517287686348098951916674426899430927728720),(833,517290344804090521748420257033196610723888),(847,85768014356507),(855,14610379820359375077434),(857,12322934004626561294410),(858,1860057022566481979),(859,896308694488260742),(874,233105056022622),(883,14351864145614343323654),(884,111830250549877308759097394),(885,14499438098204019736582),(886,14647012050793696149510),(887,14315123789751604543522),(888,2312442300355490579888528234397714),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,1508763056686546982),(893,1400676665629884454),(894,3514655),(895,3547451),(896,227057742069854),(898,3350799),(899,14499591230488700059682),(900,1338772741642229448518014897045510),(902,3318039),(906,11548112178695171801122),(907,3547423),(908,3318049),(909,14647165183078376472610),(910,14794739135668052885538),(911,14499591248083033849922),(912,237503102533726),(913,4125806662055319176291431310099830059099815970),(914,1139516821147631770),(916,7627077366491404415415201427030088),(917,3186987),(919,1573008),(920,3383599),(923,166584602542174),(925,316946806048744545341571121166),(927,963869287847886934),(929,3187015),(930,3383607),(932,16624574910307145563291670),(935,3547447),(939,3121467),(940,3416379),(941,8053768270),(942,2028399435128454376716930002468892),(945,3350845),(946,80273610948638),(948,3547457),(949,38690127656591273710993430),(950,139104395952316),(951,3252579),(952,76471494615898292943970352),(953,3285347),(954,14942313105852063088706),(955,15052993570294320398402),(956,70124486732194071539032209),(957,4612109392530448465962),(958,1026942225773822109),(960,3318099),(961,819684822149750799),(963,1035926881885814886),(965,1135039062661112010),(967,3481935),(968,3514703),(970,3187027),(971,63145794043468081268095189159235944493),(972,1089951383434608754),(974,68915893012521213693763723),(975,2842967),(976,9335119975917305544858),(978,13208413754460270772294),(980,3383643),(981,3416411),(983,3514715),(985,986391685037965469),(986,13209463093723271061542),(987,1080944184179867760),(990,1139544862318100653),(991,1094495670428213395),(992,599229175598864247485581377675),(994,702641815480746012),(995,1116972981198831736),(996,38690127629586719383674911),(999,1139547061408456877),(1000,1616854393935183942),(1001,132504104665233),(1009,277331515718236839119298248748),(1011,1121521666105114777),(1014,1139540462862344349),(1015,2454458798286921186300601679102022),(1017,7121262966551994310710),(1018,3416435),(1019,3449203),(1021,12655015937498684211250),(1023,136902151110809),(1025,4192714342501109059612010883309064809450373186),(1026,963817602411520011),(1027,1026919683100868776),(1029,4169450606598021529670),(1030,2454431560583041301546289728946210),(1031,11326598117525976858630),(1032,36876702132791713634959448),(1035,139104597016749),(1036,1139531114798768285),(1037,16617114724944771795730637837180223498),(1039,316949526759091048599135862809),(1040,106114483200145),(1041,125359158403281),(1042,38690127656593473002684442),(1043,139103389311181),(1044,230906032767070),(1045,13097485548602093813766),(1046,1504264403250921486),(1047,2744631),(1051,1139531116543705242),(1052,1139544860908806325),(1069,684627416971264024),(1087,120960976576539),(1088,38690127755702903992205394),(1104,12953550905),(1120,76473745632148873740386504),(1121,8929070911221921120426),(1123,819735405792378934),(1125,837749804301860922),(1127,864771402066083904),(1129,80273610948686),(1131,14315123807345938333762),(1134,2810167),(1136,38690127656593473002618906),(1137,111229513909390082480668747),(1138,13577871088677286715472),(1140,1139540462862180509),(1142,1135006073687965820),(1144,139102986281117),(1145,2535600817311215543840439949131810),(1147,869296444452053046),(1149,8412701696994047139994),(1150,64383048328715367900954771),(1151,104575551798932480008347677),(1152,14020088512500852293692),(1153,12214345782),(1155,102816284008602),(1156,940873120095352194018654511133),(1213,133605024907350),(1233,76171477310752275358351477),(1244,1639378441399271468),(1245,1504246261309063238),(1246,1504264403250921542),(1247,196819561537603),(1248,7969822195092963901585),(1249,11142049619144025038865),(1250,3383655),(1251,132504104698029),(1252,8486186887577791701081),(1253,3449209),(1254,15167995979),(1255,134704738697353),(1256,1026940026482163865),(1257,2535600816102142132265419658395682),(1258,13872496542763753201752),(1259,8486484160886587252763),(1260,32702448485549339052305567458182708758132740407302),(1261,1139544312226996437),(1262,38690127778221451616387128),(1263,316949223900487379383126261798),(1264,129757540466892),(1265,131951059673118),(1266,3481959),(1267,38690127778221452287524920),(1268,3088695),(1269,1026940026280878283),(1270,3023183),(1271,202868486258782),(1272,13023977843319485694008),(1273,15839543339),(1274,102816082608270),(1275,11142297321521979711530),(1276,136902151209143),(1277,235304079278174),(1278,2482463),(1279,94012136865822),(1280,2482738568319343404872989168015364324265947761207534608390),(1281,1094477525801844870),(1282,11437526296992653131814),(1283,36574175493948582075686982),(1284,139104596893867),(1285,139104396050640),(1286,139104396001482),(1287,851266649557827642),(1288,9334921798839721664636),(1289,2040035),(1290,6752269523437428572296),(1291,851266649557827614),(1292,3514721),(1293,132504104665257),(1294,232756908816962640674497576974),(1295,3449143),(1296,1139543212178481356),(1297,1135026965348048954),(1298,1134987379708313724),(1299,2535581007851665260734022372622370),(1300,139102986444973),(1301,1040432131049119914),(1302,3481903),(1303,1859767),(1304,16980418780),(1305,3449175),(1306,2810143),(1307,3383639),(1308,9187397382547679944840),(1309,12953493680),(1310,1292563332980850710),(1311,963870386218524806),(1312,827043686091145484349154623558),(1313,38690127656586875127513102),(1314,3547439),(1315,1139531114798727325),(1316,106115489980589),(1317,139101174358189),(1318,1139536064883155144),(1319,38689020824942297481789462),(1320,3416445),(1321,7121285487298574753916),(1322,114852675792886374056296508),(1323,1139544860908806301),(1324,16980418748),(1325,8486322025257252348046),(1326,102816149790886),(1327,1085473625686343855),(1328,302075505649895039029792260122),(1329,133606502359210),(1330,3383631),(1331,16644055070),(1332,16644571265),(1333,136351656714294),(1334,2941271),(1335,139104395731117),(1336,1693419988129865753),(1337,8929206021953145167936),(1338,13208413754460270542886),(1339,1085495067505197165),(1340,8080597228530393317516),(1341,136354877939814),(1342,842269899086766219),(1343,74962293209726508034556072),(1344,1035930179346415643),(1345,16644964481),(1346,869297544702107818),(1347,136354811551958),(1348,132505715417264),(1349,3481969),(1350,1085497268072095913),(1351,13557538989),(1352,1135039063399211180),(1353,1116994424628682904),(1354,8080646800016091431062),(1355,8486484158686758821927),(1356,65289669010057027776749704),(1357,9298010295746184970396),(1358,15200693644016407478328),(1359,7651246166),(1360,102816753819802),(1361,2596457951153937292122937868648504),(1362,1400645325454360590),(1363,2028448957264014187361744988487686),(1364,2028404384168011861222355525255174),(1365,113643749955256794804297784),(1366,68725584314442),(1367,1135043453391888414),(1368,977373487780929670),(1369,8053899350),(1370,2028466290842674116885172300431366),(1371,15200693644017212915800),(1372,986403778591932555),(1373,972895731106103367),(1374,13208332681418425950255),(1375,16242229475),(1376,114852675792889672658419741),(1377,15167873163),(1378,15167496235),(1379,15167774859),(1380,139104396001450),(1381,9335169527061703000269),(1382,102816149790862),(1383,139104597450972),(1384,864757652734271518),(1385,111830139837875022511693879),(1386,2028466291749516060052333485178886),(1387,113643749955250745678168117),(1388,9335079442422691348680),(1389,986406529451647123),(1390,68916704763853643288092819),(1391,139102986403957),(1392,990912328639144083),(1393,139104060407989),(1394,842269349196808334),(1395,12618090910408166268950),(1396,11585073225236054728730),(1397,139104060145781),(1398,111225898316026437949849648),(1399,7121204400513036157064),(1400,7969822201690302128264),(1401,138548935098399),(1402,1085497268072218825),(1403,132504104698001),(1404,7969898747490334834823),(1405,11437373169657520209951),(1406,1135040155125456974),(1407,1139544860908855483),(1408,792729753094414482),(1409,8560226104488653357120),(1410,1927611016977039451),(1411,3449191),(1412,1026942225639637192),(1413,8855301946026721869968),(1414,74962293209726508034818248),(1415,2028466291749552967052931537059858),(1416,16616688732438838669006218255830958086),(1417,7121222421509420777611),(1418,9150454358654328406168),(1419,1094477526070542490),(1420,869297544030929050),(1421,139104060383445),(1422,12765561280205473407007),(1423,16913006721),(1424,1139543212044271820),(1425,139102919434394),(1426,277331515718200797126260490274),(1427,120410617782426),(1428,4612231017210527285304),(1429,38690127656611067336474650),(1430,277331515718236839119298248765),(1431,7121258450306439741580),(1432,1085497268139204777),(1433,132504104689837),(1434,132502963167313),(1435,123615100291544634567647238),(1436,68916704768357243251392650),(1437,120960976511003),(1438,122407096840658888262115334),(1439,9335169527061367455961),(1440,129757540466889),(1441,102816485294234),(1442,819754099772031030),(1443,1657386792527921231),(1444,986391685037899933),(1445,61057026490673648194666635),(1446,1094477526070411403),(1447,106115221495953),(1448,56523923687580200839815198),(1449,12214255641),(1450,139101174431901),(1451,103366643802266),(1452,228707009511518),(1453,1085463729074946190),(1454,1139544860908757171),(1455,106115422945437),(1456,4612231017210527318076),(1457,38690238463189494440640604),(1458,120960977551507),(1459,1094478076094881962),(1460,124259445063818),(1461,11409317963),(1462,3514711),(1463,106114214731921),(1464,106115490029721),(1465,106115020071065),(1466,106115221594269),(1467,132506721984685),(1468,869297544366366874),(1469,139104395952309),(1470,9335169527061367455956),(1471,103366642786331),(1472,106115490046105),(1473,7121294492848293650486),(1474,1139543209829179537),(1475,129757540491469),(1476,15532703509397612847192),(1477,1040428282691272873),(1478,103366643761299),(1479,1085497266528559277),(1480,2028404386284037923464322595741730),(1481,10469228561),(1482,9335079442422691332250),(1483,136902151209141),(1484,1117025214175502509),(1485,1950085030084952078),(1486,30831298194872739230449698),(1487,114912589840528),(1488,9298023808193931870364),(1489,132506990485680),(1490,98416425255046),(1491,2908499),(1492,3367548648892260790728930442054176270729756678),(1493,1085495067505336465),(1494,8929066404873044705419),(1495,788210208669253766),(1496,7969822188495894134931),(1497,6862837375892594237487),(1498,916112505588842238706562064439),(1499,11031603344631304355874),(1500,15385134060407697850418),(1501,38690127656586875127545894),(1502,11437499272096421175334),(1503,837768498281513018),(1504,1594328697606103079),(1505,9298240001317547622554),(1506,1089992620221554834),(1507,12617969311018801094687),(1508,100949106390486919353589774),(1509,9335169526511208620205),(1510,105562780467231),(1511,13208337187767973437478),(1512,11142797238123048067114),(1513,14362001433),(1514,14630977626),(1515,102265051004955),(1516,132506319167658),(1517,7674710322558048206879),(1518,27381350499),(1519,105557411618831),(1520,8929021365024385925136),(1521,8929251051358054056050),(1522,8412584591307564245127),(1523,68915892971992665942253714),(1524,1876186),(1525,8412526042313250930856),(1526,98967590600734),(1527,846779546095444138),(1528,133055739748507),(1529,76473487157030168680571050),(1530,864790096045736000),(1531,1135039062660751530),(1532,105565397917760),(1533,986399381686542483),(1534,8486466149785069477952),(1535,1094480267869478976),(1536,102816753819818),(1537,101716571013289),(1538,16175112368),(1539,139103389049005),(1540,139103388950701),(1541,139104396050608),(1542,819711762869313590),(1543,53199082445646305766228104),(1544,106115422945461),(1545,2028466291749516073564784185065478),(1546,106115422920879),(1547,1139513522210095274),(1548,1017933375103950986),(1549,124258371461295),(1550,564558995558641345920847175850),(1551,38689020820434848892264470),(1552,136902151110825),(1553,788210208870621214),(1554,1139547611097038878),(1555,132504708554922),(1556,132506319184045),(1557,1085466478122246174),(1558,7969898747490334834833),(1559,133055537700894),(1560,8892357580805304320145),(1561,1139543209426755765),(1562,990912328639144093),(1563,139101174431925),(1564,10201079838),(1565,139104597450940),(1566,1139544860908757149),(1567,12214255633),(1568,119855156797470),(1569,1508732266602610702),(1570,1909594969065898043),(1571,138550948356126),(1572,16913465473),(1573,83568655515672),(1574,136353804386393),(1575,15200693639618629533776),(1576,83571004612638),(1577,106115154436265),(1578,1914087023150120998),(1579,12281651230),(1580,869298643206905886),(1581,316949526759091033205973098518),(1582,7969961814928823361671),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1586,1135033558256771143),(1587,614091105974070521880817033383),(1588,56630687883294),(1589,96768768712870),(1590,2028399433919380983149711151349784),(1591,12953452601),(1592,9298276032309361516649),(1593,9334921799940508549150),(1594,1062973769357050028),(1595,826975079550868842794516340767),(1596,17115838912022541379696567684838801414),(1597,869295894427836446),(1598,12281757726),(1599,1135039062660710570),(1600,9150675058121249792105),(1601,564555066033151200969620537478),(1602,8412584591307564245134),(1603,69521647212432485109850214),(1604,1116991675178483832),(1605,487334532919604264888247776532254792278023),(1606,103366643810479),(1607,981870491076845706),(1608,842273747444818089),(1609,1067447680156934282),(1610,837726161378795578),(1611,8412701705241055862938),(1612,76473708765689468830515373),(1613,124806650757288),(1614,8412557571359201657000),(1615,9150404784419448447030),(1616,138550746980382),(1617,113643749955257346237980728),(1618,1089995916138832007),(1619,990912328102273181),(1620,7121253957703136583710),(1621,869297544768921630),(1622,106115557187614),(1623,1085463728873414798),(1624,68915671624569631903293594),(1625,788223404419457159),(1626,103367622207080622914215958),(1627,1017916331868340363),(1628,648580472037040158),(1629,13208413754460270772262),(1630,563016481593065532),(1631,1040437628540108969),(1632,8080516174183870578843),(1633,4192710258614144095408718211193115768867061794),(1634,8375664084311025746090),(1635,1139513522210095258),(1636,316947410142769027822110949390),(1637,810742502202212376),(1638,846779546028318867),(1639,8412526040113959207050),(1640,98967590600782),(1641,792729753094529159),(1642,1035927975088218151),(1643,9335137998564903846064),(1644,981870484633411611),(1645,11437373169657520111647),(1646,8892357580805304287377),(1647,1139543212446720169),(1648,1139516821147631786),(1649,1139544861982597307),(1650,32071195419342400192385773815776763942),(1651,13208634425342574510118),(1652,1360181098931675174),(1653,11437247068317056942099),(1654,11437247068317056983059),(1655,968367938397724810),(1656,134703060787329),(1657,623987674079266906143974391953),(1659,1139544860841705629),(1660,106115489980561),(1661,106115489964177),(1662,14362869846),(1663,14942425704639981224002),(1664,27717009530),(1665,20771641865699893887500953730400223266),(1666,15053106169082238533698),(1667,124259512172683),(1668,911233885886549804933479530539),(1669,123617129618052973334986786),(1670,12323388923166251991054),(1672,6936682921528617214091),(1673,846779546229514387),(1674,14362001425),(1676,7896075762190894997590),(1678,7896075754493575372886),(1679,14362730582),(1681,1085473625216540847),(1682,1139543212379472041),(1683,626471111014238525035218534486),(1684,139104395796656),(1685,6936773003967129141396),(1686,64684246671374755394920582),(1687,76473450484243694521901232),(1688,96768767647783),(1690,1139543209292464297),(1691,13872496542763753201720),(1692,1089988765822926907),(1693,136903559888982),(1694,1121513963214520379),(1695,76472454166387487000559702),(1696,316949525762813730838326591507),(1699,11437526291494759424041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570234,get4 s2570234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f412c82671815 0x167c2d485ab0032 0x342c3e685770b36 0x8544ec8c8b05f2) (w 0x25dc4aa812d042e 0x2aa2096c1d511aa 0x85c10a83051916 0xd4c6a382f505f6)) (q (w 0x75446a897712aa 0x2764155812c93b3 0x1d64522874f160e 0x2d6439088291a82) (w 0xe6c69f412d83aa 0x2aa632588ae93b3 0x25f2645c3050dde 0x4b44bd4cf58c06))) (q (q (w 0x322c17d4d0f8dc2 0x23544bb8955177a 0x18aa645c2ab1a8e 0x1f2c0db81cb0c8e) (w 0x1bcc09a88ae9a2f 0x85464581d31a2e 0x2ba41a98d47042e 0x1d3c687897f0556)) (q (w 0x2d6439087590fea 0x23544bb8955025a 0x347c47c89131256 0x1b8467e855d0b2a) (w 0x276c66e412d9302 0x21142f686151746 0x25e4136826b12fa 0x17b453f426b84ce)))) (q (q (q (w 0x2c440fa827112fa 0x5c133826b100a 0x25dc4aa825b04aa 0x7542c888d512f2) (w 0x16ac66f897c92f3 0x744154c8b8b52 0x20ae2cd859d0aee 0x322c4be89d91a4d)) (q (w 0x200432849d98b56 0x1a3c2bb84eb0ee6 0x1946370859b0d16 0x27644be82911815) (w 0x19423b9c5a90b56 0xbe2400c9cb160e 0x19424bcc1d512f2 0x1d2c3a289e51012))) (q (q (w 0x1ac4400873512f2 0xa940ea897f1302 0x2c4404488ae92f3 0x96c12a880504d6) (w 0xc3446a897712aa 0xfb44b149d99302 0x258e0c288ae87db 0x1f2c1f686f3100a)) (q (w 0x1bf42cd859d0aee 0x276439a8739160e 0x7542ae88d512aa 0x25e4178834d0552) (w 0x25d44bf87730696 0x165467e86ab0d5a 0x26044958d1f11f2 0x2cdc45742a99226))))) (q (q (q (q (w 0xd4412d801912f3 0x22ba4ecc8d512aa 0x25544158c8b81e6 0x23e448981d511aa) (w 0x3143794cdf9a3e 0x85c1a78cdf07da 0x1f343c0848313b2 0x15dc27582d50f96)) (q (w 0x1674345868f0ca2 0x27943ac88090b36 0x1d2c3a38745145a 0x1ac446a895505ea) (w 0x244c0ea86ad0dc2 0x25fc3b98d1f11f2 0x33f44c0892b0d56 0x31609682a90b2a))) (q (q (w 0x1bfc17d818306a1 0x15dc2cd87d70e9e 0x9541358d0b0f9a 0x25fc46a897704b6) (w 0x1c34081426b83aa 0x15dc41587cb0272 0x166c2ce8ced003a 0x287c583835105f6)) (q (w 0x9ac39987350eb2 0xc3c0ea88d512aa 0x1d3c55482fa803b 0x1f342bb859b0fae) (w 0x85c10a8d0b0dde 0x314182830d003a 0x25540ea87730552 0x23e448988d512ee)))) (q (q (q (w 0x260467e85951a3e 0x1aac4bf86ad12ea 0x1bba00ec92b025a 0x2a7a062c64b060a) (w 0x24ac09686ab003a 0x84c68685de803b 0x2ba41a982fb0306 0x19a44bf8abf0556)) (q (w 0x1c843c887590e9e 0x16440ea89fb16b2 0x8ac4be86e31226 0x19fc2ae892b1566) (w 0x165400e8d1f11f2 0x20c379412d99fa 0x34f4096426b8112 0x342a00ec92b003a))) (q (q (w 0xcf44008255046a 0x166c2bb87cd054a 0x952096cb0703aa 0xb5611a82a9842a) (w 0x23544bb87730259 0x4b64c086190d62 0xcf630c87730f69 0xd461ac818304b5)) (q (w 0xbd468587cd0679 0x1d3c58382d5025a 0x1b843908829148a 0x157446a89771302) (w 0x1654495866903aa 0x23e4489801d19fa 0x29141a8412d9a3e 0x85c55443518e42)))))) (q (q (q (q (q (w 0x351c18286ef06a2 0x1d3c16a8bbd05f6 0x26043708721148a 0xaac46a897712aa) (w 0x1f7c3a183ee87db 0x181c684845d08ca 0xc62241c6e30b3a 0x1c745d4875301d6)) (q (w 0x96400b84830b5e 0x3392075c2cf03aa 0xbec1a880eb04ce 0x2c1c3f482d5177a) (w 0x20a43808a450e9e 0x8ac4be86e30e42 0x25fc15583ed0cfe 0x25dc4aa81d5025a))) (q (q (w 0x23e4489892b11aa 0x15742ca86b11a3e 0x3ae00e8cfd075e 0x7407583ed153d) (w 0x244c68f88f90aba 0xb4c538412d9256 0x4e43e681030dee 0x1c3450086f30396)) (q (w 0x2e412b82351a2e 0x23544bb89550306 0x1c845228b590fea 0xaac1ac88291396) (w 0x8d45e841038dc2 0x4c4322848487db 0xe14315862f0266 0x1e043e6875f0396)))) (q (q (q (w 0xfb468b8d0b0e3a 0x25dc081834718b6 0x1fd41d786b111aa 0xd643908a4516b2) (w 0x40e4bf86e10556 0x18b43e686470ded 0x345c50080bd0396 0x1bcc4b18b590fea)) (q (w 0x8541a182531a2e 0x25fc1558103042e 0x4b40e981cf12f6 0x27ec5ac86fd0fea) (w 0x25dc4aa89810dc2 0x23e4489892b11aa 0x33f42ae85951a3e 0x34ea081c0eb003a))) (q (q (w 0x40a096c9130556 0x1f3432941318cd2 0x5c325809087db 0x342422e84670fbe) (w 0x7ec0fe82590c0e 0x85c1f687050dee 0xbd417d82cf06a2 0x23544bb895505aa)) (q (w 0x1d3c5228b590fea 0x1b8c38087e90e42 0x3b419883ba86a3 0x60c12b8267115e) (w 0x23544aa89788307 0x60c1a382cf07da 0xdac358891306b2 0x1c8452287f50cfe))))) (q (q (q (q (w 0xbda0c1cb59025a 0x1f3437a82cf017a 0xb4c315862d0396 0x60c10b82150e46) (w 0x25fc1a881d3039e 0x1fd43a7812d0262 0x25dc4aa8b590e42 0x1ac4489892b11aa)) (q (w 0x3ac33f801d0aba 0x25f43718d1f11f2 0x33f42ca81030456 0x1fa43b68cf481d7) (w 0xb5444687310a96 0xdac11a823906ee 0x202456b86508207 0xbd43a5874513ca))) (q (q (w 0x322c00b86f2825b 0x1d3c12d82fb100a 0x1f3419e87d7148a 0xc141868d0b036e) (w 0x7543b98103025a 0x244c46a897712aa 0x23e454f897f0d62 0x1b4c67e85951a3e)) (q (w 0x25d400e83450682 0x24ac07586ab0d5a 0x743348980803b 0x24ac07586ab12fe) (w 0x3ae2f68614803b 0x126a081c0ed115d 0x30c2096c63f01ae 0xb84365413188d2)))) (q (q (q (w 0xb561438d348307 0x60a19ecc6704bd 0x11ac30b418385ca 0x33ec39f43418b7e) (w 0x33f418d831f1a32 0xa5468c401d803a 0x33f400e83bf0786 0xd16351898c803b)) (q (w 0x1ea1a3c80f055d 0x1c3c0a2407b8446 0x27f412d41458dda 0x99c22980ae8447) (w 0xdde23a8bc686a3 0xfb61e383cb0995 0xd1e0d480bf068d 0x120e29886a50d81))) (q (q (w 0x2af21a2c6a50689 0x2e841b4448587d2 0x32ca24dc22506ca 0x9042de4595844a) (w 0x1cb410c45bd8492 0x191620880428b7f 0x1994421845d1099 0x264435489b48ca3)) (q (w 0x11ec04d4653868a 0x199613f82608137 0x215a382c7831149 0x1c3625f80ed01e2) (w 0x98a38ec22117b1 0x333a391c28503be 0x340ab4743801a 0x27bc3034157801e))))))) (q (q (q (q (q (q (w 0x1d7e0ea8a428e8f 0x2f8a3b6c6a90e41 0xa6469247739336 0x1e0e13a8bde8f03) (w 0x22fa3dac43d08dd 0x55c1b447df9882 0x310c5e441578e86 0x1a9c4c847f583aa)) (q (w 0x161c2c186889003 0x2016109825a8b07 0x1af436084311659 0x203e22980ac8d7b) (w 0x2aa415c06d02f1 0x327466348d58076 0x201c0ab48f9801a 0x2400780ee82af))) (q (q (w 0x244e16f880681df 0x258e002800702b9 0x25d64d886a71269 0x20aa4bcc6ab12dd) (w 0x3940ba482b874a 0x38c090497b8a8a 0x38c1d1817693b3 0x2006356880093df)) (q (w 0x335a4e0c3251381 0x280660289fd8bda 0x195239bc73704b5 0x492521c5f5074a) (w 0xae46894a9f81c6 0x2a9655282fa9553 0x494090840f0a15 0x8842f8824c9567)))) (q (q (q (w 0xaac412424d80da 0x2b5e35288be8be3 0x2ba65328a370c6d 0x1a3a596c1d5179d) (w 0x2e86372830b09c6 0x2ea625984bb0245 0xd8a5e7c3e90b3d 0x1a944c54bd1856e)) (q (w 0xe3c5f64be39362 0xc2c6444c318726 0x3c3e24b45968a 0x1eda620c00d0012) (w 0x1ede0068009001e 0x18ba621c19b1115 0x5d262dc2ab08f6 0x1bca123c3a9048e))) (q (q (w 0x221a09fc13f0282 0x1c5418c4141941e 0x131405e87088e2b 0x31e426447098992) (w 0x62c4434c67898e 0x2b9c0be851098f3 0x1aac4924c8b88f6 0x331e35389249967)) (q (w 0x1d0a667c14b119d 0x337e1058cd78476 0x2772672c39f1931 0xe6c64d4ced89c6) (w 0x6444194cf5873e 0x32e445c4d098316 0x34360c8883c9973 0x343e37186db1361))))) (q (q (q (q (w 0x2dc2689caf3117d 0x71414f4d198736 0x2e4c41a4d1b8382 0x23c4534b939a12) (w 0x2ecc49a4d1f9252 0x25b413b88429767 0x17c635585f09a43 0x288a693c6ab1175)) (q (w 0x16343a148019002 0x1ab44584a2398fe 0x163463a4d33914e 0x2efc35388ec9a6b) (w 0x1aac35389b49a77 0x24ec35189369a7b 0x1a944c44d3f9a7a 0x350e21181b89a83))) (q (q (w 0x24da6a2c38919f5 0x218a6a4c6a90d5a 0x26326a5c193031a 0x35266a4892d0d56) (w 0x21d261cc1931871 0x242a6a6c86b0d52 0x2fd26a7c9150d5a 0xa3c6654d518746)) (q (w 0x354e0c8818d1062 0x35560c6818b10a9 0x355442b819710f5 0x2a362f68a8c9aaf) (w 0x26923dbc9970f6d 0xaec5f64d5987d2 0x35763a18ce09ab7 0x25ca6afc84901dd)))) (q (q (q (w 0x13bc4db4d618a62 0xa6c3db4d6390f2 0xa546104d65851e 0x6440ce88569acf) (w 0x20d40c688309ad3 0xc7c50d4d6b9ad2 0x259404088469adb 0x35bc13b82589adf)) (q (w 0x12f26b7c98b108e 0xa3c1dd4d718a62 0x35d61cc87729ae7 0x31d2672c1c519c9) (w 0x339455f8d778bda 0x18f43c54ce58cf2 0x6a31ec5250a52 0x152c61a8363106e))) (q (q (w 0xe74695401b829e 0x34ae1ce8d72906f 0x26b23cec39d0f39 0x35ce4d789b11652) (w 0xeea6bcc6a31021 0x1c0454e4d7b8716 0x205e1cf8816953b 0x35f649486ad12c9)) (q (w 0x205a6bfc5ab1539 0x12b61cf85f5095a 0x1f4c57b831f18b1 0x27e46b38c58902f) (w 0x1c0435c8c4e9b03 0x11742d58811097a 0x22e46c088bd18fa 0x355c6b48835102e)))))) (q (q (q (q (q (w 0x229c45f86a70226 0x63462b818d115a 0x313e13681b6902f 0x205c0898b551aad) (w 0xe7c3de88b898fb 0x27745f685ab0c82 0xc0418d831f153a 0x19d445d86ab18fa)) (q (w 0x22f42778679116e 0x63445388170cde 0x44c5af8d568f7b 0x123c45d48178f7a) (w 0x22f41c484ef1652 0xc6c191831f17da 0x63445f88170602 0xe341df44ef8f7a))) (q (q (w 0xc8c18f8d5a98fb 0x1ef427788170636 0xe743db44ef831a 0xe646ab47bd96e6) (w 0x9044188b4f1996 0x3ba40bc3bf0786 0x644684884916e6 0xa7e122829e81df)) (q (w 0x2b9a424c79d0775 0x4bc4964d5b96da 0x288c63a4d69910a 0x288e1cc839d1936) (w 0x16ac23382770c0d 0x360e0c888309b03 0x1ad440e4d8589de 0x31d43b985e10d7e)))) (q (q (q (w 0xa5c5df88ed1346 0xefc1e1836b073a 0x2e4c69f824f16e6 0x84c03e82569b0f) (w 0x29141e1826717ee 0x28bc69f8d870e42 0x361e3378d850cea 0x205a3a3c5ab0e8d)) (q (w 0x2f5c4704817813e 0x291412b808f1a3e 0x99c5fb87210426 0xefc1e1836b1446) (w 0x34fc40b8b6f0fa6 0x93c6c38675145e 0x317c1e1481789de 0x315c4084a2396e6))) (q (q (w 0x22f45578a231172 0x1a9c27788570cde 0x22dc33a88bb117e 0x288e40b88a70cf2) (w 0x14fc1bd8ca114a9 0x1ad440e8a2310f6 0x229c45f86751176 0x20846c24817902e)) (q (w 0xc7c18d8ccb10ae 0x288e40b84ef0642 0xdec5b0867510e9 0x21dc51188550a7e) (w 0xc84191886110f2 0x339240bc4ef102e 0x205c115824f0cea 0x288e5aa881690ab))))) (q (q (q (q (w 0xc7c66588211b05 0x2e0442b8a230636 0x288e40b84ef0742 0x28be27788571aaa) (w 0xe6c52ac2951881 0x339669c892a97af 0xf0c449839f17ad 0x205c0c58d09077e)) (q (w 0x288e51783211446 0xf0c1cf839b1951 0x360445e4bd7877e 0x22e435a866f0fd2) (w 0x19d442a88b71176 0x229c5eb88350cf2 0x205c51783211446 0x21dc1c589f8902f))) (q (q (w 0x2d7c44d48559aaa 0x62c42a83210cde 0x279a42ac81709de 0x123c43a86a30c86) (w 0x279e5af8816891f 0xc6c18f848f1995 0x21c42d589e70602 0xe2c57b88730cf2)) (q (w 0x21e40c88d551062 0x123e42a881709de 0x310242ac6a311d9 0x1a8c4c149e79126) (w 0x10743c583c493f3 0x2d7c5c94a2387b6 0x205c2478a2f8642 0xe1c1c48a549883)))) (q (q (q (w 0x2d7c44983bf0786 0xc840c58c4114ab 0x25f2247c817091e 0x31f440b497d89c6) (w 0xaec6654c41891e 0xc6c1908323063e 0x205c277848f1882 0x13bc51788568577)) (q (w 0x32aa191c2bb102e 0xaec42b83230642 0x225a15dc4ef102e 0x2042191c83308ce) (w 0xe744e344678c86 0x13be1258c92891f 0x17ea222c24b0889 0xbb438645fb834a))) (q (q (w 0x205e14a8d648e1b 0x2f22419c995190d 0x71425649958aca 0x271e2b28c76895b) (w 0x2b022c9c6d90b25 0x1b7c23946d98db6 0x936149824c88e7 0x3602517cd531a95)) (q (w 0x1a9c4844ac18dbe 0x29fe6028a7e9213 0x7c25e4c1c51931 0x16143f141f181aa) (w 0x2ed63548bb48fc7 0x2e422c2c5851649 0x1aa462d4b258352 0x2c460d48b109723)))))))) (q (q (q (q (q (q (q (w 0x332200dc3970035 0x157c64545618ac2 0x1a0637086809883 0x200a2afc55f18cd) (w 0x159457448038b06 0x120e36d848295d3 0x3102126c3930499 0x15045114c418d52)) (q (w 0x15962b286369447 0x17641b0858d100d 0x8fc3a14637950a 0x2a164038d5c847f) (w 0x2de262dc31b186d 0x31a445b4c67829e 0x31f664a893298ef 0x321e42786ab1079))) (q (q (w 0x21d4645c6ab10c1 0x1cfc27489dc9927 0x34fc66589a31912 0x2c166ad8b04992b) (w 0x326654e8b2918e1 0xc7e180831f1929 0x32a61c483871911 0xeea5a4c38b1691)) (q (w 0xfb44aa4cab8732 0x33261248c7e87db 0x18da684c2830ad1 0x138c4954637844a) (w 0x2a7464c8c809257 0xe241128c7e9903 0xa0c55f86369933 0x34e655f8c9904fa)))) (q (q (q (w 0x2afc69c8c990781 0x2e262718b889933 0xaec33c8c990ad1 0xc0418d8c949933) (w 0x2e4a18dc27d0506 0x2afc2ec4c958512 0x8f4515823d0492 0x325451d83c10756)) (q (w 0x268c40888329457 0xefc1cc87b71912 0x28ac69f8c4d0636 0xc6e33c827d0506) (w 0x268c41984e31021 0x34745b987bd1912 0x9f433c831b1702 0xc6e5158d3f0506))) (q (q (w 0xf0c1ce8321063d 0x28ac18d8a3b0782 0xc6e15d85691932 0xee218fcc811ae5) (w 0x35b400a828b1476 0x92411e833c8643 0x71c14883c1002a 0xc6e15d831b0642)) (q (w 0x292219ec4e31305 0x19d418d43b9873a 0x1ef635189b08637 0x26cc419c6a3136d) (w 0xc6e33d831a9307 0xff24d9c52b16c1 0xaec00a43fd944e 0x18dc1418c908577))))) (q (q (q (q (w 0xaec55f838d095a 0x262231bc6750636 0xd4a515c9330d5a 0x3222524c36b0426) (w 0x26525c0c73f09c6 0x349c4534c8188ba 0x2efc35587729923 0x269c35589329933)) (q (w 0x26b43558934934f 0x25f64be89ae9a3b 0xf0a495c92b1271 0xe8464a49af8506) (w 0x35fc18083bf0786 0x1e1c31b8c891932 0xaec5258c530f6e 0x2e0433a831b18b6))) (q (q (w 0x314c18d8a4b18b6 0x336445846378576 0x19ec31b4c538d3e 0x93c5e583208c6f) (w 0xaee18d86370576 0xaea18dc39f19f5 0xa541dd42bb8cf2 0x11de0a684768643)) (q (w 0x22a231bc1af18fd 0x25325e5cd4b1872 0x20fa233c95108ce 0x1e0c12d419d833a) (w 0x119c4a5478384aa 0x67c43044679292 0x2ff449f4c7f924a 0x25343518466992b)))) (q (q (q (w 0x64c45c446792a2 0x22fc6508d789a4f 0x119c0c988b71176 0xaec2338d270576) (w 0x2fe40c98c5688cf 0x119e33a84670576 0x138c62bc67b19f9 0x4342648cfc9943)) (q (w 0x1d1c45b4d3981d2 0xd941ca88f89aa7 0x357622e893e9ab7 0xe5c03d8aa9119d) (w 0x1e863d085da9553 0x23e66ad821f11f1 0xd8c15c81610361 0x221c6b2c3971ab7))) (q (q (w 0x333a6b9c8a90316 0x22a40c58887028e 0x119c15d8d73199f 0x22bc58288b09ae7) (w 0xae40d74b059176 0x21ea6bcc36506c6 0x64c0cd84671aca 0x52c43d4d659ae6)) (q (w 0x21ec0a387649b03 0x66c0c98d651b02 0x349c4a54d659ae6 0x25e64bc89289ae7) (w 0x1174227867b17f9 0x27ec3c88bdf127e 0x5449289430d5a 0x22b422e8d529b03)))))) (q (q (q (q (q (w 0x9d40c98d331aa7 0x218a6c0c0151b02 0x152c179419d833a 0x22a40c5888705e7) (w 0xbcc43d4d839b02 0x36046c1819b0326 0xbce6b284670576 0x142c4158d5102ed)) (q (w 0x35464a3803b007a 0x3c03683a502e5 0x3544090831d064a 0x4140c5888701be) (w 0x233c5e5872f1152 0xbcc23382bb128e 0x360606f81209aa3 0x32626c1c6751a91))) (q (q (w 0x6e40dd81bd0cea 0x36161d1800e8373 0x361e285882b02ee 0x362606f803b007a) (w 0x22d443d81051b02 0xc043b28bcb0e5e 0x1d1c2b885ab153a 0x32442a587be9b17)) (q (w 0x362c45b4d8d9a66 0x64c3b2887b1b1a 0xbcc6a882750336 0x359400a84670576) (w 0x1aac33a894c85e7 0xf428586d09aa3 0x2c4056829d0482 0x1d1c23984530bc2)))) (q (q (q (w 0x31b214ec7010fd2 0x190414e827104da 0xbb454e881105a2 0x16ac4668945128e) (w 0x1fa4560883f0226 0x2fe44a480150e02 0x250c356818b110e 0x22a40c58887029a)) (q (w 0x249402a805b1796 0x360401d81f0853b 0x7c60678bcb02b2 0x52463ccc791151) (w 0x2b040f8883e9b17 0x1c0454e87e90602 0x2fe46c589430d5a 0x24942d5829d119e))) (q (q (w 0x354a0f8c0151292 0x7c40c9801504ea 0xbcc15d84671aca 0x34cc0a6887a853b) (w 0x1d940a4887a907f 0x64c14e883f1a66 0xaec17981f10336 0x25b20f8cd6508ce)) (q (w 0x7c46b9429d811e 0x77c65b41f18576 0x2b0601d800c85e7 0x324265bcd511249) (w 0x89c6834d518cea 0x89415c83689a0f 0x6c40d783689aa7 0x1ab44a141b98372))))) (q (q (q (q (w 0x1aac4944d65924a 0x66c0c9887a9b17 0x1d9263ccc791b1f 0x2aa403d8d918326) (w 0x31e2554cc79072e 0xb1416d82dd1a22 0x2c140c98a729a23 0x22b2539c4e3098e)) (q (w 0xfa4582c93f0326 0x167617f81cd0b3a 0x11d46c9c54b0a45 0x167407484c714e6) (w 0x138c63c872f1a22 0x14ec2b94d1199fa 0xf9c253880308c6 0x16ac0748d39098e))) (q (q (w 0x14ee30c84e30b06 0x27ec5b686751a21 0xc042d58829160e 0x19ec67e84e31afe) (w 0x64c45b4d119552 0x34466888d399292 0x34446cacd91119d 0x365e1cb8d789a23)) (q (w 0xec01e8a871b0d 0x35fc1808d81024a 0x19ec06f8cfd09c6 0x2f2c0828c790e5e) (w 0xaec6888d390576 0x31e2688c1f108ce 0x14ec5394d878296 0x1ee45e586b101d2)))) (q (q (q (w 0x2db438088090fd2 0x20a458389bf13f6 0x33f427188110b56 0xb74559817a8a77) (w 0x167416281c905b6 0x33f463c8bcb0016 0x35fc180853b0cea 0x2c1c2d58cfd09c6)) (q (w 0x53469c867b1052 0xb1602a8d8718f2 0x14ee0928ab10241 0x31e466781471b21) (w 0x1b342fa8d848b3b 0x2a1c27d850b1636 0x3604092803b007a 0x204418086410cf6))) (q (q (w 0x31e43978bcb1afe 0x33c0648ca11a72 0xaec68882c51b2a 0x64c6a840c988ce) (w 0xb160058aa9196e 0x365c6c68193196d 0x6e663c82c50372 0x20fc162c1931ac9)) (q (w 0x1c060af8d87029a 0x16746ca81491b05 0x32463c81b90e02 0x3260f884670576) (w 0x6e649a86ad1315 0x32615d80c91ae5 0x253c0f8c1931179 0x32615d80c908cf))))))) (q (q (q (q (q (q (w 0x32ba380c4011159 0x6c41b4483f8126 0x2f220d8cd53044a 0x26fe6bb8ac9047a) (w 0x97a539c4370849 0x35da0efc28703be 0x1f02554cac9047a 0x29da558c0650016)) (q (w 0x2ace34486bf0b52 0x2ac66bc8ab106c9 0x2d7258dc6c71a5d 0x1a9c63e42df85be) (w 0x100449f4b5d98ca 0x25ca5e4c949129a 0x347c0478c7d8d4e 0x67c4184cb7988e))) (q (q (w 0x2f244a14ccf8342 0x1c0445d4bc98326 0x138c5e488b1116e 0x1c0633d82bb19fa) (w 0x167663c814b0b39 0x1c02162c2c51a65 0x26cc50747018cea 0x12745588c3506d6)) (q (w 0x25ec4a6867b0676 0x2d8445f49b380d2 0x30d41b583970a56 0x19ec45d849d1562) (w 0x1a44bd89b30326 0x31e45e5872f1b2a 0x34141ba8b609367 0x1a240fe85b1062e)))) (q (q (q (w 0x1ad440486431652 0x2ac66c98950862f 0x1bac37a8751062e 0x3254264856701f6) (w 0x11467e849d09c6 0x28cc4668945127a 0x24944a686ab1052 0x44c17688a90cf6)) (q (w 0x2f2c034897b1a72 0x1cbc6ca89b318f2 0x1a3218bc2bb0e02 0x9642cf83b50c3e) (w 0x1314384801703ae 0x1142718c690992 0x315c0c9889f1156 0x20245198b07148a))) (q (q (w 0x324435a88290e42 0xc5c0c988bb114e 0x44c1768d951366 0x1c0400a8d391796) (w 0x2a244e040158576 0x2fd41f0829903af 0xf8218bc105128e 0x22d46188c2b03ae)) (q (w 0xe3c24883170326 0x35e406d824d1446 0x1cbc15c867b1b2e 0x37c082800b157e) (w 0x26fa0ebcc791796 0x294559424d957e 0x5dc0ba836b014e 0xc046c0803d0efa))))) (q (q (q (q (w 0x9344a886431652 0x1aac35a8809103a 0x251c492894d17f2 0x2f2c06f81050e5e) (w 0x1c0400a81d718f2 0x31d2126c2bb0192 0x14f42f087e3045a 0x16c45b086bf0a72)) (q (w 0x2abc45f868906e6 0x207440488ab0bfa 0x315c27188a70d6a 0x64c45d8c91137e) (w 0x2afc00a81d7049a 0xaec3808d390192 0x75e64a84c4802b 0x365200ac6750029))) (q (q (w 0x54126c14d0292 0x5615d870118f2 0xae645a8193128d 0x25ec058803d19b9) (w 0x20fc034809300ae 0xae40d88317851a 0xaec5e5872f18f2 0x159e06480150e02)) (q (w 0x360401d8c29100d 0xacc5588b290602 0xace06f810501b6 0x11d424b81d719f9) (w 0x1aac4148a330566 0x2fe44a682bb124a 0x340a0ebcabf0576 0x11e45b086bf0466)))) (q (q (q (w 0x18b41b9877b0622 0x2abc45f8ced0d12 0x2074404889f1156 0x315c41487f70d6a) (w 0x41406d82a31b26 0x229c45d8c9101be 0xc5c6ca81d70326 0x2f2c3978c790572)) (q (w 0x34e42b380c9002a 0x1312159c2bb0e02 0x11d424b8cfd18d2 0x32444148a330566) (w 0xc5c6ca81d70326 0x1cbc63c8d390572 0x159c06480151796 0xaec65082bb0e02))) (q (q (w 0x126415e80da83af 0x365408280df03ae 0x2f2c00a80c9062e 0x1c0415c8c790e5e) (w 0x1c0463c824d0576 0x71c69a40158576 0x54c3e041d78b12 0x135429442b38016)) (q (w 0x162c2c6860e857b 0x101620283f689ab 0x40a2b3c49715c1 0xa443a141038e1a) (w 0x187e27488668b63 0x6ee0d981bb0c6d 0x163c2c583350d41 0x2c4219ac1c90386)))))) (q (q (q (q (q (w 0x1762316c217042a 0x22121afc6cf06be 0x26c20cac861032a 0x144231bc6df0dae) (w 0x250a380c55d027a 0x68442147098326 0x1c2445841a1927e 0x1c361cc8b968e13)) (q (w 0x15461ea83d70aa1 0x1cda3a8c2971841 0xbe239bc55d03aa 0x26ba3e0c30d03a2) (w 0xa3413147e3865a 0x37c08381229087 0x22b422e88b8935f 0x1c0635687009363))) (q (q (w 0x36524d9c275076d 0x1b944a54a898126 0x333c0ce4ab18dc6 0x2ace3708970833b) (w 0xa445b0c6e11911 0x1b844c74bc9852e 0x315e67c8d6a97f3 0x1a7e356869f06a9)) (q (w 0x20ea621cc43127d 0x2c02634c84b03aa 0x32860a58147035e 0x333e1498299177d) (w 0x33764928193114d 0x6ca676c6db12e5 0x35ea681c14b028e 0x99c6744d11865a)))) (q (q (q (w 0x26940ea891c99d3 0x34d608b81729a5f 0x2caa3f0c76f0fc1 0xa5c2d84b2b8aba) (w 0x35462e3860e8b63 0x240257ecafd12e1 0x13123abc3550eae 0x15740c244c58aba)) (q (w 0x144e2ae8512830b 0x143a288c55d0a21 0x15742b9450f8aba 0x13262ae84c88ae7) (w 0x131a265c55d0995 0x157428a44c78aba 0x11362ae844c8a2b 0x1142227c55d089d))) (q (q (w 0x157459444518aba 0x1dae2ae876a9653 0x1fba40fc55d103d 0x15744ee47ef8aba) (w 0x1c862ae872093bb 0x2d62414c55d1051 0x15744fd4b598aba 0x1b562ae86d493f7)) (q (w 0xd62520c55d1481 0x15740fc43598aba 0x1ad62ae86b483f3 0x10b23bdc55d0ef5) (w 0x157447f442d8aba 0x22062ae888091ff 0x2872408c55d1021 0x15745b14a1d8aba))))) (q (q (q (q (w 0x20962ae882496c7 0x1a02622c55d1889 0x15745dd46818aba 0x1db62ae876c9777) (w 0x1fd23afc55d0ebd 0x157447047f58aba 0x17c62ae85f091c3 0x35fa18fc55d063d)) (q (w 0x157454e4d538aba 0xfb62ae83ec953b 0x5215dc55d0575 0x157406440158aba) (w 0x15762ae87468193 0x22923a3cb6d0991 0x2a92076c0ed0206 0x28d4265410383aa))) (q (q (w 0xa601481f2946b 0x35e6197832917d5 0x81612f820504c1 0x25ba610c2671841) (w 0x23c2274d7f811e 0x3616285817a9b07 0x22ea658c14f1961 0x3045534d878326)) (q (w 0xc943bc40c1894a 0xeda0f3c1e70b82 0x1bcc0db830306da 0x73c0e98215042e) (w 0x1da4522825904ae 0x27ec50c85728ef3 0x1dca6c6c6e109c6 0xe741cc816715de)))) (q (q (q (w 0x1bf46bf818495df 0x4ac45d80e913f6 0x4641e14d7f8dc6 0x213c4a68be10156) (w 0x34ac14a877297c3 0x45408b80e30156 0xa6c6bf89ac9b23 0x4644244d7f929a)) (q (w 0x24146bf80ab0076 0x52c0a68d4917c2 0x25344cd806900b6 0x1dca424c84f10ea) (w 0xa540948be1864e 0x2ac0bd8823051e 0x35fe4cd8d91015a 0x5726b8cd7112dd))) (q (q (w 0x198a6cbc4ff14aa 0xb1c17584b516aa 0x4a46cb898d029e 0xa543b983271472) (w 0x58c037806d15de 0xcb45f041639132 0x1b40b183bb058f 0x4240108aef1afe)) (q (w 0x33c4248799004e 0x22644278875129a 0x12d61198b1082c7 0xd5c28986c30096) (w 0x1ea4528818506aa 0x1ee43dd87170dfe 0x4f429885730f86 0x13ec2558523131a))))))))) (q (q (q (q (q (q (q (q (w 0x4a426d87e70812 0x42c48f80b308a6 0x266c00981090042 0x1b6c074895d1332) (w 0x12c00c84b48043 0xd541ab85130d86 0x1bfc3d48a51030a 0x1f0c3dc87bb0e2e)) (q (w 0x4f42988573149e 0x247c291897f131a 0x34c083845309b6 0x1e640598129020a) (w 0x7d436d80210076 0x5c43b989b51a7e 0xdac1cc816b0742 0x26646bd83bb126e))) (q (q (w 0x1bc03480e912ba 0x25ba00cc06d058e 0x33cc52a8d490ee2 0x23c02840219132) (w 0x842a589b512de 0x136c25989d112fe 0x38c1cc8af102ee 0x29448289ad0ee6)) (q (w 0x99c144829b052a 0x1b403782c70032 0x6644c88bb1336 0xe643b9829511a9) (w 0x646c88173073a 0x208c09440199132 0x2a442ed402182ea 0x1e64098805d00be)))) (q (q (q (w 0x2d401080c701ca 0x27ea010c0271336 0x4f402ec1850dfa 0x1e640698523131a) (w 0x1b6c010805302e2 0x34f43b989b50076 0xeec49b83990742 0x9c03b80e91af6)) (q (w 0x38c5974021858e 0x8405082950ee6 0xe7469a8d2a8043 0x58c00c802100da) (w 0x62c43a884f1132 0x253445d818d0322 0x35c44c640199b0e 0x26d469f8495135a))) (q (q (w 0x136c20489eb0262 0xeec09380b50742 0x1dcc14a8d110076 0xb1c4cd80e501c6) (w 0xec6ba40219042 0xb1c010812102e6 0xc843b940219042 0xb1c071816b018f)) (q (w 0x294655877281a7 0x8406981210076 0x213c44c8821058e 0x253445d81910316) (w 0x1dca010c0191b0e 0xb1c090803b16e6 0x59407180c681a7 0x2d2063c2c701a6))))) (q (q (q (q (w 0x31a069c1231046 0x62c42788991042 0x646c3894d0322 0x22ea00cc8bb0042) (w 0x6600c8875031a 0x5ea010c1690159 0x4ec1a340c78152 0xb1e5288b5882c7)) (q (w 0x270a190c67707ed 0x8d437b449584ee 0x198e5738942896b 0x253a3b8c02713e9) (w 0x27b42264773802a 0x1aa423d8b2a8f33 0x1eee51a81848f53 0x1f0e23584691181))) (q (q (w 0x4be09e812f0281 0x320a0a0cc251179 0x2d6a424c00d0012 0x2fd2427c849043a) (w 0x70c0e386e58dca 0x300446148998392 0x33c419586a09177 0x2c7c34b8a0a91ab)) (q (w 0x1b2234bcab114d2 0x2264411860d0d26 0x1a5c5348ab1163e 0x1a4e14986e48c1b) (w 0x2ac458f84691441 0x302a482c8990d2e 0x11bc21f86c90d3a 0x29a458f860d120a)))) (q (q (q (w 0x102444c88231562 0x8cc1ab446f8d2e 0xaac17d42398472 0x1a5e4fa85688c1b) (w 0x34b22fcc5f911d1 0x84409481270056 0xa64199803b0cda 0x30f234ec5c70cde)) (q (w 0x2f2a372c6e519e2 0x11bc3978c790d3a 0x185a474ca691562 0x171423588d50d26) (w 0x2ac42378b1f0a16 0x1cbc44c88e914d2 0x1b92237cbcb18f2 0x2c7c63c846f0bf2))) (q (q (w 0x1b32237c8e91562 0x11ec26545c5949a 0x1b962f685528d27 0x10d62eb843513c1) (w 0x2266539854b1885 0x17b42eb8065159e 0x4c40d048d59592 0x1b3c11e8cd11aa2)) (q (w 0x235432f865d1132 0x25a456485d700ca 0x26aa032ca130bda 0x2a2c36a41a19a82) (w 0x199610e86649133 0x2d6246acb6d0995 0x23c0c248e99772 0x61422484ca920b)))))) (q (q (q (q (q (w 0xadc65244498a2a 0x30741e149378b2a 0x2576112828b17de 0x25be04a80310165) (w 0x2234196819710d1 0x22bc0c5888c92ff 0x2f4c434401d803a 0x741c383bf064e)) (q (w 0xf0c1c5897e90d3 0x21a439f82950782 0x7667e801d1a8a 0x7600e8d151089) (w 0x211601b81091429 0x48a434c32d16bd 0x1dc407497f804e 0x1bc23480b4901f))) (q (q (w 0x263606f817488d3 0xd924cdc02b0b29 0x9f45f749ad8716 0x97a4dac21b0712) (w 0x22ea014c2610052 0x195611d82450caa 0x2b224e1ca130bb1 0x1e444fd49ed844a)) (q (w 0x28d618789dc942b 0x28e60758ce91591 0x329a534c23d17b1 0x10542264a73883a) (w 0xbdc3428bb49523 0x1ec43a780fd178e 0x11ec3d687f71466 0xb1e16386c28d0b)))) (q (q (q (w 0xf041df820719ad 0xfa43a389fa8f5b 0xf40528d848e8f 0xdcc35382c68f63) (w 0x1a8c3218b62858f 0x2bbe54182ba9563 0x226a58fc46f16b1 0x1c82597c94f0312)) (q (w 0x84c3bd465b8cb6 0xd66155835896b7 0x169a5dac27504a9 0xa1c5c543f587ea) (w 0x338c2e98ce09773 0x1222318c6310c72 0x128e26484cb0946 0x1d25e9c41d11f5))) (q (q (w 0x2cc05a8bd980a6 0x1e663cc860497c3 0x24d45bd8ccf01d5 0x114c6a4854b08ba) (w 0x2fbc22f8c8697df 0x209c2be83c497df 0x24a260ec3db083a 0x64c5074bef97de)) (q (w 0x310e64886b1184b 0x320e075820b1415 0x310a643c1931921 0x2492621c0190d56) (w 0x15a2652c1930782 0x1dc0478cab84ca 0x329413381ff0f32 0x24d464884150baa))))) (q (q (q (q (w 0x17842f68ad91932 0x1b3436784af0cc2 0xf845f789291886 0x152c36988f1183a) (w 0x6435589311a92 0x152c62186ce8cc3 0x2dcc49247999a92 0x199c00c86ab190e)) (q (w 0x3242330c66107ae 0x19845f7cc93031a 0xefc0c989248cc3 0x32645f783331922) (w 0x23c436286610cbe 0x1aac3cc8d490a96 0x33dc6a4465f8032 0x1aac3588c250cbe))) (q (q (w 0x287232fcc910032 0x7fc4fa46618426 0xefa362c22504c2 0xb643d6479994a6) (w 0xbf445d4bef877e 0xbf63298d49071a 0x484092840f1611 0x2c260a38172881f)) (q (w 0xd14529818d1a99 0xefc6a48221185e 0xbf43298d49071a 0x194c6a4838d077e) (w 0x64354870885fb 0x23c22842fd85fa 0x14942aa8528868b 0x194e14088068aab)))) (q (q (q (w 0x1aa615881df04be 0x21c23fdc7fb098d 0x21d2438c8b7031a 0x1a4a43ac8790d46) (w 0x198c4a0469387d2 0x294e13a88a88cc7 0x176a612c46f13f5 0x2ac3974c2f8842)) (q (w 0x321e11285d89887 0x329649986a71355 0x2ace559822b19d9 0x1322667c6db117d) (w 0x33a62728ce381e2 0x2142678cc490575 0x316c5b04cf38dc2 0x316e1158d6d14de))) (q (q (w 0x27525f9c1c517e5 0x19742e24cf789c6 0xa3430b45c587ae 0x27542d5861a99fb) (w 0x8fe2c6823e93ab 0x1142688cd9318f1 0xcb41dd4b3b9676 0xe5c3d94d15852a)) (q (w 0x34b60898bca8f67 0x2b2a559cab308dd 0xa640f34d358a8e 0x316e62d846e83cf) (w 0x522e2c3df0b89 0xe2c3cc40158dc2 0x135626a8b0c8f33 0x288a2a9ca590aa5))))))) (q (q (q (q (q (q (w 0x1aac3ab4a23904e 0x1dce23787728eaf 0x1952032c22b00c9 0x1b7c2ae46558482) (w 0x3061e580c08abb 0xc7a236c3d708d9 0x19fc00a431f8c6e 0x18de35186e8802b)) (q (w 0x2ac2374c6df1aa5 0x1b7416346d78dae 0x11b61ed846c858f 0xc7a18bc14d062d) (w 0xc9c004431f8cfe 0x23c2b446dd865a 0x2bfc318812c9563 0x326a096c38d06c6))) (q (q (w 0x22921cac3950722 0x1874226463195a2 0x2b465b987ac8c3b 0x9ee38d873d04f5) (w 0x2bbc15d8c5b19e1 0xb9e1cd82e68577 0x22e445b8c7714e9 0x2a1238dc8af117a)) (q (w 0xeaa39ec38d14b2 0x19bc15d4a85951e 0x2bbe04788be8577 0x1be61f486f91329) (w 0x201a586cac70d89 0x2c3460c4c5b85be 0x34e43f18870961b 0x34f65fb826099e3)))) (q (q (q (w 0x10d430a8cdf0c1d 0x248a66fc4390bde 0x83419b4d418d4a 0x56402a817a9a93) (w 0x91c0bb415982ba 0x353610e8028848f 0x25a6a8c05b02b9 0xd1a6a9c0070016)) (q (w 0x5e463c43478596 0x27744e4868a9adb 0x22f24e4c8291396 0x328c45e4d718c62) (w 0x337c5904d75916e 0x36160838d809aff 0x22e26c3c9d1135d 0x41c06d429d853a))) (q (q (w 0x22141c0893a81b7 0x350454b437186e2 0x22c21c0c1a103aa 0x196461e4ad795ae) (w 0x5660ac8176987b 0x194a6a0cd6112c9 0xfa42624653850e 0x14945e285289ac3)) (q (w 0x35ac5b98b92978b 0x175c11f85de9b23 0xbec46e84ca847f 0x78c143821091bb) (w 0x35666ac896c9b2f 0x246e48d80fd116d 0x1f9c26480f11925 0xcbc1d34d9989b6))))) (q (q (q (q (w 0x247a6cdc2e11932 0x347248fc90b0d56 0x28843d1878f137a 0x284c5118d3f1b32) (w 0x25e41f48415123e 0x19bc336801d05fa 0x32626cec66b134e 0x367e0e481c3038e)) (q (w 0x2a2c3028c2118fd 0x1f9c6cc87a308ba 0xbf451186d3126a 0x175c2f685e1123e) (w 0x34fc5098d9f1b3a 0x19bc336801d07d2 0x62610c66b134e 0x30866108c7f8d56))) (q (q (w 0x324c0cf8c371249 0xbf4511869b0fce 0x308411f866d1a7e 0x367c6ce8a1312f2) (w 0x197c69f419f98fe 0x34fc2a38c1c8cbf 0x3464492469b85fa 0x22140cb819b1926)) (q (w 0x197c69f80190d56 0xe9c10583c2832f 0x17142fa8d9b1932 0x34fc17e83e11182) (w 0x65c32f869b1b3e 0x1a4450485d88b8b 0x172c55f8c990bea 0x65c69f85c50b86)))) (q (q (q (w 0x1b4c0788c1e8b87 0x1e4c52287828b8b 0x75411f84150d66 0x269c48f8ce5077a) (w 0x19bc509866d0d2a 0x84c68e89790cd6 0x15a45048d9f19ae 0x65c64c823d043a)) (q (w 0x1054359421d9a7e 0x1aac4a645cb92f2 0x8744e14695924a 0x65c69f8c990bea) (w 0x643558194843b 0xccc19786950cbe 0x1040734195843a 0xfa42e28c930beb))) (q (q (w 0x197c295897908ba 0xf8432f85f48b8b 0x65c10e8d9f0d36 0x170c0ca86a10cba) (w 0x324a2facd3f033e 0xfa451985f519d2 0xf142e589790f1a 0x269c67283e10b8a)) (q (w 0x1a84335866d0cba 0x874337891f032a 0x34fc17e8d1d0b86 0x65c34d819f1b3e) (w 0x8ec1438d76832b 0x2e8c50989c319ae 0x65c0ca85ed1182 0xbf469f8d9f0d36)))))) (q (q (q (q (q (w 0x21e43538860832b 0x2684353892e832f 0x8766ae894a833f 0x214a2e1cc7d1251) (w 0x336a2e2c83d0d4e 0x19a40ca45cb905e 0x25b43fa89a4832b 0x2f1c606891a8beb)) (q (w 0x131463b84c7098a 0x24e4356898e8cbb 0xa145f64793832a 0x300c090482f84fe) (w 0xd6e06880cb06b6 0x241a460ccad1a29 0x2545a8859d06b6 0x20bc460803b159a))) (q (q (w 0x355a1adc82f191a 0x1d1a2cecbcb0716 0x246e45780ed09d2 0xc2417a874f0e41) (w 0x165445282fd039a 0x22a415182b1056e 0x51c1b0876508de 0x584144882f029e)) (q (w 0x93c4ff8c8d16ae 0x355c2ce88570676 0xe1c1c48bec8563 0xc2614488c10782) (w 0xd6e15881c106b5 0xc26158830918f1 0xd843b2893717ed 0x5845c6828d105e)))) (q (q (q (w 0xcec12789ff191a 0x230606f8b088b3b 0xd6c1848c310b39 0x1d944cd81208b3b) (w 0x93c4ff8b8d1802 0x1ec45a87b10676 0x30c464680e31862 0x25401885dc8f63)) (q (w 0x20bc5f68ccd0eca 0x30c42ce807b0f62 0x1ee158835b0612 0x2a8a158c91b10ad) (w 0x185c30a85a90bc2 0x20413b87f48613 0x2524576894e84ef 0x1b2a1adc46f1296))) (q (q (w 0x11422cec6730cce 0x48a2eec6d50f1e 0x35a2171c12705c6 0x2f6405947b199b2) (w 0xa5401f8be08feb 0xaec1d08b14807f 0x246e1438d24905f 0x23a248fc2750c09)) (q (w 0x24de23d87a916fe 0x25e645e84e910ad 0x11ec573879f11fd 0xd9415b87ac8f3f) (w 0xca460848ff86c6 0x9bc15486ee9337 0x1cda137c303060e 0x33aa154c217010e))))) (q (q (q (q (w 0x7dc2cd49a181ee 0x150466f49a783fa 0x2826505894a93ff 0x177a551cd2d10c5) (w 0x1e442284aed8afa 0x2d46334894e9613 0x17762378bfd0bb9 0x4ec59e813d0b7d)) (q (w 0x1cdc3af805d045e 0xa8c64a88dc8b7f 0x4ac286812f06ce 0x19d448680fd0d4a) (w 0x410c412f9282 0x8bc37786f10e56 0xbe412c82cb03f6 0x1c4c50f8a2d05f6))) (q (q (w 0x84c09781850e22 0x23344a2861900ee 0x250445480fd0d5a 0x252433a890d03aa) (w 0xb2c0b140018ce2 0x287c37e82f9030a 0x96c08187350e72 0x243407e800103aa)) (q (w 0x1dc6b286ad0cea 0x22a4009893d0c32 0x19c44a489411286 0x4be33a890c8003) (w 0x11bc466893d0b7e 0x4be07e812e82c7 0x1dc2b4800102c6 0x25044a188a90026)))) (q (q (q (w 0x2f32000c6711292 0x19cc4548001012a 0x58e1338bda8003 0x612286c6731281) (w 0x1e8c38b878f1676 0x138c09784c90f4e 0x325449f894116a2 0x19c400086731152)) (q (w 0x13c1a3412f80ee 0x11d40c28cdb11ba 0x243429480fd03aa 0x10544928675029e) (w 0x1e3c4fd84510d4e 0x1e8c5b687170e9e 0x11bc30c80770f4e 0x19cc4a08013127a))) (q (q (w 0x265418085ca868f 0x132426d8571024e 0x19d448680fd03aa 0x4bc2a58951068e) (w 0x25449f8c950ad2 0x25043978c791796 0x252445480010ce6 0x1dc013801f0ce2)) (q (w 0x16c0a488ce8003 0xd1e5018906825f 0x1dc2ee809d198e 0x364c4a8893f0002) (w 0x4bc294841500be 0x58c12c45298002 0x15a44ca81d508a6 0x24c01e8a450f1e)))))))) (q (q (q (q (q (q (q (w 0x1cbc5e587a70f46 0x14c03b80fd0996 0x26542b88d6080a7 0x6544fd879116da) (w 0x14c4868773169a 0x11bc03b893f192a 0x164425f88a90002 0x1264467805f11f6)) (q (w 0x251c097852908ea 0x31e42c884bf0002 0x433889488003 0x16ac50440018a1a) (w 0x2e1c59040538b52 0x339c2ee405f8bda 0x279449f867317fe 0x84c0ea85910daa))) (q (q (w 0x1772097c46f0e6e 0x164455f84bf139a 0x164455f89cc82c7 0x11bc39b8213025e) (w 0x16a42d58b028a1b 0x190c2b586888a53 0x87456489510dae 0x114c29485d90bc2)) (q (w 0x19b44a7850d089a 0x253455f81631282 0x1d7c097821304ce 0x1b543c7893f0e6e) (w 0x16442378d011012 0x19dc4a48bdf025f 0x1a220b1c67b121a 0x1d0c4e5839115d6)))) (q (q (q (w 0x2b242f68c830e6a 0x1a22286cc071472 0x14a64e58b070c36 0x1fac3c18ac5168d) (w 0x14344a585290e6a 0x1a8c34a895100a6 0x15f44a3846f02c6 0x19cc4a6866d129e)) (q (w 0x243433b894903aa 0x1e0a029c93f0cf6 0x18042f085d90426 0x25240ea857d08de) (w 0x58e33d890d0cee 0x2b241098bdf04b5 0x1cd43f581631296 0x253c2be846f0a52))) (q (q (w 0x19dc4a481d50cda 0x14c229867b121a 0x19cc4a686a312a2 0x10545ef8a1c82c7) (w 0x302c10985d704ce 0x16ac4a58ac90bda 0x1a8c4a881630b52 0x2524336894f0afa)) (q (w 0x24fc339894d0cee 0xbea029c05308a6 0x85c5de8d47018a 0x1cdc3af874f045e) (w 0x249434a82ab0e42 0x233449e894508de 0x20b2062c1d5129a 0x16ac5a387e914ca))))) (q (q (q (q (w 0x176456485e11296 0x2524336894f0afa 0x2b8a0b1c9510cee 0x320c26c87430a2e) (w 0x114c551821d19de 0x1e44228844d07c6 0x84c2ea825b0e72 0x251c20a842302c6)) (q (w 0x136c17e893f03aa 0x1a8c4a887cf00a6 0x253c45480c5129a 0x25245ef812f0cda) (w 0x19cc33d890d0cee 0x16ac3f48b4680a7 0x17b412d894b0e62 0x177c2eb82130bc2))) (q (q (w 0x4bc351895100a6 0x253c2be893f17be 0x754339894d0cda 0x19ec48686771292) (w 0x316471844c80a7 0x2d9a097c38717a1 0x2c944704163870e 0x83c322450d904a)) (q (w 0x11ec34287008a2f 0x16fe3728a0a8a53 0x172e35285311b19 0x48a2eec8990c0d) (w 0x28c462d461b8956 0x266431489768c8b 0xbf42c38581130a 0x1a1627184c48c53)))) (q (q (q (w 0x7c413a855d1a71 0xc744ec41f19a4e 0x186e258861a863b 0x1a5643586a510f1) (w 0x110e21e84430c25 0x2c2a372c9070ad1 0x13ac25e47118382 0x83c2e747138a72)) (q (w 0x1a1c1fe420f8822 0x342a208c3110626 0x1c4c68289d30f2e 0x1fa4182845d097a) (w 0x202434485b5103a 0x17fc36b45cf9a02 0x1a8c68087b90ae6 0x29541bc88848d0f))) (q (q (w 0xdf416788870dee 0x224419185ff0d7e 0x7f418085fd10fa 0x181416784b48647) (w 0xb2c68b437d8d7e 0xc8c1be85e513a6 0x7f42da8d0519fe 0x21f444888110d12)) (q (w 0x1fa429c86431112 0x1fdc680881d1012 0xc8e35186df1052 0x12d615d8d0b1105) (w 0x18cc1be88870bca 0x13b42b58d050822 0x1fa4404881d0646 0x222443e88911a02)))))) (q (q (q (q (q (w 0x14e432186a30dbe 0xde425a88868647 0x21f4448888506e2 0x2ca444d43718d62) (w 0x1fdc0e584a886fb 0x34044048ca31052 0x33fc46b87cb0f2a 0xc8c1be84e309da)) (q (w 0x224429985390a7a 0x1a8c35886df1112 0x345a191c89b0c86 0x328c2db89d3059a) (w 0x190c35186df0d16 0xcec1c142cd8bca 0xb3420882cf06e2 0x178c3bb87750ec6))) (q (q (w 0x1fa440e87f70bca 0x34044148cbd0dae 0x1b7c444887d1122 0x340440486a30c86) (w 0x226c36f84eb09da 0x2ada166c3230d46 0xc8c1668d010d0e 0x226c32186a30dbe)) (q (w 0xc8e66485d8859b 0x74454e84c314e9 0x1d3c2d5830d0f82 0x3a0e8c6df0e42) (w 0x2afa1b8c399073a 0xa2c6428d3d02c6 0x32321bec225159a 0xe0e112832317ee)))) (q (q (q (w 0x1eb2208c2090785 0xe2c57b44a9972e 0x74c03c825a896b 0x130e1b588a080f3) (w 0xdac180850d05f1 0x1c843a783c10786 0x14ce25384888a1b 0x13222b5c54b194d)) (q (w 0x1dc22ffc3e909c6 0xc3c17c402b8056 0x13a62748ce28c67 0x112236fcb1b159d) (w 0x5207ac47d01ea 0x32320f5c1e903d6 0xe1c1504449871a 0x1652150c2410382))) (q (q (w 0x1e6c25146f783da 0x1cae30582048e27 0x32f23b1c13d0309 0xc14406437b86f6) (w 0x312c15580188ee3 0xd4a3bbc4bf0ce6 0x1d3c37f8bbd1a62 0x19c400c47838556)) (q (w 0x15c460989ba8f2b 0xfa43a384cb09c2 0x1e5e4fd8b6d0f22 0x13062b684c10a21) (w 0x2ad404683eb089d 0x15c426e856d0a1e 0x14bc46b451189c2 0x2e426047cf8a5a))))) (q (q (q (q (w 0xfa46b085110996 0x14bc22a85728173 0x144633480188983 0x62297c5e1058d) (w 0x8ac439480d8ce6 0x221e37086e310ee 0xaac1ac887f11d1 0xb9414a8a2e90ff)) (q (w 0x2d541e086cd1133 0xf02366c54b0742 0x272244cc3bf1132 0x6443a83010c86) (w 0x1b6c339867716ea 0x30e4431887310f2 0x13ac4e9868091af 0x2ca434585710ada))) (q (q (w 0x207440487b90c86 0x21da2b8c6db1a02 0x2bdc42b86cd11ae 0x218c5cb8c3910c6) (w 0x28bc1e046819872 0xaec3408b151ace 0x1a0661c886310ae 0xaac2f8817d0ed5)) (q (w 0x215c180880d0d17 0x217c1c5886106d6 0x332c14a83c30576 0xe2c1ce8399032e) (w 0x1b3443c86db0d02 0x35ac61c886310ae 0x221c43c41979aae 0x2aec6c146818db6)))) (q (q (q (w 0x11d43c884db01d2 0x2cac4fd84bd00ba 0x215c340808f08ba 0x20843868cca8d9b) (w 0x1b34433470d9ace 0x21ac09e8c3910c6 0x18b2366c857032e 0x332c41288e103ea)) (q (w 0x143451d836b01f2 0x21cc247829b15ee 0x1a0443688650d9a 0x30e443182bb10be) (w 0x215c0cb886b027a 0x1ddc412450d9aae 0x215c09e8c5706d6 0x1a040cb886b0d5a))) (q (q (w 0x18b642e8c3910c6 0xf0443988e50da1 0x21e41d08af71132 0x143429585310ade) (w 0x1ab468087e90c5a 0x215c0cb886b0d02 0x143661c88631aae 0x216c3028035101d)) (q (w 0x1784285816904ae 0x2bfc0b08213028e 0x30041338aa10306 0x20bc44c885d10e6) (w 0x2bdc1df83c10e1a 0x21bc6aa8d6b18ae 0x8940b141698d02 0x1124141827d0e7a))))))) (q (q (q (q (q (w 0xa0c60a873c8893 0xef411288ba8c5b 0x11241c682bb0c5a 0x18b410d8bf28c5b) (w 0x2c52224c2bb0892 0xaec1df83c10caa 0x2142316c1c5071a 0x2bea32ac8bd0322)) (q (w 0x20ec34686cd93d2 0x15ca386c19109c6 0x1c344f184e313e2 0x1b2c15186410caa) (w 0x91429583611506 0x28a43d683010662 0xefc1e08b331a8a 0x7141c68a59003a))) (q (q (w 0x230a122c62d0576 0x296433482bb0f5a 0xb641df462d871a 0xbaa316c38d0c5a) (w 0x12a41b042eb8652 0x12a61c68a590c5a 0xaec1e08d1b1629 0xb64096867c8c5b)) (q (w 0xaec1df8b1505ca 0x4b216cc4a9071a 0x217a096c659056e 0x6c6ab470d96a6) (w 0x12a415d8b15025a 0x1ea4458401b871a 0x8403b805c8eef 0x4ac2d3820f0816)))) (q (q (q (w 0x99c5dd85688043 0xfd4285420f8782 0x73401085a3035e 0x1ddc6ab8147041e) (w 0x2a0c00d82fd01da 0x81c16c8a59003a 0x18b409680190426 0x11242e9812b1866)) (q (w 0x300455080610782 0xb9457f852b0306 0xefc25482bb162a 0xe341228579071a) (w 0x1cd4519855e8037 0x213404085f48043 0x1b6c476412d923a 0x8ac3a8899b0307))) (q (q (w 0x26aa0d7c46f1666 0xe1c0c1420f8db6 0x11ba122c46f0712 0x1b6c49142d98d02) (w 0x333a1fac46f0576 0x244a205c3f501fa 0x23c67644498b1e 0x1b8449c44a9999e)) (q (w 0xe7c1cd8b608af3 0x19cc00d45a388de 0x2e8c2a945a788de 0x23c53345538c2a) (w 0x17d631385108ba7 0xa54313c6e30f6d 0x2cd2316c46f051e 0x9644ca8b2d04ce))))) (q (q (w 0x1e8c522878f13ca 0x1982339c1d50f4e 0x19862eb85d9082a 0x11bc340c6770035) (w 0xfa433984c88db7 0x1dde19486268ce7 0x11ba13cc2791ad5 0x1d440c147b796ee)) (q (w 0xba6237822b05d2 0x11bc19783290305 0x1a443db83bf101f 0x1edc174846f0456) (w 0x10d430742e98d22 0x21ac5ef1446 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094495118860345408),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,126456119214201),(12,1982578),(13,139102583791803),(14,1753174),(16,412439344547089440561368749610893110755334),(20,8486322025807343861928),(21,102816082485383),(31,524949448326762068645235622033),(40,309519165222767995573359730702),(41,118210385412143),(43,792727552393306248),(44,111611974123661),(46,4722915939068359655438),(47,1139543212044296410),(50,139104932995150),(60,11142081144341416517639),(61,102816082436126),(62,9664061455),(76,11678122127),(77,104576695600647841765384221),(92,3858494481121489180341454951134781557394759714),(96,2028471242300489109506482273075206),(98,7464753746399089033709576971214862),(99,66498631664601462463430801),(100,9150666050926625734784),(105,4624936612328326437093035213947016),(109,64987511238522682488291475),(115,65289816507438526236926088),(117,139104395854000),(118,117659959230487),(119,7121217923957040218143),(122,57496048109920638440809686764701827091),(129,31131869222130632009891854),(150,39881505278410015833158796054064660527),(151,1094480824873951386),(152,1085492868750647441),(159,122407096840672632358789126),(160,1139543208419590174),(162,1825580289944514897476308764278790),(170,102265051635847),(171,68916815340722098231640220),(172,66498963705999737037684882),(173,125903880405126),(176,103366643654795),(177,1094480824873951402),(180,7464674526399222466315919215026200),(193,1135006073687965825),(194,1288046537603203086),(202,16711630971),(203,120410952892440),(206,12886147216),(207,138550948356197),(208,1135033564565299302),(214,91819019944070),(215,136905372426369),(216,6899906538516784431238),(217,124804368777350),(218,1121502422637977753),(219,14905419600110310195234),(220,1080983769819603056),(221,1135039057291722886),(222,99515601338502),(229,23757373539),(232,886401944830451552243893592105),(235,15369453742),(237,1089975025887764626),(238,10847144907794660253702),(239,1085468127255675049),(243,8892371075658583056529),(245,100617059360889),(247,1035927981531660455),(248,614090803521092526210875400239),(249,1035927981128999046),(252,1504253408134668358),(258,8597218666330316988586),(263,138553901195366),(268,1342104577746755594),(270,131954280898624),(273,1292558934397468686),(277,139104932995265),(284,11585104777371481120794),(287,124258371403944),(290,1135011022496923777),(291,623988277804297955955510034580),(294,986393882047766662),(302,788223404620783751),(309,122406174417886809864421391),(311,64473683330876377718920003313610309666),(315,279805581928444819058503049233),(316,1085473625686343832),(317,2271877482961575959455378239143952),(334,131948911910927),(335,8855504605810728960144),(336,8855288438526643150992),(340,316949526094940692558018633739),(343,11289920815357093109778),(344,4340886311299661410489235246014494),(345,8929210537655118815371),(348,1876160),(349,1581239),(350,8080642289268698595479),(351,1094477525197996179),(352,837769598330101906),(353,1089971177462849682),(354,119859653853307),(355,563009333223759931),(358,9150287690829002579996),(362,1139543209292456105),(363,127243722429311588778786836),(364,10201604120),(367,139102986346675),(369,972877035583225992),(371,1139544311153041589),(372,136905641304193),(373,75264635151416730710327444),(377,8338770595064094990475),(379,11437499272096421175318),(382,16242131067),(388,40047212550011734285592417727461163064),(394,8929066404872709161106),(395,596756015787733446905841197195),(397,139101174341777),(398,6752323568832181616776),(399,623994928667391393987438510136),(400,118210923389062),(401,1135039062660849834),(410,9187509991782166741144),(414,1135024762164027481),(416,1085494517279621265),(418,12322780866295170981919),(419,8965959889170763694214),(424,5350195369497797992497),(428,38690127751168515153149978),(429,911198831170329078187952701488),(431,9335115475068671975579),(440,8412584596254762442899),(443,12618523254323059023903),(445,4612231017210392829981),(446,76170813164922374863577230),(448,76170813119880326979903527),(449,1135039062660833455),(458,1139535512979595432),(476,106114617548957),(482,8929215044004330766538),(489,14794739153262386675778),(494,16175112385),(502,188030850195478),(503,12027664488512367419398),(504,129757540073547),(506,16912490550),(510,19084645202558914143219784659779216488306733817225387635441698),(512,38689869442725882091987023),(514,128108541304966),(517,138547122855959),(518,1117020815256895700),(519,68916926097749931902288020),(520,106115221495945),(525,1486237360156401674),(531,139104395927753),(534,108505815185859775874834502),(535,120960977182859),(538,8929309626744136450253),(540,15168282794),(545,1085495068377850032),(546,138554573168781),(548,134702188298408),(549,26599578134329822517215302),(550,1504246261309063182),(551,1504246261309030414),(552,1504245711217672206),(563,16644571256),(564,8892253978219175354504),(566,16107872465),(567,1572993),(568,16107839632),(569,13577348635934797389872),(571,1094495120403964043),(576,120960977428619),(577,1711436585662898236),(578,108202661326189092844003375),(579,136902151209113),(580,12470512453668838203410),(583,132504104575133),(586,11142342353119804121105),(589,76169411027715291604025498),(593,846853145309220564801958363154),(596,138547122528271),(598,1139547061408506029),(602,1085473625619013777),(606,549501283120906319),(608,12987084338677513052237),(609,12952510521),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(613,1540278906820018198),(618,9150670557827942711496),(628,12618117929805699014681),(631,130302598029450),(640,106115422855322),(642,139104395952245),(644,1139516821147566234),(645,1139536064882999453),(646,968357492499636248),(647,12765696388745191374922),(648,2039922),(649,12765696388745191309338),(650,12765696388194831515674),(651,128102769434758),(652,792729753027223687),(660,299616249518986732075724759071),(663,1067421837338091579),(665,12470525977662262501394),(667,1585335794150318160),(669,55616786497414924738887814),(672,132506319544525),(680,138553297944777),(681,1139543212715114672),(682,9298145413631751454874),(683,1558314196654440474),(684,12322888959833657434129),(685,9335142504912639361225),(686,4501550551669362262064),(687,465523393786755840861655188370248951742470),(688,38689869388676088554110990),(689,1540278906819895321),(690,3813882065134531181969828853543102339344777250),(691,990912328974688403),(692,1425454),(693,1139531115805499549),(696,2535603294400293739203013063901218),(697,1585337443753328720),(699,23757471843),(700,136351925149754),(702,1859799),(705,1693423836756484184),(706,33853944681719847509622818),(713,1657393389933232205),(714,842269348726972551),(718,76473708738653579025809588),(721,1139547057851531393),(723,139104529899649),(728,8892357570357997478059),(732,13282160193960348811304),(733,891425031574052344718489354278),(734,1121528813870096557),(735,9335137996365880688828),(737,138550948356174),(738,1135009370343432208),(741,563016479982411856),(742,1117020816129196200),(743,11693407061300033493469360365691521451700083154978),(744,15838306347),(745,1116963631389859855),(750,4722915984153571360816),(756,1639371844329504812),(757,117570471193471488694116358),(760,4722884429816101527578),(762,136895842115635),(764,1139543211641249949),(765,1819518574713471015),(767,12618117938602933084182),(772,1139544312226742453),(774,11437499272096353927190),(781,959382729375531144),(782,100953423491586954449510414),(783,684613669787197518),(785,93696068076206599713513494),(787,1080962878159519873),(788,1666464917665529957),(790,1080962878494875777),(792,864791192133902366),(793,11437526291493953937430),(795,13651153631026661179442),(798,76171292834325781498192026),(802,1139531664017686696),(805,117570471175457090184601610),(808,16107307089),(809,8892357563211104788655),(810,16644178040),(813,4722915952264109932566),(814,12618608874393092939858),(815,133053390495867),(816,71334961645915842145542158),(817,846816881224440323224990384150),(818,96218878451854),(819,1117027414004367540),(825,4888315756727723481313194371366926),(832,139103724642491),(833,517290344804090521748420257033196610723888),(834,1540297598853333062),(835,316950433453550349460198621272),(837,316949526537576981934195007519),(841,103367400792108542871592982),(842,1135026963066347544),(843,102815478431790),(845,133054665801851),(846,75264524574524632911257745),(847,11585257889863274291250),(852,596756014607177867081553363110),(855,14610379820359375077434),(857,12322934004626561294410),(858,227057742012475),(859,896308694488260742),(862,4237315833064344092731978464436526119039598658),(866,102816082632846),(870,13909236875534600126495),(874,28455207034),(875,563016481593196636),(876,14020088513050675347485),(877,139103724593281),(878,8412584594056007590023),(879,76473561187226134781599920),(882,102816283836462),(883,14351864145614343323654),(884,4501550551669362327608),(885,14499438098204019736582),(886,14647012050793696149510),(887,14315123789751604543522),(888,2312442300355490579888528234397714),(889,14942159955973048975366),(890,15089733908562725388294),(891,1040434330005020807),(892,31435871731116696058249230),(893,1400676665629884454),(894,3514655),(895,3547451),(896,12765561280206010277919),(898,100059182391311),(899,14499591230488700059682),(900,14631305306),(902,12215058486),(904,1080969475833340048),(905,1010262439420710375717817466898),(906,2434136759790973803798492227059736),(907,3547423),(908,3318049),(909,108208011521560239841525790),(910,132506319282349),(911,14499591248083033849922),(912,28992077946),(913,824254950418817166),(914,1139516821147631770),(916,7627077366491404415415201427030088),(917,72846525437937515333279914),(919,1573008),(920,3383599),(923,38690127697123120064577550),(925,316946806048744545341571121166),(926,9334921798841533825192),(927,963869287847886934),(929,1026919682631098536),(930,3383607),(931,38690127697141264691093526),(932,16624574910307145563291670),(935,3547447),(936,136905372475561),(939,309521584070553912365539541018),(940,3416379),(941,8053768270),(942,2028399435128454376716930002468892),(943,38690127697123120131727374),(945,10551947470165627813902),(946,80273610948638),(948,3547457),(949,4722915952814201389078),(950,237503102476379),(951,3252579),(952,20106703344296274342267208209044701218),(953,9150620994039631102016),(954,14942313105852063088706),(955,75264487577462491162411137),(956,4828285576670432177931104467669742351640838158),(957,562985691509047338),(958,1026942225773822109),(960,1139543212379414673),(961,8782719166170007879066882278883383),(963,1035926881885814886),(965,1135039062661112010),(967,3481935),(968,3514703),(969,119859250684024),(970,1892466),(971,21270122641576174066230614903440457734),(972,7121285480150742540412),(974,8412584596254762442891),(975,284754017687192385712879280150),(976,9335047907877907153050),(978,13208413754460270772294),(980,4722884447410435317786),(981,3416411),(982,1026926830530494635),(983,3514715),(984,981886983817388059),(985,1139531114798792861),(986,121510062260368),(987,132506721820801),(989,26297162157915291007500302),(990,1135039055748030576),(991,1094495670428213395),(992,11437526317883373985814),(993,626472924403067048164169752721),(994,702641815480746012),(995,1116972981198831736),(996,38690127629586719383674911),(999,14315123812294747291714),(1000,1616854393935183942),(1001,132504104665233),(1007,138553095594014),(1008,2990435),(1009,106114617516185),(1011,1121521666105114777),(1014,1139540462862344349),(1015,299616552525258930575983132742),(1017,7121262966551994310710),(1018,515044718053547159299254493320),(1019,3449203),(1021,302092432677549112876117409814),(1023,136902151110809),(1024,138553096355963),(1025,511805950012342414503419243233543486767170),(1026,1360181098864492558),(1027,1026919683100868776),(1029,4169450606598021529670),(1030,1761394),(1031,1135044007711572097),(1032,4501550553319300980824),(1035,869293696008462448),(1036,1139531114798768285),(1037,16617114724944771795730637837180223498),(1039,38690127778205506080227353),(1040,106114483200145),(1041,125359158403281),(1042,4722915955013493080090),(1043,139103389311181),(1044,28186771578),(1045,9335043388333347782801),(1046,1504264403250921486),(1047,9335169500119573962904),(1049,1135043453794582643),(1051,7121240444704224657556),(1052,1139544860908806325),(1055,1085463728873414795),(1057,1085463728604979342),(1058,824251650810216583),(1060,8412526041763293757582),(1063,8892357563210836279438),(1066,9297969755651815989363),(1076,869297543762387097),(1080,15436284006),(1082,1135040157205880856),(1087,4462672369230702245531702473973802),(1088,4722915985803577147474),(1104,12953550905),(1117,8929070911222122463402),(1120,6936818031167041331340),(1121,8929070911221921120426),(1123,819735405792378934),(1125,837749804301860922),(1127,864771402066083904),(1129,80273610948686),(1130,1932092074401251350),(1136,4722915955013493014554),(1140,4722915985803577016370),(1142,1135006073687965820),(1144,139102986281117),(1145,2535600817311215543840439949131810),(1147,869296444452053046),(1148,76472970648196653763477643),(1149,8412701696994047139994),(1150,64383048328715367900954771),(1151,8966144546653372637338),(1152,14020088512500852293692),(1153,12214345782),(1154,10551893420373029634070),(1155,102816284008602),(1156,114852675792881974466011165),(1165,1139543212379463849),(1167,111225898279994890608189487),(1173,1117010367815032890),(1179,3813556033751334527627799103758423),(1198,1085492867475398831),(1201,119859250946183),(1207,7674638264415126954119),(1210,1135039059975954544),(1212,1116976276444995614),(1213,8080633257327412322444),(1214,1117024663345430617),(1215,7969682571958972121223),(1217,1135043461780562040),(1222,8117274542246364078220),(1226,12322888959833724805134),(1229,136902151200949),(1232,11437373171306787553299),(1233,76171477310752275358351477),(1235,1612345298024603689),(1238,869297543829495962),(1239,7969961800084342595720),(1240,16106790942),(1241,96718788444595699669467183),(1242,106115422871725),(1244,1639378441399271468),(1245,1504246261309063238),(1246,1504264403250921542),(1247,76473708765689471380701358),(1248,7969817691493336531089),(1249,16712040618),(1250,3383655),(1251,100949106358957323512569887),(1253,3449209),(1255,134704738697353),(1256,1026940026482163865),(1257,2535600816102142132265419658395682),(1258,7627072413220089994872765557702694),(1259,8486484160886587252763),(1261,1139544312226996437),(1262,4722915988552423243832),(1263,316949223900487379383126261798),(1264,129757540466892),(1266,3481959),(1267,810742502202245148),(1268,3088695),(1269,1026940026280878283),(1270,1139543212044017839),(1271,9335043392731394293913),(1273,15839543339),(1274,102816082608270),(1275,11142297321521979711530),(1276,1135024762096869462),(1277,28723642490),(1278,1139543212178243760),(1279,1085492869690138804),(1280,139104395690160),(1281,1094477525801844870),(1282,11437526296992653131814),(1283,36574175493948582075686982),(1285,139104396050640),(1286,139104396001482),(1287,851266649557827642),(1288,9334921798839721664636),(1289,2040035),(1290,22482518138),(1291,851266649557827614),(1292,3514721),(1293,132504104665257),(1295,3449143),(1296,1139543212178481356),(1297,1089995369336193229),(1298,1134987379708313724),(1299,2535581007851665260734022372622370),(1301,1035947773545898086),(1302,3481903),(1303,810745250981281823),(1304,16980418780),(1305,3449175),(1306,38690127778221451213463577),(1307,3383639),(1309,12953493680),(1310,1292563332980850710),(1311,963870386218524806),(1312,100957481194278136622710854),(1313,1139547611231264925),(1314,3547439),(1315,1139531114798727325),(1316,11585406552635603378226),(1317,139101174358189),(1318,1139536064883155144),(1319,38689020824942297481789462),(1320,3416445),(1321,864753254150823966),(1323,1139544860908806301),(1324,16980418748),(1325,8486322025257252348046),(1326,102816149790886),(1327,1085473625686343855),(1328,302075505649895039029792260122),(1329,133606502359210),(1330,3383631),(1332,132506319298733),(1333,136351656714294),(1334,2941271),(1335,139104395731117),(1336,1693419988129865753),(1337,990912328303599773),(1338,13208413754460270542886),(1339,1085495067505197165),(1340,8080597228530393317516),(1341,136354877939814),(1342,842269899086766219),(1343,9150670557827942449320),(1344,1035930179346415643),(1345,16644964481),(1346,9298068844190675402908),(1347,136354811551958),(1348,7084337934513338441862),(1349,3481969),(1350,1139543212379611305),(1351,13557538989),(1352,1504313881341321230),(1353,1116994424628682904),(1354,8080646800016091431062),(1355,8486484158686758821927),(1356,65289669010057027776749704),(1357,9298010295746184970396),(1358,4722915988551617937464),(1359,7969822201690302128278),(1360,102816753819802),(1362,16624574905800796888285198),(1363,2028448957264014187361744988487686),(1364,9335137993064728445102),(1365,113643749955256794804297784),(1366,68725584314442),(1367,1135043453391888414),(1368,95662813470735),(1369,16174293070),(1370,2028466290842674116885172300431366),(1372,986403778591932555),(1374,13208332681418425950255),(1375,16242229475),(1376,68915413320603656676008073),(1377,15167873163),(1379,15167774859),(1380,139104396001450),(1381,9335169527061703000269),(1382,102816149790862),(1383,139104597450972),(1384,8412584595705207955609),(1385,111830139837875022511693879),(1386,2028466291749516060052333485178886),(1387,138553095839774),(1388,9335079442422691348680),(1389,986406529451647123),(1390,68916704763853643288092819),(1391,139102986403957),(1392,990912328639144083),(1393,139104060407989),(1394,842269349196808334),(1395,12618090910408166268950),(1396,562165413741641321675455296180960576946210),(1398,14430060714),(1399,1134975281120272399),(1400,7969822201690302128264),(1401,138548935098399),(1402,1085497268072218825),(1403,132504104698001),(1404,7969898747490334834823),(1405,11437373169657520209951),(1406,1135043461780512846),(1408,792729753094414482),(1410,1572942),(1411,3449191),(1412,1932087675817869326),(1414,1017933375103951017),(1415,2028466291749552967052931537059858),(1416,2028404386284037923462673126735878),(1417,7121222421509420777611),(1418,9150454358654328406168),(1419,1094477526070542490),(1420,869297544030929050),(1421,76473450448211049077776560),(1422,12765561280205473407007),(1423,27918860410),(1424,1139543212044271820),(1425,139102919434394),(1426,247607957310063223079140941863),(1427,120410617782426),(1428,563016481593032760),(1429,4722915972607826870298),(1430,108202698242195238399959087),(1431,1116998271174115359),(1432,1085497268139204777),(1433,132504104689837),(1435,123615100291544634567647238),(1436,68916704768357243251392650),(1439,9335169527061367455961),(1440,129757540466889),(1441,102816485294234),(1442,74960116241692341310070841),(1443,1657386792527921231),(1444,986394433816969373),(1445,61057026490673648194666635),(1447,106115221495953),(1450,139101174431901),(1451,103366643802266),(1452,27918336122),(1453,770184260119650354),(1454,9298194943326745714759),(1455,106115422945437),(1456,1116991675178483841),(1457,4722929499901061333084),(1458,120960977551507),(1460,124259445063818),(1461,11409317963),(1462,3514711),(1463,106114214731921),(1464,106115490029721),(1465,106115020071065),(1466,106115221594269),(1468,869297544366366874),(1469,139104395952309),(1470,9335169527061367455956),(1472,9150548929847785488473),(1473,7121294492848293650486),(1474,1139543209829179537),(1476,15532703509397612847191),(1477,1040428282691272873),(1479,1085497266528559277),(1480,111829881506892948957519927),(1481,1278096),(1482,9335079442422691332250),(1484,1117025214175502509),(1485,1950085030084952078),(1486,30831298194872739230449698),(1487,114912589840528),(1488,13872496536164938293303),(1490,98416425255046),(1491,2908499),(1492,995412625906122888),(1493,1085495067505336465),(1494,8929066404873044705419),(1495,788210208669253766),(1496,7969822188495894134931),(1497,8855274904080005603375),(1498,11142342363015744405542),(1499,11031603344631304355874),(1500,1085494515534741673),(1501,4722915948415617941542),(1502,11437499272096421175334),(1503,837768498281513018),(1504,1594328697606103079),(1505,9298240001317547622554),(1506,8929210537655118545042),(1507,12617969311018801094687),(1508,9150670534185087017089),(1509,1573016),(1511,13208332681419566997542),(1513,8412701698643314581658),(1514,14630977626),(1515,1139516820946034718),(1518,27381350499),(1519,105557411618831),(1521,1135039062123438192),(1522,8412584591307564245127),(1523,68915892971992665942253714),(1524,1876186),(1525,8412526042313250930856),(1526,98967590600734),(1527,1026926830530486443),(1528,133055739748507),(1529,9335142475223409205418),(1530,864790096045736000),(1531,1135039062660751530),(1532,136354072633434),(1533,986399381686542483),(1536,102816753819818),(1538,16175112368),(1539,139103389049005),(1540,139103388950701),(1541,139104396050608),(1543,53199082445646305766228104),(1544,106115422945461),(1545,2028466291749516073564784185065478),(1546,106115422920879),(1547,1139513522210095274),(1548,1017933375103950986),(1549,124258371461295),(1553,788210208870621214),(1554,28724166778),(1555,132504708554922),(1556,132506319184045),(1557,1085466478122246174),(1558,7969898747490334834833),(1559,129756130787467),(1562,990912328639144093),(1564,1245249),(1565,139104597450940),(1566,1139544311152943261),(1567,12214255633),(1568,856757874586225719177231654943),(1569,864787895008985224),(1570,233104854622267),(1571,138550948356126),(1572,16913465473),(1574,136353804386393),(1575,1000289707586574404256400736290),(1576,83571004612638),(1577,119857236893723),(1578,1914087023150120998),(1579,106115489980568),(1580,869298643206905886),(1582,7969961814928823361671),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1586,1135033558256771143),(1587,986394433817034909),(1588,8486322008206566809616),(1589,96768768712870),(1590,2028399433919380983149711151349784),(1591,12953452601),(1592,9298276032309361516649),(1593,9334921799940508549150),(1594,1062973769357050028),(1595,126449676247070),(1596,1573020),(1597,869295894427836446),(1600,12322934004626561294350),(1601,139104395853993),(1603,129757540212911),(1604,1116991675178483832),(1605,837753101829955608),(1606,103366643810479),(1607,981870491076845706),(1608,133053390217246),(1610,1035945574924869696),(1611,8412701705241055862938),(1613,124806650757288),(1614,8412557571359201657000),(1615,9150404784419448447030),(1616,6899875013319594303622),(1618,1135033562417815654),(1620,9150454359204419666040),(1621,93469629595694),(1622,106115557187614),(1623,1085463728873414798),(1624,68916852234211894783967389),(1625,864793391291850816),(1626,103367622207080622914215958),(1627,1135009368933523471),(1628,1080943078694838302),(1629,13208413754460270772262),(1630,563016481593065532),(1631,1040437628540108969),(1632,8080516174183870578843),(1633,4192710258614144095408718211193115768867061794),(1634,8375664084311025746090),(1637,810742502202212376),(1638,846779546028318867),(1640,98967590600782),(1641,792729753094529159),(1642,1035927975088218151),(1645,11437373169657520111647),(1646,12886425658),(1648,1139516821147631786),(1652,1540278906014588953),(1654,16912490574),(1655,968367938397724810),(1656,126455582629990),(1657,136349106577424),(1658,1139535513248047272),(1659,13872496542763753201751),(1660,106115489980561),(1661,106115489964177),(1662,1085495067505189009),(1664,27717009530),(1665,1022419930287661190),(1666,15053106169082238533698),(1667,124259512213643),(1668,106114751733806),(1669,123617129618052973334986786),(1670,102264245534751),(1671,16913399937),(1672,1139531116342411418),(1673,16912711804),(1674,869298093518168209),(1675,549957784213795197211326920533444642799650),(1676,139101174407321),(1679,102258474082319),(1680,1080943080641011759),(1681,1085473625216540847),(1682,1139543212379472041),(1684,139104395796656),(1685,869295894763380881),(1687,8855473083357954695207),(1689,119859250683934),(1690,9335169527061702992077),(1691,13872496542763753201720),(1692,15436611686),(1693,9297996781647895527547),(1695,138554706968699),(1696,138553095594062),(1697,986399930166952070),(1698,106115422855313),(1699,11437526291494759424041),(1700,9150634504838647824564),(1701,12886147103),(1702,8486322025807343886504),(1703,981886985562972214),(1704,981886983751221391),(1705,9866182799),(1707,1278104),(1708,1080990361923018823),(1709,6936818045460960985222),(1711,810742502202146832),(1712,12618036865563303231567),(1713,1135043455740772441),(1714,981890284366291008),(1715,136902151053457),(1717,1245328),(1718,990897483755503756),(1719,91282754799923772919242790),(1720,1116998272918429726),(1721,16107700336),(1722,931005871429500872170928537630),(1723,9335137993064527020204),(1724,75264044855604722401665196),(1725,869297544769175709),(1726,119859250683982),(1727,9335137994166723362996),(1728,6789108968389319221384),(1729,12322785372643577421855),(1730,7932928700348475007112),(1731,68916704736806203980669064),(1732,626466574443091730571835089033),(1733,102262836715598),(1734,549505681167409232),(1735,1278017),(1736,12953493648),(1737,1139531116342124698),(1738,105562915291270),(1739,72846340961464289745772680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc3a482a305d5 0x9140e483e10816 0x60c13384090426 0x184430789c318ea) (w 0x83c0ea824f1662 0x7435083f50cd6 0x19b43348a13086a 0x11bc11582e9101e)) (q (w 0x33b42548672848b 0x3c426d866b041e 0x9142c687e705b2 0x1a843348a13086a) (w 0xba4407866d003a 0x83e237822b07ea 0x31d2122c08f0ec5 0x93c0d787ff0c16))) (q (q (w 0x6be2378a13041e 0x60c2378b751aad 0x203c10785c7035e 0xef20c1c46f0456) (w 0x11bc0c1829114d2 0x60c3db86991426 0x11bc19787768307 0x1b8c096896c835f)) (q (w 0x60c133828f0ca2 0x11bc15d866d003a 0x343c237839f0782 0x2e4a096c66b0306) (w 0xf0c1d0839b0c5a 0x343c09681af077e 0x2832096c46f0306 0xf8421b85bf0b42)))) (q (q (q (w 0x1b3c52c8c3b0972 0x17b42378a8d0b46 0x60e0968c491506 0x1e3c12b85d10899) (w 0x99c3fe87f9148a 0x2acc2e98af508a6 0x17b452c89fd0306 0x31242378a8d0b46)) (q (w 0x15e2107c12d1506 0x1b4c31582ab0db6 0x30ec32082bb14d6 0xa445b086090032) (w 0x2a342d18a5913fa 0x2a0c62485ed08de 0x1982107c20f025a 0x2acc2e9820f0aea))) (q (q (w 0x99c0c18af508a6 0x2a342d18a5913fa 0x2a0c62485ed08de 0x144c5fc4183825a) (w 0x1c943d5812b0a36 0x27dc2248c750e66 0x14ac1338291052e 0x296436789fd1876)) (q (w 0xaec535824f0da6 0x60c53d85ed08de 0x283420a8ac90426 0x83e0968c491506) (w 0x11bc107838d1551 0x4b46248a83049e 0x4b4370889a841f 0xd5c2e885128523))))) (q (q (q (q (w 0x14ac58d8bf90266 0x169c2bc85890da6 0x1bfc14b836b157e 0x166c3ea87af0fae) (w 0x17b467a8b310b52 0xaec53581d51506 0x60c53d820f0aea 0x4b462483a10522)) (q (w 0x20142ed413388de 0x33cc5598b9f0102 0x4cc56786570262 0x16a42cd87d7148a) (w 0xa5c6418b311a52 0x2a0c62485ed19ea 0x4b45358a7b03aa 0x16242ba846f0576))) (q (q (w 0x4ce0c1820f157e 0x4cc4fe86091791 0x60c1078589157e 0x4b45418c490bda) (w 0xa2c500412d88de 0x4b42b48a830267 0x8ac0d7418388de 0xefc2378183035f)) (q (w 0x4b42b48a4b08de 0xe7c0d7418388de 0x6be23783c30306 0x6bc5b082d51505) (w 0xe7c09685690786 0x6be23781830736 0x6bc14582830c4d 0xe6c1cf812d0ad2)))) (q (q (q (w 0x31240c1c46f0306 0x83e0c18d0e835f 0x1d4440785bd0051 0x60c15d83c30782) (w 0x15a4237828b035e 0x60e0c18d0f025a 0xf0c1e0823d1af1 0xa2c6028183035e)) (q (w 0x83c096856908de 0x25cc2308276825b 0x6be0c7894e8307 0x97c0498be710a2) (w 0x22f41b482bf04ca 0x22f2107c99f1686 0x7fc53e8851031e 0x83c58b800503e6))) (q (q (w 0xe2c0c3889a847b 0x29f4428823d129e 0x22f410781f303fe 0x61e0028b1706ca) (w 0x83e5f28cd31951 0xe4c428825d1911 0x2d0c4a78b2f031e 0x267c10788bd06ca)) (q (w 0x61c50183651686 0x7a44fa418786d2 0x2540c78850841f 0xaec4a788bd041e) (w 0x2d5c003818703b6 0x1b1c36189b6841f 0xfa44c085670a56 0x3224362807708a2)))))) (q (q (q (q (q (w 0x321c20a85e10492 0x1e4440e8c1b1832 0x26a44b889fb1a02 0x1f1c15a8187157e) (w 0x4b45ab836b041e 0x226c0cd894e841f 0x260c5238509047b 0x83e0c3820f05fa)) (q (w 0x2b1c586884f0705 0xbcc47c425d933e 0x2d0c55f899f04ba 0x341c1078187175a) (w 0x241c0c38abf041e 0x26d466283c2830f 0x83e112823d0512 0x2d0c3628ae51911))) (q (q (w 0xe4c11e425d844a 0x2d0c1b28c891952 0x19e40ed4265844a 0x9741b283691aa6) (w 0x61c5c582850ce2 0x6ba0c3c22504ca 0x32344cf86531a46 0x1c420edc18706ba)) (q (w 0xd7411288c3182a 0xadc5f381ae84bb 0x3544cf81db04ba 0x22f40c3835d191a) (w 0xaec0d741db90a2 0x25445e885103b6 0x61c02d80d50f8e 0xa845f281ae83b7)))) (q (q (q (w 0x22f404b8d531602 0xd840c3805b133e 0x76e428822503b6 0x544107c20f1831) (w 0x76c04a87c7028e 0x83a0edc18700b6 0x2541468cc11942 0x76c0c3822500b6)) (q (w 0x2c0414581ae841f 0x76c10788511aa6 0x61e0c388bd044a 0x2a720d7c20d0251) (w 0x16d422d8607076a 0x76e0968d010fd2 0x83e6a583b91aad 0x2fb212ecc3910c5))) (q (q (w 0xa243ff426581de 0xa4609689b284ef 0x1612150c12d0bb9 0x69455242b7846e) (w 0x220215fc1a70352 0xb66096847b0c86 0x4b429a85e316c5 0x4ec20c851485d3)) (q (w 0x3d609b80f48277 0x31aa175cb0f0899 0x24c5a542f38502 0xaac129865a86af) (w 0x33521aec12d06b2 0x62040cc690102 0x1a944b943bd94c6 0x102e62888bc87eb))))) (q (q (q (q (w 0x6221ac6750031 0x18fc00c44378cb2 0x116e2bd80188893 0x62230c6190ccd) (w 0x18e400c446f9406 0x12e631a80188953 0xb0a1dbc12d076d 0x186424f42c38c32)) (q (w 0x14d632b8018893f 0x1a3a2bcc12d0d19 0x4b4344457b825a 0x124e24980188b43) (w 0x6224ec6190939 0x18ec00c44998932 0x169e09686048b47 0x1b0a2dec12d0c01))) (q (q (w 0x4b430145bf825a 0x174609686be8b8f 0x1b022b9c12d0ae5 0x186433e45d3825a) (w 0x178e09686068bbb 0x2aaa2f7c619157d 0x4b43b54601825a 0x1816096881e8c07)) (q (w 0x1f22303c12d149d 0x18645be460b825a 0x18b60968d008c4f 0x1ca231ac12d13b9) (w 0x4b43904639825a 0x18fe09688288c77 0x27ea32bc12d16b1 0x4b436a4659825a)))) (q (q (q (w 0x19864ed80188cb7 0x156a1e2c6190789 0x4b4200455b8c32 0x199e30c8b3e8803) (w 0x2b2a334c12d0d69 0x1efc00c46718c32 0x19d630c8bac8ce7 0x10b233ec12d1005)) (q (w 0x18645f8442d825a 0x1a3609688808d13 0x2092347c6191345 0x4b42b04691825a) (w 0x1a660968bba8ac3 0x160a35ac12d0ed9 0x4b43af4583825a 0x1af609686bc8d7f))) (q (q (w 0x230a360c12d11c1 0x4b44ef46c38c32 0x17c609685f08da7 0x12b218fc619063d) (w 0x186469f44ad8c32 0x18f631e80188dab 0x242236dc12d1539 0x186451146e1825a)) (q (w 0x32609680c88dc7 0x34d2390c619137d 0x186464847298c32 0xace30c82b28e67) (w 0x6239bc12d0e6d 0x4b459547499486 0x1d8e30c8afc8ebf 0x1ea239dc12d0e75))))))) (q (q (q (q (q (q (w 0x2c5c00c476b825a 0x1dde30c88ba8edb 0xd623bcc12d0ef1 0x4b43a34359825a) (w 0x176096805c8e8f 0xbf218ac6190629 0x186443a42fd8c32 0x1ede09688e88f53)) (q (w 0x2f123dfc61917e5 0x186434d47c78c32 0xb9e17380188d37 0x623e4cc3d0031) (w 0x4b415847f991fe 0xc2609683088563 0x28d23fec12d1ae9 0x186432f4803825a))) (q (q (w 0x11de23b80188cbf 0xaa2402c12d126d 0x4bc00c42a9825a 0x58e0b18018825f) (w 0x1a1a000c0010031 0x18643144687825a 0xd1e1a380188c33 0x173a314c12d123d)) (q (w 0x4b406245cf825a 0x1a0e0968682818b 0x28523cbc12d0f2d 0x4b4260480f825a) (w 0x207e096887e8983 0x62096c12d0d15 0x9fc00640198c12 0x28f40c24609850a)))) (q (q (q (w 0x209615586028d17 0x1a2626c86891019 0x2292414c08b0309 0x2146441884f8316) (w 0x216e1b585e10ba1 0x18461458a5f0c22 0xf121bdc53f06f5 0x18fa42ec3db083a)) (q (w 0x21d657388639466 0x12740c689d110bd 0x22942558177019a 0x2c8c6c983970a96) (w 0xbf4351814f1246 0x33642889190cbe 0x2f4a43fc18d10bd 0x53c48c89d109e6))) (q (q (w 0x2ca2440c87f10a2 0x14ac61a48878602 0x24742d084750d0e 0xa8c57b8c9f0c6e) (w 0x6c633838b1246 0x64c0c8890d1076 0x202442884db1242 0x220431f87f70c5a)) (q (w 0x10ec4c64637819a 0x2c9c2a488fb093a 0x18dc3f384f909ee 0x24640a7887f1102) (w 0x6c491443b90a2 0x64c620890d0a62 0x7432c8b6d0f5e 0x13de48a88a509b6))))) (q (q (q (q (w 0x5ec491811f16a9 0x47e428852b0a62 0x13e6491831b0f31 0x13e464f86870b41) (w 0x1bc57b891d023e 0x644486883b0716 0x248442884db0326 0x274427a862d1012)) (q (w 0x2454452891909ee 0x2294066843b10fe 0x217c243890c823f 0x2d221dc18d0326) (w 0xe645c187f30076 0x217c486883b02e2 0x6340c981910876 0x246441188a510a2))) (q (q (w 0xde41ba8c6c890f 0x2ca465e85a103fa 0x136c4628917193e 0x310400e44f79242) (w 0x152c285891509e6 0x64c42f84f71246 0x20245b687af031a 0x14ac243862d0cb2)) (q (w 0x33442884db1232 0x33608f890b114a 0xefc08fc82111ed 0x20ec481890d0742) (w 0x1c344278883187e 0x13de61f883a890f 0x13e61ed84bb081d 0x23bc488870500a1)))) (q (q (q (w 0x243414d8289123a 0x136c4e8801d1206 0x121c49189190252 0x240c486405184ce) (w 0x38c41dc7f30c6f 0x2cc0378051109f 0x18da028c851015a 0x5ae428816b0776)) (q (w 0x24541dd8167192d 0x240c2e584ab121a 0x102400e892107c2 0x5ac09489d10fce) (w 0x114c24389231232 0x2a605488510882 0x18dc204c3990fe5 0x24640948823018e))) (q (q (w 0x2a4055884f10a2 0x2e0a028c85100a2 0x240c48683bb16de 0x28e42880510146) (w 0x214405a840902e5 0xeec5b783708153 0x240c48680a90142 0x214448c88c7019e)) (q (w 0x14409080270146 0x5d4066880c8143 0x2c034805b0222 0x4a409080270142) (w 0x2d2028c05110a2 0x20ec02880a302d6 0x146428805101c6 0x2432050c2410751)))))) (q (q (q (q (q (w 0x21440288903023e 0x21445c1863680a3 0x1ad2051c0510076 0x1c1440681850e2e) (w 0x5cc477812b147e 0x4541dd80a50512 0x243401880e90232 0x245405188a51206)) (q (w 0xf448c88510efa 0x47c09240a980a2 0x2a4481890d019a 0x47c42840c790a2) (w 0x49427c84fa819b 0x31c4068919019a 0x243405188a50876 0x2a4028803d1206))) (q (q (w 0x46c3f983ba8153 0xeea063c85101c6 0x5ec03680a511ee 0x240c48680c70152) (w 0x13dc42880510146 0xe2c3fc40518e1a 0x296537872e8147 0x29414981c713f9)) (q (w 0xe941cf8c78814b 0x229a052c0a50153 0x229a063c8850316 0xa2066ccdb177a) (w 0x16fa014c1bf0436 0x118c2b9411b8bce 0x5ae6c8872e823f 0x17b41d1855b0031)))) (q (q (q (w 0x142c2a681310a96 0x2d210dc72f0572 0x185a1d2c29300da 0x3c14c84098b92) (w 0x4c401e821b074a 0x1cbc15c8bcb0a16 0xcb4007421b8a9a 0x296421dc40f064e)) (q (w 0x1cc06f8173019e 0xe840528b851ad6 0x33e005854f0436 0x86e45a818b1125) (w 0x4c41f0803d0169 0x17b453f44f78536 0x22142948b6f0f2a 0xa6c083888d0036))) (q (q (w 0x10ea27cc22b1136 0x150c44784f901c2 0x2c295807509ee 0x17dc21e861489f3) (w 0x62c27c44fb8536 0x2e4c27d821b1aae 0x31e415d8487014a 0x173460544f9819e)) (q (w 0x138c3cf8c6316de 0x41c00e801b018e 0x150c21d88b101d2 0x355c27b83d701c2) (w 0x1d427c814110f6 0xa6c052821b09f6 0x33c63c8b930456 0x4a2067c52b0016))))) (q (q (q (q (w 0x32070c6dd0062 0x2b020a0c327065a 0x5041dd81290736 0x12cc25d80e10eca) (w 0x13dc01e87f48977 0x355c25d813107c2 0x13ec14d821b019e 0x12ee63c80a51726)) (q (w 0x1f1227cc1410785 0x9c60745298316 0x14a401884f71752 0x12ec6ab84f900ea) (w 0x86c14d84fb014a 0x9e0678c791726 0x4225dc29b13f9 0xa5c1dd40118322))) (q (q (w 0x38c00886dd0012 0x57425d807302e6 0xe842a7854b019e 0x29435880270f32) (w 0xa5e0a083be82bb 0x29401383a102ba 0xe8425d8d6a82bb 0x5760ae84bb804e)) (q (w 0x4a4172c2e51875 0x2fd41d180e3084e 0xe940c98d290532 0x9c3978bcb007a) (w 0x153c1f0872f0262 0x5760ae80270a9a 0x15342a7842707c1 0x25fc04e4427804e)))) (q (q (q (w 0x2cc0b680691846 0xb9457844f7816a 0x109c27b8c2b0746 0x1cbc5e58131007a) (w 0x153c0ae83e1019e 0x317a172c0270a9a 0x1b743b2442796e6 0x29421384f90776)) (q (w 0x57417283a10976 0x2962067c027019e 0x33c15c815d8742 0x57410d4027804e) (w 0x5763f18bec819f 0x1ba2172c3b918ae 0x1d24630442789c6 0x6c6998427117a))) (q (q (w 0xefc180880d003a 0x318c45b83a10a96 0x5ac17244bb9172 0xb961d088a319f2) (w 0x1d3c0ea88a11779 0x22da27bc2fd0c76 0x13de27b84f98cee 0x4fc10980790345)) (q (w 0x72c3e585df0e32 0x1e62ba889f1156 0x105403c80b91159 0x11ec5c885630a1e) (w 0x229c27b801d0ed6 0x22cc0af83af0a56 0x18ec52288b1113e 0x19643d78b6d0f22)))))))) (q (q (q (q (q (q (q (w 0x1e617e863f0fee 0x1ddc10989f709f1 0x6c1e083bf04ce 0xb9431d8a4500f2) (w 0x121c01384bb05fa 0x1e61d0854b0576 0x177a05cc35d00b9 0x105410986770bde)) (q (w 0x218409e8b1d06b2 0x29143f487af02d2 0x21ac31d862d0cb2 0x152c17e852b031a) (w 0x2f2c15d83a1090e 0x4f43af413f9aae 0x634435886108f6 0xbf409f801d0036))) (q (q (w 0x14ac6ab854b1796 0x1e66ab8bcb00f2 0x4fe6af819913cd 0x28420ccc18b111d) (w 0x9c412c41a38d62 0x60432586ef039e 0xe1411a825684e3 0x18aa172c343059e)) (q (w 0x8541aec1cb0bf6 0x1f2c3b082e506a6 0x4d40ea81d30de6 0x180c17d813902fe) (w 0x1d3c52282ab0172 0x18fc3fb863b0dfe 0x2f0431542e58d56 0x1f2c16782d3177a)))) (q (q (q (w 0x85410b86f304e2 0x3cc0be85f106b2 0x1d3c3fb82e501f2 0x1aac31d863f148a) (w 0xe6c4f340f38556 0x15a467c8a4b0fc6 0x2224442889701e6 0x1ac40c5887d1122)) (q (w 0x68c15d8487075e 0x292c3f18c7281f3 0x27ac01f42d399f2 0x150c2a385db01ce) (w 0x22c4109832d0076 0xe6c34f835317da 0x1ccc1b5839f0d8e 0x2f5a01fc1a3114e))) (q (q (w 0x31e401380f9064e 0x12b2073c0791726 0x2fb414783bb0662 0x1bfc01f8d1501ce) (w 0x1ccc45382ab0c76 0xaec24381a301f2 0x1e40138c790436 0x129c6b0403f9726)) (q (w 0x39e51b845d15d2 0x166207cc4a51ac1 0xb0a0d1c3ff07ce 0xd8c0bb82dd0196) (w 0xb963fb863e8197 0x306201bc0370241 0xeda0d9c6f70366 0x17a21b1c63b0ed2))))) (q (q (q (q (w 0x1eda1c2c1cb0fc2 0x1a8c2f8876b0d76 0x1e1a1dbc2ab08f6 0x72433584e50e8e) (w 0x25a443781c70386 0x70c0e4851110aa 0xcc443780f1038e 0xf9e2c7858b0d42)) (q (w 0x251a1ffc2fd10e9 0x121e180830b077e 0x137c273830507f9 0x236c2bf88111a6e) (w 0x29444e585ab12ae 0x74432d8a8b0cae 0x2fa20e8c63f160e 0x72406783a70a96))) (q (q (w 0x16342c786cb038e 0x66c44940cf9462 0x33c39e839717ea 0x163c0e181c90d96) (w 0x25a2067c58d038e 0x162411f84150d66 0x33c42a865b0f1e 0x265c0e381c30392)) (q (w 0x70c0e4873f0f0e 0x18440eb419b838e 0x224c4e98b5f132e 0x24042e8853f0a72) (w 0x121c2d0894706d6 0x29441808b45060a 0x18fc32b86351396 0x215434789191702)))) (q (q (q (w 0x162c3ca86790cee 0x33c476895711b6 0x267c0e481c70386 0x49418086da83af) (w 0x11242378ba51a76 0x7240ad849901be 0x71c2c781c30b12 0x28cc1bb415b819e)) (q (w 0x34ec160863f0892 0x163c0e185890392 0x8fe48c80cf038e 0x319c4d685a31571) (w 0xaec005814d047e 0xa8c366857a8583 0x8fc5af8c670602 0x2fb4160815b000e))) (q (q (w 0x24640e381c30392 0xdac2df415b8576 0x19341868487144e 0x1b6c2328a510c9e) (w 0x1a942e5865703a2 0x23b44ab88db0a62 0xaec48c8b81019e 0x1cfc1ee89970b56)) (q (w 0x70c0e381d70f0e 0x109a0e8c99f0392 0x2c54187838b1a76 0x2a1c067815b10de) (w 0xaec2ee89191702 0x1cfc1ee89970b56 0x70c0e381d70f0e 0x7444c3899f0392)))))) (q (q (q (q (q (w 0x205a0adc2b90436 0x7241e084871a6e 0x1684119877083a3 0x15b44c3881f025a) (w 0x24c429585390a7a 0xe2c48084830ba2 0x236c07781d106d6 0x75c3c388ed12ae)) (q (w 0x21bc15c865714a2 0x215431f89cb14e2 0x1a3c4cf867b1232 0x71c0e480cf101a) (w 0x86c45a815b0386 0x4fc3e9819a825b 0x724288866d0cd6 0x4b419881c70386))) (q (q (w 0xaac4f98352827f 0xdac09f81b51262 0x16342c48331077e 0x18ec37f866f1232) (w 0x33c096851110aa 0xae40e381c30392 0x13f41f38334827f 0x19bc39f8919027e)) (q (w 0x724067812d0cda 0xf7c0e381c307b2 0x4b61198218819f 0x131a09fc38b0781) (w 0x22bc45e84e310c6 0x66e46a865882b7 0x26da0e1c7e90bc5 0x64442341c7867a)))) (q (q (q (w 0x7542d5873a8393 0x46008876483a3 0x75e453818d10c1 0x3210dc1911095) (w 0x8fe067882116e6 0x343215cc21b116d 0x1440ea82fb0556 0xbf431f8a1f0436)) (q (w 0x229c0ea860c8583 0x287c16088b7114a 0x442160c2fd0c7e 0xcd615d800509a2) (w 0x104219ec4110251 0xaec002810f0232 0xe9e067879c86ef 0x5cc0358b750019))) (q (q (w 0x43c08c8377074e 0x46606782bb000a 0x4640948b130281 0xcd415d8005021e) (w 0x19dc1604119819e 0xaec40685010583 0x15a404c80670846 0x9f4035823b1a56)) (q (w 0x146a140998776 0x5b60b6842e86ef 0x1df423882bd0825 0x4541bb816d02f2) (w 0x38c006820b1a2a 0x45606781170776 0x95c10983650581 0xaec17e863b148a))))) (q (q (q (q (w 0x1f408a880d01d2 0x3468a82830ad2 0x3a41dd82670132 0x38c08b83350222) (w 0xaec002810f0232 0x10bc4004099819e 0x29141228d6e822b 0x32e45d98d210dfa)) (q (w 0x1afc0ea86590c76 0x10bc02886770572 0xaec2b4807d022a 0x1f8c1c583a101d2) (w 0xaec002810f0222 0x46404c816f074e 0x45c04c83a7169e 0xaec002810f0232))) (q (q (w 0x5940a0833c8133 0x456067839d074e 0x46602e86bf116d 0x1e4c51581d10371) (w 0x194402886770232 0x99c141856900fa 0xaec1968d150776 0xaac45341198256)) (q (w 0x203417e805d0c06 0x4ac1df80e90602 0x2640a6814b022a 0x14088810f066a) (w 0x5b615d80510576 0x33c130827d052d 0x15a403e816c82df 0x16c030811502de)))) (q (q (q (w 0x1408783350132 0x45408c823f0576 0xcd404c814d0296 0xaec0028111021e) (w 0xcb450d405b81d2 0x4461d383be8133 0x5cc0318061184d 0x44408b814100d6)) (q (w 0x43c02d8099074e 0x1606782bb000a 0x2faa02dc65f1049 0xbf2031c0cf0772) (w 0x33c4ff406b8a82 0x18ec0408b9a821f 0x33c1f040818d32 0x45606789ea8223))) (q (q (w 0x293208bc0cf13a1 0x33c56e4119819e 0x5be0678b3882db 0x32007c0cf001d) (w 0x33c004400d819e 0x7460678a208013 0x1df2105c0cf1045 0x33c3f3423f819e)) (q (w 0xae6067850a852f 0x2b6215ec0cf100d 0x33c5ca42c1819e 0xcf60678bea866b) (w 0x1d0a1bbc0cf1939 0x33c47d43d9819e 0xc5e067831687bb 0x1f0a1efc0cf0b61))))))) (q (q (q (q (q (q (w 0x33c09843e1819e 0x34e06780d28263 0x55a1f3c0cf1091 0x33c6bc4157819e) (w 0x11be0678cb087fb 0x1eb2238c0cf12b9 0x33c2074483819e 0x121e06786a8881f)) (q (w 0x1b7224cc0cf15a1 0x33c32944a5819e 0x13460678d7e8977 0xdf21b8c0cf06e1) (w 0x33c36f437d819e 0x13de0678bee89cb 0x362227dc0cf0c11 0x33c05144fd819e))) (q (q (w 0x142e0678d868147 0x38221dc0cf0875 0x33c0a040e1819e 0x5060718172819f) (w 0x1a0a078c0f10c65 0xf0c1df826706d6 0x3fc26445298602 0x1d7c2898c13088e)) (q (w 0x1ebc5b6856f08b2 0xbac22744478cb2 0x165c3ca88b685d7 0x3c42748cb50db6) (w 0xbb442b80ed061e 0x19645b6863b0e9e 0x3c633f88af12f2 0x5761dc8b7302b9)))) (q (q (q (w 0x113e4aa80fd07d9 0x116611f814902ed 0xcf2289c18b1111 0xa2c2478a3b0fc6) (w 0x64c0c6893d10ca 0x1aac56945138a26 0x254a2a0c3cb079a 0xfb43d1878f068a)) (q (w 0x23d433b895501fa 0x22ac1e483c70a26 0x1a8c321868c8a27 0x21022a1c3cb079a) (w 0x1fc22985a919fa 0x279422889bb0b32 0x3f41f687a30f1e 0x25541e683c9078e))) (q (q (w 0x254c455851312b2 0xb942a043ed901a 0x15061f682e58d56 0x24f4420818f1155) (w 0x1cac30b828b051a 0x15044938225190e 0x144c1f685ef05da 0x15061728926831f)) (q (w 0x1a8c4a9880f1375 0xf241e389ed12c2 0x63c2a084530bde 0x22aa0c7c51307da) (w 0xf1c4a983ed868a 0x167c3ea87910792 0x23d40ea83c7079a 0x63e2898959031e))))) (q (q (q (q (w 0x144e1e683c71579 0x22aa2a0c54b007d 0xfb22a3c93d0326 0x257a2a6c3c9078e) (w 0x196c27186a30a22 0x26f422e878f0896 0x25841e583c9078e 0x254c4aa85470036)) (q (w 0x144a2a7c18f12b6 0x15344ac878d160e 0x150c40645138d02 0x19b44af851312c2) (w 0x23d42a389530a9e 0x249c172880c8a27 0x113c45542e58a26 0x1e8c3c783ec8a27))) (q (q (w 0xf241e382e50a26 0xf1c34242e591ea 0xb944a943cb8796 0xfb63c789bc85cb) (w 0x254c1e483c70cb6 0x26f22a1c18f12b6 0x1f443d245478f22 0xf1c2a1819512be)) (q (w 0x256c4ac83cd0792 0x257a2a1c953031e 0x1e3458387a50cda 0xf341e483c7137a) (w 0x254c0c7895b12b2 0xf241e385468a9b 0x151e4a9818f12b6 0x11443c68a330a25)))) (q (q (q (w 0xb941e489f500ee 0x7342a6854312a6 0xf342a387d50b3e 0x1e8a172c959078e) (w 0xf1c455844f07da 0x19dc0c7895b0792 0x257a0c7c95305ca 0x10d448742e58cde)) (q (w 0xa1c13143ed831e 0x144e68183ac889f 0x19bc4aa83cb12bd 0xf2e0c7890f0cf6) (w 0x17844ad8a0705c9 0xf341e38c8713da 0x249c0c7890f12a6 0xfb435189610d56))) (q (q (w 0x1e3451983ca85cb 0x254c17288f5068a 0x17bc45583c9078e 0xf2a172c3ed12b2) (w 0x19e4172865916da 0x6b20c7c18f121e 0x7a468381b102a2 0x24940c987328363)) (q (w 0x78c22742e58d56 0xd16098861483c7 0x1e443f4845d0189 0x84c12d87390e62) (w 0x1ef43368bc318e2 0x17bc1c1856903aa 0x31635189ab0daa 0xe0c2b488bf011e)))))) (q (q (q (q (q (w 0x248c33b86d50bde 0xf1e35189730d46 0x22fc1e4c14f15e5 0xf2e35182fd0daa) (w 0x1e644a843c7878e 0x2bcc6b183cd8326 0x17bc36a871d0cda 0x1a8c45f86a30cee)) (q (w 0x344a1e3c67b078e 0x1aac3518193141e 0xd921f6c6a3117e 0xf2e36a83ed0796) (w 0x1b5435183c905f9 0x6341e688788793 0x88417e83c90aaa 0x22fc35186d50796))) (q (q (w 0x27543de43c98d46 0x272c2c885ef00d6 0x342c3f2406b960e 0x19dc4d543cd9372) (w 0x1a8c1e3806b07db 0x1cd433688330792 0xf1e0ea83ec80d7 0x15a433d892300d6)) (q (w 0x1b541e586a3044a 0x19ec1e3892280d7 0xf2c35182250ad2 0x2bbc4b943c78daa) (w 0x84c03583c704b6 0x1b5435182250ad2 0x644429406b8796 0xb8c16143c78d46)))) (q (q (q (w 0x2de408b810b0062 0x2bcc43c8951029e 0x1a8c36a818d0326 0xbf4035841d0cf6) (w 0x3121e3c3c7000e 0x10141fb84030c1e 0x63443c816d0cee 0xf1c5128151092e)) (q (w 0x8a433d8923011e 0x107436a82250ad2 0x1ac4b983cb0baa 0x1a8c45f86a305fa) (w 0xf5c1fb84d880d7 0x1362062c6270cce 0x31408c820b0806 0x232c1018497015e))) (q (q (w 0x1aac142851904c6 0x302403a8677032a 0x1ac2be869b0cbe 0xfc57140af85fa) (w 0x1fc41e80af07ce 0x302432f80771b16 0x1aac453806b0afa 0x55401f8524815f)) (q (w 0x98413185d503e6 0x31632f806b05fa 0x31414481891965 0x1aac32f8885114e) (w 0x175401f8b64818b 0xa1428c82611196 0x362c03f883d018a 0xbf433d8677015e))))) (q (q (q (q (w 0x229c32f807700d6 0x347c2b4403f8d56 0xfe01f807f8d56 0x2be469808f0ec9) (w 0x234c3b28baf1561 0x147418a40c580ee 0xfcc31384d90baa 0xbf42b3806b07ae)) (q (w 0x171c1a885bc82ab 0x16ac53a89c50fd2 0x1d6c4b5896d19aa 0x22f42d5880a8313) (w 0x62404788b71172 0x1f403b85e10bda 0x944fa856906be 0x136403a83e3005a))) (q (q (w 0x5540b78335186a 0x107420a8077097e 0x17bc603866d0cf6 0x159c062806b0cee) (w 0x2aa0aac2fd007e 0x5be01781ef03fe 0xcc4e788390011 0x1dc2b4807d02de)) (q (w 0xf9c3228c168067 0x175403a80330d8a 0x133c2668667186a 0x1dc2b380c502aa) (w 0x19b433d82fd083a 0xfc33b85ef180e 0xbf4035854100d6 0x306c0f685ee8067)))) (q (q (q (w 0x5ba03ac9f5175e 0x70416187b309de 0x17bc2eb867b03de 0x1d42b4807d00d6) (w 0xfc01982fd15b6 0x19dc011802d00ee 0x134c1f982c0805b 0x44424582c0818b)) (q (w 0x209c062802f006a 0x1ac01686770bde 0x2b6c03a856900fa 0x1dc01f803305fa) (w 0x2b6c03a8569015e 0x1dc17e803f0066 0x234c4fa8ab0805b 0xbe03b8765035a))) (q (q (w 0xbf401785410acd 0x634645402f80d6 0x232c0838033914e 0xbe016802f0d56) (w 0x355a01ac2df0585 0xbc08582fd029e 0x135c291403f805a 0x150401682fd007e)) (q (w 0x42c019806b05fa 0xb6355802d005e 0x108c03f822715d9 0x1202017c2fd005a) (w 0xbc11481530f42 0x1ac17e802d0846 0x2b945a183e6805b 0x23f2017c2250d8a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc6a64033891a 0x32342898346807f 0x1d60df81c11836 0x20845b98b6f11d9) (w 0x2be0c688be80ff 0x63c04680870dcd 0x17e02f8b7a818b 0x2a9a0aac5ab0af5)) (q (w 0x143c28a804703f2 0x139c26f8ab50ac2 0x237a0b7c18f08f6 0x6260d281ab179e) (w 0x13420d6c5591069 0x63c40d405f80be 0x21340c888b883db 0x360c3c88c2483df))) (q (q (w 0xe4c11086c283e7 0x225c0c588b883f3 0x89e037817283ff 0xeea131c36b06a5) (w 0x442160c25f1492 0x8fc291885d0922 0x22e414e805c85bf 0xd460c786ec853b)) (q (w 0x1bca001c18f0005 0x63c37a435f831e 0xf260c783d2878f 0x1c7a1e5c18f0ee9) (w 0x63c37343d3831e 0xfb60c786ea87c7 0x23ca202c18f144d 0x63c59b441d831e)))) (q (q (q (w 0x12060c7867c889f 0x1592245c18f1985 0x63c6824491831e 0x9ae0c7826a897f) (w 0x2c42266c18f0c95 0x63c2f544cf831e 0x134e0c78b2489a3 0x1af20a2c18f0289)) (q (w 0x63c3bc44d7831e 0x143e0c785ce89df 0x15c2289c18f0f9d 0x63c138451d831e) (w 0x3ce0c780f284e3 0x12073c18f01cd 0x13fc1ff40058016 0x18e3f18062831f))) (q (q (w 0x16720fcc1c503f1 0xd0c12b43ff8cda 0x24942f8890c8687 0x17140c88c468a87) (w 0x1fe03f88788a8f 0x64c0c6885312a2 0x153645f8d130322 0x15e22a7c2fd0c59)) (q (w 0x210a2aac30b0c46 0x1341aa4559812a 0x50427d404d86a6 0x25c4187886689f7) (w 0x16fc1068a768ab7 0xf0451d836b0672 0x117c418829b0786 0x286440e857308a6))))) (q (q (q (q (w 0x12f443986590c5a 0x21ac298869504ba 0xa246b5433990f2 0x264132425d84ba) (w 0x9966b5848f16e6 0x2dcc1dc87e31abd 0xe741cc8d5e88bf 0x158604a8a888733)) (q (w 0x158e45f819312a1 0xcce19982970251 0x111c02886790ee5 0x1c23385cb09c6) (w 0x4f44a288cd0d4a 0x8fc29344479152 0x3652293c3d70292 0x2c44b7856580d2))) (q (q (w 0x1cbc2b08c791796 0x365c27188868163 0x170400e85630f2a 0xccc23386771a4a) (w 0x31e401d846901ca 0x159e5e5872f050e 0x1154327889f056d 0x182c1b98363058e)) (q (w 0x111c29885cb0c6a 0x149c66e8709058a 0x2ca4028849300ea 0x8442b18301064a) (w 0x138c0fa85fd1816 0x11a4072833308ce 0x2f2c1438c790076 0xfa42b08093012a)))) (q (q (q (w 0x34e400e872f160a 0x241c12340758ace 0x7440828a3f01a2 0x3940948d810966) (w 0x8041068074820b 0x70404a8561020a 0x31e45e5803b08d2 0x124203ac72f050e)) (q (w 0x2db444f8d711652 0x172c32c860b0f22 0x4a61f484e30d4e 0x6be0e881af1815) (w 0x114c02881291609 0x2b34059872319ba 0x158c19984670942 0x31e423480e5035e))) (q (q (w 0xa1c5e5872f0076 0x116452e83a88167 0xf5c14381bf0382 0x6fc2128074837f) (w 0x24c2b081050402 0x3940d781c1012a 0xa1c63c803b08d2 0x34e203acbcb0e5e)) (q (w 0x7403a81e30166 0x42c2b280aa80eb 0x13c428581230ac2 0xec23480e500ea) (w 0x1cbc1438c791796 0x1cbc09880b080eb 0x4c420481108157 0x31e401d846900ea)))))) (q (q (q (q (q (w 0x1d6143872f1796 0x2b9c058c56d0ed5 0x1962059c18102fe 0x13a2082c3e91612) (w 0x15a20d7c8731ab2 0x4f449241bf844a 0x14c436b41d19286 0x9fc13e872e83c7)) (q (w 0x2e4c077815c8403 0x1f8c1e082890402 0x42c01882e282bb 0x2ae14680aa8403) (w 0x83643b818d1179 0x32a112cadf1005 0x89417e865f029e 0x2ca40578a1700f2))) (q (q (w 0xc3c6ab818d075e 0x28a03cc2bb00a2 0x1e440640a3829e 0x1e60c6820d0816) (w 0x2ef4106ca1f0c7d 0x9fe6b38c7a844b 0xaac2f884c30c05 0xade19d805a850f)) (q (w 0x9fe4108c6104fd 0x63403c8d6b1aae 0xdd410b827080f3 0x18ec2f88359148a) (w 0x1441d780f30172 0xde42f842718576 0x1441d780f304e2 0x34aa079c13d0576)))) (q (q (q (w 0x1d5a138c2bb1526 0x21e409e82ab0a62 0xdac1c583a110c2 0x1e42868d6a85c7) (w 0x34dc1e58d168667 0x179415384ed09d6 0xba459488090fee 0x18b431f81e30a3a)) (q (w 0x20bc43988790c86 0xc0419981d7096a 0x203417e885910da 0x1440cb886b10ee) (w 0x9c466581f50576 0x35ac03c8d570cda 0x9c466582950776 0x21dc40682e31ad6))) (q (q (w 0x21ac6ab88570cda 0xaec0288079032e 0xc342f2875c83eb 0x14c428e8cbd03c6) (w 0x21b41d78b5510f2 0x9e4439815f10b2 0x1446ab885705c6 0x21cc2b480f30576)) (q (w 0x21b41dd82790512 0xb8c0af8d6b10b2 0xaec0288d5710ae 0x29140b4887881e7) (w 0x18b431d851d0fd2 0xccc0eb84b510e6 0x7d416480f30602 0x21dc40682fd05c6))))) (q (q (q (q (w 0x35ac6ab88570cda 0x21ac42c82bb00a2 0x1bba03cc079032e 0x85c31583e30b0e) (w 0x3ce0d382ab042a 0x133a0b4c30f1651 0xd543608215042e 0x225a0cbc63b0dfe)) (q (w 0x1720fac89d059a 0x172138c0b91a3e 0xa6c5fb4279899a 0x5f415b429587b2) (w 0xc042b481d514c2 0xaac14a83c3067a 0xe2c1d0865f177e 0x208415d805106d6))) (q (q (w 0x2efc0ea8224852b 0x1b0c2b483010cbe 0xf6414a8cf9077e 0x20845b7878717da) (w 0x19dc4068b730afa 0x89603c82bb00a2 0xa564f3818b17d9 0x89403c8d1519f6)) (q (w 0xb8e1bd880c856f 0xc6c6a28d13018e 0xcb41988295117a 0xba6112887b00f2) (w 0xc3e174828f0785 0x8946568bd70755 0xba6174830f056e 0xc3e6bb8a8d0bdd)))) (q (q (q (w 0x89414a8b6f00f1 0x1e445488a8e8637 0x222c2f8865902fe 0x1854229818b018e) (w 0xaec02882e906d6 0x8941248389051e 0xadc18d839f00d6 0x62c33681f48493)) (q (w 0xc6c1cf82e9044a 0x9264068249056e 0x1f4a147cb6f0529 0xade03c8249064e) (w 0x344c33682cd1019 0xadc0ff82490736 0xc9c1df82250316 0x22f20ffc0790492))) (q (q (w 0x344a15bc66d05c6 0x21ec45382b717ae 0x1e4124832703fe 0x2e7431541ff844a) (w 0x30440ff42259a8e 0x7fe03c8249064e 0x74c37784d104f1 0x96410b8215039e)) (q (w 0x92631d8a4504ae 0x7fc5c98b7300f1 0x129401b800884f3 0x1400840378216) (w 0x7fc5c98079020e 0xcb40778c58800b 0x4fa077cb93073a 0xade01b89630486))))))) (q (q (q (q (q (q (w 0xcb409082090775 0x142c35b816c859b 0x35c166800f00e2 0x15415b80050022) (w 0x2e4c03c817702f6 0x104202ac27903fe 0x2e4c02a8371065a 0x104215bc07903fe)) (q (w 0xadc00883a7019e 0x2e4c02a839d006e 0xade03c827903fe 0x1415b80ef0241) (w 0x1e402a839d006e 0x15613c81ff1726 0x2e4c0a681490021 0x5d402c83dc856f))) (q (q (w 0x14ec0908041056e 0xe7401b800501de 0x9e40ff8b9300f2 0x2a54088404180aa) (w 0x45c0918039004a 0xadc085803700e2 0x154020817702f6 0x9e40ff8b9300f2)) (q (w 0x13cc0858af8804b 0x4441b80ce8073 0x101c26c84970782 0xadc207812301de) (w 0x15242798039000a 0x7fc5c98079047e 0x92c21d4041804a 0x5cc40683ff093e)))) (q (q (q (w 0x101c1d0868909b2 0xf541eb84f30aa2 0x14ac328857280ab 0x2004221862d0f72) (w 0x4946bd840f09b6 0x10c15c832d0412 0x2e4c03c851700aa 0x104012827903fe)) (q (w 0x9945c94043800a 0x2ca425e897280ab 0x1540f7880d05fa 0x136c27986550572) (w 0x48409183010662 0x2e4c03c80050086 0x104012852b03fe 0x258c0fc880c8087))) (q (q (w 0x10415d824302e6 0x2e4c13c8037073a 0x16603c804303fe 0x19dc3fe8d370435) (w 0xc040f7862d1012 0x104406864305fa 0x9401c82b90a9a 0x1641dd83310caa)) (q (w 0x9e40218037073a 0x1c60ff80791726 0x190c03887b50611 0xcc432a880d05fa) (w 0x153402c83bb0602 0xdc01c839d0572 0x9429580410086 0x9e40ff8b9300f2))))) (q (q (q (q (w 0x240068010804b 0xe60ff8054806f 0x1064298191117d 0x1603c810b0009) (w 0xe9a021c41f07b9 0x441e183bf0412 0x7fc5c9802501be 0x1603c8005024e)) (q (w 0x4601b839d077d 0x37c13c800518ba 0x7fc5c98079004a 0x193c1ba82d6800b) (w 0x9406f801080b3 0x1e40ff8b9304f2 0x134c18280588023 0x18fc41a883d0492))) (q (q (w 0x291412b81a704b2 0x64427c40598c76 0x160c03e86bf00b2 0x1954133862d1012) (w 0xf0c358854709b6 0x19b400282bb00a2 0x2e4c5af802501ba 0x443f1856903fe)) (q (w 0x12645fb400580f2 0x1ac401c857d0782 0x2e4c03c800501de 0xa7c1ff400583fe) (w 0xe4196815d0782 0xe841df80e504f2 0x7fc00280411726 0x3522002c079004a)))) (q (q (q (w 0x80409384130cda 0xc4279867b07e6 0x31e4397810b047e 0x10e2008c0051796) (w 0x291412b82130afa 0x20340a7865f0c76 0x15a405a826700ee 0x45c03780ad012a)) (q (w 0x1cbc5e5803118f2 0x29cc63c4025800a 0x2c8c0504039800a 0x29e40bc80e30072) (w 0x45c03780b5004a 0x1cbc0188c790022 0x2a62008c0051796 0x1b4088800907e6))) (q (q (w 0x19ec19b402580de 0xe605a866d040e 0x48c09380e5004a 0x42c01880110402) (w 0x145e58c790e5e 0x80401c81268023 0x1cbc08580050062 0xe60028bcb000a)) (q (w 0x9202cc0051795 0x804093812301ca 0x164085872f0062 0x1463c80050072) (w 0x14417e86be804b 0x19dc33d880d1a72 0x1dc04a82670ad2 0xc403780ad016a)))))) (q (q (q (q (q (w 0x1408b8c790e5e 0x145e580250022 0x96002872e8023 0x1401280311795) (w 0x9d4016873a804b 0x15a402981d503e2 0xcdc2d582070a32 0x2034336805108ce)) (q (w 0x49c10084530cf6 0x39409886771a72 0x2f2c012810b0246 0x44002872f18f2) (w 0x48c07281311ae6 0x31e45e580250216 0x9600880050e5e 0x10fc08a857d0bad))) (q (q (w 0x2f2c01284f1022e 0x34e2008c0050022 0x52429040258cee 0x10bc6ca402d892e) (w 0x1463c8011005a 0x9635f8024805b 0x2d42b4807704ce 0x1a409880ab015a)) (q (w 0xf463c80111b2a 0xe6002872f1796 0x14a012c0050049 0x2d6c033407184ea) (w 0x1c4012807717be 0x143978c7900d2 0xd4c1b584fa804b 0x15a41ab821300ae)))) (q (q (q (w 0x1bfc01c8d73004a 0x1a466e82ab0c76 0xf463c80111b2a 0x96002872f1796) (w 0x1514012867b00a1 0x534016880d047e 0x1463c80111b2a 0x8fc08b8c2c804b)) (q (w 0x9401cc10701be 0x31e45e5802d0a92 0x1532012c0050e5e 0x31e424b81491a22) (w 0x152c292402d800a 0xb46ca814d0ac6 0x1463c8011004a 0xb42118d94804b))) (q (q (w 0x15e01280050022 0x91a01cc5490071 0x36c01c817705b6 0x108c6ca80df092e) (w 0x1cbc63c8bcb0022 0x15c12686b1000a 0x440028c79004a 0xe619084d8804b)) (q (w 0x10f4220898d093d 0x35c27e405787b6 0x441904067935e 0x35c24f40718806) (w 0xc2c18f405780ae 0x19dc40680510c4e 0x13d423384db0cf6 0x13c439781310416))))) (q (q (q (q (w 0x145e58117087e 0x15a4049884280ef 0x119c50281cd03aa 0x1d3c33b866d1a72) (w 0x14440682ab0c76 0x1e6002872f0cf6 0xc2c26c80e900b5 0x19b42368467093e)) (q (w 0x14463c8025101a 0x446ca80790cf6 0x1466e807100ee 0x123402b811080b7) (w 0x26bc26c803d101a 0x1c403b805b020e 0x1cbc63c8bcb004a 0x35c01c4057800a))) (q (q (w 0x29c088843d02ea 0x41c00889af185a 0x150c406403981be 0x11040bd836b0cf6) (w 0x37c01c81170416 0x940e88c791796 0x1402b872f1152 0x1b4407184608073)) (q (w 0x150c2b1836b02b2 0x31e425e867b0a62 0x22a401281d10e12 0x145e584f509b6) (w 0x15741de8d3880b7 0x35440308c4304ce 0x2f2c0ac8d6d023a 0x1863978c7900d2)))) (q (q (q (w 0x1bf41178829099d 0x1b0415081fb05e2 0x1ba402886590d22 0x119c69c80c90b56) (w 0x16c030836b0f2a 0x7444a28cdd08a6 0x4c44a588a9004a 0x36540228b0500ae)) (q (w 0x136c39780110072 0x10fc27a84670416 0x1160028bcb022e 0x84c2b4809314b5) (w 0xd6433b805309b2 0x19ec028880d093e 0xe46ca804500e2 0x74466e872f0022))) (q (q (w 0x1402b88a9004a 0x1a456181728073 0x116002872f18f2 0x1146ca848d02d9) (w 0x17bc33d854306d6 0x940e8801107ee 0x3941ed83d71152 0x19dc0028c791796)) (q (w 0xe602b8039101a 0x10846ca8cef1761 0x17842eb89e10bb2 0x4469b830103c6) (w 0x1c2463c85ef00b2 0x34e4012854f1012 0x11600284670c86 0x1146b98b4109a9)))))))) (q (q (q (q (q (q (w 0x78c2f085ef0072 0x9438484670ac6 0xa4c63a4045800a 0x16a46b98613051a) (w 0x11426d85a11022 0x190c39785ef0072 0x158c23381e30bc2 0x1c2469c854f1012)) (q (w 0x136201cc005004a 0x365467783f700ce 0x27842ec842107aa 0x1cbc63c80110bae) (w 0x17845a34045800a 0x119c2f785ab008a 0x2c1469c854f0fd2 0x9402c80050072))) (q (q (w 0x2c82022c0051ae6 0x14e2f780270ce2 0x45c15c85f30c4d 0x14c02284f109e6) (w 0x940028c790072 0x96336880d00b2 0x9201cc6430b41 0x20fc2b440258cee)) (q (w 0x14e1468568808b 0x1a9c01684771b29 0xb9463c8cdd058a 0x960088005004a) (w 0xb6071838f02e5 0x356c02bc2c306cd 0x23046ca814b043e 0x440e2806d0726)))) (q (q (q (w 0x1cbc63c8bcb004a 0x15a02cc80d000a 0x16e012802d0cf6 0x30bc38485e103c5) (w 0x13d408b84670086 0x2f2c0a5880d09e6 0x31e401283970ac6 0xc544064043800a)) (q (w 0x1463c814b0016 0x4344e04061804a 0x1cbc02c800d00c2 0x16c02180051796) (w 0x52c016880d0016 0x140128bcb18f2 0x34a005c0250452 0x3c01d8d85040e))) (q (q (w 0x41c06f802d02ea 0x440058d95028e 0x1cbc63c8bcb004a 0xca005c059000a) (w 0xec088800f056a 0x51c08380df185a 0x1bc6ca81170a16 0x1cbc02c800b00d2)) (q (w 0x440028bcb18f2 0x8d42df4005804a 0x16f42e381b70ade 0x19342c9841d0796) (w 0x363435c85bc8017 0xc142d0800b08ca 0x29443f48809061a 0x138c32b862d0db6))))) (q (q (q (q (w 0x85417783528017 0x13bc06286ef04de 0xed418383030762 0x1e1420d4011948a) (w 0x46c1e4402586a2 0xc6438a875306f2 0xb3c16885d2805b 0x13743fd402d805a)) (q (w 0x15a2019c4790c92 0x7dc12a404384ee 0xa042b4405983f6 0x1864da856880b7) (w 0x19e0e8876b1285 0x75424285f505f5 0x1be573898e80d3 0x68a017c02f0ad1))) (q (q (w 0x1c660983c717ba 0x287c5198555098d 0x143c59440779396 0x22b420088b080f3) (w 0xfa049c8af116e 0x17201fc2bb04fa 0x1c9c1f680850272 0xbdc17d830d03ba)) (q (w 0x28631d874f0556 0x1ba053c32b153d 0x28cc3318a3300ee 0x1de5bd8bec80df) (w 0xa2055c0fd0c19 0x5fc45440298502 0xaac1ac83530766 0x69c0d2825a819f)))) (q (q (q (w 0xde007803681a7 0x30ea06bc5ab0015 0x1f3206dc4370746 0x15a206ec577078e) (w 0xfd44b240e584c2 0x41e2c1899c81df 0x42e2fc8ae31935 0x14ac3b586770039)) (q (w 0x17b402f891b0216 0xb6411c8384821b 0x105c086856303c6 0x119c23d813d0a2a) (w 0x1400e870919ba 0x1d6463c85fd0b22 0x43617e8b1f0f56 0xb6434685050ac5))) (q (q (w 0x14ac1e387cd0396 0x914380813b01f6 0x3374233847b01ea 0x1eac2c88005003a) (w 0x19645b686fd163e 0x4342b4808f01a6 0x1c2417e863b148a 0x42c390410d8f2a)) (q (w 0x434582410b8bda 0x2cc29682ea821b 0x3d4002801d08ba 0x743d7863b0e2e) (w 0x19643c88b6d000a 0x233417e893f00ce 0x250c002801d128a 0x1e5408681931296)))))) (q (q (q (q (w 0x139425783348167 0x1ca45008d290222 0x4561af872c821b 0x66c26384df03d9) (w 0x4e409a852308ea 0x2db437e89050256 0x115c30e41178cb2 0x1bf448281170256)) (q (w 0x186a08dc6590f22 0x11e4263411d8062 0x20745b684d701d2 0x19a432c8d8d063a) (w 0x12f44a281e717ea 0x135a091c64309c6 0x190c3348d8d103a 0x3f41558033024b))) (q (q (w 0x11ac1d2812300a2 0xfe401e89511ae6 0x14ac11f854b097a 0x138c3978bcb128a) (w 0x48e49f8005003a 0xf3c1e8853d0249 0x17e43c08bf4824b 0x45c050412796f6)) (q (w 0x1edc09283eb08fe 0xaac07e84e30c16 0x14409389510c86 0x742c885fd0cf2) (w 0x1cbc4a288cd000a 0x31e41728123127e 0x2cc0c98925129e 0x147c08e8d94822f)))) (q (w 0x3a420a83c516ca 0x23345ef811b089a 0x1e443978bcb128a 0x1400e893f0cb2) (w 0x237 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986393881107906624),(1,1805962143481282566),(2,215),(4,98967590600839),(5,2535603294400219911713015357431842),(6,98967590600843),(7,98967590600851),(8,4828538750407487981147098661992114235684175890),(10,126456119214201),(12,1139540460714762354),(13,139102583791803),(14,1753174),(16,412439344547089440561368749610893110755334),(18,27203635184217025241235462),(19,16980517085),(20,8892366574258851537069),(21,102816082485383),(22,284361177901150928708463586427850845830992658564399128),(23,102814673125422),(25,37783433386472938448240662),(26,9335043393282626437235),(27,98967590600848),(28,13872514559911175979096),(31,126456790638765),(32,16912613500),(33,1121502420356177966),(34,1085460978416574510),(38,11585104750433446281227),(40,1490998),(41,132503030603822),(42,16174817424),(43,465521978768795551508016021619),(44,1360118426701742121),(45,132503030833198),(46,549456198714441742),(47,139104396001498),(48,106115422855214),(49,7121253957153582194841),(50,139104932995150),(51,539799892430474062016878739487),(52,59489240974877389944358554225391034390),(53,138552894513267),(55,69955653855569445169670854628402978838),(56,267897818463995669771183510737937690523095091420151814),(58,132504037482665),(59,9335137989765052563486),(60,170161456641863750590502144784541065601058),(61,102816082436126),(62,9664061455),(63,9298028294199091101720),(64,69519949891269427594649642),(73,8486484176280622923806),(76,132504104542361),(77,104576695600647841765384221),(80,11145299336279483897037562868493907869014165700614),(81,986394433816862834),(82,16980517037),(83,9187451425743208390806),(84,16980091053),(85,93695994163116321102151711),(87,16912449561),(88,517963990900072474),(89,9150625511933514039327),(92,302092128379910232181995421718),(96,2028471242300489109506482273075206),(98,14351922699557398528015),(99,12483526714),(100,1117024664419754118),(101,66497856896849515814010995),(102,93698613726890970654892070),(103,6369152021398190614270759066222607),(105,166029410197518),(107,2535603294400219907209415730061346),(109,1139543209023873138),(110,4206303523861793161222),(112,65289115477105685801607303),(114,96768432914478),(115,68623768606604394096004108801540743202),(117,139104395854000),(118,117659959230487),(119,138553095839822),(120,64683139709086749650509854),(121,4125803938632862960797150828309796983362699270),(122,7018560560293046684669151216394259),(124,103366958025213128301256783),(129,31131869222130632009891854),(130,4501469472580807770126),(131,206724829847640),(133,5132063720829256202814043997839475),(134,76473708761173773769719923),(135,132506319429812),(136,14228750536),(138,1346594981489491974),(139,74962293187187616357703711),(140,139103053766856),(141,20098089706258943681496282245476527847737697624095),(143,1585329197416120397),(145,314457631400653818170788484233964730933279),(146,2535603294400293734718107214782523),(148,2765553771718065055210284061900426859281604663),(150,1342132616232787978),(151,869297544567668850),(152,132505379938449),(153,1139543209829433519),(159,106115422879901),(160,6936791009569344266380),(162,222846737750257574251306500102),(170,13872496541113814548536),(171,8043622688235273388188),(173,9150548897955907354646),(176,103366643654795),(177,869297544567799922),(180,4612231017210124361753),(181,1482896),(183,258938448263633569249675328956752809397218535773716486),(193,623959260669667791305999507473),(194,1288046537603203086),(195,1116995523670302840),(196,1612415116274950179),(199,517963990832963606),(202,16711630971),(203,2474701577789425125520500542619654),(204,119857237147679),(205,549486988798509078),(206,12886147216),(207,138550948356197),(208,1135033564565299302),(214,100950619064033360115785758),(215,846823530906563873359207784503),(216,8338914712451731021991),(217,69823509705430319588581514),(218,1121502422637977753),(219,14905419600110310195234),(220,1080983769819603056),(221,1135039057291722886),(222,99515601338502),(223,12550758446),(225,1855545175863590960),(227,1135043459901522009),(228,119856431841311),(229,23757373539),(232,8043645209524696244251),(235,12483493946),(237,36876702119267169246715969),(238,10847144907794660253702),(239,1085468127255675049),(243,8892371075658583056529),(245,100617059360889),(247,16107307120),(248,614090803521092526210875400239),(249,58032940707387591113433119),(250,9298276037809067155484),(258,8597218666330316988586),(262,2547834),(263,96218878509087),(268,1342104577746755594),(270,131954280898624),(273,1292558934397468686),(274,276895188130699708120642665509094909456633618684543010),(275,7564011833272860573841),(277,139104932995265),(284,11585104777371481120794),(286,136352328024184),(287,121510733349021),(302,97318524354584),(305,11585406525693340565546),(309,14942074387581001416719),(312,460550571094658569225608839190),(317,2271877482961575959455378239143952),(319,1121502420624613406),(323,58335172319906239241994262),(327,7121253954953283838097),(328,11806425149670160793647),(330,98967590600860),(331,136903761952921),(334,8854986656110929461270),(340,36876037883342183842832395),(343,11289920815357093109778),(344,529893348547294927373883531294),(345,8080637785668265795699),(349,1581239),(350,98968060395688),(351,247723820377620494),(352,6369154516018870414313638207119410),(355,563009333223759931),(361,9334921792242651897886),(362,1139543209292456105),(367,66196584731170742476103795),(370,105565599522931),(371,1139531664957284466),(373,55497297290311987246705503494408912910),(377,132502896615590),(382,14630740083),(391,626470504780315178158366466163),(394,6899902032168378056819),(395,72845861093901949281116299),(398,6752323568832181616776),(401,1135039062660849834),(412,623996741244247920396326264856),(414,810744701695393960),(416,1085494517279621265),(417,91276150149420264703877134),(418,1085497266796888209),(419,6899870498173819601010),(424,1787947744971800582),(428,4501523500381562552346),(429,911198831170329078187952701488),(430,67133519155190026994457133300167573543),(431,1823976541990764550),(433,549474892694093872),(443,842273747646120104),(445,563016481592795165),(446,9298194947179332100238),(448,76170813119880326979903527),(449,1135039062660833455),(458,1139535512979595432),(460,7121294485150973952016),(466,8892267487368790024328),(475,37783175023969513712836634),(476,106114617548957),(483,1841990940500246534),(486,2515318405289232470214283121492002),(489,1769969634775760968),(492,98967590625448),(494,986399382491603098),(495,1085473625149415595),(496,76473745654671269923790993),(499,810744151738220686),(502,1769933346462318598),(503,12027664488512367419398),(504,129757540073547),(510,9187347845152077373612),(512,4243215057748501389391),(514,309519165997517732022256468002),(517,136349643120670),(518,1117020815256895700),(531,4501550551669362319416),(534,13245271208861257801798),(535,120960977182859),(538,1499250),(546,138554573168781),(548,1099002567986659442),(549,26599578134329822517215302),(551,15089702383366206349318),(552,1504245711217672206),(557,15504007282),(559,7121231428708608376848),(563,16644571256),(567,8080516178031825715357),(568,132504104689839),(569,13577348635934797389872),(576,7626493056676983223126425174900808),(577,106115490021547),(578,108202661326189092844003375),(579,72844680538322124993282214),(580,12470512453668838203410),(581,511805451490984386646572047264783700131874),(583,132504104575133),(584,465561775529117575924051373723523234783266),(586,11142342353119804121105),(588,869298093652418713),(589,76169411027715291604025498),(590,963886882650996851),(593,846853145309220564801958363154),(594,869296444452053127),(596,15235178610),(598,1139547058120007795),(602,1085473625619013777),(604,134705409843314),(605,1085466478256726191),(606,549501283120906319),(607,1837537374155546696),(608,1585317102519705677),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(613,1540278906820018198),(616,14351832620417824284678),(631,71946493673768975580257750110984880142),(635,106115490013355),(640,106115422855322),(644,1139516821147566234),(648,2039922),(649,1747451637243011144),(650,12765696388194831515674),(660,7708226831591831832912248888459321),(663,1067421837338091579),(665,12470525977662262501394),(666,139104664330354),(667,1585335794150318160),(672,139103053766771),(681,1139543212715114672),(683,1558314196654440474),(684,1085463728604979335),(685,1116976275706552375),(687,465523393786755840861655188370248951742470),(689,16913006716),(692,1425454),(693,1139531115805499549),(697,193520221225040),(699,23757471843),(700,1693419988130136120),(701,1693419987324829752),(706,33853944681719847509622818),(714,842269348726972551),(723,1657386792527724592),(732,13282160193960348811304),(733,891425031574052344718489354278),(734,1657386792527921232),(735,14020088513050138345532),(737,138550948356174),(741,563016479982411856),(744,14020088513050675347516),(750,1117019165787865203),(753,1657386792259289136),(759,15436898419),(760,517946946456313882),(764,1139543211641249949),(767,12618117938602933084182),(768,13872496542212319518776),(769,549469944556175382),(770,4501550537372489629721),(771,3394597274163891191830),(773,4501401918585793077279),(780,1666451723256750181),(783,684613669787197518),(788,13577312604387119996975),(790,3383418),(792,864791192133902366),(794,549505682778030136),(796,931039717331005828323848421448),(797,3539066),(798,76171182059276399673557106),(799,3440762),(808,16107307089),(810,16644178040),(811,3407994),(812,3506298),(813,3473530),(814,12618608874393092939858),(815,102265118482547),(816,1139540462795399282),(818,96218878451854),(820,27716902971),(825,990912325082046578),(826,6899902034917157068915),(832,139103724642491),(835,37783396492999086022819928),(837,16624574865262352122691598),(838,549502933931933778),(840,549472143847866394),(841,103367400792108542871592982),(842,1135026963066347544),(843,102815478431790),(844,549465545972727846),(846,75264524574524632911257745),(855,14610379820359375077434),(857,12322934004626561294410),(863,4501469454986541129742),(864,549472143847800858),(865,6936818044912748806259),(873,36573843430029008950460454),(876,14020088513050675347485),(877,549505681972723768),(880,14020088505352482938909),(881,1017933926671949939),(882,102816283836462),(888,2312442300355490579888528234397714),(892,31435871731116696058249230),(893,1400676665629884454),(894,3514655),(895,3547451),(899,14499591230488700059682),(900,14631305306),(904,1080969475833340048),(905,1010262439420710375717817466898),(907,3547423),(909,108208011521560239841525790),(910,132506319282349),(912,76473708761177622731669619),(913,824254950418817166),(914,1139516821147631770),(919,1573008),(921,102262836715550),(923,4501469454986473979918),(925,34155991687194967395319822),(930,3383607),(931,4501469473131100495894),(935,3547447),(936,136905372475561),(940,3416379),(945,1135043453391888462),(950,842273747041992818),(951,3252579),(953,9150620994039631102016),(957,562985691509047338),(961,8782719166170007879066882278883383),(963,1035926881885814886),(965,1135039062661112010),(967,3481935),(968,3514703),(969,119859250684024),(970,1892466),(971,2474709017520099769701938954944518),(980,1134990677236408344),(981,3416411),(983,3514715),(984,981886983817388059),(987,549502933931802674),(989,26297162157915291007500302),(990,1135039055748030576),(991,9334894774494520754291),(992,11437526317883373985814),(995,8080637785666051260531),(996,1139531664151781490),(1001,132504104665233),(1007,138553095594014),(1009,106114617516185),(1014,1139540462862344349),(1015,299616552525258930575983132742),(1019,3449203),(1023,136902151110809),(1026,465521976554898002045987151959),(1030,1761394),(1036,1139531114798768285),(1044,10551893411576601034759),(1045,9335043388333347782801),(1046,1504264403250921486),(1058,824251650810216583),(1069,14020592953043184468084),(1070,990912328907726963),(1076,869297543762387097),(1080,15436284006),(1125,837749804301860922),(1127,864771402066083904),(1129,80273610948686),(1142,1135006073687965820),(1144,139102986281117),(1154,10551893420373029634070),(1173,1117010367815032890),(1210,1135039059975954544),(1213,8080633257327412322444),(1214,1117024663345430617),(1226,12322888959833724805134),(1229,136902151200949),(1232,11437373171306787553299),(1235,1612345298024603689),(1238,869297543829495962),(1240,16106790942),(1245,1504246261309063238),(1246,1504264403250921542),(1248,7969817691493336531089),(1250,3383655),(1251,100949106358957323512569887),(1253,3449209),(1259,8486484160886587252763),(1266,3481959),(1268,3088695),(1271,9335043392731394293913),(1275,11142297321521979711530),(1276,1135024762096869462),(1280,139104395690160),(1282,11437526296992653131814),(1285,139104396050640),(1289,2040035),(1292,3514721),(1295,3449143),(1301,1035947773545898086),(1302,3481903),(1303,810745250981281823),(1305,3449175),(1307,3383639),(1309,12953493680),(1312,100957481194278136622710854),(1314,3547439),(1315,1139531114798727325),(1317,139101174358189),(1320,3416445),(1321,864753254150823966),(1323,1139544860908806301),(1330,3383631),(1334,2941271),(1336,1693419988129865753),(1338,13208413754460270542886),(1344,1035930179346415643),(1346,9298068844190675402908),(1349,3481969),(1355,8486484158686758821927),(1357,9298010295746184970396),(1360,102816753819802),(1362,16624574905800796888285198),(1364,9335137993064728445102),(1366,68725584314442),(1367,1135043453391888414),(1374,13208332681418425950255),(1377,15167873163),(1379,15167774859),(1380,139104396001450),(1383,139104597450972),(1386,2028466291749516060052333485178886),(1387,138553095839774),(1392,990912328639144083),(1393,139104060407989),(1395,12618090910408166268950),(1401,138548935098399),(1403,132504104698001),(1405,11437373169657520209951),(1408,792729753094414482),(1410,1572942),(1411,3449191),(1414,1017933375103951017),(1420,869297544030929050),(1423,27918860410),(1428,563016481593032760),(1430,108202698242195238399959087),(1433,132504104689837),(1441,102816485294234),(1443,1657386792527921231),(1444,986394433816969373),(1447,106115221495953),(1450,139101174431901),(1451,103366643802266),(1454,9298194943326745714759),(1455,106115422945437),(1460,124259445063818),(1461,11409317963),(1462,3514711),(1463,106114214731921),(1464,106115490029721),(1465,106115020071065),(1468,869297544366366874),(1469,139104395952309),(1476,15532703509397612847191),(1477,1040428282691272873),(1479,1085497266528559277),(1480,111829881506892948957519927),(1481,1278096),(1484,1117025214175502509),(1487,114912589840528),(1488,13872496536164938293303),(1491,2908499),(1493,1085495067505336465),(1498,11142342363015744405542),(1499,11031603344631304355874),(1500,1085494515534741673),(1502,11437499272096421175334),(1505,9298240001317547622554),(1507,12617969311018801094687),(1509,1573016),(1514,14630977626),(1515,1139516820946034718),(1519,105557411618831),(1521,1135039062123438192),(1526,98967590600734),(1530,864790096045736000),(1533,986399381686542483),(1536,102816753819818),(1548,1017933375103950986),(1553,788210208870621214),(1554,28724166778),(1556,132506319184045),(1557,1085466478122246174),(1562,990912328639144093),(1565,139104597450940),(1569,864787895008985224),(1570,233104854622267),(1571,138550948356126),(1574,136353804386393),(1575,1000289707586574404256400736290),(1577,119857236893723),(1578,1914087023150120998),(1583,1085473625149415454),(1584,1121502422503882782),(1585,15503081502),(1586,1135033558256771143),(1587,986394433817034909),(1588,8486322008206566809616),(1591,12953452601),(1592,9298276032309361516649),(1594,1062973769357050028),(1595,126449676247070),(1596,1573020),(1600,12322934004626561294350),(1601,139104395853993),(1607,981870491076845706),(1610,1035945574924869696),(1613,124806650757288),(1618,1135033562417815654),(1621,93469629595694),(1622,106115557187614),(1623,1085463728873414798),(1627,1135009368933523471),(1628,1080943078694838302),(1629,13208413754460270772262),(1630,563016481593065532),(1631,1040437628540108969),(1632,8080516174183870578843),(1634,8375664084311025746090),(1637,810742502202212376),(1638,846779546028318867),(1640,98967590600782),(1642,1035927975088218151),(1645,11437373169657520111647),(1646,12886425658),(1648,1139516821147631786),(1652,1540278906014588953),(1656,126455582629990),(1659,13872496542763753201751),(1660,106115489980561),(1665,1022419930287661190),(1667,124259512213643),(1668,106114751733806),(1669,123617129618052973334986786),(1672,1139531116342411418),(1674,869298093518168209),(1675,549957784213795197211326920533444642799650),(1676,139101174407321),(1679,102258474082319),(1684,139104395796656),(1687,8855473083357954695207),(1689,119859250683934),(1692,15436611686),(1696,138553095594062),(1698,106115422855313),(1699,11437526291494759424041),(1701,12886147103),(1703,981886985562972214),(1705,9866182799),(1707,1278104),(1712,12618036865563303231567),(1714,981890284366291008),(1715,136902151053457),(1717,1245328),(1718,990897483755503756),(1720,1116998272918429726),(1721,16107700336),(1723,9335137993064527020204),(1726,119859250683982),(1728,6789108968389319221384),(1734,549505681167409232),(1735,1278017),(1737,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1c1f5847f0141 0x19e402880fd0c16 0x87432c8b6d0236 0x48c21781171296) (w 0x23340598591127e 0x742718c79124a 0xb940c9894f000a 0xd2417d40a18f2a)) (q (w 0x45e2958cbc8167 0x18ac23a833f0a46 0x18fc3fb86430d1a 0x12e4554411b8256) (w 0x4762f68acf0d9e 0x147a091c78f0d65 0xd1408c8b9f023a 0x17b43308d2901d6))) (q (q (w 0x47607e85fe8233 0x9204ac0950ad1 0x26542288429009e 0x49e29a8ace804b) (w 0x3d434980fb02dd 0x1e4437e840107d2 0x3d632c87af16da 0x2143a384e715a9)) (q (w 0x145408281810116 0x76a045c005003a 0x4ee002801d09ce 0x60407d80711329) (w 0x1e440c487470832 0x11f431f8b070cb2 0x1c4a038c005003a 0x132c04280c3078e)))) (q (q (q (w 0x2db437e81851052 0x320c3308130810b 0x28cc25140c38bda 0x113c012879b0f1a) (w 0xfa40be817f026a 0x26da012c005003a 0x22a07dc9390d4e 0x3d42608d6100e2)) (q (w 0x1ee4002801d09c6 0x19643d78b6d0c5a 0x250c0e88d65160a 0x2844a48945119a) (w 0x842038c193129e 0x7944e084b7081a 0x2fd44228299064a 0x87401883a5063a))) (q (q (w 0x1444ca877308a6 0x182c3c880e90302 0x2f2c4a486590e8e 0x744a784e30e5e) (w 0x22e0028c95127e 0x17e43e480c317e9 0x39c5c441498a96 0x39e27187e90fd6)) (q (w 0x59c3f784751a21 0x7436486cf0c82 0x1784621854b000a 0x39c1ad85bd04ce) (w 0x5244a5821d0b56 0x19cc21788cf0062 0x1a9c00085630a96 0x24fc64a808b05ca))))) (q (q (q (q (w 0x252463c8925119a 0x138c3978bcb0142 0x1400e8193129e 0xf9a038c07109fe) (w 0x2802045c6650e46 0x2aa45648d770476 0x17b41f080ea829b 0xa2468c833c81d7)) (q (w 0x20c20acc7e31496 0xe8467c415d88be 0x5b630f897082cf 0xa2413e816b006d) (w 0xcf20b5c3c30506 0x2dcc3f180370512 0x72c079416f8772 0x291431f87f704ae))) (q (q (w 0xeea079c6ab0c76 0x5ce133825104c6 0x3cc0e582d10c55 0x73c22787cd02e6) (w 0xc0415f80ab03a6 0x4d450f87f70dfe 0x18fc31d860302fe 0x164435582ab04e2)) (q (w 0x7415d805101fa 0x10ac06040f3800a 0x12f41f283eb178e 0x13c32c8b6d0c16) (w 0x5d6335892a8183 0x19643c8882d0182 0x347c063865f04e2 0x24bc4648929126a)))) (q (q (q (w 0xaec02880fd01e6 0x5aa079c005003a 0x1aac15586030602 0x7415d805101fa) (w 0x190c03c4179800a 0x197c41e81591276 0x24e4495819103ae 0x23244948935018e)) (q (w 0x1440028179125e 0x19ac07985690576 0xd7c3e6835c80f3 0xd4c09a844f042a) (w 0x1fdc15585f1009a 0x1aac31d86ff0c7e 0xd0a079c1d3034a 0x5cc07980b902fe))) (q (q (w 0x2ac0b585690173 0x287c52286ff0602 0x3f431f863b0c06 0xaac3558005003a) (w 0x3ce2c882bb00a2 0x12c44bd806d01c1 0x148c08888cb0956 0x4ac217885d05be)) (q (w 0x3f411f8929120a 0xd040eb816f0ad2 0x1e40c8883d0536 0x31c32f86590dfa) (w 0x144002801d01e6 0x63c496406d8576 0xaec02880fd00da 0x140798175003a)))))) (q (q (q (q (q (w 0x1bfc52280b880db 0x3f430183010c76 0x18fc50f80ab0556 0x144002801d0d56) (w 0x4f40e440798576 0xd341a78aa48173 0x1400e80fd02fe 0x6141a5822281c3)) (q (w 0x73416040f38d16 0x287c30182fb0602 0x44631d86ff0c7e 0x1fb2036c06d0f29) (w 0x75405541598a96 0x74028807902e7 0x1e1a03cc2bb000a 0x5d65b983b90fc6))) (q (q (w 0x332a0bcc0fd050d 0xcc41978329041e 0x6ac06e417b82d6 0x2243a58c5501bb) (w 0x2a5c08185ab05f6 0x5f651581b90f26 0xe6401b80730281 0xa0c144825d1726)) (q (w 0xfc15d80510222 0xdc0958178806f 0x7407e8d070dc6 0x17bc0c68191000a) (w 0xde15d80510556 0x1ce2b4820d00f1 0x3044164037806e 0x26944d4896b09c6)))) (q (q (q (w 0x222a060c99311be 0x74640886702de 0x50632c8791000a 0x5044be874712d9) (w 0x14400e80fd0182 0x19643c8818d0316 0x14440bf82bb000a 0x21c40b788948283)) (q (w 0x21408841818316 0x19544b8828907d2 0x1400e80fd11ce 0x21632c82bb00a2) (w 0xc040058b5518c9 0x14400e84270b56 0x222c4b682bb000a 0x17fc305810711a2))) (q (q (w 0x604042810789c6 0x2db431688090316 0x1400e80fd0cb2 0x504042c2bb00a2) (w 0x1b401b851109fe 0x75405987368283 0x7428880c08167 0x1432c879100a2)) (q (w 0x2cc0bf806d0576 0x14400e80fd02fe 0x18fc50f8569006e 0x1b415d80050282) (w 0x269c2d583188183 0x9ac06e87550b36 0xbec17c89a1054a 0xa744b588d119aa))))) (q (q (q (q (w 0x2c1c50f82bb075e 0x196437e89050c7e 0x3f402e80830112 0x5042b480c1031f) (w 0x74036818d006e 0xde15d8051000a 0x7407e817f0165 0xa2405c40c1800a)) (q (w 0x1e42b481790222 0x14400e80fd0556 0x1431f8a1f006e 0x5bc2b440798576) (w 0x1ec44eb80b317aa 0x7407e817f027a 0x18fc50f803700a2 0xde03682bb000a))) (q (q (w 0x26744b888290f2d 0x1bf4002801d11ce 0x2140c081070cb2 0x2db431688090316) (w 0x1400e80fd0cb2 0x72042c2bb00a2 0x212059c00501ae 0x63c2b440858a22)) (q (w 0x1b403c8037010a 0xaec0288005003a 0x5d44384037831a 0x2e4a03cc06d1502) (w 0x59c44d408582ba 0x1be205cc19501f6 0x23ac012845d03b2 0x1aac002801d0b86)))) (q (q (q (w 0x960bf86a70d5a 0xe8419e832d1aad 0xa2467c816b1476 0x25d4638802481af) (w 0xfc03c808501ae 0x65403682bb00a2 0x6340c880370d4e 0x1e668a8786804b)) (q (w 0x152c1d0882b13de 0x31a44388a81194a 0x15a4070810302fa 0x3f40368191004a) (w 0xaec0288005003a 0x5fc09586ad0d56 0xd3c1a681350272 0x342c3c44025806e))) (q (q (w 0x202411b8a410af6 0x178c30384330f1e 0x11745a387a3146e 0x2d742e184c901ce) (w 0x31c40cf8ca509c6 0x2e406b897511d6 0x6440c5818d010a 0x144002801d01fa)) (q (w 0x1b401f81950576 0x31a403e80f28173 0x1400e80fd00da 0x15a401282bb00a2) (w 0x1aac35686a70172 0x1e207dc191006e 0x152c1d082e711e2 0x21c44c48ca5112a))))))) (q (q (q (q (q (q (w 0x24469407980da 0x10bc17388f11a2a 0x222c2a583a10ce6 0x23c65b8d7d10ce) (w 0x3ec03c81d501e6 0x7407e818b031a 0x9415d8051000a 0x1ab435380b90ad2)) (q (w 0x442012c0370d56 0x1400e80fd0516 0xaac03982bb00a2 0xde01282bb00a2) (w 0xcb4626874710cd 0xfc51d833d19e2 0x3f4145816b02f6 0xaec0288005003a))) (q (q (w 0x1e6c299863880e7 0xf94268844f0fb2 0x25ac09a813d07d6 0x26a4271860b098e) (w 0x2db450f80c10a22 0x196431f82bf1012 0x7407e85fd0c5a 0x15a415d8051000a)) (q (w 0xdc036818d00e6 0x65a05cc17f004a 0xc044d383bb06d6 0xa6c4d082f901ba) (w 0x1f44b5896719aa 0x18fc5838a1f0576 0x17404780890106 0x144002801d01fa)))) (q (q (q (w 0x1cc2b480b90576 0x94036818d006e 0x32dc0ea80f2806f 0x23c0794073994a) (w 0x1ab46a78d7d152e 0xeac03188788173 0x2141e08a3b01ae 0x654036828b1732)) (q (w 0x64401280370d4e 0x1e46344063831a 0xd341a780e10206 0x1ab4355806d02fe) (w 0x3f40c58191006e 0xaec0288005003a 0x15203cc0630ad2 0x2e403981190536))) (q (q (w 0x7407e86ab00da 0x15a415d8051000a 0x1e4012803700c6 0x24ac68f8042804b) (w 0x20f449487471902 0x740c881d701fa 0x24d432c8791000a 0xaec485806d1266)) (q (w 0x31bc17c4037804a 0xa6c0ea863f143e 0x5bc07e883d0ad2 0x740c880c703ae) (w 0x1b44998037000a 0xde01282bb1216 0x8bc05f82cb0de1 0x24143e082fb05f2))))) (q (q (q (q (w 0x1c5c3a7825b04b2 0x347c2ff87a7148a 0x197c2b481d51252 0x31c0eb816f01fa) (w 0x23244978005003a 0xaec485806d1266 0x9401b81951272 0x156c0b68154804b)) (q (w 0xde4b6896b12e2 0x10e04883ed0e05 0xf0c51d82d50679 0x29411587210516) (w 0x2dcc04c8bec80c7 0x21ec42b806d891e 0x22f4557837b14e2 0x1ce45f86691012))) (q (q (w 0xa2c14d81ad0ad1 0x31dc67488570ffe 0x2db4039866d003a 0x22b445b86590f22) (w 0x18c01288a70e66 0xff41e140638bde 0x66a03cc03f0516 0x268406e80ff00d2)) (q (w 0x7541f484850552 0x18fc583863b0e9e 0x6462f855280d3 0x14fc37040198742) (w 0x84c1318132810b 0xaac2f785d9029a 0x102c0b440918bda 0x6ba05cc857117a)))) (q (q (q (w 0x1f435f40bf94ea 0xa242b440c19972 0x35e2f083f0818f 0x15a2070c1e90ad1) (w 0x97c2b440f383c2 0x276127809c81f7 0x15a2081c2850ad1 0x2e2c2b441078cea)) (q (w 0x4ce58085688223 0x15a209acc190ad1 0x32bc2b441399852 0x55640c85688283) (w 0x15a20aecccd0ad1 0x33042b44167998a 0x5b61278c7482d3 0x1c820b7c5950ad1))) (q (q (w 0x77c2b44175849e 0x536127814c82f3 0x15a20bdca4b0ad1 0x8142b4417d862e) (w 0x6065ab856882ff 0x15a20c7c7e30ad1 0x2ee42b4419788e2 0x68e2438568833f)) (q (w 0x15a203dc07b0ad1 0x308c2b441a5961a 0x6b625d85688357 0x15a20d7c3470ad1) (w 0xdf42b441b98706 0x72624d8568838b 0x15a2015c02b0ad1 0x1e0c2b44187830e)))))) (q (q (q (q (q (w 0x73e17985688397 0x15a20e8c1eb0ad1 0xa42b441d785a6 0x6ce0d985688053) (w 0x15a20d8c1b10ad1 0x93c18741d9997e 0x77e2ac856883b7 0x15a201fc03f0ad1)) (q (w 0x93c08c407580ea 0x42e127810a8233 0x15a2045c08b0ad1 0x5ac2b4407980f2) (w 0x786002801c82d7 0x17720f1c1d50e35 0xf320f2c0050576 0x75459686d3085a))) (q (q (w 0x5646ab8b9303ae 0x2d1c2f185e1046e 0x22b463b89b101ce 0x138c459889f0d62) (w 0x22f445c85ab03c2 0x940f284ff116e 0x22fc62380b283cb 0x5aa0f4c8b3113e)) (q (w 0x109c583830103c6 0x7a40f28d330c7e 0x22f445b80051172 0x30a0f1c1e1004a) (w 0x2e4c14a81d703b6 0x9c0ac8ae31aae 0x30e01280a50bda 0x2bdc3e982e11509)))) (q (q (q (w 0x566012806d1726 0x114c2f08b8f1535 0x26ec0428af70fa6 0x1b420a887b1726) (w 0x9445f88a702b2 0x1e444568c770562 0xaec3168659103a 0x30c62388bd116e)) (q (w 0x140f0802503c6 0x317c1a28b92810b 0x1b2457180190a6a 0x229c2f680270122) (w 0x214699863b0dfe 0x155a00cc02503c6 0x564036841518a6 0x9445f88b1114e))) (q (q (w 0x3c432b87ab0032 0x78c04288b11a66 0x660128005117a 0x1b60bd8c6102d5) (w 0x2ef4060830117ad 0x22dc0ea8195114e 0x1d3c0368511004a 0x9400c81950c76)) (q (w 0xf1c25f802c80db 0x2ef44d085af0b5a 0x5ac0ea8b2d011a 0x14dc02588570662) (w 0x26c464086b319d2 0x227c1d788ad18ee 0x1ee433f88b71166 0x18ec3a7862d103a))))) (q (q (q (q (w 0x1e4431f8b071466 0x22fc45c81e10cb2 0x1a603488ac8097 0x229c036804b0a21) (w 0x12e00c8195004a 0x229c0f0806900c6 0x1e40128195116e 0x25ca00cc0190096)) (q (w 0x25b44b888d10166 0x2fc43b404b92ce 0x28cc58383e919d2 0x18e0f0863f0096) (w 0x2e4a034c33910cd 0x2fb45b7832d16aa 0x12b430288571a32 0x1ccc45382ab03c2))) (q (q (w 0x9445e801918c6 0x14a423c840480db 0x7f42da881d060a 0x18b459487b71516) (w 0x138c1558c450016 0x1cc45c407983c2 0x1b445f8aaf00f2 0x22cc44f88a7117a)) (q (w 0x9400c8c630e66 0xd4a00cc0190cd6 0xc14112821506f2 0x2ca43a786ff0fee) (w 0x1b6155863b0c7e 0x1ce2ba8b9108b5 0x9415d80191149 0x9621381e08033)))) (q (q (q (w 0x3e424840798e66 0x28dc50c857303c2 0x15ec404881314ca 0x203445740858b56) (w 0x94356808509c6 0x22e403c88ad1362 0x22dc45e889f114e 0xbb400c80711ae2)) (q (w 0x434029872e804b 0x84c02f83590256 0x1ccc2f781750bb2 0x17b400c8071114e) (w 0x30ac1a24079804a 0x22a46c7872f01b6 0x1e401381270bda 0x9600c8071004a))) (q (q (w 0x114c2b7852f0c25 0x16a431a84a70252 0x99c5d084e31ac2 0xd8c4048b6d03c2) (w 0x22e4456862d0cb2 0x311c45f837303d2 0x22dc4548d71004a 0x1c417688a7117a)) (q (w 0x114c6c640258032 0x16a45678a0b0a56 0x138c31a86db0c82 0xdfc134836280f3) (w 0x129c5d38488810b 0x13142bc857701ee 0x2db440484850992 0x1d2c3a6874513ca)))))))) (q (q (q (q (q (q (q (w 0x19c2a0851e811b 0x10542b684750a22 0x325435987470336 0x140f080fd160a) (w 0x25244a586590f22 0x940ca80191152 0x178406785a680cf 0x10542ef85d70426)) (q (w 0x22b44d886b31902 0x78403385ef0326 0x1fa458f875919ba 0x35cc32c87910c5a) (w 0x940ca80191a72 0x18aa033c0250a22 0x332048c5870b02 0x78400c8d3903aa))) (q (q (w 0x86405d8114817f 0x12400b81a70462 0x27dc5de82f505f2 0x9d414881d50d7e) (w 0x3062888024802f 0x2ab4163821301ad 0x4f445487df0ef6 0x784384847b076e)) (q (w 0x147a061c2ab0ac6 0x10540cd878b08ea 0x252c45489bd01fa 0x35b2067c6590f22) (w 0x178422282c70a56 0x84c09585d90646 0x33c1b9877b0be2 0x7840618b0507d2)))) (q (q (q (w 0x34e466e82ab0ac6 0x19c01281950032 0x5cc45440678bde 0x19c06040cf9292) (w 0x13840fb802c80cf 0x2ac57d80330ada 0x78445480fd0c16 0x18b440e8bcb0226)) (q (w 0x1fdc048863b0e9e 0x26ea016c2ab0c7e 0x178420a82c70ade 0x1dec10985d90bbe) (w 0x1e445838189005a 0x3ac32c863f0ac6 0x2c141f482ab00a6 0x78469c8cdd0e5e))) (q (q (w 0x940ca867f0032 0x3372016c5ef00ce 0x64016805f0186 0x9428885ef00ce) (w 0x640678924805b 0xce0f0863b0e9e 0x268202fc01919b9 0x2c1444f801103aa)) (q (w 0x1d3c00c80bf1a72 0x2440f0863b0dfe 0x17c31f87f70556 0x65401680330326) (w 0x460128511004a 0xfb4383836f0099 0x191c06681dd0e4e 0x1d3c07f80f70b6e))))) (q (q (q (q (w 0x180c36d86350eb2 0xaac00c8b1f0c76 0x18c40f0859109c6 0x229c45c82ed117a) (w 0x1ccc459889f1152 0x9600c80110142 0x138c03c8b29117d 0x2940138076805b)) (q (w 0x15e40e588148067 0xcc45f8aaf06e6 0x1cbc03a84e300a6 0xbb445e863103c2) (w 0x28445387331152 0x9601280190022 0x94c1af804706b1 0x2ef46a384ef036e))) (q (q (w 0x3fc07b836f06da 0x180c0f083630e9e 0x1ccc13a82ab0c76 0x229c454889f1166) (w 0x6445e86311172 0x190c036403385da 0x440508032808f 0xbea019c0250032)) (q (w 0x345a033c0ff03a6 0x50c0af823d1a8e 0x19c1a8835f0e1e 0xd4c02681a7042a) (w 0x190461d836b0d22 0x18bc039862b08fe 0x1d3c37f87f70122 0x7842c8863b0c7e)))) (q (q (q (w 0x5342ba86ab0556 0x284019805f004a 0x11a026c0110032 0x244466895109c6) (w 0x1aac155863f0fee 0x11c185802c808f 0x13445e86ab03c2 0x1644012803300be)) (q (w 0x318c00c80110142 0x19ac00880190142 0x1c455740118022 0x37c24e40258032) (w 0x152c6c981770962 0x31e4013810a8067 0x1ccc63140478032 0x1c0d5808a809b))) (q (q (w 0x1440848031063a 0x1ab4073405f8022 0x9d40f885e305ca 0x1cbc4d880c900be) (w 0x1440f08bcb18f2 0x22a444f88a70022 0x22f445b85ab115a 0x14202fc01900e2)) (q (w 0x22e402f80110cf2 0x144337801900e2 0x19bc028405f8022 0x7440ef40678022) (w 0x34cc08c8c4680db 0x1cbc036801480e7 0x1c445288bd00be 0x229433c80110032)))))) (q (q (q (q (q (w 0x1b6008801900e2 0x4141d9804f0d81 0xc10b808704ae 0x358405e81010e16) (w 0x18ec3a38b6d148a 0x7840088019184a 0xc17280728007 0x424018831d1856)) (q (w 0x1cbc00a84e30026 0x229445e805f18f2 0x22a444f88a70022 0x22dc03681e1115a) (w 0x2f2c089801900e2 0xb402f40038032 0x6403888bd009a 0x5b42ba811a8027))) (q (q (w 0x16142f0822d0472 0x32f409285d10fbe 0xc4c0238563004a 0x22f42fe80130622) (w 0x22a4459889f114e 0x1bfc316881d03c2 0x1cbc0f3804d0c76 0x4400c8071114a)) (q (w 0xec4016401180be 0x134454805f0022 0x6403888bd03c2 0x1b400c807118c6) (w 0x19c00c8bcb0006 0xd2008c33b0007 0x142467080d50a36 0x177c5238c790006)))) (q (q (q (w 0xc0df85ef0372 0xc406801a8027 0x6fc5238c79002b 0x108c31e40198006) (w 0x5a407981af0dca 0x58c64d8d0901f6 0xc0dc81bf00c2 0x73465d8948804b)) (q (w 0x252c4a780011956 0x640dc8575004a 0x4c0df865b13ca 0x8740e140198006) (w 0x734133859b138a 0x16ac65580e50aee 0x253c4a480010ede 0x1ac400a86af1296))) (q (q (w 0x4400181bf09fe 0xd60a78c788063 0xc40128001005e 0x600180130032) (w 0x3240e8816f0e5d 0xc00082bb129e 0x665238c788003 0xebc0df85ef0372)) (q (w 0x62012c0030002 0xda200cc3af037e 0xc1d781bf006a 0xc00c80008063) (w 0x6425481b88033 0xc01280010062 0x400985108003 0xa000c0010cde))))) (q (q (q (q (w 0xe1c00140139692 0x961c880028033 0xa018c38f0005 0x6fc00140358442) (w 0x1360a98002808f 0xa02fc1510005 0x52c0014067829e 0x1c61c5800280db)) (q (w 0xa039c1470005 0xd94001407586c2 0x1e61b3800280ef 0xa045c3970005) (w 0x44157409186d2 0x2961c680028143 0xa055c3930005 0x58400140bd9666))) (q (q (w 0x3062808002817f 0xa061cae10005 0x41c00140c99786 0x33e2848002819b) (w 0xa06acb190005 0x1a5c00140d7826a 0x37e61a800281b7 0xa072caa10005)) (q (w 0xddc00140e79802 0x3c60da800281d7 0xa079cbfb0005 0x55400140f9995a) (w 0x41e0ae80028203 0xa084c1670005 0x440a2410b82d2 0x44e6a28002821b)))) (q (q (q (w 0xa08acb5f0005 0x340c00141198566 0x4963b680028237 0xa093c1570005) (w 0x60400141298d86 0x4f63728002826b 0xa0a1c46f0005 0x21a40014145935a)) (q (w 0x52e5bc8002828f 0xa0a6c1970005 0xe54001406180c2 0x5460d18002829f) (w 0x1bc20a9c3150005 0x1c7400141558022 0x5663df800282af 0xa03dc07b0005))) (q (q (w 0x2014001415d834a 0x59e52b800282c3 0xa0b4c4b50005 0x58c001412f825e) (w 0x5ae392800282c7 0xa0b6c1af0005 0x714001416f8372 0x5d6633800282e7)) (q (w 0xa0bbc1c90005 0x6c001402b8056 0x5ee4cd80028037 0xa0c0cb430005) (w 0x32c0014187830e 0x46008812c8197 0xa014c0290005 0x4fc001412d8366))))))) (q (q (q (q (q (q (w 0x6263408002827f 0xa0cac1b10005 0xbc00141978ad6 0x15e02b8002805f) (w 0x2d2001c0a30005 0x28e5d583ad02e2 0x4c42a2814d02ed 0x30c07d82030146)) (q (w 0x354c06c81ad001e 0xbc09a81530302 0x2d60a78ac88147 0x4f40bf80a302d9) (w 0x5f40298141012a 0x31e439780670202 0xa4023814d1796 0x17bc0ca40298002))) (q (q (w 0x11c09e812502a2 0xac07082fe8147 0x2d41d680e7037a 0x42c02d80eb00ea) (w 0x50c051804d00be 0xa415d804702f2 0x33406b40018002 0x16e2f780010053)) (q (w 0x49c04884a902b9 0x2a40c080010116 0x17e02d804700ee 0x21c407685ff006d) (w 0xde02881e1000a 0x24402f84a902dd 0x355a02dc05b008e 0x51406a8b93051e)))) (q (q (q (w 0x2b0c06b405f8302 0x48a05ac5ef0147 0x17fc30387a30a0e 0xfa403d860b01fa) (w 0x2c1439784e308ba 0x119c69c87091ae6 0x63c01b407b83c2 0x5cc0b181871936)) (q (w 0x6c02380a3007e 0x18b4404805100f6 0x1432c8b6d016a 0x1a540c78c9a806f) (w 0x28c01f818d02c6 0xdc17e8ad7008e 0x14028807b0036 0x48201bc05b0002))) (q (q (w 0xfe023802b01ce 0x284c014c0a30051 0xde01b80010a22 0xae647802b0235) (w 0x5b2014c5ef0051 0x50406b80950236 0x53463c872f008a 0xdc00080470052)) (q (w 0x24fc08e89488053 0xba01bc94f121a 0x17bc06b80a3158e 0x601484350002) (w 0xa600780a9020d 0x1164c786a5136d 0x7e00f802301b5 0x672011c6fb05f5))))) (q (q (q (q (w 0x42464d81210206 0x16e01881650156 0xa408881031aa5 0x54c0c0802f0002) (w 0x169407d4029808e 0x60409a800f0482 0x11c014816f02a6 0x40c08840298002)) (q (w 0x54c00380970052 0x11c000802f019a 0x5640c082bc8053 0x40148794805f) (w 0xbe01780908053 0xaf40e785a50271 0xa40cf813d0302 0x4a2014c0470002))) (q (q (w 0x1b40de81bb0116 0x6464d407b80e6 0x7c01f409580c2 0xb746b58b930236) (w 0x2541dd8075018e 0x1840b78c9b0212 0xfe000818903b2 0x7c388805b0251)) (q (w 0x28c099812d0056 0x19c039806d00f6 0xfc63c803f0002 0x4ca00fc0470052) (w 0x1cbc63c805300e6 0x11c014801f029a 0x433c80010f2a 0x34bc24a8c688003)))) (q (q (q (w 0x1f4040825b1972 0x13da00fc65b145a 0x3e2014c16b014a 0x214a015c1f50316) (w 0x1ef449189ab0306 0x7c03589f90d46 0xac0388482803f 0x7a015c4830052)) (q (w 0x401a83d91ace 0x7e01580290426 0x7c06785ef0191 0x138c07e806e803f) (w 0x7600e894f121a 0x461198bb70021 0xa6153830305e9 0x78407e86931609))) (q (q (w 0x1c2469c8c2516da 0x1463c808b0066 0x3446c0402b9796 0xbc03c80570076) (w 0x2ed400b82130602 0x1d9c6b9802b1152 0x287c32d8a2d0c5a 0x22c5e5872f0c7e)) (q (w 0x14469c81d518f2 0x1641358c4e806b 0x196c51687370d32 0x84c048403b83aa) (w 0xab4153803b007f 0x75466d82fb0546 0x287c4a488cd128a 0x7840c980fd0c7e)))))) (q (q (q (q (q (w 0x16fa01dc00100a2 0x12400886290ade 0x2ed412c83b1060e 0x75400b82750052) (w 0x22cc45b88bf1152 0x35cc028803b113e 0x1fa43b38b1f14a2 0x287c32d8a2d0c5a)) (q (w 0xd4008c0010c7e 0xca00bc01f0002 0x31e45e580298116 0x1a8c2b18033800a) (w 0x7c00b82fd006b 0x2941ef8a00802f 0x216c03b401f819e 0x7f466d403b8bb2))) (q (q (w 0x166c2dd83fb07de 0x9ea023c1d5157a 0xed40fd822f128a 0x2c12029c6bf0e6e) (w 0x142ee4057811e 0x16e01f873680b3 0x55c3a883d90075 0x1dfc0238621160a)) (q (w 0xf1c03289730fba 0x224047808304d6 0xab402c867f00b6 0x287c17d81a90546) (w 0x196c31f881d13ca 0x17f400081d50c5a 0x17bc0f0805101fa 0x1d442ee403b802e)))) (q (q (q (w 0x55c01d87871a72 0xee00280170bde 0xf0c397809f00a5 0xc042fe86bf04ce) (w 0x2f2c14b869c808f 0x43c3a8872f18f2 0x17bc0ab8bed00b2 0x1ea201dc0170076)) (q (w 0x7c05788ed0132 0x1a8c2b1401f8d46 0x55c00f803480a7 0x17bc00b803b05fa) (w 0x7e0ea8698802f 0xd632d8a2d04ad 0xee00f82130301 0xefa017c1c1005d))) (q (q (w 0x1afa02cc01901ca 0x15e0008d3900ae 0x402b803b116d 0x14c00b805900a2) (w 0x11a01dc01700b2 0xbec1da81a917be 0x75431f8a1f19b6 0xb2400080fd1a72)) (q (w 0x5c02c805103c2 0x89c14b80a6808f 0xb401880e3117a 0xbe407480ed18f2) (w 0xed431f8835143e 0x22dc45481d504e6 0x402c8053008e 0x1440f08005002e))))) (q (q (q (q (w 0x9c5bd402d8076 0x42016c017005a 0xb400b805900a6 0x1400d8d388023) (w 0x4401780168063 0x35cc0158a52805f 0x40178213003e 0x1400d802d00a2)) (q (w 0x31e200fc0110062 0x7c17e85410196 0x5c00880250036 0x44c6684011800a) (w 0x189434540179ace 0x5e0bd8016803f 0x2b9a012c0670195 0x21ea015c991038e))) (q (q (w 0x9607c86d9004a 0xb64a7803912a1 0xbe019806718f1 0xfac3e380b70219) (w 0x20b40f98415009e 0x1463c815f08ba 0x4ac27f88cd03c2 0x352c03380288063)) (q (w 0xa6002801b18f2 0x25440fa807f10a5 0x6340c581910052 0x2412019c6a30cd6) (w 0x24fc5ef894b0062 0xc632c87910dfa 0x5d4009807109ed 0xe60c581f48027)))) (q (q (q (w 0x3f401480310026 0x784019866b00a2 0x1400e40298002 0x66404d81f4803b) (w 0x99c637403183c2 0x84c15180350c06 0x2414095805f0296 0x196437e80fd011e)) (q (w 0x582019c1e105fa 0xcc3b189651a82 0x1400d82fd03c2 0x6c015803100e2) (w 0x2db402880fd003a 0xbf431f86590f5e 0x4014800503c2 0xa52014c1930cd6))) (q (q (w 0x4fa015cb930226 0x5ec01580f1145e 0xf4c22a8d8c8063 0x16e429187db0a56) (w 0xfec186847508f2 0x182c5948bc7005a 0x4ac335894f09c6 0x18b402e8b6d1012)) (q (w 0xbc02989510cb2 0x45828bdf128a 0x17f42c881e101fa 0x2dbc51d802a805b) (w 0xce5c98d570536 0x72016c02d0026 0xb417e863f0cd6 0x15200ec0510052))))))))) (q (q (q (q (q (q (w 0x74016c03302d2 0x1eea00ec1930052 0x325402e81d5003e 0x7e07e8bdf1292) (w 0x17404780170071 0x3f45798b930d46 0x19c002801b03c2 0x44095800100a2)) (q (w 0x12c4b54029803a 0x17403e808f002e 0x1400d802905fa 0x40f0805101fa) (w 0x5e00e80110256 0x1440028193003d 0x44095800103c2 0xb400b401d803a))) (q (q (w 0x7633c8017803a 0x1c2407a866f08cd 0x186415d8d39160a 0x78417e863f0fee) (w 0x5c4056401f800a 0x1c079803d013a 0x14943e3811907ba 0x7cc0828453082a)) (q (w 0x2f2c2b180670d46 0x7841f4800518f2 0x34e4000802f011e 0xaec582872f003a) (w 0x34c00f4007802e 0x1c17e863b148a 0xaec00e8b05011e 0xc2003c001002e)))) (q (q (q (w 0x4545c940179ace 0x5e0188017065e 0x26244c580b3131d 0x138c594401d91b2) (w 0x22fc33588bd1ae2 0x7e00381e1005e 0x3dc28980c505d5 0x4ec2718d8d0c02)) (q (w 0x19ac45e8d7102b6 0x196431687911012 0x7c45882fd08f6 0x227c0f0800500a2) (w 0x445c88a91166 0x19e400389b1115a 0x22c40588092803f 0x784002812b00ce))) (q (q (w 0xb633780108053 0x1a8c17e802f117d 0xb40f84031800e 0xc445489b10052) (w 0x7c000800718f2 0x19040138166803f 0xb65948579117e 0x138c01686790c61)) (q (w 0x18b4404866b117a 0x31e4003803103c2 0x45c06f4033803e 0xec40178475117e) (w 0x138c01680931ac2 0xa4008866f117a 0x31e44548005115a 0x202432c8b6d003e))))) (q (q (q (q (w 0x1c01988b70c5a 0xaa008c03103c2 0x7e0bd8b931ace 0x7c13f80f11ad5) (w 0x14e42458024803f 0x16dc182852b0fbe 0x20740058b290d0e 0x22cc44f862d1012)) (q (w 0x22fc35182bb00a2 0x138c002801b155e 0x2e0f0801f117a 0xc045f68019077d) (w 0x22f405c8b290132 0x138c00588b9017a 0x1440f0801f117a 0x1400d88bf0576))) (q (q (w 0x1444003c0070022 0x4600384348017 0x52012c0070f29 0x5c00f4015800e) (w 0x2b5c0c68068802f 0x21c40ea80630006 0x1440038001004a 0x31340b4801b0576)) (q (w 0x355c6b58017000a 0x325422540039796 0x11d420a8b05043a 0x152c06f81970292) (w 0x784271872f000a 0x1c63c800b08ce 0x15ec4f482f8802f 0x1c5c09b81848037)))) (q (q (q (w 0x166c01187d702aa 0xc3468587cd0aee 0x129c5e3401f860a 0x272c5198cf70902) (w 0x96423284630e6a 0x1c00f826d0e76 0x40ea85ab0036 0x2f1a00fc0fd09c6)) (q (w 0x15dc23e859b14da 0x342c0db87cd04d6 0x6c182830d000e 0x8e07e800103aa) (w 0x2f1c2af8503023d 0x1fa43f88a371432 0xa63f4862d01fa 0x8cc218802113ed))) (q (q (w 0x9b401484730bc6 0x7c04480830046 0x427180fd0b56 0x17b401386ce803f) (w 0x5c00f87088043 0x23344a280251a72 0x2c23386b103c2 0x31e404580211ae6)) (q (w 0x10a00bc0510326 0x291412c89f70092 0x205407f80f707d2 0x16ac5d0801b0da6) (w 0x35c413a84e303aa 0x227c4548c63116e 0x119c0108d73002e 0x31e4000808b0016)))))) (q (q (q (q (q (w 0x144397809f000e 0x84c5b5401783c2 0x279412d89c7090a 0x1e9c3d18a450f1e) (w 0x784582803717be 0x2c000805103aa 0x6e0c980251a72 0x40ea803f04b5)) (q (w 0x15d4224401f8546 0x1974242864108ea 0x272c5198b070af2 0x15e2010c0070002) (w 0x271405088090c9e 0x3741af84850e82 0x7a011c0070002 0x8439a8023010e))) (q (q (w 0xbe415180bb01fe 0x2c1463b808d140a 0x158c63c84ff00ce 0x754454889f002e) (w 0x1440038c63116e 0x119c2718d710002 0x7e00d81e10016 0xbe405d808502a9)) (q (w 0x287c2d9864f140a 0x2b5c31f86db0c6a 0x119c6b884e3003e 0x318c45b81d50016) (w 0x6c44f88b31152 0x402880170ac6 0x4600881e1000e 0x4bc0064015802a)))) (q (q (q (w 0x360088007009a 0x442528b4f0011 0x340dd40098006 0x4bc0048b6f001e) (w 0x4400180070182 0x3600c8b708013 0xc0088b6f0056 0x540048067001f)) (q (w 0x240b4800e8013 0x4c00840098022 0x49a004c0091726 0x3c46b3817b0226) (w 0x49a009c0030022 0x445b78113001a 0x16ac37c400d8006 0x40d08381008a))) (q (q (w 0x1e1a00bc0110576 0x4ac64080c1025e 0x5c32c805d0f22 0x3f4008800708ba) (w 0x25ac077804a800f 0x25f45f187468033 0x3f40478007134a 0x78400280150002)) (q (w 0x1600882bb00a2 0x22fc45c8ad70165 0x227c45988b7117a 0x1c468a8019000a) (w 0x540018051001e 0xaec01280090026 0x5a400640058022 0x160048011000a))))) (q (q (w 0x7bc00b89850039 0x10432a80190b96 0x9400581e100a2 0x5400882bb0ca2) (w 0x4002807d0012 0x2fc64d8b688003 0x123c5b98499028e 0x2e4c008800300e2)) (w 0x480050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h95 h97 h103 h112 h117 h123 h125
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570234 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z998 82),Z1824,(R Z2880 u55 55)⟩,⟨⟨Z310,Z3943,Z310,Z310⟩,Z1212,Z2083,Z3085⟩,⟨⟨Z533,Z4028,Z533,Z533⟩,Z1394,Z2281,Z3341⟩,⟨⟨(R u16 Z729 16),Z4122,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1516,(R u34 (R u18 Z2551 18) 34),Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u117 Z1058 117),(R u117 Z1888 117),Z2921⟩,⟨⟨Z382,(R Z3962 u79 79),Z382,Z382⟩,Z1234,Z2117,(R Z3123 u128 128)⟩,⟨⟨(R Z612 u80 80),Z4048,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1426,(R Z2324 u111 111),Z3493⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4151,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,Z1542,(R u123 Z2622 123),Z3719⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R u82 Z1113 82),(R u98 Z1944 98),Z2965⟩,⟨⟨(R u1 Z424 1),Z3981,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,Z2174,Z3200⟩,⟨⟨Z638,Z4068,Z638,Z638⟩,Z1454,Z2354,Z3560⟩,⟨(R u82 Z907 82),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2680,Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3924,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),Z2021,Z3010⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,(R u82 Z1325 82),(R u48 Z2228 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u16 Z674 16),Z4101,(R u16 Z674 16),(R u16 Z674 16)⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3603⟩,⟨Z949,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),(R u98 Z1836 98),Z2897⟩,⟨⟨Z317,Z3947,Z317,Z317⟩,Z1216,Z2089,(R Z3092 u59 59)⟩,⟨⟨Z546,Z4033,Z546,Z546⟩,Z1400,Z2285,Z3424⟩,⟨⟨(R u16 Z780 16),Z4127,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1528,(R u98 (R u82 Z2577 82) 98),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1069 117),(R u34 Z1906 34),(R Z2933 u59 59)⟩,⟨⟨Z395,(R Z3966 u79 79),Z395,Z395⟩,Z1247,(R u34 Z2134 34),(R u63 Z3136 63)⟩,⟨⟨(R Z617 u80 80),(R Z4053 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1433,(R (R Z2328 u111 111) u125 125),Z3503⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4156,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1548,Z2647,Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3911,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z1971,Z2971⟩,⟨⟨(R u65 Z437 65),Z3985,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z651,Z4073,Z651,Z651⟩,Z1464,Z2364,Z3575⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1666 1) 34),Z2692,Z3771⟩⟩,⟨⟨⟨Z275,Z3929,Z275,Z275⟩,Z1184,Z2053,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,(R u82 Z1332 82),Z2233,Z3318⟩,⟨⟨Z706,(R Z4107 u103 103),Z706,Z706⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2402 63),Z3619⟩,⟨Z960,Z1763,(R Z2776 u53 53),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3862,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z322,Z3953,Z322,Z322⟩,Z1223,Z2097,(R u123 Z3099 123)⟩,⟨⟨(R Z564 u79 79),(R Z4038 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1407,Z2299,Z3463⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4132,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,Z1533,Z2594,Z3686⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,(R u18 Z1081 18),(R u34 Z1917 34),(R u123 Z2940 123)⟩,⟨⟨(R Z403 u80 80),(R Z3971 u79 79),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1262,(R u98 Z2152 98),Z3177⟩,⟨⟨Z624,Z4058,Z624,Z624⟩,Z1439,(R u48 Z2332 48),Z3536⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4164,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u16 Z1618 16),Z2655,Z3741⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3916,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R Z1984 u55 55),Z2990⟩,⟨⟨(R u65 Z446 65),(R Z3993 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u123 Z2206 123),(R Z3228 u125 125)⟩,⟨⟨Z663,Z4078,Z663,Z663⟩,(R Z1468 u31 31),(R Z2376 u112 112),Z3582⟩,⟨Z926,(R u34 Z1723 34),(R u117 Z2732 117),Z3787⟩⟩,⟨⟨⟨Z293,Z3934,Z293,Z293⟩,Z1189,(R (R Z2061 u103 103) u112 112),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,Z1344,Z2253,Z3324⟩,⟨⟨Z717,(R Z4112 u103 103),Z717,Z717⟩,Z1503,(R u48 (R u16 Z2453 16) 48),Z3635⟩,⟨Z966,Z1770,(R u117 Z2783 117),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u53 53),Z1867,Z2912⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3958,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1227,Z2109,(R u123 Z3106 123)⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,Z1420,Z2309,Z3473⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z4147,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,Z1538,(R (R Z2615 u55 55) u59 59),Z3704⟩⟩,⟨⟨⟨Z176,Z3900,Z176,Z176⟩,(R u18 Z1094 18),(R u98 Z1937 98),(R u123 Z2953 123)⟩,⟨⟨(R u1 Z417 1),(R Z3977 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,(R u98 Z2160 98),Z3194⟩,⟨⟨Z632,Z4063,Z632,Z632⟩,Z1444,(R u48 Z2341 48),Z3542⟩,⟨(R u82 Z901 82),Z1643,Z2670,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3920,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2016 48),Z2998⟩,⟨⟨(R u65 Z452 65),Z3997,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),(R Z2218 u111 111),(R u63 Z3266 63)⟩,⟨⟨(R Z667 u79 79),Z4091,(R Z667 u79 79),(R Z667 u79 79)⟩,(R Z1473 u31 31),(R u63 (R u48 Z2388 48) 63),Z3591⟩,⟨Z937,(R u98 Z1737 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3793⟩⟩,⟨⟨⟨Z306,Z3939,Z306,Z306⟩,Z1197,Z2067,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3333⟩,⟨⟨(R Z721 u80 80),Z4117,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1509,(R Z2513 u53 53),Z3642⟩,⟨(R u18 Z973 18),Z1799,Z2794,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3848,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1826 98),(R Z2881 u55 55)⟩,⟨⟨Z314,Z3944,Z314,Z314⟩,Z1213,Z2085,Z3086⟩,⟨⟨Z534,Z4030,Z534,Z534⟩,Z1395,Z2282,Z3384⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1521,(R u34 (R u18 Z2557 18) 34),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R u117 Z1898 117),Z2922⟩,⟨⟨Z389,(R Z3963 u79 79),Z389,Z389⟩,Z1235,(R u34 Z2119 34),(R u63 Z3125 63)⟩,⟨⟨(R Z613 u80 80),Z4049,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1427,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨⟨(R u16 Z798 16),Z4152,(R u16 Z798 16),(R u16 Z798 16)⟩,Z1545,(R u123 Z2628 123),Z3721⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3906 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z2966⟩,⟨⟨(R u1 Z426 1),Z3982,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,Z2179,Z3201⟩,⟨⟨Z640,Z4069,Z640,Z640⟩,Z1455,Z2361,Z3566⟩,⟨(R u82 Z909 82),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2681,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3925,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2025 48),Z3012⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R u82 Z1328 82),(R u48 Z2229 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z702,(R Z4103 u103 103),Z702,Z702⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3604⟩,⟨Z950,Z1746,Z2767,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1837 98),Z2898⟩,⟨⟨Z318,(R Z3949 u103 103),Z318,Z318⟩,Z1217,Z2091,(R Z3093 u59 59)⟩,⟨⟨Z547,Z4034,Z547,Z547⟩,Z1401,Z2294,Z3427⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4129,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,Z1529,(R u98 (R u82 Z2583 82) 98),Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,(R u34 Z1910 34),(R Z2934 u59 59)⟩,⟨⟨(R Z400 u80 80),(R Z3967 u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1248,(R u98 Z2145 98),(R u63 Z3137 63)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1436,Z2329,Z3517⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4157,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1551,Z2652,Z3735⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3912,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R Z1979 u55 55),Z2972⟩,⟨⟨(R u65 Z440 65),Z3986,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),(R Z2196 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,Z1465,Z2365,Z3577⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1668 1) 34),Z2693,Z3773⟩⟩,⟨⟨⟨Z281,Z3930,Z281,Z281⟩,Z1185,Z2056,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z515,Z4015,Z515,Z515⟩,Z1337,(R u48 Z2235 48),Z3319⟩,⟨⟨Z714,(R Z4108 u103 103),Z714,Z714⟩,Z1500,(R u48 Z2446 48),Z3620⟩,⟨Z961,Z1764,(R Z2778 u53 53),Z3828⟩⟩⟩,⟨⟨⟨⟨Z88,Z3863,Z88,Z88⟩,Z1023,Z1850,(R Z2908 u119 119)⟩,⟨⟨Z329,Z3954,Z329,Z329⟩,Z1224,Z2100,(R u123 Z3100 123)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,Z1412,Z2300,Z3464⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4141,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,Z1534,Z2597,Z3688⟩⟩,⟨⟨⟨Z173,Z3896,Z173,Z173⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R u123 Z2941 123)⟩,⟨⟨(R Z404 u80 80),(R Z3973 u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1264,(R u98 Z2154 98),Z3182⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,Z1440,(R u48 Z2333 48),Z3538⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4165,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u16 Z1620 16),Z2656,Z3745⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3917,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1141,Z2011,Z2991⟩,⟨⟨(R u65 Z447 65),(R Z3994 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),(R u123 Z2210 123),(R u63 Z3232 63)⟩,⟨⟨Z664,(R Z4079 u103 103),Z664,Z664⟩,(R Z1469 u31 31),(R Z2377 u112 112),Z3585⟩,⟨Z934,(R u34 (R Z1729 u2 2) 34),(R u117 Z2733 117),Z3789⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3936,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1190,(R (R Z2062 u103 103) u112 112),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z524,Z4019,Z524,Z524⟩,Z1349,Z2258,Z3325⟩,⟨⟨(R Z718 u80 80),(R Z4113 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1504,(R u48 Z2456 48),Z3637⟩,⟨Z967,Z1781,(R u117 Z2787 117),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3869,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R Z1877 u53 53),Z2917⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3959,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1228,(R Z2112 u97 97),(R u123 Z3107 123)⟩,⟨⟨Z605,Z4044,Z605,Z605⟩,Z1421,Z2311,Z3488⟩,⟨⟨(R u48 (R u16 Z793 16) 48),Z4148,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,Z1539,(R (R Z2616 u55 55) u59 59),Z3706⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,(R u82 Z1103 82),(R u98 Z1938 98),(R u123 Z2954 123)⟩,⟨⟨(R u1 Z420 1),(R Z3978 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,(R u98 Z2161 98),Z3196⟩,⟨⟨Z633,Z4064,Z633,Z633⟩,Z1447,(R u48 Z2342 48),Z3543⟩,⟨(R u82 Z902 82),(R (R Z1653 u80 80) u95 95),Z2673,Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3921,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2017,Z3001⟩,⟨⟨Z455,Z4002,Z455,Z455⟩,(R u82 Z1319 82),Z2223,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z668 u79 79),Z4095,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1478,(R u63 (R u48 Z2390 48) 63),Z3596⟩,⟨Z938,(R u98 Z1739 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3794⟩⟩,⟨⟨⟨Z307,(R Z3940 u79 79),Z307,Z307⟩,Z1208,Z2076,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z530,Z4024,Z530,Z530⟩,(R (R Z1367 u31 31) u59 59),(R Z2270 u112 112),Z3335⟩,⟨⟨(R Z723 u80 80),Z4118,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1510,(R u117 Z2525 117),Z3644⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2805,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R Z2883 u55 55)⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,Z1214,Z2086,Z3087⟩,⟨⟨Z541,Z4031,Z541,Z541⟩,Z1398,Z2283,Z3390⟩,⟨⟨(R Z750 u31 31),Z4125,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1526,(R u34 (R u18 Z2560 18) 34),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1064 117),(R (R Z1900 u97 97) u103 103),Z2931⟩,⟨⟨Z391,(R Z3964 u79 79),Z391,Z391⟩,Z1236,(R u34 Z2122 34),(R u63 Z3127 63)⟩,⟨⟨(R Z614 u80 80),Z4050,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1428,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4154,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1546,(R u123 Z2635 123),Z3722⟩⟩,⟨⟨⟨Z194,Z3907,Z194,Z194⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z2968⟩,⟨⟨Z429,Z3983,Z429,Z429⟩,Z1286,(R Z2191 u59 59),Z3221⟩,⟨⟨Z643,Z4071,Z643,Z643⟩,Z1456,Z2362,Z3572⟩,⟨(R u82 Z910 82),(R (R Z1658 u80 80) u128 128),Z2690,Z3765⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3926,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2028 48),Z3013⟩,⟨⟨Z498,Z4012,Z498,Z498⟩,(R u82 Z1329 82),(R u48 Z2230 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z703,(R Z4104 u103 103),Z703,Z703⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3613⟩,⟨Z951,Z1751,Z2768,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u98 Z1839 98),Z2901⟩,⟨⟨Z319,Z3950,Z319,Z319⟩,Z1218,Z2094,(R Z3094 u59 59)⟩,⟨⟨Z548,Z4035,Z548,Z548⟩,Z1403,Z2295,Z3428⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4130,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,Z1530,(R u98 (R u82 Z2586 82) 98),Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u34 Z1911 34),(R Z2935 u59 59)⟩,⟨⟨(R Z401 u80 80),(R (R Z3969 u79 79) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1251,(R u98 Z2148 98),(R u63 Z3140 63)⟩,⟨⟨Z621,Z4055,Z621,Z621⟩,Z1437,(R u48 Z2330 48),Z3524⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4162,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1552,Z2653,Z3737⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3914,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R Z1982 u55 55),Z2977⟩,⟨⟨(R u65 Z441 65),Z3987,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),(R u123 Z2199 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z653,Z4076,Z653,Z653⟩,Z1466,Z2374,Z3578⟩,⟨Z917,(R u34 (R u1 Z1669 1) 34),Z2697,Z3774⟩⟩,⟨⟨⟨Z287,Z3932,Z287,Z287⟩,Z1186,(R (R Z2058 u103 103) u112 112),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z518,Z4016,Z518,Z518⟩,Z1341,(R u48 Z2240 48),Z3321⟩,⟨⟨Z715,(R Z4110 u103 103),Z715,Z715⟩,Z1501,(R u48 (R u16 Z2448 16) 48),Z3632⟩,⟨Z962,Z1765,(R u117 Z2781 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,Z1852,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z332,Z3955,Z332,Z332⟩,Z1225,Z2102,(R u123 Z3101 123)⟩,⟨⟨Z593,Z4040,Z593,Z593⟩,Z1413,Z2302,Z3465⟩,⟨⟨(R u16 Z789 16),Z4142,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1535,Z2598,Z3697⟩⟩,⟨⟨⟨Z174,(R Z3897 u79 79),Z174,Z174⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z2946⟩,⟨⟨(R Z405 u80 80),(R Z3974 u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1267,(R u98 Z2157 98),Z3184⟩,⟨⟨Z630,Z4061,Z630,Z630⟩,Z1441,Z2337,Z3539⟩,⟨⟨(R u18 Z896 18),Z4166,(R u18 Z896 18),(R u18 Z896 18)⟩,(R u16 Z1623 16),Z2664,Z3749⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3918,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2013 48),Z2992⟩,⟨⟨(R u65 Z449 65),Z3995,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1308 18),Z2211,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63)⟩,⟨⟨(R Z665 u79 79),Z4081,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1470 u31 31),(R Z2381 u112 112),Z3586⟩,⟨Z935,(R u98 Z1735 98),(R u117 Z2736 117),Z3791⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3937,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1191,Z2064,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z525,Z4020,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3327⟩,⟨⟨(R Z719 u80 80),Z4114,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1507,Z2488,Z3639⟩,⟨Z970,Z1782,(R u117 Z2788 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u117 Z1053 117),(R u117 Z1886 117),Z2918⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3960,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1230,(R Z2114 u97 97),Z3111⟩,⟨⟨Z606,Z4046,Z606,Z606⟩,Z1423,Z2320,Z3489⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4149,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,Z1540,(R (R Z2619 u55 55) u59 59),Z3716⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2958⟩,⟨⟨(R u1 Z421 1),(R Z3979 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,(R u98 Z2163 98),Z3198⟩,⟨⟨Z634,Z4065,Z634,Z634⟩,Z1452,(R u48 Z2343 48),Z3547⟩,⟨(R u82 Z903 82),(R (R Z1654 u95 95) u128 128),Z2678,Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3922,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),(R u48 Z2019 48),Z3003⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,(R u82 Z1322 82),(R u48 Z2224 48),(R u63 Z3268 63)⟩,⟨⟨(R Z670 u79 79),Z4097,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1479,(R u63 (R u48 Z2392 48) 63),Z3601⟩,⟨Z940,(R u98 Z1740 98),(R (R u117 Z2751 117) u125 125),Z3799⟩⟩,⟨⟨⟨Z308,Z3941,Z308,Z308⟩,Z1210,Z2077,(R u123 Z3068 123)⟩,⟨⟨Z531,Z4026,Z531,Z531⟩,(R u123 Z1371 123),(R Z2271 u112 112),Z3337⟩,⟨⟨(R u16 Z725 16),Z4120,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1513,(R Z2538 u97 97),Z3649⟩,⟨(R u18 Z985 18),(R u34 Z1810 34),Z2859,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u98 Z1829 98),(R Z2884 u55 55)⟩,⟨⟨Z316,Z3946,Z316,Z316⟩,Z1215,Z2088,Z3091⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,Z1399,Z2284,Z3403⟩,⟨⟨(R u16 Z779 16),Z4126,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1527,(R u34 (R u18 Z2561 18) 34),Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1065 117),Z1905,Z2932⟩,⟨⟨Z392,(R Z3965 u79 79),Z392,Z392⟩,Z1239,(R u34 Z2125 34),(R u63 Z3128 63)⟩,⟨⟨(R Z616 u80 80),Z4051,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1432,(R Z2327 u125 125),Z3500⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4155,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1547,(R Z2643 u119 119),Z3724⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3908,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z1959,Z2969⟩,⟨⟨(R u65 Z434 65),Z3984,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1287,(R Z2193 u59 59),Z3223⟩,⟨⟨Z650,Z4072,Z650,Z650⟩,Z1457,Z2363,Z3574⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1663 1) 34),Z2691,Z3769⟩⟩,⟨⟨⟨Z244,(R Z3928 u103 103),Z244,Z244⟩,Z1182,(R u48 Z2031 48),Z3015⟩,⟨⟨(R Z510 u66 66),Z4013,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1331 82),Z2231,Z3317⟩,⟨⟨Z705,(R Z4106 u103 103),Z705,Z705⟩,(R Z1498 u125 125),(R u63 Z2401 63),Z3614⟩,⟨Z952,Z1754,Z2773,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z320,Z3951,Z320,Z320⟩,Z1222,Z2096,(R Z3096 u59 59)⟩,⟨⟨(R Z559 u79 79),Z4036,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1404,Z2297,Z3445⟩,⟨⟨(R u16 Z785 16),Z4131,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1532,(R u98 (R u82 Z2587 82) 98),Z3684⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,(R u18 Z1077 18),(R u34 Z1916 34),(R Z2938 u59 59)⟩,⟨⟨Z402,(R Z3970 u79 79),Z402,Z402⟩,Z1260,(R u98 Z2151 98),(R Z3149 u53 53)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,Z1438,(R u48 Z2331 48),Z3525⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4163,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1606,Z2654,Z3739⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3915,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R Z1983 u55 55),Z2978⟩,⟨⟨(R u65 Z443 65),Z3988,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),(R u123 Z2204 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,Z1467,Z2375,Z3579⟩,⟨Z922,(R u34 Z1719 34),Z2699,Z3784⟩⟩,⟨⟨⟨Z288,Z3933,Z288,Z288⟩,Z1187,(R (R Z2059 u103 103) u112 112),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,Z1343,(R u48 Z2242 48),Z3323⟩,⟨⟨Z716,(R Z4111 u103 103),Z716,Z716⟩,Z1502,(R u48 (R u16 Z2450 16) 48),Z3633⟩,⟨Z965,Z1768,(R u117 Z2782 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z1854,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3957,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1226,Z2103,(R u123 Z3105 123)⟩,⟨⟨Z594,Z4042,Z594,Z594⟩,Z1415,Z2307,Z3467⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4146,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,Z1536,Z2604,Z3703⟩⟩,⟨⟨⟨Z175,Z3899,Z175,Z175⟩,(R u18 Z1089 18),(R u98 Z1936 98),(R u123 Z2952 123)⟩,⟨⟨Z406,(R Z3975 u79 79),Z406,Z406⟩,Z1268,(R u98 Z2158 98),Z3185⟩,⟨⟨Z631,Z4062,Z631,Z631⟩,Z1442,Z2339,Z3540⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4167,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R Z1628 u31 31),Z2665,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3919 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),Z2014,Z2997⟩,⟨⟨(R u65 Z450 65),Z3996,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1311,(R u123 Z2212 123),(R u63 Z3265 63)⟩,⟨⟨(R Z666 u79 79),Z4088,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1471 u31 31),(R u63 (R u48 Z2385 48) 63),Z3589⟩,⟨Z936,(R u98 Z1736 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3792⟩⟩,⟨⟨⟨Z300,Z3938,Z300,Z300⟩,Z1192,Z2065,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z528,(R Z4022 u103 103),Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),Z2265,Z3328⟩,⟨⟨(R Z720 u80 80),Z4116,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1508,(R Z2511 u53 53),Z3641⟩,⟨(R u18 Z972 18),(R (R Z1795 u97 97) u103 103),Z2793,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z1887,Z2920⟩,⟨⟨Z353,(R Z3961 u79 79),Z353,Z353⟩,Z1231,(R Z2115 u97 97),Z3112⟩,⟨⟨Z607,Z4047,Z607,Z607⟩,Z1425,(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4150,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,Z1541,(R (R Z2620 u55 55) u59 59),Z3718⟩⟩,⟨⟨⟨Z186,Z3903,Z186,Z186⟩,(R u82 Z1109 82),(R u98 Z1943 98),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z3980 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,Z2170,Z3199⟩,⟨⟨Z637,(R Z4067 u103 103),Z637,Z637⟩,Z1453,(R u48 Z2345 48),Z3559⟩,⟨(R u82 Z906 82),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2679,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3923,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2020 48),Z3004⟩,⟨⟨Z486,Z4005,Z486,Z486⟩,(R u82 Z1323 82),Z2226,(R u63 Z3269 63)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1481,(R u63 Z2394 63),Z3602⟩,⟨Z948,(R u98 Z1742 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3810⟩⟩,⟨⟨⟨Z309,Z3942,Z309,Z309⟩,Z1211,Z2080,Z3071⟩,⟨⟨Z532,Z4027,Z532,Z532⟩,(R Z1388 u95 95),Z2276,Z3339⟩,⟨⟨(R u16 Z726 16),Z4121,(R u16 Z726 16),(R u16 Z726 16)⟩,Z1515,Z2541,Z3651⟩,⟨(R u82 Z997 82),(R u34 Z1811 34),Z2871,Z3842⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
