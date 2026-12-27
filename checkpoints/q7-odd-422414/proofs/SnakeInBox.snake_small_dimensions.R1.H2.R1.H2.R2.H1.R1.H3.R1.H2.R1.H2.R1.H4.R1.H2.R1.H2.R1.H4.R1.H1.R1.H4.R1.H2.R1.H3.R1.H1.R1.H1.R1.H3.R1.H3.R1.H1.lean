import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241361010) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 6241853525) (lf 3162439)) (node (lf 14161436819) (lf 1396146674501828646) (lf 68725718605853) (lf 133050571571216)) (node (lf 120409073885339) (lf 103916399599773) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 123705863954589) (lf 6241755211) (lf 942171) (lf 131954281152576))) (node (node (lf 112710479126669) (lf 96768768688270) (lf 118761685926038) (lf 3318163)) (node (lf 47830836371463) (lf 66524816023607) (lf 1843297) (lf 128653061865496)) (node (lf 121506572181645) (lf 12953526433) (lf 1067481769849749676) (lf 13825851470)) (node (lf 123708011454609) (lf 1504246261309063238) (lf 2040001) (lf 13825253454))) (node (node (lf 113260302041231) (lf 106114751766673) (lf 119311441764505) (lf 3285391)) (node (lf 1253401) (lf 136902151184537) (lf 133606435250403) (lf 15369207836)) (node (lf 88521357615247) (lf 98531217785703672605851654) (lf 133605898215603) (lf 117659958689846)) (node (lf 1876149) (lf 62128917192781) (lf 3293455) (lf 123159932829786))) (node (node (lf 7674638256168252850312) (lf 133603213598867) (lf 6241869907) (lf 3383707)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 128108608643239) (lf 123155906297886)) (node (lf 35736342749201) (lf 14564335817) (lf 1693419988130267224) (lf 12483076154)) (node (lf 11342766217) (lf 63228026216531) (lf 3424567) (lf 15705350250)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 14832836821) (lf 3359055)) (node (lf 99516339658901) (lf 101717107957927) (lf 123709890978005) (lf 10939990040)) (node (lf 120409073868947) (lf 851282596235411612) (lf 130307900137643) (lf 1876131)) (node (lf 106113677910161) (lf 14027432139) (lf 745531) (lf 13825065027))) (node (node (lf 1171471) (lf 62126769446957) (lf 53332287348821) (lf 3473761)) (node (lf 118207768879251) (lf 106115288719541) (lf 12986944727638820388896) (lf 10201563160)) (node (lf 8117288054694580748428) (lf 614467) (lf 1657386792527921232) (lf 1425509)) (node (lf 1400995) (lf 113813078204559) (lf 136355549806784) (lf 133054732320846))) (node (node (lf 97316511015053) (lf 8855301943827363070096) (lf 136903762043081) (lf 3482023)) (node (lf 101715094462613) (lf 9150449853405299277976) (lf 827491) (lf 133051376877596)) (node (lf 87971601793174) (lf 127008023109831) (lf 133605831098546) (lf 126456051843126)) (node (lf 56628540137479) (lf 132505178595533) (lf 3359007) (lf 128657491050586))) (node (node (lf 1812111379) (lf 7852171315) (lf 121510733439179) (lf 10939924496)) (node (lf 32437673631771) (lf 35738222026797) (lf 127558852591782) (lf 131951999451166)) (node (lf 35736342732825) (lf 14564270217) (lf 16712114409) (lf 131953878499386)) (node (lf 15637815465) (lf 118211795902611) (lf 3350935) (lf 1015909)))) (node (node (node (lf 110511187435657) (lf 12684992653) (lf 9003002018649834406036) (lf 3539279)) (node (lf 1237015) (lf 101167352135830) (lf 121510733389981) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 129758144315562) (lf 16241680498)) (node (lf 106113677893785) (lf 14832771277) (lf 8389501021) (lf 15435874371))) (node (node (lf 43432789794827) (lf 97318524526737) (lf 53332287348761) (lf 3162467)) (node (lf 100615985488019) (lf 106115288719513) (lf 15101305049) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 16175177961) (lf 16107552880)) (node (lf 1384611) (lf 113813011087502) (lf 3285391) (lf 123159664394326))) (node (node (lf 97316510998665) (lf 102816619602099) (lf 136903762026649) (lf 3375481)) (node (lf 119307280490633) (lf 4094124059) (lf 1908965) (lf 11678236702)) (node (lf 1318945) (lf 1646665) (lf 112434676543674628493180980) (lf 136351656640566)) (node (lf 127005875364007) (lf 123709085573265) (lf 3522847) (lf 14630748250))) (node (node (lf 10403094675) (lf 12685058227) (lf 120960977617050) (lf 105562780467216)) (node (lf 50029859659787) (lf 35738221977629) (lf 62129454243913) (lf 1425443)) (node (lf 53330676293661) (lf 99740291233316286277107722) (lf 16712016089) (lf 12885450816)) (node (lf 129204361732267) (lf 133605361377491) (lf 3506497) (lf 131957099724906)))) (node (node (node (lf 1812062219) (lf 97318524510351) (lf 1540279456911376406) (lf 3424599)) (node (lf 47832447000599) (lf 35737953558581) (lf 1008927827197329564) (lf 119856968712216)) (node (lf 121508719730843) (lf 12953559225) (lf 68727060930637) (lf 12215238710)) (node (lf 123708011454621) (lf 14832738445) (lf 68726792364093) (lf 1015875))) (node (node (lf 113810124972175) (lf 132503030849705) (lf 66526963769417) (lf 3457383)) (node (lf 819742003801809042) (lf 136901614297241) (lf 15101272273) (lf 113260167282716)) (node (lf 1288047087694594062) (lf 1745101) (lf 1990771) (lf 102266795671606)) (node (lf 1482921) (lf 53331750412361) (lf 3449251) (lf 131955757547606))) (node (node (lf 6493974569610265067656) (lf 133602810945683) (lf 9150593986187843240136) (lf 3539321)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 1612345848116297798) (lf 10603749406)) (node (lf 53328528793629) (lf 14027399367) (lf 1117027414004498612) (lf 113262180548666)) (node (lf 3288670217) (lf 132505178546321) (lf 3326245) (lf 131956428636256))) (node (node (lf 12013723795) (lf 16443187381) (lf 53332555817045) (lf 119856431841296)) (node (lf 102815008792731) (lf 106115557187765) (lf 132506789404841) (lf 12483584058)) (node (lf 53330676293649) (lf 129207314800843) (lf 1024107) (lf 123158187999296)) (node (lf 1053937981860438178) (lf 981902380739747986) (lf 3227973) (lf 133057014022256))))) (node (node (node (node (node (lf 1335443) (lf 16644014200) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 14564368595) (lf 3162443)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 68725987057749) (lf 9664692240)) (node (lf 102815008776339) (lf 106115557138589) (lf 9150666052578913616040) (lf 14630469667)) (node (lf 88521357598865) (lf 7315497035) (lf 942139) (lf 133053792796736))) (node (node (lf 112711552966797) (lf 96768768655502) (lf 118761685827734) (lf 3375457)) (node (lf 47832447049751) (lf 66524279136297) (lf 53332555800657) (lf 131951596797976)) (node (lf 121508719730837) (lf 12953460897) (lf 1080994217999302828) (lf 14362722390)) (node (lf 417827) (lf 1504246261309063182) (lf 1974497) (lf 15369617486))) (node (node (lf 113261375897743) (lf 132503030833297) (lf 123709622509769) (lf 3375473)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 1053968771944571042) (lf 126454307012636)) (node (lf 87421577519247) (lf 118211393167559) (lf 134156727894226) (lf 119858981978166)) (node (lf 1026919682631073954) (lf 62128917192777) (lf 3522841) (lf 14630559834))) (node (node (lf 7674638256168252833928) (lf 6863008549520194945170) (lf 6241869899) (lf 83572547584016)) (node (lf 1269787) (lf 102816283967642) (lf 127008828350631) (lf 15369224222)) (node (lf 53328528793617) (lf 15638077641) (lf 1693419988130267192) (lf 15369453626)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3473719) (lf 16108003440)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 16443449557) (lf 3440975)) (node (lf 117108525703317) (lf 101717107957911) (lf 123709890977997) (lf 11678187544)) (node (lf 981871590655615122) (lf 864795044384964764) (lf 129207851638955) (lf 15704342563)) (node (lf 123705863954577) (lf 14832738507) (lf 8389566573) (lf 14362001475))) (node (node (lf 17043571204107) (lf 62126769446953) (lf 66526426882133) (lf 3490145)) (node (lf 100615985504407) (lf 101717107974297) (lf 1585320401323098144) (lf 86871887822876)) (node (lf 8117414157133615939732) (lf 680003) (lf 1657386792527921200) (lf 1876142)) (node (lf 1466531) (lf 114363102478534) (lf 3162371) (lf 136353267253326))) (node (node (lf 114908697059469) (lf 1466419) (lf 119311441666201) (lf 3506545)) (node (lf 101715094462601) (lf 1531963) (lf 860261) (lf 136349911810076)) (node (lf 87971601793166) (lf 117661570236615) (lf 2007157) (lf 128655075131446)) (node (lf 100617059377319) (lf 114912858316945) (lf 3440927) (lf 131956025983066))) (node (node (lf 5570224147) (lf 3825639445) (lf 121510733439131) (lf 11678122000)) (node (lf 50029859676187) (lf 35738222026781) (lf 127008761233574) (lf 133051511095326)) (node (lf 53328528777241) (lf 15638012041) (lf 16712114393) (lf 133053390143546)) (node (lf 12416524425) (lf 133605361361107) (lf 3375425) (lf 1876092)))) (node (node (node (lf 110512261243017) (lf 15906349229) (lf 1761367) (lf 3277139)) (node (lf 17044108140563) (lf 101167352037526) (lf 123709890928797) (lf 10201096216)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 129207784521898) (lf 16644333688)) (node (lf 123705863938201) (lf 15906513101) (lf 8389500989) (lf 15704342595))) (node (node (lf 43432789794823) (lf 132503030849709) (lf 66526426882121) (lf 3309923)) (node (lf 118208171532435) (lf 136902151184567) (lf 123709890961569) (lf 102265050841116)) (node (lf 1302559) (lf 1679561) (lf 16175177905) (lf 16241770610)) (node (lf 1417379) (lf 1712209) (lf 3293443) (lf 15369683030))) (node (node (lf 114908697043081) (lf 133602945179827) (lf 136904298930377) (lf 3424633)) (node (lf 119309428007061) (lf 3959840795) (lf 1941733) (lf 100066161770526)) (node (lf 18144022470681) (lf 5436416071) (lf 136905641320661) (lf 12214829110)) (node (lf 819750800968704162) (lf 123709085556881) (lf 3178789) (lf 15369764960))) (node (node (lf 12013707411) (lf 16443154611) (lf 120960977551514) (lf 9664225296)) (node (lf 50031738740763) (lf 68723839311925) (lf 62129454243881) (lf 1425571)) (node (lf 35736342700049) (lf 120410416455883) (lf 16712016057) (lf 113262583201856)) (node (lf 129205167038635) (lf 120410953375891) (lf 3522881) (lf 133056611369066)))) (node (node (node (lf 5033287691) (lf 97318524477583) (lf 1540278906820018198) (lf 3473751)) (node (lf 30238650327059) (lf 66524279136309) (lf 1008927827197264028) (lf 123155503644696)) (node (lf 121506840682645) (lf 12953559217) (lf 132507057873101) (lf 12483674170)) (node (lf 106113677861009) (lf 15906480269) (lf 14020088509751603462204) (lf 117661569302606))) (node (node (lf 113811198713999) (lf 106114751783057) (lf 66526963769369) (lf 3506535)) (node (lf 963857191877664914) (lf 106115288703129) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 1288047087694561294) (lf 125358554317000) (lf 64329148424243) (lf 105565330604086)) (node (lf 1876137) (lf 62128917192783) (lf 3482023) (lf 133055269191766))) (node (node (lf 7674566190327676371080) (lf 102816619585683) (lf 8265118743802991411352) (lf 3187075)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 1612345848116297766) (lf 113260301500446)) (node (lf 18144022437905) (lf 14564270279) (lf 1103514964915290292) (lf 117660227125306)) (node (lf 7046832169) (lf 8855446076609772716176) (lf 3277107) (lf 133055940280416))) (node (node (lf 14161207443) (lf 16443220149) (lf 53332555817037) (lf 123154966773776)) (node (lf 120407194837147) (lf 106115557187757) (lf 136904835915977) (lf 12886237248)) (node (lf 88521357631641) (lf 119860593524939) (lf 1024091) (lf 15369502784)) (node (lf 1053944578930204834) (lf 1089988771796639890) (lf 3260741) (lf 136355548954736))))) (node (node (node (node (lf 1327250) (lf 12684992683) (lf 14832804051) (lf 3244363)) (node (lf 86321931657363) (lf 1396146674501730326) (lf 68725987057741) (lf 85772107743256)) (node (lf 120407194820755) (lf 106115557073053) (lf 1925227) (lf 14631067738)) (node (lf 106113677910169) (lf 6241787981) (lf 876635) (lf 136352327729216))) (node (node (lf 94568470151309) (lf 96218677297294) (lf 118211594469526) (lf 3408225)) (node (lf 87421443301523) (lf 66524279136281) (lf 53332555800609) (lf 133051108442136)) (node (lf 121508719730829) (lf 869298094524989600) (lf 1974385) (lf 14631157850)) (node (lf 811043) (lf 1504246261309030414) (lf 1974465) (lf 128656685744206))) (node (node (lf 1187857) (lf 106114751733905) (lf 136904298930391) (lf 3441009)) (node (lf 84628054252200188107210760) (lf 9150449853405433594024) (lf 1089997568963535010) (lf 128653330300956)) (node (lf 720663361889681550) (lf 127007486189767) (lf 134156727894194) (lf 123157516910646)) (node (lf 1368103) (lf 62128917192721) (lf 3244315) (lf 15369715802))) (node (node (lf 1204243) (lf 8929043885775664726162) (lf 6241869851) (lf 85771570872336)) (node (lf 17044376608787) (lf 1548349) (lf 127558852821190) (lf 126454441230366)) (node (lf 53330676293663) (lf 14027399305) (lf 1693419988130136120) (lf 126456320278586)) (node (lf 12416589993) (lf 120410953392339) (lf 3506487) (lf 16242221170)))) (node (node (node (lf 4764917767) (lf 11879686285) (lf 16443482325) (lf 3457359)) (node (lf 954862087250813074) (lf 101717107859607) (lf 123709890977949) (lf 100065759117336)) (node (lf 981886983952621714) (lf 1581121) (lf 129758144512202) (lf 15704809578)) (node (lf 123708011454623) (lf 15906480331) (lf 8389566557) (lf 14630469699))) (node (node (lf 17043571204103) (lf 62126769446929) (lf 53332287348809) (lf 3514795)) (node (lf 118208171548823) (lf 136901614297269) (lf 1585320401323032608) (lf 10940022812)) (node (lf 8117414157133615939724) (lf 811075) (lf 1657386792527724592) (lf 15436464230)) (node (lf 1859747) (lf 114363102478478) (lf 3187075) (lf 13825441870))) (node (node (lf 97316511015049) (lf 63225878470707) (lf 136903762043033) (lf 3309941)) (node (lf 119309428007063) (lf 33539064487963) (lf 893029) (lf 10469998620)) (node (lf 87971601760398) (lf 126457663258823) (lf 68727597867123) (lf 131953610063926)) (node (lf 127005338443943) (lf 123709085573321) (lf 3473695) (lf 133055537627226))) (node (node (lf 3422773267) (lf 4094074901) (lf 120410684874907) (lf 100065222246416)) (node (lf 32437673615379) (lf 68723839311931) (lf 1908841) (lf 136350046027806)) (node (lf 35736342732817) (lf 1663051) (lf 16712114361) (lf 136351925076026)) (node (lf 15637881001) (lf 120410819158163) (lf 3440961) (lf 128658296356966)))) (node (node (node (lf 109962438246537) (lf 15906218125) (lf 1540279456911474758) (lf 3342675)) (node (lf 30238650343447) (lf 100617260679318) (lf 123709890863261) (lf 113259898847256)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 1941613) (lf 1015843)) (node (lf 106113677893777) (lf 14027432077) (lf 8389369917) (lf 16107044931))) (node (node (lf 9961376916589078724614) (lf 106114751783081) (lf 66526426882073) (lf 3359079)) (node (lf 118209782145171) (lf 101717107875993) (lf 15101305041) (lf 105563585773596)) (node (lf 17044242358287) (lf 1745097) (lf 16175145137) (lf 16644423800)) (node (lf 1482915) (lf 53331750412365) (lf 3326211) (lf 126458199326806))) (node (node (lf 114910844559501) (lf 102816485367955) (lf 123709622395033) (lf 3449251)) (node (lf 119309428007049) (lf 103916399648939) (lf 2007269) (lf 102265185058846)) (node (lf 18144022470673) (lf 7047094345) (lf 136905641320629) (lf 105565599039546)) (node (lf 1035923583082487970) (lf 132505178579089) (lf 3260709) (lf 126458870415456))) (node (node (lf 14161191059) (lf 12685090997) (lf 120410617757850) (lf 113259361976336)) (node (lf 85232590957988797898440714) (lf 68723839311917) (lf 108807751456828358694338600) (lf 12215148598)) (node (lf 53328528744465) (lf 129206509478091) (lf 1121530463204868280) (lf 117660629778496)) (node (lf 129205167055019) (lf 133605092909203) (lf 3547567) (lf 136355146301546)))) (node (node (node (lf 5033385995) (lf 96218744414351) (lf 119311441748167) (lf 3490135)) (node (lf 47830836371475) (lf 35737953558569) (lf 995415378645057692) (lf 15369175064)) (node (lf 121508719763613) (lf 12953559201) (lf 132507057873069) (lf 12886327360)) (node (lf 123705863905425) (lf 8707854109071898132620) (lf 2040049) (lf 119860592590926))) (node (node (lf 113811198828687) (lf 132504104607919) (lf 123709622509781) (lf 3539303)) (node (lf 963870386017198226) (lf 136901614280857) (lf 1859683) (lf 119857237147676)) (node (lf 1288046537603203086) (lf 1630279) (lf 134706483716307) (lf 12214362166)) (node (lf 1482925) (lf 53331750412305) (lf 3514795) (lf 136353804124246))) (node (node (lf 7674638247921714299016) (lf 133603213631667) (lf 9150593986187708924056) (lf 3391869)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 1612345848116068390) (lf 117658348077086)) (node (lf 35736342749209) (lf 15638012103) (lf 1117027413064843444) (lf 119859250413626)) (node (lf 11879653543) (lf 1728595) (lf 3309875) (lf 136354475212896))) (node (node (lf 12013756563) (lf 1499191) (lf 68725987057755) (lf 128652524994576)) (node (lf 102814874558611) (lf 106115557187741) (lf 136904835915945) (lf 1335363)) (node (lf 88521357631633) (lf 128656686547147) (lf 1024059) (lf 126456722931776)) (node (lf 1417261) (lf 5973385299) (lf 3293509) (lf 16107143280))))) (node (node (node (node (lf 1006706695) (lf 11611234445) (lf 16443416787) (lf 3342667)) (node (lf 99516071190675) (lf 1396146124410372118) (lf 68725987057693) (lf 86871619387416)) (node (lf 120409073901723) (lf 864795044787683500) (lf 130307900334283) (lf 15033720928)) (node (lf 123705863954585) (lf 7315628109) (lf 876603) (lf 12885917760))) (node (node (lf 112161730035853) (lf 1450033) (lf 1777753) (lf 3440993)) (node (lf 100615582834835) (lf 66524816023577) (lf 1585320401323098192) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 581699) (lf 62129454063665) (lf 15033811040)) (node (lf 1368227) (lf 1504245711217672206) (lf 1843393) (lf 131955220676686))) (node (node (lf 79724190736521) (lf 132503030800529) (lf 123709622509721) (lf 3457393)) (node (lf 84122774184073) (lf 9150418326558640242840) (lf 1089999767986790562) (lf 131951865233436)) (node (lf 720663361889681550) (lf 127008023060679) (lf 134156727763122) (lf 15369420854)) (node (lf 56628540153895) (lf 123709085573325) (lf 3522845) (lf 126458467762266))) (node (node (lf 1543675923) (lf 1482805) (lf 6107586587) (lf 86871082516496)) (node (lf 17044376608779) (lf 35738222026805) (lf 127558852821158) (lf 128653464518686)) (node (lf 18143888220177) (lf 15638143177) (lf 1693419987324829752) (lf 128655343566906)) (node (lf 11879653513) (lf 133605092925651) (lf 3522871) (lf 16644874360)))) (node (node (node (lf 92919001391241) (lf 15906250925) (lf 14832803989) (lf 3490127)) (node (lf 954862087519248530) (lf 101167352135846) (lf 121510733455517) (lf 102264782405656)) (node (lf 1286173) (lf 35738222010417) (lf 129758144512170) (lf 16107462768)) (node (lf 88521223381137) (lf 13758980237) (lf 8389566525) (lf 15033172035))) (node (node (lf 43432789811215) (lf 106114751783085) (lf 66526963769431) (lf 3539297)) (node (lf 118209782161559) (lf 106115288719529) (lf 1585320401054597152) (lf 11678220316)) (node (lf 8117414155484147122316) (lf 696397) (lf 1657386792259289136) (lf 15704899690)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3227907) (lf 119861129461846))) (node (node (lf 114908697059465) (lf 92487031319405306755432466) (lf 123709622493337) (lf 3252619)) (node (lf 101715094446217) (lf 4094124083) (lf 1876195) (lf 10940039198)) (node (lf 87421510402190) (lf 126458200129735) (lf 68727597867093) (lf 133053121708086)) (node (lf 127005875314855) (lf 114912858284177) (lf 3490079) (lf 136354072559706))) (node (node (lf 10134659219) (lf 12416622771) (lf 120960977617098) (lf 102264245534736)) (node (lf 32437673615371) (lf 68723570860061) (lf 66528037642343) (lf 10604216350)) (node (lf 53328528777233) (lf 58829979639883) (lf 136905641107641) (lf 12483264570)) (node (lf 102816082665643) (lf 133604958691475) (lf 3473729) (lf 15436054630)))) (node (node (node (lf 109962438312073) (lf 97318524510375) (lf 1540279456911474710) (lf 3359063)) (node (lf 47830836387863) (lf 1515577) (lf 1008927827197329612) (lf 117657945423896)) (node (lf 103914386186381) (lf 1441187618644951072) (lf 68727060930667) (lf 1335420)) (node (lf 123705863938193) (lf 15906611405) (lf 68727329235005) (lf 16643981379))) (node (node (lf 96217938927759) (lf 97318524493969) (lf 66526963769429) (lf 3424615)) (node (lf 118209782210711) (lf 136901614297257) (lf 15101304993) (lf 10469531676)) (node (lf 1288047087694594070) (lf 1876169) (lf 1085497268139327664) (lf 1425532)) (node (lf 1417385) (lf 62127843434573) (lf 3350935) (lf 128657222615126))) (node (node (lf 114910844690577) (lf 133603213615283) (lf 136903761928345) (lf 3506553)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 1892455) (lf 105563719991326)) (node (lf 35736342749213) (lf 7047159881) (lf 134706483601589) (lf 12482797626)) (node (lf 1035927981128999074) (lf 123709085524113) (lf 3309861) (lf 128657893703776))) (node (node (lf 10403111059) (lf 12416622741) (lf 1810525) (lf 117657408552976)) (node (lf 87421711769747) (lf 68723839311901) (lf 132506789404873) (lf 12482723875)) (node (lf 53330676293657) (lf 129207314784459) (lf 1024115) (lf 119859653066816)) (node (lf 837765199746654370) (lf 133605361344659) (lf 3178821) (lf 15704490090)))) (node (node (node (lf 95118293082253) (lf 96768768688294) (lf 118761685926086) (lf 3539287)) (node (lf 30238650327047) (lf 35737953558553) (lf 1008927826794610844) (lf 126454038577176)) (node (lf 103914386137229) (lf 12953526449) (lf 130307900154029) (lf 1425475)) (node (lf 123708011454617) (lf 1695823) (lf 2040033) (lf 123159127523406))) (node (node (lf 95668115996815) (lf 132503030849681) (lf 136903762043093) (lf 3309929)) (node (lf 963870386419851410) (lf 106115288604825) (lf 106994141370980030466244642) (lf 123155772080156)) (node (lf 88521357615255) (lf 56630687948871) (lf 134706483716275) (lf 113261912113206)) (node (lf 1876141) (lf 62127843434513) (lf 3547567) (lf 14362312790))) (node (node (lf 7674638256168252850316) (lf 133602945163411) (lf 1794139) (lf 3416479)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 1612345298024710182) (lf 119857371365406)) (node (lf 53328528793625) (lf 13490512009) (lf 2039929) (lf 123157785346106)) (node (lf 12416524455) (lf 47834460741651) (lf 3359031) (lf 15033401440))) (node (node (lf 14161240211) (lf 31339772698647) (lf 53332555816989) (lf 131951059927056)) (node (lf 120407060603027) (lf 103916399665309) (lf 8855486620552901755048) (lf 13825761358)) (node (lf 106113677910173) (lf 128657491853515) (lf 942187) (lf 128655746220096)) (node (lf 4094042157) (lf 7852433491) (lf 3342661) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c72402c3f1083d 0xe82403c66b045a 0xd8419d48098776 0xec41ac83ac9017) (w 0x203e403852e901b 0x1722408c6610c69 0x204e2f585c98cc2 0x3cc09b4815826e)) (q (w 0x20661e583ac902f 0x16fc2f9481b8076 0xc5c2de85f08be7 0x1954329481d8b9e) (w 0x1912410c5ed103f 0x1392411c6530caa 0x112c19d48258982 0x194c32a8626904f))) (q (q (w 0x1594414c4af0ca7 0x20b60b284ae9057 0x188a417c4ef0ac1 0x20ce09d88318b92) (w 0x20d636f85890da9 0x20ba41bc6610ca1 0x19843114839903e 0x20f640886509077)) (q (w 0x20fe277882f09b2 0x6bc2fe86210bad 0x19542f648418662 0x18e62dd86389087) (w 0x11ba422c1df0521 0x78c281484786f2 0x212e1f8846e9093 0x190a426c3891015)))) (q (q (q (w 0xf3c19d484f8cc2 0x97c14843cb8796 0x138c14a43cf814e 0xd3a428c25f0a92) (w 0x1742429c3b1101a 0x7d411245bf8b7e 0x215e12e829090ab 0x205a42cc25d05b9)) (q (w 0x1dc0a548178146 0x40c16f485b829a 0x7d436a485d84c2 0x16243e0485f8da2) (w 0x218e048829090c3 0x219626f81c50529 0x219e2c285870eb9 0xa3a434c10508e1))) (q (q (w 0x21ae0e784e903da 0x19ea407c4ef101d 0x12436c16502c2 0x532437c1ab04c2) (w 0xa84140418b8316 0x21c613c855c8503 0x21ce1ac83610845 0x18d6294884f0c69)) (q (w 0x98a411c8230a55 0x6340a6487584de 0x2136201884c90ef 0x4ea43cc1d109cd) (w 0x53243dc3151026 0x1c04002487d815a 0x1bd637a800490ff 0x18aa440c7170009))))) (q (q (q (q (w 0x22162f888838c5a 0x19243064887895a 0x222e316860e9113 0x12b22dcc5b90bc1) (w 0x3fc002488d9062 0x1d742bd876e911f 0x1be4447875c9123 0x1c1638280048ebb)) (q (w 0x1d763ae810101fa 0x12443c8870629 0x1c1c00246fb8df6 0x1be637c80048e0f) (w 0xeaa447c3cd0675 0x122c44748938692 0x209e2208826911f 0x121e3c3c70675))) (q (q (w 0x19842ef47098e12 0x20864108564912b 0x179244bc8950bd5 0x17962e782850b7a) (w 0x172c30cc6550c31 0x185a44dc4191133 0x227e328889d8cc2 0x182a450c5b90b95)) (q (w 0xa843de48a38c32 0xa52452c7750e82 0x227431148a783a2 0x197632f865c9153) (w 0x1f722dec5bd0b9d 0x173e3a287790542 0x1c5c39b822f0385 0x16c42ed465f8fd6)))) (q (q (q (w 0x1cda2d8c5d5049e 0x70a2eac65f046a 0xcc22edc7b30e02 0x1c5c0e1465f8bee) (w 0x16dc2ec47018fd6 0x2940a445b7835e 0x151238bc1030bb3 0x22ae26787b389aa)) (q (w 0x1082456c107029d 0x6ac14a48af87e6 0x40c38248b1834e 0x7d410f48b3820e) (w 0x22de0fa8510916b 0x1245cc03d029d 0x130428748bb80fa 0x22fe0828148917b))) (q (q (w 0x188c460c6610c11 0x231626085489187 0xe94463c8890b99 0x73427c84e89193) (w 0x1c84464813a9197 0x16243e448cd8da2 0x892433c8670ece 0xbac36648cf83a2)) (q (w 0xbdc39b48d185da 0x207409d48d38d5e 0x235e379800491ab 0x12458c8b10009) (w 0x13542a146ff8dfe 0xfa421048d9899e 0x69c0ea48db8882 0x237612d829083ab)))))) (q (q (q (q (q (w 0x16ec32348df814e 0x1c8c217873491c3 0x1f7c24087c091c7 0x84c28844818d7e) (w 0xe241bf48e5840a 0x239e0bd81488713 0x6f416248e9815a 0xe2c1be48eb836e)) (q (w 0x5221bec47108ea 0x19442b348ed81ee 0x23c61d983ae91df 0xb7a290c4d30a41) (w 0x16aa479c26f04ea 0x6bc00085d30cb6 0x23de1b4801491eb 0x23e63fa82a10efd))) (q (q (w 0x16ae2d685ab0001 0x127a2d6c1050e0d 0xa8435348fb880a 0xa8438e48fd853e) (w 0x41c23848ff8e32 0x6b426784c49203 0x240e2778566898b 0x17ba427c84f0c11)) (q (w 0x7d411045bb8b76 0x16ee2dd8646920b 0x11d2323c2a10dad 0x522483c10907e6) (w 0x225c141490980f6 0x424238490b8626 0x8141058220921b 0x24460ee8220921f)))) (q (q (q (w 0x17862f088430625 0x2202301c65b0c05 0x12244474843820a 0x244e01e88d6911f) (w 0xd3248ac2a50f09 0x245e212842106b6 0x110c48cc3430845 0x24761f884749237)) (q (w 0x18da259c4b30841 0x21140ea46378caa 0x21161a483b08cab 0xcea48fc48b08e5) (w 0x122c23749218916 0xbbe17786b49247 0x1084492c4090675 0xeb2439c39110e6))) (q (q (w 0x12cc2384927807a 0x24a61ad84208967 0x11c241bc8370c11 0x1dc238492b8716) (w 0x24be0de8248925b 0xcea426c84d0845 0x2482498c43d0886 0x10d42b249338912)) (q (w 0x24de12582e2926b 0x158a49cc59f0ef1 0x74c273493b8a96 0xf1e1e683c6927b) (w 0xa521e6c1df03a9 0x1a24002493f8caa 0x250613d855c8d13 0xa520d8c1b10009))))) (q (q (q (q (w 0x1dc43b494384ba 0x97417149458296 0x130e26784c2928f 0x126a4a4c35b0695) (w 0x12ba24cc4990672 0x18b4325449b878a 0x25361f884209297 0x11c44a7c40d0a85)) (q (w 0x61c38b495187d6 0x25561bc83aa92a7 0x1cb419f8721078e 0x255e19e872b0982) (w 0x12aa4acc48d08e1 0x24a4212495b8862 0x16c62d881ae9253 0x257609b8899082d))) (q (q (w 0x11dc09b88310955 0x24ae495847492bf 0x15224b0c097026d 0x138c262496384ba) (w 0xd8c1ac84e892cb 0xa0c450813a92cf 0x25ae17b831292d3 0xb7a410c8210625)) (q (w 0x142c171496d820e 0x129a4b7c10708ea 0xd7c00b49719186 0x106445484ae802f) (w 0x1154227833a92e7 0x9cc13d82dc92eb 0x25e641884ae92ef 0x159a4bdc0e9026d)))) (q (q (q (w 0x20a6277843b1052 0x258404b84311135 0x25fe1a4842492fb 0xc2a488c9110449) (w 0xe41d749818b4e 0x60e0c1814c9307 0x1512315c94b0c55 0xf0c294494b84ba)) (q (w 0x3e40a543c389e2 0x52a278c03902fa 0x261e0be898581f6 0x12bc4c4c8c30741) (w 0x263623f86ae9317 0x105a4c7c8a10505 0x174430b813708ce 0x18bc31185f50cc2))) (q (q (w 0x105c44c813a88cf 0x185e4bc81368ba3 0x4da4bcc3bb0a51 0x1cda44dc0a31136) (w 0x13e427349918af6 0xee42574993839e 0x26561de866a8773 0x1cda2ffc5ff0661)) (q (w 0x20ec2ef49978afa 0x23fc0b282830956 0x1c922efc7190e3a 0x18d426c483b9322) (w 0x2640bb89728c6b 0x1876316861c9333 0x22ea4cdc57d0e35 0x11bc20685470de6))))))) (q (q (q (q (q (q (w 0x124cec83b08ea 0x1c924cfc42100f2 0x22ec23849a18af6 0x1524206883b1177) (w 0x267428386f30a86 0x18bc2f9896a933b 0x26960a8814a9347 0x1c722f3c5f50bcd)) (q (w 0x266434549a78b42 0x268e4d184aa9333 0x129a4d4c9970e35 0x107a4d5c5290c56) (w 0xd3c1d5434d869a 0x26be4188138935b 0x75614781b903a9 0xe344c8846f0e49))) (q (q (w 0x1cac4ce833b072e 0x26c60518136933b 0x1c944d9c3f711ad 0x1a2a4cec99d1322) (w 0x196c2fb49b5833a 0x20ea2fbc3310c62 0x1932318c33b07d6 0xcc42a885fd0c42)) (q (w 0x193627784d88aa3 0xe824dbc19d0cd5 0x186420b49b986da 0x1ec14849bb8c4e) (w 0x17e62fc8330937b 0x13aa4dfc34b09c9 0xb7a424c4e51092 0x15ac21049c184f6)))) (q (q (q (w 0x27161ba89ac9387 0x13fa491c3771245 0x42400249c783c6 0x24ac379857d0e36) (w 0x15ec392872b0676 0x22a425349c98e6e 0x17f419849cb8832 0x27361bb846e8bfb)) (q (w 0x150c2a482730ab9 0xa9c0b48312939f 0x274e329856093a3 0x1a2a4eac1590955) (w 0x109c21d84210152 0xe8c46184ac93af 0x198430488089187 0x276e21f899e93b3))) (q (q (w 0x11d416dc2db1335 0x11444cc49dd8a22 0x5442564999884e 0x41c238814908ee) (w 0xa0c04880a30da2 0x1c644cc8575052e 0x15f4276871b04ba 0x188c2f1863b09b2)) (q (w 0x183c33086490c5a 0xeec40486090c1a 0xdb41bc8721067e 0x92c2a184bd13ba) (w 0x1c8c2a985470e6e 0x1c9c398871d13b6 0x1c942cf859d0b42 0x1cb44ce86f31322))))) (q (q (q (q (w 0x178e4e485530a8e 0xa0a306c9711011 0x20dc41746498146 0x10f41a648379012) (w 0x26661bd850c92e3 0x1cc24edc1c5051d 0x1c6a4efc72d0c9a 0x1cdc4f0c57d10de)) (q (w 0x26dc25d49e38a8e 0x266a4dbc3b3077e 0x277c47f84bd12c6 0x18b4328863b0ac6) (w 0xe84304860f0cc2 0x183e396873109de 0x10d415388d31041 0x19ac3458151032e))) (q (q (w 0xecc1df89b70976 0x169c398871d0c1e 0x1cb419f87370b46 0x14dc1d9898a8c1f) (w 0x6dc10581650a02 0x25bc080830b0da2 0x15f4285871b05ba 0x267439589e10a92)) (q (w 0xcfc1b687370bc6 0x1c942d2871d0e5a 0x238c41b87311322 0x1c8419f860f0e4e) (w 0x11bc238884706da 0x278c2a58557081a 0x1cb42f187351392 0x178e39189910e4a)))) (q (q (q (w 0x27242f1840b13c5 0x183e423834c8bc7 0x1bcc1a684091175 0x27244c887250bc6) (w 0x277439b462d8a8e 0x1c944ce862d06f2 0x183a316c5471322 0x178c316840b081a)) (q (w 0x178e4e489910e4a 0x1832307c2fd05bd 0x11dc390833f0776 0x11d4238836d06f2) (w 0x18b619f88088c1b 0x97c0db85031279 0x154c437800503ee 0x7da41bc5490a86))) (q (q (w 0x20da45dc2d5040a 0x20de39586f30b46 0x1cac41b859f139d 0x26742f188bd0982) (w 0x238c2768560906f 0x25422b0c735137e 0xdec39b854905b6 0xd2420f42db8672)) (q (w 0xb6c1bc89a0927b 0x130428688bd0e6e 0x263216dc5e3133a 0x1f403984a7025e) (w 0x19442b0800513ae 0x202430486610c46 0x1bcc39a8849067a 0x1c8439883bb0e56)))))) (q (q (q (q (q (w 0x15a44cf89be825f 0x150c2a5812f0ad6 0x4be37985491176 0x1c94097859d139d) (w 0xddc1c58375071e 0x20dc39382db0676 0x1304286836d0e56 0x4be4ce85e3117a)) (q (w 0x4e216dc2a71041 0xcf41d2438f805e 0xbc46481388ac3 0x130e0d684c28bc7) (w 0x156a0e9c1a703a5 0x6b4263455b89aa 0x9960d58264898f 0x7ea0fbc1a903ed))) (q (q (w 0x6a40fc41fb8352 0x75e0d381d683f3 0x98a2acc4d50ab1 0x135443842638356) (w 0x157626a855c8c13 0x140a27fc4d109fd 0x134c291450389a2 0x140626885008a47)) (q (w 0x2502330c1ab10e9 0xca41b846f3881a 0x13d626584f486e3 0xf8a127c1a3049d) (w 0xc9c1a043e38656 0x6960d284be8683 0x225fc0a911b5 0x16d400045b38b66)))) (q (q (q (w 0x62d780008b6b 0x6ba2d7c5d3035d 0x17ec19841af8bae 0x170e2fa85c28663) (w 0x18022e3c5f50b8d 0x193c00045d38cb6 0x175e32785f88003 0x1702198c6410661)) (q (w 0x18842d945c18c42 0x17d631085fc8b67 0x122dac5e90b69 0x6d400241a7834e) (w 0x6b60d68004836b 0x120d4c1a90009 0x6cc00241ab8356 0x17a637e80048367))) (q (q (w 0x122fcc6cf0009 0x1c3c00245fb8e22 0x180635680048bfb 0x12310c7130009) (w 0x19a400246418e1a 0xe00181c2800b 0x696264832d0349 0x1bca0e1c4cf098d)) (q (w 0x57c4be44c789aa 0x1cac318812e8993 0x10cc21585f48c63 0xecc1e9880e8857) (w 0x193e31981a48867 0x12ec345819d0049 0x10cc2138435073a 0x191408081f3082a))))) (q (q (q (q (w 0x18ec31b871b0c3a 0x1cc439a89df0afa 0x1cb42d385a30b3e 0x12f4288848b08e6) (w 0x255c39b83770a1a 0xfc41bb87230a1a 0x4bc1ee899d1076 0x6a2012c6310672)) (q (w 0x6aa0cec33b07de 0x1fc0d3439d8102 0x140c0fb82df09ce 0x15740dc81bd04f6) (w 0x168c2cf839d0a8a 0x4bc395819d0672 0x944ce84c1117a 0x6761458660804b))) (q (q (w 0xc4a219c5790e6d 0xa9c18b463185d6 0xb7c10281f88cb7 0x16ec296466985c6) (w 0x16cc2ee46ad862a 0x159444f84168bbb 0x10ce219872e8d9f 0x228c1d34025804a)) (q (w 0x1bce04880290832 0x152237ec405129d 0x4e2386c545080e 0x1c461d3870f918e) (w 0x4ec050809d0b69 0x201c4698314813b 0x20de05881ac8e27 0x235a438c08107f1)))) (q (q (q (w 0x1c3c1d148758006 0x97c05882908e1f 0xbb4080871a9177 0x23264b583130d5e) (w 0xc4a367c0990d9d 0x82429148db9026 0x14344a7c5131283 0x1b3e15286ce92af)) (q (w 0x174231fc5f50c7d 0x174621a809702b6 0x10844bec07711ad 0x10844be8470931b) (w 0x1ccc2bb873692fb 0x1b4401785d09337 0x17460cf818d0d16 0x267e1b680e308e5))) (q (q (w 0x26de1ee836d08dd 0x14ba4abc37912ad 0x1a2a4e4c3170b76 0x64c38e88070cb6) (w 0x196e0cb81510332 0xc4a43ac72b10e9 0x13dc27249d782ee 0xa424eec4c1068e)) (q (w 0x13044e749e18556 0x2796260850c93c7 0x16d24f3c3470845 0xe941d0801b0012) (w 0x106403583e293d3 0x27a430a49eb882a 0x105420c806b07c6 0x4bc1a8833080d7)))))))) (q (q (q (q (q (q (q (w 0x10544f583dd0c26 0xcc6399871f0e52 0x1cac19d83eb025d 0x146c1bb850c86a3) (w 0xe8400d83708c27 0xfc44be49eb874a 0x27b61bb835092fb 0x27be18988850955)) (q (w 0x1cac4f18335025d 0x27a64f4860693e3 0x148a4f9c9b313e1 0x144c4ce82090666) (w 0x266a4fac4c113ca 0xd7427349f393e6 0x26ec25549f789d6 0x27ce4f984329377))) (q (q (w 0x25dc09783350ab9 0x258c2a384c30a16 0x226c38c49f984ba 0x1abc368815913f2) (w 0x11bc0718101020e 0x26a4396833f08e2 0x1c8c471899b13e6 0x157430481d49353)) (q (w 0x10541ff882e83ab 0x230444e881f00d6 0xeec25386230c4e 0x40416f49f9867e) (w 0xcd42a3849f098e 0x1c6c097825d0666 0x1cdc2bc857d0e5e 0x1bcc0a449fb8942)))) (q (q (q (w 0x26544c546f38296 0x1bce379815102fa 0xb8c051824b0bbd 0x273c379850b0da2) (w 0x40423a836d0b4a 0x4bc1998335093e 0x15e42be872f0e36 0xcfc250872b0e6e)) (q (w 0x27e439889fb0e32 0x117c29c872d08ee 0x1c7c37887350e46 0x238c4cd89f31352) (w 0x1bce13d855c8bbf 0x1abc368848713a9 0x266a471c101020e 0x177e41d85df1366))) (q (q (w 0x13044f2838b1331 0xb841388264932b 0x188c47149a985c6 0x24409b87370b92) (w 0x109c097835b084a 0x1abc0ac80e312fa 0x11c408386d10202 0x265c38d843307e2)) (q (w 0x4da219c5df1336 0x21bc171488d911a 0x24744eac50b11c7 0xcd44e7849f0202) (w 0x15e4397812f0666 0xfc4250872b0e6e 0x27e6152882893e7 0x265c38d89f31335))))) (q (q (q (q (w 0x1512219c5df0866 0x10cc41d45df84ae 0x11cc03f83fa8867 0xce424583771246) (w 0x20ee03e829087f7 0x265e21985a30e4d 0x1c724f9c3dd0829 0x234c4e847138e26)) (q (w 0x5b438948d38d5e 0x1c4e33586af0e3a 0x1c7438988d31369 0x145e28b872e936b) (w 0x145a4e8c8250e59 0x201c396852d104a 0xf5c1b18359101e 0x148a28bc0250766))) (q (q (w 0x196c4da480783e6 0x27d423489e28cb7 0x17cc46949b58e56 0x11542b3868b0cb2) (w 0x16ec40749fb884e 0x16ee1d983d70e26 0xcd439589b313c5 0x11c444e89f28e27)) (q (w 0x27ec2b381010ca2 0x109c22a868b054e 0x11cc46089b8901f 0x16ec28b81010c86) (w 0x13bc40784bb0766 0x1cd4389872d067e 0x942be871b0e46 0x1cbc4cb871d0e62)))) (q (q (q (w 0x1c942bb87330af2 0x10cc39387370af6 0x23fc46f88d68a2f 0x254c46b45bb852e) (w 0x16ec4b581570da2 0x1abc39b88d30d16 0x14322ddc71d091a 0x273c2348513100e)) (q (w 0x17ac40889df097a 0x26d4396833f0b76 0x1c8c39a872b0a2e 0x15e4397857b0e4a) (w 0xcd4199857d0e36 0x1cdc2bb8733004a 0x169c4cb84330e4e 0x14a228bc4330e4e))) (q (q (w 0x10ac403c3b70a32 0x273c31983dd082a 0x13bc4ef84bd034a 0x1cac389872d067e) (w 0x1cbc391871f0e52 0xcd42bd87250af2 0x1cdc2bb8733004a 0x23842f58811113a)) (q (w 0x1cc428b865b0bde 0x1cd42198727132e 0xcfc4f8872c8cb7 0xefc2e888cd07ba) (w 0x1a2c3358097005e 0x6340cf81a10da2 0x1cc428b81510cb6 0x15e4399872f132e)))))) (q (q (q (q (q (w 0x1cd41cf87230aee 0x67e39b84330e4e 0x110c39b897d1341 0x1c9c0cf899b004a) (w 0x17cc2dd41a18866 0x277c2be863d0e36 0x273c19e8347097a 0x1cd439583f1100a)) (q (w 0x110c2d183350e6e 0x266c0d089a1004a 0x1cdc2198727033e 0x67e21987270b4e) (w 0xcea0d0c25d051d 0x2502219c491091e 0x145e2868513072e 0x27ac2ddc6030cbd))) (q (q (w 0x10b419f83810ba3 0x100620083bb0c5a 0x1a2a27ac63f09e9 0x2cc05287230862) (w 0x1cc2301c14911ae 0x74c273463f8b3a 0x19ae28d850c8cb7 0x10fe224843f0675)) (q (w 0x1c4e2418429094d 0x1cae272835b137d 0x114622b84510675 0x202a39ac60706e1) (w 0xc4a405c4090722 0x76c27a480f85da 0x76e294852d06ae 0x9921abc0ff08e1)))) (q (q (q (w 0x13d616e82e100fa 0x23360af809712e5 0x2352469c5b50c0d 0x180c36848ff805e) (w 0x265e12d82949283 0x4ba4d0c27b0ab5 0x13041ad872b083a 0xd7420f49b3904a)) (q (w 0x7cc16e49b5825e 0xfc44da49b984ba 0x13ec4f689f4936b 0x27b61fb854893bf) (w 0xb7a4fdc3910675 0x15e439749fd84ba 0xfc4224812f13ff 0x266c2bd8725033e))) (q (q (w 0x136425e850c9403 0xcfc20a861b0c72 0xf741bb89e50e5a 0x1c94097899d06a2) (w 0x109c276836713fe 0x2804391899b0af6 0x1b44083860c86a3 0x4bc22b868b119a)) (q (w 0xf0c2dd412f884e 0x1c4c1c0859113d6 0x2384313862d094e 0x105430d86191112) (w 0x15f438d812f07ba 0x1c9c38f87290776 0x14142bd8725084e 0xd444d9872d067e))))) (q (q (q (q (w 0x1c8c1cf899b033e 0x95c2a3412f9402 0x4bc31f43518aaa 0x1c4c035412f833e) (w 0x1cdc09789fe8b77 0x1b4407d8602825f 0x1c740b881650d5e 0x2502301c1510b42)) (q (w 0xcfc4e8460d8202 0x10b42eb4713867a 0x1c4c4f583310c0a 0x14e438f87290a0a) (w 0x175c25183308baf 0x27a2251c5390e26 0xcc44f5841507be 0x188c28c88c1113a))) (q (q (w 0x1c7c25389cb1356 0x175e1dd872f0de2 0x2c0bc81650069 0x18cc26e84ad0b82) (w 0x192c0d288111106 0x146440386350c86 0x18b41d2801b0ba2 0x10b41dd871f0e52)) (q (w 0xd619f85d70852 0x136440385f70349 0x182c46086370c86 0x170401a89a68b83) (w 0xcfc2eb842d0852 0x1ca429289df0e5a 0x13b439b85390e3e 0x1cbc39289b50e46)))) (q (q (q (w 0x220c20085ba806b 0x190c32588c1113a 0x1cb42c8833f0a52 0x1cc44ef83bb006a) (w 0x13b44da87230b3a 0x14e4378871f0e52 0x1cdc2bc872f0e4a 0x24744ea8548806b)) (q (w 0x10061f8898d10de 0xcbc1ef88d306e1 0x1ac20a801b0012 0x230444e8809074a) (w 0xeec25389cb0c46 0x7cc47282e08013 0xb0c38e88751192 0x180c2d08297057a))) (q (q (w 0x145a00dc7370aea 0x232423984750a7a 0x1684301871d061e 0x14b400d854b0b36) (w 0x18942f988e10cba 0x149439b862f0c52 0x1b44080814a8037 0x5440b881650d5e)) (q (w 0xc3c00d84ac861f 0x17441b680290a32 0xeec3948809074a 0x168438e8429085a) (w 0x1c4c00484310d16 0x1c8c38f86f10a72 0x1cbc2be871b0802 0xd439287370af2))))))) (q (q (q (q (q (q (w 0x266c09787271322 0x1834357401b833e 0x12b40a8817102ca 0x1c7400d88890c52) (w 0x1c7c1dd80090b42 0x1c8c38985390de2 0x1c942be871b0802 0xd439b85790e5e)) (q (w 0x67c393812f1322 0x260cf863f1336 0xdb41e189f50e59 0x222447088090ba2) (w 0x1494397871f0e52 0x68438c401b8776 0x7142db82970532 0x13cc26f82290626))) (q (q (w 0x14b40ed81a50e3a 0x190c31985a10a52 0x23042ff85f50c6e 0x128c21684a50c16) (w 0x6c2f7861b0662 0x1bc438f87290776 0x15f438d85390abe 0x121424185910b2a)) (q (w 0x11dc4be87230e26 0x15e439787250012 0x4bc4c880350e6e 0x18fc4cd819f0e4e) (w 0x21c42a24009833e 0x167c004401b8a86 0xd6c4d64009833e 0x100c42340358756)))) (q (q (q (w 0x67e10481f6825f 0x6962068407108d 0x105c20a800d0681 0x4be204812e801b) (w 0x19aa0edc3450755 0x194c255430f86ea 0xd06051813a8663 0x24921b8c3ef0675)) (q (w 0x2d421043c38716 0x42423a440187ea 0xde446b840787ee 0x15f42bd871b0e4a) (w 0x24390899b0e6e 0x2062004c73713fe 0xdd41d5448386ea 0x121619989c48757))) (q (q (w 0xb8a251c27104c5 0x18ac25744a584c2 0x10bc25744f38a52 0x166e19e88f08a33) (w 0x24f22ddc3f706ad 0x17061a4842300f6 0x175e03f807712fd 0x17d627283671091)) (q (w 0xcea2fbc9d3095d 0x18ac29746038726 0x105a24dc3c50936 0x21bc16f43e187c2) (w 0x183605881488c0b 0x2012312c303024d 0x7a4281462b8686 0x1304424463386ce))))) (q (q (q (q (w 0x15740de85228c6b 0x192e03d81a68c7f 0x15e43a183790e95 0x29437a46538af6) (w 0x5dc369868d0cbb 0x25bc2a4466b82ca 0x1bc601b87188d5f 0x1d4a389c5790ea5)) (q (w 0x19ac476471b8aee 0x59435886d30dea 0x1bd2335c15102e2 0x41c3a1472181ee) (w 0x1c962be857b0e72 0x268a393c4470845 0x7d42524729890e 0x1c9439c874b0e9e))) (q (q (w 0x1c962be85790aee 0x1d42396c57d0e71 0x7d4171472f854e 0x20662bd87528e6f) (w 0x130428948498e86 0x21d6481874890e3 0x1bd43a987250e31 0x10ec15389ee8e4b)) (q (w 0x1254249833a9193 0xb8413882e2919b 0x1d1c00186f491a7 0x102c201854291cb) (w 0x23c611f822091db 0x23b2481c1f505c1 0x2940a748ed8982 0x75c112493d820a)))) (q (q (q (w 0x102449049419222 0x11cc03f846e9243 0x25f611f822292df 0x1b4a4c6c1cd09cd) (w 0x6040a549918e4a 0x2274477499b81f2 0x267612b82dc91df 0x268e287838d06f5)) (q (w 0x8ec38c49a78a26 0x26d613082de9367 0x16c02f81e7002d 0xc1418188e4802f) (w 0x159c41e84dc938b 0x4b4038813089bb 0x189c2c58838907b 0x26ae27784a71356))) (q (q (w 0x253e4f284c1129d 0x23b439583670675 0x15542a2472b8982 0x73410f49d184ae) (w 0xbec17c88e493a7 0xb8403e82dc93ab 0xaec15f88e493bf 0xe841c1852893df)) (q (w 0x190c31d888b076e 0x5bc35543839022 0x107c3258422876f 0x27d603c81aa8a53) (w 0x24ac19d840908e1 0x1094210835b13ff 0x280e138830a9403 0x10144fd4a058416)))))) (q (q (q (q (q (w 0x27ee1ac847508e6 0x15242a1827304c5 0x282615c8290940f 0xeba1c4c389075d) (w 0x2cc45f484d909a 0x282e1f98916917f 0x1522506c3f10a91 0x283e1f8854304e6)) (q (w 0xfc450782630a91 0x28460e88292941f 0x284e0d481a70449 0x15ae205856b0ab9) (w 0x139427581e303a5 0x144c0cf850c83a7 0x28560598148833f 0x13aa50bc0b30d11))) (q (q (w 0x27ec1d64a198692 0xd1c19d49fb8762 0x28761bc85129437 0x25fa50fc39107b5) (w 0x21161a48845109a 0x27fa426c2130a45 0x27fe2128421068e 0x1082510c4270845)) (q (w 0x21fa1f4c3e90812 0x27d41474a238162 0x151a513c293144b 0x152c4104a2980f6) (w 0x143c1c685129457 0x13ce1dd84f2871b 0x1afa516c0a3082d 0x58c3384a2f85ee)))) (q (q (q (w 0x247a518c7790dae 0x121c255491f86ee 0x28d628e850e9467 0xe8a4b4c0a312d1) (w 0x21341704a378776 0x1e0a426c38d0a1e 0xb8a51cc6810476 0x4142ec4a3b820e)) (q (w 0x28fe0d3821e947b 0xc37c4a418352 0x29160d482e09487 0x2902523c9df147d) (w 0x7bc5234a498006 0x29363718a491497 0x109c21784210db9 0x1b8c00185f8949f))) (q (q (w 0x1dec00186fa94a3 0x1514386860894a7 0x295e081814e94ab 0x1bea198c3310ac9) (w 0x27dc1a54a598206 0xa5403e860c94b7 0x297e26084ea94bb 0x29863be833f0ee9)) (q (w 0xb72531c4c109cd 0x77c10f4a6584ea 0x10141fc4a6783ca 0x7bc48782e094d3) (w 0x9be1378a6494d7 0x29961de83c50f4d 0x11fe23e847f0d99 0x29b63af81030e0d))))) (q (q (q (q (w 0x29be3e7843b0d31 0x29c60ba83c51051 0x15be210856f0a8d 0x245a539c0f71429) (w 0x40c50a4a7587ea 0x29de01b8004942b 0xb8253cc0b71161 0x121c3e84a7b8282)) (q (w 0xb7a23fc47f0d7a 0x2940a24a7d93ea 0x6ac17141458206 0x269e0fa89a694ff) (w 0x284a540c1f50a25 0x13444df49139226 0x2a0e26789bf866e 0xdf2542c4311395))) (q (q (w 0xcd424e4a879212 0x11fc2404a898666 0x2a2e05c84208903 0xf4e1e983d70675) (w 0xf5e11c823314a1 0x83c0db81bd1499 0x7c451a4a8d8426 0x2a461dd84ac951f)) (q (w 0x362549c4070bf1 0xe8254ac19b0022 0x1b4254bc4151146 0xf6419d43d787ae) (w 0x2a66080847087b3 0x209254dc3670a05 0x67a54ec36706b6 0x21bc5288a9f839a)))) (q (q (q (w 0x13042a185490aaa 0x139c0e686d09543 0x13042aa8a5109fa 0x151404085f89547) (w 0xdc2551c4c11546 0x8244f285f906ea 0xdc61a286e31546 0xcec551c3ef0bf1)) (q (w 0x13043718371071a 0x13f42734371868a 0x279428f8aa114a2 0x154c2aa833b06ea) (w 0x130437183710a86 0x15ec36f4371868a 0x1bbc4e785f907ee 0x147e26086e30672))) (q (q (w 0x294427c8a9f09cd 0x144c4a7820910de 0x1bba54fc4c113ca 0x140c32d4aa18af6) (w 0x2a9e0db81f1154b 0x211c550caa10dbd 0x147c19d86fd1546 0x1304371834506e2)) (q (w 0x16244ff86de86e3 0x7dc0e689f70696 0xdc426086e314a2 0xce44e7451f8daa) (w 0xd741a589ff06f6 0x147c0db81f10cb6 0x96412f807d00f2 0xdc426086e30102))))))))) (q (q (q (q (q (q (q (q (w 0xb2c42f451f8bf2 0xfd42fc451f8a3e 0x2a8e1fb85f88cb7 0x196c1a583331332) (w 0x1304284851f0a92 0x2a8c1bd451f86e2 0x1b8c19a89cf1547 0x130428f838d06e2)) (q (w 0x1e44ff834a9553 0xdc41f585f900fa 0xe34554833b0e1a 0x2a8426086e30a3e) (w 0x150c2ab8a9e8a3f 0x130419c870d07ce 0x1304371865b139e 0x147e1b8834b0a3e))) (q (q (w 0x1b4a54fc3f7139d 0x1a1c21a86cf0522 0x204325807501ba 0x152c4e7860907ba) (w 0x1b742fc8a9f0036 0xd6c1a3835f13ee 0x1b8c376851f066a 0x16744a743478982)) (q (w 0xd1c1b883331546 0xd1e1b8865b0696 0x1524437857d0da9 0xd1e37784c1068e) (w 0xcea1b8c33906f5 0x217a27bc51b09ee 0x98a28fc6ef0afa 0x1b440de81d1151a)))) (q (q (q (w 0xcd42ae85450cb7 0x209427581e30a06 0xe3429181bd068e 0x1b3e260851f0a1e) (w 0x13ec19d865b0e19 0x209437185230d9e 0xe34287834709d6 0x209429884c10a3e)) (q (w 0x130428f850f068e 0x294412c870c8a63 0x78c3718a3509ee 0x143c1a3882509d6) (w 0x196e29884c10a3e 0x154e19a85530c69 0x154c4e784fb0675 0x209437180810a86))) (q (q (w 0x130428f838d068e 0x18fa298c65b0a62 0x1514386833b09f6 0x143c1c6865b0a62) (w 0x13041a388250a3e 0xde41d643478dc6 0xf4401d83ac8a3f 0x1b542be86ee8a63)) (q (w 0x1db421a868e8aa7 0x1b3e1b185028cb7 0x1b4621784350d35 0x1b4435384310fb9) (w 0x1ec421d8696951b 0x29760588a5c953f 0x1ef2551c105034d 0x1fda546ca8d153e))))) (q (q (q (q (w 0x1fc210436f86de 0x2aae26185489553 0x169c376843b0dc1 0x2ab636b86870b42) (w 0x1b7405483f3149d 0xd1c3754a4f885e 0x7a40f18222955f 0xccc1bf880c9563)) (q (w 0x237605888dc9567 0x25ca52bca57034d 0x11c42404ab5867e 0x5e43704ab788ee) (w 0x25da436c86d0cce 0x9144724ab983ea 0x2240704abb8482 0xbac0b88886957b))) (q (q (w 0x24862218920910f 0x271a4d0c40d1341 0x2dc51149c789a2 0x27be15889ee9447) (w 0x2a7a436c86d1461 0x2ac32e46d18da2 0x28c600181aa8cbb 0x273a27bc4d309ed)) (q (w 0x41454348d991b2 0x23260bb88c8939f 0x2a1e3ef81590d99 0x1512521c7631485) (w 0x14c254fc70d0aba 0xd2c412453186f2 0x2b061bc89fa957f 0x2b0e3d683bd0d05)))) (q (q (q (w 0x2b1615782a91491 0x1fba563c4d31331 0x1832564c7ad067e 0x97c14a4acb81ee) (w 0x6cc5294acd8162 0xd3a567c25304be 0x5ac35a434f9566 0x139c4fb85029567)) (q (w 0x2b4e1dd8ab495a3 0x2b563f784ef1005 0x20ee058883b0c19 0x1e7a56bc1a7144d) (w 0x62a56cc67b077e 0xe34291418b806e 0xc5094adb8a1e 0x2b7e117823515bb))) (q (q (w 0x2b863f380030c41 0x2ad252dca5b09d5 0x7d45234ae3877a 0x2b9e03b810a95cb) (w 0x9a574c1f1043d 0xbe4524439b8736 0x2bc1484aeb85f6 0x2bbe12e8a5495db)) (q (w 0x2b12578c80b08e1 0x15343f54ac5899e 0x17ea3f3c7e70fca 0xc31088810a9a) (w 0xc0d6454d8fce 0x94451847e7899e 0x2bd600181a695e7 0x2bde34083bf0f51)))))) (q (q (q (q (q (w 0x150a57cc4ef0ac5 0x3942da4afb87e2 0x4042394afd81ce 0xb841808af295ff) (w 0xd6c4924b0185c6 0xb8a581c421084a 0x82c10f4b0580ee 0x2b6c107850e960f)) (q (w 0x2c261b68474841f 0xa3a585c0b50521 0x15dc3754b0d83a2 0x2c4611a89d2961f) (w 0x1aa589c109147d 0xde44d6406b867e 0x1b7c1bc8a92962b 0x1bac2bc857b0dce))) (q (q (w 0x17e2549c6ef0aee 0x26ac36f8aad149e 0x2a4c36d83bb0af6 0xc3437285a10dda) (w 0x1aac37786e1090e 0x293e2d286e905fa 0x15e437583470dcd 0xd1e3778a4f0aee)) (q (w 0xa0a527c1f51621 0x299c3f3424d849a 0x27044a54a9384de 0x1a7400186889383) (w 0x1f840018640955b 0x2c660f789de962f 0x2a7a58dc0030351 0xacc1578b1d8fce)))) (q (q (q (w 0x1e8c00186fe8567 0xf8445484a8963f 0x1a5a254c0990862 0x1c1a34bc0a3012a) (w 0x25c3ad4b218006 0x1d02591c68f0daa 0x1a5e34b868d012e 0x1d060ad815f0cf5)) (q (w 0x17ea3e9c7d31641 0xfc45004b218006 0xd741b388049403 0xd641b08804964b) (w 0x10344fa8546964f 0x24ac5008b250676 0xa12594c3f108e2 0x15f43ef4b2b8146))) (q (q (w 0x2cbe1128008965b 0x2cc63eb85790fbd 0x2cce3e0857b0fbd 0xfdc171850b12c5) (w 0x252a59ac109080e 0x2a4a59bcaef0ada 0x142c2a44b07960e 0x42420383f7094a)) (q (w 0x1f6c3eb870710de 0x15ec2bb85790f82 0x2cb6596875f0fbe 0x2ce614f815d0625) (w 0x2cee2878533041d 0x2cf612f8a290521 0x125a514c9f51451 0x2cfe09581270042))))) (q (q (q (q (w 0xd961b2804f0029 0xa2616e8289043d 0x10825a0c25d0a8d 0x2d160408b4380f2) (w 0x23c246ec8dd15ad 0xcfc1d24b47806e 0x1d6c55c85de9693 0x177e2bb857d0f76)) (q (w 0x1d6c54f826110fd 0x15dc2be85df0f76 0xa9c4eb45df8f7e 0x2d2e2be875a93af) (w 0x19dc01b885b10fd 0x5440b281790dba 0x2d3e53e8148969b 0x208c2b14b5181f2))) (q (q (w 0x291a411c58f0b26 0x143c56d8b3b0426 0x15e43df4b5383ea 0x2d5e13089ec96ab) (w 0x2d2a5acc57d0f7d 0x10e41dc4b5b96a6 0x2d4c2ce85de8773 0x1c8c5a587b7097a)) (q (w 0x13e44c644398af2 0x3f412a82de8bbf 0x10e621c87be9697 0x2d762738ab115a1) (w 0xa6e151829b0b6d 0xa8e3df852516b5 0xa8c2dbc5790f6d 0x289450842a38f7e)))) (q (q (q (w 0x74456881ed144b 0x3dc2ec4b5b90f2 0x2d7e15187228bb3 0x6b25b0c0770e6d) (w 0x1eec3d7825d166a 0x2d643ad85770af6 0x12b25b1c7b70f7e 0x17bc470852d0b22)) (q (w 0x147a5b2c5f11106 0xf143cd86770076 0x1aea33bc3b30776 0xb9417b82e10202) (w 0x1ebc33b8b65062a 0x7d43d88b4d0af6 0x158c2c5852a8d77 0x17b42f7881f11c2))) (q (q (w 0x1ed427788230622 0x22942bb87bb0982 0x1d6c35d859f0f7a 0x2d7c3ba87bf16b2) (w 0x1edc5af872316c6 0xfdc486452b8af2 0x14ae29587be8ac7 0x130435dc5770f75)) (q (w 0x2c4c25286ba9047 0x7d443f857b0f5e 0x89c3df8b590eb6 0x14ae3db852b0e46) (w 0x1efa452c0370295 0x2d5429548239046 0x16dc41182a28a57 0xde44b748238f7e))))))) (q (q (q (q (q (q (w 0xb7412b85da969b 0x87c18d8235045e 0x190c40884db038a 0x1ebc0fa86770a5e) (w 0x13bc2be857b0eb6 0x208c3da84c3098a 0x169c3d884390546 0x14ac2d087bd0f7e)) (q (w 0x14ae58988e28873 0x1ebc3ad867783ea 0xa8c262857b0afa 0x208c21c82270f7e) (w 0x28da151c7bf0b6e 0xa8c391443986da 0x151c23687368547 0x176c28882571572))) (q (q (w 0x7d411c85330466 0x2c4c252887e88db 0x1efc2bd87af08da 0x1d6c0fa82a30f72) (w 0x1c8c3df86bb16b2 0x11d2151c7bf0b6e 0xdd4288446d8a16 0xfac238451b8a36)) (q (w 0x152438683f88b6f 0x1aee0e282808bb7 0x4da04fc09f0b55 0xeb2391c5c905a6) (w 0x20a23d8c80d143e 0x26c04f48238776 0x27e34b86dc8137 0x144236ec4c114b5)))) (q (q (q (w 0xf541ec482983e2 0xf660e88a2487ab 0x21fe1388275051d 0x1f224f6c25f13d9) (w 0x1dda3e4c5790af6 0x28963c38a1f8af6 0x93a3e6c5770f99 0x165c2b2424f8bba)) (q (w 0x23922cbc6510626 0xc2a2eec2ff0602 0x2ae616f82e3040a 0x600085c501e9) (w 0x3d6193832b0835 0xa40e282230011 0x1b412745c5844e 0x263c4d841a38346))) (q (q (w 0x11844ae424f8146 0x1f362bd87cc88c3 0x25762bc85770fe5 0x263e01880330001) (w 0x299433a83bb0cfd 0x1f442c088008ceb 0x13f4274467f8f9a 0x2d5611882208f9b)) (q (w 0x1cbc3464b5983de 0x2454348472f91fa 0x26434348fd91fa 0x88a48ac4130d2e) (w 0x42a5afc2370396 0x91c5184b638006 0x16143eb42438486 0x2c863f28b20848f))))) (q (q (q (q (w 0xb8a5b2c57f0ff1 0x1f425b3ca311636 0x28c3a14b698afa 0x119423047af8f5e) (w 0x16542c6882088c3 0x119c23084aa88cb 0x119e007805888c3 0x1b222c6c1090dfd)) (q (w 0x9cc5184595890e 0x1ff42be876884e7 0x2db6010812896d7 0x2bb25b4c58916d1) (w 0x1c1a5b7c2ab04a6 0x5e43324b7181fa 0x29c2fc4b7382e2 0x230444e806a96eb))) (q (q (w 0x1ff42bc87f080d7 0x1f442c287f696ef 0x10bc2b347c98f92 0x15ec3e54b798542) (w 0xbfc52847cb8ffa 0x202c0944b7b8602 0x1cfc15087aa96fb 0x2e0604580e096ff)) (q (w 0x17f25c1c0030c01 0x1e344204b858006 0x4a2381c7c30e06 0x1ad23e1c3070422) (w 0x160c3aa484182b2 0x2e262be8754970f 0x1fda101c2031635 0xc2ed457f8afe)))) (q (q (q (w 0x2be43b64b8b9462 0x1fd257cc7650ed2 0x19925c6c76d0b0e 0x1d9a5c7c15902c6) (w 0x15e43b747678afa 0x2a1c3774b918b0e 0x1ce42c3874a950f 0x1b9c2bc86ee9727)) (q (w 0x2e3c1db8666972b 0x2e3e2c186ea876f 0x1c02448cb691121 0x20025b4ca430afa) (w 0x1daa5cbc5830afa 0x2e665cb876f0aee 0x1f1a5cdc57b0cf1 0x2e6c34147c78af6))) (q (q (w 0x2e760aa86be9737 0x2e7e35181770f01 0x2e860b2815f0d21 0x2e8e0b281770d0d) (w 0x25c230c43108c1 0x2e9e0018704974b 0x57c33182411559 0x5643424ba982c6)) (q (w 0x5ac3554bab82be 0x2e125d5cbab0d0e 0x1f145d34b858fc6 0x2e9e21d876c8f8b) (w 0x2eb6354843b1005 0x1eb25d3cba70d1d 0x1efa5d7c6b9090e 0x1a1a5d8c6a90862)))))) (q (q (q (q (q (w 0x198a5d9c16302ea 0x2ece5d9866702be 0x2ed60ca82410649 0x1d9a5dbc3031641) (w 0xde40cf47679722 0x25742bf8800833f 0x2e443b387f68aff 0x6960d286088fef)) (q (w 0x25761548a310565 0xaca5c8c3051769 0x2d40d642a98552 0x1ea41de86808567) (w 0x2ee62be8802976b 0x15dc3fc4bbb8eda 0xeec5d74bbd8ffa 0x13925d7c4ab095e))) (q (q (w 0x6541924bbf89a2 0xd242114bc185fa 0x10941ad845c9787 0x29c4337445d8842) (w 0x2f163b687650ed2 0x2f1e4dc84c315dd 0x2e0a5e4c1a90a25 0x6441924b838d82)) (q (w 0x10c43ad4bcb85fa 0x121c4d54bcd8d1e 0x1da43b68765078a 0x121e2be866f0d66) (w 0x25724d5cbc50d1d 0x1c2638482af0366 0xe6a4aec1050c19 0x50c2fc4215842a)))) (q (q (q (w 0xe6e0568a168287 0x2d2a50bc4d11651 0x5ec2ec4b2985fe 0x245613e89149697) (w 0x2cd24e0c2511381 0x2ea45d04b3584c2 0x2f1626085429753 0x50a5e7c17f1309)) (q (w 0x6344a2414380ee 0x1ca60b88728928b 0x126a5e8c0b10351 0x5d43474bd389de) (w 0x20ec4584bd58cde 0xcfc3ac40b7816e 0x162433c483b8eca 0x25c4bd46798cde))) (q (q (w 0x2f5e4448b4892f7 0x2b8232dc65b0eb5 0x2c825ecc2fb05f2 0xc925edc2fb05f2) (w 0xefc5a44bdd8606 0x2f8607a878a97bf 0x1a825f1c21315b5 0x22d25f2c7b7086a)) (q (w 0x96c0d54be78396 0x2fae0e88ad097d3 0x1d6e3ad842f0ebd 0x2fb617d81f515b5) (w 0x1a8c374897b0d8d 0x20e6217883897df 0xedc33d8b9d0dc1 0x1b0c4bd86e4973b))))) (q (q (q (q (w 0x1b0e3da87650d3e 0x1ed63dc8bef0ed1 0x1db4365897b0dd9 0x1efa3dcc7bd0d4e) (w 0x1ff24bdc7df085e 0x15dc4014bef8aee 0x15f42ea4bf18ffe 0x24c41a64bf39486)) (q (w 0x1d925fac3f11246 0x2f4e3b6876917a6 0x290a0fdc1fb043d 0x2e3c36a4bf796be) (w 0x147c40683da971f 0x160c3b643db86f2 0x1d7c569875897f3 0x2fee3ad876c95a7))) (q (q (w 0x6a25fec25b1615 0x9141924bff80ee 0x300e1908ad69803 0x2ec53ec07714f9) (w 0x96c46f8291180b 0xc7419088dd1806 0x7d41078324863b 0xc7446ec57f17da)) (q (w 0xc762d28009098a 0x15fa5f6c1ef1635 0x301e18f831915ca 0x2b5a18ec009063a) (w 0x2c72604c2df00ee 0x72c60482f905f6 0x215e12e88570342 0x215c18c8bc70551)))) (q (q (q (w 0x300c46e485784ba 0xc7426285a517fa 0x301a18ec00910ae 0xc76004831d10ae) (w 0xc6456281ef0511 0xc745ad83d9063e 0x2e64144c0090b4a 0x215e14487f6863b)) (q (w 0x19bc5d38bd517a5 0x8bc1298bf291bb 0x2a8c0a54b1d846a 0x20fc1ed8ac89547) (w 0x152c49587fd0fde 0x2cf403d80770afa 0xa8c21780bb11ba 0xf3c0d343db9122))) (q (q (w 0x169c4488aa307b6 0xa4411d8323044e 0x85c56d84bd0436 0xa2418e8b1d051e) (w 0x2411785a510ae 0x126a10bc2891776 0x1ff43418bad15aa 0x2bb45d988dd0afa)) (q (w 0xc7410b80b7163a 0x169411383230476 0x6aa05bc2890012 0xf6e18e821784be) (w 0x1d741bc864b08e9 0x1dbc3b2848715a6 0x121e22f82a30122 0x17dc2a58b3d15ad)))))))) (q (q (q (q (q (q (q (w 0x15f43418ad5078a 0x1fdc217831d090e 0xa8c0a8828f1122 0x2dc19283db0522) (w 0x2dac14485a50b4e 0xa245dd82890b4a 0x126e5858ad6890f 0x1ed21edc3db090e)) (q (w 0x207c36187b9105e 0x12ac31786270b7e 0x1ec03b854b156e 0x169454680bb167a) (w 0x85c148819b0b4e 0xc741ed81950312 0xa2405b832502a2 0x2de18e82170936))) (q (q (w 0x1aa20cac25f1615 0xf6e34c82178af6 0xfdc263892d0521 0x224456b8b3d04be) (w 0x2de05b8289063a 0x121e3ef857d0ebd 0xf6414485a7016e 0x29c435440b78012)) (q (w 0x15f43fe87ef0d06 0x2dc14b82b11356 0x1ed224dc5a50512 0x16fc4418bab175e) (w 0x103432c86570b76 0x151c2a586090aca 0xec01b889107ee 0x130c0f882210936)))) (q (q (q (w 0x1c2412f8a550552 0x169c2d28a8d063a 0xc7c14b82890012 0x2b6a154c0b70562) (w 0x1c2405b449b8352 0x102c22e4657863a 0x100412f80b50a8e 0xc7432b845d87ea)) (q (w 0x2dc15885a70552 0xc7605a88ae8553 0xaa614482a91775 0x152c5d58ab70661) (w 0x1dc0378a29024e 0x297414a8a8d00f6 0xa5c2d3825f08ba 0x81c18c82b10642))) (q (q (w 0x87c56281f10386 0xaa45f5831f03a2 0x169405b82af0012 0x2b140f881c30e12) (w 0x2fac18f81d1043e 0x2dc15780090552 0x121c1448bbb0b4a 0x1b5a037c5a70512)) (q (w 0x19c205bcba11746 0x5e453b420782ea 0x5dc34442898df6 0x1d540bb868e8553) (w 0x130c4e08a9e8643 0x97432a894288bb 0x96c05a893e8cab 0x2ac144814c8caf))))) (q (q (q (q (w 0xf344cb465982a2 0x22c2361c0a711be 0x2bbc56b4709815e 0xdc0c147b5835a) (w 0x1ee603785a88307 0x3f437d48578942 0x296436b81590d6a 0xb7c12d81a8915f)) (q (w 0x2ac5ba48dd85c2 0xf7423b89ba925b 0x1a4249fc47508e6 0x16243824207840e) (w 0x63c06b49ab8df2 0x24b40a449bb810a 0xa8a496c6890bf2 0x2706213842f0842))) (q (q (w 0x22c2420c8410dad 0x1a22511c1051446 0x63c09347098e12 0x297612d82e294b3) (w 0x3041644a7183ea 0x1c2456b81b1036a 0x29de2c487768e13 0x5943554aa38eaa)) (q (w 0x1b6a420c84102e2 0x1b92562c77302ca 0x24b2372c77d02ca 0x23dc06b492d82ee) (w 0x5942fc48f781b6 0x210445780fd15a7 0x2b4e56986fa915f 0xaa637d86590551)))) (q (q (q (w 0x22e232cc1651545 0x34c1644b0b8162 0xa5404181cb04ee 0x97c1fa81950802) (w 0x15ec4014277816a 0x1fd42bc8802963b 0x2eb6081862096eb 0x1c2258ecb1d0f9d)) (q (w 0x7d453f46578cae 0x7d422e4a7f94e2 0x2a7a22ec25d05c6 0x2ebe0d681b50356) (w 0x1c225e3c57b1101 0x72c10f427784ee 0xf3c34c47098472 0x1aa25e9c297054e))) (q (q (w 0x1b0c3df86ef08c2 0x1bc440865717a2 0x24412e82e30af6 0x19fc448845d0caa) (w 0x28a45378a2a88c3 0x195438286c317a6 0x97416f82e508ba 0x11843bb867f1122)) (q (w 0x2bc344446180de 0xa8c18e843b1382 0x26f218ec427085e 0xd7c06e46578102) (w 0x29843b946c386b6 0xfdc2638b40937b 0x298612e87b505be 0x22ec2a3840d0c11)))))) (q (q (q (q (q (w 0x29fc0044a6f84be 0x1ed25e9cb990afe 0x130c3fb88d907ee 0x2f4c23084c312a2) (w 0x1ed4530856297ab 0x151c20681d494c3 0x2f4c2388baf04be 0x15f441d41d588c2)) (q (w 0xfdc5d7483b9592 0x1034304886297d7 0x20ec44e85470832 0x2ebc151862304be) (w 0x11dc1bc84ab04ee 0x11c423a831d03aa 0x11840378a6117d6 0x22020eacbd517a6))) (q (q (w 0x4242fd82778aee 0xc765cc81d50cfe 0x1522230c4131445 0x1fda431c07d00fe) (w 0x75426188630f6a 0x15f43d64a23863a 0x20ac1d9853694c3 0x1f9c28082330a3a)) (q (w 0x9e430481cb066a 0xa544e0854b052e 0x1fc43185470522 0x245d7807d00ee) (w 0x215c0ea831d1446 0x5e40bb866283ab 0x183449686fa863b 0x20d2306c1510266)))) (q (q (q (w 0x5c430046598cb2 0x183437d80fb1057 0x2b4a41ac15112ba 0x1bf424b492d81fe) (w 0x288e53f857e92bb 0x1834511806f0cb1 0x2f4e03781d50012 0xccc1c885010a6d)) (q (w 0x7c1098129092e 0x72c1558b3f060e 0x20c14a829107de 0x2145e9845d04be) (w 0x210411f8ad3014e 0x1bc30680b710da 0x240ea81510942 0x5bc338450190ae))) (q (q (w 0xdc306cb730d6a 0xaa403b80f7029a 0xec47842a982a2 0xaa4457865890af) (w 0x240ea806f0a02 0x2422e8a228553 0x1e0c0378b8688bb 0x5945c7450180de)) (q (w 0xaa441a845d0a02 0x20a22ec06f03aa 0x21422e83f704be 0x210405b8ad3014e) (w 0x1bc0ea82a9106a 0xaa441a8841125a 0x2c740eac06f03aa 0x117612e886a8553))))) (q (q (q (q (w 0x88c11281e517d9 0xa5405582c88a03 0x6c40d381ab15ae 0x2d45054659836a) (w 0x17d65df85f4906b 0x170429481ad1431 0xfcc48645c18692 0x27e48a809e91e3)) (q (w 0x198a48ac107169d 0x5cc332492d82da 0x24b43424a0b82d2 0x126e0d9849a925b) (w 0x28660d381b115a1 0x126a511c3f710d1 0x834013449b835a 0x2012013c05b00c2))) (q (q (w 0x40c2fe420d9436 0x251405e88769437 0xdfe1bf83b090ef 0x19ba1acc359083d) (w 0x8840044945845a 0x282c4964b3f844e 0x282e47e873a925b 0x19925a7c57d0f0d)) (q (w 0x1a0a332c16102ae 0xa7c47f4b87805e 0x1a3c337822d012a 0x6640c981970eaa) (w 0x1d04370419982a2 0x1e7a3a0cbb30d36 0x5943bf48ff958a 0x5943bb4ac58fae)))) (q (q (q (w 0x55c35e4b8f8dbe 0x54c36b4bb38dbe 0x1a120a9c6b50d22 0x5f44a24bbf82ba) (w 0xe5c37e849c928b 0x20525e9c9950982 0x2b1a59ccb39012a 0xcd424b4ac7899e)) (q (w 0x5cc33d4bd58666 0x1f0218ec31d0d36 0xe5c4ae4b8f971e 0x2a7a4aec9950982) (w 0x6724cac1c1099e 0xae4576419d80f2 0x2efe0ab8bbe97d7 0x1b82565cacb14f1))) (q (q (w 0x21043bc86bf02ae 0x17962f2813697db 0x2fce04280a901b1 0x81e18e82070ef1) (w 0x2af613186611579 0x1aaa5cfc3bb173d 0x54c5df868702d2 0x25c6202897082a7)) (q (w 0xe2c44888b70049 0x2f4c4b8849d072e 0x9654484990f92 0x126636681570f0d) (w 0x127612b81ef1461 0xb7a4b8cb431515 0x290224ec2e1093a 0x3f40d44a4181fa))))))) (q (q (q (q (q (q (w 0x2d42544c85913fa 0x6b25a1c2fd02fe 0x7343e64b5181fa 0x3f40d482dc8f9b) (w 0x2f2a302c60510de 0x6a41714bbf857e 0x974544811917a7 0x300e07c88e297fb)) (q (w 0xc4c11382e5148d 0x25c400980e0980f 0x1f9c5498bfd0a82 0xc0442684a505c6) (w 0x181408c82ff0246 0x24c419d84b71806 0x124c24a85a3158e 0x4e3e481f5004a))) (q (q (w 0x961cb838b116d 0x125c20284090699 0x4c5ea895d004a 0x4e00488910f92) (w 0x2352012c0c9024d 0x245a08cc02f045a 0x5b43334123815a 0x301c18b44978d56)) (q (w 0x91e12387c08d57 0x23563ee81650dd9 0x25763a281650da5 0x6a224bc665092d) (w 0x1b4a332c295016a 0x2e2a04fc697013e 0x106a2aac01b0aaa 0x226420d469787ba)))) (q (q (q (w 0x2b1e5b18b669133 0x224a5b3c02f0275 0x60c0044b8b86e6 0x296c0f881c297fb) (w 0x14b2601c231043e 0x188c32184ad070e 0x11ec2564c078782 0x231c51b43b5876a)) (q (w 0x28de44184aa918f 0x2c02604c0e90271 0xa5c3944c0b8202 0x3e40be8148981b) (w 0x16662cc8800981f 0x24c0618069026d 0x304607b85fa80d3 0x13c06c4c138292))) (q (q (w 0x304e60986c8982b 0x5440b286eb02e2 0x306605285fa982f 0x5dc37586a5182e) (w 0x8ec3994c1782ca 0x52c01b87329837 0x5d434085fb00ee 0x30760a88c190d4a)) (q (w 0x1645c882451641 0x31e06380c90112 0x307e15f82bb1641 0x2e62610c0770bf5) (w 0x7c611cc1f1782 0x119a60dc6c91836 0xc141818b21048a 0x1b2460d80c7024e))))) (q (q (q (q (w 0x4a440580e0818f 0x2c84044862488cf 0x18966118049048a 0x7c18280251721) (w 0x1b2461080c70c4a 0x58c0ac86a50d02 0x54460e86eb02be 0x2e62012cc170f06)) (q (w 0xac4042826505be 0x7c1828b91024e 0x2efc5cc40c7837a 0x31c0448b21048a) (w 0x49c0078bb68563 0x31c60f82b101ae 0x18966008b208563 0x47e60f8089023e))) (q (q (w 0x3c0288bdd1641 0x307c158811f01ae 0x56434086c9018e 0x5440a486eb02c6) (w 0x31e0128c170f06 0x44c192805101ad 0x10cc33f411f822e 0x2c8418181310563)) (q (w 0x1f9406b800f0022 0x2243124b91983e 0x307c08f8b91022a 0x189604285fa823f) (w 0x2e4606c880b00c5 0x4c45c880110561 0x90400f83050c4a 0x1a0436487e5023e)))) (q (q (q (w 0x1e0c0a8816302b2 0x47e0638025182e 0x1a04158c1830e65 0x1bac60886c902de) (w 0x31e01280c7023e 0x57c0b58c130dd5 0x54401280c70d4a 0x31e0928062804b)) (q (w 0x1f6a08fc0550261 0x362312c0250b4e 0x123433f436586ca 0x1f6c0b68bb78d92) (w 0x1a043128783004a 0x2f7460c82b097bb 0x1bac0ab8bb68563 0x1e0c01287db0562))) (q (q (w 0xfec33f42b18c4a 0x12ec22389750afe 0x1f6c3f282b102a2 0x15e43f943fb804a) (w 0x5240388c14976f 0x2f7660c85fb029a 0x1562600cc2101b1 0x1fc06d841104ea)) (q (w 0x14c2fd813100ee 0x1cca208c08b1802 0x2c8418381df10aa 0x12c02980e104ea) (w 0x22c09581290422 0x15e436487f30822 0xf4c5ee86eb02ae 0x1e0c0a883fb0972)))))) (q (q (q (q (q (w 0xac4400859f0c4a 0xac601287db0fca 0xfee09480d100c5 0x5843758b4b0bf5) (w 0xac4340816d0d92 0x17ea158c6250f06 0x303c2468a9900f6 0x5743758b990cfe)) (q (w 0x5a436481730d02 0x18943c182b10d4a 0x2442012c0250fb6 0x11a428b42b183ea) (w 0x18960c281488823 0x1fce2e585b91655 0x2f761b0835b12a9 0x1e1256dc59d15b5))) (q (q (w 0x24e621a84311272 0x30065a082790a01 0x2c121f0c3e10eed 0xe241d84b0584b6) (w 0x42403d837c8713 0x30460ea87848763 0x2ae2609c1f51281 0x213c1d14c1586a2)) (q (w 0x305e15b8290909f 0x2132275c1d109d5 0x1bea426c50f0a3a 0x87c0044c198166) (w 0x82c10880629837 0x30760fa80088423 0x13d260fc03d0011 0x233c0044c2184de)))) (q (q (q (w 0x30960e880089847 0x22613ca3f0011 0x52404f4c29847e 0x1cbe3978a0a9857) (w 0x2243cc8790011 0x25040044a0b90aa 0x235e50988d6985b 0x12b2617c90f0011)) (q (w 0x57459c4c3188ee 0x1f1e3e387ee9673 0x1dca355c1f50d55 0x8b42964b7f96fe) (w 0x2d560f88b549867 0x11d261ac6ab0011 0x12545b64c3786f2 0x2db623e84aa892b))) (q (q (w 0x2df240ec81d0271 0x149c257404b8096 0x17ac3118567062e 0x149e2e585c9103e) (w 0x291a55fca9d157d 0x291e0f782fb045e 0x7a4014856109d1 0x15860e689d3044a)) (q (w 0x9925bec1d7043d 0xf142564c398102 0x30f61dd84ae9877 0xb7235dc24b0d75) (w 0x1fc1fc4c3f83f2 0x1021fcc40508d6 0x10161108a3f0206 0x310618082ff1491))))) (q (q (q (q (w 0x1dda3bec64d0ef9 0x17fa621c7830b02 0x1d422ffc429085a 0x10c4257487590ea) (w 0xf7c4f489ea988b 0x22740358415065e 0x188c2c485871182 0x23d2197c33f095e)) (q (w 0x76400381ff04da 0x31418b80690186 0xd6c1e140078276 0xa42034c3ad075e) (w 0x1f8c5798b8504ea 0xa448740c38396 0x25ac2f585c90272 0x1ba40ab8291052e))) (q (q (w 0x1ff407182d71436 0xc0436382fb0f02 0x251c5de40c58186 0x23740618205018a) (w 0x17f408487ca8187 0x82c5c240c38186 0x31613a821f14ce 0x17f2037c5a100dd)) (q (w 0xad45c241d984b6 0x76414a41ff8556 0x1c18940c38186 0x30c05885fc800f) (w 0x4ec17288da83b3 0x299c0148665180a 0xa5c04887e30a02 0x1a8c0ec86e902ba)))) (q (q (q (w 0xa3414582af0f02 0x7660ff8b850186 0x9bc3328bd11809 0xa2c14681d904ea) (w 0xc4a0ecc1ff0186 0x31416e41ff902a 0xa3414581d903de 0x2c142fe40c58186)) (q (w 0x130c4b141d98186 0x7d40d081d10c96 0x30c0628b6504db 0x30e0ec81f50fe2) (w 0x1dfa062cbb30eed 0x12ea0ecc6c502ae 0xa843aa426f92ea 0x55c365428b8eda))) (q (q (w 0x941a0435b8f0a 0x1fda1efc74f0dd6 0x1de2280c891186e 0x1cdc00446a39742) (w 0x1f8e11c89d28d8f 0x9361268897101d 0x106420d83fd07c5 0xff6018809a87c7)) (q (w 0x20323f8c84f0a59 0xf41ef481586f2 0x225e150881c909f 0x229246dc8830959) (w 0xda449248dd9166 0x49a1b4c0d701b6 0x15c08f48f581fa 0x28c44c834080af)))))))))) (q (q (q (q (q (w 0x2a1c51e86a8823f 0x1f7c366815102d6 0x11cc47d84749133 0x24961198a3091f7) (w 0x9461288709043e 0x1a6c370815d0d45 0x15dc35240b7816e 0x17fa4f4c6a90d47)) (q (w 0x30c39845b58b6a 0x1e0c1f087748187 0x17fe517877887c3 0x1cc633a8ad90fb1) (w 0x1bba3ecc1f50a1d 0x286e3b786cd1812 0x28be3b2857d0fdd 0x22430c8610ebd))) (q (q (w 0x2b9c4534ad983de 0x182460b855496cb 0x1c3426a807b0cae 0x9744a589630bb6) (w 0x77c4798b1a8caf 0x2e861368008970b 0x10625d9c8a70011 0x30162188bbd8132)) (q (w 0x22604c07d0351 0xc045444c178396 0xad439487e70d72 0x311e0378773052e) (w 0x311c624cc250341 0x10bc3d6825d153e 0x312e3cf87ab0f36 0x75462582ab1891)))) (q (q (q (w 0x16743d585a30f3e 0x2d0419e89f29893 0x17ac2a5886b113a 0xbfc4eb8821163e) (w 0x75454482e50602 0x1ca435c817704ba 0x10bc6248695054e 0x1eac2d1879f0f36)) (q (w 0x1bc3b987ad0b3a 0x275e2bd879c90d7 0x11f43ce83f11531 0x2a2417288c908ee) (w 0x10ec15387290d72 0x288235cc06f0ee6 0x2a7c14a8c4709c6 0x1a545b78aed015e))) (q (q (w 0x1eac43581d50d72 0x168c12e879f0f5a 0x10043da46b98b3a 0x2cd42bd87ce90d7) (w 0x1ed41e78b370986 0x15e43fa49f39006 0x1ed41e78b370982 0x10bc4f98a219006)) (q (w 0x109c43582a3151a 0xcc4510486b8b3a 0xa5c2a582790592 0x11fc4208b41039e) (w 0x40c03f82950522 0x1dc084886316a2 0x28aa0e7c7b504ba 0x28a414b86911746))))) (q (q (q (w 0x229c58581a1014e 0x27f4172825d03a2 0x2cd426086569083 0x97420988410cd2) (w 0x195e4a389fd040a 0xd241fa80b50849 0x195c51086a69083 0x1ed40e788410546)) (q (w 0x1a9a32bc86b0b3a 0x167432b81d513e6 0x21043da4657965a 0x2cf45c282948d4f) (w 0x20842a5886b9452 0x251c4fe820505ca 0x10ec15387b5039e 0x27ce0bb825d132a))) (q (w 0x251c102825d10d5 0x158c3e7486b93fa 0x21ac510c4c70af6 0x26543da81cf13fa) (w 0x16744f9880304ba 0x13e7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(1,1026919682631073939),(2,9799073808),(3,239478555724302879372056982676053456799775627191435274),(4,174),(6,846849518089030855946956030024),(9,1094496220117393614),(11,62871485144761566481203340),(13,9003105606939157643476),(18,16241279009),(19,62871669612204502599975048),(26,8486479672687237652682),(37,4624926718781908451817054773846159),(43,66498631664601462463430801),(52,8412710712440176369806),(53,562165413741641321675455296180960576946210),(55,1581239),(77,117570471175457090184601610),(78,8296213655892576140887563882840074),(79,963870386419859479),(91,1008911880251703329),(97,131953946189936),(98,8043645194137707954209),(99,547232368480420023590592848008),(122,188022327369750),(140,279798327561762279809043578897),(143,26297162157928485549760526),(145,8486470663288825045145),(151,1058466323519676623),(161,85222285762590),(162,6899802946929194852494),(169,864778000343957537),(193,788217356233130129),(197,1013406134097330321),(202,1094492919300546707),(204,4564002723181297032928555589623839),(206,102266997989527),(207,8670987648569691291822),(208,1094477526137757862),(209,282270278373146871828672757766),(210,9150688571675958173881),(211,1368210),(212,1400978),(213,1466514),(214,1859730),(215,14905419600110310195234),(216,1384594),(217,1417362),(218,1482898),(225,16242262243),(231,5030639290387257434695404635299928),(233,1040455772025569454),(234,1117019163706990689),(235,126456052383911),(236,8633941003393546067999),(237,1040445877025063113),(251,102266259734699),(252,128654538801323),(253,8633913992795529773222),(255,19647258430245742634549270),(257,1026919682966642856),(259,1008911879848984609),(262,601708682971479263127449272524),(263,1080993118353236138),(264,7674696810111240904840),(266,15906078861),(267,10201292824),(289,8892357563211104788625),(291,128657894621280),(294,309519768837001462063827255318),(295,26296202859679909463449626),(296,596756014607177867081553363110),(305,837769598330101906),(306,1089971177462849682),(310,73449143452635238231269527),(311,68917073743773313178796185),(313,1103507265045233832),(315,1196147),(320,11437526296992653131814),(324,58034896418080613427060769),(325,9150449853946866901047),(333,123617129618052973334986786),(337,1753174),(340,1117019166056308833),(344,1058448728514699406),(345,124808999657623),(365,36574286084320138514137113),(375,7084252354570109820987),(391,1085496717980852429),(398,1008889889078911009),(400,7084387477404552478753),(407,1271282688770091462077457424766480533688680471),(408,36574286124867380446691360),(416,10551929453568162258958),(419,8265010643666361106462),(422,8486475169637500305608),(423,70730646931632093518160014),(424,1121529911972421813),(427,990912328638898323),(428,972895731106586825),(429,9150449837458353037343),(434,534853269544185811960295751823),(436,564567458592767445992035500180),(439,1053910488633172043),(440,119861063303371),(446,1053962723422486682),(447,8634058125027982229646),(449,13245271208861257801798),(452,1053962173465280654),(454,129207784546474),(455,10551893412126692425745),(461,118208171532312),(462,1728691),(469,1058460275534569670),(472,8634062628076712550547),(474,12986944727088460570656),(475,711654512695975969),(476,12987052816778052313120),(481,1026942225639629000),(483,1026944424327389391),(485,1026937277300465809),(486,126456253759655),(487,1094475876802961555),(489,1026944424327389329),(490,1085492868750647441),(491,1085466478122352670),(492,127005942538415),(493,14630977560),(495,86447125146319662665621518),(496,846824134927031085112714854422),(497,846853145309220564801958363154),(500,995413729444282515),(508,121510397894811),(509,36558171682005433899783182154179158156),(510,963141229284181177200663519247),(512,1094493471136735379),(514,62266579585166722964086928),(515,1094495119531794579),(520,8855495625552663634131),(533,122408203798455938494070850),(537,1026942225773822109),(540,12323339334091253866510),(543,1121521666105204940),(552,1121521666105114777),(558,8966158060200966676649),(560,986406528176349339),(562,37783396393906147640672288),(563,37887237359087562859652910133361606792),(566,8670992152169519866010),(575,119857237205085),(576,123159933321309),(577,1058459725644046478),(578,8671005660219488985293),(579,15033909344),(586,68009641239055374371422353),(587,711654512695713825),(588,864776898683871263),(589,16108052626),(590,73450656103665879947215002),(593,851282596369686674),(594,1094477525197996179),(596,2332717292596215012942302222221337),(601,68010157995616555272192150),(607,118211795427475),(609,15705358563),(610,16242229475),(611,136355885326525),(612,3579060201952221806617),(622,36573843430029008950460454),(629,1040455772025577647),(632,932347937874485393),(633,34156139369260888915304480),(634,8929070911221921120426),(635,8892398125847945208020),(639,1080992019110232232),(640,115462613975194),(641,1117024664621220008),(651,1080993118353596618),(652,12987052816778589241376),(653,1085496716705767594),(655,1058466322915647630),(656,130307833036972),(657,131957301805228),(659,710614156725252678529719926816),(660,118761685827751),(661,8966104010957386014890),(664,8670983144970063831185),(678,9150675030637351862389),(680,2515308503280075497729613917339700),(681,12483543070),(682,5050921699085469258634026959601832),(684,136355885498548),(685,134706416484532),(686,136355885252788),(688,100953829121806994521063503),(689,1094495670428459155),(693,16443449524),(695,75264598357019869989716118),(703,1982698),(710,986401580642426958),(714,8928926761944420720733),(715,8357145076113027251948350610014240),(716,1089933789302071357),(717,113808983597127),(725,14351864145614343323654),(726,1008926723725811808),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,16617317561422626556905373725637033990),(731,1094495670428672154),(732,3449143),(733,1094495670428213395),(734,3514655),(735,3547423),(736,127008090284239),(737,3547417),(738,3288653839),(739,3547421),(740,3383583),(743,9150593972441799458873),(744,454634856505781752285016908601761049657410),(745,3187015),(746,106114953126012),(747,1040449725315375251),(748,720663362091032723),(749,8966135553199758000274),(750,6973711533059362496566),(751,1085494518957334697),(752,1400655222267117600),(753,24181431293125797785845777),(754,16926990787607296603275286),(755,3547447),(756,1196099),(761,3547457),(762,9150666051479267909830),(763,36574286156395326617550880),(764,10604396574),(765,16241541234),(766,16107323504),(767,8265006121920630620221),(768,10470178844),(769,1067478470241165512),(770,133603280773277),(772,136355885252793),(774,864776900026572833),(775,869297544366366874),(777,1085496717980950733),(779,29319698112917294823981078),(780,3449175),(782,3514711),(784,16644194424),(786,869282149592932502),(789,8966104026902922125513),(790,100949475365906288218857546),(792,11806208973589243494429),(793,1117024664621359281),(794,614091710584585833374241325254),(795,3449191),(796,3481959),(799,9150688574425945243852),(800,15704670314),(803,7084261359569871495198),(804,11437373169657520209951),(805,14161338519),(806,13208413754460270772294),(807,222109000089699),(809,932356735510749238),(810,8966153550553756844182),(811,601711705138400290719162359832),(812,1116998272986374290),(813,9150548933144977547322),(814,87421443301430),(815,14315123807345938333762),(816,837771247731761298),(818,968374537145376934),(820,1053945129088696474),(821,819708462857895969),(826,1080977169931051089),(827,8966176086144348192943),(828,119859250855952),(831,1982682),(836,10201743384),(843,1540347076876484630),(849,133051108532248),(851,74962366974176556989505719),(853,96722736381154319414001696),(854,34156139261156903793066016),(855,73450914497707145518530719),(860,8966203100595286892622),(861,11437787561850562945079),(865,7416487435122425118868),(867,129205167079578),(871,1117024664621293736),(872,1008923974476701785),(878,8966176092743230144678),(882,8486367051903113371681),(888,819742553087795254),(889,136355885252797),(890,12215009334),(892,12483444794),(893,12886097984),(894,133605831188693),(895,13825622094),(896,98967590600828),(897,539769061058762446553242501160),(898,14630928474),(899,15033581664),(900,1085468127255675049),(902,133605831123122),(903,24181431311140196295327758),(904,23879015370781403396653070),(905,12214689846),(907,842261101920067731),(909,12214755382),(912,819742553893199926),(913,15237276345301798739990),(914,12215115830),(915,1013428126947156118),(916,4612122915974116999197),(917,601709892008019875145216278732),(918,102266796220470),(919,1116998272919207993),(920,1080987069696835665),(922,15053020595190619529226),(923,1058448728716075162),(928,1008893188151312417),(941,8265105217604838694970),(942,86322065391674),(947,15704998013),(958,886434588447054839993682411584),(983,8043744286519219970071),(984,72543814313632103021019278),(985,133606032556210),(986,1117026310801514642),(988,136355549806775),(993,4462605538907061055616509398958228),(994,981883686357368922),(995,15436824678),(996,1917146),(997,16107913328),(998,1121523314097250473),(1001,1008905284121591904),(1004,1062978719843836079),(1009,1085494515534741673),(1011,124806650757288),(1016,34156139261164601313984526),(1017,10588822942266880737311),(1019,1917114),(1026,1094495120471548102),(1027,13577366650333038239821),(1028,12322934001327489499206),(1029,125359158403281),(1030,113813011112078),(1031,11806479192865622130720),(1032,3383655),(1033,2629919),(1034,1058466322848489614),(1035,86441553801713007995387935),(1036,12214558774),(1037,932357836364963985),(1038,19647110820264355939172366),(1039,3449209),(1040,36574286084320138514333728),(1041,299615645461932311582263738393),(1042,1094503917638443206),(1043,1026940026482163865),(1044,1062978718233125037),(1045,702641812728717345),(1046,12986944725439260139551),(1047,13872496542763753201752),(1048,2892063),(1049,1589788262728384526),(1050,8486488680436113793171),(1051,124806851977367),(1052,127243907148985244444270679),(1053,1035941176475836487),(1054,8117414157133615882380),(1055,36574286196931022469922886),(1056,8966158069548157690003),(1057,120407194820732),(1058,8523422700980246069390),(1059,1058466873409683663),(1060,14631223350),(1061,1094495670428688586),(1062,8670987630975223414938),(1063,5801368372192018433410412634103822),(1064,73450766883216111613165715),(1065,1035945575932575886),(1066,1058448728514674830),(1067,1085481321395208337),(1068,1094478076094898346),(1069,87971601735822),(1070,1094478076094701715),(1071,1058439931279917086),(1072,123159933567072),(1073,133605830647955),(1074,108205613165563492789141574),(1075,15705260218),(1076,990912328638914707),(1077,73753441141035734159016083),(1078,1008911880251637793),(1079,16308986035),(1080,1094503917571096746),(1081,8412710711340798976150),(1082,931005871429744064899861381174),(1083,68009973429081233077502094),(1084,127558852821175),(1085,19647258394216945615552526),(1086,968361891486441614),(1087,103916131229862),(1088,1196156),(1089,3514721),(1090,2892097),(1091,29319845686888028321480733),(1092,3481935),(1093,3514703),(1094,29319845686869884500394006),(1095,8412728729038447321295),(1096,1786042),(1097,1040449725382910154),(1098,3383607),(1099,299601136580988802734108131342),(1100,8265127719112046247969),(1101,26599578080272879938953242),(1102,3383639),(1103,3088727),(1104,2547999),(1105,2810191),(1106,788217906391629969),(1107,1040432131183337622),(1108,2892119),(1109,16309330098),(1110,986391133402873998),(1111,7084391984306607366177),(1112,12282151058),(1113,102815008776282),(1114,1058448728581857446),(1115,1062978718233223343),(1116,932341340804694166),(1117,1094475876803010707),(1118,1094504467595583658),(1119,986406526632845459),(1120,3383631),(1121,29319845686895725909377038),(1122,1094503917571162290),(1123,10588940058398791647246),(1124,4464548965583463874585),(1125,1085494517078286505),(1126,1026944424931295389),(1127,1040432130981970062),(1128,85766269542459),(1129,102816485294234),(1130,9150593953745940783137),(1131,1196174),(1132,1117026313418997970),(1133,1932097572630560800),(1134,6899870501473763860570),(1135,842274297670213779),(1136,3481969),(1137,133603213525146),(1138,819754099772031030),(1139,716158662750707862),(1140,968361341596418201),(1141,1116998273120780461),(1142,1094503917571219669),(1143,1544801199621603384),(1144,990912328974688403),(1145,102816753819802),(1146,56826413324833400558870668),(1147,55616786528941771532173456),(1148,9150639008432972570679),(1149,8265127745504016564378),(1150,1116998270905163831),(1151,8265069192108837552161),(1152,990912328639144095),(1153,1058449279075868826),(1154,1058448728581857422),(1155,986406529451647123),(1156,950347492976967827),(1157,19647258430258388293386262),(1158,990912328639144083),(1159,103915594293390),(1160,96218677321870),(1161,113811198828690),(1162,986391685037818015),(1163,1035946125889749142),(1164,972895730905194646),(1165,1013428127551529110),(1166,1094495120404332698),(1167,1058469622188712090),(1168,8412728729038447386839),(1169,1058469622188753101),(1170,72846193157825370428661928),(1171,936862535503962271),(1172,118211594494102),(1173,120410617782426),(1174,702645114417717281),(1175,8855301946026721869968),(1176,1026944424662982860),(1177,1026944424931451080),(1178,13872496542762007986201),(1179,102815746965555),(1180,864740062561566745),(1181,1693488158186733624),(1182,986375739837407374),(1183,542278793642921171429886263318),(1184,1035927981598785678),(1185,1094477526070509718),(1186,460562359745172693794660237361),(1187,1094477526070542490),(1188,119311374598343),(1189,1099011914909311159),(1190,1094495120471548054),(1191,8966198612941531087050),(1192,1094498968963555482),(1193,1013412731167121555),(1194,1058466322915647686),(1195,8855495625552529318092),(1196,1013430326775750810),(1197,12986944727638752886809),(1198,8264961087019841667105),(1199,66796730598392923030765590),(1200,10551929440923711389721),(1201,1094498968359362743),(1202,133056142303399),(1203,127007620407462),(1204,26296202859679909463449614),(1205,11806479192865420607517),(1206,986391685037965471),(1207,120960977551507),(1208,65289927304997659861041304),(1209,29319698144468883111936022),(1210,1026944424662892697),(1211,134702725243050),(1212,13577312604388730871887),(1213,1008923972597653593),(1214,1085463728604979342),(1215,1040449725517127830),(1216,1013413832088191132),(1217,936862535235395729),(1218,986376289995956366),(1219,986375740105826446),(1220,1589814654229102662),(1221,29319698112943136233275424),(1222,1044962122311000233),(1223,14955417426364607916704153666395979791),(1224,12214255646),(1225,1085494518957400233),(1226,136355751174322),(1227,842273746773524627),(1228,8707921672962785788108),(1229,1013412731167154318),(1230,1094478076094881962),(1231,120960976511003),(1232,134706416558269),(1233,8670987648019868508330),(1234,87421510336545),(1235,8670987648019868377263),(1236,8929066404872709161106),(1237,14631256210),(1238,8486466158589753508040),(1239,1589788262728417294),(1240,10551929453568162258970),(1241,869294795520090166),(1242,1094478076094660755),(1243,120960976576587),(1244,8966176069101918019757),(1245,55616380669045303061651592),(1246,8486466157489234174016),(1247,1040457423172321486),(1248,945838393240854617),(1249,1121531011819782294),(1250,7121294492848293650486),(1251,1080992019110232231),(1252,34155991687204313848217632),(1253,29319845722928921377816598),(1254,1058466873409683661),(1255,8634062628074900676755),(1256,1121529913046163637),(1257,1040428282691272873),(1258,7121294495598012334134),(1259,119860592877646),(1260,15237519564973598654534),(1261,101167352135719),(1262,8966203116541158547657),(1263,103366643761299),(1264,824258249557745814),(1265,74962366992199753001500882),(1266,1094504467595583690),(1267,1040450275608436886),(1268,16241590296),(1269,827043686533867342118183862342),(1270,1094498968963309715),(1271,869296444452053046),(1272,9150679564477508763822),(1273,40380189004667633181118995578757849113),(1274,1466519),(1275,127008761258150),(1276,299615645461932312131952443417),(1277,8412701699742960402574),(1278,1094478076094898330),(1279,69823878784448976383066262),(1280,8966144560948835467414),(1281,864795044317855900),(1282,864795044317896860),(1283,8966135548799832473746),(1284,1121496924475826326),(1285,129205166981262),(1286,1094498968963571890),(1287,73450582456316567458594962),(1288,1040432681274695830),(1289,11745247374),(1290,968376734960574611),(1291,1094502817254269082),(1292,1117024664487215250),(1293,86445059002895917297958926),(1294,1058470171944542378),(1295,119859653353536),(1296,614092315157968915353534701688),(1297,1094495670428229779),(1298,14631305280),(1299,12349530278),(1300,134156727279763),(1302,12617969311018801094687),(1303,15436562534),(1304,1026919683100868776),(1305,12987070831177165439005),(1306,1085496717980573866),(1307,1932097572630626336),(1308,8929021365024385925136),(1309,986391134678106271),(1310,986376289995923603),(1311,96768768688274),(1312,842269899086864539),(1313,837768498281513018),(1314,103366643630226),(1315,106115422871725),(1316,8412526042313250930856),(1317,846779546095444141),(1318,465521978694990563564387024926),(1319,8671010152272834715817),(1320,810742502202261534),(1321,864790096045736000),(1322,1117026313418776754),(1323,842264950210740366),(1324,56825306493165181198278796),(1325,1040455773099507878),(1326,842273747041992851),(1327,1094503917571063974),(1328,13825065019),(1329,1094503917638443174),(1330,1080977166776803345),(1331,101716571013289),(1332,995415378779332754),(1333,842269349196808334),(1334,1008893738108059706),(1335,74962366929137810325889171),(1336,8670811988390866796691),(1337,968361891486474387),(1338,8966153565948462940307),(1339,119859652853819),(1340,118209782210706),(1341,6936818038314403881103),(1342,103366643605651),(1343,1058448729051619482),(1344,1058470170803527855),(1345,127008962691278),(1346,29319845718421472788291606),(1347,1008893188419584033),(1348,1094478076094898333),(1349,65289927304997658451706002),(1350,1117015867252736089),(1351,1085496717980590253),(1352,12987016787981905813536),(1353,8375664084311025746090),(1354,65289410719586457463455889),(1355,26599578134329822517215302),(1356,990912328639144093),(1357,1117024664621359272),(1358,1094503917571219657),(1359,1117026313418735794),(1360,14631026718),(1361,119859653853248),(1362,614090803558139179633424580776),(1363,5030631863957386563715866889134251),(1364,972895727415115923),(1365,1094503367748239538),(1366,810742502202212376),(1367,1058472916629209118),(1368,128104850071694),(1369,7084252339176946802713),(1370,255044967790932805512935505942),(1371,1008921775722152029),(1372,7084391996402779259034),(1373,7121262966551994310710),(1374,4381461043096104420541146531512456),(1375,73450914556265487559999694),(1376,8670996655768945770638),(1377,927820696397815889),(1378,8634085138372831223839),(1379,564566551271195428713596698780),(1380,1035941172315086919),(1381,968374535937319069),(1382,1094475325906346131),(1383,8965982411568625025088),(1384,9150666051479267508390),(1385,864777999672418337),(1386,1117019159747502185),(1387,12349530258),(1388,12550774955),(1389,1121525514999529642),(1390,8412526041763293757582),(1391,8412584591307564245134),(1392,1116991675178483832),(1393,255044967790932804960025493521),(1394,1058449279075877039),(1395,981871590655615127),(1396,1058442681200779430),(1397,68915893012529460567990440),(1399,9150679559526753444023),(1400,8412701705241055862938),(1401,8412557571359201657000),(1402,1026919682631073959),(1403,8929151952371149840465),(1404,931005871798895159290219675704),(1405,1099011914909573335),(1406,123615100178952994481725446),(1407,990912328102273181),(1408,68915671624569631903293594),(1409,8412710711340798935190),(1410,842273747041968275),(1411,68613513974664914764382374),(1412,120410617364555),(1414,1040432681274720431),(1415,133051511185438),(1416,1040437628540108969),(1417,8080516174183870578843),(1418,71032878391039350506381512),(1419,1053941280395296874),(1420,846779546028318867),(1421,1026919682631098536),(1422,16644784248),(1423,927840490828922958),(1424,1089970077414260850),(1425,7896044219949998620695),(1426,1094502817254269129),(1427,1094495120404390089),(1428,102816485187731),(1429,11437373169657520111647),(1430,1835104),(1431,11409866894),(1432,15705309280),(1433,15034171488),(1434,8966176086144348250259),(1435,1094498966815842487),(1436,2398346975798534291481),(1437,129207784317098),(1438,1099011912090706067),(1439,11409670193),(1440,1099011913835569335),(1441,106115422740637),(1442,118761685672083),(1443,1085463728873529489),(1444,12322888959833724805134),(1445,87421711753363),(1446,1058466873409659027),(1447,12885426235),(1448,124807120396443),(1449,1080993118353318063),(1450,1058442131310518414),(1451,1094498968963342483),(1452,842269349196734606),(1453,9150666051479267631279),(1454,74962256293718159898493070),(1455,824254950418817166),(1456,8670811985642087702675),(1457,564566551012904980684949651611),(1458,571994191359324752222656626843),(1459,10551893412126692392977),(1460,102266662387880),(1461,16107651184),(1462,12987070831177367224352),(1463,1094492919233421465),(1464,1008909131405549664),(1465,702640713217089569),(1466,16644915320),(1467,16108044400),(1468,113643491624268673533354039),(1469,6973711525362110013470),(1470,8486322025807343861928),(1471,9150512907648506642489),(1472,65289853400915678606860424),(1473,810742502202245148),(1474,68915671633577930871070874),(1475,648586521364127759),(1476,105565599539264),(1477,8523382168583667310797),(1478,136355146842232),(1479,8265123235304366096417),(1480,37887480728195765903539943364824760456),(1481,128655344189494),(1482,15704768542),(1483,1982523),(1484,1982650),(1485,14630912016),(1486,1008893188419747873),(1487,72542633411202530060918817),(1488,8965959894120512446615),(1489,711652310518341665),(1490,3579078225696647274521),(1491,9150422813660022513722),(1492,54408192786748712834834463),(1493,711654513232846881),(1494,1116995522596659320),(1495,16644989074),(1496,963853891463290969),(1497,127005875388566),(1498,8929151952371149709393),(1499,133056611459186),(1500,16643981371),(1501,16644522104),(1502,12617969311017995788313),(1503,7121285482350571135129),(1504,7121285486749087408273),(1505,1040450275608486038),(1506,1099011915513651410),(1507,1196123),(1508,129207784521874),(1509,7121285486749087408281),(1510,7896044216647773003834),(1511,986394431937814670),(1512,100616790859927),(1513,102816283836562),(1514,123160135155913),(1515,15680196381248863199246),(1516,9150454359204419666040),(1517,8929093430319905046642),(1518,1058466323519627465),(1519,100949475365900790123339790),(1520,188030850195478),(1521,8855504637700055998634),(1522,8634040080387332194393),(1523,8670811988390934077609),(1524,12550856883),(1525,1121514516997619865),(1526,1008911880251736097),(1527,16107069552),(1528,16644980856),(1529,65289927079803932852248712),(1530,4929207435027467398317500863725768),(1531,460569009612024922585177374778),(1532,136351925076083),(1533,9150593984536695742522),(1534,87421443293329),(1535,11476885655),(1536,4929190097820775491742683230421134),(1537,599232802376341099175820443793),(1538,12618009843414642122777),(1539,15200626076826045120544),(1540,12013887643),(1541,68916852234211894783967389),(1542,6825858310558175469597),(1543,842260552030011537),(1544,9150620994039630798912),(1545,8671005645374336917646),(1546,616567589556158270524877930650),(1547,12282306727),(1548,968379483672469568),(1549,11812552870),(1550,15772115115),(1551,13892837519),(1552,8929070911222122463402),(1553,127005875323022),(1554,15503646887),(1555,11812552850),(1556,16174686353),(1557,64684246684886104099962903),(1558,126456052400270),(1559,12684992654),(1560,1585388571379499040),(1561,13577312604387119996945),(1562,11806974655895244832800),(1563,1058466323049865370),(1564,1089987120515678387),(1565,12987016787981905428497),(1566,12987016787981637378080),(1567,8633923006042299809964),(1568,68915745429563624255717533),(1569,133055538266176),(1570,12986944724889504055321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ac2638563143d 0x1e1c3da81cf13fa 0x26543538a8d13e6 0x195c060859d04ba) (w 0x1fc43541cf965a 0x303414846a79682 0x28845448a7d0d96 0x1004546486b84ba)) (q (w 0x1ed4353886b084e 0x754401825d132a 0x30459681cf1822 0x168c35c859d0cae) (w 0x16344eb41cf80de 0x2cdc3d684c30e6e 0xa345d983cd04ba 0x81453e43cd84ba))) (q (q (w 0x2c1437f458d960a 0xf341488ba10caf 0x29f437f43cd84ba 0x57421a88208d73) (w 0x2d436d854b0f36 0x1e8c37f8bd10d4e 0x1ae4172806f0ee6 0xad415b86950f56)) (q (w 0x9d432b8205163e 0x250c0d082970d72 0x1f9c3d943cd879a 0x251c1028b850caf) (w 0x1ae613a81df04ba 0x195446284e306fd 0x9e43f3853d121e 0xa5435c810903be)))) (q (q (q (w 0x1a9c2b686090672 0x97414884cf035a 0x172409c8aa086ff 0xc4c51246558bd6) (w 0xd9425d46558caa 0xdfc014865502a2 0x1c42d486090816 0x131c07181090206)) (q (w 0xb2414b82e50d72 0x6b435382790ada 0xa5414881df099e 0x2c6400442c984ba) (w 0x1a9c13c87e70592 0xa440ef84cf035a 0xa4459b825d052a 0x29f40d441df84ba))) (q (q (w 0x192c0d042c990b2 0x2c121b2c963166e 0x77c1b281ad1742 0x26b41e8803e86ff) (w 0x7e4260850b10a6 0x1b6c0fa87c88db7 0x15742d48563066a 0x9ec1bf856d098e)) (q (w 0x1a9c58280b10b1a 0xd9426782b3035a 0x1bc1e681df0592 0x1ae44fe41cf839e) (w 0x77e12e8291052a 0x20ba159c2d91625 0x4242fd4365885e 0xf3621784aa86ff))))) (q (q (q (q (w 0xa3a2b6cb5b0011 0x29f40a746b997d2 0x1bfe13682908db7 0x9e44a586a70359) (w 0x15fc42c8c3f0dfe 0x130a353c1bd0fc2 0x9ec43f894b184a 0x105a353c57f0d4e)) (q (w 0x130a37fc7b717ca 0x218c07e810316ca 0x24320857f0212 0x2d041ee86fe8ee7) (w 0x20842f5854b113a 0x1a840ae8be50626 0x1b9c332877f0fea 0x2e1415782b7056a))) (q (q (w 0x9b458b8bd1052e 0x77c4a3809103de 0x15fc17280090ee6 0x250a373c6a70fc2) (w 0x7bc58b81cb0592 0x15fc37388590d4e 0x16340fc46a78012 0x130c0d681d1160a)) (q (w 0xa442bf864b12c6 0x7fa2c6c57f0342 0x1b9e36f8777018a 0x15e437fcb051101) (w 0x195c58d47738d4e 0xfdc1f880ba8caf 0x2ec60086688177 0x17ac2e4813b0052)))) (q (q (q (w 0x2f445ca815d0626 0xabc3e486a90f0e 0x81432b81bb056a 0xb24172827505b2) (w 0x15fc048828d0ee6 0x163414b86a70af2 0xa3608481a68177 0x2ec0ef89430f92)) (q (w 0x309414740bb8afe 0x2ee05d87f6855f 0x4f630f85bf0279 0xb2612282bf0649) (w 0x1ad436b81550ce1 0x15e458b4155892e 0x125e2ea823505b3 0x15e436281590fad))) (q (q (w 0x24540808b95150e 0x1fdc3e4815105be 0x28f40d8458d8b4e 0x5ac0ac86a1172a) (w 0x1f240a886c50fae 0x22640838bd28caf 0x1f9c32b8579150e 0xbe417d82fd153e)) (q (w 0x15fc2d385a10b1a 0x19a22c6c7c90fee 0x1bbc341810711ba 0x117c0a8815702da) (w 0xf44e781b08caf 0x6c2334c98503f2 0x1f7c353c48d0ac6 0x1c043348b9502ca)))))) (q (q (q (q (q (w 0x40417f830105c6 0x15fc3c386570d9a 0x16343e487f702a2 0x2e543538ac48caf) (w 0xc041718b170cd2 0x5442bf810105fe 0x195c2bc87c90fee 0x28f432046698b1a)) (q (w 0x55c0b48b950d42 0x15e43bf86690d8a 0x16343e481510cae 0x19042bc88808caf) (w 0xb260cd82c88cd3 0x2e9224ac1970929 0x157c0ea46a782be 0x4660b0811883ab))) (q (q (w 0xb7a2afc1f51099 0x7623b9c7f70cae 0x1dcc08084990af2 0x195c3e4896d172a) (w 0x19a20ecc7f70b1a 0x1f243fb858d8212 0x1dce2d387de8caf 0x11c2389c7130e95)) (q (w 0x151c3a5c2df098e 0x1e6e3e487f70afe 0x1e6c3d1c3f70cd1 0x1e6e32b87c90afe) (w 0x1f323d9c5a10f0d 0x1f9c19d87b7868a 0x24ac1be8c15091e 0xfdc4868b5706a2)))) (q (q (q (w 0x15fc00485a10cd2 0x8143cd87eb0f92 0x1fdc32b82e305be 0x130c3d185488f37) (w 0x15fc3e4879b0f9b 0x84e10985208f37 0xc4c150859d0fe9 0x172411685eb16ee)) (q (w 0x26c2290c13b10f6 0x242c2f581a30b92 0x1fd436282a112d6 0x14e413389d105fe) (w 0x1e4c05182cb0afe 0x19a2133c2e50af2 0x117c165800100ca 0xb43e487930e16))) (q (q (w 0x28c17285210056 0x1c4c32b82df03b2 0x1e6c2bc87f70176 0x1fd42ce8b768e17) (w 0xc4c18a82a1045a 0x1c2c4d885c90bd6 0x130c1338ab9021e 0x1dfc290802d0056)) (q (w 0x1fdc32b82df05ca 0x76405d87130146 0x16da015c79b0af2 0x13a41a2833b0866) (w 0x6e455881cd1572 0x151a016c9fb06e6 0x2c5c133c27b0f46 0xbc3d2802b005a))))) (q (q (q (q (w 0x7642bf85210052 0xb943f080a30f92 0x195c17182df040a 0x243fb80bb0e26) (w 0xae3cd85790efe 0x195c16f82670f91 0xdf2016c57f0fee 0x88c334803b07ee)) (q (w 0xb458d81cd046e 0x8143f087c90afe 0x1fdc32b82e305be 0x15e4015867d0012) (w 0x1f242bf87cd0f36 0x1f243e6857e8057 0x10bc2d087f4805b 0x188c2d387d71466))) (q (q (w 0x88c014813b0b92 0x2c6c24b802d039a 0xac30782f90d8a 0x2416f82e3040a) (w 0x28c3cd85790fc2 0x1c4c3fb81d90cae 0x16343a5402b8176 0x1f241f885470b42)) (q (w 0xa8c016c7f70afe 0xcc43eb42678056 0x10fc49887f511fa 0x10341068427104e) (w 0x195c495847108ee 0x22ac38981d904ce 0x151c2a58a0d0986 0xac15187c907e2)))) (q (q (q (w 0x1f7a133c57f0176 0x24c440188fd0662 0x8342138827087e 0x24ac2388477081a) (w 0x22ac38981d90cae 0x151c2a58a0d0986 0xac15187c907e2 0x99c2bc857f0176)) (q (w 0xae01582a3005a 0x130c19d87b71635 0x24ac1a8837d081a 0x22ac48085490a8e) (w 0x25b410281f90afe 0xac5ca810705c6 0x15fc3d187f70f92 0x131c2a3402d8f92))) (q (q (w 0x1fdc4b6857f1202 0xb43e4802b172a 0xae2bf87c90f46 0x40c45985850c81) (w 0x76607d88e6805b 0x7e63c985870ead 0x4ea133c2350011 0x191c3694351918e)) (q (w 0x125e44283cc86e7 0x148636b86e10626 0xbc400c800b0345 0xd044d88b2b0c92) (w 0x17cc2df85e70626 0x68e2e28b2a8017 0xeb2178c2a50661 0x219a2c2c80d0c06))))))) (q (q (q (q (q (q (w 0x1bba05dc0bb04ba 0x20ec26c458d970e 0xc843af45b79022 0x180e10782208643) (w 0x191e34c80950e85 0x1db232bc7c30255 0x5233ec68f054e 0x66e06e80db0336)) (q (w 0x1b864c681e913a5 0x2df2385cb590011 0x9842a4474b83e2 0xdbc3e8479b87ea) (w 0x1e8e46a878486df 0x1ce21b9c3730dd9 0x102c2ae428b8516 0x1f0e150880e8f6f))) (q (q (w 0x2fca3e6c0a91375 0x220c61d47d7904e 0xc5435685f10b22 0x7940d047f5845a) (w 0x208a417c1cb17ce 0x2a40414823854a 0x1acc17b876e909b 0x8e4492486791a2)) (q (w 0x221619f841490d7 0x1e1a44cc1050df5 0x1d52455c77f0af2 0x40c0d348b3969e) (w 0x160c3a748c790aa 0x26454248d18e72 0x1d542c1878291ab 0x1cb6396875291bb)))) (q (q (q (w 0x239e2558b9f094d 0x105c3a480990d3d 0xfc4581469f910a 0x1de40b6867a8e93) (w 0x150a306c60d0d7e 0x37c61544118822 0x5f404f40df8122 0x46c25680dd0e62)) (q (w 0x24414880df02a2 0xf7423585410836 0x15f45e640dd88ee 0x12ac398818f0d52) (w 0xa8c0a884ad12b6 0x1aa42be868e81bf 0x256c0bb873a8237 0x1cc55e446b980a))) (q (q (w 0x11ae235811b01c2 0x37c2358b3d0935 0x188c30e80dd0a8e 0x12f426c85b70c76) (w 0x167c596849f0822 0xccc2ce84770b42 0xdac1b384ed066a 0xd8c4aa883b145e)) (q (w 0x2c94151835d0fee 0x37627d88911732 0x37e3f4857d0ec1 0x2d3a06ec56901b9) (w 0xd7608d832102ee 0x20ec15184491009 0x22445cc833d104a 0xa461643638fee))))) (q (q (q (q (w 0xdae530875886cf 0x5942a98b4b0935 0x188c256835d0823 0x1e1c1dd83a51182) (w 0x11ae24387f70ffa 0x188c25684110641 0x1d541dd83a51182 0x1fdc235857d0ed2)) (q (w 0x26142a94411890e 0x11ae448815102ca 0x171418a85930a59 0xdb428b84bd09be) (w 0x230440888e11012 0x18bc31186290be6 0x1d541dd846b1522 0x1fdc23b876f0ed2))) (q (q (w 0x9fc09b45418052 0x38c07d83170aa6 0x14f426f84750b8a 0x20241b68517097a) (w 0x17cc2df88c11022 0x11ac548862f0c46 0x15042be87fd0f0e 0xa43fb889108ee)) (q (w 0x3014454895a8ad3 0x1cc361811b06ba 0x11a424d854913ea 0x834260894f0546) (w 0x10442b48a2f104a 0x16842cf8487093e 0x167423b8b990aea 0xcd419987f71122)))) (q (q (q (w 0xdac06e8363066e 0x23541dd8b6a841b 0x112408d84870546 0x11dc106845708a6) (w 0xdac06e83630b3a 0xdb401483a6841b 0x154c07d8475029e 0x1054048809707ba)) (q (w 0x188c460889d0832 0x1124473811b0546 0x1bc448842708ae 0x14fc4ed84de812f) (w 0x20241b68517097a 0x12b431188c11022 0x1ff43c383bb08d6 0x11dc5cc85410afa))) (q (q (w 0xa403787f70b3a 0x13044f68ad6866f 0x15d42088337145e 0x2e64243849f012e) (w 0x1fdc448859d08ee 0x3741b183350666 0x834396806f06d6 0x30dc07f849a812f)) (q (w 0x2f744ab85750a7a 0x3742cf849f012e 0x16745cc8333066a 0x98a04bc7f71122) (w 0x271c03e81b9144e 0x10342ba854709fe 0x130419d88fb07d6 0xde428b84cf0866)))))) (q (q (q (q (q (w 0x24745ff842081bb 0xe44242851107e2 0x145c26080dd072e 0x26bc25540dd86f2) (w 0x126c08285531756 0xa4226891d01c6 0x109c4058069006a 0x133c260843301ba)) (q (w 0x11dc5cc83790a2e 0x25c3fb88910b3a 0x9ac2d74035890e 0xcc08880670b56) (w 0x286c07481370062 0x1c543cc80df0aa6 0x126a033c57d0d9a 0x22ec56b4069927a))) (q (q (w 0x1a408d829f0e5a 0xc4c0338069806e 0x1a0c2f985bf0b8e 0x8b411582290c5e) (w 0x219c44380091522 0x1b342d0878702e2 0x2e642be87eb0866 0x25c3fb889108ee)) (q (w 0x121c2ce8b6b0776 0x19ba033c03506d6 0x1d543fa800900d2 0x1fdc4488b990b42) (w 0x2dac1dd876f16d6 0x3762d0875480d3 0x1dbc034811192d6 0x2a4431785f30d66)))) (q (q (q (w 0x219c06e406996d6 0xcc09d406980d2 0x39c072809b0b66 0x22341fe813881cf) (w 0xa640d785af01ce 0x2c8c41d897281cf 0x6541e782a3179a 0x39c39683d90936)) (q (w 0xc4c11582290012 0x16843aa8867062a 0x17cc2df80690aa6 0x1fdc5cc8a910c5e) (w 0x121c5b583bb01be 0x1acc3ab86f706d6 0x1a40b880dc80d3 0x19c3b184330d66))) (q (q (w 0x167423b8487006a 0x2c5201ac0971122 0x2a4425687ad0766 0x219c18985f11106) (w 0x1684581878702e2 0x10345e28547033a 0x11dc5cc849f07d6 0x1b342ce8b6b0fee)) (q (w 0xd414b84870866 0x19e3f588911266 0x126c03b807d0add 0x279458a83f1123a) (w 0x17cc31887b280d3 0xa5c2be8a910c5e 0x39e160811a81bb 0x3740b8816b0f0e))))) (q (q (q (q (w 0xe5c1c8806906d6 0x121c01a806706ee 0x2e6421989330d9a 0x2dac3fb889108ee) (w 0x19e2be87eb0b3a 0x22034c0c903b1 0x1a0c07d80dd914a 0x1e1c0b281790aa6)) (q (w 0x121c44881510b42 0xdc09c8552832b 0xae408d420d8052 0x26c2d9872d0126) (w 0x4e444680310066 0x24c4c385528127 0x6bc2d78683041a 0xb9c174822d0456))) (q (q (w 0xc4c18b800905a2 0x1c543cc80df1122 0x17cc1dd82970afa 0x1ecc548862f0b7e) (w 0x121c2be8b6b032a 0xccc2ce8477093e 0xdac0338097066a 0x201415140938b3e)) (q (w 0x6be448833d1076 0x3bc05083c10b69 0x4ec25684ab01da 0x17c42e488830272) (w 0xec34140a18bd6 0x3b618b8009045a 0x25a44ad87230c45 0xb04396811b013e)))) (q (q (q (w 0x284076878700de 0x1c543cc80df0266 0xa8c01482970afa 0x14041fb8880813f) (w 0x65404f855301f6 0x18ac2cf8487093e 0x24c1bc8bdd101a 0x19c1998335012e)) (q (w 0x224423b8b990afa 0x19e2ce8b6b0fee 0x224428083f70935 0x11240d740938fee) (w 0x23045a483a50546 0xdac1dd8a910c46 0x2dac5cc80290126 0x25144c2409789ae))) (q (q (w 0x2a4431785f3062e 0x1d6204fcbcf0eaa 0x276204fc09f102a 0x253c311836306da) (w 0xdac5178a9109f6 0x3ec04f8093012e 0x11dc5cc84910866 0x16745b587f71122)) (q (w 0xa5c24380670ec6 0x17cc0884097806a 0xdac548809f8c5e 0x41424d40a18ede) (w 0x22445cc80a10126 0x25c3598b6b0fee 0x121c033859d08ee 0x1d52049c035052e)))))))) (q (q (q (q (q (q (q (w 0x5c40b5809781ce 0x36405286f88143 0x115c337801100d2 0x16843aa835d02f2) (w 0x54405086b30866 0x19c3b188910126 0x25a034c035090e 0x256a049c16502be)) (q (w 0x25e1518b231066 0xdac3ae8b0906a1 0x22441f8845f0c56 0x2c0c04884491732) (w 0x11dc5cc809707e2 0x154c049859d16d6 0x1244243803500d2 0x224403387630866))) (q (q (w 0x444640978236 0xeec018803300ca 0x2c0c1b586f90122 0x2e6422483f10c56) (w 0x16745b5845f08ee 0x154c04987570dee 0x43c243803500d2 0x19c3b184330922)) (q (w 0x6400340019122 0x17cc2df85c312c2 0x2c8c5e6895b0c5e 0x46c04b80010546) (w 0xa5c3ab86f701be 0x1d5424385530126 0x11dc01a80690b42 0x1b42d8400780ce)))) (q (q (q (w 0xc5c14182f30456 0x662f985e70626 0x12b43ac83b30a3d 0x6409b40339522) (w 0x28c019862f0b7e 0x14e401480010546 0x1bdc06f87f71732 0x154c04982970ede)) (q (w 0x22442d08755090e 0x11dc2ce8b6b00d2 0x7f415c872d00ce 0x1c15e82c316d2) (w 0x2443a44001806a 0x661a0813b0546 0x243ac803b0cdd 0x188c5488c3b0066))) (q (q (w 0x1cb400080190b92 0x2e6424880070572 0x2dac3fb889108ee 0x154c04987630b3a) (w 0x19c243803500d2 0x1dbc2f581108003 0x1a42a98093052e 0x43598487006a)) (q (w 0xddc48e400780ce 0x38c1a080190546 0xae459140198272 0x24400c8a010e5a) (w 0x2e6409c813b01c6 0x24c3b187f71122 0x121c01a80690aa6 0x1e00385c900ce))))) (q (q (q (q (w 0x1c014809f0065 0x154c04980010d66 0x121c01a829700d2 0x2dac3fb889108ee) (w 0x167c033876f0b3a 0x1e1dd87688003 0x7040dd81bf16d1 0x44b781b28033)) (q (w 0x224400c845106ee 0x6c45b440338fee 0x22443fb837712de 0x6422880330002) (w 0xcc4b781b48067 0x2244000845106ee 0x2212019c0190fee 0x28ba01ac62d136e))) (q (q (w 0x230444e8035157e 0x2e641b58c3d0c46 0x109c3fb88910002 0x16745b585710826) (w 0x167c2d0848706ba 0x4bc22d40358066 0x22442cf803517ba 0xce20980330fee)) (q (w 0xd6337857d0d05 0xa8c4258377087d 0x22440008b990066 0x1522019c0190fee) (w 0x11c44fa8077035a 0x1522033c3f10842 0x1a65cc81ad0356 0x46c264859f090d)))) (q (q (q (w 0x154c07180670546 0x218c26081af020a 0xde4000847100d2 0x2e6401988910fee) (w 0x1b415c83ce80db 0xd42036cb9900d2 0xd9c5b5848717da 0xdb42ce85a10b3e)) (q (w 0x1cb4051837906d6 0xcc03382a30aa6 0x2e6400088910fee 0x218c260850b00da) (w 0x11c403485bb020a 0x22443fb8b990002 0xfdc2ce849a8067 0x22443fb8b990066))) (q (q (w 0x1a62be86cc8067 0x6d45b4406d8d66 0xe0419485d08127 0x6cc04940978742) (w 0xcc448896f0362 0x8dc52840018002 0x20439b40338462 0x217c29586ea8127)) (q (w 0x1bbc5508b950aee 0x2c3a04fc2cb0066 0x1cdc51f807f0a8e 0x1bbc1658b9510be) (w 0x27e04f827104f6 0x27e04f8ae51729 0x217c16e8257161d 0xcc16586ef172a)))))) (q (q (q (q (q (w 0x151c03f85f88143 0x1cdc37785770dd6 0x284138827b172a 0x23d2019c09f0066) (w 0x2104555409f810a 0x22050c25f07ea 0x1f6400440338066 0x3b6481800881cf)) (q (w 0x3be39d81610cd9 0xaa088c3bf1865 0x229a097c57f04ae 0x218a0cac25f00ee) (w 0x110421041af8982 0x5c434841fd87ce 0x1afa106c6850d36 0x2f5c2e6422982d2))) (q (q (w 0x8ae5b383bd005e 0x6a2131c03d1281 0x9ae0c18b47014a 0x2214fc86f0d5d) (w 0xa7c45942bd806e 0x1cda14fc6fb07ee 0x10c5c482c390de 0x1bec1fb8787186e)) (q (w 0x424459429f853e 0x2214fc29f0df6 0xbe44ce42e78076 0x3be07786d285d3) (w 0xcde27285710be9 0xd764768a9d0675 0xd5e1f6843306ad 0x221b1c0f71211)))) (q (q (q (w 0xe7c0e7436792fa 0xe962b986b88703 0x19fa1e0c42f0829 0x7b457940bb8176) (w 0xa562688293052a 0x1fda108c211060d 0xc1e1cf857f039e 0x176c03f807b03bd)) (q (w 0xb6a1f6c25d12c6 0x42452e42db8da2 0xde460e8513035a 0xe061c0857f0cfe) (w 0x69414843fd9732 0x69600083f70a8e 0xff412f802b0702 0x10461c0889087fb))) (q (q (w 0x19021fec1a907fa 0x6b437c8587143a 0x69401544139356 0xe041fe841304be) (w 0xe045cc83811122 0x1ec03b8c36834b 0xe040d4841287fb 0xc1c0d2841107fa)) (q (w 0x1b8c0ab86c0834b 0x55c30043078ef6 0x15dc36443818df6 0x1cdc362441190de) (w 0x104436685790012 0x104603486b30d9a 0x104e39b8a031205 0x42435e857b0d99))))) (q (q (q (q (w 0x180403486b30822 0x1046535800880d3 0x2221fc1b9125d 0x14d4273426b84d6) (w 0xfdc4a888d88883 0x5245f6444990c6 0x89c45a445182a2 0x115e11689c888a7)) (q (w 0x75e0f081d503ad 0x179c18b81a30681 0x10920d1c5f30b7e 0x28b218bc3f510a2) (w 0x17cc2cb445b8c3e 0x36a235c61f113a 0x1fc03a8ab911e6 0x20c0438ab8890b))) (q (q (w 0x2f8c2874083890a 0x13260568624810f 0xa1a6c3590699 0x29ca1acc303060a) (w 0x62442d417f82fe 0xba426244d1806e 0x241411e8adf0c06 0xdfc33f44e583ea)) (q (w 0x2f6c27dc1f505c2 0x13fe5a984c5149e 0x183a280c42f1465 0x3ec47445118202) (w 0x48609080e08a57 0x10620c7c18f07f5 0x230a1fdc33f085e 0x11d4238836d08ee)))) (q (q (q (w 0x188c618846e8a6b 0x4e438785c906da 0x14b2237c53501c6 0x1e0a296c6430b32) (w 0x8fc3fc453d862a 0x17ec4fa8b608a83 0x1f6a2a4c7330afe 0xa9414245698b46)) (q (w 0x15c65cb876a8adf 0x17cc31845738a92 0x8f429e45878c5e 0x10d45de453d844e) (w 0x14f629e87328b2f 0x188c18a852d0959 0x8dc590452d8bd6 0x1daa2ccc7330462))) (q (q (w 0x9439986ab101e 0x7444cb45ab8542 0x16ce0e881d48b5f 0x213a2dac4ff0e65) (w 0x2e622dbc7330052 0x16d62bf85a50b6a 0x15fc0d28c39186d 0x2042fd45c38cfe)) (q (w 0x170c3d483bb0a6a 0x2c4c014873704e2 0x2e64572890503ea 0x1ccc2bf867f004a) (w 0xa0415085e08b8f 0x16cc125874f0503 0xb9410f8737038a 0x9457281f51626))))))) (q (q (q (q (q (q (w 0x2e64399857f0cfe 0x171c3fc859d0ffe 0x15022d9c5b50f06 0xe7c3998bb50776) (w 0x17c42c888da8a83 0x1fe418a86ad1002 0x1ccc022823f1472 0xb942d98227004a)) (q (w 0x6e417c82488b23 0x10e445b45b58416 0x1ab429685151182 0x8d415887830052) (w 0x1ccc29285b51642 0xb94113857f004a 0x16cc2a085910416 0x20042ca84ac8873))) (q (q (w 0x17c4590888305fe 0x10e43fc853d0472 0xb9401287330a82 0x170a21cc5b30416) (w 0x1ea41bf873704e2 0x1ccc2bf867f0872 0x10e41bf89028873 0x2e6433f857f0e66)) (q (w 0x1456014887a8873 0x188c20c859b095d 0x14962e585c90c32 0x13a2296c4390ad1) (w 0x2eda0eec1e903ba 0x14f6400873309fe 0x7d42cc837f11a5 0x1584124437f8e66)))) (q (q (q (w 0x17ac460837f15ee 0xb9410583150cfe 0x1ea42bf81f509f6 0x1fe411380250e66) (w 0x14b42b8853d0f06 0x111431984e8804b 0xd244228bc30436 0x1f942b88549004a)) (q (w 0x1eec39984390fb6 0x259410f40258a5a 0x2e642118b5303ea 0x10e43ed84b10ae6) (w 0x14b401287bb0e66 0x23c42fd40258afe 0x1eec012867f1732 0x4442c58934804b))) (q (q (w 0x62c4a986810d4a 0x16dc1ef87a90bf6 0x10e43ed87330052 0x4463a782a10a92) (w 0x924595818b0dd5 0x2154158890f038a 0x207c4708111120a 0x17b42f785c9112a)) (q (w 0x1ffc2d582a10bd6 0x10e43ed874f0b3e 0x20042a487f9004a 0x2e6439984ff0f06) (w 0x4461058a92804b 0x940e88b071421 0x2e645a981f50a92 0x1ccc5cc84fb0e66))))) (q (q (q (q (w 0x15fc21c87db0b46 0xdfe01e8a5a804b 0x2d4a1efcb531731 0x1ccc2bf8b990b46) (w 0x9426284390fb6 0x2c3408882dc804b 0x1e1a088c1d1043e 0x97401284398aee)) (q (w 0x1dc37d44b180de 0x1bc25888a70e6e 0x13a603786fa8963 0x8c402083fd14ed) (w 0xf84079813c89f7 0x151c46e40f38eee 0x1ec27d8a5304f2 0x87c53384e90162))) (q (q (w 0x12c43aa81d1119e 0x2c64538b0d00de 0x199461b846d14b5 0x1bec03b807b03a2) (w 0x4f603788a70162 0xf8603789390ee9 0x4f41f088c501e5 0x199404884b10eaa)) (q (w 0x2f4436b807b03a2 0x2c437d80a70d22 0x29e014806f114e 0x9e45e2813d1885) (w 0x29c11181e51636 0x2c40f886fb00f6 0x229c03781d10ef6 0x7b456740a7961a)))) (q (q (q (w 0x744531806f07b2 0x1c7425888dd014e 0x2c62bf80a780de 0x2c437d825f0055) (w 0xf6a053c06f014e 0x24c41d5841d1246 0x1a82058c6950d3a 0x2c4079c6a90af2)) (q (w 0x10f434e8695078e 0x27a45fa83da8163 0x2c41cf869d0886 0x18d420e89e28163) (w 0x110c222869d0d46 0x1aa42d180b1087a 0x1cdc35040b181e6 0x1a2404081030af2))) (q (q (w 0x2c4354839b0842 0x19da09ec11b0d16 0xc543508009044e 0x4dc2e485eb0af2) (w 0x2534246809102a6 0x4f434386910162 0x27a435483db0236 0x7c624683da83db)) (q (w 0xec21d5c4010d11 0xeac54589710e6e 0x253449983430012 0x3ac34c880507e2) (w 0x4f4343869d0d0a 0x7c405880e30236 0x1a12075c1ed13d2 0x1aa407582f703e2)))))) (q (q (q (q (q (w 0x19c1ed40eb8d22 0x2c605880eb13d2 0x297c01240eb8b4e 0x11e423d865e827b) (w 0x7c64c484a683db 0x1a2c01b839b0299 0xeae452868a85ef 0xf2c19d83431305)) (q (w 0x1a6407d83aa878f 0xc745d1820d042e 0x83634d8151061a 0x19a10bca0d0049) (w 0xb1c192430d86ba 0xb1e03781511752 0xc76192823b0d15 0x102c545427984f2))) (q (q (w 0x15741d5c3f10b76 0x1bc2d082790ab2 0x834348815105ee 0x1bcc1d5855884f3) (w 0x1bc13c83030b42 0x834348815105ee 0xeae2d084c684f3 0xeac2d086090639)) (q (w 0x1a440a88279091e 0x95c08d4279841a 0x9e44f483f10a8e 0x16ec54c8660863b) (w 0x2c0c51480b88757 0xfc42a383ab0922 0x91419289e90d3a 0x1bc18e85a1058e)))) (q (q (q (w 0x1a440a882f70d0e 0x2e613c869b041a 0x1a4405c82fd0235 0x22fc34440b9841a) (w 0x54405c8741048b 0x2e41228baa8173 0x1cfa05cc69b02a2 0x9ca122c66d005e)) (q (w 0xbc5ef427389aa 0x5642d387dc84f3 0x2c72163c6cb06b6 0x231401542f78212) (w 0x2eb4376431d8cfe 0x1bb21adc0e3026e 0xeae014803d0276 0x17ac2e4835b05c5))) (q (q (w 0x89c570831504e2 0x1e141728221121e 0x24dc143435b97b2 0x16e4113821f038a) (w 0x1bb42e582f710f6 0xa401e83ab0c42 0x1e14172875106b6 0xa1e17081a517b2)) (q (w 0xa1c1adc2f70c41 0x6e42e182e2850f 0xeae31082f7094a 0x25fc14380a30f79) (w 0xc043768b7d058e 0x2b843a888b90416 0x234c12d89f50102 0xeac17b89df05c6))))) (q (q (q (q (w 0x238c5f8425b8c42 0xb1e1ad828783ea 0xbde015886f0afd 0x92163c2c716e9) (w 0x29d4012435b894a 0x1c3437989b48757 0xf8613088630a8a 0x9a205c15700d1)) (q (w 0x12d424589330022 0x9c2b18380804f 0x15ec3bf80c5053e 0x12645a787550af2) (w 0x554183815102ae 0x9e5f6806902a6 0x554062c0330aa5 0x15e43d24027804e))) (q (q (w 0x15e43f6429f8f5a 0xa7e14f833f1592 0x198a183c20d0d21 0x1a1a1c0c66702ba) (w 0xe061c0817302c2 0x1d9220ec77d0f01 0x1f9a21ec7690c9a 0x155c5e2444385fe)) (q (w 0x8cc574444593c6 0x122e45e802488db 0x921f8c3f10049 0x95c012425384a6) (w 0x96612c802484af 0x9224cc5450049 0x151c01244a58a86 0x12c62608024894f)))) (q (q (q (w 0x92260c5390ab5 0x14e40e144c790de 0x135629f80248387 0x92132c53904c9) (w 0xfac01243e787ce 0xfbe1f7802487d7 0x921fbc3f70049 0x97401243f587ea)) (q (w 0x986130802484bb 0x9212fc25f0049 0x247401244e990ba 0x131629c84c489f7) (w 0x9227fc9510049 0x250c012452d91b2 0x14fe4f180248a7b 0x922a0c9dd0049))) (q (q (w 0x27c40124543904a 0x151e37e80248a8b 0x922a4c70d0049 0x2014012455793ca) (w 0x6e00d80248ab3 0x92200c4010049 0x16ec0124407880e 0x158650780248ab7)) (q (w 0x26822b1c94f0049 0x1cac01245698a72 0x15ce4da80248ae3 0x922c8ca550049) (w 0x2a7c012459595de 0x166e57d80248b33 0x922a6c5390a99 0x68401245ab90b2))))))))) (q (q (q (q (q (q (q (q (w 0x16ce5a080248343 0x922daca070049 0x253401245b79372 0x171e50b80248b77) (w 0x922e8cb270049 0x2cd401245e19402 0x17ee5ab80248bdf 0x92301ca290049)) (q (w 0x21c401245db8bb6 0xf3e1e780248c1f 0x92310cb6f0049 0x14e45cc4625978a) (w 0x18c653780248c57 0x92319c9ed0049 0x1ed40124635975e 0x198e43180248c83))) (q (q (w 0x92009c0130049 0x212c01246058c0a 0x19de54480248ccf 0x9224ec49d0049) (w 0x251c012467b9446 0x1a1629c8c208d03 0x9227ac53909e9 0x14e460145558aaa)) (q (w 0x1a2e46280248d0f 0x92136c26d0049 0x27f4012469594c6 0x73e0e780248d33) (w 0x26a20efc1df0049 0x14e433f469b8a72 0x15fe29c857e8cff 0x9222ec45d0049)))) (q (q (q (w 0x14e4468406780ce 0x28605080248d43 0x92351c79b0049 0xba401246a5905e) (w 0x6be0d7802485d3 0x9218bc3170049 0xb0c012435d86ba 0x7f60fe80248587)) (q (w 0x30e20cac1950049 0xfb401246ad8a72 0x1126224802487db 0x170a357cacd0049) (w 0x14e41ef45c38a72 0x14e636e802487bf 0x92186c30d0049 0x9c01243e187c2))) (q (q (w 0x962228024804f 0x28fc0d6823d16a5 0xb0a222c1f50206 0x291c3f38a4f098a) (w 0x1afe0fa844511a6 0xb22b9c5731489 0x6b40838913134e 0xfc41be402d8206)) (q (w 0x7d434d82c28d83 0x12cc1f4849e8d87 0xfa6478811d1256 0x1c92259ca790de9) (w 0xb425982f714e2 0x19fc04083e88967 0xbdc16187371206 0xfa601680b3142a))))) (q (q (q (q (w 0x1b0c3e4857f0d81 0x12cc13e83e91226 0x434096402d805a 0xeec4c5410d907a) (w 0xfa62d0873a825b 0x1cba259c5a70e75 0xfa20c6c18d030e 0x57c4c843e982ca)) (q (w 0x1d140b189908d83 0x1b1632e81468d87 0x1b4a0c1c1830e31 0x169c392874502b2) (w 0x103c1b446c98d62 0x55c4c8440f8672 0x1ac635886c90e76 0x4864ba81210975))) (q (q (w 0x19744ae89b30e75 0x1cea364c15101ae 0x44c55d86c512ba 0x8409086c90112) (w 0x5443a3805b00c2 0x21437a405b8d62 0x2bc2090c6b10227 0x1cec3a18325022e)) (q (w 0xcec4ae857b0806 0x38406b83610cba 0x1d4c0a887470242 0x15602a86b1072a) (w 0x1544ba8b8107a5 0x1ac40a88747072a 0xf4c25c8b8080ab 0xd861818aba822f)))) (q (q (q (w 0x1cec1cac65d12b9 0x35c405805706c2 0x1ac40a8874701c2 0x257439089a480af) (w 0x15c0448abb0e76 0x16c02a8059022e 0x15e35881510e8e 0x1bd202cc57b0e85)) (q (w 0x119c06b805b80ee 0x5443a380550242 0x12544ba40558d62 0x18c1b08a58822f) (w 0x1cb2090c6b102a2 0x1cec09080491782 0x1bd403b811712ba 0x15435887470cba))) (q (q (w 0x15c0a880d701c2 0x4c2024c6b10226 0xafc55d89c51722 0x1ac40a887470576) (w 0x84202ac0d3019a 0x51c52c804b04ea 0x34c0668c0f01ee 0x15e03e84a68097)) (q (w 0x1c6c30480e180fe 0x12c4ae859f092a 0x34c35881510e8e 0x34e19c873b0092) (w 0x3de0f2827511c9 0x1bd2069c0d30de9 0x34c4ba895d0096 0x12435881510e8e)))))) (q (q (q (q (q (w 0x60c4ae404b8e76 0x1cec025802112ea 0x12406686b10e8e 0x27bc00f80548097) (w 0x12e02486b10096 0x197402ac11301b1 0x336358804b02a2 0x162069c3d30975)) (q (w 0x1d4c1e984bb091a 0x45e0a887470d62 0x1d4c3a3835700b1 0x45c37a83350d62) (w 0x27bc39d80cd12ba 0x12c02486b1003e 0x124c02d812880b3 0x1641ca86b102a2))) (q (q (w 0x49a066c0490192 0x54415f89c500b6 0x18a08bc0c90d62 0xf4c52c88eb01ee) (w 0x1bd44ae80770b3e 0x1ac40a887470cba 0x45c39d80cd0192 0x12c02a804900b2)) (q (w 0x49a024c6b102a2 0x12e35881510226 0x12c4e2866b0e75 0x2572025c7450d62) (w 0x157202ac73b0de2 0xaec2c084a7081a 0x271419281310e86 0x21403f80ff00fa)))) (q (q (q (w 0x1c844ae86f50e76 0x3c35881510096 0x12e0248047009a 0x12e02585a100a9) (w 0x4c437980e10de9 0x34438d818f089e 0x12c2cf88cd0976 0x1d1c027804d008e)) (q (w 0x12400886b102a2 0x12e13a82c4808f 0x17c25c805b01b5 0x1fc37a404f82a2) (w 0x1c6c13d8271094e 0x12c027820b11ca 0x167c023800f022a 0x13e35885a70092))) (q (q (w 0x233404580d101a5 0x14c13740558022 0x14e00888cd0042 0x14c098804f0251) (w 0x5443a388cd00aa 0x13e02480110d62 0x1cec4ae87210295 0x3c3588151138a)) (q (w 0x15602780470092 0x1ac40a887210d89 0x26cc1924059808e 0x1644ae873b0196) (w 0x12402a8151009e 0x2d4403e866080b7 0xcec2068547094e 0x27bc120805f0722))))) (q (q (q (q (w 0x17e35881510e8e 0x17c0cd840f08b1 0x1ac4093874707f2 0xe2c1d6405f82a2) (w 0x4c0fe833b0796 0x11c007871b00be 0x1543a286d307d2 0x13c02c895d0e76)) (q (w 0x443a386b10866 0xda2023c05b0092 0x11c010801f13de 0x1cec35881510e8e) (w 0x16c027805912ba 0x33c55d8324808f 0x16e35881510112 0x7c02889ef0649))) (q (q (w 0x1cec02d80470262 0x13c02a805912ba 0x11e35881510092 0x11c33685a70d85) (w 0x12439280ee8093 0x5742594047808e 0x11c34687250da6 0x12436087448093)) (q (w 0xe8a023c0470d1a 0x19b4122838f133e 0x1cfc39286d3008e 0x12644585bd091a) (w 0x1d0a027c48d1091 0x1462bd865315fe 0x17c43f885930629 0x1d0c57f804906da)))) (q (q (q (w 0x11439680471032 0xefc369802f073e 0x1c942d3873b045a 0x13c2d1874d0ea6) (w 0x1562588b528093 0x12439f80510ea5 0x21d2024c72d009e 0x15c4397869f113e)) (q (w 0xcec25d842708aa 0xfac39f82a307a6 0xddc32983dd07e2 0x1c4c3a18aff1532) (w 0x19b40cb804f0af6 0x167c3a9874d0092 0x1c6c39685a70b46 0x5e433c40498e8e))) (q (q (w 0x2df2027caa310c2 0x12028c1b703de 0x1f0202cc70702c6 0x5dc114405b8b02) (w 0x17c559877880bf 0x5643e0405f860e 0xffc442408b8d7a 0x1ae44e83bb00d6)) (q (w 0x85c33180790bc1 0x2ac456e40c98ac2 0x33614487068197 0x12b2067c145034d) (w 0x1f7c3418ac302de 0x34e41586fa81a3 0x2d72070c1ad14b5 0x87436d40ef86fe))))))) (q (q (q (q (q (q (w 0xc4a07bc10313be 0x40c46941138542 0xac459d8a130fce 0xf42bf81f5120a) (w 0x52c222857e822b 0x3dc05e41178646 0x486037822314ae 0x484067c185019d)) (q (w 0x12a455641218446 0x62433a847f0f8a 0xbf417c89d502a2 0xec4090814b048e) (w 0x33c43b80bd0206 0xa8c1118a57039a 0x1694482811500de 0x70c07740cf822e))) (q (q (w 0x3be2d08a4f039a 0x3bc52487e7137d 0x3be17c85a5022a 0x17543f38b5305b1) (w 0x169417c80ef046a 0x45e35f81c281df 0x48603786850649 0x296c10e821b14f6)) (q (w 0x45406780ef022e 0x3be0e18a5a819f 0x13042ba411783ea 0x25241a585a9066a) (w 0x5240f481dd0302 0x104c4fa87e710d6 0x40c549873711a6 0x2a0c52d81c3035a)))) (q (q (q (w 0x45c067821f022a 0x2b942bf4117822a 0x101420941458436 0x2a0c0a28c410afe) (w 0x45c0e6821d0436 0xde0678115006e 0x15fc33f81070825 0x5160818a12822f)) (q (w 0x1a7208bc2ff022d 0x15345708add05b6 0xac42bf414794a6 0xc2c4cd817b028e) (w 0x5140a58151022e 0x3dc0d3411785ca 0xdc08b857f10aa 0x51446940cf819e))) (q (q (w 0x7d442a82b115ea 0xdc08a8a830afe 0x41437c40378012 0x219c177878681ef) (w 0x15e407387e0822b 0x5160168008822f 0x2a620a3c4970225 0x45c00c416f891a)) (q (w 0x6ec26984cf0e02 0x62a00cc1bf0382 0x2b4c38341178122 0x6060b2878082f3) (w 0x1d520c1c97b1005 0x2fa08ac11510ce 0x1c1205fc1a500f6 0x4a20c5c07b178e))))) (q (q (q (q (w 0x1642fc41298322 0x6a40d6851280b3 0x1ec0c58379031f 0x2fc2bf83f08317) (w 0x2fe0c587c90316 0x126a0c5c6231875 0x1ec50941918b46 0x2fe00480bf007a)) (q (w 0xa3a0cbc9130011 0x11a4534419b852e 0x4be09787f68377 0x209a0dfc0190675) (w 0x6443941c18032 0x7a600c893083bb 0xa0f7c0190a7d 0x6440540038032))) (q (q (w 0x86e00c84328423 0x27fa114c0191461 0x641e9422d8032 0x91e00c888e848b) (w 0x2922137c0190785 0x6457942718032 0xa3e00c8b008513 0x2c0a162c01915d5)) (q (w 0x642f042db8032 0xc8e00c8b6285df 0x127219dc0191635 0x6412143578032) (w 0xd8600c89328487 0xf521bfc0191199 0x645c843918032 0xe8e00c8adc872b)))) (q (q (q (w 0x15521d6c019158d 0x6460543b18032 0xf2e00c8c408787 0xda2101c0190405) (w 0x6457a43698032 0x94600c825087a7 0x21aa1eac0190b09 0x6456043e98032)) (q (w 0xd7600c835c87f3 0x13921acc01906b1 0x6418643ff8032 0x9600c8024861b) (w 0x1f5a029c01900a5 0x641e344038032 0x32600c80c8878f 0x32a202c0191241))) (q (q (w 0x2642b740198032 0x1e2c0518be08197 0x10ce2ce8796881f 0xc4a222c5790f31) (w 0x1e3c0b289b1059a 0xb363b886490b46 0x179c16682a10865 0x3d430f85f30b7e)) (q (w 0x16243c642cd8146 0x7041e48b8b089f 0xf2c57243c98b82 0x86c07f812a88ab) (w 0x2a3c2ef827288b3 0xfc425886250d16 0x119c2bd878c88cf 0x11143c987990aee)))))) (q (q (q (q (q (w 0x5942d2877088cf 0x1dc43e1843288d3 0x24143ab85a50f32 0xbc2f98673047e) (w 0x3d408f861f0052 0x11a4233878b0146 0xcac19385a30f1e 0x1e2a017c4450f26)) (q (w 0x3d63b885c1059a 0x18ac258830f06b9 0x1e4c166c2cb01ea 0x11a60178789088a) (w 0x1d5c0fa87e308a9 0x1156222879308d2 0xa408f84670f15 0x1e4c1958327120a))) (q (q (w 0xf243c54467888a 0x2ce421386931136 0x1d5c07480f505d6 0x115435b815708ce) (w 0xbc3c483270ee2 0x15dc24540f58b4a 0x1e4c0fa85330f32 0x1d5a175c0f5088a)) (q (w 0x3d411e82eb059a 0x11143c9802f0f12 0x6fc206830c805f 0x12c42a086130b36) (w 0xbe017871e81eb 0x152c34a86bb0931 0x19445bc856509da 0x105430f889d0bce)))) (q (q (q (w 0x1e5c3c782a1085e 0x16942ce85a30ee2 0x1e4c258832b064e 0x1c7a166c78b088a) (w 0xbc36c82cd005a 0x12c4064844e805f 0x1d5c13e84450f26 0x1e62017c2cd005e)) (q (w 0xbe01782cd8aee 0x17a2175c57d0ead 0x15ec3c685bb0152 0x1e5c213843b0d26) (w 0x1e642d1878f0b3a 0x90c1de8672861b 0xb8c469853703e2 0x14b428585070f12))) (q (q (w 0x171c27d8c370ba2 0x40423b821b091e 0xfc419483271532 0x1adc2bd878d05d6) (w 0x167418687990e52 0x168c3c785a50ee2 0x85c26380c883e3 0x130c2bd878d0487)) (q (w 0x1c7a0f8c79903e2 0x7143ab831108a6 0xc9c26f857d0b1e 0x15942bc8793065a) (w 0x22742f986390ca2 0x10bc20a861f0c36 0xa842bb81f10f16 0x1dc43cb878f0f32))))) (q (q (q (q (w 0xc9c2d2859d0b46 0xbc3c8827d0656 0x1d5c40b878c805f 0xa4071885507f2) (w 0xcac193811f026e 0x15f43cc411f8146 0x24444641f18eae 0x43cb41dd83ba)) (q (w 0xc36276893a85d7 0x1b640b2859f0f1d 0xc9c1e043c98ee2 0x1dc55443c18656) (w 0x1c7c0f882c30bd2 0x130c35185e8881b 0x103620681f983f2 0x1fc25389770ad5))) (q (q (w 0x7d416185e9098e 0x20fc17544158e3e 0xc9c03e84a70a96 0xbc3ca8791065a) (w 0x10340fc8415084e 0x1e341fa8c3707ea 0x7e420a87570b12 0x1e620fcc5e9081a)) (q (w 0x1e4a206c78d0af6 0xf41fc8415888a 0x7c201ec40d0e3e 0xf6206803d020e) (w 0x47c222c5790f25 0x1c7c2d083c90f32 0x137c3cb81c50db2 0x186c2df86390c9a)))) (q (q (q (w 0xf436c840f0c3e 0xcb419381f90f16 0xf601787950f22 0x15fc33f83791501) (w 0x1d5a0fcc71f023f 0xf426281f90b06 0x2f8408b86d8807b 0x1aaa08bc71f081e)) (q (w 0xfc40b785f3004e 0xa84326878d0c7a 0x1e643b887970af6 0xcb419385a70b3e) (w 0x1c7c016802f0f2a 0x15fa0fcc791082a 0xbc0fc84c516a6 0x9fc35541f98e3e))) (q (q (w 0xa43b883c906a2 0x1b6438f88550b42 0xca440486110be6 0x714193802f0f2a) (w 0x193426f8797082a 0x1e3c404860b0c6e 0xca4193802d03f2 0x1e543c8871f065a)) (q (w 0x7c401e8789005e 0xefc08b867283f3 0x187440483a10f1e 0x1e5419483271116) (w 0x7e401e8789005e 0x17a408182c2822f 0x182c30c840f0db2 0xca442a8029074e)))))))) (q (q (q (q (q (q (w 0x7c401e87890e3e 0x18ec26f81c503f2 0x1e44193832d022e 0x1e642bc85770f26) (w 0x6bc1fb8c36807b 0xbc02a81f0822f 0xf416684150e3e 0x2fc4fa868a805f)) (q (w 0x154064403d9172 0x12c422241f18962 0x168c2cf879916b6 0x7e6017873d0e3e) (w 0xb9411380270629 0x16ac51f83c31476 0x7d412e86a50bde 0x18f42f9857d0eae))) (q (q (w 0x167c3cb87990c9a 0xc9c2d18795082a 0x1cf40378771065a 0x7e60fc8791005e) (w 0x1c7a13fc25d0055 0x24450441f983f2 0x10bc5f086930f2e 0x182c54b86190862)) (q (w 0xca419388090776 0x1e2c017873d0656 0xbc39e825d039e 0xbaa161c1f90f1e) (w 0xc9c1dd8a97085e 0x1e22175c32b0652 0x1cf416182eb034a 0x1e2c0fc878f005e)))) (q (q (q (w 0x18cc2f442c38f2a 0xbae017873d0962 0xbc39e88350bd1 0x1052193c39f0586) (w 0x772175c32705d6 0x12aa0eec4770766 0x10042e484270c46 0x147c01485e90272)) (q (w 0x118436c816503ba 0x211c61b847701c6 0xbc39e806f0ee2 0xb0c1f881f90f1e) (w 0x17a2193c2eb0f12 0xbac3c483270142 0xb0e017873d0586 0x28405a83171069))) (q (q (w 0x20d2050c02f0e7a 0x18cc05084b1034a 0x286017873d0bd2 0x1bc2ce867b0cb1) (w 0x2d6161802f0e7a 0x1adc34980ab03b1 0x1bc3b8817102ee 0xf320b8c02f0e7a)) (q (w 0x10cc0ecc3c11152 0x1e3c05a847702e2 0x2843c582c303f2 0x5c62ce82c2816b) (w 0x1f9a161c51d1051 0xb0e16185130e12 0x1bc3b8846b0f31 0x764217802f0e7a))))) (q (q (q (q (w 0x75439e41d98782 0x76414b83d9005e 0x1b64050878b02ca 0x1dc40fc878f016a) (w 0x1c7c017873d00de 0xbc0b88796805f 0x28611c8222805f 0x103205aca930b29)) (q (w 0x12c45ad402f805e 0x7660be88a482e3 0x224a017c2cd005d 0x29fa0fcc5c10422) (w 0xcdc294428d851a 0xb36258813d0b46 0x18fc287821d075d 0xcd42b1801b06f6))) (q (q (w 0x167c28186cf0666 0x4f42a181e30b46 0x74e16684b103a6 0x7dc12f81bd0b31) (w 0x17d429483ed034e 0x4f40e981d10962 0x69a0f1c59f0b46 0x6a166c54904be)) (q (w 0xd7427b85c10c7e 0x122c307838d06f6 0x74c166859f03c6 0x4f6258813d0a86) (w 0x183c0df834506f5 0x74e09e84b1071a 0x148c0db81a715a1 0xfbc2d181e38962)))) (q (q (q (w 0x12c40e9838d0916 0x26342a242cd8b3e 0x152451a827309f2 0xb3425884a503a6) (w 0xe3424581e30b3e 0x2a920f1c59f0962 0x148c1078221036e 0x97c1bd83a90b46)) (q (w 0xe34307848b03c6 0x74c2a48335027a 0x6fa0e9c59f0962 0x6d20f1c34506ea) (w 0xe741a5859907ea 0x2664199859f03de 0x155c09e84b103c6 0xcec00c898c83c7))) (q (q (w 0x97c12c8aa703ee 0xea426381910b3e 0xce42a489990b46 0x12c42ab81e3066a) (w 0x158a00cc1d3027a 0x142419c81e38b46 0x6a20fbc1d30032 0x167c0f7834b07ea)) (q (w 0x83e0fb81d3027a 0x64284833303c5 0x87400441e383a6 0x78c10783d5043b) (w 0x7dc0e980190a12 0x6e427e855c8443 0x9641d88ad084b3 0xd24110801b09ce)))))) (q (q (q (q (q (w 0x78c0df820f061e 0x74c00c820903ee 0x4e200cc4b1027a 0x28200dc03101e2) (w 0x110c1ab4031839a 0xb2c5e3875c8143 0x2440ff40f181fa 0x69c458815d0336)) (q (w 0x19042ed8beb0d12 0x38c5a885f90df6 0x1bc07c810101fa 0x4f62d582e504ba) (w 0x89c40e82970d71 0x7d442a821f0052 0x1020cdc1d1014e 0xa3442a81a50266))) (q (q (w 0xf7a0d3c67f0afe 0x7d410f81a7047e 0x18ac33f857f051a 0x66c31541a7898a) (w 0x66e004857f034e 0x69e2bf81f50d35 0x1b3437781570335 0x19fc07180f1020e)) (q (w 0x15dc03787870c56 0x2453888808337 0x15dc315857f0336 0x23c41f982da8337) (w 0x18ac39b81a700f2 0x15fc33f83770336 0x424440419b8012 0x66c2bb867f0c56)))) (q (q (q (w 0x66c48382768337 0x1e1a0cdc67f0c56 0x74e0ae81a78b4e 0x235a0f1c0b31101) (w 0x234c1d141f78052 0x8260fa82b114d6 0x2b2a107c37909f5 0x6dc3a5422182fa)) (q (w 0x19c40ad86d6847f 0x17fa0adc3810d22 0x96617287df0c0a 0x15ec1ed86a70fbd) (w 0x11ec23c855084e7 0x11fc0684277805e 0x1f7a068c6cd0942 0x5ac0b481a7834e))) (q (q (w 0x78c0a442b18d9a 0x3e6448815101f2 0x1bbc0af815d034d 0x3e615880f9034f) (w 0x169411383110f0d 0xb743fe821f05ca 0x92c0048ad503ea 0x32c1418567038a)) (q (w 0x22742f985e70ca2 0x10d42cb80990c3e 0x1f2407c87bf1592 0x32e40182a51122) (w 0x3ec23883631101 0x1b343ef86ef091a 0x5440b4817702ba 0xe9c45185968563))))) (q (q (q (w 0x11d4345836d1592 0x27d41fe807b0f5a 0x1fdc0a48803017a 0x3ec01480010c56) (w 0x30413e8bcf1686 0x57c3b940bd8f7e 0x1e1c0a880bd0dde 0x5ac3b940bd8562)) (q (w 0xac43c380bd0d9a 0x1b3407d8958817b 0xfc42d3878702d2 0x5fc44042b1834e) (w 0x5ac0bb86cd0f0e 0x66c0d382b10fbe 0x13c406540bd817a 0x5cc3668b9b0b3e))) (q (w 0x642d3878702d2 0x2f43e488910cfe 0x1b345a187868197 0x32c3ef816b02ee) (w 0x65c0bd1122 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039994),(1,98967590600851),(2,9799073808),(3,8855274878243026100282),(4,174),(5,589388002770738417019819339684221330645021),(6,846849518089030855946956030024),(9,995415378846400626),(11,62871485144761566481203340),(12,1058472921126355058),(13,10551947481160811274251),(18,9150643533480057020530),(19,864778000343646241),(21,1917106),(22,118210050777247),(23,67),(24,1085494515534733454),(25,102814941585438),(26,12483428368),(27,8523359635189951357043),(30,71032915230462858631528562),(35,12214255649),(36,123707273224246),(37,9150449855604658192552),(39,8265123235306245586977),(40,8486344547104082747565),(41,68007981018575742002372745),(42,8855495628299160641650),(43,1098993768202395762),(44,1008893187748659233),(45,123159932985440),(47,1008911880117485601),(51,990912329042026610),(52,1277980),(53,4605263154588083785193258374979610622590205986),(54,12483526684),(55,1581239),(65,35893050571880007484490012111953641619),(67,1080993118353334442),(69,8265123215508592926751),(73,8670920076980946944147),(75,55497419007054343473973257905663180870),(77,117570471175457090184601610),(78,8296213655892576140887563882840074),(79,56826413324833400894414988),(80,562081301574764766021884788850),(83,15503646784),(88,1013428126544494616),(90,614074783593735162487037575282),(91,1008911880251703329),(92,8265127751547974066200),(93,15705260215),(94,986356491806318617),(95,14161666199),(97,131953946189936),(98,10604388382),(99,547232368480420023590592848008),(100,8338914727845095194738),(101,716140514164088857),(102,67706930236360894014677025),(103,614088082847680094081622728819),(104,106393515834330799548629089),(105,864776900160790561),(110,87971601793169),(111,1523813),(112,1040449175492542610),(115,129758144512187),(117,123709487775768),(118,129205234262170),(119,8634116675671562698867),(120,12550643867),(121,15704719384),(122,8892389116448727556210),(123,986390583647100986),(124,981902924588523545),(134,544759510679549847462653173900),(136,69823841746828046554751146),(137,11806461178467179749408),(138,105565599793213),(139,8671010166567827824754),(140,34155069282441684479819793),(141,12483493912),(143,1017927327789998195),(144,58337607614447471222325363),(145,8486470663288825045145),(148,66498041229166870657138828),(150,34155733468823776722993184),(151,1917109),(158,6899906535768206827634),(161,85222285762590),(162,14429937823),(163,299610809352780439751368302624),(169,864778000343957537),(170,864778000343892001),(173,864778000075456545),(183,1013430326775996573),(184,74962256311735307723989106),(188,1008911880251654177),(192,8855301908088200896543),(193,1117015867252506713),(197,15200626076827051622417),(198,9150598470542459920441),(199,15772237970),(200,15772426386),(202,8523220017003292156018),(203,13892837522),(204,4564002723181297032928555589623839),(205,1761395),(206,102266997989527),(207,8670987648569691291822),(208,842274297670320242),(209,130869429999517199419834399),(210,1695927),(211,86869740363801),(212,1400978),(213,1466514),(214,1859730),(215,1058472916428152946),(216,1384594),(217,1417362),(218,1482898),(221,995413179554685074),(223,14228750536),(224,119311441690777),(225,15705333875),(231,102816619053134),(233,1013378088094130201),(234,126456119107681),(235,1035919732711039073),(236,788217356501598353),(237,1040445877025063113),(238,547234484875516184432147161114),(239,842273745968218226),(241,118208171532412),(244,123709622509772),(246,117269494288334069109948482),(247,9150643533480191475826),(248,594282251772267059997515833458),(251,1196047),(252,1040453024387555530),(253,8633913992795529773222),(254,968391028141899890),(255,19647258430245742634549270),(257,98967926169768),(259,1008911879848984609),(260,1058448728514576526),(262,1008889883777048600),(263,8670956121173276180594),(264,14832836817),(265,130307833036989),(266,15906078861),(267,1017933926738837618),(269,121510733349021),(270,11476983951),(272,968374535870193809),(276,98968060395688),(277,255044967754003262176997064721),(278,8523382168583801094294),(287,8671005642625155195053),(289,1017933926738870386),(290,123709286916241),(291,1013431426891784399),(294,309519768837001462063827255318),(295,26296202859679909463449626),(296,72844680538322124993282214),(297,100617462112370),(299,102816485367922),(300,8265006138962322653245),(301,9150517408498885935224),(302,102816619585650),(303,100617327632498),(304,102816350888050),(305,8486434619096563007647),(306,819754100241612915),(307,12953460905),(309,132501822709905),(310,56524071293057989585592434),(311,121510599155912),(312,810744701695393960),(313,8265123213309637222431),(315,2515308503280075556285756197109812),(316,100949475365900790123454481),(319,128655411306610),(320,36572404390318332344320032),(323,9150643509288452178040),(324,842273747646120104),(325,9150449853955188408377),(326,8670956105778502951079),(327,6899906535768945041562),(330,8597025012095827361942),(333,123617129618052973334986786),(335,1053968770467029063),(337,1753174),(340,1117019166056308833),(343,127005942538418),(345,8080525187430506422427),(350,10671497359),(353,72846451511323793389117610),(354,7121294495597609738408),(355,136351992635512),(356,869298093518168209),(364,1053941280395296893),(365,995413729243398294),(371,13892722831),(372,869297544567799922),(375,986406526230118514),(376,299616551934913580619228512281),(379,1917115),(387,1008911879848075288),(390,1693488165703065656),(398,127008224460978),(400,8265006138415116664865),(401,65893098771575330949005467),(407,1271282688770091462077457424766480533688680471),(408,36574286124867380446691360),(413,98967590625448),(416,10551929453568162258958),(419,8265010643666361106462),(422,8486475169637500330190),(423,70730646931632093518160014),(427,6936818041063652671602),(428,869298643206906003),(429,842266599142613106),(430,1058472920589369458),(432,123709890977992),(434,113643491678320666228826199),(435,132502292406414),(436,66800678634040638034854036),(437,13825949774),(439,1053962167894270027),(440,119861063303371),(441,9150449851754554531870),(446,1053962723422486682),(447,123709890822301),(449,13245271208861257801798),(452,1053962173465280654),(454,129207784546474),(455,10551893412126692425745),(456,132505379938449),(458,4482848325663525781442146834940040),(461,118208171532312),(465,810744151738220686),(466,1121524412870746278),(469,8486470661086043594866),(470,65893357062023359596052636),(474,12986944727088460570656),(475,711654512695975969),(476,12987052816778052313120),(481,8080516178031825715357),(483,7933054828629254725777),(485,6973711529761297465501),(486,12987052816778924843040),(487,828762947018973298),(489,98967590600871),(491,1085466478122352670),(492,127005942538415),(493,14630977560),(496,1117016964952383602),(497,846853145309220564801958363154),(499,118211795902578),(500,1085466478256726191),(501,120410819158130),(502,8338910223695779127410),(504,120410953375858),(506,118211661160562),(507,120410684416114),(508,1058466322848104590),(509,103367622153040725921095702),(510,1058466322848080019),(511,8671005648673207345294),(513,64987289796530653948436616),(514,1013431426891849943),(515,986399381619105906),(517,85766269313055),(520,102815948292238),(521,71031476294353117611524250),(526,886437612163876186140134916160),(533,122408203798455938494070850),(540,12885844032),(542,886437612163849164542370693178),(543,1080969475833340048),(544,1085494518957351078),(548,1117016967099867250),(552,8265006121922577219617),(555,34155991687204313848086545),(556,66196068168295132548989075),(557,15938383244286520385567),(558,8523287577596651708530),(562,37783396393906147640672288),(566,1085496714558021798),(567,542281209391555010140188172302),(575,119857237205085),(576,123159933321309),(577,1058459725644046478),(578,35893435950044598006276804925927374995),(579,15033909344),(586,8301958157414907936913),(588,134155586650226),(589,16108052626),(593,851282596369686674),(595,134154512908402),(600,129208120270962),(607,118211795427475),(609,15705358563),(610,15436898419),(611,12550824050),(612,968380033428308121),(616,869290946021449873),(618,134705409581170),(622,36573843430029008950460454),(628,846779544954364018),(629,1040455772025577647),(633,34156139369260888915304480),(634,6936818044912748806259),(639,1017933926604423282),(640,106390084357094681826557981),(648,986394433817034909),(650,43221496398194943306489878),(651,1080993118353596618),(652,12987052816778589241376),(653,1085496716705767594),(655,1058466322915647630),(656,37222278495847171376844260680000602142),(657,131957301805228),(658,710640149700285549333606301718),(659,710614156725252678529719926816),(661,986406526565720217),(664,8670983144970063831185),(666,542281211494560396289652293646),(668,8671010163818981802098),(670,842273746773524594),(681,12483543070),(684,986407080079966322),(685,990912325082046578),(686,136355885252788),(687,8670987630975357657242),(692,134705007009907),(694,1117024664487215287),(697,103366643630194),(703,1917043),(707,13023694082454073901085),(710,711647914283884559),(712,1117016964818419826),(714,9150602976892477169778),(715,12618117929805699014681),(716,1117016964482875506),(725,846779546565165170),(726,1008926723725811808),(727,8523238035801190350995),(728,2312442300355490579888528234397714),(729,1098993770350174322),(730,8338874179505261527154),(731,8670816494190054449266),(732,3449143),(733,986407080079573106),(734,3514655),(735,3547423),(737,932344090925940851),(738,3288653839),(740,3383583),(743,9150593972441799458873),(745,3187015),(747,1040449725315375251),(748,720663362091032723),(749,8338910223695174844530),(750,6973711533059362496566),(751,1085494518957334697),(753,24181431293125797785845777),(754,16926990787607296603275286),(755,3547447),(761,3547457),(763,36574286156395326617550880),(764,10604396574),(765,1017933924859535474),(766,16107323504),(768,10470178844),(769,134150553231474),(772,136355885252793),(774,1008911880117420065),(775,1058472919582457970),(779,29319698112917294823981078),(780,3449175),(784,968374537346556018),(786,1099007517198532722),(789,1523827),(790,100949475365906288218857546),(792,74961555222844126186856562),(793,1017933924591100018),(794,16644194418),(795,3449191),(803,8043600154838469697559),(805,14161338519),(806,13208413754460270772294),(807,222109000089699),(810,539799891397208676114737872910),(811,544751652587908354480348020884),(812,1116998272986374290),(813,9150548933144977547322),(815,14315123807345938333762),(818,968374537145376934),(819,990912328974811250),(820,1917074),(827,846779546565058674),(829,990912325216264306),(830,9150422813657874776121),(831,1785971),(832,842273747041992818),(835,571992983282041853086264336499),(836,10201743384),(837,1058472920119394418),(842,1058473471284396146),(843,1540347076876484630),(844,846779546565034098),(845,6899902032168378056819),(848,102266796138550),(849,1017931725836279922),(850,8670811988390866919538),(853,96722736381154319414001696),(854,950359589014364275),(855,824250001945419890),(867,129205167079578),(880,1040455770481967273),(882,8486367051903113371681),(883,4422040710329475402731867395538966),(889,136355885252797),(892,12483444794),(893,12886097984),(895,842273747041968252),(896,98967590600828),(897,539769061058762446553242501160),(898,14630928474),(899,15033581664),(900,1085468127255675049),(901,102815948218510),(904,23879015370781403396653070),(905,15704965174),(907,842261101920067731),(909,12214755382),(913,15237276345301798739990),(914,12215115830),(915,1013428126947156118),(916,4612122915974116999197),(918,12483739702),(919,1116998272919207993),(920,1080987069696835665),(922,15053020595190619529226),(923,1058448728716075162),(941,8265105217604838694970),(947,15704998013),(977,9150593972440189042721),(983,8043744286519219970071),(984,72543814313632103021019278),(987,136355885293748),(988,136355549806775),(995,15436824678),(996,1917146),(997,16107913328),(998,64986551913254707258335368),(1001,1008905284121591904),(1009,1085494515534741673),(1011,124806650757288),(1017,10588822942266880737311),(1019,1917114),(1027,13577366650333038239821),(1031,11806479192865622130720),(1032,3383655),(1033,2629919),(1035,86441553801713007995387935),(1037,932357836364963985),(1038,19647110820264355939172366),(1039,3449209),(1040,36574286084320138514333728),(1041,299615645461932311582196629529),(1046,12986944725439260139551),(1048,2892063),(1050,8486488680436113793171),(1051,124806851977367),(1052,127243907148985244444270679),(1053,1035941176475836487),(1055,36574286196931022469922886),(1057,120407194820732),(1059,1058466873409683663),(1060,14631223350),(1062,64987511238522682488291475),(1065,1035945575932575886),(1067,1085481321395208337),(1074,108205613165563492789141574),(1076,990912328638914707),(1078,1008911880251637793),(1084,127558852821175),(1086,968361891486441614),(1087,103916131229862),(1088,1196156),(1089,3514721),(1092,3481935),(1093,3514703),(1096,1786042),(1098,3383607),(1099,299601136580988802734108131342),(1100,986393882181984320),(1101,26599578080272879938953242),(1102,3383639),(1104,2547999),(1109,15705047104),(1110,986391133402873998),(1111,7084391984306607366177),(1113,12886425664),(1119,986406526632845459),(1120,3383631),(1123,8670811983991746551950),(1124,4464548965583463874585),(1125,1085494517078286505),(1129,102816485294234),(1131,1196174),(1135,842274297670213779),(1136,3481969),(1138,819754099772031030),(1143,1544801199621603384),(1145,102816753819802),(1147,55616786528941771532173456),(1148,9150639008432972570679),(1151,8265069192108837552161),(1152,990912328639144095),(1154,1058448728581857422),(1157,19647258430258388293386262),(1158,990912328639144083),(1159,103915594293390),(1160,96218677321870),(1163,1035946125889749142),(1164,972895730905194646),(1165,1013428127551529110),(1167,1058469622188712090),(1169,1058469622188753101),(1171,936862535503962271),(1172,118211594494102),(1173,120410617782426),(1174,702645114417717281),(1182,986375739837407374),(1183,542278793642921171429886263318),(1193,1013412731167121555),(1194,1058466322915647686),(1195,8855495625552529318092),(1196,1013430326775750810),(1199,66796730598392923030765590),(1200,10551929440923711389721),(1203,127007620407462),(1204,26296202859679909463449614),(1207,120960977551507),(1209,29319698144468883111936022),(1212,13577312604388730871887),(1216,1013413832088191132),(1223,14955417426364607916704153666395979791),(1224,12214255646),(1225,1085494518957400233),(1227,842273746773524627),(1233,8670987648019868508330),(1235,8670987648019868377263),(1237,14631256210),(1240,10551929453568162258970),(1246,8486466157489234174016),(1248,945838393240854617),(1249,1121531011819782294),(1253,29319845722928921377816598),(1254,1058466873409683661),(1255,8634062628074900676755),(1257,1040428282691272873),(1263,103366643761299),(1264,824258249557745814),(1267,1040450275608436886),(1269,827043686533867342118183862342),(1274,1466519),(1275,127008761258150),(1276,299615645461932312131952443417),(1282,864795044317896860),(1284,1121496924475826326),(1285,129205166981262),(1292,1117024664487215250),(1298,14631305280),(1299,12349530278),(1303,15436562534),(1307,1932097572630626336),(1310,986376289995923603),(1312,842269899086864539),(1313,837768498281513018),(1315,106115422871725),(1317,846779546095444141),(1318,465521978694990563564387024926),(1320,810742502202261534),(1321,864790096045736000),(1324,56825306493165181198278796),(1325,1040455773099507878),(1330,1080977166776803345),(1331,101716571013289),(1334,1008893738108059706),(1342,103366643605651),(1344,1058470170803527855),(1347,1008893188419584033),(1351,1085496717980590253),(1352,12987016787981905813536),(1353,8375664084311025746090),(1354,65289410719586457463455889),(1357,1117024664621359272),(1360,14631026718),(1367,1058472916629209118),(1370,255044967790932805512935505942),(1371,1008921775722152029),(1380,1035941172315086919),(1386,1117019159747502185),(1388,12550774955),(1389,1121525514999529642),(1393,255044967790932804960025493521),(1394,1058449279075877039),(1395,981871590655615127),(1404,931005871798895159290219675704),(1406,123615100178952994481725446),(1416,1040437628540108969),(1417,8080516174183870578843),(1422,16644784248),(1425,7896044219949998620695),(1428,102816485187731),(1429,11437373169657520111647),(1430,1835104),(1431,11409866894),(1432,15705309280),(1433,15034171488),(1437,129207784317098),(1439,11409670193),(1441,106115422740637),(1442,118761685672083),(1444,12322888959833724805134),(1446,1058466873409659027),(1448,124807120396443),(1449,1080993118353318063),(1450,1058442131310518414),(1455,824254950418817166),(1459,10551893412126692392977),(1460,102266662387880),(1461,16107651184),(1462,12987070831177367224352),(1464,1008909131405549664),(1465,702640713217089569),(1466,16644915320),(1469,6973711525362110013470),(1470,8486322025807343861928),(1471,9150512907648506642489),(1473,810742502202245148),(1478,136355146842232),(1479,8265123235304366096417),(1481,128655344189494),(1482,15704768542),(1485,14630912016),(1486,1008893188419747873),(1491,9150422813660022513722),(1493,711654513232846881),(1496,963853891463290969),(1500,16643981371),(1501,16644522104),(1503,7121285482350571135129),(1508,129207784521874),(1509,7121285486749087408281),(1512,100616790859927),(1514,123160135155913),(1524,12550856883),(1526,1008911880251736097),(1527,16107069552),(1529,65289927079803932852248712),(1531,460569009612024922585177374778),(1532,136351925076083),(1533,9150593984536695742522),(1534,87421443293329),(1539,15200626076826045120544),(1540,12013887643),(1545,8671005645374336917646),(1547,12282306727),(1548,968379483672469568),(1549,11812552870),(1550,15772115115),(1551,13892837519),(1553,127005875323022),(1554,15503646887),(1555,11812552850),(1556,16174686353),(1559,12684992654),(1562,11806974655895244832800),(1565,12987016787981905428497),(1566,12987016787981637378080),(1570,12986944724889504055321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c37781d304e5 0x2f43e880f90f7e 0x248c0f440bd8182 0x1fda060c3f100ce) (w 0xc3424c40cb85ee 0x71401584b10d2a 0x207c14182850496 0x1f40d541738b72)) (q (w 0x1f63e4802b05de 0x5fe0df835d13cd 0xd740bf83e70841 0xbbc604821682ff) (w 0x224435181a883a7 0x12c40bf838d03a6 0x74e048869682ff 0x26c401480e30411))) (q (q (w 0x228409b42178682 0x7ac06d42738506 0x214223819317e6 0xc040f984f481b7) (w 0x7ae0848b6a8327 0x2dac142c4c70d8d 0x2fbc5b582f703d6 0x74435741eb8f96)) (q (w 0xb36059817e8563 0xbae08988130681 0x1c9a063c4b5018d 0x2fcc06d801506be) (w 0x121421040db8152 0x2db4134827685ef 0x207c31185650956 0x93c2e585c906a6)))) (q (q (q (w 0x28c4d8889b0c2e 0x9de40d800884d3 0x10aa186c3f51099 0xbc04e430f805e) (w 0xc46017865e813b 0x26a18bc02f15f9 0xbc4c7409b805e 0xca6017832e864f)) (q (w 0x7b2005c02f0015 0xbc03541ed805e 0x1ae09e8680805f 0x64a09ec1eb0bf9) (w 0x1bc32c4193837a 0xcae463820883d7 0x16a2016c02d019d 0x148437640cf8002))) (q (q (w 0x58c243432d86e6 0x2f22197c0350aa6 0xcde4b781ad169a 0x2a1a19cc3f108e1) (w 0x16ec440844701fe 0xd160d386a905de 0x4c409486f300ad 0xe2c13b4129810a)) (q (w 0x1e1c01081290026 0x2a1c0b181650d06 0x6fc223844d0fbe 0x5441fa89290842) (w 0x69c35481fd0dde 0x4a60cd83451102 0x6a213bc23b0011 0x19da1a2c06b11be))))) (q (q (q (q (w 0xaac15a8701040a 0x9c354806b068a 0x1bc3c3813302ba 0xa44828008840b) (w 0x40c44042ab8272 0x9fe13f876e856b 0x38c48780290ca9 0x2d4172820b0566)) (q (w 0x240fa82dd0e6e 0x1dbc12e806f0266 0x77a05ac27f052e 0x2d43778837056a) (w 0x1a0205ac76f0b2a 0xaac37741f5856a 0xc4c2f585c903ea 0x1a04172820b01c6))) (q (q (w 0x1bc3c381f30b6e 0xa4413686fe83e7 0xaa0fac00904ba 0xab415b870103e6) (w 0xb2c0fa8297016a 0x2f440ef40b584ba 0x814377825d05c6 0x81437782b5016a)) (q (w 0x2ec457140b5816a 0x1aa404c81f38f7e 0x1c5c44041f58f7e 0x60a102c7ef03ea) (w 0x230431184af0002 0x294440426d8942 0x9b45a48029029a 0x1efc26b83bd040a)))) (q (q (q (w 0x304c44840a583ea 0x2413e84d706de 0x53449e8880829b 0xef40fa833f0742) (w 0x74c480414d8f7e 0x12b40688477115a 0x230413686190c46 0x1141cf814d0c16)) (q (w 0x5ec3df833f077a 0x2ada068c1f5014a 0x188c25680cb0126 0x2d2444088c104da) (w 0x2406880290282 0xef425080a502f6 0x8aa049c1f50f7e 0x1efc04986ef0146))) (q (q (w 0x2d4c2ce81828127 0x13142bf8009105a 0x230413681df0c46 0x178c5a4809101c6) (w 0x1284377858d0456 0xcfc26b83bd008a 0x1d4c03787870f7e 0x237c0d540458126)) (q (w 0x1aa40c182b91412 0x23043118c45095e 0xdba052c4a10f7e 0xa41b688ad1502) (w 0x2945a483a10012 0x135c1de80b5098a 0x24c3a987bf067e 0x210c0a740a5808a)))))) (q (q (q (q (q (w 0x9b45a480291122 0x1efc1de8091014a 0x29400040d1808a 0x7cc57180ab0306) (w 0x24c3a9804501a2 0xa0a022c4a10f7e 0x24e15085650a76 0x20fc30483cf0cb5)) (q (w 0x3a4238876d0912 0x112425e83f701c6 0x12f443240a58a96 0xcda055c63304be) (w 0x12c42da40d186f2 0x5360c086e88283 0x5ee3aa81650da9 0x60637781650f0d))) (q (q (w 0x7b20e9c3bb08dd 0x220c00d83b90136 0x11f438a87e90b7a 0x2e9c178868e83bf) (w 0x174c18841ed8eda 0x7d621b831083e7 0x69a102c0a90e0d 0x131c288422b8aee)) (q (w 0x8ac5d585531542 0x6b4064422b82be 0x180445f806f1686 0x1af212fc151117e) (w 0x3e4448857b1686 0x66c115816b04be 0x5ae13b832481f3 0x128407c80b907b5)))) (q (q (q (w 0x3e611e80088173 0x2cb2115c2fd15c9 0x6c205cc0b90b4e 0x2e400782bf0f9a) (w 0xc0c1828b68847b 0x9c4004425f847a 0xc9415d823d04db 0x6cc05c815104be)) (q (w 0x11642258a9484e3 0x97c13880a9010a 0x108212fc1510172 0x29641ca807f01aa) (w 0x214001801f021a 0x6cc136401f8152 0x2e419282bb003e 0x7e12f823d02a2))) (q (q (w 0x1f9c2c185a10b31 0xc141ac84a31486 0x8f4037801f0606 0x8a40908590803f) (w 0x2206ac7e70676 0xaec06a82fd1496 0x7c5e585a105fa 0x9dc11e81510172)) (q (w 0x29440ac87d2803f 0x56459640d59706 0x43600f80690b4e 0x9040048a4d0aa5) (w 0x2e416480d5021a 0x154a086c5a7003e 0xc22090c10d05f6 0x7c2d38121068e))))) (q (q (q (q (w 0x5640344121821a 0xc240bf823e847b 0x1bc11d8b31040a 0x169c00f80b90012) (w 0x7c11e819b021a 0x424047423b8242 0x8140fe80d705de 0x23c2bd808a811f)) (q (w 0xafc0348159001e 0x2a1c06a81510172 0x169c00f823b05f6 0x3e0cd8121021a) (w 0x1b424381590aa5 0x5aa00fc5a7003e 0x3c15d801f05f2 0x6d2007c0b902a2))) (q (q (w 0x7e0dc88f70152 0x2e40a880890576 0x2262d3800f173a 0x54409580ff00b1) (w 0x2d340d4408b973a 0x88c10f81fb0082 0x23dc06b823503c2 0x2a402c408f82a2)) (q (w 0x3562d3800f0172 0x35418c82fd011d 0x2e7405c808b060a 0x2242045c5a7001e) (w 0x54447b8235177e 0x169c0078b9d0172 0x704210408f81aa 0x164001807f0046)))) (q (q (q (w 0xafc18c812b0262 0x2e40a880d5011e 0x2242d3800f173a 0x108a011c0090116) (w 0x112c06a80d906be 0x2e7405c81510436 0x22601185a7001e 0x5415f808f0011)) (q (w 0x169c00780b917aa 0x1ec200ac0890046 0x2904448403f807e 0x112c1378089007e) (w 0x3640e08399024e 0x35c18c8b9d0046 0x169c00780d5002a 0x4a201fc1510172))) (q (q (w 0x14dc01f80130aee 0x7041cb82110112 0x35400a802301b2 0x2a6a009c0b902a2) (w 0xb0415f80130b4a 0x54400a80d901ae 0x35c18f80b901aa 0x2e40a880d5002a)) (q (w 0x4c04280588027 0x169c00780b9173a 0x4e1fa8056801f 0x560d681ab0b31) (w 0x13242d0855d0026 0x2e400780ad03fa 0x9ec02683248047 0x1c400980d7003e))))))) (q (q (q (q (q (q (w 0x21f401182bb036a 0x3c05684c902a2 0x1f2007c19b0172 0x59c35a401f82fe) (w 0x1f52011c92d0ce2 0x5ec3af403f8dca 0x8940f28202809b 0x2202bc0090446)) (q (w 0x2a40944059846e 0x1f7a038c00f016e 0x5a460c407d8302 0x2b4075895900d2) (w 0x22600781510292 0x14058839b17f9 0x2264300816d02d2 0x22fc007808901f6))) (q (q (w 0x160c07b408982a2 0x522045c08907e2 0x22fc30081690736 0x22fc00786fb02a2) (w 0x23432b408f82a2 0x23c0da852b091a 0x3c04483e50116 0x16b2044c151117e)) (q (w 0x22045c0fb01a6 0x58437d408d819a 0x107a002c5f9000a 0x246c1a1808f817e) (w 0x2e642b80088163 0x30205fc0a90755 0x18ac44887f7091a 0x33600780b702a6)))) (q (q (q (w 0x334044c0891121 0x15f405e804681a7 0x81c02f83210442 0x3c06680d3060e) (w 0x22fc04582ee80bf 0xf1a045c00f02a2 0x26aa01cc0390906 0x1f240278039017e)) (q (w 0x3c0fe801f0116 0x224315805f015a 0x22442468066803f 0x111c00f800f004e) (w 0x1c40bc403980be 0x18ac01c804d0afa 0xc3200fc00f003e 0x5e426380fd010a))) (q (q (w 0x3c5f680b7003e 0xe6007807d0aee 0x8402984030369 0x6d2010c03902a2) (w 0x54417f8021013e 0x95417b4021803e 0x54401081b50152 0xe4223801f001e)) (q (w 0x20c008837e8043 0x20403a84bb01b2 0x12fc210824500fe 0x7c00781510152) (w 0x64416c4011888e 0xe400881b31102 0x440d840218042 0x12008c0390042))))) (q (q (q (q (w 0x111c008815501b6 0x1601c800f02a2 0x46210857707e9 0x5c06382190085) (w 0xdfc09280b106be 0x1ec20f82e30976 0x3f45a282df0022 0x54407581a7003e)) (q (w 0x140a9815b0072 0xc741a64017801e 0x1ec0b7801707a2 0x69c00f8b450022) (w 0x3ac007815302b6 0x1bea008c039000a 0x129a00bc5f902ba 0x125403a80730336))) (q (q (w 0x2ca400881e90f6e 0x3ac2cf801701fa 0x3c002815302b6 0x7c0a28039003e) (w 0x18ac06489aa800b 0x179c141400f835a 0x5e11c80088023 0x2200fc2330011)) (q (w 0xa1c0044021948e 0x10e19489728073 0x187a026c1730c4d 0x1c8c14140118022) (w 0x85c004404f8bce 0x1aac409821680a7 0x13c311405f8012 0x824004404f8c5e)))) (q (q (q (w 0x284180835680e3 0x1864049841680eb 0x2203dc81f0b72 0x734004405580aa) (w 0x21635280088107 0x22044c22f047d 0x1bc044408b96fa 0x2a0400440898012)) (q (w 0x14611980508127 0x1f443a988170edd 0xf3204fc753042e 0xa8413440a18c4e) (w 0x2b6118823e8153 0x1eaa058c0a30e59 0xd0205bca91079a 0x6742c840bd8fe6))) (q (q (w 0x27dc1a584b102fe 0x12c40e883d909d6 0x28c0bf82a2818f 0x168c3ef40cd8122) (w 0x1f7c054875281a7 0x2a640187e90306 0x35620d81a30c3d 0x44a06cc1710011)) (q (w 0x5cc09b85ed05a2 0x31c00440db8a4e 0x11940b980a0818f 0x31c39c828b0162) (w 0x3d41518bfb0ede 0x1d7c3b6862b1122 0x33402685188143 0x7c439c828b0546)))))) (q (q (q (q (q (w 0x1da41dd800902e2 0x22443b6875f0142 0x18ac06340a18c56 0x44c16889b081ef) (w 0x5cc07fc5ed0b96 0x2ee4396810d8542 0x3d415180f70162 0x3de050862b1122)) (q (w 0x48607b862b01b1 0x2dac150804f1879 0x2c45dc842f0e5a 0x3dc09080c90546) (w 0x28431584b11122 0x5cc07f82a2809f 0x1d142e780c9019a 0x13c3ee80f701b2))) (q (q (w 0x18ac25888910142 0xe140f9800c809f 0x14641e683dd06aa 0x207c44186250ace) (w 0x17c42a5854f113a 0x203c41085eb0bda 0x3621782ed09ae 0xa8c00680c716fd)) (q (w 0x1e8444880f50f5a 0x364006c7ab0eb2 0x286315804f0f3e 0x334151842f01b5) (w 0x28439f8b7f0192 0x1eac3cf800d0f4e 0x18ac258804f0eb2 0x13e0d2800d9122)))) (q (q (q (w 0x189c35080a300f5 0x7e4151842f079a 0xde419b837908ee 0x28c12687de80f7) (w 0x173c19b81f90546 0x2fe403d875f0e8a 0x22440068379009e 0x183c08b81a8809f)) (q (w 0x22440068379009e 0x13e2d1800d9166 0x122428b81bb03dd 0x18cc24d407b8962) (w 0x18ac448804f0962 0xfac0d78140809f 0x17b2050c4b109fe 0x116a066c11302e6))) (q (q (w 0x66425d81a3084e 0x19bc12280cd022a 0x1da439c828b0232 0x33206cc7590eda) (w 0x2ee408a872d0542 0x3340868048819b 0xfdc03d80d91772 0x2842d181ef07ba)) (q (w 0x12c406482a30162 0x34448862b009e 0xd8412381da8093 0x340248379066e) (w 0x5e2006c8b31122 0x2fb424781ef07ee 0x1242ad87068093 0x5940998bed1122))))) (q (q (q (q (w 0x642024c62b001a 0x124034848d0ab6 0x18ac448800d02ae 0x2dc3fd400d9166) (w 0x13344bc4049879a 0xbbc151404f8996 0x2861ec800880f7 0x34a058c00d0fed)) (q (w 0x33640180b783aa 0x16a4246855b1101 0x18ac05880cd0d9a 0x3363b780e91122) (w 0x242c04880a300f5 0x1ee401872d0542 0x1ea069c8890c59 0x1dbc16982d1019a))) (q (q (w 0x1ee31580e31122 0x9ca066c25313c1 0x64206cc1ff059e 0x18cc0d440db906a) (w 0x19341b684bd0a26 0x36c151833f0e22 0xdac09c85cb0c6e 0x2202074c7f7034a)) (q (w 0x3d632684bd0c66 0x258404880cd0d51 0x3d431e85bf026e 0x36c5b482a3067e) (w 0xa42c68b5516be 0x1ff400485a901d2 0x200c3fb836b016e 0x2c409981a50fde)))) (q (q (q (w 0x2de448807b0c56 0x2a44213847700cd 0x11dc0684067987a 0x93c15140d1879a) (w 0x2e4c064824b0542 0x36e2618b8d0056 0x1244255858700d9 0x1f7c1bb866708ee)) (q (w 0x16ec21384470382 0x28c04a82a30d52 0x1d4c15080d90122 0x2dc06d876f1006) (w 0x18ac058807b1122 0x2de41a86f880f7 0x1db406cc1d5090d 0x201c187864e81b7))) (q (q (w 0x18dc4708419087a 0x1d842e585cd0c32 0x129a074c76509de 0x1941fb8327014a) (w 0x2d545b4825303ee 0x2d9c014803516be 0x168c5b580e90276 0x1d943b686f708be)) (q (w 0xa8c41d87590af2 0x243b381a5016e 0x1d9405586f8814b 0x7404e87348157) (w 0xe0c2df888b074e 0x13bc055863d0c76 0x1bdc22f85a316d6 0xa8c41d87590eca)))))))) (q (q (q (q (q (q (q (w 0x24409a81a5016e 0x15e43b680db014a 0x2760ea876c803b 0x2bc08a867d03fd) (w 0x248c16d848d0122 0xfc404e84870182 0x1ec448801d0ece 0x2daa04ec0b10c56)) (q (w 0x15e409b85a301d2 0x2960d2883b0eb2 0x2ae2e586370155 0x240668b5517ed) (w 0x4e41c78029006a 0x2940488b230156 0x274151883b01b6 0x1d9c0d28759003a))) (q (q (w 0x18ac03d80b10eda 0x1ec2be81331122 0x3e05f800e803b 0x46c0f6858f1191) (w 0x1ce43b6875f001e 0x168c21e409d88ee 0x44c19e85eb1022 0x123420281150ab2)) (q (w 0x12f4261820f013a 0x1ec05880c90672 0x1ce43b6862b1122 0x51a04ec0e3003a) (w 0x29623283310b1e 0xa8c3b6875f17f6 0xde441d80d48157 0x1234238847307ba)))) (q (q (q (w 0xc5c30a40af8146 0x2cac41d81c907c6 0xa430f889507f2 0xbac072800b0bd6) (w 0x2bc08a86b30226 0xa8c05180ab0ece 0x117c03d80e3013a 0x1db437b862b1122)) (q (w 0xa2c39c80b10eca 0x19431a400b803a 0xbcc17a81c70b62 0x1ec0ff85e504e6) (w 0x1ce43b286f70ec2 0x74315800b0516 0x124435940658162 0x1d7c1bb87290cce))) (q (q (w 0x1a3c21384470382 0x19404880950b76 0x18ac05880c90986 0xa2c39c889100f6) (w 0x168c57c4065803a 0x7fc2e5858f103e 0xa8c05580a31362 0x1ce4145800b00ca)) (q (w 0x15f4058801d00f6 0x2a4151400b80f6 0x70448c81be803b 0x94c0e5822880cb) (w 0x24fa03dc2910526 0x22ca04ec13701c6 0x594596400b8016 0x6443fb40a98016))))) (q (q (q (q (w 0x18ac013848d0ab6 0x2c09988910152 0x191401788388017 0x22ca054c42f0c86) (w 0x1c3ac400b8016 0x12c4224849a800f 0x224431585a50fee 0x20c404e40ab8b42)) (q (w 0x2761bc80d1085e 0x2eec411800f0235 0x83c3d68a2f16d6 0x3e00080ab00de) (w 0xdb4564812d0f59 0x60c5dd893f013a 0x38c05582a30002 0x3c15180a30ffa))) (q (q (w 0x160c065889101c6 0x1bc243872d0afa 0x18ec23b8a36801f 0xcf40e084d9139a) (w 0x16ec21289c10236 0x2eec1f88091012a 0x77442340af8002 0x19c19e836b12aa)) (q (w 0x172431b86230c9a 0x2eec05781370b96 0x12f45178b6b15aa 0x2ac03780c907e2) (w 0x2741b540b18002 0x45178bbb07f6 0x172c30c80ab0546 0x2c415180a31362)))) (q (q (q (w 0x3c3968b2d1122 0x32c03785830afa 0x2c61bc8852801f 0x45dd40b78076) (w 0x159c14d8606817f 0x2224328820113d6 0x227429789cb070e 0x2a41dd89790c36)) (q (w 0x10bc41d836b0832 0x2b5405b80df145e 0x2fc5b587d10e2a 0x28c2828133065e) (w 0x1bc02380050546 0x2459680ab0002 0x160c2c4857d0153 0x3e2d280cb001e))) (q (q (w 0x224406484bd015d 0x2be05182a30c56 0x1bc39c80ab0eca 0x257a05bc00f0ebe) (w 0x1be407180771382 0xa8c10783f10cce 0x18ac4488379013a 0x43b6875f016e)) (q (w 0x2bc39c409d801e 0x1da4277875f00de 0x43b680ab0eca 0x171429740af801e) (w 0x74c40888e109b6 0xfc43118629097a 0x1bc44880670192 0x13bc04e87590ebe)))))) (q (q (q (q (q (w 0x43b680ab0eca 0x2fec55a4067801e 0x2bc31580670546 0x1d7c04e8759000e) (w 0x2ac3b2876909de 0x1fdc00780010eda 0x704047806480cf 0x2242032c1bf0686)) (q (w 0x14055803b0162 0x3c3af81630cde 0x2a201dc0670012 0x18b41b2858b08c6) (w 0x2384444865112f2 0xcfc30d889d1396 0xec3ac800707f6 0x2ac3b2876909de))) (q (q (w 0x28c0008bfb0eda 0x1bc39c80050546 0x3c3af80670c56 0x1e2d385a50fee) (w 0x126c08283fd0291 0x154c44887f70b4a 0x13c04b400f800e 0x10a41dd8a91067e)) (q (w 0x22fc24d403b885a 0x19e45f86f8809f 0x48a047c0070aa5 0x1c54017409787e2) (w 0x13cc2fb86230b16 0x25c151842f0a32 0xeec27788230236 0x2eec5b58a2f08be)))) (q (q (q (w 0x18ac007836b1122 0xbe2d08b2d011e 0x5244fa864b0d15 0x286416681af0a72) (w 0x3c01784b10b42 0x1fdc2d2808f0c56 0x3e003806f1322 0x14344ab8393124d)) (q (w 0x10a017c379033e 0x27e408d4043867e 0xd204bca2f1776 0x6245b58097078a) (w 0x25e007808f030a 0xa8c25780990099 0x32421d82a514ca 0x2eec08d8035005e))) (q (q (w 0x12c40c281891122 0x3c0378097155e 0x121c2d080070c56 0x126a003c5a50fee) (w 0x6b450c400f947a 0x1364888008805f 0x2204bc8cb0011 0x299c004409d93a6)) (q (w 0x2ae4d380088153 0x22057ca8f0011 0x2a4c00440b1858a 0x2fe2ef8008816f) (w 0x22064cb130011 0x1c2400440cd8a62 0x3561d1800881a3 0x2206dc55f0011))))) (q (q (q (q (w 0xf2c00440df8d0e 0x3a6572800881cb 0x2207ac7e30011 0x94400440f78566) (w 0x4361f4800881ff 0x2208ac32b0011 0x134400441178dc2 0x48613180088233)) (q (w 0x22091c1950011 0xffc004412796a6 0x4ae20980088253 0x22096c5af0011) (w 0xb1c00441118222 0x4ce12d80088263 0x2209ac46d0011 0xb4004405180a2))) (q (q (w 0x47e08f8008805b 0x2201ec03d0011 0xa3400441418586 0xc60188008828f) (w 0x2203ac0750011 0x8fc004415d9826 0x58e158800882c3 0x220b3c1d90011)) (q (w 0x27c00441699622 0x5ae1158008813f 0x2203dc07b0011 0x141514009815a) (w 0x23c08c849a815b 0x46c0ba80348233 0x4640a8800f090e 0x1694448808f000e)))) (q (q (q (w 0x1bc39640078196 0x154a003c5a7000e 0x466003808f8016 0x2dcc2ec808d11ad) (w 0x5440bb820d04d6 0x5c600385a882db 0x22ca032c1fd00c9 0x3ec1fc4173800e)) (q (w 0x4140cb4175983e 0x292082cc1f07f2 0x2242052c2a30eb6 0x18d2082c119020a) (w 0x1b2059c2ef0166 0x4fc07d89c10e52 0x18ac03383f10166 0x292033c76f1122))) (q (q (w 0x4643b780670542 0x245a033c1730542 0x224431581e307e2 0x5f410a853680db) (w 0x1374030805d09da 0xaf41b381c503ae 0x10c01a83b31852 0xa8c0c180451592)) (q (w 0x28bc1b5862b00da 0x414033857d0e2a 0x5cc15081710232 0x5b40b94043890e) (w 0x10c0b88119000e 0x1162ec860c8087 0x10e5dd8043090d 0x23ba02ec187001d))))))) (q (q (q (q (q (q (w 0x115a030c597086a 0x33428f80350766 0xd60b98891183e 0x302030c33f00c1) (w 0x184151804f096e 0x13bc08d803506d6 0x22443158b6b00ba 0x28bc2d181730542)) (q (w 0x24b201ac1190086 0xdaa027c175019a 0x13bc08d804f00c2 0x5cc5b5800f0542) (w 0x5440218a2f1122 0x168c08c8035015a 0x3e0008bbb0086 0x183a01ac0650d51))) (q (q (w 0x192c0a7821d1346 0xc01e802514b6 0x18d416681af0892 0x9625880af017e) (w 0x16a401784490031 0x2abc00cc4b1004a 0x18ac0078007001a 0x124151400d8002)) (q (w 0x2340228206801f 0x1fda012c2bd02a2 0x694392400d801a 0x340d286d2807b) (w 0x3401e80070016 0x3600687248017 0xe22005c0010015 0x18c433d403d869e)))) (q (q (q (w 0x6ac24c404387ee 0x1c0674045835a 0x1c000808e8093 0x3402186348003) (w 0x1242cf80010c56 0x8c34840079122 0x340004023925a 0x1de428087868003)) (q (w 0x3645dd400d8f0a 0x10e00385a30002 0x400580c70fed 0x1c2ce862b0086) (w 0x49a003c2cb0003 0x24a005c001098a 0x41bc8407035a 0x41bc8093098a))) (q (q (w 0x12614280008087 0x2c02481090935 0x564019400b8002 0xdf2019c001076e) (w 0x446982e30d5a 0x17612b8000809f 0x2030c2ff0001 0x131c0004067983a)) (q (w 0x236084800080db 0x2047c1010001 0xb5c0004093820e 0x2ce0818000814b) (w 0x205fc0fd0001 0xb8400040c185ba 0x3361718000818f 0x2067c25d0001))))) (q (q (q (q (w 0x98400040d995b2 0x3f616a800081f7 0x2080c3010001 0x254c00041038e2e) (w 0x41e29e8000820b 0x2084c90d0001 0x277c000411986b6 0x4fe4cb80008237)) (q (w 0x2003c00714d9 0x282c00040ab8156 0x5b6208800082b3 0x20b8c8f30001) (w 0xa2400041738b2a 0x5de147800082eb 0x20bcc5ab0001 0x2c4000417b8342))) (q (q (w 0x5f62d980008163 0x205bc0b70001 0x324000417f8bf6 0x60638580008193) (w 0x20c1cb710001 0x22bc000418596f6 0x6465a880008313 0x20cacbbf0001)) (q (w 0xeb400041978d02 0x66e27a80008333 0x2076c0ed0001 0x36c000419d8d8e) (w 0x67e1e1800081b7 0x2072c0e50001 0x30c00041a18bba 0x39e07380008187)))) (q (q (q (w 0x2074c0e90001 0x29f400041a38d32 0x69e61a8000834b 0x2010c0210001) (w 0x73c00041bb97d2 0x3de07b8000837f 0x207fc0ff0001 0x117400041c18d36)) (q (w 0x45608a8000838f 0x2042c0850001 0xa5400041c985d2 0x49e09380008397) (w 0x2094c1290001 0xe94000412b8256 0x73e1f68000839b 0x2096c12d0001))) (q (q (w 0xf8400040398072 0x446088800083a3 0x20e9c8d30001 0x4cc00041318262) (w 0x14602880008267 0x20ebc5730001 0x514000416f82de 0xb60168000828b)) (q (w 0x201bc0370001 0x154000411f823e 0x51e0a3800080ab 0x203ac0750001) (w 0x1ac00040f181e2 0x5760ae800080d7 0x2038c0710001 0x14c00041d984b2)))))) (q (q (q (q (q (w 0x64e0c9800080a7 0x205ac0b50001 0x5ac00041db89d2 0x602f800082d7) (w 0x5b4026c04d01a9 0x5fc0d4405f83a6 0x15e4150878682db 0x5b6261816c82ff)) (q (w 0xca0eec00b0195 0x33c015410f821e 0x305c51341e38afe 0x19c01541e5856e) (w 0x7b6033857e83d3 0x7a60f481ef80da 0x304066853301ed 0x18a0f8c4c501ce))) (q (q (w 0x16941858125023a 0x123c2d2812a80c7 0x306c0f080630722 0x20408680030212) (w 0x3b40e081d30082 0x14cc064406380e2 0x131407381f100c6 0x10c0f481dd00a2)) (q (w 0x1cec4d886d680c7 0x4262f985bf062a 0x3e4092c1b50615 0x334047808d01ee) (w 0x43461340f78182 0x18c07b805d01f6 0x18e0f481dd00a2 0x294c4728029112d)))) (q (q (q (w 0x3e4113804d07ae 0x18c2bf40f7802e 0x3ec0d8822881f3 0x18c07c802b00ba) (w 0x21b2028c1dd00a2 0x51c07f40638b42 0x30207cc067033a 0x32400f8175024a)) (q (w 0x3440cf80f9011a 0x3460f1806f00ce 0x19fc028c05103ba 0x19c02887c881f3) (w 0x4640d580cc81f7 0x99c0ca8068821b 0x51e24d87c8824b 0x3e407d811900a2))) (q (q (w 0x5d6604802a81f7 0x3020cac0fb00ce 0x11fc0c5419f80da 0x4e40c88b9b0b92) (w 0x1f2c550802905ce 0x38c3e481270252 0x62e02880fb0b52 0x2e720d8c0a50055)) (q (w 0x16620eec2e70322 0x67c05281890392 0x4a451240a58986 0x49c55081dd02ca) (w 0x6540c5867f014a 0x3a052c0fb00a2 0x1dc1d5847f0c46 0x4e4613816b0b92))))) (q (q (q (q (w 0x4a43f3802904ce 0x19c07181c90112 0x14455085a90156 0x1f2407c80a501f6) (w 0x118c069400f80a2 0x28c1fd89cb0c36 0x10bc1dd833f018a 0x2e3c0a688ff10da)) (q (w 0xfe05687a3007e 0x7241ed81250fcd 0x19c055808902be 0xfc33f87c91542) (w 0x2940078047021e 0x2b9a007cb2d00a2 0x270c009403f8322 0x19c086849b00fe))) (q (q (w 0x2e6c23f8c3a8027 0x1c0a023c2e70322 0x10a4603831505ea 0x11c2928b3f085a) (w 0xa7414c85eb0c46 0x1ddc4d880010b92 0x19c3a187d10f5e 0x57203bc2a301c6)) (q (w 0x27c2e48623008e 0x4c15180770af6 0x43401f87cb1542 0x16840288067024e) (w 0x1443e4800f01f2 0xfc1d5849a8027 0x46424d4047824e 0x4c33f804700ce)))) (q (q (q (w 0xec61e404780a2 0x118c316403b8f3a 0xec2bd87ad1522 0x222431187cb0f8e) (w 0x14c2e685c911c2 0x14442480470546 0x1c2009c5050026 0x4dc09d80e30052)) (q (w 0x2a8400987c88077 0x15ec03e401380a2 0x3c02885a1171e 0x3e0288b330026) (w 0xec04880650c8d 0x42f582a30b92 0x16943bb82a1034e 0x4e033851b0e86))) (q (q (w 0xec04880950069 0xa840d385eb0b92 0x16943c3801d0f0e 0x4c071857b0ea6) (w 0x3c28d867f021a 0x2a84033813300a2 0x4e007859d00a2 0x4c2d280b910d9)) (q (w 0x2aa009c067001e 0x7d4255401d898a 0xee41da81df0136 0x1724441803b0036) (w 0xa840d385eb0be2 0x1fa43d688030f0e 0x6e3a987150fa2 0xec04883ab0e09))))))))) (q (q (q (q (q (q (q (w 0x42f582a30b92 0x1f3c3bb82a1034e 0x2a8400d857b0e86 0x3c00985a5003a) (w 0x1442ce8b3300a2 0x6440244001801e 0x16940008bed0156 0x3c0288013003a)) (q (w 0x4ca000c0510f92 0x3e03380ab03aa 0x1314007805100b5 0x502007c00100a2) (w 0x5f413a860906e2 0x18d4573807f0522 0x5e4035839f0b52 0x3c0df80cf032e))) (q (q (w 0x4037805100ce 0x4e05f81b4801f 0x4028800f0175 0x6e1738180801f) (w 0x87419d82ad144d 0x2cfa01ac1e501b2 0xee09c83150052 0x16fc2bd86df0eee)) (q (w 0x1204548862f0be6 0x1ac05a80e305ca 0x1bc033819d02f2 0x167406180cf037e) (w 0x3c07c80510f92 0x15ec05a40478002 0x3e402880470f82 0x64403a40478002)))) (q (q (q (w 0x11c0028bed039e 0x1bc00781e501f2 0x4aa000c0510002 0x21a40a485a5023a) (w 0x74c35680790a46 0xe3407380ed0382 0x24c03380db033a 0x19fc00084c50afe)) (q (w 0x11e036802a801f 0x400780930092 0x460f815c80a3 0x16c0d680aa80b7) (w 0x3c00080490166 0x30242ed400f80a2 0x14400787c880b7 0x3c06887b8801f))) (q (q (w 0x1960dd819c80a3 0x14415480bb000e 0x2b6a003c00f0002 0x19c02484c501b6) (w 0x32c0008093000e 0x307c038803c801f 0x74024403d828a 0x3c00087c9007a)) (q (w 0x2cc2ce8146803b 0x3c0008007003a 0x1e262811e8003 0x36c4c086ad02dd) (w 0x13c0e9819b019a 0x1c262800103da 0x3e0b6810c800f 0x124007401d8086))))) (q (q (q (q (w 0x168c0934007800e 0x169c000400f898a 0x1462d18000809f 0x1f2402480070cfd) (w 0x2cec0644007800e 0x7b42bf806b898a 0x3c000406d800e 0x1b6036867e80eb)) (q (w 0x1de0f381e11835 0x38c09c802902b9 0x99c191407d800e 0x10fc185407f8392) (w 0xb9c10580f100fe 0x136c0e281591836 0x18dc3e387cb09de 0x1b4003807d0b96))) (q (q (w 0x12f403381330086 0x46c24d407d824e 0x10c550806700fa 0x1a021c0010b46) (w 0x30203ec04302ea 0x1c04681b10356 0x10c3e4804300fa 0x2402c82288087)) (q (w 0x1e144de841c8013 0xa8c084863d062a 0x1c046849a80fb 0x309c01f83aa80ff) (w 0x42a044c0ab00ce 0x2ac0c8803f0756 0x1fc021806d000e 0x2fc0dc830a807f)))) (q (q (q (w 0x5840748c270116 0x9e45bf408b80ce 0x174004824f1736 0x1f417280c10496) (w 0x172444485eb0f8e 0xa8c03380530b9a 0x21245508227027a 0x12f401f804f0116)) (q (w 0x1c071807f0156 0x42d1804300da 0xfe00381750013 0x1c4c127817f11f1) (w 0x6c4060824b16ea 0xfc02782a301c6 0x1b400484c30486 0x1f240048b95000e))) (q (q (w 0x168c04340078012 0x4262806b01da 0x1d4024400980ce 0x169c0c88026807f) (w 0x1c0008051024e 0x15fc003c03f00ea 0x130c0e886348087 0x42cf8043000e)) (q (w 0x19fc004857e800f 0x10e4e786688013 0x165a027c0990d11 0xa7c079824b0022) (w 0x634027802b16ea 0x1c942248043030e 0x24c00e80490986 0x1c0a282a30002)))))) (q (q (q (q (q (w 0x307c08a40118012 0x130c02d8120803b 0x51401e80b3003a 0x760088009000e) (w 0x12405580b30359 0x740088009000e 0x1c00887c8800f 0x260ce802a800f)) (q (w 0x1e000859f000d 0x41cf800f037d 0x82c0cc400f800e 0x5e40c880890c42) (w 0x2ac262808500ce 0x46003803f001e 0x18f42f985bf0075 0xcfc3bb87cf0c9a))) (q (q (w 0xa8c55087c70af6 0x5e417281bf00de 0xa9c373401d816a 0x2442bd87770f9e) (w 0x82c07580b700f6 0x2d400e80890022 0x5e42cf802705ca 0x2ac25e84c50322)) (q (w 0x403780c30016 0x38c0078067000e 0x2e00085a3007e 0x3e07281010491) (w 0x2e003800b03c5 0x6a40a7821d027d 0x334005800717a2 0x7aa008c0070376)))) (q (q (q (w 0x2c00380110166 0xf4a000c0010b3e 0x22003c10100c2 0x35c0ad400b83de) (w 0x70401080028023 0x76000816903a6 0x74c2e1403b8016 0x1d4c05e86ee807b)) (q (w 0x12dc1b4872f0aee 0x19fc151891f08e2 0x71427184250b52 0x12c001820b1836) (w 0x1ab407680710052 0x70403c807303a6 0x24005803b024e 0x16404e403f8002))) (q (q (w 0xf4020803f0087 0x2c004800100e2 0x4040aa403d8afe 0x17c0e0800305ce) (w 0xf401d80c703a6 0x55c21c403f8016 0x1f9c062819300d2 0x1c409381d30082)) (q (w 0x40420580c48093 0x70400180411156 0x12406381d300be 0xf401d800b007e) (w 0x1cc03c80108007 0x2a403b826500b2 0x54400181b9013a 0x24000803b007a))))) (q (q (q (q (w 0x46461340038016 0xc00580c70416 0x45c26a80448023 0x17408c80110452) (w 0x400580030012 0x5a418d80b08007 0x10e4175832c8013 0x2fb455b871b0546)) (q (w 0x2bc2d184e3084a 0xb941148193026a 0x74014808100f2 0x67407681d30382) (w 0xc07a803900e2 0x294a001c1ed0002 0x28c1138b2f0a2a 0x394003818500c2))) (q (q (w 0x2e17281a10202 0x14da001c0030afd 0x19c02340118426 0xe001810d0006) (w 0x44a01dc06702ea 0x188c00683cd03b2 0x2c744d885c90bd6 0x169c0198b30801b)) (q (w 0x63a013c02700d2 0xc33f8379011a 0x23401780008067 0xfe33f8003007b) (w 0x324614804111ad 0xec01f8003011a 0x3da019c67f0066 0x23406481b50366)))) (q (q (q (w 0xcc2bf403f81c6 0x1160c481828067 0x8400482290181 0x2600081690392) (w 0x154001803d0f91 0x309a010c0330002 0x40d784b11676 0xcb40068848807b)) (q (w 0xb9415180690902 0x18d40cf85d7017e 0x240718133007e 0xcc00080210b46) (w 0x1f22006c0030076 0xec019803d0192 0x4bc06a403f8006 0xfc614801f0082))) (q (q (w 0x4010803d01ea 0x34001803b0066 0x340228026801b 0x2401085a3007a) (w 0xe001803b0066 0x70c03381bb0221 0x3600080030ada 0x6a419a86f30c05)) (q (w 0x5c419d81c70696 0xe7c0bd81070346 0x33c33280d9037e 0x12c40f14021984a) (w 0x4001856d001a 0x21fc0d281b4801b 0x264c273833b0396 0x309403380d90386))))))) (q (q (q (q (q (w 0x9e0008003001a 0x7c15780b70881 0x30940138c1b01fe 0x360008003001a) (w 0x44401081230351 0x3406780a102e6 0x1bba001c0010006 0xa5c2bb875312d2)) (q (w 0x127c27084090aea 0x10c114800b01be 0x170c1be8041024e 0x24ac11685690546) (w 0x92c356802908e2 0x31c02f859f00f2 0x740e981c1019a 0x19fc0f680010006))) (q (q (w 0x6cc2d0830a8017 0x36047808d0336 0x2c0f680030cfe 0x9e04681b48043) (w 0x2e00580210cfe 0x3633f80270019 0x21b40c980430451 0x70403c859f08a2)) (q (w 0x132010c5a1033a 0x18a00dc01b05ce 0x6e001801b0b3e 0x2fb2003c007018d) (w 0x1c013c59f0b42 0x70c08b801b14b6 0x7b400580050042 0x7b400680010006)))) (q (q (q (w 0x7b40e980058006 0x1c0098026800f 0x16001800b000a 0x400280550195) (w 0x2812002c0030b3a 0x1bc0ce80ed02ee 0x70c0e68878800f 0x65c0f28c1b000e)) (q (w 0x289c1568057006a 0x140008003184a 0x17e2005c0f1000f 0x54c40e8143025a) (w 0x1bc00380e30016 0xa415c8297014e 0x15c01a8c1b044e 0x30940018a27055a))) (q (q (w 0x22001c001000a 0x31a002c1e9003a 0x1e0db8167001e 0x2660f8c2f018d) (w 0x714005c2810871 0xb94105824b1836 0xe40cd819d0e4a 0x140f48145006e)) (q (w 0x362bf80010006 0x674082892d1155 0x52430689f50366 0x1c006815101ba) (w 0x7a40028145006e 0xba002c0030002 0x40f480050232 0xb402a812e800b))))) (q (q (q (q (w 0xc0008005037a 0xc05981b2800b 0x14059802e800f 0x1684002c0030002) (w 0x1f7c29a87ac801b 0xaf4398867f0aee 0x1c42cf86ad0052 0x6f406c8009033a)) (q (w 0x602004c145006e 0x242bf400f857a 0x51401b8007000a 0x8a002c0010006) (w 0x6cc0128101020a 0x140a8814b018e 0x364003800d001e 0xc0a28001006e))) (q (q (w 0x75c07e802a800b 0x434000800500aa 0x1543e44009800a 0xc00480050126) (w 0x262d280058002 0x1c94172824b0015 0x7140de819b033a 0xdc06c801f1836)) (q (w 0x2e098857f028a 0x31c080892d0871 0x2400581510206 0x1c007859d0366) (w 0x514000803701b2 0x76a004c0050006 0x6a419989670022 0x5c04b8c1f0696)))) (q (q (w 0xcec041803109f2 0x169400c814501b2 0xc00080090b3a 0x2cc08c400b800a) (w 0x1674001800b002a 0x6409780050012 0x14004859d0b4a 0x3ba002c0030002)) (q (w 0x1c6118065183e 0xc0a2803701b2 0x1e0008005184a 0x6fc0b1839f01c1) (w 0x5140028c25000e 0x10006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h67 h69 h95 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4166 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R u34 Z2128 34),Z3642⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2339,Z3915⟩,⟨Z654,Z1534,Z2697,Z3996⟩,⟨Z807,(R u34 Z1910 34),(R u63 (R u61 Z3136 61) 63),Z4075⟩⟩,⟨⟨Z288,(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3756⟩,⟨Z530,Z1401,Z2435,Z3935⟩,⟨Z715,(R u128 Z1651 128),(R Z2804 u126 126),(R Z4022 u23 23)⟩,⟨Z823,(R (R Z1979 u47 47) u55 55),(R u128 (R u127 Z3297 127) 128),Z4106⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1222,Z2253,Z3823⟩,⟨Z565,Z1439,Z2525,Z3954⟩,⟨Z752,Z1769,Z2958,Z4039⟩,⟨(R u82 Z914 82),Z2025,Z3388,Z4124⟩⟩,⟨⟨Z404,Z1280,(R u61 Z2282 61),Z3881⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),Z2624,Z3972⟩,⟨Z785,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z4057⟩,⟨(R u82 Z999 82),Z2076,Z3575,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),(R u98 Z2154 98),Z3680⟩,⟨Z497,Z1369,Z2356,Z3921⟩,⟨Z663,(R Z1551 u126 126),Z2736,Z4004⟩,⟨Z811,(R u98 Z1932 98),(R u63 (R u61 Z3140 61) 63),Z4079⟩⟩,⟨⟨Z300,Z1197,Z2224,Z3761⟩,⟨Z542,Z1421,(R Z2457 u47 47),(R Z3939 u126 126)⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),(R Z4026 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,(R u128 (R Z3316 u126 126) 128),Z4111⟩⟩,⟨⟨Z382,Z1234,Z2257,Z3830⟩,⟨Z594,Z1446,(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R (R Z773 u95 95) u111 111),Z1789,(R (R Z2964 u123 123) u125 125),Z4044⟩,⟨Z937,Z2040,Z3460,Z4128⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1297 18),Z2307,Z3899⟩,⟨Z621,Z1502,(R (R Z2645 u119 119) u123 123),Z3977⟩,⟨Z789,(R u98 Z1840 98),(R u128 Z3108 128),Z4061⟩,⟨(R u82 Z1009 82),Z2094,Z3613,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1119 82),Z2166,Z3688⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2364,Z3925⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4012⟩,⟨Z815,(R u98 Z1942 98),(R u61 Z3185 61),Z4091⟩⟩,⟨⟨Z315,Z1211,Z2230,Z3765⟩,⟨Z550,Z1426,(R u128 Z2473 128),Z3944⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R u128 Z2896 128),(R Z4030 u23 23)⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3324,Z4115⟩⟩,⟨⟨Z391,Z1262,Z2265,Z3858⟩,⟨Z606,(R u61 Z1457 61),(R u98 (R u82 Z2583 82) 98),(R Z3963 u23 23)⟩,⟨Z777,Z1799,Z2990,Z4048⟩,⟨Z961,Z2046,Z3467,(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3903⟩,⟨Z633,Z1512,Z2653,(R Z3981 u23 23)⟩,⟨Z793,Z1877,(R u128 Z3114 128),Z4065⟩,⟨Z1053,Z2102,Z3618,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1158,(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨Z522,Z1395,(R Z2378 u126 126),Z3930⟩,⟨Z707,(R u128 Z1645 128),Z2767,(R Z4017 u23 23)⟩,⟨Z819,(R u98 Z1949 98),Z3197,(R Z4101 u126 126)⟩⟩,⟨⟨Z335,Z1215,Z2240,Z3789⟩,⟨(R Z559 u67 67),Z1430,(R u128 Z2478 128),Z3949⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1739 98),Z2912,Z4034⟩,⟨(R u82 Z907 82),Z2016,Z3333,Z4120⟩⟩,⟨⟨Z400,Z1271,Z2270,Z3864⟩,⟨Z613,Z1481,(R (R Z2615 u55 55) u59 59),Z3967⟩,⟨Z781,(R u98 Z1826 98),(R Z3013 u126 126),Z4053⟩,⟨(R u18 Z982 18),Z2056,Z3496,Z4137⟩⟩,⟨⟨(R u65 Z446 65),(R u82 Z1329 82),Z2330,Z3908⟩,⟨Z647,Z1527,Z2680,Z3986⟩,⟨Z797,Z1892,(R u63 (R u61 Z3126 61) 63),Z4070⟩,⟨(R Z1072 u69 69),(R Z2112 u97 97),Z3635,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4167 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R u98 Z2145 98),Z3661⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2341,(R Z3917 u126 126)⟩,⟨Z656,Z1538,Z2699,Z3997⟩,⟨Z808,(R u34 Z1911 34),(R u63 (R u61 Z3137 61) 63),Z4076⟩⟩,⟨⟨Z293,(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3758⟩,⟨Z531,Z1403,Z2446,Z3936⟩,⟨Z716,(R u128 Z1652 128),(R Z2805 u126 126),(R Z4023 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1982 u47 47) u55 55),(R u128 (R u127 Z3298 127) 128),Z4107⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1224,Z2254,Z3826⟩,⟨Z588,Z1440,(R Z2537 u97 97),Z3955⟩,⟨Z761,Z1777,(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨(R u82 (R Z916 u66 66) 82),Z2028,Z3439,Z4125⟩⟩,⟨⟨Z405,Z1282,(R u61 Z2284 61),Z3895⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2636,Z3974⟩,⟨Z786,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z4058⟩,⟨(R u82 Z1000 82),Z2089,Z3577,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R u98 Z2157 98),Z3683⟩,⟨Z498,Z1370,Z2357,(R Z3922 u23 23)⟩,⟨(R Z666 u69 69),(R Z1552 u126 126),Z2745,Z4007⟩,⟨Z812,(R u98 Z1936 98),(R u61 Z3182 61),Z4081⟩⟩,⟨⟨Z302,Z1200,Z2226,Z3762⟩,⟨Z544,Z1423,(R (R Z2458 u47 47) u64 64),Z3940⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R (R Z2881 u55 55) u64 64),(R Z4027 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2005 u111 111) u119 119),Z3317,Z4112⟩⟩,⟨⟨Z383,Z1235,Z2258,Z3831⟩,⟨Z599,Z1447,(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),Z2965,Z4045⟩,⟨Z948,Z2041,Z3463,Z4129⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1302 18),Z2309,(R Z3900 u23 23)⟩,⟨Z622,Z1503,(R (R Z2646 u119 119) u123 123),Z3978⟩,⟨Z790,(R u98 Z1841 98),(R u128 Z3109 128),Z4062⟩,⟨(R u82 Z1010 82),Z2096,Z3614,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1120 82),Z2170,Z3703⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),Z2368,Z3926⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z4014⟩,⟨Z816,(R u98 Z1943 98),(R u61 Z3186 61),Z4093⟩⟩,⟨⟨Z318,Z1212,Z2231,Z3773⟩,⟨Z551,Z1427,Z2474,Z3945⟩,⟨Z724,(R u98 Z1735 98),(R u128 Z2900 128),(R Z4031 u23 23)⟩,⟨(R u82 Z902 82),Z2011,Z3325,Z4117⟩⟩,⟨⟨Z392,Z1265,Z2266,Z3860⟩,⟨Z607,(R u61 Z1466 61),(R u98 (R u82 Z2586 82) 98),Z3964⟩,⟨Z778,(R u34 Z1800 34),Z2994,(R Z4049 u126 126)⟩,⟨(R Z964 u67 67),Z2052,Z3488,Z4134⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3904⟩,⟨Z634,Z1513,Z2654,(R Z3982 u23 23)⟩,⟨Z794,Z1880,(R u128 Z3115 128),Z4067⟩,⟨Z1058,Z2103,Z3619,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1161,(R (R Z2196 u47 47) u59 59),Z3721⟩,⟨Z524,Z1398,(R Z2379 u126 126),Z3931⟩,⟨Z710,(R u128 Z1647 128),Z2782,(R Z4018 u23 23)⟩,⟨Z820,(R u98 Z1950 98),(R Z3203 u64 64),Z4103⟩⟩,⟨⟨Z336,Z1216,Z2242,Z3791⟩,⟨(R Z560 u67 67),Z1432,(R Z2483 u111 111),Z3950⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4035⟩,⟨(R u82 Z909 82),Z2019,Z3335,Z4121⟩⟩,⟨⟨Z401,Z1273,Z2271,Z3866⟩,⟨Z614,Z1490,(R (R Z2616 u55 55) u59 59),Z3969⟩,⟨Z782,(R u98 Z1827 98),(R Z3016 u126 126),Z4054⟩,⟨(R u18 Z983 18),Z2063,Z3559,Z4138⟩⟩,⟨⟨(R u65 Z447 65),(R u82 Z1332 82),Z2331,Z3909⟩,⟨Z648,Z1528,Z2681,Z3988⟩,⟨Z804,(R (R Z1900 u69 69) u97 97),(R u63 (R u61 Z3127 61) 63),Z4072⟩,⟨(R Z1074 u69 69),(R Z2114 u97 97),Z3637,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u82 Z1107 82),(R u98 Z2148 98),Z3665⟩,⟨Z486,(R (R Z1366 u31 31) u59 59),Z2343,Z3918⟩,⟨Z657,Z1540,Z2700,Z3998⟩,⟨Z809,(R u34 Z1916 34),(R u63 (R u61 Z3138 61) 63),Z4077⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3759⟩,⟨Z539,Z1404,Z2448,Z3937⟩,⟨Z717,(R Z1653 u95 95),Z2859,(R Z4024 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1983 u47 47) u55 55),(R u128 (R u127 Z3299 127) 128),Z4109⟩⟩,⟨⟨Z353,Z1225,Z2255,Z3828⟩,⟨Z590,Z1442,(R Z2538 u97 97),Z3956⟩,⟨(R Z771 u95 95),Z1778,(R (R Z2960 u123 123) u125 125),Z4041⟩,⟨Z917,Z2031,Z3445,Z4126⟩⟩,⟨⟨Z406,Z1285,(R u61 Z2286 61),Z3896⟩,⟨Z619,Z1500,(R (R Z2641 u119 119) u123 123),Z3975⟩,⟨Z787,(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4059⟩,⟨(R u82 Z1007 82),Z2091,Z3578,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1114 82),(R u98 Z2160 98),Z3684⟩,⟨(R Z509 u66 66),Z1375,Z2359,Z3923⟩,⟨(R Z670 u69 69),Z1606,(R (R Z2747 u119 119) u125 125),Z4008⟩,⟨Z813,(R u98 Z1937 98),(R u61 Z3183 61),Z4083⟩⟩,⟨⟨Z305,Z1202,Z2228,Z3763⟩,⟨Z545,Z1424,(R (R Z2459 u47 47) u64 64),Z3942⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R (R Z2883 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3318,(R Z4113 u126 126)⟩⟩,⟨⟨Z385,Z1248,Z2259,Z3848⟩,⟨Z601,Z1453,(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z2966,Z4046⟩,⟨Z950,Z2042,Z3464,Z4130⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1305 18),Z2320,Z3901⟩,⟨Z630,Z1504,Z2647,Z3979⟩,⟨Z791,Z1852,(R u128 Z3110 128),Z4063⟩,⟨(R u82 Z1011 82),Z2097,Z3616,Z4153⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2370,Z3928⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),Z2753,(R Z4015 u126 126)⟩,⟨Z817,(R u98 Z1944 98),(R u61 Z3187 61),Z4095⟩⟩,⟨⟨(R Z321 u23 23),Z1213,Z2233,Z3784⟩,⟨Z554,Z1428,(R u128 Z2475 128),Z3946⟩,⟨Z735,(R u98 Z1736 98),(R u128 Z2903 128),(R Z4032 u23 23)⟩,⟨(R u82 Z903 82),Z2013,Z3327,Z4118⟩⟩,⟨⟨Z395,Z1267,Z2267,Z3861⟩,⟨Z611,Z1478,(R u98 (R u82 Z2587 82) 98),Z3965⟩,⟨Z779,(R u34 Z1811 34),Z2995,Z4050⟩,⟨(R Z966 u67 67),Z2053,Z3493,Z4135⟩⟩,⟨⟨(R u65 Z441 65),(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3906⟩,⟨Z643,Z1515,Z2671,Z3984⟩,⟨Z795,Z1881,(R Z3121 u123 123),Z4068⟩,⟨Z1064,Z2106,Z3620,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1167,Z2198,Z3722⟩,⟨Z525,Z1399,(R Z2380 u126 126),Z3933⟩,⟨Z713,(R u128 Z1648 128),Z2783,(R Z4019 u23 23)⟩,⟨Z821,Z1955,(R u128 (R u127 Z3295 127) 128),Z4104⟩⟩,⟨⟨Z346,Z1217,Z2250,Z3792⟩,⟨(R Z562 u67 67),Z1436,Z2488,Z3951⟩,⟨(R (R Z750 u31 31) u47 47),Z1746,Z2946,Z4036⟩,⟨(R u82 Z910 82),Z2020,Z3337,Z4122⟩⟩,⟨⟨Z402,Z1274,Z2275,Z3874⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3970⟩,⟨Z783,(R u98 Z1828 98),(R Z3017 u126 126),Z4055⟩,⟨(R u82 Z997 82),Z2064,Z3560,Z4139⟩⟩,⟨⟨(R u65 Z449 65),Z1341,Z2332,Z3913⟩,⟨Z650,Z1529,Z2682,Z3991⟩,⟨Z805,(R (R Z1901 u69 69) u97 97),(R u63 (R u61 Z3128 61) 63),Z4073⟩,⟨Z1076,(R u34 Z2119 34),Z3639,(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1108 82),(R u98 Z2151 98),Z3670⟩,⟨Z488,(R (R Z1367 u31 31) u59 59),Z2345,Z3919⟩,⟨Z660,(R Z1548 u126 126),Z2732,Z4000⟩,⟨Z810,(R u34 Z1922 34),(R u63 (R u61 Z3139 61) 63),(R Z4078 u126 126)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1182,Z2223,Z3760⟩,⟨Z541,Z1413,(R (R Z2456 u47 47) u64 64),Z3938⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),Z2878,(R Z4025 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1984 u47 47) u55 55),(R u128 (R u127 Z3300 127) 128),Z4110⟩⟩,⟨⟨Z380,Z1227,Z2256,Z3829⟩,⟨Z593,Z1444,(R Z2539 u97 97),Z3957⟩,⟨(R Z772 u111 111),Z1780,(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨Z926,Z2039,Z3458,Z4127⟩⟩,⟨⟨(R u1 Z408 1),Z1288,(R u61 Z2295 61),Z3897⟩,⟨Z620,Z1501,(R (R Z2642 u119 119) u123 123),Z3976⟩,⟨Z788,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4060⟩,⟨(R u82 Z1008 82),Z2093,Z3579,Z4150⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1115 82),(R u98 Z2161 98),Z3686⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2362,Z3924⟩,⟨Z671,Z1617,(R (R Z2748 u119 119) u125 125),Z4010⟩,⟨Z814,(R u98 Z1938 98),(R u61 Z3184 61),Z4085⟩⟩,⟨⟨Z309,Z1210,Z2229,Z3764⟩,⟨Z548,Z1425,(R (R Z2460 u47 47) u64 64),(R Z3943 u23 23)⟩,⟨Z722,(R u34 Z1723 34),(R (R Z2884 u55 55) u64 64),(R Z4029 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3321,Z4114⟩⟩,⟨⟨Z386,Z1260,Z2262,Z3854⟩,⟨Z605,(R u61 Z1454 61),(R u98 (R u82 Z2577 82) 98),Z3962⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z2977,Z4047⟩,⟨Z952,Z2044,Z3465,Z4131⟩⟩,⟨⟨(R u65 Z434 65),(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3902⟩,⟨Z632,Z1510,Z2652,(R Z3980 u126 126)⟩,⟨Z792,Z1866,Z3113,(R Z4064 u126 126)⟩,⟨Z1051,Z2100,Z3617,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1156,(R (R Z2193 u47 47) u59 59),Z3716⟩,⟨Z519,Z1394,(R Z2376 u126 126),Z3929⟩,⟨Z705,(R (R Z1631 u31 31) u64 64),Z2755,(R Z4016 u126 126)⟩,⟨Z818,(R u98 Z1948 98),Z3196,Z4099⟩⟩,⟨⟨Z334,Z1214,Z2235,Z3787⟩,⟨Z557,Z1429,(R u128 Z2477 128),Z3947⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1737 98),(R Z2908 u119 119),(R (R Z4033 u23 23) u126 126)⟩,⟨(R u82 Z906 82),Z2014,Z3328,Z4119⟩⟩,⟨⟨Z399,Z1268,Z2269,Z3863⟩,⟨Z612,Z1479,Z2594,Z3966⟩,⟨Z780,(R u34 Z1813 34),Z3001,Z4051⟩,⟨(R Z967 u67 67),Z2055,Z3495,Z4136⟩⟩,⟨⟨(R u65 Z443 65),(R u82 Z1328 82),Z2329,Z3907⟩,⟨Z645,Z1516,Z2679,Z3985⟩,⟨Z796,Z1886,(R u63 (R u61 Z3125 61) 63),Z4069⟩,⟨(R Z1070 u69 69),Z2109,Z3632,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3724⟩,⟨Z529,Z1400,(R Z2381 u126 126),Z3934⟩,⟨Z714,(R u128 Z1650 128),Z2789,(R Z4020 u23 23)⟩,⟨Z822,Z1958,(R u128 (R u127 Z3296 127) 128),Z4105⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1218,Z2252,Z3799⟩,⟨(R Z564 u67 67),Z1437,Z2513,Z3952⟩,⟨Z751,Z1763,Z2947,Z4038⟩,⟨(R u82 Z912 82),Z2021,Z3339,(R Z4123 u126 126)⟩⟩,⟨⟨Z403,Z1277,Z2276,Z3875⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3971⟩,⟨Z784,(R u98 Z1829 98),Z3071,Z4056⟩,⟨(R u82 Z998 82),Z2068,Z3572,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z450 65),Z1349,Z2333,Z3914⟩,⟨Z651,Z1532,Z2696,Z3994⟩,⟨Z806,(R (R Z1903 u69 69) u97 97),(R u63 (R u61 Z3135 61) 63),Z4074⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3641,Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
