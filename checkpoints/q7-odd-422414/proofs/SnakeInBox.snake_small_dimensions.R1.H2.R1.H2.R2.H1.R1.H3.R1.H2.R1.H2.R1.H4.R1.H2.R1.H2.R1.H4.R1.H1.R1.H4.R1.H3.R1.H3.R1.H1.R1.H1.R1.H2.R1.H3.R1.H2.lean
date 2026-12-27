import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4228309039) (lf 8121147447) (lf 126456320278586)) (node (lf 86321931657363) (lf 1712209) (lf 3293443) (lf 138553498501216)) (node (lf 6510092317) (lf 12765696388745191374874) (lf 3342691) (lf 6510092317)) (node (lf 133053390676114) (lf 136904835915977) (lf 133051108442136) (lf 133053390676114))) (node (node (lf 13355835527) (lf 1679555) (lf 136905641238713) (lf 133053792796736)) (node (lf 1253401) (lf 132506252353681) (lf 3309863) (lf 138555109113976)) (node (lf 88859811120685952419553314) (lf 9298167940976811344028) (lf 3408241) (lf 88859811120685952419553314)) (node (lf 101717107859607) (lf 68727060930637) (lf 138548935098396) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 7047028807) (lf 2072701) (lf 14362984526)) (node (lf 32437673615379) (lf 16443416787) (lf 3359035) (lf 32437673615379)) (node (lf 10994736881380117200906) (lf 1859683) (lf 3391869) (lf 10994736881380117200906)) (node (lf 106115288719513) (lf 111225898279995991730552880) (lf 16241279006) (lf 106115288719513))) (node (node (lf 13959831694) (lf 8043708269824413548682) (lf 974959) (lf 16644751480)) (node (lf 17044242358287) (lf 66526963769369) (lf 3408207) (lf 17044242358287)) (node (lf 62126769446953) (lf 108203214782563297027211302) (lf 102264245534736) (lf 62126769446953)) (node (lf 16980123835) (lf 134156727763122) (lf 113261912113206) (lf 16980123835)))) (node (node (node (lf 1204363) (lf 11806492703664705568816) (lf 2039929) (lf 136351925076026)) (node (lf 1237015) (lf 62127843434569) (lf 3482023) (lf 131956831289446)) (node (lf 6510092305) (lf 1810525) (lf 3506535) (lf 6510092305)) (node (lf 31339772796951) (lf 136355549880520) (lf 100066027552796) (lf 31339772796951))) (node (node (lf 84122371432583) (lf 1745101) (lf 136905573990584) (lf 1753155)) (node (lf 119307280490633) (lf 8855446076609906933904) (lf 3359023) (lf 119307280490633)) (node (lf 127005338427527) (lf 1843407) (lf 3359091) (lf 127005338427527)) (node (lf 101167352037526) (lf 7584211023) (lf 12482723870) (lf 101167352037526))) (node (node (lf 43433863536647) (lf 15638012103) (lf 14020102025499227619436) (lf 128656685744206)) (node (lf 50031738740763) (lf 16443482325) (lf 3506491) (lf 50031738740763)) (node (lf 91277957943850287122169870) (lf 106994141370980030466244642) (lf 3539325) (lf 91277957943850287122169870)) (node (lf 105565532897432) (lf 16175136976) (lf 1753123) (lf 105565532897432))) (node (node (lf 1812127763) (lf 14027432139) (lf 8658067577) (lf 126458467762266)) (node (lf 4362330141) (lf 123709622509721) (lf 3162451) (lf 4362330141)) (node (lf 63225610018867) (lf 127008828350631) (lf 123154966773776) (lf 63225610018867)) (node (lf 1581213) (lf 68727597867123) (lf 126456051843126) (lf 1581213)))) (node (node (node (lf 2617368583) (lf 680003) (lf 66528440295513) (lf 113262583201856)) (node (lf 100615582834835) (lf 132506252353743) (lf 3408159) (lf 131957099724906)) (node (lf 811043) (lf 68725718605901) (lf 3391851) (lf 811043)) (node (lf 65424633258023) (lf 109412288176133265261412394) (lf 113260167282716) (lf 65424633258023))) (node (node (lf 1812062219) (lf 56630151012359) (lf 8389615707) (lf 15033172035)) (node (lf 972878684850667668) (lf 12470512450370236071954) (lf 3506479) (lf 972878684850667668)) (node (lf 126455515504774) (lf 123159933796558) (lf 3539315) (lf 126455515504774)) (node (lf 66524279136309) (lf 7449960495) (lf 13825064990) (lf 66524279136309))) (node (node (lf 113811198713999) (lf 14027399305) (lf 16980541660) (lf 138552290541646)) (node (lf 120409073868947) (lf 14564384919) (lf 3473729) (lf 120409073868947)) (node (lf 11745411214) (lf 133056612294850) (lf 3441023) (lf 11745411214)) (node (lf 32439015923739) (lf 111830139851395719213367346) (lf 16241279011) (lf 32439015923739))) (node (node (lf 12013707411) (lf 1695823) (lf 8658034801) (lf 136354072559706)) (node (lf 6509813785) (lf 123709622493337) (lf 3490139) (lf 6509813785)) (node (lf 63225610002451) (lf 127008761233574) (lf 105563317338136) (lf 63225610002451)) (node (lf 138551351525532) (lf 139104933028083) (lf 136351656640566) (lf 138551351525532)))) (node (node (node (lf 11208302727) (lf 1728707) (lf 113643749955258445950943288) (lf 12885729344)) (node (lf 118209782161559) (lf 132505178579089) (lf 3227941) (lf 136355548954736)) (node (lf 30239724216359) (lf 123709890928797) (lf 3244397) (lf 30239724216359)) (node (lf 93696104730989123407757334) (lf 1925322) (lf 128653330300956) (lf 93696104730989123407757334))) (node (node (lf 13624369291) (lf 7896134315035445444742) (lf 8255332411) (lf 16107724912)) (node (lf 1269787) (lf 5973385299) (lf 3359031) (lf 1269787)) (node (lf 32438747488267) (lf 15101305049) (lf 3424633) (lf 32438747488267)) (node (lf 66524279136297) (lf 62129856946225) (lf 827422) (lf 66524279136297))) (node (node (lf 927837190347636870) (lf 50033081294923) (lf 1056831) (lf 15436791910)) (node (lf 981886983751221386) (lf 972895731106496662) (lf 3293509) (lf 981886983751221386)) (node (lf 35737416622121) (lf 1892455) (lf 83572547584016) (lf 35737416622121)) (node (lf 94905178124557991190806554) (lf 134706483585203) (lf 14362722350) (lf 94905178124557991190806554))) (node (node (lf 12013756563) (lf 12322920480632667160590) (lf 8657969217) (lf 128657893703776)) (node (lf 4362313753) (lf 136903761928345) (lf 3490145) (lf 4362313753)) (node (lf 133602945163411) (lf 66527500754985) (lf 119856968712216) (lf 133602945163411)) (node (lf 4362592287) (lf 138554908754132) (lf 14362820666) (lf 4362592287))))) (node (node (node (node (lf 1138823) (lf 4228309023) (lf 7986896999) (lf 128655343566906)) (node (lf 117108525703317) (lf 53331750412365) (lf 3326211) (lf 15704342629)) (node (lf 4362280977) (lf 12765696388745191309338) (lf 3408231) (lf 4362280977)) (node (lf 7852204085) (lf 136905372803273) (lf 138548666662936) (lf 7852204085))) (node (node (lf 11208417415) (lf 1745091) (lf 136905641107641) (lf 136352327729216)) (node (lf 101715094462613) (lf 8855446076609906966728) (lf 3244331) (lf 101715094462613)) (node (lf 88859811120682653817520134) (lf 9298167940976811278492) (lf 3457393) (lf 88859811120682653817520134)) (node (lf 100617327796375) (lf 13429734148749317144652) (lf 286750) (lf 100617327796375))) (node (node (lf 25840603750411) (lf 7047159881) (lf 70926889558125) (lf 119860592590926)) (node (lf 50029859659795) (lf 14832836821) (lf 3391803) (lf 50029859659795)) (node (lf 1433647) (lf 63229100089443) (lf 3416479) (lf 1433647)) (node (lf 136902151184567) (lf 16175136976) (lf 16643981342) (lf 136902151184567))) (node (node (lf 114358941237384) (lf 1679437) (lf 974911) (lf 16913186940)) (node (lf 10551816850382935736334) (lf 136903762043093) (lf 3457359) (lf 10551816850382935736334)) (node (lf 62126769446929) (lf 128108608643271) (lf 105562780467216) (lf 62126769446929)) (node (lf 1532061) (lf 1099011914909499570) (lf 14362787894) (lf 1532061)))) (node (node (node (lf 1597579) (lf 1581240) (lf 66528440393833) (lf 138550948364346)) (node (lf 30238650343447) (lf 62128917192783) (lf 3514795) (lf 133056342933606)) (node (lf 319523) (lf 68725987057755) (lf 3539303) (lf 319523)) (node (lf 65424767508531) (lf 1925227) (lf 102265050841116) (lf 65424767508531))) (node (node (lf 110511187435657) (lf 116561924391106) (lf 136904768684216) (lf 1753283)) (node (lf 119309428007049) (lf 1728595) (lf 3408175) (lf 119309428007049)) (node (lf 127005875298439) (lf 1794263) (lf 3391859) (lf 127005875298439)) (node (lf 100617260679318) (lf 7584210991) (lf 12885426206) (lf 100617260679318))) (node (node (lf 43433863667727) (lf 13490512009) (lf 14020102025499227619420) (lf 131955220676686)) (node (lf 50031738707987) (lf 16443416725) (lf 3522875) (lf 50031738707987)) (node (lf 91277957943850287122137102) (lf 133606435250403) (lf 3359103) (lf 91277957943850287122137102)) (node (lf 136352328261814) (lf 16175136976) (lf 14630469667) (lf 136352328261814))) (node (node (lf 5570224147) (lf 14832738507) (lf 8658067569) (lf 128657491050586)) (node (lf 6509813789) (lf 119311441666201) (lf 3359067) (lf 6509813789)) (node (lf 63225878454323) (lf 127558852821190) (lf 85772107743256) (lf 63225878454323)) (node (lf 2072769) (lf 66528306159669) (lf 128655075131446) (lf 2072769)))) (node (node (node (lf 2617434119) (lf 811075) (lf 66528306077785) (lf 14362869824)) (node (lf 118207768879251) (lf 132505178595473) (lf 3490079) (lf 133056611369066)) (node (lf 434217) (lf 68725718605853) (lf 3457387) (lf 434217)) (node (lf 65424633159703) (lf 109412288176132714901618730) (lf 14362574876) (lf 65424633159703))) (node (node (lf 2885902347) (lf 12027736542807803314182) (lf 8389615675) (lf 15033983072)) (node (lf 7969822186296669536392) (lf 133605092925651) (lf 3522863) (lf 7969822186296669536392)) (node (lf 126456052375686) (lf 1843297) (lf 3252619) (lf 126456052375686)) (node (lf 35737953558569) (lf 7449927759) (lf 1753118) (lf 35737953558569))) (node (node (lf 927820697673220230) (lf 15638143177) (lf 1056891) (lf 14631485530)) (node (lf 981870491076804746) (lf 14430134471) (lf 3522881) (lf 981870491076804746)) (node (lf 1433742) (lf 827491) (lf 3473791) (lf 1433742)) (node (lf 11585104751532957909034) (lf 111830139851395168316571698) (lf 100067235512366) (lf 11585104751532957909034))) (node (node (lf 10403111059) (lf 12322920481182758551622) (lf 8658034785) (lf 138553095848026)) (node (lf 4362330129) (lf 136903762026649) (lf 3539291) (lf 4362330129)) (node (lf 92487031301390908245950482) (lf 1908841) (lf 13087473688) (lf 92487031301390908245950482)) (node (lf 4362592315) (lf 136905641320661) (lf 138550679928886) (lf 4362592315)))) (node (node (node (lf 13355786375) (lf 1859779) (lf 113643749955258445950812216) (lf 126456722931776)) (node (lf 118209782145171) (lf 132506252353737) (lf 3309861) (lf 138554572243056)) (node (lf 56628540153895) (lf 139103322218701) (lf 3309933) (lf 56628540153895)) (node (lf 93696104730988573316399126) (lf 15772434634) (lf 131951865233436) (lf 93696104730988573316399126))) (node (node (lf 111061010333835) (lf 8486430125394151096454) (lf 8255266907) (lf 16241279043)) (node (lf 32437673631771) (lf 6241853525) (lf 3408183) (lf 32437673631771)) (node (lf 58827831894059) (lf 15101305041) (lf 3449251) (lf 58827831894059)) (node (lf 66524279136281) (lf 111225898279995991999184976) (lf 15435874334) (lf 66524279136281))) (node (node (lf 114908697059465) (lf 58829979639883) (lf 1007735) (lf 15705227370)) (node (lf 1286173) (lf 1777753) (lf 3342661) (lf 1286173)) (node (lf 26941189333009) (lf 65427854876743) (lf 85771570872336) (lf 26941189333009)) (node (lf 12550815898) (lf 133605898215603) (lf 123156980039726) (lf 12550815898))) (node (node (lf 14161240211) (lf 14027448523) (lf 8657838145) (lf 131956428636256)) (node (lf 6509797401) (lf 8265118743802991411352) (lf 3514795) (lf 6509797401)) (node (lf 133603213598867) (lf 66528037642281) (lf 123155503644696) (lf 133603213598867)) (node (lf 4228341815) (lf 138555110105300) (lf 119859250413626) (lf 4228341815))))) (node (node (node (node (lf 1204359) (lf 4228243487) (lf 7986896951) (lf 131953878499386)) (node (lf 116558434312338) (lf 62127843434573) (lf 3350935) (lf 16241279077)) (node (lf 6509764625) (lf 12765696388194831515674) (lf 3424615) (lf 6509764625)) (node (lf 1499191) (lf 131957033582792) (lf 10469228572) (lf 1499191))) (node (node (lf 13356032135) (lf 1679561) (lf 136905574121688) (lf 138551351017536)) (node (lf 119307280507017) (lf 8265082710607389065360) (lf 3309867) (lf 119307280507017)) (node (lf 100617059360903) (lf 1843419) (lf 3482023) (lf 100617059360903)) (node (lf 101167352135846) (lf 7584211051) (lf 11677319198) (lf 101167352135846))) (node (node (lf 43433863536651) (lf 14027399367) (lf 68727329366109) (lf 123159127523406)) (node (lf 32437673615371) (lf 16443449557) (lf 3440955) (lf 32437673615371)) (node (lf 61026049810471) (lf 106993846205060452603936802) (lf 3473789) (lf 61026049810471)) (node (lf 136901614297241) (lf 1974504) (lf 16912449566) (lf 136901614297241))) (node (node (lf 13959831688) (lf 6241787981) (lf 909375) (lf 123159932829786)) (node (lf 2080612377) (lf 119311441764505) (lf 3490127) (lf 2080612377)) (node (lf 1466419) (lf 128108608643239) (lf 113259361976336) (lf 1466419)) (node (lf 2072763) (lf 133605831098546) (lf 119858981978166) (lf 2072763)))) (node (node (node (lf 1597587) (lf 581699) (lf 66528440393817) (lf 12885450816)) (node (lf 30238650327059) (lf 53331750412305) (lf 3547567) (lf 136354877866086)) (node (lf 352291) (lf 53332555816989) (lf 3342697) (lf 352291)) (node (lf 65424767508519) (lf 59930565173291) (lf 105563585773596) (lf 65424767508519))) (node (node (lf 109960827576454) (lf 1630279) (lf 8389615731) (lf 14630469699)) (node (lf 828746454143238280) (lf 63228026200147) (lf 3440943) (lf 828746454143238280)) (node (lf 100067236438150) (lf 1794255) (lf 3424627) (lf 100067236438150)) (node (lf 1515577) (lf 7449960551) (lf 548894) (lf 1515577))) (node (node (lf 96216999387275) (lf 14564335817) (lf 14020102025499227553884) (lf 133054732320846)) (node (lf 50031738707979) (lf 14564384979) (lf 3350935) (lf 50031738707979)) (node (lf 91277957943849737030778894) (lf 128658297348290) (lf 3383707) (lf 91277957943849737030778894)) (node (lf 136352328261784) (lf 1990771) (lf 15033172003) (lf 136352328261784))) (node (node (lf 3422773267) (lf 14832771277) (lf 8658067553) (lf 131956025983066)) (node (lf 2080579601) (lf 136903762043033) (lf 3391835) (lf 2080579601)) (node (lf 32439284424723) (lf 127558852821158) (lf 10200793112) (lf 32439284424723)) (node (lf 16980123805) (lf 68727597867093) (lf 131953610063926) (lf 16980123805)))) (node (node (node (lf 4764917767) (lf 1630403) (lf 66528305946681) (lf 119859653066816)) (node (lf 100615582834823) (lf 132506252353741) (lf 3522847) (lf 136355146301546)) (node (lf 1315106070263562274) (lf 68725987057693) (lf 3506539) (lf 1315106070263562274)) (node (lf 93696104730989123407855654) (lf 15772434634) (lf 119857237147676) (lf 93696104730989123407855654))) (node (node (lf 10403045515) (lf 127008023060679) (lf 8255332459) (lf 15704342595)) (node (lf 972878684850667656) (lf 133605092909203) (lf 3162419) (lf 972878684850667656)) (node (lf 3288670247) (lf 6510321753) (lf 3375481) (lf 3288670247)) (node (lf 35737953558553) (lf 7449927727) (lf 14630469662) (lf 35737953558553))) (node (node (lf 927837190414786698) (lf 15638012041) (lf 1056887) (lf 15034138720)) (node (lf 981886983818403986) (lf 14430134423) (lf 3547567) (lf 981886983818403986)) (node (lf 11745411214) (lf 860261) (lf 3506559) (lf 11745411214)) (node (lf 11585104751532957909018) (lf 134706483716307) (lf 102266258800686) (lf 11585104751532957909018))) (node (node (lf 12013723795) (lf 12322920481182758551566) (lf 8658034753) (lf 15033213024)) (node (lf 6509813777) (lf 123709622395033) (lf 3318163) (lf 6509813777)) (node (lf 102816619585683) (lf 66528037642343) (lf 113259898847256) (lf 102816619585683)) (node (lf 4362592311) (lf 139104664576213) (lf 105565599039546) (lf 4362592311)))) (node (node (node (lf 10134610055) (lf 11953940565911115726914) (lf 113643749955258445145505848) (lf 128655746220096)) (node (lf 118209782145159) (lf 123709085524113) (lf 3326245) (lf 136355683172466)) (node (lf 30239724199943) (lf 123709890863261) (lf 3342701) (lf 30239724199943)) (node (lf 101717107957927) (lf 68727060930667) (lf 133051376877596) (lf 101717107957927))) (node (node (lf 1171471) (lf 5436416071) (lf 8255266875) (lf 16644595832)) (node (lf 50029859676187) (lf 14564368595) (lf 3424567) (lf 50029859676187)) (node (lf 58827026554891) (lf 15101272273) (lf 3187075) (lf 58827026554891)) (node (lf 66524816023605) (lf 111225898279995991999184944) (lf 15704342558) (lf 66524816023605))) (node (node (lf 9731948680) (lf 50033081278475) (lf 1007727) (lf 16107880560)) (node (lf 120956816408724) (lf 66526963769429) (lf 3342663) (lf 120956816408724)) (node (lf 35737416622097) (lf 108203214782563847118798918) (lf 9663922192) (lf 35737416622097)) (node (lf 1581243) (lf 134156727894226) (lf 102266795671606) (lf 1581243))) (node (node (lf 14161436819) (lf 114912858300559) (lf 3162371) (lf 133055940280416)) (node (lf 4362313745) (lf 1794139) (lf 3162467) (lf 4362313745)) (node (lf 102266796662930) (lf 108807751488355205353373736) (lf 126454038577176) (lf 102266796662930)) (node (lf 4228341807) (lf 8121147507) (lf 123157785346106) (lf 4228341807))))) (node (node (node (node (lf 1597575) (lf 8657575993) (lf 7986798647) (lf 133053390143546)) (node (lf 116558702747794) (lf 53331750412361) (lf 3449251) (lf 128658296356966)) (node (lf 6510092313) (lf 14698569931) (lf 3457383) (lf 6510092313)) (node (lf 31339772796967) (lf 136355080093896) (lf 95667980976156) (lf 31339772796967))) (node (node (lf 7305658333200028598407) (lf 1745097) (lf 136905574121656) (lf 13826023502)) (node (lf 101715094446217) (lf 8855446076609906966672) (lf 3326251) (lf 101715094446217)) (node (lf 127005875364007) (lf 1843415) (lf 3506545) (lf 127005875364007)) (node (lf 101167352135830) (lf 7584211047) (lf 12214255646) (lf 101167352135830))) (node (node (lf 25840603750407) (lf 14564270279) (lf 114852675792889672658419804) (lf 126457662455886)) (node (lf 50029859659787) (lf 14564368533) (lf 3473723) (lf 50029859659787)) (node (lf 91277957943850287122169894) (lf 106994141352965631956762658) (lf 3506557) (lf 91277957943850287122169894)) (node (lf 136902151184537) (lf 1974480) (lf 12885426211) (lf 136902151184537))) (node (node (lf 1204243) (lf 7315628109) (lf 14093889000144529899582) (lf 14630559834)) (node (lf 2080612369) (lf 136904298930391) (lf 3539279) (lf 2080612369)) (node (lf 32439284441139) (lf 128108608413863) (lf 14362476560) (lf 32439284441139)) (node (lf 16980074653) (lf 2007157) (lf 123157516910646) (lf 16980074653)))) (node (node (node (lf 106662426919046) (lf 614467) (lf 66528440393785) (lf 13087801408)) (node (lf 30238650327047) (lf 132505178595533) (lf 3383707) (lf 138553901154406)) (node (lf 417827) (lf 68725718605909) (lf 3359083) (lf 417827)) (node (lf 30239992635415) (lf 109412288176133265261609034) (lf 10469531676) (lf 30239992635415))) (node (node (lf 109961364447366) (lf 56630151028807) (lf 8389615723) (lf 14631329882)) (node (lf 972861642219094152) (lf 63228026183699) (lf 3457327) (lf 972861642219094152)) (node (lf 126456052433063) (lf 1761487) (lf 3473779) (lf 126456052433063)) (node (lf 35737953558581) (lf 7449960527) (lf 1597470) (lf 35737953558581))) (node (node (lf 96216999387271) (lf 15638077641) (lf 16980549853) (lf 136353267253326)) (node (lf 102814874558603) (lf 14564384967) (lf 3375425) (lf 102814874558603)) (node (lf 1433766) (lf 133056343859394) (lf 3408255) (lf 1433766)) (node (lf 1531963) (lf 64329148555347) (lf 15704342563) (lf 1531963))) (node (node (lf 5570453523) (lf 120960239378634) (lf 8658067521) (lf 133055537627226)) (node (lf 4362330137) (lf 136904298930389) (lf 3473755) (lf 4362330137)) (node (lf 63225878470707) (lf 127558852591782) (lf 100065759117336) (lf 63225878470707)) (node (lf 2072733) (lf 68727597867061) (lf 133053121708086) (lf 2072733)))) (node (node (node (lf 9597689991) (lf 1663171) (lf 113643749955258445950943320) (lf 123158187999296)) (node (lf 118207768879239) (lf 123709085556881) (lf 3178789) (lf 138554169589866)) (node (lf 1368103) (lf 139103322218709) (lf 3539307) (lf 1368103)) (node (lf 93696104730989123407855638) (lf 1925346) (lf 123155772080156) (lf 93696104730989123407855638))) (node (node (lf 13624270987) (lf 127008023044231) (lf 8255332443) (lf 15705071722)) (node (lf 972878684850651272) (lf 1744981) (lf 3309875) (lf 972878684850651272)) (node (lf 3825541159) (lf 12987084341976316444752) (lf 3408249) (lf 3825541159)) (node (lf 66524816023607) (lf 7449731119) (lf 15033171998) (lf 66524816023607))) (node (node (lf 927837190414786694) (lf 1663051) (lf 1056879) (lf 1753189)) (node (lf 981886983818403978) (lf 14430036119) (lf 3178821) (lf 981886983818403978)) (node (lf 11745411214) (lf 893029) (lf 3539327) (lf 11745411214)) (node (lf 11585104751532957843482) (lf 134706483716275) (lf 105564793733166) (lf 11585104751532957843482))) (node (node (lf 14161207443) (lf 12322920481182758518798) (lf 8657969249) (lf 126458870415456)) (node (lf 6510092319) (lf 136904298930329) (lf 3375457) (lf 6510092319)) (node (lf 133603213631667) (lf 66527500755017) (lf 14362542104) (lf 133603213631667)) (node (lf 4362592303) (lf 136355885498580) (lf 113262180548666) (lf 4362592303)))) (node (node (node (lf 11208351879) (lf 1646787) (lf 136905641238745) (lf 131954281152576)) (node (lf 963853893275631750) (lf 132505178546321) (lf 3227943) (lf 138554706460786)) (node (lf 56628540203047) (lf 9298167940976811344076) (lf 3375473) (lf 56628540203047)) (node (lf 101717107957911) (lf 68726792478797) (lf 136349911810076) (lf 101717107957911))) (node (node (lf 25840603766799) (lf 5973286983) (lf 8255135803) (lf 16913031292)) (node (lf 50031738724379) (lf 14832804051) (lf 3522871) (lf 50031738724379)) (node (lf 10994736874783047434250) (lf 123709823844560) (lf 3375485) (lf 10994736874783047434250)) (node (lf 66524816023593) (lf 111225898279995991998988336) (lf 16107044894) (lf 66524816023593))) (node (node (lf 114358941237384) (lf 129207314800843) (lf 1007679) (lf 16242098290)) (node (lf 2080595991) (lf 66526963769417) (lf 3359055) (lf 2080595991)) (node (lf 62126769446959) (lf 108203214782563847118798886) (lf 100065222246416) (lf 62126769446959)) (node (lf 12953542813) (lf 134156727894194) (lf 105565330604086) (lf 12953542813))) (node (node (lf 7748434236364146507923) (lf 14027448463) (lf 3187075) (lf 136354475212896)) (node (lf 6509797393) (lf 12765696388745191374922) (lf 3309923) (lf 6509797393)) (node (lf 133053390700723) (lf 136905372803303) (lf 131951596797976) (lf 133053390700723)) (node (lf 4228341791) (lf 8121147495) (lf 12483076154) (lf 4228341791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8e1d383a90c8d 0xd72126c24d0455 0x3dc2df46a587fe 0x1aa607b85ba8d4f) (w 0x1aae33b83750cfd 0x134a356c0f70b85 0x14ec29c44d3891a 0x12a62a684a88a73)) (q (w 0x1abe0fb81f50ba5 0x105e1ba83ff082d 0x1ac6247854b08cd 0x152a359c54d09ed) (w 0x153426046b58a9a 0x1ade24485068983 0x1ad429a46b986c2 0x105c1d384670d6b))) (q (q (w 0x3dc2de441787fe 0x1af6134824c8d77 0x152c35fc54d0a3d 0x1b0e24684948d83) (w 0x155a2aac55508cd 0x125624a8467091a 0x16aa362c089034d 0x17ea363c5df0406)) (q (w 0x1962364c43b087a 0x178a365c66107fe 0x17a2366c6610802 0x1a32367c3ff0802) (w 0x1b3e36785f1080e 0x15a2368c13b0291 0x3a369c0f701e6 0x14f425a46d582f6)))) (q (q (q (w 0x12d608a8173092e 0x8aa36bc1b70329 0xa3e122823b051e 0x1b661ce83c50cd9) (w 0x1b6e0a980370731 0x10aa36ec12706d9 0xfc41f046df85da 0x18940ef860a8dc3)) (q (w 0x7b40f385f48dc7 0x18ac00746e38dc6 0x123e247853e8dcb 0x138a373c4fb09f1) (w 0x13ec27244e38a4a 0x12f2374c4b109cb 0x7ec2d44487890e 0x13ae2a684ea897b))) (q (q (w 0x10c430546eb89ee 0x122c26446ed8bf6 0x1bc62a184c28ddf 0x1bbc27846f38922) (w 0x1bd623786808ddf 0x14fa317c62f001d 0x18fc00746f789d6 0x1bee307800e8df3)) (q (w 0x136a37ec633001d 0x1bfe24e821d090a 0x8aa2a8c55108cd 0x53a18bc31b062e) (w 0xca4320431b824e 0x1c0e24484ae8e03 0x35606b800901a9 0x178206bc54d0971))))) (q (q (q (q (w 0x16aa25cc64f0802 0x154a382c1f303fe 0x119c25787078a4a 0x123425944af8296) (w 0x178c0db86608967 0x150c2a047098c26 0x122e24584928e17 0x19fa249c2ed0851)) (q (w 0x1c362f38617036e 0x112a387c1dd0bb9 0x135c10e4711885a 0xba417b86cc8e27) (w 0x169c20085c28e2b 0x454242849c8e2f 0x12760fa85a6890b 0xbdc38cc3f10851))) (q (q (w 0x1c7610085d68e37 0x1c7e31183fd0c41 0x1c862ef84010c45 0x1c8e2f384010cfd) (w 0x75425dc6f10975 0x1c9e1f883de8e4b 0x137a394c34b072d 0x1cb627b872b8a9a)) (q (w 0x1092276c54309d9 0xdfc2df472f87e2 0x1cc62db85bb08ee 0x1cce32e837f0cb1) (w 0x1cd623684690cfd 0x1cde2db84730b85 0x1ce623884770cfd 0x1cee30b84730c45)))) (q (q (q (w 0x1cec23d84750cfd 0x1cf60f586808e77 0x19aa39fc1c10415 0x1b263648603087e) (w 0x17562d281ff0ba9 0x175410281fd0b51 0x1d0609381568bab 0x1d0e2dd83b30b61)) (q (w 0x1d162d883af0b79 0x1d1e31183750c3d 0x1d262eb83b70c21 0x1d2e2d581f70b49) (w 0x1d2c0fc82050bad 0x19041d986588e97 0x189e313800e8e9b 0x1d3e2e083430b79))) (q (q (w 0xe1a3a8c3430cf1 0x1d4e1e383c5049e 0x1a623aac4030cbd 0x1ce639c867b08e6) (w 0x1d5e0488175034d 0x1992244c4890a45 0x148e2cb86810626 0x75a3acc54d0a1d)) (q (w 0x14ec296475b8276 0x143a3aec4c50a5b 0x1534294450f8d7e 0x1d7e3ac853e8a9b) (w 0x14da247c48f0a51 0x14f423e45298e16 0x45400084970a6f 0x15a209ec13d0ec3)))))) (q (q (q (q (q (w 0xb8420d476381ce 0x1d961f485c285c3 0x5323b3c5430a55 0x150c28147698276) (w 0x1d942e2452b8a56 0x11fc23e80008ecb 0x11fe385852088fb 0x130e26185430955)) (q (w 0x1486225875f0725 0x16123afc0e50af5 0x47c0a6476b81f6 0x123624684ca8edb) (w 0x14fa0ddc1bb05c1 0x76c2fe42e18982 0xf42265c16502de 0x1afc26f476f87ce))) (q (q (w 0x12ee25d819489bf 0x165a0dbc1b70b55 0x3fc2ae46bf81ca 0x3b42b440ff8b0a) (w 0x149428947718b6e 0x7523bac4c70ee7 0x4ec1c8477782de 0xe443ba81d68ef3)) (q (w 0x14462a185108723 0x13a23bac48d03a5 0x1132274c4d70a7a 0xe741df477b873a) (w 0x141629d8504877f 0xf0a29dc2c30455 0x4ec2fa4387870e 0x1dfe15f822a8efb)))) (q (q (q (w 0x10923c0c3f90849 0x4c40d54783870a 0x429b84d68f0b 0x5b43b04537843a) (w 0xa6c115478782ce 0x1e260bb81aa8537 0x4523c5c17703b5 0x11ec31246ff8dfe)) (q (w 0x8a4191478d88da 0x13ec29343218642 0x149e16483dc8647 0xf920ddc4010375) (w 0x1ad420d478f82ee 0xff41f486b588ce 0xbfc276854e8f23 0x11b418582ff88ce))) (q (q (w 0x96412e85368f27 0x9d439683368a6f 0xe3a396c3a90516 0x1e5621783a5073a) (w 0x92e00d824b005d 0x8aa3cbc37f0791 0xa6a178c2f505e2 0x2f41814295852a)) (q (w 0x13ba05ec43b04b6 0xba14dc5130a4a 0xbd60328061002e 0x144e218830b0605) (w 0x1762191c32309f1 0xa2c1dd44f9864e 0x1e662a784668a4b 0x15062a085430a9d))))) (q (q (q (q (w 0x153e223854388ce 0x174a26dc4db0439 0x1c1c28345d38406 0x1acc19b450788ce) (w 0x1504226454b8a96 0x12342ab454188ce 0x1c1e23381d90d67 0x155c25fc4d5097d)) (q (w 0xcda26ac467032e 0x82a191c3bb0646 0x8c098479b835a 0x176a3cec1a5034e) (w 0x1b0423345db89f2 0x13f429e84d68d83 0x11fc22344d7843a 0x9411c479f8776))) (q (q (w 0x10923d0c36b06da 0xfc422847a386fe 0x1e9e06481d88f4b 0xc0a3d4c1c70415) (w 0x136410e47ab8192 0x1eb61fd83dc89b3 0x119a3d7c299078d 0x9ac1cc454b8a96)) (q (w 0x876274821c8f63 0x119a274c4fb09e1 0x1692278c1d50d66 0xc5c22844fb8ba6) (w 0x69c01181a4862f 0x76c01c82608ba7 0x86c1a740398732 0x1ace0388086869f)))) (q (q (q (w 0x98211cc2150471 0x85411d4261842e 0x1af610b86bc8477 0x8ca09fc10d027d) (w 0x4340a04233841a 0xdf61aa837c8283 0xe8a0b9c10f02e5 0x84415843a386ae)) (q (w 0x48e08581228563 0xd1a090c10b0241 0x4441a243478222 0xd260888348868b) (w 0x1cda387c1c10e1d 0x11cc0dd47318e62 0xa3e10a828e8377 0x1b5a0f9c1f30411))) (q (q (w 0x43c25a41f583ea 0x12d6219875a821f 0x1e4a36bc4770e59 0x43409e472d8862) (w 0x4f61078536821b 0x2107c4770645 0x120c00043238902 0x120624b81148003)) (q (w 0x452241c4990229 0x155c23341158936 0x119e2a98466892f 0x127a24cc53d09f9) (w 0x14cc241449b8a66 0xc8e27a83228907 0x129a24fc4f509b1 0x133400044a7899a))))))) (q (q (q (q (q (q (w 0xd1e10983468003 0xd221a2c2130689 0xd4c1a343498426 0xd161a98344868f) (w 0xd321a4c3530691 0x86c007434d8436 0x13662d7800e899b 0x3a27ac639001d)) (q (w 0x11bc0f944fd8c6e 0x7d620081f483e7 0x4c225ac1fd0969 0xde437f45338032) (w 0x1ac4267437786ee 0x14f608b81a88a6f 0xf92293c2bf0a4d 0xc0a2a9c3df0582))) (q (q (w 0xfcc3d145578dee 0x18e618980bc8c6f 0x112239bc3fb07c1 0xa6c182447f88fe) (w 0x1e4e15583e08eb7 0x18da2a0c39d0a81 0xabc09e47b385de 0xabe29f844a827b)) (q (w 0x1b123dac01f001d 0x127c28d46c582ca 0xe8437f449f8746 0x1b0636083ba8a37) (w 0x114237fc39d0775 0xa041e343f787ee 0x87610e82b08f6f 0xac61d7825b05fd)))) (q (q (q (w 0x152a17fc6e7066d 0xf122a5c3a90516 0x95c1cc47b986e6 0xff421b85548f77) (w 0x1e6438587108f7b 0xfa438847bf87d2 0x146628c83a28e23 0x3ac2eb81e90b0d)) (q (w 0xdaa2c3c5a501ee 0x93c1e24235846a 0x6402f47c1878e 0x1f161a583948f87) (w 0xfd61fa82b307b9 0x1f1e1b8824906d9 0x1f260b081bf03e5 0x146c0df81610411))) (q (q (w 0x113422583ef07da 0xa141d083ba8f97 0xe860bb81a4850b 0x4b22c3c5870bb5) (w 0x176e1b6836b004a 0x1e8211ac3810469 0x8aa123c36b048e 0x932179c2f905e6)) (q (w 0x1e02126c2c304da 0x10aa17cc2270706 0xdcc1b54381838e 0x1f3612b83948f03) (w 0x6a4160836705b1 0x71404c842b0852 0x1f3e15582d88583 0xf0a09ec2ad0279))))) (q (q (q (q (w 0x70c10542ad852a 0xa2c1ce820e8fa3 0x135e26b8346841f 0x1e7237fc28b0dfd) (w 0xdfc09847d382ee 0x10ac0e285da8fab 0x1f5e0b084848bb7 0x46e1bc811b06bd)) (q (w 0xc0a29dc26b0a75 0x4523ecc55509d2 0xfcc1ee47db8366 0x5dc39b47dd8566) (w 0x9ae135877e8fbf 0x75a3bfc37f0bb5 0x5940d247e18dde 0x1f9627285148fc7))) (q (q (w 0xfe23f3c48d03ad 0x1fae21387e9858a 0x146e1f783ed0a35 0x3a386c70d0831) (w 0x7ca03bc02300ee 0xe941df45378a6e 0x1dee217877a877f 0x1fb606080c50001)) (q (w 0x1eaa3f7c1590901 0x31c19147ab887e 0xc6411547f18186 0xd043c047f3863a) (w 0xb1415e83dc8f03 0x1fd607b85a6858b 0xab23fbc32d0bc1 0x95417a47f985de)))) (q (q (q (w 0x2fc25a42f580ca 0x165c07485b68ff7 0x12d4170877a8ffb 0x1ffe0b783d0896b) (w 0x165a295c52b07a1 0x1d4007480181d2 0x20160be83e49007 0xdc2403c1270351)) (q (w 0x40c2b4412d825a 0x12ee25d81d48207 0xef2404c4c303a5 0x10a41b983e708fe) (w 0x5bc0ca43bd8856 0x84c1a9876088ff 0x133c06b81948427 0x7c010837086a7))) (q (q (w 0x74c08b87e29017 0x1f8e259848d028e 0x74a294c5290891 0x4c20fdc1fb02ce) (w 0x7940be480d86ce 0xfc41ef83dd00fa 0x104025855c901f 0x16c401f85648083)) (q (w 0x3ec2c6403f8082 0x16c407b86108083 0x1c742ef45658c8a 0x94c1c246af8d5e) (w 0x81410085a684a7 0x16ac07a85628403 0x2ec2c842058c2e 0x9d238ec5f70b62)))))) (q (q (q (q (q (w 0x4042c248118516 0x149623b85249027 0x16aa3bac775092d 0x1c3a40ac6110096) (w 0x169a387c20303fe 0x77438784bd897a 0x96c36b470f8382 0x53c01a87b48daf)) (q (w 0x7fc2ee47b582a6 0x12f625e88178406 0x1272100c20109f5 0x16da24ec6c703f2) (w 0x3f42c244fb8212 0x155c3bd46c783c6 0x206622f845904b6 0xe41a782290fbd))) (q (q (w 0xc4c40c85bd072e 0x2e4068807b0b6a 0x13640f1858503b6 0x1574028804d0b62) (w 0x4940a985af0d8e 0xe62e2814f024e 0xe4363c7530b7d 0x53c093819d03ca)) (q (w 0x14a420c40398b52 0x14a6231845f08b2 0x1d2c38280390b55 0xe6387849d038a) (w 0x1c143efc1e50be9 0x2066387803903f2 0x14a61ce83750a51 0xfa429487530c3d)))) (q (q (q (w 0x14a60fc861b0c46 0x206e1ef855307f5 0xe2c1a685290c42 0x14a60fc8625035a) (w 0xc4c1f385570895 0x1ec30a83e10aaf 0x1ed412b834f01a2 0x14a430e8399072e)) (q (w 0x49c0ce81db0172 0x1894307845f08b2 0x78c2c6814f03f2 0xe40fc85f51032) (w 0x1c143a5849d038a 0xb405740398e1e 0x20660ce81ca8a53 0xdc23e3c7c70471))) (q (q (w 0xc342d0481d845a 0x4940ab481f8616 0x121428083469043 0x9ce12d82729047) (w 0x19ca412c1250355 0x207e40f8595062a 0x15bc387c70f0415 0x1c3c2b64827893a)) (q (w 0x209e24e88270406 0x148a3c9c3e70f25 0x3944134523903e 0x12740ef82030b12) (w 0x207e0ee849c8407 0x552413c39d0b79 0x3a0aac80b0252 0x16bc0a9804f009a))))) (q (q (q (q (w 0xd4e1a982089053 0xa5e14b829d0455 0x3441f085570b69 0x1ed403d85850b8a) (w 0x76c0f181e50172 0x10a2068c5af02ee 0xf02129c42704a6 0x89415445578756)) (q (w 0x8a415242a7854e 0xa961eb834e8453 0xf12154c1010b6d 0x3f42ae482b86fe) (w 0x7ac2d581ef0b0a 0x3f415082a881fb 0x7bc0f585850b56 0x15b408385aa81fb))) (q (q (w 0x416082856c8553 0x17023b5c76b0ad9 0x96c18143e387c6 0x20be14f822a905b) (w 0x1b02418c37f0b75 0x5ca360c46b073a 0x128425b81230226 0x75c008806d0646)) (q (w 0x13040a3814903a6 0x10f410484cf0952 0x75a008c13b0762 0x12a426081490062) (w 0x10f41048011099e 0x16d2008c13b0762 0x10cc23340318616 0x3f607e83c680db)))) (q (q (q (w 0x1cd434084730d41 0x1e3437a86168227 0xd0c35c84668247 0x2fc3ec4173886a) (w 0x93c1c444a183fa 0xf6403e81808713 0x1ae612d8696896f 0x112237ac51f0775)) (q (w 0x1d40c0448f891e 0x1d4a39ac1a9034a 0x20c23c6c14f024e 0x1f662d38717080e) (w 0x20c62dd87290b81 0x1572419c3ff07fa 0x1b4227dc6d309f6 0x86c1a846d18762))) (q (q (w 0x1de10c807686a3 0x812101c203102d 0x85c29d420589f6 0x9ae10c826a8a77) (w 0x14921dfc46b077d 0x10cc0fd45258752 0x1b4e234871083f7 0x2092388c46b0ef5)) (q (w 0xea4142477b813a 0x46e200811a850b 0x84a408c3a91021 0x84410e41118222) (w 0x87623b86fe8427 0x105a25ac46b0969 0x11a43c8441788e2 0x1e46235879e8dff)))))))) (q (q (q (q (q (q (q (w 0xac22a5c4770a95 0xb8c16042b18876 0x146e1ab851a8583 0x1b021aac35506ed) (w 0xeb40b94377874a 0x128621f84a082e7 0x1f8a1dec46b0779 0xc02b41fd83fa)) (q (w 0x11ac142405580aa 0x8761d7821c80af 0x83a142c42d0dfd 0x10bc1bb420f875e) (w 0x5ce201817286ef 0x1b0634080eb0b41 0x98237fc37506b9 0x14098479f84d2))) (q (q (w 0x49c12941818302 0x16dc19285b48fc7 0x209604d85b2902f 0x16dc07d81e90b09) (w 0xe42b685b3064e 0x1c1410581ff0e0a 0x7fe092800e81f7 0xdc2382c32f0b65)) (q (w 0x96c18247c78f8e 0x197c1f48662906b 0x20e612d8392906f 0x20ee07d81dd0b51) (w 0x82c10181c30f19 0x1e3612a802e8407 0x69a101c2031075 0x7742ea483d8132)))) (q (q (q (w 0x5dc40d42038406 0xa6e14d83928bab 0x12f241fc3750831 0x7742d54841903e) (w 0x16dc07d85a90202 0xefe24483be9087 0x161407d81e30b51 0x8c0d348439086)) (q (w 0x13621d0c1770742 0x201c3a0801d006e 0xe5c12b80d1069e 0x16a422f84590732) (w 0x7743a540d181f6 0x1d0607d85a908b3 0x207c2d44807829e 0x3e42c2481f81f6))) (q (q (w 0x15b407d85a903c6 0x3e641d85ab0072 0x1e003800b09b1 0x7600f801d0351) (w 0x15b617382f7013d 0x20ee07d81e50b51 0x27c0d381770fd1 0x109c42182e705ee)) (q (w 0x207c07c80fb0b52 0x5dc1fc409f9076 0x76c01a8152884f 0x27c1d087ea8fd3) (w 0x207c07c80fb0b52 0x80c3a5409f9076 0x201c092812b04a6 0x27c40f80f9083e))))) (q (q (q (q (w 0x6a42b688428743 0xe861d0881f01f2 0xbbc2b6c295078d 0x16ac003882909f6) (w 0xe843a087e30406 0x207c07c809f083e 0x3ec0ed85a8813f 0xbbe0d1814e8407)) (q (w 0x207c00387b50406 0x1d3c295835e800f 0x69c0b281770b82 0x53c00380d1022e) (w 0x16a4232846308be 0x10a41f3837301f6 0x27c215837f0b76 0x2082003c81f01f2))) (q (q (w 0x80e40f80f9003a 0x109c113831b0709 0x20ec07d85a90fd2 0x207c003820309b2) (w 0x10a407c809f0856 0x1e3a080f9013e 0x1c0ba8825034d 0x207c07c80fb0b52)) (q (w 0x76c03981a6800f 0x207c0ba80f900e7 0x136204fc0fb0b52 0x27c0d380230fd2) (w 0x6943a080fb0b52 0x1b1a011c0f9103e 0x14bc35b835f06ea 0x16ec068874f07a2)))) (q (q (q (w 0x1d940a78117024e 0x1194231845f1076 0x27c00385c301f2 0x8c0bb85c102ca) (w 0x1e07d85a9103e 0x8e18a8313102d 0x3ec2d4800708b1 0x27e04d81a6800f)) (q (w 0x346234842d0f7d 0x14fc18087930895 0x10c42aa86b109d2 0x80e1fe80d081f3) (w 0xabe21886b1055d 0x65a18ac7290b79 0x123c1e843a182de 0xcb411c4459885a))) (q (q (w 0x139413c42398656 0x2ec2ca432d8f7a 0x4ec1d8839088bf 0x19921c8c0fb087a) (w 0x75a247c64504b6 0x32422f44fb887a 0xc5e1c1831688bf 0x14ae21c84350c05)) (q (w 0x15da297c4070d15 0x3ec23f46c78116 0x2fc064858488ff 0x9ce1d782728e83) (w 0x15a2363c6c70bc5 0x11fa076c0ed01e2 0x1ba413a474f823e 0xa4c1e441498292)))))) (q (q (q (q (q (w 0x3ec235806c8dd3 0x13c607d84f080db 0x16dc3c9c0ef0af5 0x1a40b6819a8f7f) (w 0xcc09f47e381f6 0x201e07d81d303aa 0x205e332832b0ca9 0x482003c1f9000d)) (q (w 0x82409b8483035e 0x126c28e83a30772 0x99c09f84a3094e 0x74c22581450066) (w 0x134c246853f03aa 0x1164298854d06ae 0x1174232845707a2 0x197a019c10b08c2))) (q (q (w 0x16c016410b880a 0xec4324412184a2 0x11bc29b4137876e 0xc7431582f0828b) (w 0xc0a174c2e90b26 0x42178c43f0fc2 0xffc2318455037a 0x51a0dec3fd0802)) (q (w 0xfbc41143a39012 0x20dc3ff445787d2 0x116633184330cbe 0x101c085834b0cb1) (w 0xff41a5865e88bb 0xd7a231c6610d96 0x96c32944658a0e 0x141e06486528937)))) (q (q (q (w 0x1f2c26d82650775 0xfb411f87d70a36 0x1bfc20c841d07de 0x1adc269870b0a72) (w 0x125c3cc85510912 0xdd4219816100da 0x58640587c680db 0x10a2062c0c508f9)) (q (w 0xba4058423f85ee 0x195206dc0db01ba 0x120c28c426581ee 0x1466077857685d3) (w 0x125a28ec2a1078d 0xc9432945378fce 0x11223f0c0c90dff 0x144a2a1c39d0a86))) (q (q (w 0x95c12f86530192 0x1ffe19486548fcf 0x207e3a6880981ee 0xc44187835506bd) (w 0x13c407c811702ce 0x194c35b80c9029e 0xf7c1a0832508ce 0x196433085c90c52)) (q (w 0x1ca440f80f70caa 0x3ec219846f0b66 0x14d43dc84189043 0x207c41083e70d62) (w 0x11bc21980fb0e52 0x5123dcc6610b66 0x11bc21980fb00da 0xd041a58659074e))))) (q (q (q (q (w 0x1c243dc865d1036 0x172432b86290cc2 0x1b630984410bc6 0x3cc1d3c51d0acd) (w 0x16cc07b86550f73 0x208e17b82649043 0x1094127802b00c9 0x159c2bb82f70f06)) (q (w 0x19740a2816301de 0x10cc2d980f70caa 0xbdc19f482581f6 0x159c2bb8309052e) (w 0x14fc0b180ef0896 0xf9c1f986b1028a 0x18ac07b8655104a 0x16cc237843301f6))) (q (q (w 0x61c40341638cba 0x120c1a084a306be 0x119c24686b7072e 0x11bc21980fb092e) (w 0x10ac1b981af0366 0x6b40da85771046 0x196440f882102c6 0x16cc0a185c90cae)) (q (w 0x178c03687290cb6 0xe5a036c65b0c26 0x178c036816388ba 0x1f9c3ff406d8cb6) (w 0x3240ea84c909d2 0x1d341cd825f0ca6 0x5bc21980fb069e 0x1fb428041878cbe)))) (q (q (q (w 0x75422c8013068a 0x13042a681f50742 0x3ec2e4862901ae 0x5bc08584330882) (w 0xee424f40138cbe 0x112415d824304ce 0x7cc20d84190da6 0x4c26785350a7e)) (q (w 0x18a43308709106e 0x11bc21984410cae 0x178c085865f0c26 0x14c425f847e8027) (w 0x1e841a083d10066 0x1e8c17c832907ce 0xdfc07b86550ff2 0x42c21984410c56))) (q (q (w 0xce1ac865f02de 0xea4121c8090c81 0x196c0c380330cba 0x1ccc1d487008067) (w 0x3dc32a82f70856 0xcc0d681b50aee 0x184c0c383590026 0x1352009c5e30cb6)) (q (w 0xce07d84f101be 0x16cc309846f0866 0x178c32f816f0216 0xf443ae880681bf) (w 0xe5c24183410946 0x99417b842907ce 0x6cc0d781b50aee 0x4c06f81ad0e12))))))) (q (q (q (q (q (q (w 0x184c21985c90cae 0x5bc085865b0b66 0x50c03685e30cbe 0x184c1d782428027) (w 0xb6c184833e80db 0xf9c14b86b50896 0x1ac429f83df0aa6 0xaac0648834830f)) (q (w 0x190419283e50ca6 0x19543cc84ed0652 0x11bc21980fb01ee 0x101c1c5834d0b66) (w 0x1b430985e30cb2 0x8f410942438b66 0xc1413c8275011a 0x1eac188830f0332))) (q (q (w 0x45c01e80c904b6 0x19040a781530ca6 0x138c2768329064a 0x125c2338799097e) (w 0x11bc21980fb0cae 0xab211ec3cd0b66 0x99e1bf825f8f66 0x1d6c1c742ad8c56)) (q (w 0xc9432980c904b6 0xf7c1f083410556 0x8aa15dc39d0866 0xcfc032831d0056) (w 0x1c542b38593052e 0x3bc2bb80f301d2 0xab432e82bb07e6 0x8f436683290c82)))) (q (q (q (w 0x16cc2f1862b04ca 0x1e54192849a847b 0x1d6419483470c82 0x11243eb853f0a02) (w 0xf9c399839d077a 0x99417b84290856 0x1c240d781b50aee 0x90c1ac823d035a)) (q (w 0x172432b83cd00da 0x184c23784330bc6 0x13c211ec0130b66 0x195419282438a0e) (w 0x42c237843301ee 0x19641d6865f02de 0xab62f185b30c26 0x10a439983e70a85))) (q (q (w 0x15dc13282f70856 0x37c0d68709036a 0x42c156835900da 0x178c07d8013047a) (w 0x17e4309846f0866 0x1b432d40138b66 0x37e12185b280db 0x6b40ca8117029d)) (q (w 0x7a42c9423d8416 0x196a156c0eb0487 0x4cc3208729075e 0x159c0a78051009e) (w 0x7a40a9859301ce 0x75c37980e28577 0x39412142f981f6 0x2ec39242438aee))))) (q (q (q (q (w 0x10cc07d8593047a 0x5bc11ec1e90bf2 0x178c23082bb0cbe 0xaee00985b30bf2) (w 0x196c19286390ca5 0x1554320872909d2 0x53c028804f0266 0x17e421980fb02a6)) (q (w 0x11a40f486cd0b26 0xab432a87a90cc2 0x164c07385670576 0x90c2d9801303d2) (w 0x16ca028c0130b66 0x42c0b780e7847a 0x17e42f180510cbe 0x45c0fa40138026))) (q (q (w 0x55433084870f8e 0x7541a58267098a 0xea4064806d0cba 0xc94320874d0ca6) (w 0x18ac07b86550652 0x184c21985e301f6 0x17e400981650b66 0x11f2028c01302fe)) (q (w 0x18dc115406d811e 0x1e5c14c829f05e6 0x37401587f282ab 0x1d403c8071015e) (w 0xc9406f871502fa 0x3a432a85670b26 0x10cc31580f701e6 0x184c237801302ca)))) (q (q (q (w 0x146402885b30bf2 0x39a028c5b30c26 0x3942bb87a90d9a 0x178c2d981e90b26) (w 0x4e028801302ca 0x1eaa028c01f0265 0x1c6c38440e78dde 0x7bc2c9417f835a)) (q (w 0x4c33181f581d2 0x1dda11ec6130b66 0x442121c0fb0872 0x7ac11e411186f6) (w 0x74a009c0130cc6 0xf1211ec1470322 0x184a133c65d0e66 0x1c0214fc5b304ca))) (q (q (w 0xe9c32e42bb876e 0x514179c15f02ba 0x11f21bdc43301f6 0xaec1bd439b8272) (w 0xe8630986cd0e12 0x8f215dc2bb0bb1 0x624071423d81f6 0x5142aa80df0916)) (q (w 0x324237843301f6 0xf221dcc5b30ca6 0xf2632e87330542 0xe461ce825b0721) (w 0x1ccc12f441b8cb6 0x97e32c862b0cba 0x75c3f7808f0735 0x12340b3816d01c6)))))) (q (q (q (q (q (w 0x125c06f83b90916 0x172432b86290aaa 0x324237843301f6 0x178a06fc5b30ca6) (w 0xf2420d816382c6 0x32402580df080e 0xc9419486530c82 0x184c2f180f30ace)) (q (w 0x198c1d082bb0b66 0x4c2fc829f0bb2 0xd84120837c81bf 0x1f8c278424186be) (w 0x3ec24b84bf02da 0x12a4260823c86c3 0x62c0c683a2847b 0x3ec11e84cf03e6))) (q (q (w 0xd2408d418d8866 0x11f4191848109fe 0xdf61a5881a8237 0x46a0dcc1b90ec1) (w 0x59c0e880e3011e 0x6c40dc411b81f6 0x46c0cd8195011e 0x1554245811f06c2)) (q (w 0x15442828497097e 0x66a08dc13901f6 0xe5a070c14d01c2 0x1ccc374419b8682) (w 0x30406241b18cba 0x37c15686548183 0x4640608480818b 0x1c1c0fd80e1023a)))) (q (q (q (w 0x125c24684bf0966 0x16ca060c0fb0866 0x3ec29b40c5818a 0x1f8400982bb0866) (w 0x1b342fc85b3018a 0x386331866108d2 0x1e1c0a5815b0acd 0x6240c7834b030e)) (q (w 0x46c0718659011e 0x18ac2e486570c52 0x4ec32d8139079a 0x125c25985550916) (w 0x10cc278816501f6 0x12c380411b88d2 0x1f842f1811b030f 0x1b6046806c8237))) (q (q (w 0x1984366811b01c1 0xaec2d986630bb2 0x2362fc8013018a 0x61c0a6811f04bd) (w 0x1bc4381879908d6 0x3ec0eb85b3098e 0x16cc3f084330bc6 0x64c381814c81c3)) (q (w 0x3ec0eb82f9098e 0x3840c384330237 0x3862d987e10bc6 0x62627f834906bd) (w 0xbdc1c0832306e6 0x1b1c047818f0cb2 0x122c28280e30e52 0x172431485550aa2))))) (q (q (q (q (w 0x63e32d83cd0bc6 0x140428683490481 0x52c0ad825f090a 0x10241e685c90cae) (w 0x47408c87868327 0x1b407141b98272 0x56c28584810d86 0x172432b86290326)) (q (w 0x19740dc83a70296 0x59c0b6818f08d6 0x3ec2e486570c52 0x4e43f084330bc6) (w 0xfcc2b6415b8276 0x38c36381c7047e 0x11ac264865d0916 0x3ec31584f103aa))) (q (q (w 0x1cca0c9c7e10866 0xe0419183730312 0x38c363808f05ee 0x12c423585050916) (w 0x6e40ad818f095a 0x195c314819302da 0x10cc2f180fb0b92 0x4ec09c87e1079a)) (q (w 0xaec04680e10b66 0x17e433180df018a 0x58c0c380130bb2 0x234070813b0cb6) (w 0xaec2d986630bb2 0x2362fc8013018a 0x195c31484690181 0x42c2d986630b92)))) (q (q (q (w 0x99a070c65f02de 0x131c381814d023e 0x7640c385e301f6 0x198c21980fb0fc2) (w 0x56e2f1816f0b66 0x19840ad846b0181 0x172432b862901c2 0x5bc08585b30cc6)) (q (w 0x1162060c5e30cbe 0x3ec2a8819b0a5a 0x198c234810b0866 0x8fc16583f881c3) (w 0x1b1c17b81c70162 0x7520adc0e30112 0x1f840ad84910de2 0x5bc331843301f6))) (q (q (w 0x38433081870cbe 0x30409d865b0bc6 0x2342ec85b30576 0x37c00985f9018a) (w 0x30616f8336811b 0x3ec1d8813b0ee9 0x37e07d84ba818b 0xd2c1ca827b078d)) (q (w 0xedc32e865b0c82 0x4c2ec83ab0762 0x57c415865c81c3 0x196c09d814702b7) (w 0x203c0b1c0fb0696 0x61e07d84970966 0x3ec11e84cf0411 0x117432d813b02b6))))))))) (q (q (q (q (q (q (q (q (w 0x56e0b2818b0e4e 0x6262f1845d101d 0x159c3d181b1048d 0x57c0ae865d0e66) (w 0x131c381814702c6 0x62432d813b03a6 0x3ec315818702b6 0x56e1f886590bc6)) (q (w 0xa7c0b1c1eb0119 0xd141f583d0830f 0x5f208ac4ff022a 0x10c191418980fa) (w 0xbcc1044043808e 0x11e07d849709a6 0xd4a0c5c3b508ea 0x11a0c7c0fb05e6))) (q (q (w 0x11d40b7865f01c2 0x184c384818b0cb2 0x17640c386610d9a 0x11e2fc85e30026) (w 0xc8c08a87290cbd 0x7540e980690272 0x35c260854d032e 0x196c1798209099e)) (q (w 0x3ec2e486570c52 0x46408e818b0cb2 0x11c0628475031e 0x1b34309870908ea) (w 0x4c2ec81870cc2 0x16ca023c5f90bc6 0x125407140698fc2 0x58c02340d78b66)))) (q (q (q (w 0x1b60368480808f 0x1b2070c3410edd 0x18a438380d70272 0xedc07d85c90cae) (w 0x1b632085b30096 0x10941b9846502b5 0x14641f880fb05ee 0x6e429b41158b66)) (q (w 0x172432b8629022a 0x16cc3f085e301f6 0x4560b287270682 0x454203819102b5) (w 0xc5c21241158bc6 0x4761f8862b05ee 0x45423c865d0a32 0x5fc2bb41158b66))) (q (q (w 0x56e30985e3036a 0x57c2bb811d0cb9 0x1b1a0bfc20901de 0x11e40cb865d023a) (w 0x121c267817f08aa 0x4540ea84c50982 0x178c07d87e102b6 0xca08ac5b30c26)) (q (w 0xce2f185b302de 0x1ccc1b680e10f45 0x45c08f852d0cb2 0x1f8412180df098a) (w 0x146432e816f05ee 0x178c2d9803308f2 0x42c194806c8067 0x1f842f1865f02de))))) (q (q (q (q (w 0x6cc0d782070b66 0x45432f810b0066 0x17642f185f90576 0x11c0c3808d0026) (w 0x1bfa009c1630c26 0x61c2fc8013087e 0xce12d87aa8027 0xf1c023c299105d)) (q (w 0x24604886e480db 0xedc21f825b0ef1 0x45601b826081c3 0x4ec36884c309f5) (w 0x184c3dc85b2823b 0x7d42d9415b853e 0x36c03c86e482c7 0x294054804d034e))) (q (q (w 0x19403080ab0052 0x118c36e417f867e 0x6b40a283890d96 0x17e4219801301f6) (w 0x2dc02d81528317 0x196c1df84d080b7 0x16c0d6818b03e6 0xa0419e82970106)) (q (w 0x4c2fc862b02fe 0xca432083a90cc6 0x3a42c9815b0cba 0x3bc2bb80f30ace) (w 0x62e309829f0b66 0x2a402c803501b5 0x1840558029014a 0x1e82052c33f00ca)))) (q (q (q (w 0x2a61c486cb08c6 0xea431581ad06f6 0xca432083910cb6 0x198c03483250ca6) (w 0xa742fc815b0cba 0x184c2d980f30ace 0x2a406b40ab853e 0x20c05580b10112)) (q (w 0x29419e829d052e 0x176402583910cb6 0x11e407d862b0316 0x17e403486630866) (w 0x19041d483250ca6 0x164c0ad865d0652 0x15dc079856701d2 0x184c14f85b301de))) (q (q (w 0xe141b2839680d3 0xfcc1ce87350cb6 0x10ac1de829d052e 0xbdc0e2833f047e) (w 0x10cc009862b00d2 0x19041d485f90cc6 0x159c0ad865d0652 0x16cc077857701e6)) (q (w 0x2ba034c613053e 0x13c090814f0342 0xa5c041805b02a6 0x57c2ec817f067a) (w 0x1974009862b00d2 0x159c074859302b6 0x16cc077857701e6 0x19202dc613053e)))))) (q (q (q (q (q (w 0xc64115802b0676 0x3cc2b3862b063a 0x164c077857700b6 0x184c14f85b301d2) (w 0x1a60b1861280b7 0x3a42d9405b80b6 0x2960f4805a8113 0x2a621784310cd5)) (q (w 0x2ca055c42d0cdd 0xa343fb40b38032 0x112a06bc55f0bca 0x2aa06dc30b0862) (w 0x1ca43a140ab8862 0xe341e840f38e8a 0xebc1d2864a82b7 0x17a41bf85ec82c7))) (q (q (w 0x19cc21b869e82ff 0x11ac33d40ab8156 0x63e18582ae8317 0x64621b843b0d25) (w 0x101c1da811f095d 0xff421b84968327 0x68616586b2832f 0xb62018c0310b89)) (q (w 0xac431a41af8476 0x4c20d8c2110c5a 0xbb416080830166 0x20e0e280990352) (w 0x2ce0af80fd0b7d 0x13c209cc1390f0d 0x2fc2c841b382ca 0x10cc33941b58c86)))) (q (q (q (w 0x45c0d681a883a3 0x1624200859e83eb 0x86c10a836a840f 0x19ac21a866e8423) (w 0x1406941918322 0xb1c359423d8006 0x6a400c80b5015a 0x36211fc0950ba6)) (q (w 0x2da120c003000a 0x10fc0e8402d805a 0x5043b68232816f 0x1fc400084a509ba) (w 0x610680c3018e 0x12dc00c880d05b1 0x20f421481a9016a 0x26417681c50dbe))) (q (q (w 0x10c3ed81988187 0x5b40b381b901c6 0x14dc278848b097e 0x11bc0fc8555092e) (w 0x19ec0aa85688087 0x31e319815f02ba 0x122c27886c501c5 0x78c2cb41418aaa)) (q (w 0x5b607b80e902cf 0x19fc33b80c70cf9 0x31e2008407080a 0xe4c13c83411039) (w 0x17f20dcc645091e 0x20f20b6c0f702da 0x7140418429084e 0x643ea408385da))))) (q (q (q (q (w 0x1f5200cc0b50352 0x1b7c04181a9047e 0x13c205ac099038a 0x5020e8c40502de) (w 0x5060fc8145035a 0x133c0a581f503e5 0x52e26384c10e06 0x75433e816506f9)) (q (w 0xffc33b814b07fa 0x264061867f0282 0x19e421f81cf076e 0x19140258681023a) (w 0xcac33280c9065e 0x19f20a0c1f90b0e 0x64c0e886770e52 0x47433c81410bce))) (q (q (w 0xcbc322804b076e 0x32421f81f90b0e 0x48c132832b0cca 0x4e208ec16d01ee) (w 0x10c29b84f1011e 0x173433a81f9018e 0x19e2021c1590c62 0x45c0dc808f8e52)) (q (w 0x1c0c2718773029a 0x75c1ff84c70cee 0x10fc32283b70a6e 0xba422440c78cca) (w 0xc4429f813b02d6 0x80c358853709e2 0x4e621f83fd07d2 0x31c3a9813b011d)))) (q (q (q (w 0x30c33f81390cfa 0x56433d80430bce 0x48c340811d02be 0x12c1db85cd0cea) (w 0x7e42c3832f0c8a 0x5b4064843f039e 0x3dc132832b0cca 0x3dc0f788008087)) (q (w 0x91c3bf40438086 0xe741458790811f 0x1f6410e85be818f 0x1014418411d86e6) (w 0xa1c0604139880e 0xc0c09e83008183 0x2c40d0883c827b 0xbb40e280830852))) (q (q (w 0x10ec34b40838132 0xd7a054c0a90ce6 0xdfc2dd811f0336 0x4e423386b706e6) (w 0x16c41db85b50862 0x19241ce864a8283 0x10c0f188128297 0x19620b6c0430b52)) (q (w 0xffc2dd41938eaa 0x4ec41c419b8b86 0x7ce152825283af 0xcdc226828305d1) (w 0xf740c483de83eb 0x5b40e7805a8313 0x4040f7858483f3 0x5941a083e28467))))))) (q (q (q (q (q (q (w 0x3141c982ab079e 0x1dcc09d825b0562 0xf9c1db843f08ce 0x30c0a085a6847f) (w 0x1d4a0a0c32b065e 0x5043b285c10e52 0x73c0af85bf078a 0xedc0c7823f0b7a)) (q (w 0xcac2da80310b8a 0x11ec0fb832f0b62 0x6fc3e581f48283 0x124c2e180c1082a) (w 0x5040a281ad0306 0xc40c783e7047e 0x134c29f82330b8a 0x155424b86b10dce))) (q (q (w 0x16c42da83b7087e 0xcac2d185ad0b72 0x7dc23d81f9065e 0x5060b680430b4a) (w 0xa2c1c9850f0aad 0x10942df834106e6 0xfc405987a30312 0x5542ae414588f6)) (q (w 0x6340af815d0b7e 0x4ec12d81450b8a 0xbb42de85bb0b82 0x1c5c09c8407080a) (w 0x116c23081cf0b4e 0x16d419785b10b5e 0x32c08841458656 0x147c0ec83930782)))) (q (q (q (w 0x12ac25486f10a22 0x6a40b28117028e 0x44609d8099107a 0x12408881ad0021) (w 0x16fc1458149008a 0x11ec05981bd01fa 0x168c22d846103ee 0x4ec1ff81850b5a)) (q (w 0x16d441985bd04b6 0xff419785b10656 0x112a022c1450b86 0x1dcc29f839308ae) (w 0x1482059c4c70982 0x43c40d83ef0682 0x56405981d302ca 0x2ce09d818503ee))) (q (q (w 0x103c0fe85490895 0x32c0598011035a 0x1142e2803105e2 0x16f42e0813b04b6) (w 0x170c41983fd07fe 0x16d40a281850186 0x168c2d685b90b62 0x116c0fc832f0656)) (q (w 0x5b40e7814108c2 0x10c23d85a503ee 0x11606683228023 0x16da047c37f011d) (w 0x112008c0430022 0xcbc30940438196 0x2ce3db861e808b 0x96c07ec81104ea))))) (q (q (q (q (w 0xcac30888150c2a 0x15542728613065e 0x18742eb83b5080e 0x4461958612821f) (w 0x43c21d81418c2a 0x1cba087c61b0c3a 0xf143a3414585da 0xd3c1af8373028a)) (q (w 0x51e30d83970682 0x1eac14382310001 0xed4289827504f2 0x51c31287bb0616) (w 0xcac30888150c2a 0x12cc35b8613065e 0x125c23384e509d2 0x16ac30b85c70aaa))) (q (q (w 0x186c08f8407076a 0x1632000c38b0bbe 0x5262fa80eb03ce 0x184c1958615087e) (w 0x55600085ab0c2e 0x55431284310281 0x1abc30b810f0002 0x600885df0bae)) (q (w 0x12cc0a6813b0fbd 0x96c3db827509ce 0x43e40a86110c2a 0x186c08f83b50222) (w 0x185c23b861f0246 0x4462ef80450c3a 0x324370816501bd 0xe0c0d6839904d6)))) (q (q (q (w 0x51438c87a50bea 0xbb41cb834f03ca 0x101c2d582fd0662 0x175c2ef861b023e) (w 0x1cec09184530282 0x44430b84770c3e 0x442eb86af0002 0x1882000c011008a)) (q (w 0x138c2338405101e 0x1abc3bf861f1022 0xe4a088c6110bbe 0x138428881e50efa) (w 0xfc43d1861f1022 0xbb4088834106a2 0xbf421d825b0662 0x18741d880010c2e))) (q (q (w 0x442eb88150c22 0x1f0a088c0110282 0x51609683711016 0xd041c9813b0291) (w 0xa341168563028a 0x1dcc13a82790502 0x96c2aa846709ca 0x18741d886af0876)) (q (w 0x5142b141498bae 0x5561168281051a 0x44439081490281 0x184400085ab0c2e) (w 0x44600885d7102a 0x187c10e84df1021 0xbb42ed877f06e6 0x185c17e825b0662)))))) (q (q (q (q (q (w 0x5042eb88150c22 0x9d20a4c0110002 0x5020aac27902aa 0x13940aa815984b6) (w 0x185c0a487210aaa 0x18441d880010d5e 0x10bc00885d7102a 0x187c14087968293)) (q (w 0x96c272881104ea 0x57e1f3844a82bb 0x151c3ca861f0f46 0xec4176815d0a2a) (w 0xc2c12d8341085e 0x155427280fc82bb 0xcc40ae872101fb 0xec430b82fd04b6))) (q (q (w 0x50421788150c22 0x1abc08886250292 0x442eb861d0002 0x552088c011008a) (w 0x1abc2aa84e50f9a 0x4420a4c7490c22 0x1eec4084155872e 0x184430b882b0c3e)) (q (w 0x155427285d7102a 0x5541a58621080a 0x1abc2ef81110002 0x5020aec0110e92) (w 0x18840ae816d886e 0x44400081550696 0x3240e841558022 0x50431085ab0fbe)))) (q (q (q (w 0xfa40c7415d8e92 0x18840ae86250282 0x1abc30b81490696 0x175c40a87490bbe) (w 0x18820a0c7210c46 0x5540a0816d0e52 0x11408880010022 0xbb43bf41118022)) (q (w 0x20ac30f408f811e 0x4088873b08ee 0x43a000c0110c2e 0x26406180b50a7a) (w 0x7143a586130656 0x442eb8001076a 0x187c0ac8810816b 0x205423384e3016a))) (q (q (w 0x185c20184350e96 0x4430885d7076a 0x43e40a85d6816b 0x124c41e8719084d) (w 0x71417687dd0186 0x405a86210c26 0x441a6861d0c36 0x10ec12d80fc816b)) (q (w 0xed4309832b0c2a 0x43c1ff86110bae 0x187405a86230c2e 0x1143a580110c36) (w 0xd3c1cb80b58022 0x30c38c808281fb 0x440e2861305da 0x1f7c312410f8002))))) (q (q (q (q (w 0x144a088c431087e 0x3240a386250f76 0x6a40bb81170bea 0x18542d58099107a) (w 0x119c35b86130656 0xed41ff879909da 0xfb435a41418c36 0x96403582130572)) (q (w 0xc2c28980c10602 0x3ac2c681ef0c4a 0x184430c80c901c6 0xcac30a85ab079a) (w 0x1e6427686b109ee 0x51e30985550916 0x1e140f1823d03b5 0x6b40a385f502ee))) (q (q (w 0xffc2eb83b50282 0x184c04c832b0c36 0x184c19586150222 0x3f40878623102a) (w 0x4400085d70c2e 0x3ac2c640b5816a 0x1d2c02280b481fb 0x6436f40b58022)) (q (w 0x660e282ed0132 0x184a087c13b0f4d 0x185c23b861f0032 0x4400080b50e76) (w 0x2d600886128033 0x2c43ab81ef010d 0xb0417680990186 0x184c0618083038a)))) (q (q (q (w 0x20e00080190022 0x187c2a5830908a1 0xf9c20e8373078a 0x21e35886b50a6a) (w 0x2f2059c28b0165 0x7bc2c640c3861a 0x9d427084ed0186 0x205430a825b0166)) (q (w 0x185c05a832b0b56 0x18442eb861d0762 0x56c0a641118022 0x1544259854f0a5a) (w 0x188438f819707d2 0x50621783b10c46 0x17d4073c0e7021d 0x59408b814102ee))) (q (q (w 0x264217883d0352 0x50619586150b56 0x1cb411682db0f9d 0x188438f832d050a) (w 0x59407341478c46 0x10bc2ea881b0bea 0xa6c3d540e78c4a 0x1e520a4c3b10276)) (q (w 0xf1430f88110fca 0x5242fa878906ca 0x6b40a380e70682 0x185412d830b0282) (w 0xcac04c85ab102a 0x640008617016a 0x175c1d880830e76 0x444312842f0c22)))))))) (q (q (q (q (q (q (q (w 0x1143a580110c3a 0x14ec1cc40e78022 0x189417282eb07ee 0xf4415583e905b2) (w 0xe5c1a0836907a6 0x26441e81a902ca 0x10dc2a8852d0c46 0x1c7c310832b0c2a)) (q (w 0xcd400a813c8223 0x17d413b80c901c6 0x21c0f280b305be 0x10dc38f85c70c32) (w 0x1ef427484e50916 0x51a043c6230c42 0x6b404386250f76 0x16ac40a86150222))) (q (q (w 0x185c05a832b0132 0x1cec00c80010bae 0x1d2430880e70106 0x5e400740018022) (w 0x6439480008107 0x1bdc223400181ce 0x1d2c02280008033 0x10142d340018022)) (q (w 0x100c2f440118b82 0x14bc2f74045880a 0x5bc0874045808a 0x12c08f8768810f) (w 0x17bc345864d0d26 0x2ce09b86070b82 0x1a4a05ac1eb0001 0x39e2958607087a)))) (q (q (q (w 0x196a088c32b030d 0x43a09ec65f086a 0x145c2db8141891a 0x1d3c34341478726) (w 0xe4a0a4c6030bd6 0x541bc825b021a 0x5a42fb85ff0c12 0x6641af820d02e2)) (q (w 0x47c0b9819508fe 0x14442a88505090e 0x178200ac3430f32 0xd0c00a85dd03ae) (w 0x17a200ac7990a22 0x5430085bb010e 0x154424380b30292 0x125c25987990de2))) (q (q (w 0x56022813701ce 0x11fc2fd832b0025 0x4442f24087823e 0x4443344087810e) (w 0x12cc00a80b3010e 0x39c2a88497090e 0x23200ac045026e 0x2ce33580878656)) (q (w 0x312086c0870bc9 0x21c2fd40c582de 0x166407585bc8293 0x5663f5838082ab) (w 0x16c40adc0eb0b21 0x5a6105800082bb 0x6b40e381dd0029 0x56000858702d2))))) (q (q (q (q (w 0xe4c28b81410b89 0x5bc09d834304b6 0x19ca0a0c5f30c16 0x1712043c141010e) (w 0x198a0a0c46d0186 0x13a40a086730656 0x16841b9835f0a12 0xd0c04381df02b2)) (q (w 0x1a7c3288697023e 0x4dc23685f30d1e 0x44c0e38453008a 0xd0c12d8146810f) (w 0x50640b816f0276 0x110c05c84cb07a1 0x96c189838f105a 0x14443b3881708a6))) (q (q (w 0xd7c284850309d2 0x77c0ac859706e6 0x47c1a181410bfa 0x179c33e86770d02) (w 0x71c04386450cf2 0x2d400a84530226 0x161c09b8001008a 0x16a418684a0802b)) (q (w 0x3ac2d440458b0a 0x32412140878b16 0x1bc430185eb0b7a 0x161a0a0c1370f32) (w 0x5142b040c5818a 0x9d41168281051a 0x161c12d804b04f2 0x138c06285a90bee)))) (q (q (q (w 0x1eac2d3414588ce 0x17842f9825b0616 0x13b40a081450bba 0xd442c381370f32) (w 0x50605a80e7002a 0xf9c1b980c702fd 0x71c24986df0616 0x17c42f085eb0be6)) (q (w 0x5041fe8405011a 0xd642c381370002 0x23605a80e7002a 0x23405980c50291) (w 0x35a062c0e7016a 0x6c13b828100c6 0xdc43e38161045a 0x12c195814d022e))) (q (q (w 0x17842d385e50276 0x138c05980c50bba 0x4dc24b84670966 0x39c00a83510b0e) (w 0x43200dc08d016a 0x2d4046801b080a 0x18e0ee80008037 0x30c2ce401b8036)) (q (w 0x13b400085c103da 0x23607387990d26 0x10c08c80490299 0x1a7c0fd8513090a) (w 0xd1c27f8501011a 0x17bc1ac825b0726 0x4ec2e8863b0d0a 0x1bc42c386930c0e)))))) (q (q (q (q (q (w 0x12cc3cc851109da 0x19ba021c0e7092e 0x5409b80430222 0x10e2c3801b0c9a) (w 0x19bc02580c90235 0x10c085832b0b82 0x4dc07386070276 0x1a4c32685ef0b0e)) (q (w 0x3ac2e040438036 0x6c02181df0b3a 0x43c2db401b8002 0x205c33e816f086a) (w 0x10d43cc86f10bfa 0x10142c381370cf2 0x10e00d867d0bce 0x16dc31c81e10d01))) (q (q (w 0x77c40b85970cf2 0x10143cc84ed0086 0x19e42f3867d086a 0x4dc000801b0c8a) (w 0x7ac34b401b8b0e 0x44c047869a8087 0x7ac23684770c7e 0x6c00a83510002)) (q (w 0x53408b81b88093 0x131c38184e30ee6 0xbf42db804b021e 0x114c40b813b0c8a) (w 0x19ea046c67d02de 0x1a04089846b011e 0x179c04685fc811f 0x161c09b80490cf2)))) (q (q (q (w 0x23a046c01b002a 0x234024863303c2 0x41a880150036 0x16d40758594802b) (w 0x181441f86088037 0x20442cd40498c02 0x96c022804b0186 0x138c3cc84ed02ba)) (q (w 0xad416c404588ce 0x10042f2408d8126 0x3ac103408f8ce2 0x16f421e85a88167) (w 0x3ac07a855a818b 0x167c3fd8670818f 0x35e30486950d42 0x39e16a82cd0161))) (q (q (w 0x14d4378841901ad 0x35e36486b10f32 0x35c086c0b30e2d 0xf9c002812d0472) (w 0x4dc40d818902fa 0x5f2087c1ad0b0e 0x4661f082d90126 0xac418081b50bed)) (q (w 0x55416d81190556 0x13b41f383370036 0x1ac43cc80d709ee 0x43436481ad026e) (w 0xd8c08883310a46 0x1f041408373021e 0x7a43a983c7078a 0x161c00087a902d2))))) (q (q (q (q (w 0x180a00ac0b5002a 0x1ea408940d78866 0x5605a8001002a 0x43e21e842f0c15) (w 0x1a6a088c7a90001 0x171208cc47708da 0x11400d411b8d82 0x434364813702aa)) (q (w 0x4440c3832b03d2 0x5408c85870002 0x10043504015816a 0x18c00a401b8be6) (w 0x16f421785c4802b 0x14dc05d85b6808b 0x44c33f85970802 0x17f42f387a903d2))) (q (q (w 0x17f409d843d03d6 0x19e42c381370002 0x3fa00ac063002a 0x1cfc00a40b5818e) (w 0x56000870f0002 0x1bb2063c43903a1 0x4e42d340b7816e 0x170401180d081ff)) (q (w 0x17142c287170b86 0x1c74063864c8047 0x2cc23340d18bc2 0x2ce025827509c6) (w 0x8c05980d10bed 0x1d4c14082570696 0x7a41e38399072e 0x10cc34f4023838e)))) (q (q (q (w 0x10b430340b38872 0x1d4c1a580b30c16 0x44c0e38023072e 0x161c0b481eb038e) (w 0x8e00080150402 0x16c4059c1e902b5 0x42c38023076e 0xfa43e2867c8047)) (q (w 0xdcc13a841904ae 0x1d4c27185350502 0x119c35883c7078a 0xedc02584330802) (w 0x179c2fe85b70cfe 0x44c01186810c8a 0x8042c3801503d6 0x40b481c7035a))) (q (q (w 0x9a401582a28047 0x1cda015c06100ba 0xa8c1a78307044e 0xe24134836f04c2) (w 0x5c010817d00ca 0xdc02c8005003e 0x7ac1cc83970056 0x5a40e38023002a)) (q (w 0x1d8c2cb40158002 0xae05a80238b6e 0x18c000801503d2 0x1660758592802b) (w 0x56000873f0029 0xcbc0f480590e0a 0xcbc32a80150002 0x10fc3034001802a))))))) (q (q (q (q (q (w 0x3c42b84015886e 0x10e4337405981ee 0x1a6200ac0150bf6 0x15f2031c5ed0802) (w 0x15aa05ac56f080e 0x3463b580f101d6 0x16aa086c43b1059 0x7a4068411180b2)) (q (w 0xccc0a18001026f 0x41607a81048273 0x4142ae80f10ab1 0x19440a5844c820b) (w 0x409c81108283 0x35a088c3330286 0x35e0878697021e 0x43e30083ff0c11))) (q (q (w 0x5161fe83ff0d15 0x1a5a0a3c4030d39 0x1a320a4c60b0276 0x1bd20a2c145028e) (w 0x105c2a586b1088a 0x51e14583ff06ea 0x5363ce81810e69 0x153a056c0810159)) (q (w 0x1c443364155873a 0x184128802e82b3 0x5c090402f80ba 0x48607d81d4802f) (w 0x11fa0adc0fb03a5 0x11cc060415d880a 0x58607d87068183 0x1f2a0b4c46d031d)))) (q (q (q (w 0x11b406d416d88f2 0x5c6113822881b7 0xf720b9c39d0cf1 0x2fc25a417f8432) (w 0x60e12d865a8303 0x1a8c34483b30c95 0x19dc1d98644830f 0x63e0728582831b)) (q (w 0x60205dc0bb0241 0x16f42c285b50626 0x15ea0c0c5bf0b52 0xebc32341978e7e) (w 0x17f421e86788333 0x1d0422f85b4836b 0x27e0ba809e8373 0xaa20dec04d02a5))) (q (q (w 0x1a9c30f41bf80b2 0x24604c809083a3 0x76a07ec0fd0b55 0x3dc2c241d382ea) (w 0x186a07ec0fd0202 0x20d430841018d52 0x13620eac61d0c2a 0x1a1a0ebc6fb01ee)) (q (w 0xecc32441998332 0xf920ccc199075a 0x98203cc07900f6 0x41c2ac41d984fa) (w 0xad41f241098212 0x8ea0fcc17903eb 0x2ec2fb41fb8492 0x201205dc5b10b22))))) (q (q (q (w 0x7f610d8219001a 0x1a6a100c4010bd5 0x1a42106c47108d2 0x19aa114c1630752) (w 0x11ac34c415982b2 0xac42de423388d2 0xc0211cc5b50b62 0xffc323423f8192)) (q (w 0x1dc42bd42438c9e 0x3dc30e4105820a 0x3dc30a42478cf2 0x9463c986168493) (w 0x1714129c0f70c49 0x1bdc38842578d02 0x19e424785b70f56 0x16d212fc67b0cca))) (q (q (w 0x91c2de42498492 0x99607b85a884c3 0x14fc3cc871100c5 0x1652133c4eb09da) (w 0x3ec2a0426b81d2 0xbfc2a3427b88d6 0x19b40ac828b04fb 0xa2c13e87108507)) (w 0x13ec0f70b7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(3,532543),(8,133053121749022),(9,14362820790),(10,133055538217083),(11,14026924169),(12,104879037781068981967093852),(13,1135043457754038391),(14,101167351849095),(17,123155772473440),(21,15033663632),(22,65289373785565913263767686),(23,83572615659654),(24,1135026959375114270),(25,104576031414278396255363103),(28,12416393279),(31,113259361722383),(32,864776896872185881),(33,128655813476458),(34,138554169581598),(35,1085484072456175761),(36,62478746433753490595119764931848126520),(40,126456052375695),(42,113261375783055),(43,13577366650333038239821),(44,105563317608479),(45,14362869946),(49,1117024661198004336),(52,16980295872),(54,132505379815569),(57,842274297670418579),(59,116009685147786),(60,133605830647955),(65,8965991418767879520390),(67,102265051160634),(68,14361829405),(70,8966090515553142907027),(71,1117012566570098778),(72,824242854582894726),(79,968376736571383955),(82,14362820765),(84,138554170359931),(85,138554707230843),(86,6789108968389319221384),(89,927847632620601375),(90,1035927980054863896),(91,138553096355963),(93,94908277736062059335499826),(94,104576031414278396255133725),(96,12987052816778924777545),(97,104576031436796394391986205),(98,128655343706142),(99,4722884457303892221978),(104,10470228065),(106,119859250954395),(107,138554170097787),(109,1711436585662947419),(111,302093035074279451152825499674),(112,109411771653779054783848495),(115,968389930710671508),(118,123154966241305),(121,133604488110110),(124,40378910957826702979635957540736974874),(125,516155),(126,12886179937),(127,129204831051806),(128,126456722931809),(129,1008885487811174425),(130,15033630864),(132,83572548182081),(133,133055269232695),(134,12765628834750780792858),(135,1117019163908300858),(136,6510084143),(137,138555109933185),(138,981897982156300431),(140,138554572284001),(141,138553498763388),(142,7464503669212858717691932341559326),(144,1414197357163462682),(145,138553499058305),(150,8523413684433464967302),(155,12953256033),(156,12952805423),(158,133056612188283),(159,1342130966160039946),(160,7707939643711617773674651370356814),(162,136355684073591),(163,174245343525708219894985926472056575746110),(164,9298212957725321977899),(165,8855491110951476633678),(166,8929260061856649109678),(170,21270183535852147602728917345766178878),(172,114856808354507320143347802),(173,1414197357163462698),(174,11437499272096421175334),(175,14020628948305098784860),(176,316949526648482626357418082330),(177,131955220668523),(179,123157852454940),(180,37783285817036593588559934),(182,34714232176002165848896478907955065038720685555746),(184,1008923428546789520),(185,8634085101539662078048),(191,134156727894211),(192,594281949061048159196651315230),(193,1053959966656421963),(195,131956832059503),(196,1099011914909302966),(197,1080987064529297504),(198,1035951073422860384),(199,1134990677302829085),(200,133056612221051),(201,133056343752823),(203,1008912431684780056),(204,128658297176175),(205,136354877857822),(208,134702188167317),(215,569517707998579937309006938246),(216,579421829565624924151323582526),(217,54104153343741558321012762),(218,1053965470590263392),(219,864757652734271518),(220,119857236893723),(221,13872496542762679066649),(222,11745239179),(223,12886147169),(232,131954281152609),(233,102816619380883),(234,7018293144695921616968264259731482),(235,864771402066083937),(236,8043721780623295242378),(249,9187559539076998037683),(250,1094498968694833299),(252,1094498968694874259),(253,1049465170840576134),(254,133603750527158),(255,7158160955549590634634),(256,1053942376483971178),(257,4612231017211601059902),(258,15033958544),(259,1116992773615968284),(262,138554572284025),(263,309519165923820841466545766479),(264,15571148995),(265,34458075586179676921987090),(270,111225787599529900205940815),(276,1080992567254704207),(281,136355549028477),(282,1121523315976626377),(284,4746623651376021913115124029702174),(285,1035941177416278150),(286,119857237680263),(287,104576584816600607743238175),(288,119859250946183),(289,1117019165250478158),(291,1053965470992777247),(292,119859653124186),(293,13355909257),(294,121510599205058),(296,1008911879848591391),(297,1135012667535925279),(299,138553499058300),(303,4868357728522676066361613405093947),(304,128657894408298),(306,102261091475514),(307,472353136222360873420163216487762396676158),(309,981870486714064927),(313,12322906976431257542726),(317,309521886412783883548277571643),(318,4868095255309337862186397334102081),(321,39881586497175278044769801629638262863),(327,8892366588004559020166),(330,1085491219483205826),(339,1080987069898670224),(354,133605831155925),(368,3121467),(375,100617327861911),(378,128107064524945),(394,133606165790750),(397,15503646895),(400,1135030266232520860),(420,194621209395299),(422,15705358563),(423,16242229475),(426,299613227610234533880162320418),(443,37783285803524145908678718),(448,1121523865061171353),(451,1117025214175772872),(506,1139544311555875029),(523,36876702132791713634910270),(562,2596450522304369877811092978647078),(579,3449143),(580,3481969),(581,3514655),(582,3547451),(583,8265123242997524987979),(587,15938563407515485061182),(588,3187043),(590,12886392895),(595,3350827),(603,134704335896755),(604,1117005969500332110),(606,12483739711),(607,3547447),(614,124804368777350),(617,3547457),(619,282281160255261593010564563010),(621,15052993570294320398402),(626,3514703),(628,3514715),(629,3383643),(630,3416411),(632,38690127764707351850270746),(634,1080944184179867760),(636,15100919854),(638,1053922586415644778),(642,3449191),(648,3416427),(653,2535600817311215543840439949131810),(654,16175079569),(657,1135030266030686301),(658,13577312604388730871887),(659,133605831188693),(660,65289373645952675547840646),(665,126455515504777),(668,3449209),(669,121510599155912),(677,302093037066712479041694851134),(680,15495841549746455822398),(681,133605831123122),(682,15790989454925808648254),(690,123159128309838),(707,1425454),(787,927821796849270862),(791,981864992377716826),(795,9187573055923462799573),(796,104576695564619044209549341),(850,108203325463028289376108614),(851,131948912320577),(853,9150621011627119288416),(854,136347495702593),(856,15237587132714522099774),(857,116560246309013),(858,2596450523211359444474287360557112),(860,9298212923638247186507),(861,128649974784065),(862,119311240405195),(863,1008892084880662553),(865,3547423),(868,128657491705979),(871,136354878374007),(873,1711436585998639196),(874,8965991420966902775942),(875,279806791223253364956681854990),(876,8560271103646791196762),(877,15772016779),(879,1121523864993988761),(881,86319984803898),(883,3514721),(885,2892123),(891,3121499),(892,1134987379708313724),(894,1008886590141939808),(901,3416445),(902,511825890460695956644882892534924610175072),(904,1711436585461702748),(905,14315123807345938333762),(907,136351656632350),(908,1139547611231617208),(913,1117015865104982112),(915,1139547611231699122),(916,16309379303),(917,3383631),(920,1049461867137515550),(923,9298276039462093471922),(924,136355549806721),(926,123158255337568),(927,12953510041),(928,85768014356507),(929,126457662529566),(933,12886327359),(936,8634085096041432768608),(937,16644972774),(940,3383659),(943,1008889885857407005),(944,247607957051741242705001398278),(953,3481963),(957,968374537145409671),(960,127006881423459),(961,9187577558973267247304),(964,1094477526070509718),(965,133603213631642),(966,128103306305670),(967,1094498968359362743),(968,2535603292889062664220725840937040),(970,13356005721448725102666),(971,136905372786896),(972,15348267597156779409470),(973,1581113),(975,981899631557959818),(978,139104933011676),(980,16711688345),(981,12765561280205473407007),(982,9298276039463033012434),(983,16174915729),(984,15772393677),(986,106664373215378),(991,123155503644737),(996,96718677800186443045756969),(1000,16711688375),(1001,8966153550553824026798),(1006,1121529913046393045),(1012,102816284008587),(1018,100062068219958),(1022,123155772080193),(1025,873796744135131270),(1026,8966135548799832473746),(1032,12322934001327489499150),(1036,1116998273120755879),(1037,1135043461848514738),(1043,1053911039865626654),(1045,16712081639),(1054,968375087236792473),(1055,930969599633477189230731780152),(1056,1491007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa2c3d586eb066d 0x96c13e861f0b56 0x9f6199828304c2 0x16fa100c2010d29) (w 0x3e2142c66d0066 0x185207cc0fb0366 0xc7a0d9c5b504d6 0x15ea112c225044e)) (q (w 0x190a081c1090206 0x84a084c66b075e 0x32c1c780c1073e 0x3e411c85110dce) (w 0x170c38b87990aaa 0xadc29386370682 0xc241e3826d063e 0x73c05b80fb079a))) (q (q (w 0x16f412d85b90b6e 0x6fc00083270636 0xc9c2b281230b6e 0x9b415f831e8473) (w 0x5941f383c707c2 0x123429f81210896 0x32408684f309d6 0x73c05b8309048e)) (q (w 0x9b41e3426b8246 0x8e41a68527063e 0x8e6193856504d6 0x8e4143c2490cc9) (w 0x9ac2b24239864e 0xc9c11c810901e6 0x3c02781528213 0xafc16483e102f2)))) (q (q (q (w 0x8e63d781bd063e 0xd7c11881350ec1 0x10541a086a50412 0xa0419b83970826) (w 0x33406583ef070e 0x5a426986e70a0a 0x125c2aa855101f2 0x3ec18485c30336)) (q (w 0x16ec2d185ad0b72 0xe6408a81508197 0xf1c1af826d022e 0x10941cb83730682) (w 0x15440b4850507ce 0x16ec2db823901fe 0x6fc06580010e52 0x73c05b80fb0b6e))) (q (q (w 0x4243948123044a 0x32e1938565040a 0x179c066c2390001 0x3e433b857b080e) (w 0x32c06480f701de 0x73c05b8309040a 0xc9c08487290246 0x129c09f81608197)) (q (w 0xadc10984db00de 0x40a187af063e 0x8fc060825d04b2 0x155427686e70f56) (w 0xf3418483ff0f32 0xe2c0e780b701f6 0x84a08ac0c9064e 0x5f41ae8067045e))))) (q (q (q (q (w 0x10941f0834106e6 0xc7c15b82c90a4e 0xaac00082390f5e 0x14143d5823f04b2) (w 0xc243cc855109da 0x73c05b80fb079a 0x3342ef4067864e 0x4543118067080e)) (q (w 0x16ac30d8205037e 0x1864308860d0c2e 0x42439481230196 0x19e1938287064e) (w 0x3dc30883b30c35 0x1ca40338743031a 0xc82033c3270212 0x33619380cb83d2))) (q (q (w 0x1d40d7406780ce 0x1ea417a4109800a 0x1a0208ac26d0796 0x5462e2832704a6) (w 0x19e19380cb00ce 0x66e30f827b0c39 0x58e0b182290c91 0x1a4434a80c102d9)) (q (w 0x11341ab86790b9e 0xe742df416d8466 0x6c40cd844d02da 0x1c2c37380c90282) (w 0x1e642aa80f909a6 0x73c05b80fb092e 0xca0b6c1630466 0x3ec38b820104ce)))) (q (q (q (w 0x10443c840338466 0xe74145819b881a 0x8262de85bf0b86 0x159412f827d01ee) (w 0x58c11981cf016e 0x9f2117c30902da 0x1874145839d0336 0x184430b861f0c46)) (q (w 0x2dc184816d045e 0x5b60b18233039e 0x1ac424484110439 0x19ac141853f0a8a) (w 0x190c33681590ce2 0xc24193816d0cca 0x8cc0e780b701f6 0x3e20acc06702c6))) (q (q (w 0x1c2c0a040bf817e 0x3ec11981630f32 0x66e13d828482db 0x584071804b027d) (w 0x136c037806b094e 0xb7412e82590426 0x30406487ab047e 0x1a4434a85bd0a96)) (q (w 0x6c40cd86790d06 0x1b0c27686e702da 0xf3424b87990aaa 0x8cc0e780b701f6) (w 0xc6c2c3404b82c6 0x12e4037c13900d7 0x1a2209fc6450486 0x382037c67b00de)))))) (q (q (q (q (q (w 0xc6c27785870ee6 0x96c2db86770f56 0x1eac104833681c3 0x14fc2a384eb0dce) (w 0x103410741618466 0xa2c0b084470816 0xffc037839d01c2 0x2dc0b180330466)) (q (w 0x1be0e7813f04b6 0x1a6414581610e21 0x2dc12d806f0cfe 0x1be0e7813f02c6) (w 0xffc2c3831b0d0d 0x1bc33c86950272 0xc9c025813f0066 0x58c0e780b70612))) (q (q (w 0xdda019c15900ce 0xa2c2a581550826 0x4e403586688097 0x1994025808f07fe) (w 0x19b4338866b064e 0x58c0ac80330c86 0x73c05b80fb0612 0x146a019c0670466)) (q (w 0x16dc2d685a30182 0x16aa025c0c90b62 0x3242df804b0f92 0x134c07c844d0896) (w 0x1b9c3cc870b092e 0x12e07d81870aaa 0x12c1ff81010ced 0x12e11981cf016e)))) (q (q (q (w 0x1ae33f86ad0c45 0xc2419387290096 0x15d2025c03300ce 0x12a037c5b101e2) (w 0x146c225404b819a 0x12641a4835f026a 0x3041e082dd0e26 0x199414581470a4a)) (q (w 0x147c2828057064e 0x1ac42a8870b0dce 0xf3418487990aaa 0xe2c0e780b701f6) (w 0xea42e586670c5a 0x1ca433483750c86 0x19c33682330066 0x19a41ff804b0ce2))) (q (q (w 0xcc02586710e52 0x5040cd85bc8067 0x1e6406484ed0e16 0x3ec184816301f2) (w 0x1ca403381cf016e 0x8940af87828097 0x61c3cc870b064e 0x2dc07d83090096)) (q (w 0x12e0198067039e 0x1e0202bc6bb0c39 0x9cc1c7821d045a 0x151439587590912) (w 0x1c441ce828b0a7e 0x15c0e880c184b6 0xc9c394825f0aca 0x19c0e780b70612))))) (q (q (q (q (w 0x432070c04b08c2 0x40200cc39d0032 0x1d64139838f06b6 0xe74145853f0e56) (w 0x15c12d86a70e22 0x11840e780b704be 0x4360e2883c81f3 0x1ec418f4135837e)) (q (w 0xc9c2b280f90592 0xc24033804b01c2 0x89407080330f06 0x4d207cc067064e) (w 0x1524246812102ca 0x2dc18483e70896 0x101c2ef8783039e 0x16ac30d86170192))) (q (q (w 0x384025803301f2 0xce0338327044a 0xcc235846f0c3d 0x209c2df403380ce) (w 0xce06680328097 0xcc033c327050d 0x544193832103d2 0x38610686a08067)) (q (w 0x97a019c0cd0065 0x5cc33d40f984fa 0x6fc3df8616826b 0x45608a8104827f) (w 0x5062bf80f10b7d 0x3b4071803d00c1 0x101c04585550916 0x32433b80fb0bce)))) (q (q (q (w 0x22e2a5814080c3 0x22c07f80f10169 0x15941e380f88117 0x44c12682db0612) (w 0x7a41cc80330672 0xce4112853b0642 0x107c1ee40b58066 0x38e3cb83c3069a)) (q (w 0x3b609180f90ac9 0x1e5207cc2850d21 0x32c07640ff84b6 0xb6c166824d01c6) (w 0xcc19c80b50612 0x2d4176813e8197 0x69a071c0330672 0x182076c1c303e6))) (q (q (w 0x15ec2db867b08d6 0x1ba030c1870cca 0x45407680610116 0x32c394839501c6) (w 0x93429d80b505da 0xce41688225063e 0x73c05b80fb0612 0x95c01982c305b6)) (q (w 0x185a019c0cd064e 0x19e2030c0fd0ffa 0x2037c645075e 0x182045c3270636) (w 0xcc0f780b5864e 0x165c3af85b68197 0x7ac01940cd81a2 0xc9c06640338196))))))) (q (q (q (q (q (q (w 0x88c193831e8197 0x8641ee844f0442 0x382019c0330436 0x2f42e240e18466) (w 0x2f632885a10d2e 0x111a071c3270641 0x3b60a5864b08d6 0xc9c2fa82650bf9)) (q (w 0x38c0f180fd8066 0x5060368204822b 0x38e07181e90229 0x1a4208ac2d50f11) (w 0x4a41b841478516 0x96c0a34129846e 0x1a020a3c27904ee 0x3dc30f4151826a))) (q (q (w 0x1fd42f341558cf6 0x4640c5868082b3 0x57e13285f48233 0xcc19380870bf9) (w 0xce07180fd03da 0x78407180b503ce 0x812019c0e30066 0x101434e40b580ba)) (q (w 0xb8436940e38802 0xc9c32f40fd8242 0x58610d817e8243 0x19f2071c7a901c5) (w 0x188400880f7064e 0x38e085818501c6 0x42c19380f10cf9 0x61400880e30b02)))) (q (q (q (w 0x161c18d81448023 0x19f400885ef0272 0x18843e886210242 0x1702008c0110bde) (w 0xcbc08440e381ee 0x484071867c81e3 0x9a40ec40118022 0xcbc02981528213)) (q (w 0x42e24e874b024a 0x183c09281d3001d 0x12743a580fb0bea 0x8ec12280648273) (w 0x1ec16c824b065e 0xe4093810b0272 0x1d2c092800f013e 0x3ec2fa849d0c1e))) (q (q (w 0x185c0f1804080f7 0x15c403d81cd05ce 0x494007809f0072 0x17d424e860f0e96) (w 0x53c3a5403981f6 0x3d40de85628083 0x1043a585ab0072 0x68c3f4800e8073)) (q (w 0x10409280390136 0x1d2c07d85f50c1e 0xe630b8613093a 0x184a020c17500e5) (w 0xe601c8073864e 0x53a03dc1110c2d 0x4028c15300a2 0x27e0f780608137))))) (q (q (q (q (w 0x1ce03980f58246 0x198c07a832700d1 0x3d4193807308de 0x1ce0b780de80d3) (w 0x2fa003c0070071 0x60c13a40bf8626 0x3ee14983c681eb 0x16ca085c365029d)) (q (w 0x82c0e0857701ca 0x16c00980a50b26 0x224309401383ba 0x78c02d40898026) (w 0x4e00980890b26 0x10aa044c00105f5 0x10dc30a41118392 0x77c30f41238c42))) (q (q (w 0x19ec07580f70b36 0x1a400387988273 0x58e0c085c4828b 0x4202cc0590c2d) (w 0x25404840118806 0x78407181228123 0x2ac00a81210cfa 0x38e01b8108812b)) (q (w 0x5605581e10029 0x10dc00a80670ca5 0x20443284015812a 0x9341e340678d02) (w 0x2ae0268204812b 0x4262df84770b6d 0x4fa02cc0ef00b1 0x1d4433b40ef8416)))) (q (q (q (w 0x5b60f180608247 0x1a42aa81f70071 0x5ce17785868073 0x5cc0a1800101dd) (w 0xc9c00940ef833e 0x16da077c0ef02e7 0x33c06e40318062 0xc01740cf80c2)) (q (w 0xcac1978032805f 0x7a439f80d08067 0x16dc072819682eb 0x5d60ba81e90b2e) (w 0x6a20bfc6bf0af5 0xcac09e40ef81de 0x3be07781a4827b 0x187209ec13d0321))) (q (q (w 0x17f20c0c5f5087a 0x60412380f7087a 0x60e19286c88303 0x7b42c5843d0b31) (w 0x6d4062818101d6 0x182062c0d70306 0x31419281e703c2 0x6060f380c481af)) (q (w 0x6042cc80e90b79 0x79c0d940e98c3a 0x35c06280e90876 0x31206bc0c503c2) (w 0xc9434040c583ba 0x2a4312804501ee 0x91a074c0c501ae 0x35c0548045064a)))))) (q (q (q (q (q (w 0x11606280e9085e 0xf72062c2710451 0x28402c40d787e2 0x28621c80fc80b3) (w 0x3c2062c0c5028d 0x43c024407d80fa 0x6621d80188093 0x30205fc431017d)) (q (w 0x11ac00c40c18876 0x30618580c08033 0x16d2074c1b70b4d 0x19ca078c5bd0876) (w 0x194a07ec67108d2 0x11a430540f581ea 0x5cc0ba410f8c12 0x1684235859a828f))) (q (q (w 0x199405f859682eb 0x16a05fc6810bfa 0xc9c315418185ce 0x60421483f3052a) (w 0x41c2b94181878e 0x161c0a3807b0c66 0x11c08141078002 0xfcc03d8001020e)) (q (w 0x5342c38181078e 0x22203dc1471056 0x2261ee82c5059a 0xe6435e82e30149) (w 0xba044c089069a 0x2241e3402f806a 0x20ac0a6818103e2 0xe0c03d8429028e)))) (q (q (q (w 0x44091846480f7 0x4609e86770cfa 0x3bc29981470169 0x3d432040899056) (w 0xfc0c9803909ca 0xc9c192819909f2 0x4f404482910542 0x4c41a7801d072e)) (q (w 0xa0403d80ef0fa6 0xf144158147078e 0x1e940b08094803b 0x7940a683f10e32) (w 0x16a00ec82b003a 0xe641a683dd059a 0x107c41581470d7a 0x20a01cc3c7078a))) (q (q (w 0xaf40b883e1009a 0x58419e827f0072 0xe61e2841f078e 0xe201fc0fb0409) (w 0x740a9814f024a 0x51c148803e8073 0x11c029403f878e 0x68c1f2400d801a)) (q (w 0x8641a6862b05b2 0x3400782170732 0x49421483f3051e 0x6f414a8204801b) (w 0xfcc01f800d0016 0x20ac0a380390852 0x741e38153029e 0x133403b878e8017))))) (q (q (q (q (w 0x5dc02081a70fd2 0x740a781250016 0xc9c0a380608017 0x76068817e801b) (w 0xe619380d10b6d 0xfe00381471081 0x1b6c1e3879f0731 0xcac39481870083)) (q (w 0x11e1db8587065e 0x91c07581e90b31 0x11c03783af00b7 0x11e19780f3064e) (w 0x191407980b30ac9 0x11e193832f008e 0x1a842c181bb0be5 0x6ec2f240778d02))) (q (q (w 0x1ee18585790ce2 0x86010802502ad 0x33a012c09705b2 0x2f4339408383be) (w 0x3c04185230896 0x1f41978001004a 0x155427486b10a7e 0xcac05488410d9e)) (q (w 0x942012c3270226 0xc4291807b03be 0x9403b81130896 0x1b3c35885350a7e) (w 0x11c0198841100a 0xc9c3ee81130446 0xacc1ee82cb07ce 0xfd419583970152)))) (q (q (q (w 0xb14113855300fa 0x3241ff84f0804b 0x19942fe86770cfe 0x8ea03bc1130b6e) (w 0x404c82d90042 0x51c0bb8077037e 0x11c193832f004a 0x5943ee82c5044e)) (q (w 0xe5c05482b30aa6 0x8604583f50656 0x201403a81cb0161 0x1f742a982c50042) (w 0x6fc15983dd0596 0xe600e8038804b 0x9403bc32703d2 0x2ec062808e80f7))) (q (q (w 0x14fc246872b0d62 0xf1c08d844b0a92 0x2bc0a98017007a 0x51c42080a90226) (w 0x7a42918001045a 0x201403a82d900f6 0xcac1978025028e 0xfd41628047064e)) (q (w 0xf9c2a981650fba 0xe5c15983dd0596 0x51c39184f0804b 0x1ee2db85fd0192) (w 0x13c4391802104a1 0x19942fe80c900f6 0x59402380250b6e 0xc9c3ee81130aa6)))))))) (q (q (q (q (q (q (q (w 0xfd419583970152 0x13a431c81668043 0x199432287230aaa 0xcbc2db86810cf2) (w 0xc9c3ee8113008e 0x210419583970152 0xfd42a9802102ee 0x5dc4208168804b)) (q (w 0x168407b86e280f7 0x19442e286970186 0x44c2aa84e900f6 0x1ee0bb8841039e) (w 0x13ac31c81e3040d 0xcbc25c80db0a7e 0x1ec00d82010e2e 0x2a40238327065e))) (q (q (w 0x148a03dc1770656 0x14fc225807d83c6 0x1ec04786730d62 0xc9c3ee8113008e) (w 0x2a415983dd07ce 0x5dc420832b072e 0x941fa85530042 0x6fc0ef80d08043)) (q (w 0xf7420f82d8804b 0x6840de852880f7 0xdac36a82d703c6 0x8d419380010422) (w 0x684016408385da 0xb600081e3037a 0xe74145830b0f21 0x18bc31386f909ea)))) (q (q (q (w 0xdcc210802d09fa 0x35c1f380a90106 0x11c195832f07ba 0xe5c176823502f6) (w 0xb619380251056 0x78c0de86b30a51 0xb410c82d50daa 0x4010823505da)) (q (w 0x1eb2016c327004a 0x1acc40c80e703ca 0x840f1814f03ba 0xb401283270002) (w 0x78c0de8022805b 0xc9c01686fd0002 0x78c00e402382f6 0xc9c01685b70046))) (q (q (w 0x165c0f480588047 0x942db857b01ca 0xc9c01181290002 0x1c5c39385c48047) (w 0x13b42448799023a 0x1cc412d830509de 0x16dc394831501e2 0x961ac85b10b6a)) (q (w 0xdcc129821d0271 0x1bdc076402d848e 0x190c328830b0602 0x13ac07b81d480b3) (w 0x77402c802d0a3e 0xf7c1f3872706fe 0xdac0ed80b9004a 0x11c1f282ab05a6))))) (q (q (q (q (w 0x114197832b064e 0x19e403e8018804b 0x199432286810cf6 0x69c4208024805b) (w 0xdfc2108729005a 0x76c05c81e507f6 0xb5416983e706d6 0xcbc01183e507be)) (q (w 0x8e01083270656 0x9612087b50259 0x9ba016c03702a5 0xb401d804d054e) (w 0x342001c003025a 0xc007402d81ba 0x10840d380250252 0x8d411582d507be))) (q (q (w 0xb4c1b5837f0042 0x8c1f28219056a 0xcbc19583270066 0x4042802c8007) (w 0x10840d380250006 0xdac01082d507be 0xf9410c82b505a6 0xcac19380330046)) (q (w 0x3fc14484d68007 0x13bc24487730776 0x123c00c8305061e 0x32439481350cf2) (w 0x19142fe86810cf6 0x16dc33a86310cca 0x2dc08c82630006 0x8d4393837f0456)))) (q (q (q (w 0xc9c195832f079a 0x8c1ac8021008e 0xf7c1f382ab0432 0xf94169836b06e6) (w 0x7bc0f580608007 0xc40d8019864e 0x41401780dc8007 0x214016c00d004b)) (q (w 0x864095800f0042 0x5f41b881270002 0x8c00182d3056a 0x32017c3270066) (w 0xb5c0d4403783de 0xee1b683710842 0x11616783670855 0x11402cc07b06d5))) (q (q (w 0xf7401d81a3033a 0xec01b83fa8077 0xbc1ee80030042 0x1de03b81c88077) (w 0x1dc1c080dd00c1 0xd9c0228033064e 0x740b14045859e 0x161c06e83270656)) (q (w 0xcc193814f0002 0x1141b6837f0e52 0x1d400c87ad00b2 0xec402807900e2) (w 0x840118003005e 0x6608a878e8007 0x8e10a8025001d 0x8c017c24101b9)))))) (q (q (q (q (q (w 0x214193832b0066 0x18416c81f90042 0xf743d68423038a 0x640a38021064e) (w 0x19402a40238352 0x3a013c32f004e 0x2140a78027005a 0x1e0c0e28255049e)) (q (w 0xc0108033084a 0x8640d481f9064e 0x8c25b82d3059a 0x200cc1ab0032) (w 0x640e68023829e 0x660d48147064e 0x8540b0842305b1 0x643a981410432))) (q (q (w 0x51c19380030042 0xd406c40198352 0x87c0128802804f 0xcc193800b070a) (w 0x10ac0fc80850006 0x1eb416883e5033e 0x27404c802105aa 0x51c19380610032)) (q (w 0x68c16a83e48017 0x9605581528033 0x51c0fc8161001e 0x2c1938001024a) (w 0xf640fd82d8805b 0x71408682ed0dbe 0x4092802d07f6 0xc0108327065e)))) (q (q (q (w 0x54a00cc00b0032 0x4c2016c0dd004e 0xcc195802d005e 0x214006800b0006) (w 0x660fc80210032 0x34c11e87e90261 0x640bb878b03c6 0xc19581f90016)) (q (w 0x4cc00f81528017 0x66001800b025e 0x32a013c079004d 0x8e00c83270046) (w 0x24029402d83d2 0x640a74005800a 0x21403881f48013 0xc9c01682048033))) (q (q (w 0xe14127805e805f 0x201416681110f1a 0xc1208079004e 0x24000802d0656) (w 0x6241fd806d064e 0xbc00581fd0042 0x24000801901ba 0x8401983270046)) (q (w 0xc9c0f180388013 0x77403440098012 0x8635c86728033 0xc193809b0011) (w 0x8403340098016 0x1d4a005c6510d36 0x2400180330f4a 0x8e01b80088043))))) (q (q (q (q (w 0x1c32013c327027d 0x1ce433d867f0d56 0xcd407c402d8d9e 0x13b402486b5107e) (w 0x1b242a885390f32 0x105c19a87aa805f 0x91c30f85f504b6 0x1ac01780e901ee)) (q (w 0x13b42b281010492 0x154429c802d0f32 0x1b2439c84bd0d9e 0x11c00183e7065e) (w 0x24011818907e2 0x7ac1958021064e 0x240f283970012 0x12e406082008007))) (q (q (w 0x26031808f0036 0x6e19381dd02d9 0x1e00381470979 0x8616682e50e6d) (w 0x1912011c34b00a1 0x234007402d8166 0x53c00f804d06d2 0x4010815300a2)) (q (w 0x82c0a3821b038e 0xc19381e90056 0x7e19381e90072 0x16dc18a86d70b7d) (w 0x166a017c5b10b6a 0x3ac02d85950182 0xd439180be806b 0xb6416d802f005a)))) (q (q (q (w 0xf41b28369078a 0x8c028814f0226 0x32c00081c702a6 0x7a4291811b0416) (w 0x11c193832b065e 0x5f403a800307b6 0x7ac00f81470036 0xb6193809f003f)) (q (w 0x1912004c0090e45 0xa1c185867901fe 0x2c226803102aa 0x51429f84e50a22) (w 0x1c00486b10aaa 0x372017c6c900d2 0xb6404980a30f6a 0xbb436f842507aa))) (q (q (w 0x4001821b0066 0x3fc36c4031864e 0x52c025805702aa 0x54427285110016) (w 0x240178555028a 0xd941b483c50062 0x54c0f8814f007a 0xcbc364834d005a)) (q (w 0xc1a080470656 0x7c034801b000e 0x401183270002 0xc9c09f8003064e) (w 0x89c0d74007803e 0xf8408683fb0042 0x26419782b502f2 0x7c00380270116))))))) (q (q (q (q (q (q (w 0xc9c00f82048013 0x6f40ff814e8017 0x410d81790016 0x1c00f8027064e) (w 0x94266400b8006 0x4005877b0012 0x7c0038027064e 0x29c03240098006)) (q (w 0x38c007805300fe 0x69c3bd81530db6 0x7bc1eb83d501aa 0xd3400484510732) (w 0x9c00080990116 0xcbc00d801f000e 0x86c01983270656 0x24c05640038006))) (q (q (w 0x260018012800f 0x2e027802900b9 0x3e19580030029 0x56034846d0085) (w 0x3ac31081e90b39 0x1704090867d01ee 0x540b986788037 0x17f42368148802b)) (q (w 0x5409d806903d6 0x18fc234863c802b 0x5cc00c8014803f 0x171423585be802b) (w 0x19dc236868e8043 0x179c23685f28047 0x17c2013c069028e 0x1a40a385f308d2)))) (q (q (q (w 0xb60f580688053 0xbe2fe846d0c15 0x572018c82b0225 0x56c26284870f36) (w 0x47c034845302de 0x62421083c48067 0x44c1058069028e 0xcc00d8359069a)) (q (w 0x9c0348019005e 0xc40114015802a 0x560168173002a 0x63a00cc0e50afd) (w 0x7a40ba801908d6 0x6607080690f52 0xb40108015005a 0xc00d4015802a))) (q (q (w 0xe5c004834e8007 0x72004c0151056 0x24084811903da 0x50c000817300d2) (w 0xb4089400982e6 0x6a004c1730012 0x37c0be816f0aa6 0xa4414a8117000a)) (q (w 0x14743a0814f0216 0xf143a98153078e 0x6b408780fd03d2 0x114c10581dd064a) (w 0x7c089814708aa 0xb407080690052 0x82002c0090b0e 0x20ac0284015805a))))) (q (q (q (q (w 0x14034801b828e 0x560048587002a 0x1a4004801b0b0d 0x6400a4005800a) (w 0xd3a002c02d000a 0x143584009879a 0x660028496802b 0x31a00dc00509e1)) (q (w 0xf34008401d800a 0x3ac2d34005800a 0xc9c2f340118b12 0x460f480130022) (w 0x5cc00881590bbd 0x86075858e803f 0x18c407b81e90c19 0x18a2010c6310042))) (q (q (w 0x862d68021064e 0x652001c0030661 0xfc00a4023807e 0x9e01f854a802b) (w 0xd5200cc03f0031 0xfc10140218042 0x1601f80048053 0x3dc08d81e90c49)) (q (w 0xb619386810b8a 0xbb404881c50161 0x74035801f0026 0x45c01140298052) (w 0x71409380ee8047 0x332017c3270002 0x148a018c13f03d2 0x5bc05081e903d6)))) (q (q (q (w 0x17f433f873d0192 0x19942db81dd0f52 0xea4020867a8067 0x4322801d00de) (w 0x32419780030062 0xc9c2db832b0cca 0x740f185fc803b 0xc018803300c2)) (q (w 0x76193832f0656 0xc44086802100d5 0x140b2816b061e 0x45c00d8029072e) (w 0x53c0c680090cee 0x2040f7802d0636 0x1342fe86fd0192 0x17340a981e3009e))) (q (q (w 0xc42db800d0002 0xcac001800f0cca 0x179c0a38205065e 0x19fa002c327003a) (w 0xff433b85e7005e 0xc0188403080a 0x1419783270656 0x81400581d6800b)) (q (w 0x9c0e840098002 0xc9c01280008017 0x7a40de802a801b 0x361938001001a) (w 0x45c04381b900e5 0x82c0d681e9029e 0x51c008840503ba 0xf1c00540118002)))))) (q (q (q (w 0xff401680170616 0xbb403581ef02a6 0x20400380b105b6 0x3400080090126) (w 0x4403085650492 0xcbc001800f000a 0x982003c3270656 0xea41d781d10082)) (q (w 0x4404f40098aca 0xcbc001800f000a 0x1b4a005c3270656 0x14fc005802d0616) (w 0x2412483fd002a 0x4001800f0022 0xcbc1958327000a 0x53c25f80228017))) (q (w 0x10140af801902de 0x1ac0e2801f03c6 0x1c0d680090016 0xc000801100c2) (w 0x3c193832b065e 0x4dc09f4001800a 0x4c0028001064e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h79 h86 h94 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u88 := (R u94 (R u86 (R u82 Z1113 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 Z1571 63),(R u63 Z3025 63),Z4059⟩,⟨Z486,Z2011,Z3325,Z4140⟩,⟨(R u16 Z793 16),(R Z2299 u47 47),Z3774,(R u16 Z793 16)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2681,Z3937,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1731 98),Z3112,Z4076⟩,⟨Z565,Z2057,Z3505,Z4167⟩,⟨Z939,Z2378,Z3827,Z939⟩,⟨Z1375,Z2767,Z3960,Z1375⟩⟩,⟨⟨Z310,(R u34 Z1802 34),Z3177,(R Z4103 u43 43)⟩,⟨Z630,(R u98 Z2151 98),Z3589,Z630⟩,⟨(R Z1048 u22 22),Z2488,Z3874,(R Z1048 u22 22)⟩,⟨Z1426,Z2884,(R Z3978 u79 79),Z1426⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z1900,(R u63 Z3241 63),(R Z4122 u43 43)⟩,⟨Z735,Z2242,Z3682,Z735⟩,⟨Z1200,Z2620,Z3902,Z1200⟩,⟨(R u94 Z1530 94),(R (R Z2961 u123 123) u125 125),Z4038,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1628 u30 30),Z3071,Z4063⟩,⟨Z512,Z2017,Z3335,Z4154⟩,⟨(R u16 Z797 16),Z2329,Z3791,(R u16 Z797 16)⟩,⟨Z1344,(R (R Z2699 u84 84) u114 114),Z3944,Z1344⟩⟩,⟨⟨Z172,(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),(R Z4081 u43 43)⟩,⟨Z606,Z2062,Z3536,Z606⟩,⟨Z962,(R u127 (R u111 Z2416 111) 127),Z3833,Z962⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2814 63),(R Z3965 u79 79),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z319,(R u98 Z1828 98),(R Z3199 u30 30),Z4109⟩,⟨Z634,(R u98 Z2160 98),Z3595,Z634⟩,⟨Z1153,Z2513,Z3879,Z1153⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3995 u43 43),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1932 98),(R u63 Z3265 63),Z4127⟩,⟨(R u16 Z780 16),Z2256,Z3697,(R u16 Z780 16)⟩,⟨Z1239,Z2636,Z3909,Z1239⟩,⟨(R u94 (R u86 Z1540 86) 94),Z2966,Z4044,(R u94 (R u86 Z1540 86) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1668 1) 34),Z3079,Z4067⟩,⟨Z541,Z2045,Z3462,Z4158⟩,⟨(R u18 (R u1 Z840 1) 18),Z2337,Z3803,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1356,Z2724,Z3949,Z1356⟩⟩,⟨⟨(R u1 Z205 1),Z1765,(R u63 Z3127 63),Z4085⟩,⟨(R Z614 u80 80),(R Z2088 u43 43),Z3542,(R Z614 u80 80)⟩,⟨(R (R Z966 u81 81) u84 84),(R u111 (R Z2430 u79 79) 111),Z3841,(R (R Z966 u81 81) u84 84)⟩,⟨Z1398,(R u63 Z2821 63),(R Z3969 u79 79),Z1398⟩⟩,⟨⟨Z336,(R u98 Z1838 98),(R (R (R Z3224 u118 118) u125 125) u128 128),Z4113⟩,⟨Z663,(R u111 Z2203 111),Z3617,Z663⟩,⟨(R (R (R Z1178 u85 85) u88 88) u119 119),(R (R Z2539 u81 81) u114 114),Z3883,(R (R (R Z1178 u85 85) u88 88) u119 119)⟩,⟨Z1464,Z2934,Z4011,Z1464⟩⟩,⟨⟨(R u65 Z440 65),Z1958,(R u63 Z3269 63),Z4131⟩,⟨(R u16 Z784 16),Z2262,Z3739,(R u16 Z784 16)⟩,⟨Z1251,(R (R Z2646 u119 119) u123 123),Z3925,Z1251⟩,⟨(R u94 (R Z1549 u90 90) 94),Z2992,Z4048,(R u94 (R Z1549 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1694 65) 98),Z3093,Z4071⟩,⟨Z548,Z2053,Z3491,Z4163⟩,⟨Z922,Z2368,Z3813,Z922⟩,⟨Z1366,(R (R (R (R Z2750 u85 85) u118 118) u119 119) u125 125),Z3956,Z1366⟩⟩,⟨⟨(R u65 Z238 65),Z1794,(R u63 Z3137 63),Z4096⟩,⟨Z618,(R u34 Z2119 34),Z3572,Z618⟩,⟨Z1037,(R u111 Z2462 111),Z3860,Z1037⟩,⟨Z1403,Z2863,(R Z3973 u79 79),Z1403⟩⟩,⟨⟨(R Z352 u79 79),Z1854,(R u63 Z3236 63),(R Z4118 u43 43)⟩,⟨(R Z670 u79 79),(R Z2220 u123 123),Z3639,(R Z670 u79 79)⟩,⟨Z1187,Z2594,Z3895,Z1187⟩,⟨Z1473,Z2948,(R Z4023 u43 43),Z1473⟩⟩,⟨⟨(R u65 Z449 65),(R Z1984 u47 47),(R u63 Z3273 63),Z4136⟩,⟨(R u16 Z789 16),Z2269,Z3762,(R u16 Z789 16)⟩,⟨Z1277,Z2656,Z3930,Z1277⟩,⟨(R u63 Z1563 63),(R (R Z3016 u90 90) u114 114),(R Z4054 u43 43),(R u63 Z1563 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1572 63),(R u63 Z3029 63),Z4060⟩,⟨Z498,Z2013,Z3327,Z4143⟩,⟨(R u16 Z794 16),(R Z2300 u47 47),Z3786,(R u16 Z794 16)⟩,⟨(R u18 Z1303 18),Z2690,Z3939,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1732 98),Z3113,Z4077⟩,⟨Z594,Z2058,Z3521,Z594⟩,⟨Z941,Z2379,Z3829,Z941⟩,⟨Z1381,(R Z2776 u22 22),(R Z3961 u79 79),Z1381⟩⟩,⟨⟨Z314,(R u34 Z1813 34),Z3188,Z4104⟩,⟨Z631,(R u98 Z2154 98),Z3591,Z631⟩,⟨Z1129,Z2499,Z3875,Z1129⟩,⟨Z1427,(R (R (R Z2906 u118 118) u119 119) u128 128),(R Z3979 u79 79),Z1427⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z1905,(R u63 Z3243 63),(R Z4123 u43 43)⟩,⟨(R Z750 u47 47),Z2252,Z3684,(R Z750 u47 47)⟩,⟨Z1202,Z2623,Z3903,Z1202⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z2963 u125 125),(R Z4039 u43 43),(R u94 (R u86 Z1534 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z3073,Z4064⟩,⟨Z518,Z2019,Z3337,Z4155⟩,⟨(R u18 (R u1 Z833 1) 18),Z2332,Z3792,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1345,Z2700,Z3945,Z1345⟩⟩,⟨⟨Z185,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3122 u123 123) u128 128),(R Z4082 u43 43)⟩,⟨Z611,Z2064,Z3538,Z611⟩,⟨Z963,(R u127 (R u111 Z2420 111) 127),Z3835,Z963⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2815 63),(R Z3966 u79 79),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z320,(R u98 Z1829 98),(R Z3200 u30 30),Z4110⟩,⟨Z637,(R u98 Z2163 98),Z3596,Z637⟩,⟨Z1154,Z2525,Z3880,Z1154⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z2911 u88 88) u118 118) u128 128),Z3997,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1936 98),(R u63 Z3266 63),Z4128⟩,⟨(R u16 Z781 16),Z2258,Z3733,(R u16 Z781 16)⟩,⟨Z1242,(R (R Z2641 u119 119) u123 123),Z3918,Z1242⟩,⟨(R u94 (R u86 Z1541 86) 94),Z2969,Z4045,(R u94 (R u86 Z1541 86) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1669 1) 34),Z3085,(R Z4068 u43 43)⟩,⟨Z542,Z2047,Z3465,Z4159⟩,⟨(R u18 Z891 18),Z2339,Z3806,(R u18 Z891 18)⟩,⟨Z1361,Z2726,(R Z3950 u43 43),Z1361⟩⟩,⟨⟨(R u1 Z211 1),(R Z1770 u43 43),(R u63 Z3128 63),Z4086⟩,⟨Z615,Z2093,Z3543,Z615⟩,⟨(R (R Z967 u81 81) u84 84),Z2435,Z3854,(R (R Z967 u81 81) u84 84)⟩,⟨Z1399,(R u63 Z2823 63),(R (R Z3970 u43 43) u79 79),Z1399⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1839 98),(R u63 Z3232 63),(R Z4114 u43 43)⟩,⟨(R Z666 u79 79),(R u111 Z2207 111),Z3619,(R Z666 u79 79)⟩,⟨(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3884,(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119)⟩,⟨(R Z1469 u30 30),Z2938,Z4017,(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1979 u47 47),(R u63 Z3270 63),Z4132⟩,⟨(R u16 Z785 16),Z2265,Z3741,(R u16 Z785 16)⟩,⟨Z1259,Z2647,Z3927,Z1259⟩,⟨(R u63 Z1557 63),Z2994,Z4049,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 (R u65 Z1695 65) 98),Z3094,Z4073⟩,⟨Z554,Z2054,Z3495,Z4164⟩,⟨Z926,Z2369,Z3816,Z926⟩,⟨Z1367,(R (R (R Z2752 u85 85) u119 119) u125 125),Z3957,Z1367⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z1795,(R u63 Z3138 63),Z4097⟩,⟨Z621,(R u34 Z2128 34),Z3574,Z621⟩,⟨Z1038,(R u111 Z2463 111),Z3861,Z1038⟩,⟨Z1404,Z2880,(R Z3975 u79 79),Z1404⟩⟩,⟨⟨Z386,Z1866,(R u63 Z3237 63),(R Z4119 u43 43)⟩,⟨Z671,Z2223,Z3641,Z671⟩,⟨Z1188,Z2608,Z3896,Z1188⟩,⟨(R (R (R Z1499 u85 85) u95 95) u125 125),Z2958,Z4025,(R (R (R Z1499 u85 85) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u111 Z1986 111),(R u63 Z3274 63),Z4137⟩,⟨(R u16 Z790 16),Z2271,Z3763,(R u16 Z790 16)⟩,⟨Z1280,Z2665,Z3931,Z1280⟩,⟨(R u63 Z1566 63),(R (R Z3017 u90 90) u114 114),Z4055,(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1573 63),(R u63 Z3031 63),Z4061⟩,⟨(R (R Z509 u66 66) u90 90),Z2014,Z3328,Z4147⟩,⟨(R u16 Z795 16),(R Z2302 u47 47),Z3787,(R u16 Z795 16)⟩,⟨Z1341,(R (R Z2696 u84 84) u114 114),(R Z3940 u79 79),Z1341⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),Z4078⟩,⟨Z600,Z2059,Z3524,Z600⟩,⟨Z960,(R u127 (R u111 Z2411 111) 127),Z3830,Z960⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2808 63),(R Z3963 u79 79),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z316,(R u98 Z1826 98),Z3194,Z4105⟩,⟨Z632,(R u98 Z2157 98),Z3593,Z632⟩,⟨Z1142,Z2511,Z3877,Z1142⟩,⟨Z1430,(R (R (R (R Z2907 u88 88) u118 118) u119 119) u128 128),(R Z3980 u79 79),Z1430⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R u34 Z1916 34),(R u63 Z3245 63),Z4124⟩,⟨(R u16 Z778 16),Z2253,Z3686,(R u16 Z778 16)⟩,⟨Z1235,Z2624,Z3906,Z1235⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z2964 u123 123) u125 125),Z4040,(R u94 (R u86 Z1535 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u1 Z1663 1) 34),Z3074,Z4065⟩,⟨Z524,Z2020,Z3339,Z4156⟩,⟨(R u18 (R u1 Z836 1) 18),Z2333,Z3800,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1350,Z2707,Z3946,Z1350⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1746,(R u63 Z3125 63),Z4083⟩,⟨(R Z612 u80 80),Z2070,Z3539,(R Z612 u80 80)⟩,⟨(R (R Z964 u81 81) u84 84),(R u127 (R u111 Z2422 111) 127),Z3837,(R (R Z964 u81 81) u84 84)⟩,⟨Z1394,(R u63 Z2817 63),(R Z3967 u79 79),Z1394⟩⟩,⟨⟨Z329,(R u98 Z1836 98),(R Z3201 u30 30),Z4111⟩,⟨Z638,(R u111 Z2197 111),Z3613,Z638⟩,⟨Z1155,(R (R Z2537 u81 81) u114 114),Z3881,Z1155⟩,⟨(R (R Z1446 u84 84) u90 90),Z2912,Z3999,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1942 98),(R u63 Z3267 63),Z4129⟩,⟨(R u16 Z782 16),Z2259,Z3735,(R u16 Z782 16)⟩,⟨Z1247,(R (R Z2642 u119 119) u123 123),(R Z3919 u79 79),Z1247⟩,⟨(R u94 Z1542 94),Z2977,Z4046,(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 (R u65 Z1689 65) 98),Z3087,Z4069⟩,⟨Z546,Z2051,Z3467,Z4160⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2345,Z3808,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1363,(R (R (R Z2747 u118 118) u119 119) u125 125),Z3951,Z1363⟩⟩,⟨⟨(R u65 Z231 65),Z1780,(R u63 Z3135 63),Z4093⟩,⟨(R Z616 u80 80),Z2106,Z3553,(R Z616 u80 80)⟩,⟨(R u18 Z971 18),(R u16 Z2448 16),Z3858,(R u18 Z971 18)⟩,⟨Z1400,(R u63 Z2824 63),(R Z3971 u79 79),Z1400⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1841 98),(R u63 Z3233 63),(R Z4115 u43 43)⟩,⟨(R Z667 u79 79),(R u111 Z2209 111),Z3620,(R Z667 u79 79)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3885,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R Z1470 u30 30),Z2946,Z4018,(R Z1470 u30 30)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1982 u47 47),(R u63 Z3271 63),Z4133⟩,⟨(R u16 Z786 16),Z2267,Z3756,(R u16 Z786 16)⟩,⟨Z1273,Z2652,Z3928,Z1273⟩,⟨(R u63 Z1560 63),Z2997,Z4050,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R Z1729 u2 2) 34),Z3096,Z4074⟩,⟨Z558,Z2055,Z3496,Z4165⟩,⟨Z934,Z2370,Z3817,Z934⟩,⟨Z1369,Z2755,Z3958,Z1369⟩⟩,⟨⟨Z300,(R u34 Z1800 34),(R u63 Z3139 63),Z4100⟩,⟨Z622,(R u98 Z2145 98),Z3575,Z622⟩,⟨Z1039,(R u111 Z2466 111),Z3866,Z1039⟩,⟨Z1407,Z2881,(R Z3976 u79 79),Z1407⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z1867,(R u63 Z3238 63),(R Z4120 u43 43)⟩,⟨(R (R Z719 u70 70) u80 80),Z2235,Z3651,(R (R Z719 u70 70) u80 80)⟩,⟨Z1190,Z2615,(R Z3897 u79 79),Z1190⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z2959 u123 123) u125 125),Z4034,(R u94 (R u86 Z1528 86) 94)⟩⟩,⟨⟨(R u65 Z452 65),Z1988,Z3317,Z4138⟩,⟨(R u16 Z791 16),Z2276,Z3765,(R u16 Z791 16)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2673,Z3934,(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 Z1568 63),(R u63 Z3019 63),Z4056,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u16 Z1625 16),(R u63 Z3036 63),Z4062⟩,⟨(R (R Z510 u66 66) u90 90),Z2016,Z3333,Z4153⟩,⟨(R u16 Z796 16),(R u111 Z2313 111),Z3789,(R u16 Z796 16)⟩,⟨Z1343,(R (R Z2697 u84 84) u114 114),Z3943,Z1343⟩⟩,⟨⟨Z139,(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),Z4080⟩,⟨Z605,Z2061,Z3525,Z605⟩,⟨Z961,(R u127 (R u111 Z2414 111) 127),Z3831,Z961⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2811 63),(R Z3964 u79 79),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z317,(R u98 Z1827 98),Z3198,Z4108⟩,⟨Z633,(R u98 Z2158 98),Z3594,Z633⟩,⟨Z1151,Z2512,Z3878,Z1151⟩,⟨Z1439,(R (R (R (R Z2909 u88 88) u118 118) u119 119) u128 128),Z3987,Z1439⟩⟩,⟨⟨Z406,(R u34 Z1922 34),(R u63 (R Z3247 u47 47) 63),Z4125⟩,⟨(R u16 Z779 16),Z2255,Z3688,(R u16 Z779 16)⟩,⟨Z1236,Z2630,(R Z3907 u43 43),Z1236⟩,⟨(R u94 Z1536 94),Z2965,Z4041,(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u34 (R u1 Z1666 1) 34),Z3075,Z4066⟩,⟨Z529,Z2040,Z3341,Z4157⟩,⟨(R u18 (R u1 Z838 1) 18),Z2335,Z3801,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1355,Z2721,Z3947,Z1355⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1752,(R u63 Z3126 63),Z4084⟩,⟨(R Z613 u80 80),Z2083,Z3540,(R Z613 u80 80)⟩,⟨(R (R Z965 u81 81) u84 84),(R u127 (R u111 Z2425 111) 127),Z3839,(R (R Z965 u81 81) u84 84)⟩,⟨Z1395,(R u63 Z2820 63),(R Z3968 u79 79),Z1395⟩⟩,⟨⟨Z332,(R u98 Z1837 98),(R u94 Z3222 94),Z4112⟩,⟨Z652,(R u111 Z2201 111),Z3614,Z652⟩,⟨(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),(R (R Z2538 u81 81) u114 114),Z3882,(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119)⟩,⟨Z1447,Z2920,Z4007,Z1447⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1955 u70 70) u118 118),(R u63 Z3268 63),Z4130⟩,⟨(R u16 Z783 16),Z2261,Z3738,(R u16 Z783 16)⟩,⟨Z1248,(R (R Z2645 u119 119) u123 123),Z3923,Z1248⟩,⟨(R u94 (R u86 Z1546 86) 94),Z2978,Z4047,(R u94 (R u86 Z1546 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R u65 Z1692 65) 98),Z3092,Z4070⟩,⟨Z547,Z2052,Z3488,Z4161⟩,⟨Z917,Z2367,Z3809,Z917⟩,⟨Z1364,(R (R (R (R Z2748 u85 85) u118 118) u119 119) u125 125),Z3952,Z1364⟩⟩,⟨⟨(R u65 Z233 65),Z1792,(R u63 Z3136 63),Z4094⟩,⟨(R Z617 u80 80),Z2117,Z3560,(R Z617 u80 80)⟩,⟨(R u18 Z972 18),(R Z2456 u47 47),Z3859,(R u18 Z972 18)⟩,⟨Z1401,(R u63 Z2826 63),(R Z3972 u79 79),Z1401⟩⟩,⟨⟨(R Z351 u79 79),Z1852,(R u63 Z3234 63),(R Z4116 u43 43)⟩,⟨(R Z668 u79 79),(R u111 Z2214 111),Z3632,(R Z668 u79 79)⟩,⟨(R (R (R Z1181 u85 85) u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3886,(R (R (R Z1181 u85 85) u95 95) u119 119)⟩,⟨(R Z1471 u30 30),Z2947,Z4019,(R Z1471 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1983 u47 47),(R u63 Z3272 63),Z4135⟩,⟨(R u16 Z787 16),Z2268,Z3758,(R u16 Z787 16)⟩,⟨Z1274,Z2655,(R Z3929 u43 43),Z1274⟩,⟨(R u63 Z1562 63),(R (R Z3015 u90 90) u114 114),Z4053,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1730 98),Z3111,Z4075⟩,⟨(R Z560 u79 79),Z2056,Z3501,Z4166⟩,⟨Z935,Z2376,Z3826,Z935⟩,⟨Z1370,Z2761,Z3959,Z1370⟩⟩,⟨⟨Z308,(R u34 Z1801 34),(R u63 Z3140 63),Z4102⟩,⟨Z628,(R u98 Z2148 98),Z3579,Z628⟩,⟨(R Z1046 u22 22),(R (R Z2487 u80 80) u128 128),Z3873,(R Z1046 u22 22)⟩,⟨Z1412,Z2883,(R Z3977 u79 79),Z1412⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z1892,(R u63 Z3240 63),(R Z4121 u43 43)⟩,⟨(R u16 Z725 16),Z2240,Z3680,(R u16 Z725 16)⟩,⟨Z1191,Z2616,Z3901,Z1191⟩,⟨(R u94 Z1529 94),(R (R Z2960 u123 123) u125 125),Z4035,(R u94 Z1529 94)⟩⟩,⟨⟨Z455,(R u111 Z1993 111),Z3318,Z4139⟩,⟨(R u16 Z792 16),(R Z2297 u47 47),Z3773,(R u16 Z792 16)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2678,Z3936,(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 Z1569 63),(R u63 Z3023 63),Z4057,(R u63 Z1569 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
