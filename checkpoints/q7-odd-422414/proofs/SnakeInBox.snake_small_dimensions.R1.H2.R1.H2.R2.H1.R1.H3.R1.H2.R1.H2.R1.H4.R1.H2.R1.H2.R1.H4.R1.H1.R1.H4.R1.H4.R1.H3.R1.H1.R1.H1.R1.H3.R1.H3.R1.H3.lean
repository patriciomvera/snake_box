import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4058562945784431820814) (lf 4501428942933745877066) (lf 133051376877596)) (node (lf 7674638256168252833928) (lf 101717107974297) (lf 127558852821190) (lf 12483231802)) (node (lf 1286173) (lf 127007486189767) (lf 134156727894194) (lf 16241279088)) (node (lf 1876141) (lf 53331750412361) (lf 3326251) (lf 1876141))) (node (node (lf 1400975) (lf 97318524526737) (lf 68725987057749) (lf 10604216350)) (node (lf 47830836371475) (lf 846779546229620890) (lf 67627280850987) (lf 126457662455886)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 7986896983) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 120410953392339) (lf 3309933) (lf 3825541159))) (node (node (lf 43432789811215) (lf 133053390684339) (lf 6376054863) (lf 11677769774)) (node (lf 119307280507029) (lf 12684992669) (lf 68727060930667) (lf 14630518874)) (node (lf 1318945) (lf 15772377291) (lf 8255332411) (lf 1318945)) (node (lf 58827831894059) (lf 16443482325) (lf 9664593936) (lf 58827831894059))) (node (node (lf 44532435656719) (lf 4353710855362368028694) (lf 133056612303075) (lf 126456051843126)) (node (lf 32437673631771) (lf 103366442483872) (lf 7449927759) (lf 15436914790)) (node (lf 10805829777) (lf 61028331806795) (lf 974911) (lf 10805829777)) (node (lf 4094042157) (lf 118211594469526) (lf 10201464856) (lf 4094042157)))) (node (node (node (lf 92919001391241) (lf 97318524477583) (lf 121510733439179) (lf 100066161770526)) (node (lf 99516339658901) (lf 12416622745) (lf 1908841) (lf 14630469699)) (node (lf 86322065875085) (lf 126457663258823) (lf 68727597867123) (lf 16241361010)) (node (lf 56628540203047) (lf 62128917192777) (lf 3178821) (lf 56628540203047))) (node (node (lf 1663147) (lf 11879686289) (lf 121510733389981) (lf 14362001443)) (node (lf 118208171548823) (lf 846779546229620890) (lf 4501501009324950503466) (lf 13825409102)) (node (lf 17044242358287) (lf 12175256455500821782594) (lf 7986667575) (lf 17044242358287)) (node (lf 12416524455) (lf 119861130461395) (lf 85771570872336) (lf 12416524455))) (node (node (lf 43433863667727) (lf 12685058227) (lf 436900847076180000) (lf 11677859886)) (node (lf 119307817394325) (lf 4228341791) (lf 110016382146554406048989228) (lf 14630649946)) (node (lf 18144022437905) (lf 7315628109) (lf 68727732019293) (lf 18144022437905)) (node (lf 11745468587) (lf 65426915254295) (lf 85772107743256) (lf 11745468587))) (node (node (lf 97316511015049) (lf 101717107859607) (lf 958565) (lf 12214796342)) (node (lf 50031738740763) (lf 811075) (lf 508967238281003088) (lf 16242221170)) (node (lf 10805780625) (lf 4058707078566841499662) (lf 549504033107984446) (lf 10805780625)) (node (lf 11611234445) (lf 66526426882073) (lf 86871887822876) (lf 11611234445)))) (node (node (node (lf 109961364504713) (lf 96768768655502) (lf 120960977617050) (lf 119857371365406)) (node (lf 1237015) (lf 33539064422427) (lf 66527500755017) (lf 917571)) (node (lf 103914386137229) (lf 14564270279) (lf 134706483601589) (lf 103914386137229)) (node (lf 127005338443943) (lf 114912791199944) (lf 3162443) (lf 127005338443943))) (node (node (lf 13758505101) (lf 63225878470707) (lf 121510263619740) (lf 917539)) (node (lf 117658348617879) (lf 68723570860061) (lf 129207851638955) (lf 14362124374)) (node (lf 3468267126078467915790) (lf 129206509478091) (lf 545000433883217976) (lf 3468267126078467915790)) (node (lf 11879653513) (lf 6241853525) (lf 102264245534736) (lf 11879653513))) (node (node (lf 96217938927759) (lf 12416622741) (lf 1859683) (lf 102266795671606)) (node (lf 119309428007049) (lf 1548473) (lf 130307430383788) (lf 827488)) (node (lf 53328528777241) (lf 14832771277) (lf 563017031415988284) (lf 53328528777241)) (node (lf 15772000427) (lf 4353854988144777674774) (lf 102264782405656) (lf 15772000427))) (node (node (lf 114910844559501) (lf 101167352037526) (lf 2007269) (lf 117660227125306)) (node (lf 12550643867) (lf 1876169) (lf 1990771) (lf 15435956326)) (node (lf 417827) (lf 113813078204559) (lf 3293443) (lf 417827)) (node (lf 15906349229) (lf 53332287234073) (lf 113260167282716) (lf 15906349229)))) (node (node (node (lf 1269901) (lf 62125695688745) (lf 53332555817037) (lf 128653464518686)) (node (lf 47830836387863) (lf 4501284810151336230938) (lf 128108608430249) (lf 119860592590926)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 8121147495) (lf 6936696433977169445004)) (node (lf 126455515512999) (lf 1728595) (lf 3162467) (lf 126455515512999))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 6510338079) (lf 113261375242286)) (node (lf 2066179465188917542920) (lf 12685107381) (lf 129758144315562) (lf 14362214486)) (node (lf 87971601793174) (lf 15772262603) (lf 8389615707) (lf 87971601793174)) (node (lf 15637749897) (lf 14295916693) (lf 9664462864) (lf 15637749897))) (node (node (lf 13892837519) (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 119858981978166)) (node (lf 7969822186296669536392) (lf 12416589985) (lf 7584210991) (lf 917600)) (node (lf 88521357631633) (lf 14832738445) (lf 1007711) (lf 88521357631633)) (node (lf 15772115115) (lf 118211661586583) (lf 10201333784) (lf 15772115115))) (node (node (lf 7674566190327676371080) (lf 66524279136297) (lf 4353927054535982596134) (lf 126456320278586)) (node (lf 14698143899) (lf 125358554317000) (lf 4501537041969656250418) (lf 15704391786)) (node (lf 1417385) (lf 114363102445710) (lf 3326245) (lf 1417385)) (node (lf 26941189349391) (lf 119311374647496) (lf 15369207836) (lf 26941189349391))))) (node (node (node (node (lf 1543626759) (lf 4058562945234340462606) (lf 4501428942933745877018) (lf 10469965852)) (node (lf 3422740499) (lf 12416639145) (lf 127558852821158) (lf 12483264570)) (node (lf 33537319477275) (lf 127008023060679) (lf 134156727763122) (lf 983152)) (node (lf 1876149) (lf 62128917192783) (lf 3326259) (lf 1876149))) (node (node (lf 1663119) (lf 11879702697) (lf 68725987057741) (lf 11677319203)) (node (lf 30238650327047) (lf 103366643826858) (lf 58830516477995) (lf 128656685744206)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 7986896951) (lf 8117414157133615890572)) (node (lf 7046766631) (lf 133605092925651) (lf 3187075) (lf 7046766631))) (node (node (lf 43433863553039) (lf 133053390700723) (lf 6376054815) (lf 15369355310)) (node (lf 101715094462601) (lf 851282596235411612) (lf 62129722712141) (lf 15369715802)) (node (lf 18144022470681) (lf 1679437) (lf 8255266907) (lf 18144022470681)) (node (lf 10994520702001000833058) (lf 14832803989) (lf 133050571571216) (lf 10994520702001000833058))) (node (node (lf 44533509529617) (lf 4353710854812276670486) (lf 827491) (lf 128655075131446)) (node (lf 50029859676187) (lf 581699) (lf 7449927727) (lf 15705350250)) (node (lf 88521223381137) (lf 61028331806791) (lf 909407) (lf 88521223381137)) (node (lf 7315365933) (lf 1777753) (lf 133051108442136) (lf 7315365933)))) (node (node (node (lf 110511187435657) (lf 792729753094504590) (lf 121510733439131) (lf 102265185058846)) (node (lf 117108525703317) (lf 12416524441) (lf 66528037642343) (lf 786499)) (node (lf 103914386186389) (lf 126458200129735) (lf 68727329415253) (lf 1015928)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 3195205) (lf 88859811084653856798556166))) (node (node (lf 909820593553129612) (lf 11879653521) (lf 121510666338508) (lf 786467)) (node (lf 118209782161559) (lf 102816283967642) (lf 4501501008774590709802) (lf 13825441870)) (node (lf 3468267126628559306774) (lf 12175328513094859710530) (lf 66528440295513) (lf 3468267126628559306774)) (node (lf 11342766217) (lf 133055269994707) (lf 86871082516496) (lf 11342766217))) (node (node (lf 10671497359) (lf 12148170901) (lf 436900847076114464) (lf 133052584837166)) (node (lf 101715094446217) (lf 4228309039) (lf 130307900154029) (lf 133055537627226)) (node (lf 53328528793625) (lf 14027432139) (lf 68727329366109) (lf 53328528793625)) (node (lf 129204361732267) (lf 65426780905495) (lf 86871619387416) (lf 129204361732267))) (node (node (lf 114908697059465) (lf 100617327796375) (lf 1876195) (lf 12214829110)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 508967238281003056) (lf 1876088)) (node (lf 725166411895472272) (lf 4058707078566841466894) (lf 3162371) (lf 725166411895472272)) (node (lf 15906218155) (lf 66526963769429) (lf 95667980976156) (lf 15906218155)))) (node (node (node (lf 109962438246537) (lf 96218677297294) (lf 120960977551514) (lf 10603986974)) (node (lf 17044108140563) (lf 67623924949019) (lf 66528037642313) (lf 983107)) (node (lf 121506572181645) (lf 15638012103) (lf 134706416615636) (lf 121506572181645)) (node (lf 127005875314855) (lf 114912791199888) (lf 3342667) (lf 127005875314855))) (node (node (lf 11611119757) (lf 92487031319405306755432466) (lf 6510338139) (lf 100067235512366)) (node (lf 117659959230615) (lf 68723570810909) (lf 129758144512202) (lf 15369683030)) (node (lf 88521357615255) (lf 13893214411) (lf 545000433077911608) (lf 88521357615255)) (node (lf 15637815465) (lf 14564368595) (lf 113259361976336) (lf 15637815465))) (node (node (lf 113810124972175) (lf 16443187381) (lf 63229100089443) (lf 12214362166)) (node (lf 6789122479188201341064) (lf 12685025441) (lf 7584211051) (lf 1876064)) (node (lf 53328528777233) (lf 15906513101) (lf 563017030879117372) (lf 53328528777233)) (node (lf 12550791339) (lf 4353854987594686316566) (lf 113259898847256) (lf 12550791339))) (node (node (lf 114910844559497) (lf 100617260679318) (lf 1892455) (lf 119859250413626)) (node (lf 14698127515) (lf 1745101) (lf 4501537042520553046098) (lf 133056342933606)) (node (lf 811043) (lf 114363102478534) (lf 3326211) (lf 811043)) (node (lf 15906218125) (lf 66526963769369) (lf 117658213859356) (lf 15906218125)))) (node (node (node (lf 1400973) (lf 62125695688721) (lf 68725987057755) (lf 10604118046)) (node (lf 30238247673863) (lf 4501284810151336165402) (lf 128108541542600) (lf 13825212494)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 8121147479) (lf 8117288054694580748428)) (node (lf 126456052383911) (lf 50033618231379) (lf 3309923) (lf 126456052383911))) (node (node (lf 112711552966797) (lf 133603213631667) (lf 6376087639) (lf 117659421818926)) (node (lf 3246771085906328846344) (lf 12685107373) (lf 1062978719843958954) (lf 133055269191766)) (node (lf 87971601793166) (lf 129207314800843) (lf 8389615675) (lf 87971601793166)) (node (lf 8560118009301034123400) (lf 14832836821) (lf 15369109520) (lf 8560118009301034123400))) (node (node (lf 13892968591) (lf 1499191) (lf 133606435250403) (lf 12214599734)) (node (lf 7969822190145161576584) (lf 1515697) (lf 7449960551) (lf 16241279072)) (node (lf 10805829789) (lf 15906480269) (lf 1007679) (lf 10805829789)) (node (lf 1053944579064430763) (lf 118761685926086) (lf 15369175064) (lf 1053944579064430763))) (node (node (lf 7674638247921714299016) (lf 66524279136281) (lf 4353927054535982366758) (lf 128655343566906)) (node (lf 120409073901723) (lf 1630279) (lf 134706483716275) (lf 133056611369066)) (node (lf 1482921) (lf 113813011087502) (lf 3211559) (lf 1482921)) (node (lf 61026049777679) (lf 119311240331416) (lf 126454307012636) (lf 61026049777679))))) (node (node (node (node (lf 2617368583) (lf 97318524510375) (lf 4501428942933745811482) (lf 10469998620)) (node (lf 5570256915) (lf 12416639129) (lf 127558852591782) (lf 13825065027)) (node (lf 33537051025429) (lf 127008023109831) (lf 133605831098546) (lf 1015920)) (node (lf 125356406571176) (lf 53331750412305) (lf 3309885) (lf 125356406571176))) (node (node (lf 1400987) (lf 97318524493969) (lf 68725987057693) (lf 12214255651)) (node (lf 47832447049751) (lf 103366643826842) (lf 4501501009324950700106) (lf 13825343566)) (node (lf 1302559) (lf 1663051) (lf 7986798679) (lf 1302559)) (node (lf 7046832169) (lf 133605361361107) (lf 3219847) (lf 7046832169))) (node (node (lf 25840603750407) (lf 1482805) (lf 6375989279) (lf 126455514972206)) (node (lf 119307280507017) (lf 4228341815) (lf 68727060930637) (lf 126458467762266)) (node (lf 18144022470673) (lf 6241755211) (lf 8255266875) (lf 18144022470673)) (node (lf 10994736881380184383522) (lf 16443416725) (lf 9664659472) (lf 10994736881380184383522))) (node (node (lf 79724190736521) (lf 101717107957927) (lf 860261) (lf 12214730806)) (node (lf 50031738724379) (lf 614467) (lf 7449731119) (lf 917605)) (node (lf 10805813401) (lf 61028331806735) (lf 909375) (lf 10805813401)) (node (lf 11879686315) (lf 66526963769431) (lf 10201530392) (lf 11879686315)))) (node (node (node (lf 110512261177481) (lf 96768768688294) (lf 120960977617098) (lf 113260301500446)) (node (lf 116560313385109) (lf 833265998702641304) (lf 62129454243913) (lf 15435874371)) (node (lf 103914386186381) (lf 7047159881) (lf 68727329415221) (lf 103914386186381)) (node (lf 88859811120682653817520134) (lf 114912858316945) (lf 3293509) (lf 88859811120682653817520134))) (node (node (lf 10537279629) (lf 797232803100295312) (lf 121510666338460) (lf 15435874339)) (node (lf 118209782210711) (lf 1548349) (lf 130307900334283) (lf 119861129461846)) (node (lf 3468267126628559306766) (lf 12175328519691929477186) (lf 545000433883349080) (lf 3468267126628559306766)) (node (lf 15637749927) (lf 133055538430163) (lf 95667175669776) (lf 15637749927))) (node (node (lf 11745239183) (lf 16443154611) (lf 436900846807679008) (lf 11677925422)) (node (lf 119307280490633) (lf 4228309023) (lf 130307833233612) (lf 14630715482)) (node (lf 53328528793617) (lf 14832738507) (lf 563017031416119388) (lf 53328528793617)) (node (lf 12550774955) (lf 4353854988144777773126) (lf 95667712540696) (lf 12550774955))) (node (node (lf 114910844559503) (lf 101167352135846) (lf 1908965) (lf 12482797626)) (node (lf 102815008792731) (lf 1679561) (lf 508967238280806448) (lf 1876092)) (node (lf 319523) (lf 4058707078016750108686) (lf 3187075) (lf 319523)) (node (lf 12685025453) (lf 53332287332377) (lf 100066027552796) (lf 12685025453)))) (node (node (node (lf 109962438312073) (lf 1450033) (lf 120410617757850) (lf 15369224222)) (node (lf 17044108140551) (lf 67623924883483) (lf 66528037642281) (lf 1015875)) (node (lf 121508719730837) (lf 13490512009) (lf 134705476960436) (lf 121508719730837)) (node (lf 127005875364007) (lf 114912791167120) (lf 3342675) (lf 127005875364007))) (node (node (lf 13758603405) (lf 102816619602099) (lf 6510338135) (lf 102266258800686)) (node (lf 117659959279767) (lf 68723570745373) (lf 129758144512170) (lf 126458199326806)) (node (lf 88521357615247) (lf 129207314784459) (lf 8389615731) (lf 88521357615247)) (node (lf 12416524425) (lf 14832804051) (lf 117657408552976) (lf 12416524425))) (node (node (lf 113811198713999) (lf 12685058197) (lf 106993846205060452603936802) (lf 113261912113206)) (node (lf 7969714099905612644488) (lf 1548465) (lf 7584211047) (lf 15435874400)) (node (lf 53328528744465) (lf 14027432077) (lf 1007735) (lf 53328528744465)) (node (lf 129205167055019) (lf 119311441748119) (lf 117657945423896) (lf 129205167055019))) (node (node (lf 114910844690577) (lf 1515577) (lf 65427989127207) (lf 12483035194)) (node (lf 120409073885339) (lf 1876173) (lf 4501537042520553046066) (lf 15436021862)) (node (lf 434221) (lf 936862535504150670) (lf 3350935) (lf 434221)) (node (lf 8707709976289488486540) (lf 119311441764505) (lf 119857237147676) (lf 8707709976289488486540)))) (node (node (node (lf 1663117) (lf 62125695639569) (lf 53332555816989) (lf 133051511095326)) (node (lf 47832447000599) (lf 103916399648923) (lf 128108407095464) (lf 13825253454)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 8121147447) (lf 8117414157133615939732)) (node (lf 126456052433063) (lf 63228026216531) (lf 3342691) (lf 126456052433063))) (node (node (lf 1171471) (lf 102266796671155) (lf 6376087631) (lf 119858445107246)) (node (lf 84122774184073) (lf 12685107357) (lf 129207784521898) (lf 14362280022)) (node (lf 87971601760398) (lf 14698537163) (lf 8255332459) (lf 87971601760398)) (node (lf 1400875) (lf 16443449557) (lf 126453501706256) (lf 1400875))) (node (node (lf 113811198828687) (lf 4353710855362368127014) (lf 128658297356515) (lf 12214640694)) (node (lf 7969822190145161560200) (lf 1515681) (lf 7449960527) (lf 983136)) (node (lf 88521357598865) (lf 8707854109071898132620) (lf 974959) (lf 88521357598865)) (node (lf 1417261) (lf 118761685926038) (lf 126454038577176) (lf 1417261))) (node (node (lf 7674638256168252850316) (lf 66524279119897) (lf 4353927053985891008550) (lf 12483166266)) (node (lf 14698373275) (lf 56630687948871) (lf 133605898215603) (lf 15704457322)) (node (lf 1876137) (lf 1712209) (lf 3309863) (lf 1876137)) (node (lf 4058562945784431853606) (lf 1794139) (lf 128653330300956) (lf 4058562945784431853606))))) (node (node (node (node (lf 13745036271623) (lf 97318524510351) (lf 4501428942383386017818) (lf 95668115193886)) (node (lf 1220629) (lf 101717107875993) (lf 127008761233574) (lf 14362001475)) (node (lf 3394471143134332141588) (lf 117661570236615) (lf 2007157) (lf 16241328242)) (node (lf 1368103) (lf 62127843434513) (lf 3350935) (lf 1368103))) (node (node (lf 1663131) (lf 11879702673) (lf 121510733455517) (lf 13825064995)) (node (lf 100615985504407) (lf 103366643761306) (lf 4501501009324950700074) (lf 133054732320846)) (node (lf 18144022454287) (lf 58829979639883) (lf 7986798647) (lf 18144022454287)) (node (lf 11879653543) (lf 133605361377491) (lf 83572547584016) (lf 11879653543))) (node (node (lf 43432789794823) (lf 12416622771) (lf 436900847076180048) (lf 128654538260526)) (node (lf 119309428007063) (lf 4228341807) (lf 68727060930605) (lf 128657491050586)) (node (lf 53328528793629) (lf 6241787981) (lf 8255135803) (lf 53328528793629)) (node (lf 102816082665643) (lf 1761367) (lf 9664692240) (lf 102816082665643))) (node (node (lf 97316511015053) (lf 101717107957911) (lf 893029) (lf 133053121708086)) (node (lf 32437673615379) (lf 680003) (lf 62129856946257) (lf 1876080)) (node (lf 10805813393) (lf 4058707078566841499718) (lf 778303) (lf 10805813393)) (node (lf 12684992683) (lf 53332287348761) (lf 10201563160) (lf 12684992683)))) (node (node (node (lf 110512261243017) (lf 96768768688270) (lf 990912328639266970) (lf 117658348077086)) (node (lf 116560313417877) (lf 1531963) (lf 62129454243881) (lf 15704342595)) (node (lf 103914654638221) (lf 14027399367) (lf 68727597867061) (lf 103914654638221)) (node (lf 100617059377319) (lf 114912858284177) (lf 3342661) (lf 100617059377319))) (node (node (lf 11611021453) (lf 1466419) (lf 121510666272924) (lf 15704342563)) (node (lf 100066162573463) (lf 68723570860085) (lf 130307900334251) (lf 14362083414)) (node (lf 3468267126628559273998) (lf 120410416455883) (lf 545000433883349048) (lf 3468267126628559273998)) (node (lf 12416589993) (lf 1744981) (lf 100065222246416) (lf 12416589993))) (node (node (lf 13892722831) (lf 12685090997) (lf 436899747296051232) (lf 11677958190)) (node (lf 119309428007061) (lf 4228243487) (lf 130307833233580) (lf 14630748250)) (node (lf 18143888220177) (lf 15906480331) (lf 563017031416119356) (lf 18143888220177)) (node (lf 129205167038635) (lf 4353854988144777773078) (lf 100065759117336) (lf 129205167038635))) (node (node (lf 97316510998665) (lf 101167352135830) (lf 1941733) (lf 113262180548666)) (node (lf 120407194837147) (lf 1745097) (lf 508967238012370992) (lf 128658296356966)) (node (lf 352291) (lf 114912858300615) (lf 3195139) (lf 352291)) (node (lf 15906250925) (lf 66526963769417) (lf 102265050841116) (lf 15906250925)))) (node (node (node (lf 1171597) (lf 62125695688749) (lf 1810525) (lf 126454441230366)) (node (lf 30238650343447) (lf 4501284810151336230954) (lf 108807751456828358694338600) (lf 117661569302606)) (node (lf 121508719730829) (lf 14564335817) (lf 8121147507) (lf 121508719730829)) (node (lf 100067236446375) (lf 114912656949392) (lf 3318163) (lf 100067236446375))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 6510338127) (lf 11677491246)) (node (lf 1253401) (lf 11658617006051033448476) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 720663361889681550) (lf 14698520779) (lf 8389615723) (lf 720663361889681550)) (node (lf 15637881001) (lf 16443416787) (lf 119856431841296) (lf 15637881001))) (node (node (lf 11745353871) (lf 16443220149) (lf 106994141352965631956762658) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 1548449) (lf 7584211023) (lf 15704342624)) (node (lf 88521357631641) (lf 15906611405) (lf 1007727) (lf 88521357631641)) (node (lf 15772016811) (lf 119311441649815) (lf 119856968712216) (lf 15772016811))) (node (node (lf 6493974569610265067656) (lf 66524279136309) (lf 4353927054535982596166) (lf 15369453626)) (node (lf 12550660251) (lf 1876181) (lf 4501537042520552914994) (lf 15436054630)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 3178789) (lf 10773348927599370633250)) (node (lf 1433647) (lf 119311441666201) (lf 10469769244) (lf 1433647)))) (node (node (node (lf 1269903) (lf 11879702701) (lf 68725718605853) (lf 10604183582)) (node (lf 30238650327059) (lf 102816351084699) (lf 1925227) (lf 15369617486)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 7986896999) (lf 8117414157133615939724)) (node (lf 1384489) (lf 102158438002440724053245970) (lf 3211625) (lf 1384489))) (node (node (lf 25840603766799) (lf 133053122248883) (lf 6376087583) (lf 11677728814)) (node (lf 101715094462613) (lf 12685058205) (lf 1941613) (lf 14362312790)) (node (lf 87421510402190) (lf 15772278987) (lf 8255332443) (lf 87421510402190)) (node (lf 58827831877675) (lf 14564368533) (lf 128652524994576) (lf 58827831877675))) (node (node (lf 927837191354318991) (lf 4353710855362368126998) (lf 133056343867619) (lf 15369420854)) (node (lf 1269787) (lf 1450145) (lf 7449960495) (lf 1015904)) (node (lf 10805829785) (lf 1695823) (lf 974943) (lf 10805829785)) (node (lf 4094009387) (lf 118761685827734) (lf 128653061865496) (lf 4094009387))) (node (node (lf 7674638256168252850312) (lf 12416639157) (lf 127008828350631) (lf 133053390143546)) (node (lf 981886983952629915) (lf 118211393167559) (lf 134156727894226) (lf 15704490090)) (node (lf 1482925) (lf 53331750412365) (lf 3326247) (lf 1482925)) (node (lf 4058562945784431853582) (lf 67626206978075) (lf 10469900316) (lf 4058562945784431853582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa386c3a707b5 0xd9a387c5b90436 0x1c461c184d7086e 0x1c4e26a84d70d41) (w 0xdda38ac31705f1 0x11da38bc37b061e 0x136432247198a32 0x138c324471b8de2)) (q (w 0x7fa38dc71b09aa 0x122c36e471d807e 0xfcc2ee471f8daa 0x1b641f985e08e43) (w 0x841bb47238e06 0x1c9e1c683768e4b 0x1c8436a472980aa 0xc5c1fd47218dea))) (q (q (w 0x1cb622d84808e57 0x14b2397c3f705f1 0x15a2398c48b0a32 0xe2c2de47338a8e) (w 0xe2c2d547358de2 0x6a413747378c36 0x1cee26a85688e73 0x61c23c473d8a32)) (q (w 0x1d0619d840c8e7f 0x10323a1c1ad0939 0xd2c38a4745874e 0xde23a4c3790e8f) (w 0xe3c17c474b8046 0xbec1e6474d871a 0xdec38b830a8e9f 0x1d4e0ea82128ea3)))) (q (q (q (w 0x11323aac23b04dd 0x10742ff47578e6a 0x75430547598d92 0x9d4298475b8c0e) (w 0xe2c0aa844c8ebb 0x146428d86b48ebf 0x134c26d86f08ec3 0x10cc21a86ac8ec7)) (q (w 0x1bd429286bc8ecb 0x10ec36047618ec2 0x4b23b2c7650d5e 0x146c31d476781d2) (w 0x14a433447698c9a 0x147432b476b8a36 0xdea3b5c76b0d7a 0x147433047498e92))) (q (q (w 0x149c37a476d8a32 0x104a3b6c76d0cd2 0xcf43b7c37b003e 0x10cc21c86108ee3) (w 0x1b0421f86128ee7 0x7040ff47738ee6 0x1dde1f2844c8eeb 0x1de635683050d89)) (q (w 0x1464365845b0d89 0x2b409f477b8a2e 0xf741de84fe8efb 0x94c28a477f8746) (w 0xc3c18b83de8f03 0x1e16245847a8f07 0x12e23c3c48b0a65 0x1e2e10787898046))))) (q (q (q (q (w 0xb340a58097025d 0x1e3e123823c8f1b 0x17f23c8c2dd0279 0x1e4e2fa85f10676) (w 0x6123cac1950905 0x2a409e47978512 0x29c05486568f33 0x17409d479b8272)) (q (w 0x1e7e02b86328f3b 0x1a0a3d0c2c50c15 0x19ca3d1c6730a72 0x163a3d2c0f101e6) (w 0x1e9e2bc82eb0aea 0x1e5a3d4c30506e5 0xfd439747978516 0x1eae02c86988e5f))) (q (q (w 0x1a5a3d6c0590d35 0x1ebe3d6843500b2 0x1ec621b84410d5d 0x10d431f47af8f5e) (w 0x10cc36747b38c76 0x8bc14c47b58dbe 0x1ee628d870a8f6f 0x147432a47bb8d7e)) (q (w 0x14a430747bd8d52 0x72410747bf8c12 0x195c1f286688f83 0x146c36e47c38cb6) (w 0x16409d47c58d5e 0x6123e4c0f70f8f 0x1bb432787cb843e 0x1f3e02e820e8f9b)))) (q (q (q (w 0x193a3e8c5350aa1 0x6123e6c7cd0446 0x162417547d38d66 0x1f5637681848b13) (w 0x1f5e338851b0d01 0x1f66307851b0c3d 0x1f6e304851d0c3d 0x1f7630d84d70c19)) (q (w 0x15d60bb85750af1 0x104a2bcc05b0425 0x15c09d47df867a 0x110c21a86128fc3) (w 0x11ac23885008fc7 0xa9401282a28fcb 0x19d421a86708fcf 0x1fae0e9863e8fd3))) (q (q (w 0x3dc3f6c057027d 0x1fc60ea84b88fdf 0x1b723f9c05d027d 0x12d23fac65b0a3a) (w 0x10d422547f788b6 0x1fee17f83788ff3 0x9541e18115011d 0xde4011837284ab)) (q (w 0x181c16486348ffb 0xb3c163860a8fff 0x146c35947ff8ffe 0xcf420648018dd6) (w 0x186c26986189007 0x201e0ca8484900b 0x1832404c1950425 0x1862405c61709c2)))))) (q (q (q (q (q (w 0x15a2406c60d09ba 0x74c109480f8a6a 0x185c3c2861a9023 0x204e30b861b09aa) (w 0x1f8c35784390c1d 0x1b5421c86168fc7 0x18742298618902b 0x1b6c22986d6902f)) (q (w 0x23a40cc8170872 0x10e4369481b8496 0x10a408d481d8c2a 0x187c28c8812903f) (w 0x17dc07186c09027 0x11ac23884fe9043 0x20960e9820e9047 0xb3c100482780b6))) (q (q (w 0x136c26a86f89053 0xae411a82a29057 0xc5c1a58396905b 0x1922417c37906f6) (w 0x191a418c6f909be 0x20c641884d909a6 0x20ce01384b908c1 0x20d631d83e50c99)) (q (w 0x20de31f84df0dad 0x17dc36f841f0d81 0x79c0f884b89073 0x11bc1a984d09077) (w 0xbbc1798396907b 0x21062848530907f 0x210e15881c10535 0x21160bc817f0519)))) (q (q (q (w 0x211e19283990829 0xa62424c3e90a61 0x8403b484b8462 0x1304253484d8036) (w 0x214624584e8909f 0x214e32c81890d89 0x14c242ac39909e5 0x13042a6485787e6)) (q (w 0x216e11884f490b3 0x21761c5821b09d9 0x154a42fc37d06f1 0x8c413148618562) (w 0x21960e0820290c7 0x219e34d843d0d81 0x187a434c4890a5d 0xefc047486b8a12))) (q (q (w 0x21be18f801290db 0x1882438c15f0ba5 0xac43e8486b90d6 0x15b42b5800090e7) (w 0x15b61f9844e8ad7 0x215a43ac38b09d9 0x13042a9485784f6 0x21e628484f690ef)) (q (w 0x10c243dc27b04c1 0x61c130487d876a 0x1a040e0864c90ff 0x1b6c21b86a69103) (w 0x196c21b86549107 0x1b7421b86a8910b 0x1aac21b86de910f 0x222e07d84109113))))) (q (q (q (q (w 0x219c21984370d31 0x223613d853090cf 0x117a447c4250aa1 0x9c25e445f88d6) (w 0x17da449c0251123 0x57c2ec489590e6 0xdea44bc6dd04f6 0x12fc2a948998676)) (q (w 0x8c25e489b8972 0x10d434b489d8042 0x1d9419d889f8d36 0x10e430648a18f62) (w 0x111430948a3886e 0xcec451c8a30d36 0x75410748a58ee6 0x22a6118825c914f))) (q (q (w 0x22ae32d84390c11 0x13b2456c23109f1 0x1c3c0ff48af897e 0x22ce07c84149163) (w 0x18fa44fc7b1113d 0x22c62b385631162 0x97a45ac1890401 0x22e613d88b7812e)) (q (w 0x22ee31f84390c0d 0x22f636b84390c31 0x79e0f381ed041d 0x13e245fc1a7041d) (w 0x57c2ea48c18732 0xe2c22748c384f6 0x158c2ac84aa889f 0x231e117825c918b)))) (q (q (q (w 0x23262b3856303fd 0x232e33784370ce9 0xd7c3d684330f55 0x10cc33a47ab90ce) (w 0x10cc36248cd8ce6 0x10cc36348cf8daa 0x10dc35048d18dae 0x10dc43848d38daa)) (q (w 0x21c6443889704f6 0x1aaa2c8c5a30b21 0xcec20a48d58a12 0xc5418981ba91af) (w 0x236e2af878691b3 0x231246ec1c103f9 0xe9c20a48c58382 0x238626084ec91bf))) (q (q (w 0xdea39cc7390331 0x7c1bb48e3860a 0x239e245852e91cb 0x23a610780250275) (w 0xf74475c3bb05f1 0xdda476c3510f06 0xa410748ef80ba 0x23ce1a6841091e3)) (q (w 0x14ba47ac3b505f1 0x62423c48f78a12 0x23ee11782aa91f3 0x103447ec0270821) (w 0x1032480c3a711ff 0x122c2754903804e 0x241e2b184ee920b 0x13a2484c1d70425))))))) (q (q (q (q (q (q (w 0x158c3ba490b8982 0x1741bd490d8ace 0x1ce639c8272921f 0x1f4115801500f1) (w 0x95c28a49118096 0xcc16081189227 0x245e025813a922b 0x80248cc48b09dd)) (q (w 0x8ec155491b8436 0x247e15d82a6923b 0x18ea3d3c7a702ed 0x17ca490c6390882) (w 0x98a491c6ad01ca 0x24960c4855f0ace 0x249e31d843b0c79 0x1172494c41f0aa5))) (q (q (w 0x3417c445d88d6 0x10dc36b400d82fa 0x10dc31f492b8d46 0xc44183492d8c72) (w 0x10b4179842e925f 0x10be1c5844c885b 0xf72498c02706f5 0xf0427f4933874e)) (q (w 0x24de1d28411126b 0x4aa49cc33b06e5 0x89c107493b8ab2 0x24fe06f812a927b) (w 0x215a479c8f30829 0x26409548578a3a 0x8ec28249418886 0x251623f845e9287)))) (q (q (q (w 0x12124a3c5170ad1 0xda24a4c319061e 0x12924a5c4d70706 0x129629b84d30982) (w 0x6d44a6c3150029 0x3a4164812a929f 0x254e074840492a3 0x150c19380e30809)) (q (w 0xbe41a984b692ab 0xa8a25bc3170e8e 0x4b24abc24d04ae 0x38409549598082) (w 0xfcc299495b8592 0x2024afc48b12bb 0xc141f04961802a 0x14e420d840492c7))) (q (q (w 0x22fe45f821292cb 0x15a2472c02711c9 0x161c2c9496789ca 0xcae000832b0ae6) (w 0x19144b4c5190ad1 0x57409e496b8e36 0x14024b7c05312db 0x3b409d49718476)) (q (w 0x25d6077813a92e7 0x13a24b7c0a912dd 0x2741e849778706 0x25ee04883d092f3) (w 0xda24bec0e30255 0x4ba4bfc041070a 0x2941e849818082 0x25060a589409307))))) (q (q (q (q (w 0x4aa4c2c41d0891 0x193a4c3c2cd014a 0x76448e49898a72 0x26361c0844c9317) (w 0x11224c7c3f30891 0xe1422649918836 0x265620b84489327 0x17aa4cbc3850b59)) (q (w 0x153c20f82ad0242 0x106c2a649998a9a 0x267621284489337 0x254431a499f828e) (w 0x106c32749a18c0e 0x141c4cd864e9347 0x163c17549a59312 0x269e29d85688b1f))) (q (q (w 0x18ca4d4c9830c0d 0x1cc432449ab859a 0x10fc0a589a0935b 0x26b432249a18c0e) (w 0x26b41f9863e935b 0xef41ee80ab0b9a 0x101a4d7c64d0a0e 0xe7c20184190656)) (q (w 0x42b985870b2a 0x17344d080950126 0x188c31b83dd07ea 0x151c1e383af093e) (w 0x18d430380e90866 0x2ac4d085cc8657 0xe5a195c32b0122 0x2b409e837702c2)))) (q (q (q (w 0xd7c179832b00b2 0xe7e24587188657 0x18fa20cc6490e36 0x26bc281823b0656) (w 0x12fc4cd432b89e2 0x18fc32785390a0e 0x106620c86448b2b 0x4fa311c2cd116d)) (q (w 0xbec20c48b780b2 0xdea4d0c3e11337 0xf5c05789af80b2 0x13fc22883f51342) (w 0x266c1ed49a18b2a 0x26c601e812e9337 0x266a4d9c37d0895 0x165427f84511342))) (q (q (w 0xcae31e832b0c9a 0x193c2cac41b088d 0x192438d88509343 0xdf44d048518c8a) (w 0x18fc1858373106a 0xcae31e832b124e 0x249e270848b12ed 0x18fc32684bf0c92)) (q (w 0x26d629c85689343 0x191419589a10c71 0x268615882988657 0x3f431a87ff0a76) (w 0x17ac06f80f9045e 0xf04327850301e6 0xcae1958415081a 0x26de1ed833f0611)))))) (q (q (q (q (q (w 0x7401385391331 0x141c25f863d1333 0x13fc32783c1078a 0xcae1958341095a) (w 0xa62256c0230275 0xe5a4dcc2b101ca 0xdf422349bb82d2 0x26fe493864c937b)) (q (w 0x1c621cfc39f0c99 0x269c31a471985f6 0x270e1f4888c9383 0x13424e2c37d09d1) (w 0x266425e49c783d6 0x190c17984bf138e 0x193c1e083c50a0e 0x2666195845b09fe))) (q (q (w 0x12f4240833f060d 0x26664cc863c938f 0xf044cc8903126d 0xcae195845b09fe) (w 0x1532481c30907b5 0x193c27f89378a0e 0xdcc17d839e9333 0xe7e322871b0c92)) (q (w 0x19241cf89bf0c71 0xc2c1b9439f8c8a 0xe2c0a6844a937f 0x16402786070b5a) (w 0xe7a4e4c43306ee 0xd3c25f899908a2 0x193c20d853906a6 0xe7e321832b05f2)))) (q (q (q (w 0x9b24ccc3e3088d 0xe7c31f49cb8332 0xb3411d8632873f 0x5ec0cc49cd8ffe) (w 0x103431e49cf84da 0xbe41ab834f073e 0x8f21cfc6430656 0x120c0c989d183b2)) (q (w 0x1414126851493a7 0x275e22d89d589fe 0xcae321832b073e 0x18e21cfc0e90805) (w 0x193c20d89c912ee 0x122c38d84bf06a6 0x1914324863f0c9a 0x18e44e289be9393))) (q (q (w 0x272417c83a312ee 0x192438d864d0916 0x191419584bf0c86 0x4742f549c58c7e) (w 0x50415680df0206 0x14e420d84008207 0x10cc4e283250c9e 0x271631f832b0732)) (q (w 0x18e24e4c4350799 0x19342458977137e 0xd3c1a986490e36 0x18f41d383a505f2) (w 0x12fc321863f138a 0xf7a4e2c6450656 0x276e05689d98612 0x111a4eec28304d9))))) (q (q (q (q (w 0x278631c89df8706 0x278e25e80250825 0xff41d487a913c1 0x2786327841b0866) (w 0x65a4f2c52b09d1 0x12740c28483046e 0x5ec22d89d293cf 0xf6413889d093a7)) (q (w 0x1e5c4e981ad090e 0x24dc28089e702f6 0x278441a83f30b9a 0x12f432785390836) (w 0xbe41a783530996 0x116c19584bf0c86 0x24de3268649138a 0x5e40f5849d138d))) (q (q (w 0x6b43a78486938f 0x10cc32189e713a6 0x12023a7c45b097a 0x13a424489d1860e) (w 0x274e31c84d70706 0x12fc4e9833f0e9d 0x1da431d86490732 0x271c1db8501106a)) (q (w 0x116c19589370746 0x121a3a7c643138a 0x27223a1c4810e86 0xe9c31d8769106a) (w 0xcac1cc874f0c7a 0x271422d874305f6 0x12f2195c63f0c86 0x12ea392c33f0e4a)))) (q (q (q (w 0x105c22344bb8672 0x24de0a884488e9f 0x27161c18435088d 0x18d24e3c71b0ad1) (w 0x14642b482c503b2 0xbe419884b90c9a 0xfea4e4c32b0c86 0x1c641ed83e10156)) (q (w 0x10cc29c89c90c66 0x114431f864d0916 0x190c17c83310966 0x9447947198656) (w 0xcc425c87190c7a 0x1c6632182f90656 0x10324e4c58d05d5 0x105c20d863d066a))) (q (q (w 0x24b448183e313be 0x191431f87190c72 0x1c6c324864305f2 0x14e421f85688e33) (w 0xcc44de89be93a7 0x20d420d89df0c72 0xbe431f863b0876 0x278638c86430c92)) (q (w 0x18e4490883513bd 0x105c1a889bf0c7e 0x278431e8335081a 0x192432182f90e32) (w 0x24860ec84b88e33 0xda238cc7190c9d 0x106c22549e18082 0x27a607e841493cf)))))))) (q (q (q (q (q (q (q (w 0x27024f5c0250829 0x270625c8415053e 0x10124a9c54712a5 0x12ca4f6c54701ca) (w 0x106c4e249b7936e 0x25ae29c896a938b 0x27be31d88351389 0x18d24e6c9cd0c0d)) (q (w 0x27bc32449f1858a 0x14c1cb49ef8c7e 0xcfc4f9c9bf06f6 0x25ac4e6841905f6) (w 0x27bc31c871905e6 0x193428184ff08a2 0x27d61be89be93df 0x193a4fbc1bd052d))) (q (q (w 0xa425949ef93de 0x4e24fdc4b513f3 0x27fe05389fd81ee 0x168426481e30aa1) (w 0xdfc175858d0b2e 0x18e44e284470702 0x14e424f86410c6e 0x40c2a841e38836)) (q (w 0x106c29c844912ca 0x111c19289f48207 0x26940f1841b0206 0xf04327863f106a) (w 0xebc4f78507078a 0x26da081c63b0e32 0x266c32641e389f6 0x26ba264c4ff08a2)))) (q (q (q (w 0x13ee20c82fb067e 0x13ec303814b1321 0x193432489df0c72 0x1cbc2e6863f0836) (w 0x13fc22884c907c6 0x40c38c82f30c86 0x13ee4d586068993 0x141417d84510831)) (q (w 0x13241de81e307b6 0x40c32687190656 0x152c39841038c9e 0x27ca0f1c9df124e) (w 0x27044e6841905f6 0xcac0f186390676 0x140c322851905e6 0x18fc41a84ff08a2))) (q (q (w 0x1c6432681030c7a 0x78e327871b0c92 0xbf431f87110c91 0x10343a083250c72) (w 0x191438c81e30782 0x78e31d81030c7a 0x103220cc7411205 0x78c48183bb0682)) (q (w 0x132638c81030c7a 0xa7c07c87ff1381 0xcec25c84150c9e 0x1464195871b0992) (w 0x40c31e86450c9a 0xf0420c429f8a06 0x18f40f1829f077a 0x22ca081c7190206))))) (q (q (q (q (w 0x22ec219863d0676 0x40e081892d0c7e 0xf6a0f1c2bd0549 0x116c4fc429f860a) (w 0xcac08184198fee 0x132600f813c8207 0xbec1b5454b8272 0x144e23885128b1b)) (q (w 0x14522d0c4710f01 0x11b424d451588e2 0x1276236849c8937 0x1332268c46f09a1) (w 0x11bc26744cd88de 0x19063d58772899f 0xcb238cc3c11225 0xb94194432d85ca))) (q (q (w 0x7160b781c48653 0x8ca24bc465092d 0x5bc0e1417182e2 0x6360b6818c82df) (w 0x115a0c5c16d0315 0x5cc22a41c382e6 0x11560b984588467 0x1f8a22bc4390f19)) (q (w 0x10fc4a844598f5e 0x1e3602b89088f03 0x1af23d5c43312c9 0x21c445147af9186) (w 0x210e29d884290e3 0x22e2461c2c504c5 0xb3412f48b9859a 0x249e21a83d09227)))) (q (q (q (w 0x11324b2c5390801 0x11144ac499b886e 0x2646219899092b3 0x13a24d2c4390255) (w 0x10cc20149ab89aa 0x260e2948982936f 0x25e2409c8130c2d 0x14a42b4497987ce)) (q (w 0x27162ae89e49383 0x22b8c5710001 0x15bc00045738ae6 0x5de2bb81768003) (w 0x1662175c58b05d5 0x1694000456f8b46 0xbae2d282ea8003 0x27222b8c5970ae1))) (q (q (w 0x161c2bf45778b2e 0x16062c385808aff 0x15ca2c1c5870b05 0xba40e145738b0e) (w 0x8ce17482328387 0x70a22ac2e908a9 0x118c11941c388c6 0x115623184548467)) (q (w 0x1c62230c46b08c1 0x110c4c3446388e2 0x162e16388428b0f 0x254a2cbc4371295) (w 0x944194599887e 0x169622189828b47 0x25e238cc51912bd 0x1641bb48338a52)))))) (q (q (q (q (q (w 0x252e17d83729087 0x15a24a9c53912d1 0xa44254495f8a86 0x25e619983768523) (w 0x24d24c1c32f137d 0xedc2824935876a 0x29448949c98a02 0x273619384a49227)) (q (w 0x15a24f2c4dd12bd 0x146c2b449ef9062 0x20c44af864693e7 0x27d607b813a92bf) (w 0x2552494c2b11251 0xe1c4f04955883e 0x27e628a850293c3 0x1f9a4e6c4511399))) (q (q (w 0x14742b44a018476 0x28161cc85029407 0x15a2503c0a5025d 0x14dc4f74a098a6e) (w 0x259619389649417 0x100a506c5230ad1 0x135c2744a0f81ca 0x284e25f84e89423)) (q (w 0x12f450ac1eb09a1 0x15a250cc4b3142f 0x14fc4a34a1b89ae 0x12b62568412943b) (w 0xf3250fc33b0825 0xe641e74a218732 0x289629a89469447 0x15a2513c24104d9)))) (q (q (q (w 0xcec4f74a2989a6 0x15a2515c8e50826 0x3e409d4a2d8a82 0x13741938366945f) (w 0x21ce20f88729463 0x131626384c50f4d 0x4ba519ca1b0c91 0x147c2b44a358132)) (q (w 0x286619d8a18946f 0x4aa51cc0df0b0d 0x107c2014a3b8122 0x14fc50d4a3d81c6) (w 0x190c0c24a3f8a2e 0x290e4ef86489483 0x100251fca3f0c99 0x14242a64a458732))) (q (q (w 0x292629c8a32948f 0x100417d839907b5 0xeb41ed4a4b8e22 0x28fe51f8648949b) (w 0x12fc26084190c8d 0x292428c89c50c8a 0x192c32483830c9e 0x19244ef864d147e)) (q (w 0x277e22d84b2938b 0x271251fc0ab07bd 0xc2b949a39346 0x8c209400386d6) (w 0x29263b48a32938b 0x612527c0f30825 0xd045274a51857e 0x15a426e864714a7))))) (q (q (q (q (w 0x105c31e84250bd6 0x192c28b89a30c9e 0x193420b8a491202 0x10c2524c9a30c7a) (w 0x40a52ac8df01e6 0x295e32189d705de 0x2952521ca491485 0x40c1a082ed05de)) (q (w 0x142442c4a49874e 0x296607988de94ab 0x18cc32580ab1265 0x1734519851d0a2e) (w 0x290c1f1883507e6 0x268e32689a30c7a 0x28ce07e83410825 0x268c32585350c9d))) (q (q (w 0x296e40d80d89487 0x116c52ec1d90979 0x193c29d86350682 0x7ac17684d094bf) (w 0x116c4ef84bd0656 0x268c52f8a4294c3 0x121c189848294bf 0x298e0bc81968627)) (q (w 0x193a532c3830899 0x268c52f86470a6e 0x18d429d864e94bf 0x40c177851494cf) (w 0x140c22e84b112ae 0x18ca258c23b1286 0x181c0a384b1130e 0x37c07a80fb0bd6)))) (q (q (q (w 0x297c5338411081a 0x12c64d1863b1486 0x261e28a85a1139d 0x10c423180f50549) (w 0x8ec17682ef0a06 0x14ec32386350206 0x4e2533c64f0a6e 0x266a4bdc55512f6)) (q (w 0x25ec0a08159132e 0x299c31982fd1352 0x18ec41a8a5f0c8a 0xbbc21880f50aaa) (w 0x14dc323810305da 0x14ec31a84b11486 0x1452081c9a30c9e 0x2884081425784ae))) (q (q (w 0x155452f864505fa 0x40e41a863b1346 0x40c258c9890c79 0x92411f41039346) (w 0x2626155897b854e 0x14f431a8a330c8d 0x24044d1864b0a82 0x292432349018206)) (q (w 0x1c624cbc64f0a6e 0x265c52149a984f6 0x12c408189a31202 0x3c415341039346) (w 0x2912480c1d90963 0x265e5308a57064a 0x268e15d81cf054d 0x288617783031499))))))) (q (q (q (q (q (q (w 0x13da521c9b50c79 0x40c31f4a458732 0x295e048812e8207 0x37252fc23b04d9) (w 0x1094225408f811e 0x10a421382f894cf 0x29ae077891694d3 0x12cc25e83571429)) (q (w 0x29b61c1844a942b 0x12b607781590959 0x902537c1970905 0x29c61398271048e) (w 0x25023a3c3b30e8d 0xd4438a494181be 0xeac20647158776 0x29d611f82a294e7))) (q (q (w 0x1eaa53bc00901b5 0x13045084a7981d2 0xd3c2064a118706 0xd4417c4a7b86ae) (w 0x2826504864694fb 0x272a53fc03700ed 0x149c2b44a818476 0x11542b781769507)) (q (w 0x252e192894a8adf 0x2a1602981590275 0x252e1e6894b0801 0x286450a82f314e5) (w 0x2a1e182848094e7 0x1732544c39d0799 0xecc3a04a8b82aa 0x2a3e027837a951b)))) (q (q (q (w 0x2a461e083b70e81 0x112a549c04f06ed 0x2a5e1c58a9582a6 0xc143a5c74b0f51) (w 0x2a6e075813a9533 0x16b2539c33b14e5 0x104a54ec38b1526 0xe744a54a9f94d2)) (q (w 0x2a8638d8a1c9297 0xf8c4d689bd0f51 0x192c28481030c72 0xeec54649ad8c9a) (w 0x291e29a8a46951b 0x2a8e0818a990c71 0xc14526804f107d 0xdf408186391332))) (q (q (w 0x238a4ccc63f1546 0x18e44cc8aa3867e 0x18f43268aa10206 0x298c26849998c96) (w 0xd441cb84b91292 0x1dc402780210156 0x111c1ef83f30b9a 0xc14326863f135a)) (q (w 0xcec3d4837d11c6 0x193c08186391332 0xdf425f88508ee3 0x1dc422f84b30e4a) (w 0x18e432689990676 0x14fc4a547718206 0x214608186390a2e 0x40c31c8a9d088d))))) (q (q (q (q (w 0x266647284129297 0x252c32449ad8676 0x192c428863d0676 0x26f431d81030c72) (w 0x193431f8771106a 0x214619e87a88ee3 0x191c29e851713dd 0x1f4628487d09297)) (q (w 0x1932531c3190e85 0x1dc632587711296 0x142422384e70a99 0x252e0cc827089cf) (w 0x23aa550c2fb08ed 0xdf43fe4aa5869a 0x40c31c8305088e 0x14e44cb4aa78c7e))) (q (q (w 0x265e3b4895f0c9e 0x191a530c33b14c1 0x265c31e8a611416 0x40c31c8aa70ed2) (w 0x1d024cbc7710c9e 0x2a72505c3a71492 0x18e419d844706fa 0x282431e86490206)) (q (w 0x191438d851912d6 0x193431f864f132e 0x1d0c18c872492d7 0xc14321845b0e5a) (w 0x29261be8724932f 0x13c530c33f06ed 0x18ec5058a42953b 0x193c3b881030c72)))) (q (q (q (w 0x18cc1828a3e9417 0x28fe28c851d0c8a 0x1c3431e899712bd 0xfcc2e68a3f060a) (w 0x40c31c83e3106a 0x28fc1f28a0a92bf 0xf8c41a83f30b9a 0x257c38d81030c72)) (q (w 0x18fc3b8896b0c9a 0x173451f864f1412 0x18e41f1883507e6 0x25ac4af871b0206) (w 0x1dc6326863f0ee2 0x4ea393c3310e4d 0x25ae1bd895f804e 0x1ff24cbc0a50f01))) (q (q (w 0x92411e4a0985fe 0x28fe472813a9417 0x14b247ac34d11e9 0x3cc3ef4a438a12) (w 0x18f421285eb082e 0x18fc3b8864f0836 0xeb2081c1030c72 0xdf454c47718766)) (q (w 0xcfc1bd47df889a 0x120418e8742954f 0x2ee00380ba9553 0x16b2555c35305f1) (w 0xe741e74aad885e 0x2ac63b08568955f 0x462559c5091119 0xbfc3864ab5857e)))))) (q (q (q (q (q (w 0x2ae617f83da956f 0x256255dc41d0809 0xe2c533495981c6 0x2afe4ce85ea957b) (w 0x2ab2560c56509d9 0x2ab655f814102ce 0x2a2e0538a8b085d 0x210255fc45108f1)) (q (w 0x14c09e4ac38ac2 0x2b1e0de84a6958b 0x1d0a564c38b0895 0x5fc2684acb88b6) (w 0x10d42244acd8a2a 0x2b460258a9a959f 0x104a569c41b0cd5 0x139432a4ad5932a))) (q (q (w 0x12e256bc79f00b2 0x74c1534ad983ae 0x19541c1866495b7 0x130425c866295bb) (w 0x86c2768adf897e 0x196c1c2866b0cca 0x16401180210caa 0x16ba3cfc79f15ae)) (q (w 0x173a3cfc79f0096 0xf8c2264ad78152 0x2b8e0ea82aa95c3 0x154a572c58d07bd) (w 0x199433582b115be 0x1f0c1f98ad695cf 0x10745734ad78cd2 0x151c07585ed004e)))) (q (q (q (w 0x9432880f90cb2 0x116c25e4ae781ee 0x2b9e573865a95d3 0x2b3a575c3f3085d) (w 0x12542624acf87ce 0x134c47044c58926 0x16bc227866491c3 0x56c2f6842502c2)) (q (w 0x50409f8ad70cd6 0x196c3cf8ae70276 0x2b9e0ec82aa8f3f 0x21da576c53b0ca1) (w 0x39c2b948778a6e 0x28b628f8a2c95df 0xaaa394c3310e51 0x2bce1538af18492))) (q (q (w 0xa9a57ac65f0309 0x135c3324af781ea 0x2bee0a6842e95f3 0x198c26e87fd0ca9) (w 0xef41d984fe95fb 0x2bf419f837295ff 0x2c0657c865495fb 0x75c0154afd95fa)) (q (w 0x2c162b185949607 0x16562b183e30b29 0x2bfa583c1d5054d 0x16543354b0988b6) (w 0x165657e837d0cb6 0xcec209801f0e91 0x197c57e8715151a 0x194257ccaf90caa))))) (q (q (q (q (w 0x165432c4afd8f02 0x134c332459595f2 0x16562ca8af98cc6 0x12da585c05b06f5) (w 0x2a343a083ab08b6 0x1984331830503ae 0x1c5433284d509a6 0x16c2ca865f06ee)) (q (w 0x116c5448666896f 0xbec2b1855d07c6 0x12f42ca83050cae 0x134c330866303ae) (w 0x12dc32c866509aa 0x22fc0cd8212896f 0x12dc19f8af88b2b 0x18cc26c8664896f))) (q (q (w 0x13c44a244b7896e 0x2be63cf86089513 0xde225bc4b71601 0x8e41514b0d80ba) (w 0x1f40d8894c961f 0xafc57a4b1180f2 0xc844b04b138582 0x111a4b0c0810372)) (q (w 0x116c50b4b158ab2 0x6441064a1793be 0x2abe2908aae962f 0x16ba58cc0e50b15) (w 0x101258dc665070e 0xa2c57a4b1d864e 0x10fc0964b1f8512 0xc0417c4b2181c6)))) (q (q (q (w 0xf6400f84149647 0x228c1b887e30ee6 0x90416882a6964b 0x22ac1388273048e) (w 0x16c46f88bb0312 0x61c3b98021003e 0x228c182881506e2 0xdea1b8cb250fc6)) (q (w 0x228c3f18305003e 0x2c960a985e89157 0xac444d88771179 0x17a407e80250c16) (w 0x105420b8a690c42 0xe8430d8559081a 0x20743f1877305f2 0xe3c3b988a3067a))) (q (q (w 0x129a44dc8a3071a 0x2a4c4514b278382 0x10543b9489b9136 0x2ca60c382009527) (w 0x226a595c4510955 0x226e3b988a3067a 0xdec38a801f081d 0x2074596c33d06e6)) (q (w 0x1f8c1ed87731146 0x2cc61a88396965f 0xbfc44d8a9311ca 0x200c3f188a3165e) (w 0x1dcc19e87731146 0x21ac2794a939146 0x1e9a599c5590abe 0x13cc0df850d0a16))))))))) (q (q (q (q (q (q (q (q (w 0x15642af8563094e 0x11f20dfc48f091a 0x2064599437186e2 0x1f8c3b983a70c3a) (w 0x1c92246ca930732 0xbfc17c848f86a6 0x228c25987e3103a 0x20f449c44f3914a)) (q (w 0x12cc25e81eb09e6 0x1f8c1d383a108be 0x142e45287731146 0x1d0449c871507b5) (w 0x182c25f88608a1b 0x156401280fd0972 0x17a44528415082e 0x1f8c28682ff14d2))) (q (q (w 0x20743b988a30e82 0x11cc310848d0a16 0x1e9e47d84f8891b 0x23ee10981871025) (w 0x2074549cb2d053d 0x246c30d4b2d860a 0x228c19e87729667 0xd5c5348430966b)) (q (w 0x143425c84130742 0x20744a4848708c2 0x1dcc45588df0f52 0xc1459a837b0042) (w 0x228c24686170fc6 0xdec01e8b328a1b 0x16ac2b18567060a 0xdec02d88bb1136)))) (q (q (q (w 0x185c3f18305166a 0x14340c388a3091a 0x143643f8486891b 0x1f8a43fc3051525) (w 0x226e3b988a3165a 0x23cc206835111c9 0x1dcc451840d865e 0x3f44d086749157)) (q (w 0x140c06f85f7045e 0x2a4446f86df084e 0x15642b388a50e82 0xbfc45582f90ee6) (w 0x20743f188a3165e 0x200a4d0c48d0872 0x268422e8a93926a 0x1dcc40e88ab05f2))) (q (q (w 0x228c59782ff1136 0x70425548ab8fc6 0x105c21388948957 0x142424684390ee6) (w 0x22ec19488c4884f 0x61c2c482130b22 0x158c23b847d0922 0xff4451835f0abe)) (q (w 0x10e4368868b0ee6 0x15442a78349091a 0x9407985f70562 0x1424213840f003e) (w 0x1b7c4f486750dba 0x156445e8819067a 0xbec44d88150ee6 0x22ac36d88a3165e))))) (q (q (q (q (w 0xca61d7848d0872 0xca445289eb0979 0x226c455845f0ee6 0xca420682f88653) (w 0x228c40e8b2f05fe 0x13ba194c7e30ee6 0x229420943498912 0x159c10043af8ee6)) (q (w 0x238436f440d8ac6 0x16c1d7870f117a 0xe341be837b003e 0x123421c88a30db2) (w 0x13040df89aa875f 0xe6431586d10d16 0x1dcc19483a70db6 0xd0c24684390fc6))) (q (q (w 0x3f433a86df102a 0x13cc45e88190826 0xebc182881508be 0xe9c451837d0db2) (w 0x1f8c19483a105f2 0x123421c881d0ee6 0x6fe3b988a31332 0x228c0df82ff0edd)) (q (w 0x228c19e87730fc6 0x13c45141bf8ee6 0x7043d386748687 0x15642af88b1037a) (w 0x6fc20586db0732 0x10e42858819117a 0x1dcc19483a7091a 0xf445d88150fc6)))) (q (q (q (w 0xbec1b843438686 0x142c40c837306ee 0x157c2b187a9102a 0x10243f183a71146) (w 0xdc63b98329037e 0x102438b83430db1 0x6fc1a882f91146 0x123421c881d0742)) (q (w 0x1f8c3b9832906e2 0xd0c59489488687 0x1b6438785630ace 0xe3c2dc88bb007e) (w 0xe840df835105f2 0x20743b987e30652 0x123421c88a306e2 0xd4417c82ff1616))) (q (q (w 0xe840df840906e2 0x1f8c45187730652 0xca602b81bf903a 0x8421a1c33710cd) (w 0x3e4433437185be 0xac444443af837e 0x219c3698a690bee 0x84a204c8670826)) (q (w 0x159c131818713ee 0x24419485590abe 0x227c0df80ad110a 0x237c44182310812) (w 0x4fc056888510ce 0x227c1948343075e 0xd640154409837e 0x102433a87eb0826)))))) (q (q (q (q (q (w 0x219c0fb8343075e 0xb7c10743438652 0xe8420a80290813 0x4ec369834305f2) (w 0x6fc44f832910ce 0xd0e0df886701f2 0x83c21880290825 0xd0c17782ed05be)) (q (w 0xca41d788670276 0xebc09d815b037e 0x4fa1a1c1bf0652 0x1dc41ef442781ee) (w 0x19d44fa81be88ef 0xd0c16f8826891b 0x1236194848d0cea 0x105420983b514f9))) (q (q (w 0x23bc279c30f0923 0x6fc19e80f9121e 0x8f2285c3430da6 0x164628284ff049a) (w 0x1022368c0250b29 0x4fc3b7c13d004a 0xf7a3b8c329037e 0x4ea3a3c3790e8e)) (q (w 0x6fc3b9c0eb02b6 0x6f420447a78652 0x156419485670536 0x1b043d385f701ca) (w 0x1b7a204c50b091a 0x1e9c2fb84090562 0xc142ca4409891a 0x9c012890f091b)))) (q (q (q (w 0x2b420487a78276 0xd0c28587650ee2 0x6fa194c1bf0652 0x10264338343945e) (w 0xc22285c1bf00ae 0x1f8e1f083dd0622 0x14123f5c3a70a09 0x9361d384ff049a)) (q (w 0xe9c126823d0a09 0x20560e98988849b 0x6fc02b83710a15 0x159c438826086e3) (w 0xdc40c3850b0abe 0x6fc02b813f0122 0x11fc22e4371875e 0x113e1f9844e8a17))) (q (q (w 0x74c40cc2d7054d 0x225602b877c903b 0x6fc1b88885075e 0xca421a84370d2e) (w 0x226e0ca827086e3 0x1052451c6b30921 0x17409f88a587b2 0xc3c451833d121e)) (q (w 0x10d419e890f11de 0x228e0df83710652 0x98a455c50910ad 0x3e445148b1830e) (w 0xa42ca48a3837e 0x22ee1bc8377060a 0x1b3413d83f311b5 0x141443186ca917b))))) (q (q (q (q (w 0x66c22e817b047a 0xa4487830507b2 0x83c339818703ae 0x159c16f88270422) (w 0x1964048805d0abe 0x10d43568771015a 0xdc419484331146 0x1dc405687a7037e)) (q (w 0xdc402e88a30d5a 0x6fc19484350866 0xdc602c896a8653 0x1d944338305037e) (w 0x121c0d681968ee3 0x190409e47a78902 0x19063b281bf015a 0x624364821b0819))) (q (q (w 0xf402985b70c7a 0x233c1948867037e 0x103632086590ee2 0x1b22431c2db00ed) (w 0x2a4451c5d7117a 0x190432c840d027a 0x6fc3608771119e 0xc141b8440d8eca)) (q (w 0x11ee17d847a917b 0x62436c871f06e2 0x1dc446786410cb6 0x219c0df855f0ac6) (w 0xca420684330c7e 0x157c2b38260881b 0xe6422888ac8c83 0x237c20a84bd1106)))) (q (q (q (w 0x1dc644f85590abe 0x231625c83570861 0x1b6246dc7751255 0x12c194896b8e1e) (w 0x236a4ccc1bf0812 0xca431f85630ace 0x237c4c486751332 0x4e405680230042)) (q (w 0x6fc204803d113e 0x19d44428771081a 0x8401188df1312 0x227c09c80ad0812) (w 0x10261d7840d037e 0x28bc2048059037d 0x6fa204c1bf081a 0x221a3b8c3af0272))) (q (q (w 0x237c44188891156 0x2a43cf85d30046 0x1a5c1d78771015a 0x10dc21a840d037e) (w 0xc1424344098812 0x6fc02c84088ee3 0x19060c486408813 0x13ce1bd84f306ed)) (q (w 0xd0e20483430819 0x1e9a204c30305f1 0x904137440d860a 0x29c40cc817b0352) (w 0x1b1c2c587b491b7 0xca4219863d01be 0x26ac24586cc8f6b 0xdf425c84bf0d92))))))) (q (q (q (q (q (q (w 0x23941bd87790f6a 0x17d40138025078e 0x3e407b867301d6 0x1c3a3bcc433037e) (w 0xca41a181bf02c2 0x1ed438f89068f6b 0x1b64472837d08e6 0x9c47188cf0ef2)) (q (w 0x196a3bcc1bf01f2 0x18fc3bc877d0c82 0x225c0df80910652 0x1de43be865b0686) (w 0x6fc3bc813f037e 0x190421988a28c83 0x6fc3bc813f0152 0xddc17f8b308c83))) (q (q (w 0xcf4209816106f6 0x228e0df87790686 0x1de43be879f0c82 0x10cc31e4641837e) (w 0x2a1c37049078c7e 0x23324ccc46b08da 0x15642b188190956 0x11440148343064a)) (q (w 0x1df43d3833f11a2 0xca418281bf0ef2 0x190445188cf11c6 0x190419489068c83) (w 0x1d1c4b146419146 0x12123a3c30511c6 0xebc09f4779860a 0x9321d7c641037e)))) (q (q (q (w 0x2b42ac85631656 0x24b40e0828f064a 0x10541a0892b0652 0x6fc1d783430266) (w 0x97a451c64110ce 0x220c118887190e2 0x2442af85671146 0xebc1a180ad110a)) (q (w 0x232a451c641037e 0x105401488a31032 0xebc1a1813310ce 0x234a40cc641037e) (w 0x76423089250f4e 0x8bc11f8249054e 0x4cc0488329125a 0x6fc05688850686))) (q (q (w 0x20641d383af07b2 0x2222451c64110ce 0x105c15688870fa2 0xaac15280290826) (w 0x6fc1a181331146 0x20641d38883075e 0xa5a443c64110ce 0x159c43848898382)) (q (w 0x8c404883430abe 0xe9c44188871196 0x6fc1d780ad110a 0xebe32088671032) (w 0x157e36c84370d49 0x1342320c4c10951 0x10dc2d9481983e2 0x243446548718b72))))) (q (q (q (q (w 0x231416b892b054e 0x86c010803d02b6 0xca4496804b10e2 0x8c43381350826) (w 0xf7a438c1bf0686 0x21c42af48838606 0x8c09a84150742 0x6fc1a183af10ce)) (q (w 0xe2c1c387ac8abf 0x21c63c18a0890cf 0x6fc1d780590abd 0xebc19487b2875f) (w 0x10942b686bc8653 0x56c0af85f30baa 0xebc1a18141037e 0xebc35f838b086a))) (q (q (w 0x238435b455f886a 0x157c0b085b48adb 0x10d41d78343037e 0x1ece19e84f28abf) (w 0x27a41d583b50825 0x221e16b82a4910b 0x13ca451c18703f9 0x105c20948c581f2)) (q (w 0x233650a89e29197 0x2aaa22cc3af08b1 0x227c1bb8717107e 0x11642af86d3075e) (w 0x70436b88a10972 0x58419483af037a 0xd0e2af8343037e 0x157c3da88c90651)))) (q (q (q (w 0x231444f43298686 0x157c36983af0eca 0xca6194803d037e 0x15642b186410dbd) (w 0xcec36b83250686 0xebc44f87650652 0xed41d543298abe 0x1ec43d681be8687)) (q (w 0x1eca22cc55f075e 0x157c369889f01f6 0x6fc19487e908b2 0x1b620dfc3af0eca) (w 0x6fc1d786b9086a 0xca60c486d4837f 0x6121d7c09d10f5 0x924120445983ea))) (q (q (w 0x157e188830a8ab3 0x190625a834f0979 0x1d9602180490b55 0x1d94306803f0b65) (w 0xb3c16586088ecb 0x1ec6024812e8f5b 0xf3a194c3290cb5 0x2023d9c0a50a52)) (q (w 0x135c4bb47b58072 0x196429486ac8fd3 0x12d440c82a690f7 0x156c55d48198c82) (w 0x89c2e1489f8ace 0x232637481849143 0x6123e5c2230f95 0x3ec15548cf8cee)))))) (q (q (q (q (q (w 0x19cc162865891a3 0x1e863d0860891a7 0x21ca483c2cb13e1 0x159c22548738a12) (w 0x249600f820e921b 0x1942495c39d136d 0x13ea496c2cd0592 0x3dc56d44fb8f5a)) (q (w 0x25de07b82a68f5b 0x1eb63d68a41039a 0x233c3f081c91249 0xb2c16287ad120e) (w 0x24b43d047ad8f3e 0x26ae49282a69343 0x18540c289e3838e 0xb344f18b1e93d7))) (q (q (w 0x1eb427d89a113d6 0xa2c16d82d105ba 0x13da3d6c2850512 0xed41d644f7873a) (w 0x18540c249e38816 0x27de1c388e093e3 0x239a504c41f10ed 0x27242d048e78ac2)) (q (w 0x106c43b4a718a02 0x2aee0cd820c94fb 0xc1a595c3850895 0x107c3e84b2d8626) (w 0x2cce22d8486965f 0xa8a59ac45b0905 0x6a4106424f849e 0xc9c1b64b37835e)))) (q (q (q (w 0x24ae2ad892a9673 0x239a59dc3b50751 0x79c15348e78a12 0x91c12741e7838e) (w 0xe141c586a4849f 0x106c20e8604967b 0x2d0607b8674967f 0x2d0e2f581510b99)) (q (w 0x2d1630183f30b91 0x2d1e36683f30bad 0x2b40ca88ef0fc5 0x2b400f87909693) (w 0x264e2b389928f23 0x4e25a5c75f0cf9 0x1e46056879105ba 0x2bd25a6c7190cf9))) (q (q (w 0x17ba5a7c8cf058a 0x1d7a5a8c675083a 0x1e443cf4b5387e6 0xfcc5a54b55858a) (w 0x1eb42e885671697 0x70a5abcb550d02 0x19d25acc5750b3a 0x23a25abcb5516ae)) (q (w 0x16c40b0822700a2 0x2d54328890716ae 0x159c4c247918f22 0x2d5607b877c930b) (w 0x19625abc0fb054d 0x196a5adc63d0596 0x263a5aec63f0596 0x1094367498f884a))))) (q (q (q (q (w 0x1a9a5afcb3f0bea 0x142436548d591aa 0x2b0e1f98ac296c3 0x2d8e09d8021054d) (w 0x8fc1554b6581ee 0xb741688b6496cf 0x158455947918f22 0xb2c3244b6987d2)) (q (w 0xb2c31d4b6b8cca 0xb2c3cf4b6d8cae 0x2dc62b3844896df 0x2dc25b9c0211311) (w 0x105c31f8153106a 0x8c02584130b5a 0x13ec09d82bd0bd6 0x8c46f4b71878e))) (q (q (w 0x13ec09d8b7316eb 0x2db45b78b7096e7 0x2dbe27d8b6516e6 0x17ac2d688671529) (w 0x2d74165804b167e 0xaf43cf813b16d6 0x2dbc5ad84fb0ace 0x16ba433c4fb16ca)) (q (w 0x219a59fc5ad0596 0x16ba433c4fb01ee 0x2a5a564c2271592 0x16ac3108613084a) (w 0x18625b7c2270c36 0x2a542d54b7190ee 0x83c306804d0706 0x10942b381d3104e)))) (q (q (q (w 0x219c30d86210c26 0x159c2f48b6f0bd2 0x159c5644a9590ce 0x154c0118ade9593) (w 0x19942ad81d5041e 0xb8415688670cd6 0x2b7c43b866295bf 0x109456482e1055a)) (q (w 0x1994335865b028e 0xb342f685cf0f5a 0x219a54ac867152a 0x2b7e4fa8ac980ae) (w 0x2a52564cac91529 0x1f824facac913ea 0x173c16685cb01da 0x2bd254ac9f510ce))) (q (q (w 0x12c2564c9f1059a 0x219c15e82e1040e 0x2dbe54a87ad13ea 0x27d24f3c38b13cd) (w 0x8e440a8b7381e2 0xb8410f82231592 0x2a5443387ad057a 0x2dcc1524a9593ea)) (q (w 0x25cc4fa82bd152a 0x4e24b9c9f516de 0x141c50249f58166 0x20e65af8838940b) (w 0x2a5630982cd0cb5 0x2dbe33282cd0c35 0x129a5b9c75f0b55 0x156c2a74b7788a2)))))))) (q (q (q (q (q (q (q (w 0x2d4c54a4b798982 0x52c5754b7b8c3e 0x2dbc3348a950b5e 0x219c2b382e1044e) (w 0x2df61668adf12e6 0x2dda5bfc2b905b6 0x2dde0de85650ab6 0x2ddc28088410ccd)) (q (w 0x7541f986630982 0x24945b7866b152a 0x94c3348b7f054a 0xae45be8275048e) (w 0x2b7c4b988670ac2 0x74c59b4841859a 0x263a5bbc0b7051a 0x2ddc4334b7d8ace))) (q (q (w 0x263a5bbc84112e6 0x19a454a85ed0296 0x159c5bb82e1057a 0x19ac1668adf12e6) (w 0x88c5644b77859a 0x219c4208b77043e 0x2bc1ee484195be 0x16ac5bd8b6e96ef)) (q (w 0x25cc4338567044e 0x11e25bdcadf1082 0x1341074b7f8916 0xfcc5b98b8183a6) (w 0x159c5b7861f152a 0x2b7c420897310ce 0xc641c8486796f6 0x5fc4f5497386a6)))) (q (q (q (w 0x2b7e0f881ef02f2 0xa8c15581ed1249 0x2dee26c84ee96e7 0xe4e1c982ed0729) (w 0x6a459b80210421 0x2c06a4395835e 0x283e2a38a0e9707 0x12725c2c0f50821)) (q (w 0x106c3084b87863a 0xc74188872c9713 0x2e2e0c9823c863b 0xcfc4ef845b091d) (w 0x2e3619f84bc891f 0x285a5c7c4d90ad1 0x4842f44b91867e 0x134449481f303e2))) (q (q (w 0x24a63108539097e 0x9c2247c48f1721 0xd041d44b93836e 0x1854177830313aa) (w 0x8ec5374b9588b6 0x1274494860b15be 0x272449a84b513e2 0x116c30a864105f2)) (q (w 0x24a40bc84d09253 0xe8c27f8511078a 0xd043088027060e 0x12d43208b9505f2) (w 0x123c22d86150052 0x24a61798a16878b 0x8dc5caca7104dd 0x2e5e0bd849d14de))))) (q (q (q (q (w 0x8f40c98b930905 0x2e5c28a89f10a02 0xc1c49489d507b2 0x123c30a81d703b2) (w 0xf1425e89df03d6 0x85403d492988b6 0x139410181fd0eca 0x76400d86070ffe)) (q (w 0x6f4306889d03ae 0xc5418783c5097a 0x24a41898187091e 0x1f742b443c588b6) (w 0x12741768a16891f 0x116c24381ad0052 0x1e9a494c3c50e5a 0x2b7c11e4b9383ee))) (q (q (w 0x246a56fc17f032a 0xcfc03d85ab0eca 0x121c0c387ff113a 0x116c49484bd078a) (w 0x1e9a48dc60709b2 0x140456f891b0476 0xbbc18c83210a2a 0x1cb424381ad093a)) (q (w 0x7bc0bf861b078a 0x12d432084d103e6 0xdda1e2c45b1252 0x14ec310491b8676) (w 0x6c03d49298c16 0x6ac0ce8055041e 0x20d641a863e95bf 0x26825cbc3190939)))) (q (q (q (w 0x2e66162828f0f3e 0xfa61f283e90bb1 0xfa42f283e70db9 0x1abc1f985d49737) (w 0x2e7e1f985ca973b 0x2e865cd8b9d0d79 0x1b74507c41d141d 0x1bfa5d1c5670c06)) (q (w 0x841064ba5864e 0x61c0ca8812974f 0x187c1f986129027 0x15c3b74ba98b96) (w 0x2ea45d080ad112a 0x19323b7cb990592 0x1dbc2e6863f07e6 0x29c2a5476f858e))) (q (q (w 0x18cc5d5c15f112b 0x57c02b813c975b 0x1dbc5d6879f014e 0x17a2162c2c7058a) (w 0x5a40b285ab157a 0x1e1430b4abd8282 0x9c417d8187032a 0xf9430780ab07be)) (q (w 0x1ffc309861f0c36 0x1dbc3d682c50f42 0xf8c2b085650592 0xafc4f842c5851e) (w 0x16c45d476f8582 0x1e2e0eb878a8f43 0x187245dcba70421 0x2eb630b8ba7878a)))))) (q (q (q (q (q (w 0x8425d7c5190a2e 0x20925d8c1b3035a 0xbf4493482580ae 0x11740c881849767) (w 0x15242b44bb588d6 0xe0c21b84ed088e 0x36c18a80128a93 0x13642a44bb787be)) (q (w 0x8a41158af48a93 0x2eee1a984b89773 0xa625dec0e10b15 0x3725dfc2b101c2) (w 0x12432a4bc18112 0x8bc28382589787 0x41c14c8551010e 0x15a2043c53b0562))) (q (q (w 0x137c3ba410789be 0x1dd6420892c8533 0x2e72420c285163d 0x110c3d943e987d2) (w 0x24b621d8aae8f67 0x168a58fc0571341 0x10fc51e45a388d6 0x26e629c89b8947b)) (q (w 0x1d9a4aac43d12a9 0x110c503443f887e 0x281e2a28b268ecf 0x275249dc55b1275) (w 0x10d441949d59046 0x20ce29e8a54886b 0x270a227c155089d 0xbb44c149c38a52)))) (q (q (q (w 0x278622289e09307 0x1312203c43b080d 0x110c51a443b88ca 0x1316269890a8887) (w 0x139a51ac4410799 0x147428644e78ac6 0x158e21984488a1b 0x10fa51ec5391479)) (q (w 0xb343b3443f8592 0x29b621b8a6c94ab 0x2992503c4df140d 0x5844884b27886e) (w 0x286e21b8a1a9223 0x27824f2c43d13c9 0x57c55e49e189ae 0x1b7c0a38604957b))) (q (q (w 0x272428a8500973b 0x2f1e183872c978b 0x2c6a5e4c33b09e5 0x159c4ce4b1b844e) (w 0x1aac1c285c69797 0x16a41c285f0979b 0x2f461628bca979f 0xa0c5e9c27f0309)) (q (w 0x2f5e15887d097ab 0x15c5ecc1d7041d 0x2f762b3844697b7 0x2f7e2b3856107a1) (w 0x27ea5f0c44d0d5d 0x29025f1c46b08de 0x28d25f2c28304fe 0xbf437b4a3585fa))))) (q (q (q (q (w 0x156c4474be78d56 0x2fa60488926911f 0x24925f5c2c50ac2 0xc942034bed804a) (w 0x120c189849c880f 0xb142b0878697df 0x1aa44c985c48f0f 0x504162899297e3)) (q (w 0x2fd62b08bb297e7 0x187a5fbc3830c25 0x65430b861b0f0e 0x1e1e1648b991176) (w 0x24f45fcc02906ed 0xe2c30685ab00aa 0x111c309837d0706 0x184c31085e9084a))) (q (q (w 0x1e1c13a82e10ede 0xb1416485670c36 0x1e1e5cc88bb031e 0x2fee37b848b0e15) (w 0x23a25fec0571535 0x1e1e3c38bff80ae 0x1a6c23dc47b1619 0x1c7c36a85b9070e)) (q (w 0x6540c385650ac2 0x1e1c0b08b991176 0x122c23d4c0186fa 0xe0c1c585c50b66) (w 0x15942b08c010e6a 0x2e6445d8195030e 0x11ee1be878702c2 0x2cf402e88f111dd)))) (q (q (q (w 0xdf423d86d90b82 0x2f7223dc78702c2 0x1b62600c2c5083a 0x1e1c0a082c5089a) (w 0xc2a601c47b0ace 0x941bd87170efa 0x65402e820f0052 0x1e12185cb991176)) (q (w 0x1a6c17e85650ac2 0xb142b3844d0daa 0x300c23d8141030e 0x22ec18581950f0e) (w 0x2fc436e47859732 0x5840a082c50f0a 0x1df2185c30b0f0e 0x2f8402b8b9917da))) (q (q (w 0x50423d82c50ace 0x117a185c30b0f0e 0x8c107447b89fa 0x2f860a08bd08f0b) (w 0x16ac5f8c75f0b95 0x2f842f4816702ca 0xb142b386130c42 0xb24185861b0f0e)) (q (w 0x16b40298a608617 0xdf41c1838b0c72 0x1ffc1628567088e 0xb1c1858649051e) (w 0x17ac256863c8f0f 0x12b620b84250836 0x56c07789c512e9 0x109420d85eb0c7a))))))) (q (q (q (q (q (q (w 0x18fc3c389c5882e 0xb1c185828f0ffe 0x18e4029807c8f0f 0x16b41be8383006e) (w 0x2f942e6875f088e 0x21dc15682e10f5a 0x19245cc82c50ace 0xc2c3ff815b058e)) (q (w 0xa3c3ff89c5051e 0x2d0a5f0c2c70616 0x17ac5e88141112a 0x18fc3c3864717c2) (w 0xc2c163828f0ffe 0xb1c185864f1732 0x14c0b08a3e8617 0xe0c1c586390b5a))) (q (q (w 0x111c3c3c63f06fa 0x28fe1628bdc912b 0x9c2256c4ad0c9d 0x2f9411681a71516) (w 0xa3c3ff82c50ace 0xb1c2d68b990616 0x5fc4e287cc9517 0x1e1c51f84ad1516)) (q (w 0xb1c14787ff0616 0x1e1e10a88e0895b 0x18fc16384ad0c91 0x257c47742c7858e) (w 0xb7c2d585b300ba 0xb1c18582c9044e 0x12b61be838b0706 0x1df40488bdf0d5d)))) (q (q (q (w 0x2c3447282fb0fe6 0x89c2dc83870d36 0xc2c5cc82c500ae 0x1fce256837d058e) (w 0x1ffe2dc83870d35 0xb2425687f30c25 0xc1401488fa895b 0x1fce17d82c70592)) (q (w 0xbec3f983d10c1d 0x159c2b0837906ee 0x16c04882c50592 0x204c13847f3858e) (w 0x88c10f89f104fe 0x2e64164830b058e 0x1fcc1bc82fb1027 0x18823f9c2c700b6))) (q (q (w 0xb142b384470836 0x201c30b48fb8592 0x204a51fc2fb05fa 0x9fc44d861705fa) (w 0xb1c111821f13e2 0x204e5cc82c90616 0x204c5f58349147d 0xb1c25682150aca)) (q (w 0xd265cc82c90616 0xb142b380ab17e1 0xc2c16382270b56 0x187a409cb990592) (w 0x226c30b84ef0916 0x9fc25682150aca 0xb1c111821f13e2 0x204c5cc82c90616))))) (q (q (q (q (w 0x184c16483490c1e 0xd2616487f30c1a 0x6543f9c9190c2d 0x8542b2823704da) (w 0x87c4f8827f095a 0x2e6418582c70446 0x200a409c2c90c3e 0x172c30880ab0756)) (q (w 0x111c3af88fb082e 0x16ac25682c50ace 0xe4c16486131732 0xc2c1138349107e) (w 0x226c3f94349858e 0x12b410a85650692 0x88c10f89f104fe 0xc2c164861f1732))) (q (q (w 0x13421a4c813058e 0x6121d5c4b50c82 0x87c13f87f38dd6 0x2cb424341af835e) (w 0xc2c0d78b989007 0xcfc3a841af858e 0x23ee16f813a9027 0xd24163805701f2)) (q (w 0x24b43574a3f8616 0x1b72545c6db0d82 0x171416285670ebe 0x1794163830b044e) (w 0x2c361a48b99014e 0x2d241ee883f0e55 0x39444f86bd064a 0x2e8c3018399073a)))) (q (q (q (w 0x89c138815b02be 0xd2436e8a3f0d9a 0x1bac0c282370e0e 0xc2c1638223043e) (w 0x6bc5cc8b0d04de 0xd241638057027a 0x82409e41af961a 0x2e6416d82df04e2)) (q (w 0x227e1a482c70616 0xe6c25c83410d89 0x12fc470843b0dde 0x2fec245862d0d1a) (w 0x1b843e583cf048a 0x158427784ed0916 0x85416285670aca 0x65404881af095a))) (q (q (w 0x2e64163830b040a 0x246435a439b913e 0x8542b281950736 0x227c05681af095a) (w 0xc2c16383491732 0x1aec28486be835f 0x84c01288fa8737 0xd24163830b00ae)) (q (w 0x11845f741af835e 0x61413f826d046e 0x88c37381950f1a 0xb1c1858b99043e) (w 0xb7c09e4349835e 0xd240138751015a 0x2e6418582c700ba 0xcf44c286c88877)))))) (q (q (q (q (q (w 0x56c3a886d90bfe 0x10ec3be813b0282 0x6bc5cc82c500ba 0x1b62162c2c70692) (w 0x89c2e0813b17e6 0xc2c16382c50d4a 0xe146004349835e 0xb1c02b83488877)) (q (w 0x170421d86d88693 0x1b2416286a5044e 0xd2407585ff01f2 0x186c0d7830b058e) (w 0x520d7c2c9035e 0xae40c242c58642 0xae43f342c78576 0xc2e055826e8593))) (q (q (w 0x11721a4c23b14e1 0x297c21dcbc50326 0x69c52f44ad8476 0x11ac5ea462d9502) (w 0x1ba428486ec913f 0x24660c288fb8dd6 0x6124c2c46b0309 0x14243804a3f846a)) (q (w 0xb342f64b0d8e0a 0x21d42d54b2d8bd2 0x2a540b38b6f0aca 0x16ba5a1c9a110ce) (w 0x2a545a182cd10ea 0x131c15a8b2d02ce 0x2684433856503c2 0x91411f41e196de)))) (q (q (q (w 0x161415283a7056e 0x19642bb80f5170a 0x105c20d84230cae 0x112c1f383f107da) (w 0x5040d785670ebe 0x197432982ad10ce 0x2dbc2d785cf0716 0x2a540b2816703c2)) (q (w 0x7864d08867165a 0x16ac1c581411219 0x2a540b381e1059a 0x2dbc4d08867165a) (w 0x184407a8ada856f 0x78416682b70836 0x268427d8b2d152a 0xb3432c41e1855a))) (q (q (w 0x109454a42b78c22 0x18721f8c1e107db 0x2c6c32a44c790d6 0xb345fb860c8b0b) (w 0x16165b784fb0b0a 0x183232ec027054d 0x26aa486c655059a 0x5045364b1b83aa)) (q (w 0xfc45b789a110ce 0x209c4d04b43952a 0x24365a1890d09f6 0x24341138abd02d5) (w 0x268443384fb0ace 0x2a540f0810116de 0x24361f9866883c3 0xe2c2d781690b9e))))) (q (q (q (q (w 0x78416684490896 0x268443381410ace 0x78654a83f116de 0xfc630c82cd0cc5) (w 0x268443382d30f15 0xb7c4d54b4389f6 0xfc40ea8b431693 0x219c27d84bf0982)) (q (w 0x2b025a1cb6f1342 0x2d0c5b782150b0a 0x26ac16b88668b0b 0x16162c289a109f6) (w 0x2b0641e847f06e9 0x16c2d1845f0426 0xa8c1538239067e 0x88c16983ab1592))) (q (q (w 0x268427d8867043e 0x268427d8585104e 0xfc40f088768b0b 0xada2d1cb6f0b0a) (w 0xa9c54a80f514fa 0x7845b789a1057a 0x2dba15bc58507e2 0x16161f881e110ee)) (q (w 0x168a413c3a709fd 0xade15b8b2d07da 0x16122d1c42514d9 0x13ec4d082b703aa) (w 0xe2c486844c8b0b 0x59c0b285af0b9e 0x159c2c28425165a 0x26845b788670282)))) (q (q (q (w 0x3d42094585952a 0x159c55e8a94921b 0xb345b789a110ce 0x2ea42174b438b0a) (w 0x159c0b385ab152a 0x26845b788670282 0x2a5605b8585059a 0x2a5459683ed10ed)) (q (w 0x7541f881e116de 0x78627d89a1056e 0xb340f08b430b95 0x28fc16441e18b0a) (w 0x1854115822913e2 0xfb62b38a96856f 0x2430780ab01b5 0xae430f89f107ca))) (w 0xadc1f182e10576 0x112c223814107e3 0x1eb40d7860b0ace 0xb0b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(1,67959012582317134502898406325194252306),(6,954875282531164297),(67,31240590312484671468248254063212470298),(71,534854176828936409132123234440),(93,26597548735744645909323783),(129,95663820357678),(131,4501537037571341140015),(183,1342104577880981547),(184,11289920815357093109778),(187,14315123789751604543522),(197,10847144907794660253702),(198,10847144912192706764806),(215,516155),(223,95),(225,194621209362531),(226,1342130966965354539),(240,100066162352191),(241,102816283861146),(243,842269349196808334),(281,194620672491619),(294,8966135553749580988598),(295,102816753819818),(298,14832607381),(299,16443408573),(328,302090619030650835145106874395),(332,3947882487389555646478),(335,1040450275608510671),(347,6899906539616564551710),(354,128104380170377),(355,125357010673832),(356,12550840498),(373,14499591248083033849922),(389,968375087236792473),(393,127008761258150),(398,1094503917571219657),(404,1035927976296177703),(405,8966185102140568354862),(406,1486246157188956235),(417,133055739773139),(420,1094498966815842487),(440,113812742340767),(457,14027440272),(458,12416573609),(461,1089988765688963158),(463,36875705900513246224801823),(469,129207784276138),(471,36574359866791184122036249),(482,1094503917570736158),(500,117657945710681),(502,4169401060403976577041),(504,31074436817973897677578519864666693662),(515,7489927583114235363354),(516,8523422700980582056135),(518,8523413693780991590574),(524,133606502392039),(531,102815008735374),(534,14832844956),(535,4169401061505165950993),(538,436896997308817433),(541,73450877442072918235619495),(543,409860003831472142),(545,3210012709596625575950),(551,4464621025928092524561),(554,194621209395299),(555,436879402505281550),(556,584376614251204040031496110220),(558,15705358563),(559,16242229475),(560,16242262243),(561,16443482301),(571,8929206034605851328662),(573,126459072635059),(582,64987400652649227045126286),(583,62265509430784726749659166),(584,8412701700842472407194),(587,13282196222757367775272),(589,15638249672),(590,15638003880),(594,563012083009732682),(597,36876296263881447094837295),(598,73450877460089516103991465),(600,103366643761309),(603,119309226336310),(605,1062978719843983530),(610,563012083009781840),(611,133051511119902),(612,87971601801366),(614,15906717900),(615,15906717868),(616,15906472108),(627,2535603294400293739227754827317336),(633,8412701699742960402574),(635,36876591452328370083913778),(637,100067236364351),(645,128658095792295),(646,571996609764109536384279568406),(649,16443654356),(650,16443408564),(676,2535593388461463621562058521575471),(677,10738720918),(684,133053592060083),(687,126458401571015),(689,436899747497443360),(693,1751936541212688390),(694,70730056216931436008702000),(695,282282369181081190045405478946),(696,1823994135250616326),(697,1842008533760098310),(698,15089887040847405711394),(699,14942313105852063088706),(700,113811198918822),(703,3350823),(704,3350827),(705,3350835),(706,3712072192767432460689903570116638),(707,391843406298734618),(708,14315123807345938333762),(709,4612167936026263920666),(710,7342299588977828159502),(711,15052993570294320398402),(712,1094498968359354550),(714,1035927981598785678),(715,508960089509019662),(716,414381198463688735),(720,16443408569),(721,4612194978516896579613),(722,396364600662482975),(785,4353683833214512390169),(790,73450729886136926427553966),(800,129207784546474),(814,111613048217770),(872,1035927981598662798),(902,1094495120471548102),(903,783705507583754289),(904,508960089509019718),(905,126457662546031),(906,125359158403281),(907,113813011112078),(908,4464621029226963206169),(909,15436464239),(910,33247747651866065744683025),(911,126451421356128),(912,126454038577241),(913,10201464921),(914,129207784571087),(915,1058459725644046478),(916,1058459725644292241),(917,119311240405144),(918,1094503917638443206),(919,1026940026482163865),(920,544999334170386520),(921,4353927049037618855995),(922,1035907085978312785),(923,711647912471961630),(924,1035928531555958934),(925,4501537040870480265278),(926,4501550551669362376766),(927,6161744005855139651682),(928,1058466873409683663),(929,1040456873416392902),(930,1094495670428688586),(931,8523422700980246069390),(932,8412692695292820635790),(933,1040449725382910150),(934,1026937277300465809),(935,995348850271780944),(936,1035945575932575886),(937,1058448728514674830),(938,1094477526137757846),(939,69518547749554900511162400),(940,981870488190722141),(941,8670739917045080899614),(942,833232459436818520),(943,4169401061505165893649),(944,15436791927),(945,15435948139),(946,927828394320977935),(947,3210012722241076453390),(948,117659422089262),(949,14362787959),(950,15436529783),(951,851272699154243614),(952,1040455773166624934),(953,10671595662),(954,100066296061983),(955,4464548966684452061216),(956,1044962121573064870),(957,8670992151613790937178),(958,968374535870169230),(959,1094498968695120022),(960,409860003831472150),(961,118211527385238),(962,111612242813098),(963,797205861105492048),(964,129758144053391),(965,129758144102575),(966,129204361674911),(967,102266998014131),(968,118209916428351),(969,7490080713748104462364),(970,1044962122311065775),(971,125356742115481),(972,968361891486441614),(973,5903674260600472125494),(974,932341340871843994),(975,12215115830),(976,968388282986971311),(977,119859250683962),(978,86322065391674),(979,1040455772025569454),(980,1040449725382910154),(981,563003285842771994),(982,12416393279),(983,7895931630504640978999),(984,28412671625756449282711574),(985,396364601467789343),(986,62871706577752443885592712),(987,6604483851631446155290),(988,8322474071),(989,14362312823),(990,113261912449102),(991,963870386419589150),(992,96768768712846),(993,117659958714422),(994,14362271840),(995,113810192195738),(996,113812004143263),(997,125356406612143),(998,98967925784622),(999,932341891634380959),(1000,563016481593065532),(1001,963869287847886934),(1002,98967590600828),(1003,117660227395642),(1004,117658348347422),(1005,100066162303006),(1006,113260301770782),(1007,69823399114994985435070496),(1008,96218006151322),(1009,1035946125889749142),(1010,16309330098),(1011,12617998514),(1012,508966138500882511),(1013,1094498968963571890),(1014,96217939001494),(1015,102816082550934),(1016,1062978718233223343),(1017,98967590600824),(1018,12214788192),(1019,1094504467595583658),(1020,436899747228942368),(1021,968388282987126926),(1022,13960339654),(1023,927820695659610193),(1024,15369683063),(1025,1040455773099507878),(1026,128653464559646),(1027,1044962120432017583),(1028,1040432130981970062),(1029,1035941174596984862),(1030,1053955573106466846),(1031,4612217506412718964798),(1032,102816082608270),(1033,1058472370632253582),(1034,1089973926376104090),(1035,8929278060856559296542),(1036,1058470169796755610),(1037,116560246309013),(1038,102816082567322),(1039,66196252509633430609363084),(1040,981870487116439579),(1041,16309330130),(1042,102816149790879),(1043,1099011914909573335),(1044,4058499894839288782862),(1045,15704383591),(1046,102816619602090),(1047,977394931881607310),(1048,15704899695),(1049,4612231017211802509404),(1050,117659421843502),(1051,128654538301536),(1052,14631010397),(1053,129206173802669),(1054,15906513068),(1055,14295900304),(1056,101716369547318),(1057,114363102478495),(1058,101717040799896),(1059,120406858686539),(1060,4464643554371254550553),(1061,36876480528639309231087642),(1062,792727553399988360),(1063,37783433377478385054007338),(1064,1040451924875935951),(1065,8486484158686758821927),(1066,7785075503138941591650),(1067,544999333096251417),(1068,4612235521361185693788),(1069,36876591452328370553446455),(1070,4169459615997507264529),(1071,113812742193233),(1072,4612235516961729503261),(1073,6826015962937036996744),(1074,33249407921889691792883726),(1075,102816552321087),(1076,1049405241550602296),(1077,86869271273502),(1078,119309092487317),(1079,119308287082633),(1080,118211393167510),(1081,4612231017210325721117),(1082,4169459615997507272721),(1083,563012083009683516),(1084,37783433413511580656222258),(1085,981902378725728346),(1086,121510196510876),(1087,8523422703179806687439),(1088,837765196256469035),(1089,1040450275608436886),(1090,8929210537655118815386),(1091,102816283893914),(1092,36876185380734129878220847),(1093,990912328639144095),(1094,4464643554371321651225),(1095,4612208489314705178653),(1096,129207784259739),(1097,15772434587),(1098,430851192642043078680024645678),(1099,725166957623975991),(1100,1058466322848465038),(1101,1040432681274695830),(1102,15772434575),(1103,124806986391724),(1104,1089968428347703312),(1105,6161707950666083065898),(1106,8080642289268698595479),(1107,1058448728581857422),(1108,35667554709024130099240998),(1109,4612231017210728341529),(1110,36876591447815424003498039),(1111,1067415241476407344),(1112,6161743979463571816470),(1113,120410617757855),(1114,33249260347934903160397838),(1115,113810125045910),(1116,4464643520833666670617),(1117,11812593830),(1118,1040449725315416223),(1119,96218677321870),(1120,7785075503138874343474),(1121,4353697344013394558998),(1122,8412701699742960443534),(1123,6604465837232668205094),(1124,1089970077414260850),(1125,120410080493661),(1126,129207784661194),(1127,837768498281513018),(1128,986391134678106271),(1129,981886985562701887),(1130,1089984367642452046),(1131,1058466323049865370),(1132,7416487435123968778406),(1133,8929260061856581927062),(1134,33249407921889691860066342),(1135,1094495120404332698),(1136,563012083009585200),(1137,1040449725315760270),(1138,13960339611),(1139,37783396492999085888364600),(1140,792729752423358606),(1141,1026942225639637192),(1142,8412710711340798976150),(1143,936862535503962271),(1144,111612242813070),(1145,120410617782426),(1146,1026942225236975816),(1147,4612231018861204144184),(1148,35667370430758769427669039),(1149,16242221173),(1150,120960977617099),(1151,14765744338),(1152,129205234262173),(1153,8486475169637500305608),(1154,4464621033075992485936),(1155,102266258841655),(1156,129204361674894),(1157,4612194985665601798224),(1158,990912328102273181),(1159,932356186829086879),(1160,7674746342010023714956),(1161,4353823445353052389407),(1162,779210707002671252),(1163,87971601793169),(1164,1089970077414260853),(1165,1058466322915647630),(1166,1094477526070542490),(1167,102815948423322),(1168,129758144315579),(1169,8043744272225300602907),(1170,96768768688283),(1171,4353868498943659786262),(1172,102265185591326),(1173,34760196396652087761952794),(1174,517963990832963606),(1175,119311374598343),(1176,113812742299790),(1177,1094495120471548054),(1178,133605831188693),(1179,3579091739248066535449),(1180,1058466322915647686),(1181,553960348433203222),(1182,96218677125262),(1183,5718914035301942026262),(1184,5718927559846732750873),(1185,1094498968359362743),(1186,133056142303399),(1187,4501550552769343766590),(1188,127007620407462),(1189,8486331036854822174870),(1190,109412682498185),(1191,109413823348873),(1192,3468397745861227175958),(1193,37783396470475589589622846),(1194,4612167953620597465117),(1195,134702725243050),(1196,27505977261037230997348369),(1197,3468253615829677219862),(1198,4464643547774855872537),(1199,111611168940174),(1200,70427603630808318149271692),(1201,1040449725517127830),(1202,37782879889577884168896591),(1203,4501537030423508926511),(1204,4501550550020094935102),(1205,95667176079409),(1206,716156463458951310),(1207,968387730009694353),(1208,1099011914909311159),(1209,130307765969102),(1210,986376289995956366),(1211,103366643761311),(1212,114363102503054),(1213,8929066404873313271962),(1214,28413114347605971907616790),(1215,33249039131134402605867025),(1216,28412671625748202878320657),(1217,8486488679886492393677),(1218,124806650757288),(1219,9039940540592490430638),(1220,1089973926376063130),(1221,1094503914618151066),(1222,3579091737048439660576),(1223,37783396411923842470223897),(1224,563003285842886688),(1225,3579064710501799034897),(1226,995348850271780896),(1227,3357699267022003896351),(1228,125908511481958),(1229,436897547735916576),(1230,4612122919274195189789),(1231,4612122919274195181597),(1232,102266796490815),(1233,129205167038618),(1234,3578947591070816616470),(1235,4612217503662865891387),(1236,4464621029226963197977),(1237,846779546095444138),(1238,1058466873409667279),(1239,113813011087519),(1240,5276192177532912787478),(1241,941305654743367712),(1242,4612217503662866128958),(1243,4501442453732627988506),(1244,4612095880082298912797),(1245,941364485729558681),(1246,941305654743367768),(1247,8486466158589753508040),(1248,4501501001627026833463),(1249,544999332425162777),(1250,6420183078717662928942),(1251,8486285967319685120062),(1252,133605831123122),(1253,8486331036855090659496),(1254,8375384821547146109007),(1255,8486331036855292018862),(1256,8560329705974331457736),(1257,4612217503662664564767),(1258,133605831114962),(1259,8966176092744169717970),(1260,8486475169637231820950),(1261,69521204589668203077492895),(1262,100617260703910),(1263,1094504467595583690),(1264,508950193568473105),(1265,133055739748507),(1266,531483586009358398),(1267,37783101264018667076845585),(1268,120410617757883),(1269,465521978694990563564387024926),(1270,3468402267055859392541),(1271,8633859919909361532990),(1272,810742502202261534),(1273,4501550550019490897982),(1274,7896026206651471315096),(1275,4612194984014454849553),(1276,1094491271777910962),(1277,15839617250),(1278,102815075917974),(1279,842273746370945177),(1280,133603280773303),(1281,4501550550019490693175),(1282,133602609111123),(1283,486447590205251631),(1284,4612194984015260254237),(1285,103916332564659),(1286,4501523528421726470199),(1287,3579091738697908314141),(1288,4612194984016132972623),(1289,1067415241476603984),(1290,129207784677578),(1291,1094503917571113162),(1292,1058470171944542412),(1293,4501537040870077489214),(1294,4464630040274307604542),(1295,1058466873409659034),(1296,8929264583050610270409),(1297,7785057475544413298710),(1298,4612231017211601076286),(1299,8929061902373466046630),(1300,4501537040870748700734),(1301,4462672393412354845529447229800510),(1302,4243246589543365197883),(1303,120407261962382),(1304,3948026620171965292614),(1305,129207382007995),(1306,4353895520541424107599),(1307,4501523528422330712126),(1308,698105774689484831),(1309,5571340082712265613338),(1310,562999986703556637),(1311,8412557571359201657000),(1312,810743601982406702),(1313,4612231018861204144216),(1314,7785075503138941591602),(1315,563016481593196636),(1316,129207784562769),(1317,35893516906349038996672578884435828810),(1318,8929206035155875692742),(1319,120960977551517),(1320,1026924630433398941),(1321,129207382007965),(1322,391843406298734606),(1323,5571340082712265613326),(1324,1094495120404332701),(1325,534854176828931903333271257224),(1326,129207784521915),(1327,1094477526137757862),(1328,129206576603278),(1329,8597223195222067519686),(1330,4169401061505166336032),(1331,4612122919273658318877),(1332,1026942225773822109),(1333,986376289995956369),(1334,508960090381475872),(1335,8560329705972183711912),(1336,133605830893746),(1337,8929282601847367581903),(1338,8929070911221921120426),(1339,65288783422205408773849233),(1340,4612122917623988445215),(1341,130306826453197),(1342,4612194984015663161404),(1343,53199119357155448965939336),(1344,73450729886136926427529384),(1345,4501501006575298920503),(1346,932332544577454225),(1347,1044962122311327951),(1348,124807925784691),(1349,8929206034048377094166),(1350,1058466323519676623),(1351,113813011087505),(1352,1103511116020621519),(1353,8966135553749446967503),(1356,127008023118031),(1357,87971601817742),(1358,129206576603281),(1359,8412701696994047139994),(1360,7342335626572550955106),(1361,1058472920455176334),(1362,1026942225639629000),(1363,129206509420686),(1364,1040456873416532166),(1365,1067478470241165512),(1366,3529537925511141810234006117400608),(1367,4243174525351855054870),(1368,8486466111304243068990),(1369,37783396506510983275405337),(1370,6678442016945235722380),(1371,8966104026902922125513),(1372,972895731106570441),(1373,8486322025807343861928),(1374,48664909506187461743329310),(1375,8375353294700285845542),(1376,586853402463107160786244788366),(1377,37783396492990287110930457),(1378,932333094467453073),(1379,6309335972843594014818),(1380,6715425585332479049791),(1381,8966176092744169619654),(1382,134706080940236),(1383,436899747228549145),(1384,87971601817745),(1385,819708464737247286),(1386,66196141802114401211973664),(1387,6715330998190666883126),(1388,129758144315567),(1389,103366643802266),(1390,927841585306673206),(1391,569515289851666685586983674001),(1392,977334451762233376),(1393,1058448728716075162),(1394,534855082268607234828854222862),(1395,129205167079578),(1396,1094503917571096746),(1397,36574175444404033942659089),(1398,837769594638655542),(1399,123615100291544634567647238),(1400,851283146058317978),(1401,102816485294234),(1402,819754099772031030),(1403,986391685037899933),(1404,12214255646),(1405,4169401061505165942801),(1406,56221765636780341953028118),(1407,133605831155925),(1408,113261912383542),(1409,8670879537985821458572),(1410,4612185971318447603792),(1411,1058449279075868826),(1412,1094503917571219669),(1413,113813011087535),(1414,133049028092016),(1415,1094478076094881962),(1416,62871485144761566481203340),(1417,851280396406726710),(1418,553996086655254608),(1419,1040428282691272873),(1420,4612167953619255418909),(1421,1058449279075877039),(1422,36876185524866912287842330),(1423,837769597994262591),(1424,3357586662186302021646),(1425,8523422699330979070151),(1426,5829873742162616893457),(1427,508960090113040416),(1428,6161707950666083065870),(1429,3579091739247462580241),(1431,4612231017210325729309),(1432,121510062260368),(1433,1094503917571063974),(1434,1094503917638443174),(1435,101716571013289),(1436,33249408066022474202529806),(1437,121510666354899),(1438,113256207884305),(1439,819750799357239312),(1440,87421577068602),(1442,702645111263797276),(1443,981868288160776281),(1444,846779546028294305),(1445,56219515161046939129290769),(1446,56219515188070186161209369),(1447,6863008549519725232191),(1448,837755298839748666),(1449,4464621025928226742289),(1450,968376736504078478),(1451,986391685037899935),(1452,282281160255261575416230772770),(1453,981884786002575423),(1454,100067235856447),(1455,119857237205085),(1456,8929205985121787617370),(1457,846779545021571226),(1458,103366643679391),(1459,8929066404873380380826),(1460,37783396492984789552783385),(1461,100067235987519),(1462,963870387493060671),(1463,100066162245695),(1464,70727990181595180941410334),(1465,842270998598623402),(1466,1094495120403939471),(1467,7969961829223346978968),(1468,4612208498113751015484),(1469,508963937866612783),(1470,37783396411906800039993369),(1471,36574359983911165934452774),(1472,102816149790865),(1473,65289410570967669760229521),(1474,990912328639144093),(1475,15638143144),(1476,8043492053604476100638),(1477,8523233530552564129959),(1478,129207784562858),(1479,4501537040869876023343),(1480,1094503917571137740),(1481,1040455772025569327),(1482,1094498966547349654),(1483,15638077608),(1485,10201276503),(1486,85770228736031),(1487,5829855740962542395422),(1488,14362542169),(1490,1053910488633172043),(1491,1058472916629209118),(1492,86871619870750),(1493,12282224793),(1494,1058432781501906974),(1495,1058432781971808286),(1496,128104850071694),(1497,35667112144808293027143702),(1498,8634098642579275219111),(1499,534855083523247076908274466960),(1500,819754100107386934),(1501,1058460825156141226),(1502,4612167936026263937053),(1503,37783433147766762685849629),(1504,65288783476248604570755208),(1505,7600878243190485016591),(1506,133605830852786),(1507,73450914556265487358607560),(1508,8670996655768945770638),(1509,4612122915973982584861),(1510,927820696397815889),(1511,7600761199081552486428),(1513,1026922432148373672),(1514,125356742205612),(1515,4612231017210392829981),(1516,129204428857486),(1517,129204428857503),(1521,1925349),(1523,1035941172315086919),(1524,5571448188348534546502),(1526,11812593819),(1527,127008760987814),(1530,31133418919791602168225814),(1532,114363102224526),(1533,126452159619177),(1534,96218006151325),(1535,96768768606367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae403f800913e1 0xadc170804f0576 0x2af41f84a958282 0x6bc30581e10ace) (w 0x183454a84490f5a 0x16ac2c2837d0706 0x182c0f0856707da 0x184c2e587ad035e)) (q (w 0x16161a089e887e3 0x18721f8c3f10c35 0x187c11d86191066 0xaf430d87e71202) (w 0x17a40d7860b03c2 0x8ac51f43f187e2 0x2ea42244a958452 0x2f2a54bc0b70ace))) (q (q (w 0x17a405b81511752 0xa8a55ec3f10c26 0xaf42584b2d8476 0x6bc3058abd1687) (w 0xa0c0e689f0957b 0x6bc30581e104fe 0x2e6415b82e09733 0x5442d585e9057a)) (q (w 0x182c0f0814102aa 0xfc455e8a97035e 0x2e8422442b78c26 0x2a5e00f82a687e3) (w 0xc94308890d0bd1 0x12a420b841b084a 0x184c31084c1056e 0x6bc30585650ab6)))) (q (q (q (w 0xc44475490d8c36 0x120a55ec3dd07c2 0x784310486990d2 0x10945a185e89733) (w 0x6bc3058613056e 0x2d0e0a88bca856f 0x8325d1cabf1789 0x14245bc4bcb8f96)) (q (w 0xeac0f784b496f3 0x2f7610d85aa97a3 0x20ca15bc2b70c41 0x6cc5f74bdf883e) (w 0x2f960108bf897c3 0x9bc1388193147d 0x18640de890c97d7 0xadc0d7860b03b2))) (q (q (w 0x24360c98802856f 0x2cbc308885513d1 0x14dc30e881710d6 0x7640148619095a) (w 0x185c30f85190c42 0xaf42f482ad0326 0xaec15c89f10506 0x100c5028550902f)) (q (w 0x28160df89b490ab 0x138c28c8621056e 0x64c30b818f0c0e 0xae44f880fd0c22) (w 0x187c40b82ab0576 0xae44f8828304da 0x2c5c30348178576 0x1f4430f4b2f8c2e))))) (q (q (q (q (w 0x1874309842517e3 0x17a415688170476 0x2cba40bc621057a 0x201426a84d90eb6) (w 0x2c5a597c2d50c36 0x135430b4bf38446 0x27c41478b2e97ef 0x1832597c2bb0572)) (q (w 0xcec4df4bf985fa 0x16ac56f88d8937f 0xdf41c589bf1272 0x14e458a86190c22) (w 0xf1c30d86210a6e 0x149c15b856907ca 0x27a246cc6090c2e 0x1864308833b074e))) (q (q (w 0x149c2b485370a72 0x183c15b87d10c3a 0xaec15c89f111b2 0xb5416886090c2e) (w 0xaf42f484250c3e 0x161246cc2ad0c42 0x18441f2860f074e 0x18642b48539162a)) (q (w 0x23643068383098a 0x187c3e8848b0c3a 0xab415b86170a4e 0x10940df88170c12) (w 0xaf42f486210c26 0x1862262c61b165e 0x14dc46cc61d078a 0xf145b849bf8a6a)))) (q (q (q (w 0x283430e4adf884a 0x186c26289bf15be 0xadc0df8613165e 0x188415e85e9055a) (w 0x2fca262c8170c12 0x14d427a481783aa 0x93c59b8984941b 0x9401488de95bf)) (q (w 0x6bc43385d0962b 0x23a602e88e8965f 0x61259bc0230829 0x1b8c0c24b718bb6) (w 0x300e020843e9803 0xa0c602c9851789 0x302634f8184980f 0x302e35081890ca9))) (q (q (w 0x1bba606c1af0535 0x18d2607c4e309be 0xa62608c103035e 0x137c2544c13835e) (w 0xa6a60ac5450382 0xb2c328429b8a8a 0x15044254c17835e 0x306619385989097)) (q (w 0x306e2a0853d0cf5 0x307605280970ba9 0x307e118852304bd 0x30860a981510b4d) (w 0x195a454c1af1151 0x307660e85cf0132 0x5260a4814b0b71 0x612611c1af03fd)))))) (q (q (q (q (q (w 0x1b840c24c258da6 0x308e01f8c22984f 0x15a2614c8a304d9 0x7046114c2b837e) (w 0x2af42084c2389be 0x1c32616c3a711e6 0x269a617c30f062e 0x14ec36f4c31835e)) (q (w 0x12f423d82aa9867 0x11ee4f480fd03b2 0x30d636b85370dbd 0x30cc33a847308f6) (w 0x1b0429c86de9867 0x1b5a619cc33186f 0x14e429b86c10682 0x2cb2619cc330dbe))) (q (q (w 0x9fc6038c39839e 0x6241d74c3b85a2 0xa8c16a8924987b 0x134261fc1d515c6) (w 0x68c24b435b86b6 0x12434d41a388ea 0x1394024882888eb 0x20a61de8512892f)) (q (w 0x47408c80390855 0x1b7c40786da9883 0x311616782b69887 0x1166010801708b1) (w 0xa6433181890ddd 0x137c35142998402 0x13045034c4789ca 0xa8c132820c9893)))) (q (q (q (w 0xaec0e68b2c9897 0x313e26c88b4989b 0x31460d788670cdd 0x314e17e84e106d5) (w 0x1f262ac5470809 0x4b262bc1f303de 0x10fa62cc0e9007e 0x12b45404c5b807a)) (q (w 0x19c41a4823b0592 0x31760fb81af16da 0x273e53889cf1789 0x6f425184bd0d6d) (w 0x2862251c32508a2 0xdf41c186971306 0x138c0fe49838d72 0x195c0c481f716da))) (q (q (w 0x9dc4638bc498bf 0x86410b8575048a 0x2db431486b118be 0x195c293818903ee) (w 0x3dc48b48c78d7a 0x3186025813c98bf 0x1aec338823b139d 0x273e35f85350a76)) (q (w 0x15be284850f0add 0x754631c3410979 0x14e429d86ad0ce2 0x10842bb4c658d7e) (w 0x7545e889aa8aef 0x31a60288a9a98cf 0x2ac2635c4bf13f5 0x6fc35c84d508e6))))) (q (q (q (q (w 0x6f450984b498db 0x319431d89cf118e 0x1154356859d1306 0x31b429a85390d76) (w 0x11cc22886af0d7e 0x1ae424584d50d6e 0x7c44d544558d7a 0x75425a83ab17a2)) (q (w 0x13ae63584ea918f 0x260e28389710735 0x9bc09c829d16c9 0x9d45d080a702be) (w 0x11cc3b0852f0e62 0x17ca509c6bd0916 0x106c21286ad14d6 0x31144c18a1294d7))) (q (q (w 0x1af4463863b16da 0x1ae422a81af0ce2 0x30aa22ac4510d6e 0x1d84509c6bf0a6e) (w 0x31ae22a84db08e6 0x2e840f0815f10cd 0x74c4ab4c6d9306 0x31be4b8823b178a)) (q (w 0x195c0f087af10cd 0x1afc0d7867118de 0x14bc63685328f5f 0x1afc0d786710d7a) (w 0x18ec24587af0a67 0x1aec6358c5d0d72 0x1af422a849f08a6 0x115623984510ec2)))) (q (q (q (w 0x163a3d7c4d51855 0xeaa62ec4230842 0xeaa635c1dd037a 0x15d40ee8c6d83ae) (w 0x31be0ec83aa83bb 0x255a0e2c1c503f9 0x25c411d8bc503b2 0xfbe1f7898c92af)) (q (w 0x1f4a2bbc4230aed 0x65445d498d846e 0x31ce22a86b518e3 0x143e284850f16b1) (w 0x31c43ca819517c1 0x7fc002818c8f2b 0x2ec45f7418d83fa 0x1ad444e8b598906))) (q (q (w 0x31b25f0c45108aa 0x1aec1178bc502fe 0x65432b88a904ba 0x134c35b8be1030e) (w 0x14ec2b484d90c76 0x1ad435c81bf0d7e 0x772454c45108aa 0x65432b827904ee)) (q (w 0x18ec2ce88a917c2 0x134c26c86b70466 0x114431486b10ad2 0x1ae40df84550d6a) (w 0x77635f853b0d7a 0x9de13c82770ae9 0x183a13cc5770a99 0x5e463745778092))))))) (q (q (q (q (q (q (w 0x115435a8bef1153 0x20c0b84be188a2 0x71412e826102ea 0x255c32b8be1030e) (w 0x6fc2b485350d76 0x16742c185810d7e 0x18ec26c84550466 0x77433886b7118e)) (q (w 0x28a2041c6b908a2 0x5d60df81718a6e 0x160e35c81c58d7e 0x61c13b8c6b03f9) (w 0x1aec4ab8be10cae 0x18a435885690a6a 0x20c35e86bf037e 0x136422a82330b3a))) (q (q (w 0x160c35b88c70c76 0x1ae422881dd0ce2 0x6f40c6863a8107 0x67c0d983ab18e6) (w 0x11442418bef02f2 0x14743b5855d0d6a 0x145c0e1859d0afe 0x160e22a86bd0106)) (q (w 0x9c34b813f0aed 0x5fc5e2826b067e 0x6f401e84bd0756 0x65431d81fd0402) (w 0x1ad42288583030e 0x1aec3b5855d08aa 0x15de35e80830a2e 0x19c431d81c10319)))) (q (q (q (w 0x6cc0db84ad18e6 0x120c5f7817b033e 0x1dac2ae86b508a2 0x16742bf86bb0a3a) (w 0x1af404185170386 0x14520c6c6b708aa 0x25c44a1882d076e 0x7f40de81c10ce2)) (q (w 0x6340c381950c76 0x157422a86b508a2 0x20c28b86bb0ed6 0x20e2bb86b70d7a) (w 0x18ec46381dd0ce1 0x157426984d90d6e 0x21a20c6c6b908a2 0x2f14117825d030e))) (q (q (w 0x85c2ba856f048a 0x255c31d86570432 0x8cc35d88c70b3a 0x14dc29a86710d6e) (w 0x18a4358856903ba 0x6fc22a86b508a2 0x20c35e86b90d7e 0x2e3434b419f831a)) (q (w 0x7040fc85970d6e 0xabc14b81bd0946 0x2f14117823b0ce2 0x86410b8575048a) (w 0x70c639859d0c76 0x15543b585170d76 0x115422886290d62 0x1af435c86bf0d5e))))) (q (q (q (q (w 0x9da0fcc083042a 0x167431d8657042e 0x8cc35d88c712ae 0x14dc29a86710d6e) (w 0x7e42b481dd033e 0x115422886290d62 0x1af435c86bf037e 0x27ea041c18d0106)) (q (w 0x1144299418d88a2 0x9e20cfc0830ac2 0x12fc0cf81dd8926 0x1abc35e8983031a) (w 0x1ac434388c716da 0x6bc338855b08a2 0x8cc2cd86b70106 0xa74137419f88aa))) (q (q (w 0x29ac2a641f996ca 0x1afa0fec5b502c2 0x1594275419f833e 0x77422880830d6e) (w 0x1afc2ad86b10d0e 0x12fc22a82330b36 0x1af44c186af031a 0x19c435b88c716da)) (q (w 0x6362288083035e 0xb8405382bb17d5 0x16d413e81610baa 0x86410b821b0aea) (w 0x67c13a818d042a 0x18ec5b68c450d7a 0x1adc11988c70b3a 0x114431486b30d62)))) (q (q (q (w 0x6bc33884550d6a 0x2d4c2da418d8106 0x57c0b0819f8baa 0x19c42b381e110ce) (w 0x7e43cd41dd835e 0x19c43d6815f014e 0x7f20fcc25b035e 0x31140fc85d516a6)) (q (w 0x7743ca89830c76 0x156c22a86b508a2 0x20c0d786710ace 0x1afc0c684c10d7a) (w 0x2dca041c6b90d5e 0x2e3c31d418d83a6 0x7f6016811883bb 0x1d4a10bc0f5143d))) (q (q (w 0x75c2bc421980b6 0x91634b81950467 0x109435682170be5 0x216a10bc4170836) (w 0x1afc29d86bb0736 0x16d402a891a84ef 0xdf41c1838b0d2e 0x16d4027891a84f3)) (q (w 0xdf41c1838b0d2e 0x145c22d86ba84fb 0x18ea14bc6bd0ec2 0x136426b86b5048a) (w 0x65410c424589aa 0xa7613b86568433 0x1adc157c89d17b1 0x121c02a8306876f)))))) (q (q (q (q (q (w 0x2c0a189c2110626 0x3cc1a0804d005a 0x106c21286ad0be6 0x124e1cd854e88ab) (w 0x1f02251c4d31861 0x20c13b44eb809a 0x2a1430745338d7a 0x315406f892301d2)) (q (w 0x285c50c83250d5a 0x1afc22a81bf0e52 0x286c34b44558d5e 0x1abc35f853b08aa) (w 0x11563ca86570a66 0x6fc22a84a30d6d 0x130456344558d7e 0x1adc4d584d30a6e))) (q (q (w 0x115433888c7058e 0x20c35983130322 0x319435b43138d7e 0xeda22ac6bf0a6e) (w 0xc4c2da838b11c2 0x1ebc35a86bf0d5e 0x2f442b6431388aa 0x2fbc2da82050716)) (q (w 0x1ad41898223044e 0x1afc35784550f5e 0x205c16389aa8627 0x16c10743b783aa) (w 0xa722a6c1d70a67 0x1af404188bb032a 0x1acc1db867108b6 0x5c435b456f8626)))) (q (q (q (w 0x1afc0df856f02e3 0x20c122829c8adf 0x2d2122c45b0d7a 0xf8c5d080d716ca) (w 0x85c15184e70496 0x91433881d50432 0x1af435784d70d2e 0x1f4c16f82db05aa)) (q (w 0x1aec29a8223043e 0x14d42b486bf08b6 0x1afc0df845b0d76 0xe2c2b6856f0626) (w 0x1abc2b782270b6a 0x9e427742178d7e 0x122c3d785390d5a 0x85c35a845d09aa))) (q (q (w 0x1af435f86af0626 0x20c563820c842f 0x263413642198982 0x86416d8223043e) (w 0x1e5435d82970d6e 0x1dac3b08517032a 0x1afc10b855d0aaa 0x85415742178d7a)) (q (w 0x72c5ea4219842e 0x8bc0ca826d041a 0xe6c13b84f50cae 0x14ec10c845b0d76) (w 0x20c35983b70ce2 0x85c10a86bd0d7e 0x9162b98c5c8433 0x1afc0df821902e1))))) (q (q (q (q (w 0x6f442786b682e3 0x6543ca820d052e 0x5c42ae85550ed6 0x85c10a86bf0106) (w 0x6fc22a856882e3 0x5c435a84d50ec2 0x13543b08c2a8433 0x161213bc1710d6a)) (q (w 0x75449282ab09fa 0x14e429d86ad0ce2 0x1afc10c845f04ee 0x85e0b88217042a) (w 0x135410b8a130d6d 0x5c60b886b50ec2 0x1fa0eec1bf03ba 0x1d0c0b08a630642))) (q (q (w 0x12417d860f0902 0x1acc2cb8711007a 0x285451942178d5e 0x22bc4fd42198676) (w 0x116c0b8863b09b2 0x9de35786970706 0x12fc2598325042d 0x1aec22d82190d2e)) (q (w 0x1ab429d86710a6a 0x86c2da86bf0a72 0x5e426889fa842f 0x116c5e38a6f05da) (w 0x9e424487e884f3 0x86434b8277042e 0x1ab4338845b12ae 0x14d429c853b0d76)))) (q (q (q (w 0x18ec35f86af03ba 0x23e432b421782e2 0x136404181dd139e 0x1ad424581710c76) (w 0x9f45bd42798d7a 0x14e435686b50916 0x8ec61d8a5e84fb 0x11e40c381890cae)) (q (w 0x117c0ee853b0ce2 0x85c35a848b04f2 0x136435e86bf0106 0x17ca10bc1710c76) (w 0x9da13cc877084a 0x85c10a845b0432 0x14d435d81c50d6e 0x14ec33885390d5a))) (q (q (w 0x77413e86bf03ba 0x71435b8217042a 0x18ec35e86bf0d5e 0x1c9434b41c582e2) (w 0x12fc276837d0706 0x77631d84d913f6 0x2e4210bc83d0e49 0x1aba10cc2170996)) (q (w 0x71414b817103ba 0x86610c89fa83bb 0x7cc4cd81410101 0xbb4187831509a2) (w 0x1224295872d178e 0x9f624e89d084ef 0x27ec25f82770fd1 0x16d410c86970706)))))))) (q (q (q (q (q (q (q (w 0xa5c0ee82150436 0x1d840b8863b0d5e 0x1af40e285170d76 0x297c16887e683bb) (w 0x2b1c59642198476 0x8640c987d30576 0x3124338823b0592 0x1aec0ee86b70982)) (q (w 0x15543b587610a2e 0x5c431d84d9038a 0x5c604186bf0d7a 0x1ae20e2c34108f5) (w 0xb5c5a4417182e2 0x86611d8c3e83bb 0xedc40b821f1309 0x219c416821908be))) (q (q (w 0x8660ea88c703ba 0x2d9213bc0f71315 0x17cc14bc2bd02b6 0x9dc1cd888f053b) (w 0x86431d8b6d188a 0x5c40d786710d66 0x9e210cc6bd0d5e 0x19c40f0886702b6)) (q (w 0x83213bc6af035e 0x2f1416a82bb176a 0x2b1c11d882d165a 0x19c42b2855b0106) (w 0x1adc13b84c1035e 0x124c0b886b90432 0x86435b84c10ab6 0x9e60b886b90d7a)))) (q (q (q (w 0x17541f48b430539 0x9e431d8c4503f2 0x1af410c86b704ee 0x6bc33886af0d72) (w 0x67c35e41f982e2 0x5840af86af0d72 0x19c42b381e110ce 0x67e35f8171035e)) (q (w 0x5c40d787e70ce1 0x7e635f81f9055a 0x8ec35d839b09e9 0x20c35e81f9045e) (w 0x6bc33885610ab6 0x30c2041c19f02e2 0x105c2a8419f89aa 0x8660d7856883f3))) (q (q (w 0x9de28289c90751 0x9e60c380911185 0x2efa14ec2b11411 0xede29d8313835e) (w 0x83a1f4c43912a1 0x135435a443998b6 0x11e60d7873288ab 0xdda249c1af1095)) (q (w 0x86227ac7171662 0x114450345518a8a 0x15be07084928adb 0x41a2bac53b1819) (w 0x1241014107835e 0x15fe0b4807e8aef 0x183a2c1c16905c1 0x3a442a459b983a))))) (q (q (q (q (w 0x13ca307c53b0836 0x18a625e889d004a 0x183a31dc5171861 0x14ec0d780e90f6e) (w 0x7940f784b88c1f 0x1ace04887808d63 0x1aea3cdc1af1459 0x6bc39d47b78a2e)) (q (w 0x1a5c024843e8f83 0x1fa60628078887f 0x3162416c0230d61 0x1424302484b835e) (w 0x20ac377484f8c02 0x14e436347638ec6 0xe143fc485b8a6e 0x1fe622483e50d52))) (q (q (w 0x1c1a434c5350d95 0x1b32447c51b0a42 0x1b32457c70b0836 0x264432c48c39322) (w 0x12c60e984b09247 0x21524a1c8390891 0x28ec13748558a72 0x260e1cc87b292a3)) (q (w 0x263611d87d10db5 0x201430d83c517ed 0x11241e4812a9337 0x27261c587048793) (w 0x12e24e7c05b117d 0x14e44344a078996 0x14dc29a86fa90d3 0x20341e2880a9413)))) (q (q (q (w 0x203629489129017 0x4ba489c8390895 0x134c3644a13807e 0x287e01e8a54942f) (w 0x1fe422483e50b89 0x137426986a48ff3 0x180c5e787769453 0x1c2c5e6877694c7)) (q (w 0x1dde3fc8a63084a 0x186c4cd84e70c39 0xc8619080128ff3 0x2cf42d983830b81) (w 0x2e64166866a94c7 0x14fc3844a6b83c2 0x1a82434c8690d9e 0x2c0e2728a8589c6))) (q (q (w 0x19aa598c42507d9 0x295432d4b438a6e 0x2db621786c89693 0x2dce29485250cc1) (w 0x259e2b489671509 0x113420d83850d31 0x8841074a858892 0x2e665e186089723)) (q (w 0xf1c60e809d0b95 0x248e491866a977f 0x1ea5e1c0990f61 0x303c2b449b39366) (w 0x22d627188b4978f 0x1ba21e4c3c90ad1 0x299430d4bd59046 0x2fde531844c97c3)))))) (q (q (q (q (q (w 0x1a92606c9e50dad 0x16da61fc4e509b2 0x2c8262ac5c70836 0x2e243104c598092) (w 0x180c59086cc9713 0x251c2e14c658092 0x3a42a383c898d7 0x31b64cb86c08793)) (q (w 0x31ce2ae855709ed 0x289a63ac53b0d9d 0x26742f74c778326 0x2ca6594827098f3) (w 0x31ee2f6851d0c05 0x24ea63ec19314bd 0xa9a1ffc44907fe 0xdc08f493b839a))) (q (q (w 0x3206004807698ff 0x320e226837d0101 0x321638d845b1061 0x321e382853b0cf9) (w 0x1942644c21500f9 0x21a42b44c8b81d2 0x2b861be8ae0991b 0x31d2647c1ab04e1)) (q (w 0x106c1e44c758a8e 0x1bf21e4c6cd0e16 0x145c35348819102 0x29de1438a769923) (w 0x324e14082370615 0x614140808901ad 0x1e264ac6eb14ee 0x280c36e4c97805a)))) (q (q (q (w 0x326e00480d29933 0x1ede44787b70d79 0x2eb264ec7d70ad1 0x1be25d6c5270a46) (w 0x1bfa64fc7050a6e 0x216e42d86cf0a86 0x1b22650c2390549 0x1a92651c7050a72)) (q (w 0x195a652c6a30982 0x195e5b986b50a4e 0x28325b9c41d14d9 0x21ae228886b045e) (w 0x283630f85190c2d 0x1b1a653c39d09f1 0x7d2654c6ff0836 0xdf403e4cab86a6))) (q (q (w 0x323e64780da995b 0x25a2657c2ed1595 0x147c3304cb189c6 0x51c2f74cb38a46) (w 0x19fc2a286fa996b 0x14f437f4cb79836 0xbf41f289268a7b 0x1b3428e86589973)) (q (w 0x6cc0d384829977 0x18642a2860a997b 0x51c0a685a8997f 0x330e0cb8bee9983) (w 0x33162d48b210b6d 0x1b325eecbdd0c35 0x1bf438586031632 0x14ec33d4cc78d02))))) (q (q (q (q (w 0x2f344ce8bce9993 0x14dc3414bcf889a 0x2e743104ccb8a8a 0x19442a28662973b) (w 0x19ac28e870a999b 0x186429b8620999f 0x334e3ff88e099a3 0xc2a66ac7b70ad1)) (q (w 0x8b252dc0ab14b6 0x16aa66bc17b02fe 0x182a592ccc1164a 0x186a66cc66f0092) (w 0x2ca266dc62111c2 0x305c6084b2994ae 0x337627d815f10ce 0x1e8a66fc5410c39))) (q (q (w 0x11bc0c247a398ea 0x33860a3895a98eb 0x18425d6cbad0c11 0x1f52671c60b0a8e) (w 0x1c22672c8cf0a76 0x19fa673c5410a76 0x339c3418ce98a6a 0x195450186a899d7)) (q (w 0x33be61f856899db 0x33c6306814d0b65 0x33ce328851d0d01 0x16ea67ac5390b6d) (w 0x14e43624cf7829a 0x33d667a85c699f3 0x80267dc1450bed 0x146c3544cfd8092)))) (q (q (q (w 0x34063b2812c99ff 0x183435583b70be1 0x1d9410084e50cde 0x34164b4861e9a07) (w 0x341e2ff8b210d91 0x19fa425c14d1095 0x1b2a684c53f0a8e 0x342e68486730a82)) (q (w 0x34362eb85470ba1 0x343e332851d0e05 0x34462e785270bb9 0x344e32c85470ca1) (w 0x2642b483e707fd 0x345601f820087ff 0x345e0a581470b91 0x345c2e581510bd1))) (q (q (w 0x346e37381849a33 0x110a68ec7b10d49 0xfcc3544d1f8092 0x150c58e4d218ba6) (w 0x17945e186bc8a87 0x1b340748680963b 0x349636181849a47 0x169a693c3f30d01)) (q (w 0x34841c285c507e6 0x612694c4490896 0x5542d44d2b8b76 0x277a610cc210b92) (w 0x1f5a696cae903d6 0xf1c2ae851b0792 0x179c1f9870a8793 0x349e69385d09a5f))))))) (q (q (q (q (q (q (w 0x1eec698c4250c05 0x1aaa699c3c70a36 0x2f3269ac5f1084a 0x2f3622684490836) (w 0x34de694841b1a5d 0x34e62f383e70d7d 0x1c2a69dc2291a35 0x34dc5e64d319a62)) (q (w 0x1edc63e8760979b 0x34841c187229a6f 0xfc269ec4490896 0x5542e543f19072) (w 0x52c2d34d3f829a 0x1a5a6a0cd3f0b56 0x146c356469799fe 0x146c2f94cff8d9a))) (q (q (w 0x2c6435b4d438c06 0x1f5c663851b0be6 0x2fba58cccff0f76 0x5442f84cc784ca) (w 0x106c2f34cff8ba6 0x111c62a81550bae 0x23226a2cba114c6 0x1fdc58c4d47944a)) (q (w 0x5442ff47f78ec2 0x3840434b198bc2 0x47c1e1808c810f 0x2c7430f4d498232) (w 0x1a5c28d8b1d988a 0x2c41374d4b878e 0x33be29d8cee9a9b 0x186a6a7cc450cde)))) (q (q (q (w 0x353c1c18c451786 0x352e22680b71a96 0x59c6a7c22905c1 0x1c0c1c585c51aa3) (w 0x353411b87f30582 0x355615f88c89aa7 0x2dc1e38d530f6d 0x33226a9cd330a36)) (q (w 0x33945c74cc99996 0xcec6964d579a36 0x104a6acc71b1062 0x14ec664833b0f4a) (w 0x35642b44d5b87fa 0x356c6abc1f71aae 0xf1c6228d4d046e 0x352c6a98417016e))) (q (q (w 0x17fc29d8b8e9ab3 0x354c6228d590bde 0x31142b44d59884a 0x28ac6738ce89abb) (w 0xdf46a98d591457 0x352c20b8c4503ee 0x239408f4ce9889a 0xdf41c585c5006e)) (q (w 0xb0416e8703089a 0x146c6998801030a 0x200613f8417078e 0x355c29d8d5b0bdd) (w 0x7dc226837d1456 0x200413f8425082e 0x28ae6228d4b19d2 0x33a61e387d91861))))) (q (q (q (q (w 0x33a4699c4d90c35 0x28ae515814b0c16 0x237430c4ce98892 0x272c13683c5030e) (w 0x237662281f7046e 0x1f6430f87f91861 0x33a40a5860b0a76 0x1aaa3fcc3c71456)) (q (w 0x28ae04c814b0f62 0x15a466589ad0dfd 0x26540a5844d06fa 0x1ee4515870509b2) (w 0x31143fc86210296 0xb0415f8d248f73 0x52c3dc83c88ff3 0x1e0434c43c9988a))) (q (q (w 0x2e3c36449ad8cde 0x31143d183c90836 0x2c41384ce98f72 0x2dc3b08d4b8326) (w 0xf9c1e48283078e 0x106c5b68c548793 0x354e01f85b696db 0x355e0a58bc30d4d)) (q (w 0x52c05b8b1d0d2d 0x353234bc51b078e 0x20042244b1d8476 0xf9c0a580b7163a) (w 0x1a5c1e483c70f6e 0x1a5c1418d368d2f 0x26b21e4c3c70792 0x2f0c33746978f62)))) (q (q (q (w 0x112467486ce9003 0xf240a58c4507fe 0x19f21ffc3e70f72 0xffc26c86c90f02) (w 0x2641f3814b0f72 0x1ee622d895687ff 0x26925e1c2bb1871 0xaec1528ce981be)) (q (w 0x31141648bc5130a 0xffc11d80990296 0x355c61f880e9ab3 0x14f43844d579456) (w 0x28262b4853d9412 0x356e2358a3f1a99 0x356c6afcce91345 0x9fc6af89849ab7))) (q (q (w 0x28226adca731ab6 0x355c6ad8d5f9062 0x52c05b8c4503ee 0xffc1e48099078e) (w 0x264437b43ff9ab2 0x2abc3804d5b8d8a 0x35865c78aaf8d92 0x35641ff8d6390d2)) (q (w 0xf2404c83e7188a 0x15a429d880087ff 0x20060a58a2b187e 0x2852515c2831a99) (w 0x3566209841509fa 0x2dc19d8a2b1282 0x332437f4941878e 0x15a4664cccb1457)))))) (q (q (q (q (q (w 0x20044a088311acb 0xffc1e48c4503ee 0xf1c6a589c69003 0xffc14180b703ee) (w 0x31141e488010f46 0x5ec63b845e9003 0x29cc65b89ee9283 0xf1c62281f71aae)) (q (w 0xa0c40089410792 0x1e8c6b0494187fe 0xf9c62288011282 0x2c72400c3c90132) (w 0xffc14183c7016e 0x2c45f549419002 0x5f40bc8a7308be 0xa0c1e380b71abe))) (q (q (w 0x7dc4a08d571ac6 0xf2404c83e7188a 0x1faa1e4c80107fe 0x2fbc4eb877f04d6) (w 0xffe1d3882308b6 0x34f2400c93f0829 0xe9c47f8941882e 0xbbc1de8902963b)) (q (w 0x311458e81709aaf 0x358605b814b0792 0x1f8a6abcd570b41 0x355e6ab850304ce) (w 0x244400c3411001 0x2c541d54d638fc6 0xe9c6b1817908b6 0x359e1c588e09ac7)))) (q (q (q (w 0xe2c6b4c21b11c1 0x66451d82709ad7 0x2a442d04a3b81be 0x99c47688e49523) (w 0xffc51d8a910a06 0x208c19d874111be 0x2a4c4ea43ff874e 0xffc43f874188ba)) (q (w 0x12e21ffc3a71046 0x2c5447288ed907a 0x21fc3a0833b11be 0xe9c41183ff02f2) (w 0x31140fb8d610106 0x19c23a0c3c90296 0x29b221fc6ad087e 0x29e446746ad8836))) (q (q (w 0x34f251dcd250faa 0xb640914a799072 0xb66160803303ea 0x48c06f81671a01) (w 0x12ea548cc450242 0x744548842b06ae 0x2a4225dc2c10066 0xfa45a349419282)) (q (w 0xc9c51d4a939a4e 0x34066928c091802 0x31543678b471509 0x26da542cd29179a) (w 0x233c694c41b01d2 0x35863d18d250faa 0x2b324a0c0331281 0x9bc28083d9195e))))) (q (q (q (q (w 0x2b36237845b0746 0x8dc0c2808d0975 0x116c4fd846f159a 0xafc68044bb8746) (w 0x125c10a82e10582 0x61c5428167135a 0x125e137826d0122 0x358404682c11281)) (q (w 0xe8c25d8497046e 0xe6453c83c9087e 0x12ee05b814b0e82 0x121401b8b9712c1) (w 0x9ce13983d9150a 0xfec54882ed0855 0x9a423f83df0066 0x9fc0468a7104e6))) (q (q (w 0x13f466342738746 0xb6c1688d6104e6 0x29e425d827f05ba 0x1d0421f80b70732) (w 0x29e2139c14b0792 0x12ee282845b092e 0x116c3bf826b17dd 0xb046a8494193ae)) (q (w 0x9c423f83e0935b 0x29e44d68a849523 0x8dc680c185195f 0x2a1225dc8230976) (w 0x13341c8845900fe 0xbbc17980151aa3 0x29c4281845b0b42 0xbcc6a845a19046)))) (q (q (q (w 0xf74181894d07f6 0x1684133894107c2 0x9fc16e82db05a2 0x2dc13988230976) (w 0x52c1e48741087e 0x2dc6578d6084e7 0x208c68044bb8296 0x272c11b84bb0732)) (q (w 0x52c3a080b703ee 0x2dc54244bb84e6 0x315c0fa45a18296 0x9400f842b06a2) (w 0x168401b8c410246 0xe8c53c8d61011a 0x1d0421f80b70732 0xb7413f814b0792))) (q (q (w 0x355c25d82d105b6 0x1d0421f82730976 0x1a5a139c14b0792 0x121a25dcc450122) (w 0x311434b448787b2 0x121e27e84868b43 0xa0c0c984bb04e1 0x1e2641e87888d2f)) (q (w 0x2043c1872b13b1 0x29e45428167005a 0x1f8c0d581a70746 0x1a5c14184bb04e2) (w 0x2dc21f82730977 0x9ce3a083c90296 0x112462a8b6d1391 0x3a4367443f889a))))))))) (q (q (q (q (q (q (q (q (w 0x35ac2e246978d06 0x34bc1f987230dfa 0x10fe0a580b7087e 0x11246938ce11689) (w 0xfa436349419072 0x1e046a949c98cf6 0x35a42d849d9825e 0x27244ec86830cfa)) (q (w 0x1ff41be8b970e5a 0x31140fb89cb060a 0x12145cb87fc8e5b 0x13f41ed49c9860a) (w 0xdec41f889d0e56 0x17124ecc33f0ffa 0xfcc5a3872313ce 0x298253cc0b71a5e))) (q (q (w 0x281c1cb8caf9362 0xf64411818503a2 0x10fc19f89d905fe 0x52c05b872d046e) (w 0x1d0413980830122 0xa7a396cc450792 0xbe41d18503077a 0x238c1bc834b071e)) (q (w 0x11cc4cc8305009e 0x12145c3829e99c3 0xc14670826b090e 0x7d416b807699c3) (w 0x28ec26680150452 0xd2c014801d071e 0xdec1bc8325067e 0x20e44d94a3b809e)))) (q (q (q (w 0x61411489ad005e 0x28ec1ec894d1046 0x33844e58237009e 0x52c05b81f70e5a) (w 0xf243a082730106 0x26ce55483de8e5b 0x258c182899909fa 0x9c40cc8d0188e6)) (q (w 0x7dc041872d04de 0x2502396c2730792 0x4824a0c14b016e 0xb6401282c10066) (w 0x19e428c868085b3 0x354e3a0843e9aa3 0x6146b083991045 0x253c18f83de9aaf))) (q (q (w 0x52c657494f802a 0x48c4894caf8122 0x20fc046842b1ac3 0x12e40f98caf06fa) (w 0x117419f81d1140e 0x27260a580b71392 0x13c017894d00ed 0x29c460389c91476)) (q (w 0x9fc05b826704d2 0x9a616882db05ba 0x1ce65ca845b0e71 0xefc1f181231285) (w 0x7cc17c83dd157a 0x12f425c82ff09fa 0xcfc0e889d9140e 0x2dc6ab81810e72))))) (q (q (q (q (w 0xb7413f8d530296 0xf240b8826905a2 0x31143a082730e5a 0xbc03b41d183ee) (w 0x2dc6ab894f009e 0xb7416d826903a2 0x3114396827f02e2 0x74613987410792)) (q (w 0xdec41f83d913f1 0x52c4d8833f14c2 0x3582134c09102f6 0x20fc1cb808d06aa) (w 0xcfc53084f506fa 0x6ec16f82d51362 0xbfc18280110936 0x2dc134826b13b2))) (q (q (w 0x5ec13987410296 0x5c40e880910506 0x1132008c3c9188a 0x13c530837d1526) (w 0x52c05b80910022 0xf72008c2730e82 0x20f41fd89fb09fa 0xbcc1fd4269907e)) (q (w 0x12e41ee84d106ab 0x2984392802109fa 0xcfc4ec82ff04d2 0x21340b3891284d3) (w 0x29841be883d0972 0x69c19f8269009e 0x4413782710356 0x9cc3a0814b016e)))) (q (q (q (w 0x5c40e8828302f2 0x2772008c3c9188a 0xde2134c17b0876 0xc1424383db15c2) (w 0xbfe21f804f0296 0xf6c06f836f0055 0x341d18aff134a 0xb403e8077071a)) (q (w 0xbfc22e894102ce 0x9ac21f822b009e 0x9cc3a0814b0122 0x76c1e48c4502e2) (w 0x4413481f702f2 0xe344bc42ff83a2 0x354c3bf804f05f2 0xbfc680887108ba))) (q (q (w 0x5f40b8801104d2 0xf24622827303a2 0x74613f8c068023 0x9bc048893f1315) (w 0x9ce11d8bc303a2 0xb245e28c4d1309 0xa0c25642ff8476 0x9cc1b7c2c905fe)) (q (w 0x52c62280110476 0x9ce02788e28023 0x10ee3ea8d470fe5 0x10fe28b85190de5) (w 0x1c1a243c2c114a1 0x147c25144f58a3e 0x103e079840e8a3f 0x1a0438583b70c05)))))) (q (q (q (q (q (w 0x1ad41cd87308e5b 0xe6e35e8ba10d72 0x1ad63828a250e01 0x112422683831a69) (w 0x1a9c51286aa8e73 0xc144cc89b28e83 0x1bf46b5870290e3 0x15a2489c70b0b8a)) (q (w 0x1f7c5fb493f887e 0x105c5278d308fbf 0xe2c53c844b0682 0x1f7c1f987230b8a) (w 0x1b323efc14b016e 0x105c20d8d3114a6 0xcfc13949418e16 0x1c0c4a08a6d0d52))) (q (q (w 0x1aac28b8cee84e7 0x34741c186a70cde 0x25e60278378929f 0x11341be894f060a) (w 0x31143ef827307e6 0xcfc54742738296 0x2a1c5cb83788fbf 0xf402486a9060a)) (q (w 0x253c22649b1825e 0x2144510494f988a 0x2a1c5548743172e 0x1d0e23983051332) (w 0x26c43a183f3129d 0x52c622827308c2 0x28b437a42738122 0x1c6c34088518e0e)))) (q (q (q (w 0xcec46649b183ee 0x253c524844c919b 0x52c62289b107e6 0x147c38149b188be) (w 0x1c2c38386f50dfa 0x32dc49f851f8d02 0x244139871b1362 0x31140b8801103ee)) (q (w 0x52c59342738792 0x24e469486cc9363 0xe641ef83b30e56 0x26c43548963060a) (w 0xe0c1b549b3816e 0xbec1828d210092 0x339c4d983e307be 0x2dc340870b0e06))) (q (q (w 0x15ac1c085889367 0x18c437286a50842 0xd1e1a387050d22 0x189c34282450d55) (w 0xd1c1c183890d3a 0x24c04a8449089a 0xfcc0a58093929e 0x440b882731366)) (q (w 0xeb204acc450792 0xf7c1d9872b1272 0x2dc04a8963060a 0xf2462281710022) (w 0x34a4364409584e6 0xf7c1d9872b1272 0x19f44b183050732 0x155c26c8c3f0e0a))))) (q (q (q (q (w 0x31140b880b7012a 0x1aa204ac2730792 0x52c04987031362 0x11cc43840938022) (w 0x34844408576848b 0x61c122809307e6 0x254230883117de 0x5c400880b703ee)) (q (w 0x24e13983c9188a 0x24fc3818a650d51 0x1c6c675814b188a 0x2334461409583ee) (w 0xd1e22f870b0a3e 0x9cc00881f711b5 0x5ec63b40938126 0x25449f834684e7))) (q (q (w 0x1c6c675814b188a 0x44049828304e6 0x138c51b409583ee 0x2541f987210e0e) (w 0x33ac049828304e6 0x24e00880b7188a 0x25621f84f50de9 0x1aa2164c2350591)) (q (w 0x261440c43478e82 0x11dc54843899346 0x3f401384bd128a 0x9c411a81d90712) (w 0x11b4240442184de 0x299435a8702887f 0x446228c3f068e 0x7c1c443478296)))) (q (q (q (w 0xb2419f81d911c6 0x11de0b8874308c2 0x441e48c45068e 0x73c44844f58126) (w 0x2542b4451f9346 0x246439886e08aef 0x8d468d87f3147e 0x147e28f8a088b13)) (q (w 0x1c6c22f89cb0b12 0x147c21d4589812a 0x1c6c04a858904fe 0x31140fb84f508be) (w 0x1c0a27ac0930022 0x1aa228fc7010a2e 0x1ce468e45899922 0xaf40b382e08c4f))) (q (q (w 0x2fdc11586270d3b 0x23b43d44627988a 0x1dc4230833f03b2 0x2fac04886270d6b) (w 0xa0c0be81790326 0x1cae0fb89c68c4f 0xcf423d4741812a 0xd1c3a088690a7a)) (q (w 0x311427a81710c4e 0x24c00883c90296 0x1ec40488ae4868f 0x1c0c69080490706) (w 0x2dc6228c3f1742 0xd1c1f983e30296 0x13d618283de88f7 0x44622847708f5))))))) (q (q (q (q (q (q (w 0x203a1e4c3c90126 0x34bc23bc707012a 0x7dc1e4847b8e36 0xfcc00880b7188a) (w 0x1ad435443c9868e 0x2fac5d080910f62 0xa0c0be81790326 0xd1c1f983c908f6)) (q (w 0x31140fb80110126 0x2192008c14b016e 0xd1e0c380938092 0xa6a1e4cc011812) (w 0x24c354429b81c2 0x1a8223dc6810dfa 0x24e33c86ef0126 0x189e33785470d31))) (q (q (w 0xfea35acc650d51 0x1d061ee83e10622 0x21963408b4d0cf1 0x2222438cb510ce5) (w 0x289430e4891855a 0x445f0860c9187 0x253e29d8a1a91b7 0x27c4170821511b9)) (q (w 0x8bc44848dd8ede 0x2246115826905c2 0x31141e2861911ba 0x26b427286210a76) (w 0x26c628c8a1a91bb 0x187c4d888dd0c2d 0x1884305853b0c36 0x29c246ec011188a)))) (q (q (q (w 0xa0c2b689b3998e 0xf1430c84c111ba 0x186c30f89b10c2e 0x3114310860b0a76) (w 0x16ac30f88c30022 0x236c0a08d191a7e 0x139431080b7188a 0x187a2b6c0110c1a)) (q (w 0x15b6008856d07e6 0x128a43fc3a710fd 0x11245c4887f0fb2 0x188430a83c50c32) (w 0x289431048db8c36 0x25a430b48dd8c3e 0x237430e88db1393 0xfcc310853b188a))) (q (q (w 0x236e30d84d90c3e 0x23766708d0104dd 0x1dc4122819319c1 0x18843ec8c4908a2) (w 0x15a41e286190c36 0x1364310853b188a 0x311446189d98c36 0x186c26c861f0c42)) (q (w 0x15b446d8d3f0b56 0x272405b80110c16 0x14ec30f861b09b2 0x443058c450c42) (w 0x8ec26287e68adb 0x236e26c8a249187 0x2726622861b0c3e 0x18842b688c30c3a))))) (q (q (q (q (w 0x11741a440118022 0x10bc2e343499872 0x24be1eb892e8adb 0x27765b882bf1a31) (w 0x9bc2828acd0161 0x116c5b889fb046e 0x28b611783b693f3 0x5fc4d68bc50b92)) (q (w 0x116c21785a713f2 0x28de2f085e70ba2 0x8dc6a683ff1639 0x106c4d685d716e2) (w 0x2ef422485a70b92 0x7dc51b85df1ad6 0x17842f385d1188a 0x358c25d43ff8022))) (q (q (w 0x311422d8d4b0ee2 0x21fc58e44bb8326 0x175c083851b0baa 0x12ec2ef84490836) (w 0x14ec2f285db07fe 0x41e00885d10bce 0x85413681c11145 0x27e417082370bbe)) (q (w 0x174462289dd16e2 0x50400885e109b2 0x25821ffcd19135a 0x120c4fd801b12e6) (w 0x116c6a583ab0ee2 0x22242ef44bb8326 0xb8411782ad0976 0xffc0c9822b04da)))) (q (q (q (w 0x53468c85a7135a 0x179c29d81070282 0x41e0088c450ba2 0xb822eac1ef0459) (w 0x9f2444c165090e 0x61439282ed1926 0x11bc22d883d09a2 0x331410d8d0684fb)) (q (w 0x175444487651a06 0x228e2378c4503ee 0x8bc45182290b05 0x34b45e2833f0682) (w 0x27ec13e817f03e2 0x160e22d8bef030e 0x30040c28d6b0b75 0x20a451cd1b0faa))) (q (q (w 0x25866228c9313e6 0x146c0798c2d02e1 0x19f442585690d92 0x20c401f8a57085e) (w 0x47a4b9ccc903ee 0x112420b8b6d01e6 0xb0401989730b8e 0x17fa4b9c18102ca)) (q (w 0x1c1433e8a37876e 0x295c137822f085e 0x2ef42d84a3b807e 0x28ec2df85a90b8e) (w 0x244c4b088a312e6 0x33240fb8831188a 0x48a451c1070b06 0x22415f802d132a)))))) (q (q (q (q (q (w 0xcf4183496182d2 0x1b0c07988270826 0x120422484170836 0x614178847108da) (w 0x11c64b089850faa 0x258637e8bbd0c05 0x357428d87d70f76 0x7dc4188c930106)) (q (w 0x2ef42fc49739992 0x233c3ea8c01030a 0x41c2c1847112e6 0x31144f944719146) (w 0x8bc39c8a3692e7 0x25cc0b8830b11ba 0x7dc4188c4512c2 0x11c44d685831992))) (q (q (w 0x26b463c81071146 0xa6a39cc8a308e2 0x1a0c37f86050382 0x8a417082ad0e72) (w 0x228c0b48471135a 0xa6e0838c450b06 0x9f40f881ef05c1 0x238213ec45b13f6)) (q (w 0x2ac1858d0114c6 0x854251851b02e2 0x16c42e085bb1112 0x330448985bf0b8e) (w 0x50413e814d188a 0x8dc10a8c2888e3 0x1bac44087f31112 0x1ce64d681f71062)))) (q (q (q (w 0x220613e81f713dd 0x324c46e83c904e1 0x220428d80830156 0x26b439c81f71062) (w 0x32721e4c27d1992 0x20c41e488cf1926 0x26b413e8cc903ee 0x220628d84a28793)) (q (w 0x237413883470be1 0x15a428d81710156 0xf242fe86030bde 0x9f44188cc908e2) (w 0x7dc14d8141028e 0x243214dc107188a 0x5e422d89fb042e 0x31144f98912842f))) (q (q (w 0xd1e66481f71062 0xf260b2802d1905 0x5a4238c2c305c1 0xd1c004822b0792) (w 0x2ac041817902f6 0x16c444085c0868f 0xf2648985c70b7e 0x1eec3818c490df9)) (q (w 0x11446b2851b0fae 0x20c403b804f121a 0xb416147bb83ee 0x2411582e10f76) (w 0xd1c0a0814d0792 0x9c40558083042e 0xa6c0bd81790326 0x251a083cc45020e))))) (q (q (q (q (w 0x1f44300429b89b2 0x251c2f243478c06 0x34c404386028793 0x21e38586810fe6) (w 0xc2c33f8a2d0c01 0x11223ddc7b70a2e 0x1edc6ae47d79a62 0x1792440c2490616)) (q (w 0x179c2f085e311b6 0x1c0c21785c49147 0x147c21785c292e7 0x33ac2b489730a2e) (w 0x941ab84b88a3f 0x1bc08c81230672 0x2ac64a80d30e5e 0x1fcc04486eb0f6e))) (q (q (w 0x2504224499584e6 0x28544f18a909283 0x1bc19c81190246 0x92c06b80d30e5e) (w 0x2ac18586e91192 0x27be2b487b70a2e 0xb8428f89ad1282 0x147e0b2827319d6)) (q (w 0x25064c28c7513f5 0x1b224f9c2bf0582 0x1704358884b0676 0x246a425c1f7045a) (w 0x48c364806700e2 0x22422484170836 0x1c1433e884b1a76 0xb8428f84d9187e)))) (q (q (q (w 0x228c0b2827313e6 0x147e6228011020e 0x17142e3863b0b61 0x26542b4484b8b86) (w 0x9cc4f982e119d6 0x33ac4f789ad02ca 0x147c0a6884b135a 0x228c0b289f305c2)) (q (w 0x41c1398c450022 0x23244a387f29097 0x239401288ec932b 0x2240168119004e) (w 0x30fc2e08d3b135a 0x147c0a6884b09b2 0x9cc0b289f305c2 0x311400881071146))) (q (q (w 0x33ac51d8c6a8a3f 0x1f5e6228b250fae 0x1eee28b87bb0e11 0x3114425cceb0ad1) (w 0x8a413980870f76 0x147c3eb816905c2 0x41c62280111146 0x180c4a38600810f)) (q (w 0x33ac04387d7828e 0x21e62281070a3e 0x1eec185822f0e59 0xd0441c47bb8f6e) (w 0x2204161883b0892 0x33ac04387d719d6 0x311400881071146 0x267c2ff40878a3e)))))))) (q (q (q (q (q (q (w 0x147c04384d90e0a 0x91467e8588810f 0x8542b487b70156 0x7dc4188ceb05c2) (w 0x9cc2308bef030e 0xb044ca451f82ca 0x9cc675851f057e 0x311400881071146)) (q (w 0x147e0fb80871062 0x147c67587bb0ad1 0x228c0fb80871062 0x21e6228011020e) (w 0x2eda083c5170945 0x21742d3451f8156 0x27ec25f85e109b2 0x12ea3ebc45b0022))) (q (q (w 0x26b40b389f90456 0x178a25dc0110fae 0x14ec62284bb0792 0x178426c85d10bce) (w 0x8bc4a843c98022 0x345c2e480e1076e 0x31142e885e70792 0x2ac13843c98022)) (q (w 0x9f410bc193042e 0x171426c8d1484fb 0x147c04183e50e06 0x85466b8a27030e) (w 0xf8c0fb89f305c2 0x2ac66a44bb82ca 0x33ac3818c9509b2 0x1f5e0b2827d135a)))) (q (q (q (w 0xc2c06b80890481 0xf943eb485d8156 0x9cc25d885d0106 0x12ee1f1816504fa) (w 0x9f40a082170b05 0x2e3c38142178792 0x4c12580d88b07 0xc2c1ef83030482)) (q (w 0xf940b882418156 0x12ec1f187bb0b06 0x33ac62280870792 0x206a3ddc21704e6) (w 0xc2c1ee80d70772 0xf942c147d78156 0x5a43eb87b70106 0x12ec10b8ceb0f76))) (q (q (w 0x21c1f18c450792 0xf266b586be842f 0x17842ef8d6b0b4d 0xf2435c44bb8bce) (w 0x296a1e4c6b70b6a 0x147c18181650026 0x9c41ef83a30326 0x12ec1e480ab07ba)) (q (w 0x169e1f1891307ca 0xffc58e8237092d 0x26b45d088dd16e2 0x177c2e88bbd168a) (w 0x85c04385a70bce 0x2d140b388910022 0x17442f385df177a 0x21c10b85a71992))))) (q (q (q (q (w 0x2ce21ffcc450022 0x302417d8d250092 0x23741ef89331802 0xf9404180ab1926) (w 0x7dc41883e30e72 0x11446244497935a 0x1c2c34087030dfa 0x20c02783e5121a)) (q (w 0x2411580ab00ee 0xf8c016849714ee 0x2584340449782d2 0x2ef433845b58e16) (w 0xf9435b85f30d7e 0x125c39cc7d70b6a 0x31142d383ff02d2 0x85c04383e30022))) (q (q (w 0xf9412083c887ff 0x9cc1f189130976 0x179408385e28483 0x17442f385e10bbe) (w 0xf8c42e8cd4820f 0x1ce40b481f71062 0xffc120810702d2 0x21c1f182171992)) (q (w 0x32c2043c011188a 0x179c2f285dd0a76 0x41e0088c450ba2 0x1d5a10bc0ab1295) (w 0x2b52120c9730a32 0x1cac3d1834101e6 0x14644d342418482 0x16f42e285c70b62)))) (q (q (q (w 0x1c6c6228241029a 0x1a02120c08703ee 0x20c1f2870b134e 0x1c6c10b83c98ec2) (w 0x2ac1e443ff83ee 0x9041f183ff191e 0x1c6c0838c4502ca 0x16a2120c1f7010e)) (q (w 0x28ec22485c7084a 0xf261208c45164a 0xf940b8c21702e1 0xffe4e5822f0e5a) (w 0x9c41d181ab14b5 0x160a24bc0ab07ba 0xf9438586810a76 0xffc24b87610106))) (q (q (w 0x7dc12083c907c6 0x9060438107188a 0xb8411681e517a1 0x33ac2bb43c993e6) (w 0x31140fb871b0482 0x21c0834241810e 0x272c11b8940820f 0x2043c4807687ff)) (q (w 0x24115884d005a 0x7dc4d6816907fe 0x1c6c10b8ab0892f 0x41c0fb8087188a) (w 0x5e41158470842f 0xd0441d447182f6 0x12ec3d182168977 0x11c41ff822905c2)))))) (q (q (q (q (q (w 0x5a404381f7092e 0x271a10bc241020e 0x85c6758241812a 0x85e0438c4503ee) (w 0x1bdc3778d6b0b79 0x332448989690de2 0x25a43704497981e 0x272c11b87f3030a)) (q (w 0x12ee6078cc903ee 0x61c049851908f5 0x303c3b080ab04e2 0x24c6648bc68127) (w 0x8ac0168077009e 0x125c4d684bb0012 0x85c0438c4502ca 0xedc2fc4093820e))) (q (q (w 0x8bc0c288cf0faa 0x1bbc5de85fa820f 0x16d44b486790dee 0x303c6648c450126) (w 0x15da049c087042e 0x85c6078cc9188a 0x336a043c093010e 0x186c5ee85ab0716)) (q (w 0x9c40c981848127 0x183210bc0ab1926 0x85c3ec894f13b2 0x311430d8093135a) (w 0x188400885cb0c2a 0x21c30583c50c32 0xac443b861a8127 0x186404985e9084a)))) (q (q (q (w 0x21c3058621078a 0x187414d861e8127 0x182c310853b0c36 0x24e0438c450126) (w 0x188429d8c451a09 0x24c30b84e30c16 0x25a42ee4087810e 0x116c62485de8127)) (q (w 0x179c14189b308a2 0x21c14285e10ba2 0x178426c80930022 0x179c29d85e5188a) (w 0x4404382850ba2 0x178c46d85e08127 0x179c2f28c450126 0x21e0088087050a))) (q (q (w 0x17d2049c2450d69 0x179210bc95b0f02 0x31340c2429b8022 0x297c0c986eb0592) (w 0x11ee0488a12878b 0x24a24bc53d1ab9 0x247c23080fd01e2 0x2fac0bc81cd0842)) (q (w 0x1bac1e28c450156 0x3354043829b050a 0x1c0c38384d90a6a 0x21c62283c50e16) (w 0x1b32049c29b050a 0x34dc4c580fd136a 0x8ec540830b04d2 0x11dc385871b050a))))) (q (q (q (q (w 0xa6c049871b0e16 0x24e0438c4503ee 0x1a7414dca950fcd 0x1bac30185c5057a) (w 0x51c0a685e5050a 0x24e04380110126 0xbfa1e2c80f0bc5 0xbfe28b85e318fa)) (q (w 0x8ec1b7c7b906dd 0xf1425dc08708ef 0x31142f084d905fe 0x442f38093010e) (w 0x61c0bd8ba285ff 0xf1411d8a5f1502 0x138c28c85e10916 0x31140fb82ff0bba))) (q (q (w 0x442f38093010e 0x12ec51285e285ff 0x13642f38093188a 0x178a1e2c0110bc2) (w 0x1464245834911ee 0xaec2f083c50bba 0x9d413f828316e2 0x179c049808705fe)) (q (w 0xa6c17040118022 0x3c448f429b857a 0x2ac5f582ff839a 0xa1428b87b70dd2) (w 0xf144808d5e878b 0x16221e2c1f7057a 0x3f412286cb18b2 0x734210891f08c2)))) (q (q (w 0x2ac1388beb0326 0x145c3db86e90c02 0x3232122c28508ee 0xb240ec838901fa) (w 0x4423b83c5048a 0x282462280870126 0x4423b83c5048a 0x12ee62280870126)) (q (w 0x239417087171375 0x7c40f784cb003e 0xb2425c83891a36 0x20c461f833f03b2) (w 0x21c0fb84bb09b2 0x1c4c011050a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170374),(1,67959012582317134502898406325194252306),(6,954875282531164297),(8,55314186103097052943999007),(65,1753174),(67,6863013041019690926127),(71,534854176828936409132123234440),(73,55314185958981864868143135),(74,16242229367),(93,26597548735744645909323783),(129,95663820357678),(131,56221692246185694637293599),(164,79167052046361),(183,1342104577880981547),(184,569508035411269249077737078846),(186,563014832191529022),(187,14315123789751604543522),(197,10847144907794660253702),(198,102816284008621),(207,4612217505312737574971),(209,13282196230454150496295),(215,516155),(223,95),(225,194621209362531),(226,129208053096635),(232,1094476426558980268),(238,102816082641057),(240,100066162352191),(241,102816283861146),(243,842269349196808334),(252,995364245313847356),(254,6936696433977169445009),(267,65892212976519090115174422),(268,549504033107984443),(281,129206509232294),(288,8929260055255417864254),(290,314451981451415853655077238272950708469791),(294,8966135553749580988598),(295,102816753819818),(298,14832607381),(299,16443408573),(308,1094503364593860777),(313,8929264565456276480169),(315,1094498968896454834),(316,6161892629037869097010),(318,73450914551736047127232665),(328,302090619030650835145106874395),(331,12550660253),(332,4746653354682745509547569660157966),(333,68915671629080377819373713),(334,4612194984015260246045),(335,1040450275608510671),(343,129207784308911),(347,10603716638),(354,128104380170377),(355,125357010673832),(356,12550856885),(364,8707854096425366560916),(373,14499591248083033849922),(383,12550774941),(389,968375087236792473),(393,4612235490020875821085),(398,1094503917571219657),(400,128104380104841),(404,1035927976296177703),(405,8966185102140568354862),(406,1486246157188956235),(417,133055739773139),(419,8928926761942944022556),(420,73450729890642175456633005),(426,119310770569368),(429,15906209933),(439,1094501715594895538),(440,113812742340767),(452,4685689755278628348954989738328095),(457,14027440272),(458,12416573609),(461,1089997568023396438),(463,36875705900513246224801823),(469,129207784276138),(471,36574359866791184122036249),(475,562982392370028573),(482,40213832572157037533154443900091875375),(484,581900129562122493580952182928),(500,3579078210303484485654),(502,4169401060403976577041),(503,4464548966683915132960),(504,65894353078105948973416480),(511,601709891970928209919810568360),(515,7489927583114235363354),(516,8523422700980582056135),(518,8523413693780991590574),(519,990912328639266973),(524,133606502392039),(528,4908925025725567396295265016414358),(531,102815008735374),(534,14832844956),(535,4169401061505165950993),(538,436896997308817433),(540,53199193189131450421870623),(541,73146653689263102775509054),(543,127008962789574),(545,3210012709596625575950),(551,4464621025928092524561),(554,1035945569623597142),(555,436879402505281550),(556,71335035919336430667890831),(558,15705358563),(559,16242229475),(560,16242262243),(561,16443482301),(568,6863017550670860615825),(570,927794302950825999),(571,133606166454455),(572,531485235478224955),(573,45640417957587126308823057),(579,125357010518173),(582,64987400652649227045126286),(583,62265509430784726749659166),(584,8412701700842472407194),(585,517946946456313882),(587,73148645874545180833202223),(589,15638249672),(590,15638003880),(593,4612217505313006010427),(594,563012083009732682),(597,36876296263881447094837295),(598,73450877460089516103991465),(600,103366643802269),(603,119309226336310),(610,103916399476766),(611,133051511119902),(612,87971601801366),(614,15906717900),(615,15906717868),(616,15906472108),(627,2535603294400293739227754827317336),(629,96768768712849),(633,8412701699742960402574),(634,1040450275608486038),(635,36876591452328370083913778),(637,100067236364351),(645,128658095792295),(646,571996609764109536384279568406),(647,2535600817310809674953263623241762),(649,16443654356),(650,16443408564),(655,534855083523314635301201322128),(665,113811266068650),(670,16242262139),(673,3948026620722459303962),(676,2535593388461463621562058521575471),(677,10738720918),(678,129206509240495),(680,531485236350664763),(684,133053592060083),(687,126458401571015),(689,436899747497443360),(693,1751936541212688390),(694,43525904807617020773990432),(695,4243021385370123362333),(696,1823994135250616326),(697,1842008533760098310),(698,562982942729912346),(699,8929260026667310235710),(700,113811198918822),(703,7674638252319962153096),(704,3350827),(706,129207314825403),(707,391843406298734618),(709,4612167936026263920666),(710,7342299588977828159502),(711,15052993570294320398402),(712,1094498968359354550),(714,1035927981598785678),(715,508960089509019662),(716,414381198463688735),(717,7896026205551489368087),(720,4422075381113129935665513705496598),(721,4612194978516896579613),(722,396364600662482975),(746,1067450430144184464),(775,601676641603649509459115859999),(785,4353683833214512390169),(787,981897980947685454),(788,8670996659618042208458),(790,73450729886136926427553966),(797,4612231017211601076283),(800,129207784546474),(811,126458199982199),(814,111613048217770),(843,981886981669904411),(846,842274297200484497),(854,4612194978517702271008),(856,129206173704365),(857,680093575471693855),(872,1035927981598662798),(902,1094495120471548102),(903,783705507583754289),(904,508960089509019718),(905,126457662546031),(906,125359158403281),(907,113813011112078),(908,4464621029226963206169),(909,15436464239),(910,33247747651866065744683025),(911,126451421356128),(912,126454038577241),(913,10201464921),(914,129207784571087),(915,1058459725644046478),(916,1058459725644292241),(918,837755300651352095),(919,1026940026482163865),(920,544999334170386520),(921,4353927049037618855995),(922,1035907085978312785),(923,711647912471961630),(925,4501537040870480265278),(926,4501550551669362376766),(927,6161744005855139651682),(928,968390482211307670),(929,8929264587448589607080),(930,1094495670428688586),(931,8523422700980246069390),(932,8412692695292820635790),(933,1040449725382910150),(934,1026937277300465809),(935,995348850271780944),(936,1035945575932575886),(937,1058448728514674830),(938,1094477526137757846),(940,981870488190722141),(941,8670739917045080899614),(942,833232459436818520),(943,4169401061505165893649),(944,15436791927),(945,15705358447),(946,927828394320977935),(947,3210012722241076453390),(948,117659422089262),(949,14362787959),(950,15436529783),(951,851272699154243614),(952,1040455773166624934),(953,10671595662),(954,100066296061983),(955,62265435742876078841716768),(956,1044962121573064870),(957,8670992151613790937178),(958,968374535870169230),(959,1094498968695120022),(960,409860003831472150),(961,118211527385238),(962,111612242813098),(963,797205861105492048),(965,129758144102575),(966,129204361674911),(967,102266998014131),(968,118209916428351),(969,7490080713748104462364),(970,127008761110703),(971,125356742115481),(972,968361891486441614),(973,517974437200117819),(974,932341340871843994),(975,12215115830),(976,968388282986971311),(977,14631256187),(978,86322065391674),(979,1040455772025569454),(980,1040449725382910154),(981,563003285842771994),(982,12416393279),(983,549504033309384766),(984,28412671625756449282711574),(985,396364601467789343),(986,62871706577752443885592712),(987,16242098295),(988,1094503917570973879),(990,113261912449102),(991,963870386419589150),(992,4501537040870480265275),(993,117659958714422),(994,14362271840),(995,113810192195738),(996,113812004143263),(997,125356406612143),(998,98967925784622),(999,932341891634380959),(1000,563016481593065532),(1001,963869287847886934),(1002,98967590600828),(1003,65289927187904618030137497),(1005,100066162303006),(1006,113260301770782),(1007,129206509420689),(1008,96218006151322),(1009,1035946125889749142),(1010,16309330098),(1011,12617998514),(1012,537328847096122237376208683148),(1013,1094498968963571890),(1014,96217939001494),(1015,102816082550934),(1016,1062978718233223343),(1017,98967590600824),(1018,12214788192),(1019,4929209907280251825732771807944751),(1020,981888633891168346),(1021,968388282987126926),(1022,13960339654),(1023,927820695659610193),(1024,581898014900808513559896252438),(1025,1040455773099507878),(1026,128653464559646),(1027,1044962120432017583),(1028,1040432130981970062),(1029,1094487969752801310),(1030,391843957598208031),(1031,4612217506412718964798),(1032,102816082608270),(1033,1058472370632253582),(1034,1089973926376104090),(1035,1058472918575866025),(1036,1058470169796755610),(1038,102816082567322),(1039,66196252509633430609363084),(1040,981870487116439579),(1041,16309330130),(1042,102816149790879),(1043,1099011914909573335),(1044,16443654361),(1045,15704383591),(1046,129204495949967),(1047,977394931881607310),(1048,15704899695),(1049,4612231017211802509404),(1050,117659421843502),(1051,128654538301536),(1052,14631010397),(1053,129206173802669),(1054,15906513068),(1055,14295900304),(1056,101716369547318),(1057,114363102478495),(1058,101717040799896),(1059,120406858686539),(1060,4464643554371254550553),(1061,8929061866084682678334),(1062,792727553399988360),(1063,1089956879851757596),(1064,73148498129451406196195387),(1065,8486484158686758821927),(1066,601692660903777071975251804186),(1067,544999333096251417),(1068,4612235521361185693788),(1069,15705260155),(1071,113812742193233),(1072,4612235516961729503261),(1073,6826015962937036996744),(1074,8486339996767291375641),(1075,102816552321087),(1076,16242131067),(1077,68613144909146062205116446),(1078,119309092487317),(1079,119308287082633),(1080,981886983817895994),(1081,4612231017210325721117),(1082,4169459615997507272721),(1083,563012083009683516),(1084,37783433413511580656222258),(1085,981902378725728346),(1086,121510196510876),(1087,8966158076695788839119),(1089,1040450275608436886),(1090,8929210537655118815386),(1091,102816283893914),(1092,8412544056711290527897),(1093,990912328639144095),(1094,4464643554371321651225),(1095,16241320023),(1097,15772434587),(1098,430851192642043078680024645678),(1099,725166957623975991),(1100,1058466322848465038),(1101,1040432681274695830),(1102,15772434575),(1103,124806986391724),(1104,1089968428347703312),(1105,8928908730499990937624),(1106,8080642289268698595479),(1107,1058448728581857422),(1108,129207784399017),(1109,4612231017210728341529),(1110,36876591447815424003498039),(1111,119854821285981),(1112,6161743979463571816470),(1113,120410617757855),(1114,3800308532600855977998),(1115,113810125045910),(1116,4464643520833666670617),(1117,11812593830),(1118,1040449725315416223),(1119,96218677321870),(1120,7785075503138874343474),(1121,1094477526070444062),(1122,8412701699742960443534),(1123,129207784399023),(1124,1089970077414260850),(1125,120410080493661),(1126,129207784661199),(1127,837768498281513018),(1128,986391134678106271),(1129,981886985562701887),(1130,1089984367642452046),(1131,1058466323049865370),(1132,1040418382992457758),(1135,1094495120404332698),(1136,563012083009585200),(1137,1040449725315760270),(1138,13960339611),(1139,37783396492999085888364600),(1140,932341891634299039),(1141,1026942225639637192),(1142,1058460824954568874),(1143,936862535503962271),(1144,111612242813070),(1145,120410617782426),(1146,1026942225236975816),(1148,35667370430758769427669039),(1149,16242221173),(1150,120960977617099),(1151,14765744338),(1152,129205234262173),(1153,8486475169637500305608),(1154,4464621033075992485936),(1155,102266258841655),(1156,129204361674894),(1157,4612194985665601798224),(1159,932356186829086879),(1160,7674746342010023714956),(1162,779210707002671252),(1163,87971601793169),(1164,1089970077414260853),(1165,1058466322915647630),(1166,1094477526070542490),(1167,102815948423322),(1168,129758144315579),(1169,8043600124601765904416),(1170,96768768688283),(1171,4353868498943659786262),(1172,102265185591326),(1173,34760196396652087761952794),(1174,517963990832963606),(1175,119310837670039),(1176,113812742299790),(1177,1094495120471548054),(1178,133605831188693),(1179,3579091739248066535449),(1180,1058466322915647686),(1181,103366643785882),(1182,96218677125262),(1183,73148498138464653838893118),(1185,8043483031011857203232),(1186,133056142303399),(1188,127007620407462),(1190,109412682498185),(1193,37783396470475589589622846),(1194,4612167953620597465117),(1195,1094503917235429559),(1196,27505977261037230997348369),(1197,3468253615829677219862),(1198,4464643547774855872537),(1199,111611168940174),(1201,1040449725517127830),(1202,37782879889577884168896591),(1203,69520835235903577914851375),(1204,4501550550020094935102),(1205,95667176079409),(1206,716156463458951310),(1207,968387730009694353),(1208,1099011914909311159),(1210,986376289995956366),(1211,103366643761311),(1212,114363102445713),(1213,8929066404873313271962),(1214,28413114347605971907616790),(1215,33249039131134402605867025),(1216,28412671625748202878320657),(1217,950307905725718559),(1218,124806650757288),(1219,9039940540592490430638),(1220,1089973926376063130),(1221,1094503914618151066),(1222,463044889653476986965352742972),(1223,37783396411923842470223897),(1224,563003285842886688),(1225,3579064710501799034897),(1227,3357699267022003896351),(1228,125908511481958),(1229,133601266884638),(1230,4612122919274195189789),(1231,4612122919274195181597),(1232,102266796490815),(1233,129205167038618),(1234,3578947591070816616470),(1235,4612217503662865891387),(1236,4464621029226963197977),(1237,846779546095444138),(1238,101166680875153),(1239,113813011087519),(1240,36876702119275416791932990),(1241,8966158075593995247784),(1242,4612217503662866128958),(1243,4501442453732627988506),(1244,4612095880082298912797),(1246,941305654743367768),(1247,1040418383730794526),(1248,4501501001627026833463),(1249,544999332425162777),(1250,6420183078717662928942),(1252,5829734140473866838046),(1253,8486331036855090659496),(1254,8375384821547146109007),(1255,113811198918825),(1256,8560329705974331457736),(1257,4612217503662664564767),(1258,133605831114962),(1259,8966176092744169717970),(1261,69521204589668203077492895),(1262,467993324858934834043308744728),(1263,1094504467595583690),(1264,508950193568473105),(1265,133055739748507),(1266,531483586009358398),(1267,37783101264018667076845585),(1268,120410617757883),(1269,465521978694990563564387024926),(1270,3468402267055859392541),(1272,810742502202261534),(1273,129205301215389),(1274,7896026206651471315096),(1275,4612194984014454849553),(1277,15839617250),(1278,102815075917974),(1279,842273746370945177),(1280,133603280773303),(1281,4501550550019490693175),(1282,563014831990071358),(1283,1058458625931321514),(1284,8929278038866796462142),(1285,103916332564659),(1286,126454441369630),(1287,3579091738697908314141),(1288,4612194984016132972623),(1290,129207784677578),(1291,119854217388122),(1292,1058470171944542412),(1293,4501537040870077489214),(1294,4464630040274307604542),(1295,644062579161038879),(1296,8929264583050610270409),(1297,7785057475544413298710),(1298,4612231017211601076286),(1300,13825335403),(1301,128655343706218),(1303,120407261962382),(1304,3948026620171965292614),(1305,129207382007995),(1306,4353895520541424107599),(1308,698105774689484831),(1310,562999986703556637),(1311,8412557571359201657000),(1312,810743601982406702),(1313,4612231018861204144216),(1314,7785075503138941591602),(1315,563016481593196636),(1317,35893516906349038996672578884435828810),(1318,8929206035155875692742),(1320,1026924630433398941),(1321,129207382007965),(1322,391843406298734606),(1324,1094495120404332701),(1325,534855084556336815274632355976),(1326,129207784521915),(1327,1094477526137757862),(1328,129206576603278),(1329,113259362132049),(1331,4612122919273658318877),(1332,1026942225773822109),(1333,12215107647),(1334,508960090381475872),(1335,8560329705972183711912),(1336,133605830893746),(1337,8929282601847367581903),(1338,8929070911221921120426),(1341,130306826453197),(1342,4612194984015663161404),(1343,53199119357155448965939336),(1344,73450729886136926427529384),(1345,4501501006575298920503),(1346,65894057912181973064597536),(1347,1044962122311327951),(1348,124807925784691),(1349,8929206034048377094166),(1350,1058466323519676623),(1354,8412557571359201697937),(1355,103366643761295),(1356,127008023118031),(1357,87971601817742),(1358,129206576603281),(1359,8412701696994047139994),(1360,7342335626572550955106),(1361,1058472920455176334),(1362,1026942225639629000),(1363,129206509420686),(1364,1040456873416532166),(1365,1067478470241165512),(1366,3529537925511141810234006117400608),(1367,73148055371556043652522006),(1368,8486466111304243068990),(1369,37783396506510983275405337),(1370,6678442016945235722380),(1371,8966104026902922125513),(1372,972895731106570441),(1373,8486322025807343861928),(1374,8412710711340798935190),(1375,8375353294700285845542),(1376,586853402463107160786244788366),(1377,37783396492990287110930457),(1378,932333094467453073),(1379,6309335972843594014818),(1380,6715425585332479049791),(1381,8966176092744169619654),(1383,436899747228549145),(1384,87971601817745),(1385,819708464737247286),(1386,66196141802114401211973664),(1387,6715330998190666883126),(1388,129758144315567),(1389,103366643802266),(1390,927841585306673206),(1391,8375664084311025746090),(1393,1058448728716075162),(1395,129205167079578),(1396,1094503917571096746),(1397,36574175444404033942659089),(1398,837769594638655542),(1399,123615100291544634567647238),(1400,851283146058317978),(1401,102816485294234),(1402,819754099772031030),(1403,986391685037899933),(1404,12214255646),(1405,4169401061505165942801),(1406,56221765636780341953028118),(1408,113261912383542),(1409,126457662529583),(1410,4612185971318447603792),(1411,1058449279075868826),(1412,1094503917571219669),(1413,113813011087535),(1414,133049028092016),(1415,1094478076094881962),(1416,62871485144761566481203340),(1417,851280396406726710),(1418,133605361377451),(1419,1040428282691272873),(1420,702645112270495777),(1421,1058449279075877039),(1423,837769597994262591),(1424,3357586662186302021646),(1425,8523422699330979070151),(1426,711654512695975969),(1427,508960090113040416),(1428,30575955856385754019632212759615365134),(1429,3579091739247462580241),(1430,1094478076094898346),(1431,819743103312715800),(1432,4612194978515822813201),(1433,1094503917571063974),(1434,1094503917638443174),(1435,120410617364623),(1437,121510666354899),(1438,113256207884305),(1439,819750799357239312),(1440,87421577068602),(1441,100063813394486),(1442,702645111263797276),(1443,981868288160776281),(1444,6715047236225407901710),(1445,56219515161046939129290769),(1447,6863008549519725232191),(1449,4464621025928226742289),(1450,968376736504078478),(1451,986391685037899935),(1452,1040455770481934478),(1453,981884786002575423),(1454,100067235856447),(1455,119857237205085),(1456,8929205985121787617370),(1457,846779545021571226),(1458,103366643679391),(1459,8929066404873380380826),(1460,37783396492984789552783385),(1461,100067235987519),(1463,100066162245695),(1464,810742502202212376),(1465,4169401059855294529565),(1466,1094495120403939471),(1467,7969961829223346978968),(1468,37783396492999086156800060),(1469,508963937866612783),(1470,37783396411906800039993369),(1471,36574359983911165934452774),(1472,102816149790865),(1473,65289410570967669760229521),(1474,990912328639144093),(1475,15638143144),(1476,981871586695684126),(1477,8523233530552564129959),(1478,129207784562858),(1479,4501537040869876023343),(1480,788225053955334286),(1481,1040455772025569327),(1482,1094498966547349654),(1483,15638077608),(1484,7600878300365559554063),(1485,10201276503),(1486,86871888592929),(1487,5829855740962542395422),(1488,14362542169),(1490,1053910488633172043),(1491,1058472916629209118),(1492,86871619870750),(1493,12282224793),(1494,1058445978594369566),(1495,1058432781971808286),(1496,128104850071694),(1497,35667112144808293027143702),(1498,8634098642579275219111),(1499,534855083523247076908274466960),(1500,819754100107386934),(1501,1058460825156141226),(1502,4612167936026263937053),(1503,6715326495140123959319),(1504,65288783476248604570755208),(1505,1094503914618151085),(1506,133605830852786),(1508,8670996655768945770638),(1509,1026919682832416934),(1510,62265288168923489165336608),(1511,62265435742876078841724960),(1512,129207784317098),(1513,1026922432148373672),(1514,15369650290),(1515,4612231017210392829981),(1516,129204428857486),(1517,129204428857503),(1519,37783396492999086157029405),(1521,1925349),(1522,13960339627),(1523,1035941172315086919),(1524,5571448188348534546502),(1525,69823878640316744065187990),(1526,11812593819),(1527,127008760987814),(1528,5829734140473732726814),(1529,127005338452137),(1530,31133418919791602168225814),(1531,7600707130047299518496),(1532,7600770183740147687454),(1533,126452159619177),(1534,96218006151325),(1535,96768768606367),(1536,1053941280395296874),(1537,3357663238223441420305),(1538,1094473677444317352),(1541,8486430115490425069607),(1542,8633607704034765561918),(1543,128658296397871),(1544,102266259095598),(1545,481917598943272974),(1546,486447588594638895),(1547,102266795712559),(1548,3948017612972643278879),(1549,128655343706227),(1550,963870386016215063),(1551,4243030392569445408790),(1552,702645114417979425),(1553,3947868970543292342289),(1554,98967590600800),(1555,1035926881885814886),(1557,67078129041470),(1558,8966144560948835467414),(1559,1094495120404390089),(1560,563014831990095931),(1561,8255234144),(1562,15704481888),(1563,14630740064),(1565,8966176068552027988146),(1566,299617156619161784526542594073),(1567,13825335343),(1568,539805937133561809179447034001),(1569,8928755616911035449406),(1570,10603716655),(1571,128656685785135),(1573,56826413437437686773571754),(1575,34155954712645875041427470),(1576,927841589534507071),(1577,3800452665383265624078),(1578,981863890114289680),(1579,8744693534779314937998),(1581,644064778452729887),(1582,123315045737123898500644930),(1583,102815075917969),(1584,87971601760401),(1585,129207784661162),(1587,1058470169864003759),(1588,788217906391654545),(1590,65889999335705049120899103),(1591,129207784399020),(1592,127005875372207),(1593,4280162600086766542898),(1597,100066028085276),(1599,66497856833787026402918545),(1600,53198971783200660266270860),(1602,133605897912431),(1603,12483256432),(1604,7674566190327676370993),(1605,6863008500583537827867),(1607,65288783485260751829147798),(1609,1094492919233421465),(1611,7674566196924947480712),(1612,4501501002727008223287),(1613,55616823422429918951276689),(1615,15704481904),(1616,1094478076094881946),(1617,14630740080),(1618,1053955570891857998),(1619,36876591447815424607707186),(1620,1053962166686457949),(1621,63173938086708093874684044),(1622,6493974569610265067601),(1625,126456051982451),(1626,6862891410292029530143),(1627,133056611958907),(1628,36574359938868021761269782),(1629,119858982215770),(1630,127008761061545),(1631,1053944577990287390),(1632,702640713216827423),(1633,1040455770951762088),(1636,15704998011),(1637,12483256427),(1638,1053944579600900150),(1639,12214829175),(1640,128653464657950),(1641,62264992935458713857949744),(1642,8929187969073272307774),(1643,99517682008208),(1644,7600896314764337471503),(1646,819750799961473087),(1647,1089957979497127966),(1649,981886983952359454),(1650,837768498281513083),(1652,5718927546100824137750),(1653,16241868923),(1654,62266394874495866761756734),(1656,7600770206280807202849),(1657,102266796171322),(1658,119856432111632),(1659,1031403486014873631),(1660,1035947769452257382),(1661,702614320642777105),(1663,7600761203479598972961),(1664,8966158069548157657238),(1668,133053390217307),(1669,133055538217083),(1670,981886983549706264),(1671,12214788208),(1672,1035927980054863896),(1673,981886985562972214),(1676,711654513232846881),(1677,98967590600816),(1679,26297051441430848226975769),(1680,927825092632322126),(1681,981886981401468955),(1682,981883686357368922),(1683,837753100084912186),(1685,810742502202146832),(1686,1094503917571096749),(1687,83571206004825),(1689,86868868063262),(1692,963853891463290969),(1693,810745250981224560),(1694,7600743158844318515232),(1696,711652313672720417),(1697,117658214129692),(1698,539806542260518367199908053025),(1700,56826155070416369027842188),(1703,846777896626552977),(1704,126456320417850),(1706,8929075406574271570034),(1708,8966176086145354850458),(1709,8486484114706763808800),(1710,5829720631325326295087),(1714,8633913960905329852478),(1715,4612194984015662809105),(1716,4612194984014521950225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ee51983430b09 0x2aba265c8690a7a 0x15a426c88310976 0x2ac04183e50996) (w 0x5e40be8beb0122 0x11dc1e282450712 0x24c0438c4503ee 0x1f52122c011050a)) (q (w 0x1f521c4c8c9101e 0x160e46484bb8a6a 0x262a2c4c5f90309 0x1d54134809119d2) (w 0x169e142823b1502 0x16d65e881cf0459 0x185615e816505c1 0x21c00885a70481))) (q (q (w 0x1ad612281f7188a 0x190450c877702e1 0x8d430a8583039e 0x117c14289cb0b6a) (w 0x169c35a853d10d2 0x31140438011048a 0xaec6a7417183ee 0x8d40b485830b6b)) (q (w 0x14f445489cb02e2 0x9142d3845f0d6a 0xa140438c4503ee 0x7c03b41718022) (w 0x262c6608019048b 0x18b422e81ab0c2a 0xb2423b8bc51502 0x504142823b14be)))) (q (q (q (w 0x14d45c785c088ef 0x31142e385c30a2e 0x440b88477029a 0x160e0fb80870126) (w 0x145c29a8b8f0bfd 0x31141e28b9d0c02 0x7dc0498477028e 0x24e043801102e2)) (q (w 0x31144e582350711 0x25404381410b6a 0x28221c4c1f70e36 0x25438d83891152) (w 0x11dc2c1809308be 0x7dc008828502e2 0x1c0a008c087188a 0x1882049c5c510ea))) (q (q (w 0x21c461861d1392 0xcf442140118022 0x16c45a58680810f 0xe260d781718ba2) (w 0xf162f083e70d71 0x11de2d4838b0bfd 0x11da2c1c0eb0f8d 0x1c1223bc44d133a)) (q (w 0x169e23b85c7085e 0x16d62e483e70be5 0x30842f9cba10b4d 0x1c2c4b486f68c5b) (w 0x1ad666481f70e36 0x4e2395ca0f168d 0x1d3c209473981d6 0x8c531844d1a8a))))) (q (q (q (q (w 0x2e84075813b00b2 0x440ad8739015a 0x112446688388e9f 0x9c6964755979e) (w 0x2274237877d030a 0x9c411b819313f6 0x1d5e22d80ad04de 0x1d5c5d0845b0ea9)) (q (w 0x1d563a78c210022 0x1d0441f805914c1 0x169a3a0c0ad0fc6 0x1e263a787779842) (w 0x1d0449983990e55 0x2d146938ba1015a 0x443aa878907c6 0x21c531472b8e9e))) (q (q (w 0x441f8844d06fa 0x34045fb40879842 0x4404380ad04de 0x2a12043c74f1842) (w 0x2b413789331a02 0x4404383e31742 0x2d1a043c74f1842 0x5c423b8b451372)) (q (w 0x275411783a70d6a 0x1174056877f04de 0x308439580870c5a 0x21e1c480110e9e) (w 0x3ac116882d0275 0x18b60ad89f305c2 0x20c466a80ad0e71 0x33ac0fb815b0c5a)))) (q (q (q (w 0x9ce04382730022 0xf7c1828a6314cd 0x34bc5a28ba1015a 0x308400885a707c6) (w 0x33ac0fb824104e6 0x2b42043c389010e 0x1fdc50d424182c2 0x4ec4de88e484e7)) (q (w 0x2c641398cff00a6 0x20e45d08cc907e2 0x9ac07c827680a7 0x2fbc025813d0276) (w 0x28ba2d3c45b0eae 0xd4c62b462d8096 0x17ba266c4cf099a 0x14c0d785d1126e))) (q (q (w 0x2b40128ba1099a 0x18b409e813b1072 0x90423885a70096 0x14e043801102c2) (w 0xb822d3c04b12bd 0xffe1ff82291076 0x112458c827319fd 0x9ce5d088390f46)) (q (w 0x6bc33c8bf50cdd 0x1d441ff84cd04e6 0x2b401280831742 0x169c138813b0122) (w 0x14c0cc804b0c5a 0x5840fb824108e2 0x21a029c011010e 0x18120ccc0110482)))))) (q (q (q (q (q (w 0x228c2248151068e 0x2442139c8391742 0xd1e41e84d105da 0x180430188330bf9) (w 0xfc458c81510c0a 0xb8411483470972 0x5844518273055a 0x24ac33942739072)) (q (w 0x6413981af0cfe 0x4ec41c80df004a 0x20c025862d0b4e 0x2b409e427382c2) (w 0x286c67f43478096 0x9ca1f8c4491632 0x5840cc8053068e 0x445d580870022))) (q (q (w 0x352416081d080a7 0x4e409d8267002e 0x56c142827f01d6 0x66622d89b2810f) (w 0x6bc139c8650ba1 0x14c0438010868f 0x14c1428ba10eee 0xffe02c8746810f)) (q (w 0xe9c07c88231859 0x180c38c85fa88e3 0x14a266c5c90bfe 0x2b42a546b585ba) (w 0x1ad400880870e57 0x1f418d8014810f 0x744114801580ee 0x4f409d82670032)))) (q (q (q (w 0x14c14182850096 0x21e008808702c2 0x1a0c33f8ac30d01 0x10ea133c1af0ba2) (w 0x30fc16088cf035e 0x4ec00b80591a92 0x1cac5d0877701d6 0xa0c142827f0022)) (q (w 0x1ad635a808700a6 0x8a469d84d90875 0x12c09d8019002a 0xa0c35a826702c2) (w 0xa14043801104fe 0xb12029c05304ea 0x7cc1ad40878372 0xb1611084ea83e7))) (q (q (w 0x34ea1adc25b177d 0x6bc4dc443b8456 0x1ad637087ca89d7 0x28c2220c44118a5) (w 0x146c4244741887a 0xfbe21b83ee8e9f 0x218221bc43313cd 0x14741d747558a76)) (q (w 0x5ce0b9850e875f 0x22d2287c23b1875 0x13940ff47778596 0xa660d7829883ff) (w 0x1ec23bfc43312f9 0xb2c1314445888a 0x12b60bd84ac8f13 0x13fa219c4330c1d))))) (q (q (q (q (w 0x57c3cc460f88b6 0x1ec60ad89748f33 0x307a2b3c56719b9 0x135448247bb835e) (w 0x10f621e85428f8f 0x5ca265c4cb19d5 0xb3c68f417388d2 0x139e2ab84e688d3)) (q (w 0x1dfa14ccc0f0531 0xb3c2224543828e 0x1f660a38b208eff 0x221a3fbc0231109) (w 0xb7411d826f0266 0x5840a085f2901f 0x206e008815b02be 0x3dc09c80a70be5))) (q (q (w 0x17ce40d80530022 0x3b607682bd16c5 0x1fde07d87f70275 0x3b42f989ff1841) (w 0x317c40d80530022 0x17ce40d80530022 0x8c69e88cb1509 0x5840a0877d00b2)) (q (w 0x4d45aa477d82be 0x443bec77d1037 0x14c4fe85f300a6 0x4600885f3015a) (w 0x14e2db841d0b51 0x14b20f5c1eb0309 0x2214545452d8e3e 0x2e6c16b82a70052)))) (q (q (q (w 0x4cc04886af02be 0x14b436e45f38022 0x208e3878cd28a5b 0x24ea416c8391065) (w 0xb5c2968beb1682 0x142436985f305ba 0x136436d863b0cea 0x1f143578b9b0dbe)) (q (w 0x1b6400886dd02be 0x30c433a452d8022 0x1364296880f0be7 0x4436f87c50db2) (w 0x1abe10c86748a5b 0x1b6c36c8535171d 0x14b462287b70dbe 0x3d40f1480f8022))) (q (q (w 0x20ce26c86d883c7 0x1ee4421cc330da9 0x14dc29d86d70cea 0x1f1462285690dbe) (w 0x4440788330a5a 0x203e5fc86168a5b 0x212633c82fd0cdd 0x171c42ec5370b7d)) (q (w 0x219610d89f690c3 0x21d62d885470b6d 0x3572440c7810ce9 0x10c220488589b2) (w 0x1f1e26087c6910f 0x1b5c076882d0dbd 0xaaa416c0110db2 0x2d940ec82ad131a))))))) (q (q (q (q (q (q (w 0x3b441c489181ee 0x1b7c296882d1122 0x1b6c3fb80110dba 0x30aa076c0110a5a) (w 0x1b6c36f85350f6e 0x19d40d786d909b2 0x1a0a076c01101da 0x1364100452d8432)) (q (w 0x1b7c41c87d08fef 0x1fca416c6dd0db6 0x2bda448c2bb0572 0x4462148a3857a) (w 0x20cc0768c450f6e 0xafc61240ed8022 0x22d615f82e09153 0x1102461c5f30dbd))) (q (q (w 0x28042f948db870e 0x443e286df1066 0x12b461245f381da 0x1abc16882bb0572) (w 0x4436f86d70a6e 0x1b5438f8abe895b 0x297c3dc8957030e 0x12b446180111066)) (q (w 0x17cc16886d91066 0x3b600887c501da 0x19d20c3c1f10755 0x7c633e85b1085e) (w 0x13546ad44ad835e 0x178404c8aae8be7 0x56c66a85f30c36 0x2e8467581411286)))) (q (q (q (w 0xf9433a439b8736 0x6bc25685f38ce2 0xf9422a86b88ce3 0x1156675893f1286) (w 0x1b0433a88730bed 0x115622a86df0db6 0x1c4c37884e10d49 0x1c4e53985690d5f)) (q (w 0x1a0438187c10de9 0x1edc389839a8e3f 0x24b21cdcceb08be 0x1cb430f471387ca) (w 0x19f43e386788e5b 0x1a023e2c67b0d06 0x2cc42f748c38432 0x1a0c33e86750b62))) (q (q (w 0x7541d548dd835e 0xaec52048f78576 0x19d2482cc110572 0x213a486c1af04ce) (w 0x2d842a9854f083e 0x104221484f8a9e 0x18842e385e70d56 0x33ec30949118d7e)) (q (w 0x309a489cb250b72 0x1a02495cd1b09aa 0x1c2c38186f5033e 0x1b7c1f286be926f) (w 0x1b7c3e386d68d7f 0x4436c86d50dba 0x24fe3958d5c9277 0x125a4a0c16112d5))))) (q (q (q (q (w 0x50c2fb4497812a 0x11741648bc49287 0x254c36049478476 0x252e36a86dd0dbe) (w 0x130443b88cb109d 0x30043e38d1a909f 0x87c11182150d6a 0x14bc2458c268f8f)) (q (w 0x14be04a8d1b1232 0x1f1e0fb87c70f99 0x19ea3e2c1af0f89 0x6bc33f867d16f2) (w 0x25466487630ad2 0x1d8c29648cb855a 0x19e2296c0951992 0x1a0c33f867d11ce))) (q (q (w 0x3152473c569035e 0x141c41349198716 0x1d5420f854f0d8a 0x2d4c36a454f8562) (w 0x5940b385dd0b7a 0x153e28c854f0bf6 0x1c2a3aac5190431 0x1c0c2e2838b0f0e)) (q (w 0x1cf639e86d4929f 0x174433a8aeb0b61 0x254e20d84e692a3 0x30c24afc9910d91) (w 0x6b43a149618a32 0x334a0d6ca870ee2 0x1b6436986d707fe 0x2b40b089410dbe)))) (q (q (q (w 0x184c5de86d687ff 0x1c723a1c5f70cea 0x1d0c36f471d8436 0x16e438789f68e87) (w 0x25ae36b869b0db2 0x31c24b9cc230dad 0x2ebc247497d8446 0x300c34d448f856e)) (q (w 0x2a1433a85b90d82 0x4436f448f891e 0x24d44ea498d8c9e 0x1a824cac3a711fe) (w 0x1cc430b49b389ba 0x1b12398c61b0c3e 0x1a024dcc6790a8e 0x19e2338c1af0ce2))) (q (q (w 0x1b524ddc67d09aa 0x30924dec6d909aa 0x271e3e987f307ca 0x1b6a4e4ccdf0c15) (w 0x16f24e5c6750a82 0xf9436c49d98ebe 0x19ba35cc7030d72 0x1a024f3c6751766)) (q (w 0x151436b45f38be6 0x8bc46049ef8cea 0x2ac142830b07ba 0x19e433d85d108a6) (w 0x290a229ccb70cfe 0x1914324864b0916 0x263407688350c9a 0x268c63748c1812a)))))) (q (q (q (q (q (w 0x250449d881b13e7 0x230422f877d0c7e 0x125e38d84969037 0x17ac460cb7d0b99) (w 0xe2c2d6816702d2 0x191c24584c109d2 0x40c32286490c7e 0x5044c684970c9a)) (q (w 0x30cc2b444978e36 0x2540088c450daa 0x12fc0ec84b49277 0x18e24a0c64909d2) (w 0x25041be83830e4a 0x1914324863f0916 0x206c24b893b0c9a 0x18fa24bc71b08be))) (q (q (w 0x3b441a8649155a 0x25aa392c141131a 0x64c2108b5500b2 0x2634056816104e2) (w 0x145c442801105ba 0x1b6436d86dd0a6a 0x1c9424b898d0022 0x12242c684809037)) (q (w 0x130431c84e90082 0x15942308647035a 0x1206324838b0206 0x108613881930841) (w 0x1084055890102d5 0xb7416b85ad0902 0x1732210c6070c7e 0x59c0b485eb131e)))) (q (q (q (w 0x193431f877d0842 0x263424b87251036 0x108616b8a010282 0x19244c689c51129) (w 0x1d7414d44818c7e 0x14243218afb0b5a 0x1924325899f0bd6 0x18fc24086070c9a)) (q (w 0x263407687b7106a 0x2a545db44818842 0x1f5c1858615191e 0xfcc2e680ab050a) (w 0x145c49f449787c6 0x1b6c36e84d90a6a 0x10844c680110db2 0x2bec2d644e98902))) (q (q (w 0x18fc32486430536 0x17ac3ae872b0c0e 0x14242b0863f133e 0x1cac303898d0c96) (w 0x190c31f84970206 0x108424084e90c9a 0x1206228873e8537 0x143c4ab848b14be)) (q (w 0x192432689470c8a 0x114456344978aca 0x24145e284c1165a 0x1ee413482c90c8e) (w 0x19242ad8565092e 0x263407687690206 0x252a134c29b0476 0xbb41958011188a))))) (q (q (q (q (w 0x262c01384b909a2 0x2f0c39581d9038a 0xa6c210871b128e 0xa6c11d836f04d2) (w 0x1b7431d86da84d3 0x4433a86d909b2 0xa6e4c682691822 0x1b52164c22b05c1)) (q (w 0x1b6426c86dd12c2 0x9a460880110cea 0x1d5c1ff432b931a 0x24410b436f85ba) (w 0x9bc1178312842f 0x116c4ca8217842e 0x19d429d87430bee 0x184c16e8141131a))) (q (q (w 0x3b414d832b06de 0xc4e1348c110022 0xffe2dc89730ce9 0x16e4387803f1651) (w 0xdbc309831302ce 0x1364076814105ba 0x4433a81af0db2 0xcac14d82691822)) (q (w 0x17640a182168627 0x17dc22d827d132a 0x263433a853b0e86 0xa6c189872b0c26) (w 0x304400880ed0656 0x1c3c1ff414384d2 0x21fc34d42178db2 0x1e0409786c10092)))) (q (q (q (w 0x30521b7c1af0da6 0x12434d88e3064a 0xffe0d78131007a 0x29a46098c2f1911) (w 0xe9c46f84110046 0x37c09380e90d82 0x85c016836f07fe 0x19d43698c110122)) (q (w 0xdbe36c86d70982 0x8dc0c289ad1045 0x9c413781931a02 0x1b4c36c86d706de) (w 0x16e40a4847a86df 0xbb45888aca87ff 0xffc4d684d1107a 0x1b4c44e89fb03e6))) (q (q (w 0xffe00885d908b6 0x8dc0c289ad0791 0xffc138826f0326 0x50c1b7845b04fa) (w 0x19d40d786d3131a 0xa6c189872b0c26 0x304400880ed0656 0x7c6a4414384d2)) (q (w 0xa0c142827f002a 0xb443a18217006e 0xb6c1418bd30332 0xc4c39586130286) (w 0x3b4369829b0656 0x3b61348c110022 0xb820a1c1d303b9 0x64e47b81d517a2)))))))) (q (q (q (q (q (q (q (w 0x66613682050545 0x312c0e3852f0fe5 0x9fc16d828305a2 0xaec602421784ea) (w 0x297c0c787e70572 0xd240e842698476 0x9a611d826905a2 0x1bb43738d670dc5)) (q (w 0x6640c98a3f0b76 0xb7c10f82270446 0xb84134845f042a 0x300442787d484fb) (w 0x63c01188911a36 0x74c45d820f124a 0xb5415e82b90576 0x64c29e827d055a))) (q (q (w 0x3b4134845f0286 0x85e13482168327 0x87c1118a3f0331 0x6640a182e08333) (w 0xb1c0c788ba8287 0x64c369814305aa 0x1f2a0a1c0ed042e 0x6541368c71046a)) (q (w 0x227c0e38c4a8327 0x11ac0c982db05a2 0x50e07681430f2a 0x64e0d787c50d01) (w 0x1c2c37e84c10125 0x1d8c0c985688127 0x2540a18ceb042a 0x64c0eb8bd08327)))) (q (q (q (w 0x1c0a0c9c45f01da 0x131c39840938126 0x1f1c3f941999752 0xf3a10bc223043e) (w 0x2441cc809307ca 0x85c11b8b950a0a 0x89c10a80830ec2 0x1d8c22e819301da)) (q (w 0x8d63b18d648127 0x1bc42de8b530bb9 0x8d611382350a32 0x6bc11a894f0df9) (w 0x24c10b8c9302e2 0x64c07682270286 0x1ad40cf8d1a8127 0x7dc11b88cf0f9a))) (q (q (w 0xada0cfc223043e 0x16c40b8814d014e 0x29ea10bc1af0ce2 0xd0425c84d11446) (w 0x89c10b85690f46 0x9b4102826f0122 0x50c0c98761033e 0xf94076821f0126)) (q (w 0x204c35742178106 0x67c1368209042e 0x24c0a181930ec2 0x50c3b0893701da) (w 0x1ad428c87f2842f 0x88c10f8237033e 0x171c697842e833f 0x5c40d789a70e0a))))) (q (q (q (q (w 0xcfc4768a60846b 0x9f61d3880084d3 0xfa413e877b0d99 0x5c411a81af141a) (w 0xeac6a082690d5e 0x9b40488209040a 0x1cac0cf826f0616 0x89c0c98093042e)) (q (w 0x50c07682df043e 0x25440b288dc8127 0x5040d786810cfa 0xe6c0b2845482e3) (w 0x1bd20c9c1710282 0x64c0cfc70309aa 0x15dc3b186af14e6 0x5c622f8ceb02e2))) (q (q (w 0x11341f182af08a5 0x16c44a8838b016e 0x25422f86810cfa 0x5040b882190327) (w 0x254076809305c2 0x1d8a0b8c14319d6 0x3b40498171055e 0x267c2f7417188be)) (q (w 0x6bc69381af0d06 0x82625186fc840b 0xabc3b182051095 0x59c0b081690332) (w 0x50c22f809502e2 0x5c604982e101da 0x75c1a089251ab1 0x7c20ccccc90f46)))) (q (q (q (w 0x1aba102c1410432 0x81210bc7630a9a 0x20c3b088c307ca 0xc5452d4205842e) (w 0x59402d83090746 0x349c10783df07ba 0x233c0f881c907c6 0x664102826b0282)) (q (w 0x5c411b88bb031e 0x3b40a1809305c2 0x16c478837683e3 0x15a211ac37d14c6) (w 0x13f42a7429b842e 0x116402d84bf0fc6 0x1bc461381c9041e 0xa6c28c86f70dc2))) (q (q (w 0x81413581f1035e 0x8dc45d818f0332 0x24c0b8814305c2 0x10dc36641f181da) (w 0x1fcc0e48925185a 0x1bac38587030b8a 0x9ac0cc820503e2 0x50c11b88bb031e)) (q (w 0x24c170814101da 0x15344f3419982e2 0x1d8404180910cf2 0x7c429d856c83e3) (w 0x15a466483e501da 0x20c3b081410ce2 0x24c170819904de 0x19c42b48c870286)))))) (q (q (q (q (q (w 0x24c17081410286 0x24c07682170ec2 0x7c60a18761126e 0x1e8c29d827d0c41) (w 0x9f430542059992 0x81666487a3040a 0x237c3f5834108b9 0x26941f480df0d8a)) (q (w 0x15a46a88519141a 0x81610b8389040a 0x3cc22e834111bd 0x187c1f486cd0fd6) (w 0x2b40b582050d02 0x9bc04881f10616 0x50407681430332 0x2b60b8809305c2))) (q (q (w 0x8dc162810713e1 0x9bc0b480b0820f 0x58445d818f020e 0xb840b880ad02ce) (w 0x2c607681430126 0x14141ec837b1a79 0x2c54014845d16be 0x2c4026820f03ae)) (q (w 0x22ec0c7810704de 0x2b40b3816102d2 0x24c170814102e2 0x1132049c14301da) (w 0xb5404183e5046a 0x50c49b80ed0126 0x33dc0c240ad8ec2 0x22ec058c18f0ede)))) (q (q (q (w 0x2b448982c1057e 0x24c16a82d717fe 0x85c2bb40ad81da 0x2b40c981af19d6) (w 0x3b40a1809305aa 0x2ac6478bb6820f 0x6bc25683e31a4e 0x2b404982d70286)) (q (w 0x83c4928b7482d7 0x14644e94171962a 0x172c2f385dd0327 0xf8c1f9851f0bae) (w 0xb5c395816b089a 0x22ec0c78235042e 0xb54056810702e2 0x17120b5c0ed0126))) (q (q (w 0x1b343858703086e 0xb54083817102d6 0x41e04980ad01da 0xafc05580b104e1) (w 0x41c4898d410582 0xb5c07680ad0e56 0x6c65640ad8126 0x2c6026820f089a)) (q (w 0x3324083c04d17b1 0xb5c1f280b082d7 0x24c16a80ad0106 0x1d840b5871f01da) (w 0x3b404982d50286 0x232c29640b1815a 0xb5405681070286 0x8220ccc0ed0126))))) (q (q (q (q (w 0x1c2c3818681020e 0x2b40a180950332 0x666076809305aa 0x27c469281af0325) (w 0x1fcc4678c270faa 0x83c00d80151926 0xb14026821702e2 0x1cac45d818f0332)) (q (w 0xb5416b81430162 0x2c605680ed0126 0xbd444482190bdd 0x2c3a8807d0722) (w 0x83c42680290036 0xb14026821713ba 0x51c0a582d705aa 0x26c43a8860c8327))) (q (q (w 0xadc30b861b0052 0xb540268193041e 0x22ec0c781930c3e 0x50c3b0816b17fe) (w 0x3b404982d505ae 0xc2a058c0b1015a 0x83c00d80150ab2 0x22ec0c782d7009a)) (q (w 0x1d54467419385aa 0x5464987f3184e 0x13410b820f0036 0x63c0c9816b058a) (w 0xb5c05680b11176 0x50c076809305aa 0x14643e086d88127 0x19d429d86dd0daa)))) (q (q (q (w 0x24e04986df0286 0x2ac3968ceb091d 0x12742098807060e 0x244c26882ed06ae) (w 0x7c01181190972 0x1e340eb8233002e 0x8bc4be81431212 0xb54113821f05be)) (q (w 0x1f2c11b84610496 0x9b4638889b08d6 0x24c07681950f2a 0x33ac10b88e68127) (w 0xb6c13a814301da 0x2442055c0930ec2 0x7cc0d78d4908ee 0x15341398d41124a))) (q (q (w 0x117416281c90f16 0x2ffc1328a7103a2 0xb6c13f82751176 0xa145d082d105ba) (w 0x24c0a180ed0156 0x1cec4ec85dc8157 0x2c3429840ad812a 0x1c8a04ac095015a)) (q (w 0x24aa056c72109aa 0x25402a820f0396 0x15dc3b186af015a 0x50c0768ceb121a) (w 0xa1416d827f04ea 0xd1a04ac0930506 0x24c14282750286 0x1dec3ec84cc815b))))))) (q (q (q (q (q (q (w 0x15a401e8d49141a 0x1e2c107892503e6 0x29c40e8845d0392 0x5c45ff82650f46) (w 0x50c07682171176 0xb7416d827f04ea 0x2ac04982d1050a 0x214204ac0ad012a)) (q (w 0x2ae37a84d5035e 0x5610781e90029 0x50c34080ab0e05 0xe0c22040ab812a) (w 0x1bd426a8ab0815b 0x1b3421c861e8163 0xb6c0b88bff0392 0xa0c13f87f305ba))) (q (q (w 0x2c42f285c502aa 0x1c0c0d7870b0a76 0x1fcc05582c5050a 0x50c07680950d02) (w 0x256049828304fe 0x3b404a82db18e1 0x1cf436c40958126 0x6bc36f853b0dba)) (q (w 0x31c40a180950cea 0x24e076809305b6 0x25603f810f00f5 0x12e41bb81ef1079) (w 0x75c19f805b041e 0x2c6028896c8157 0x7f2087c0f3153d 0x2e34357414382c6)))) (q (q (q (w 0x75c631416b8ec6 0x64e0b18118831f 0x66606b886f01a5 0x1c2a0e8c00b00f1) (w 0x14ec38541f18a72 0xcec3a841f38d02 0x75c5e882ae83fb 0x82619e86a2840b)) (q (w 0x212211ac9b30ddd 0x1a8a132cbe70a76 0x8d611a84db09c2 0x9ae013801f0ea1) (w 0x124136c53b0d55 0x10aa137c92919b2 0x1e8c10c4271926a 0xcec248893884e7))) (q (q (w 0x9fe0e982aa84fb 0x166a141c43f1551 0x23d450a429b86b6 0x4fa157c93513aa) (w 0x102438642c58166 0xc260e9859485bb 0x4ea185c30f07b5 0xbe2187c05d0da2)) (q (w 0xd043a243138dce 0xd1e44e813a8657 0x280a1a4c51d0cc5 0x135c37c435b837e) (w 0x7040ff436f9452 0x19443bb86788383 0xe260df839e83ff 0x27921cdc0410b8d))))) (q (q (q (q (w 0x32ec2b4439f8a3a 0xf2664c865a8757 0x184a1e7c5990c25 0x5266a085d90292) (w 0x27b21ffc0df0879 0x31ec2b44421837e 0x6bc1d54439837e 0x6fc61843ab837e)) (q (w 0x114e0548738887f 0x1bf2224c1bf0891 0xa4421e43498692 0x9ec2864291864e) (w 0x6fc0d789b488ab 0xbb4177842a88b3 0x114e0ab845288ef 0x9c223dc1bf1655))) (q (q (w 0x9c620c845b06ae 0x9ca10cc1bf0431 0x10f436b4273851e 0x1db410c44198d36) (w 0x125e1178622891f 0x30aa256c5270cb1 0x6fc4b244c78a4e 0x28a41b786a2899b)) (q (w 0x9ca274c56909b7 0xd22286c1bf09b6 0xd22287cd0f10ee 0x1ef228fc7db1832) (w 0xa42296c1bf0126 0x143c68783490982 0x143429681bf0126 0x136c14787a3082e)))) (q (q (q (w 0x6fc04983aa8523 0xa3c3d184db0522 0x9c435782728523 0x1db2139c1bf0522) (w 0xa4413882730126 0x149c3324273837e 0x149c2d742918de2 0x14360df844a8757)) (q (w 0x1bfc19381bf1495 0x19aa287c6df04e2 0x143a296c9db1506 0x1b3c14787a3082e) (w 0x143e13986ab0e0a 0x14b2297c3890c41 0x14bc0df86f7035e 0x143c23b89030732))) (q (q (w 0x1b3c14787a3082e 0x9cc355870509ae 0x2a41ff813884e7 0x1b5c34d815b07f6) (w 0x6fc04987f487ff 0x105c1ff83ce8a1f 0x1a6c36b83270776 0xf3e23b842d0d82)) (q (w 0xa3c3d1809319d9 0x10fa1ffc1bf035e 0x114c04983ff0a3e 0x10b423b83bb07f6) (w 0xffe0df841704e6 0x1a6465d8a1b0d91 0x1e8c0d7809307fe 0xa3c26d8273079e)))))) (q (q (q (q (q (w 0xe0c3644273837e 0x1abc24743cf8d32 0x6fc14787a30126 0x1b12139c27304e2) (w 0x286c38243ff895a 0x1e8c0d78093199e 0x9cc36f86ab051e 0x6fc2014273837e)) (q (w 0x343c53687f48807 0x12b60df8d3c891f 0x11e2095c1bf0255 0xe0c30d4479837e) (w 0x151c1c4451f8c1a 0x14b6293865a8713 0x2f02297ccbb1435 0x1b8a2a7c23d0f1e))) (q (q (w 0x261a2acc69f13ca 0x25fa11dc9710476 0x1fd44f2456d837e 0x6fc1e445778dae) (w 0x4b60df812c8793 0x10022c6c76d1855 0x14b436a4401837e 0x6fc26d8cec8a5b)) (q (w 0x123e2478c2a8b33 0x129a2cdc3830df1 0x136c35586a3194a 0xdac193859a894f) (w 0xbec1b6c1bf06da 0x194460b839e8b37 0x19bc33d86811822 0x16040b7439f837e)))) (q (q (q (w 0x12a40e181df0b3a 0xc9c2608877094a 0x19bc33d86830cfa 0x11cc26d84f1082e) (w 0xaf4258416f83ee 0xe7a0b7c16f0963 0x6fc33a8c110022 0x8ac3b2836c873f)) (q (w 0xf6c14582fb0c2a 0x13ec08184db16ee 0x1d942cd436d837e 0x1854060822b07c2) (w 0xfec0b2828b0232 0x129c2bb836d0776 0xa9426d845109fa 0x40c15e82a7037a))) (q (q (w 0x123a1b6c1bf09f6 0x32f430a43fb8282 0xa9c00d8d490516 0xaf407882a50472) (w 0x105c1b6859907f6 0x3c4153801b09b6 0xaf4500829709f6 0x2bd428e855886db)) (q (w 0x13ec1b681850fe6 0xa9c0e68a01052e 0xaf407882a50472 0x216c23b816f073e) (w 0x14ba0b7c42d04e6 0x12c431e801116b6 0x1a6433986c90d82 0x216c216827302de))))) (q (q (q (q (w 0x37c0964011837e 0x19ec266868282df 0x18521b6c4170cde 0x29ac2b4439f8516) (w 0xa5c258823b0eda 0x216c216827306da 0x24d44ea839909b6 0x8ee0df801108ba)) (q (w 0x1b142458a110d81 0x1b3c36386c90d9a 0x46008823b0d32 0x24a11dc1bf09d1) (w 0x114c2e8436d837e 0x19f412085b1089e 0x7844e943fb8cea 0x135c34183fb0c16))) (q (q (w 0x9c46a880930cfa 0x19bc008842d082e 0x24e0df82730d02 0x7861ab834d0fe1) (w 0xeee1da83bb1205 0x24821fdc1bf12cd 0xeec2158357069a 0x4413884770126)) (q (w 0x113e0a68cf48127 0x10ac0f088f90c79 0x1b141dd848b08a2 0x9c435786c9055e) (w 0x443668cbb08ee 0x196413986730d86 0x1e944c541e18126 0x9cc0f0842d0ce6)))) (q (q (q (w 0x462008c0930022 0x2a43f14093817e 0x9c660686c083c3 0x1c1a139c8d50d51) (w 0x19a2157c51d0a46 0x10b615786670a2e 0x10140df83610895 0x6fc0974361837e)) (q (w 0xf360df83cc825f 0x4c2202c1bf0899 0x6fc3af4131837e 0x111e0df84468897) (w 0xf4a1e8c1bf07a1 0x6fc1b443d3837e 0xdae0df836a86d3 0x10ba1b3c1bf06cd))) (q (q (w 0x6fc512442f837e 0x114e0df895a889b 0xa247c1bf1381 0x6fc50e4003837e) (w 0x12c60df8a66894f 0x40a274c1bf0f35 0x6fc2a84103837e 0x15460df8c108a5f)) (q (w 0x2152251c1bf0945 0x6fc4c04559837e 0x15de0df8bcc8ad3 0x26722c0c1bf12d1) (w 0x6fc2d04599837e 0xfc60df83f08b37 0x1cca076c1bf01d9 0x6fc56a45a1837e))))))))) (q (q (q (q (q (q (q (q (w 0x307414d8608837f 0x107e20f84208537 0x107a2d6c1890f11 0xc941b4441f864e) (w 0x181e01f812e8b77 0x152a311c4b10c01 0xc9c1b446398152 0x18f601e812e8c77)) (q (w 0xabe157836d0ccd 0x1012322c37d0a19 0xdf4223464787c6 0x19c626c8c2a8c93) (w 0x30aa35ac2af1855 0xa5c67546d389ca 0x139405385670d6a 0x55432586a70bc6))) (q (q (w 0x2a6c2e1805700b2 0x192a053c1410482 0x83c376cc2b09b2 0x6bc3384707855e) (w 0x89c376471f855e 0x19fc0d787010e0e 0x1b2c07b80251a12 0x170c025862d0276)) (q (w 0xabc053860102a6 0x24f42e140a78282 0x26b411588c88ddb 0x2f405f808900ee) (w 0x192c38f87008e4b 0x9433f8d0b0dda 0x1bb600f80f101e6 0x1a9a38fc2891191)))) (q (q (q (w 0xa2c38f472b9436 0x1bb637686008e3f 0x3202396c02d0c01 0xb0415f88c90456) (w 0x180439687250232 0x46c38a80dc8e4b 0x192c61f843e8e5b 0x1c24157804d009e)) (q (w 0x1cc638f869d0cfe 0x8ac46480891569 0x26b2033c73100ce 0x19c01b82c10126) (w 0x170c30086ed0e4a 0x52c0a681470bc6 0x19e0a080a70c3a 0x1a9c26b8ceb1855))) (q (q (w 0xa9417c8701071e 0x32c040823f06a2 0x4643d682850786 0xdc16089ad023e) (w 0xabc374817f0452 0x1c041c6872a8127 0x6bc18b8ceb05f2 0x2433f80db0102)) (q (w 0x224464822b073e 0x1c7c15786e90116 0x246aa40a78126 0x1c7c05380d30232) (w 0xb2446440a78126 0x1c7c04481110593 0x1bc45a88c8871f 0x29c1c780d30012))))) (q (q (q (q (w 0x170c30080930e3e 0x4e430e814d028e 0x34a049c0670282 0x43408482e100de) (w 0x1a9c3ba8a1a814f 0x2a941bb80ed10d2 0x89c034807314d2 0x232415f82e10246)) (q (w 0x34c06b80090016 0x1c7c38082af0dd2 0x42c04482c881db 0x29e38f80a701da) (w 0x202076c0cb0489 0x1bea084c0d50e2a 0x136426981030396 0xabc0358c2b0e0e))) (q (q (w 0xf4098406b8452 0x1aec052806b00fa 0x34453483dd10d2 0x48c4f181090016) (w 0xa14380866701da 0xdc16089ad0f5a 0x37c37480a70452 0x5340a385c30c02)) (q (w 0x1ae04980670282 0x24c03584c90c39 0x170a035c0670282 0x52c0aa861d18c2) (w 0x504033806b0bc6 0x1ae038812280cf 0x1c60d788670cfd 0x30aa033c0670db5)))) (q (q (q (w 0x3dc573409389ae 0x1bec2698c2a814f 0x91607486ca81db 0x19fc157843f0e11) (w 0x46c0668080850b 0xa0614088c8819b 0x232164c17b0939 0x47c1df824b0192)) (q (w 0xa9c152801b0242 0x57431c408d81e2 0x4860af81388193 0x4e618b83111271) (w 0x1c72188c3e30891 0xe3e0928c4509b2 0x104a1dfc64506e5 0x141c3a744c981f6))) (q (q (w 0x22fc0f381848ddb 0x1d41cb41e783a6 0x14fe29f8c2a8e0f 0x2032127c24f14e9) (w 0xa45b3471d8462 0x7fe14c81fe8e4b 0xa660818c0f1855 0x1cae0d785411855)) (q (w 0x1bda11ac2351855 0x116c357473199f2 0x72c5c8473389b6 0x1cee3b58c2a8e73) (w 0x15b239ec4170891 0x198a2b6c32709ba 0xa9a39fc6b70a52 0xe2c2864743857a)))))) (q (q (q (q (q (w 0xaec10f89aa8e9f 0xcbc59141c7838e 0xcbe3a6837706f2 0x30aa26ec4dd1855) (w 0x102c1d4475589be 0x14dc3aa43a9876a 0x6bc43386508817 0x1d761d3823e8eaf)) (q (w 0x10823afc47b0cb5 0x13846154421883a 0xacc15a817689c3 0xace3b18c2a82ef) (w 0x295215ac51b1855 0x146e333861d00ce 0x1d8636480e90cf9 0x29e05381d912f5))) (q (q (w 0x2a7a3b4c5230431 0xf942244775866a 0x1df63a386ba8ef7 0x1df23c4c091007a) (w 0x1df63748091014a 0x1e5619f81d70979 0x2023cdc2cd056d 0x18a23d2c07f002e)) (q (w 0x58c5c146298676 0x83c0d387528f6f 0x10743a747b983aa 0x126624c83228f83) (w 0x34c06b831f11d5 0x1f160ec8976863f 0x202035c07500d5 0x165c355407582d2)))) (q (q (q (w 0x21f420a45978dbe 0x21a461547c78826 0x1f5e38d8c2a8f9b 0x185c36a814b0bb9) (w 0x179c29a85e28fb3 0x20064478c2a8fd7 0x2042403c34b1775 0xf1436c481180b2)) (q (w 0x206e19c84b8878b 0x184a1c8c8070721 0x1ffc36c48079712 0x75425a47ff94c6) (w 0x332411a48238dc6 0x20d628c87ae846b 0x1bda138c2710d35 0x30aa424c6790a76))) (q (q (w 0x1e6c098484b8d5e 0x19dc462484f824a 0xd443e34851835e 0x23bc42884c901f6) (w 0x249a264c05d0f62 0x238c04186750be6 0x4f404880250b2a 0x17412d85610f3a)) (q (w 0x21460d7890f05f6 0x56c438850d0ce9 0xdf40d788510282 0x132615b84c911de) (w 0x1740e9848d0165 0xadc12d886702be 0x132415b890f0fde 0xb7c013879c891b))))) (q (q (q (q (w 0xadc246805d11e2 0x4d40998426891b 0x298c6908404826b 0x57c34d81610282) (w 0xadc246825b18a2 0x5042b388c0884f 0x219c31f815b0bd6 0x193c12d81af0c6a)) (q (w 0x109c165864d0596 0xadc1b6879f056e 0xe761ce8406884f 0x101e0b0822711d1) (w 0x1236012880904d5 0x29aa264c8390891 0x109c092863586da 0xde2326cc2b084f))) (q (q (w 0x2b123f7c37b0696 0xa40df485182c2 0x21be1f2840490ab 0x21b406d48718106) (w 0x7ae23781ea90db 0xb82376c6ed0a01 0x1b5a43ec22b0516 0x2e7429b85fd028e)) (q (w 0xa945b280f519a2 0x21fe664885b0282 0x54c668862d0b7d 0x5042fe86d7028e) (w 0x18b42e3488590b6 0x181436f8b9d02a6 0x21fc15e88850a6e 0x21fe42d8cc90282)))) (q (q (q (w 0x21f21b7c35f06dd 0x85c38d487d82d2 0x22164c98426842f 0x109a43cc51710f1) (w 0x4942cd488f93ee 0xeee17783ba8b37 0x14fa0e0c1af0381 0x9c392453f8a42)) (q (w 0x16b629385ac8e4b 0x1232270c52509c1 0xb34222448d803e 0x79e07b81e6859b) (w 0x21e200ac1790029 0x15c0f345258a6a 0x56110801483cf 0x216c43cc0fd1991))) (q (q (w 0x22565a186629123 0x227e15284630821 0x216c664853d0a06 0xf1c35f87b2916b) (w 0x224438588b50732 0x2c9a3d9c36d112a 0x13cc35148b59a72 0x8401487670092)) (q (w 0x332443f855b0556 0xdb444a889110b6 0x1d9e3d985370dc6 0x40c664889104fd) (w 0x227a13fc55b0ece 0x216c1d3850301fa 0x20c2adccc90a7a 0x118c281427f84fe))))))) (q (q (q (q (q (q (w 0x1bf429b870a8ecf 0xaac43f88548f67 0x216c13f8cd101f6 0x20c3d983e51992) (w 0x19b213fcc350ab6 0x19a22adc68f0a8a 0x2c9c32d48558b0e 0x2aac1bb487f8cca)) (q (w 0x3942fb48918e2e 0x230629d8c2a913f 0x180c2e289590d99 0xe6e1cd86209187) (w 0x1b02462c04311b5 0x116636f867508b2 0x232e36f853b0ce9 0x235600f80230921))) (q (q (w 0xf9c69c841b0bad 0x236e1e384050a1a 0x237668c89430bb1 0x38e2ab80e306c1) (w 0x19aa473cbd1041d 0x25c32c48e98a72 0x6409148eb8bae 0x4a07fc0ff11df)) (q (w 0x36606c80d702d2 0x16f2478c1cb1575 0x131c30443ab8756 0x1b3a263ca6b0c2e) (w 0x1aac3828597174a 0x23d604b877e8b2f 0x1aa436e8b270e05 0xef61de851491ef)))) (q (q (q (w 0x19e247cc36d1341 0x185a293c6510a4e 0x1e8c61549058eee 0x188429c84c6921b) (w 0x11d430944c78c22 0x24461c1836a88eb 0x214a490c41b0d55 0x23a6398818911d2)) (q (w 0x249630885390c41 0x1a6207fc0ff0239 0xd0c20a49219242 0x7ac25e43438826) (w 0xcf408741eb8966 0x1ec0b1894c821f 0x135437b492780fa 0x1504333492b8e0a))) (q (q (w 0x52c23449378ca2 0x24f6576866a9277 0x24fe2f3853b0ba1 0x19ba4a0c34114b1) (w 0x14ec2e3426d84da 0x14ec30249438b62 0x116c44949478bde 0x10141c08c5c9297)) (q (w 0x8944f843818892 0x131443e42218442 0x184c15e8d18844b 0xade15b8c2a929f) (w 0xb4150824b0231 0x2e0411080f103a6 0x184a110c94f0282 0x88611082a19a32))))) (q (q (q (q (w 0x253e170828913d5 0x253c15c82bb13e1 0x5041108227044a 0x89666882b68443) (w 0xb8215bc4d50dc1 0x134c33d46e18512 0x94406a494f8cfa 0x343d2425181b6)) (q (w 0x322c32c400d8456 0x9ec1b685ec8f4b 0x255e46f801092a3 0x17024a8c9510b91) (w 0x5042dc842514da 0x137629b84dc92b3 0x219c26e851d0b89 0x13761b685af12b2))) (q (q (w 0x107e26e841f0b61 0x137629e823904fd 0x13ba0d1c52b0345 0xfd41ee430d861a) (w 0x4e417c44ef8746 0x116c44e452b951a 0x624271847c92b3 0x256e15c8ca088fb)) (q (w 0xc824b0c2b9161d 0xcfc58543218372 0x31ca4b3c30512cb 0xbe24b4c5090462) (w 0xf324b5cb09063a 0x7dc3eb43cd87ca 0x25c6095861c92db 0xec0fa8357023d)))) (q (q (q (w 0x175c29c85e68077 0x25ce19f8ad883eb 0x30aa184c05b0611 0x2f9401549779062) (w 0x13c47283330062 0x25f66a18c2a8063 0x1e4a4bfc2fb0869 0x7123c9c5390a6e)) (q (w 0x18042fa81d915d2 0x181429a8539128e 0x260630285370bfa 0x16a24c3c3410be9) (w 0x261c2fe45a988f6 0x3dc57981e6930f 0x261c4c0498b83a6 0x24a4c3c5390a6e))) (q (q (w 0x17aa4c6c36d18f6 0x18d416585ef1316 0xdb42f685f9035e 0x262c4c3898c9317) (w 0x1e4c4c049878c0a 0x10e23c9c9870c0a 0x261c213843986da 0x25f24c0c4d30f26)) (q (w 0x14ac17c8601156e 0x12fc1ab84d9148e 0x12e40818417076a 0x8402d88d70826) (w 0x109c30185f9003e 0x17f43c989870be2 0x10e225fc6051302 0x7bc299810309b2)))))) (q (q (q (q (q (w 0x13cc01284b904d2 0x17c421385f9097e 0x26042fe8793130e 0x8cc23f879483df) (w 0x13542f585fd0bf6 0x261c2f884d909a6 0x180c2c085fa8467 0xdec1198793084e)) (q (w 0x25f221cc9870be2 0xdec119843911c6 0xdb463d89d28467 0x16408184d90bd2) (w 0x261c2f8842700b6 0x8cc30281ef0bea 0x261c21385f10f26 0x134c3c9864c83df))) (q (q (w 0x17c40f7833f0bfa 0xdb463d41ef930e 0x66a0f7c5ff03de 0x12d2119c1ab06da) (w 0x118c1534187830e 0xe9c2088591104e 0x12d650587668873 0x105c05484ad0fe9)) (q (w 0x4ec0a0833d0822 0xe9c07c84150046 0x20c29182af08e2 0x1642238c25b0a52) (w 0xaba256c7a707b2 0x96c3b6852312b2 0x116c449813e897f 0x160410284ac8b03)))) (q (q (q (w 0xabc3b6845b097e 0x96c29480830a46 0x116c07b89f2895b 0x96c3b68523055e) (w 0xc9c21044ad895a 0x32ec28e84ad0dfa 0x12fe3fa825b08e2 0x3dc34080eb18f6)) (q (w 0x20c3a386a9027e 0x1474375876d0a52 0x15dc3fa458184b6 0x11c465d860302b2) (w 0xd7c28e81410152 0x12fc12d85290106 0x1474340858104b6 0x1e845d88b9682b3))) (q (q (w 0x2bc225fca87081a 0x17ae56d81e703a6 0xdf41c3807b0b89 0xb5c153801b06ce) (w 0x21c24e81b300f7 0x1bf419380a90aba 0xbec2388cbb095a 0x4cc2f587a70606)) (q (w 0x12fc35481590dd6 0x14a4041876d0b02 0xb5e28e870304b6 0x120c0d381ab00f5) (w 0x157438182d714de 0x32ec25686fd064e 0x17ac3d382fb08e2 0x1aa40ac86eb0266))))) (q (q (q (q (w 0x20c3b68581097e 0x1ee28e825b0a52 0x1bf4381829d199d 0x1a0412d8c7b1976) (w 0x2a6c09d80f70a3a 0x1ee256847100f6 0x4ce12d84371975 0x333c09981610b89)) (q (w 0x11c412d81410fea 0x333a099c51d0e06 0x1aa4193825b094a 0x4cc09d802711c6) (w 0x20c03d84510e06 0x11c465d876d0a52 0x147425686fd04b6 0x17141c3863a80f7))) (q (q (w 0x48605481208267 0x1c0c099804b00f5 0x1ec01e80590d52 0x11c465d84ad0dfa) (w 0x96c28e855d0c3e 0x4ce3f782f880f7 0x240a0accc5b06f1 0x96c3b6429d8616)) (q (w 0xc2e092807a85af 0x4ca1b3c45b0409 0xa7c1d183051332 0xe1e3cf86348267) (w 0x10de43389070ead 0x2cfa238cc170aa1 0x5845ae883908f6 0xff421b814102b6)))) (q (q (q (w 0x120e1b684270c6a 0x120a256c151159d 0x54c224458186ce 0x24b404880b10b62) (w 0x106c25685d10906 0x19fc2f98635035e 0xa9a058c3c7035e 0x205c5f182c7026a)) (q (w 0x1604058886703aa 0x2c6241836d0c6a 0x219c0af84ad0bb9 0x18d40d780b10cf2) (w 0x15da058c41b06da 0x219c0a0816102be 0x18d41b6842706be 0x57c42b85d0826b))) (q (q (w 0x99a1e3c36d0ca2 0x1a043288b2f04f6 0x2c7c3cc4267835e 0x14241e38267095b) (w 0x19fc31a836d0d02 0x19e41b38483035e 0x6bc0588083026a 0x56c5fe40b18906)) (q (w 0x6bc05881350bde 0x1652058c4830c6a 0xdb458f813583ae 0x99e05884730906) (w 0x117a1b3c227020d 0x229c3e588e712c2 0x2f8c02b857783aa 0x18d4058847304ce)))))))) (q (q (q (q (q (q (q (w 0xb4c3e240b18906 0x18d44338057114e 0x6bc058867506da 0x284433a40b18906) (w 0x6bc058867b084e 0xb840b983c684cf 0x12a453e82ad03be 0x19d42458495094a)) (q (w 0x18d42b2853904ce 0x13043408427064e 0x5ce0d780b10cf6 0x854113888f0b61) (w 0x2c433d848302e6 0x5ce0d7867d035e 0x19fc33d89cd0dd9 0xe54146824716d2))) (q (q (w 0x174413a84270cfa 0x18d43c880830ca2 0x120c05881af0d02 0x5ce0b9836d0f5a) (w 0x1ffc05888e10dad 0x219c213835f02c2 0x77e31a836d02e6 0x1b5c133c3f30df9)) (q (w 0x26c00380b885a7 0x21408281770ad6 0x87421e84010aa6 0x196c315868b03be) (w 0x130453685b90bee 0x14e423282d3064e 0x5840a080b1084e 0x5cc433815b1072)))) (q (q (q (w 0x1e1fe863506da 0x5843ff85651215 0x5cc433842706be 0x16fa05cc63506da) (w 0x8762fe86d707da 0x58405880b98172 0x5cc433815b1072 0xb4e1fe863506da)) (q (w 0x1c53688970cb5 0x20e40a0842705a6 0xdb40b9886702b6 0x1762003c3fd0c6a) (w 0x20e40af81410a1a 0x5843ff83fd02b6 0x5cc433842706be 0x2ea169c63506da))) (q (q (w 0x4140bb856b0136 0x10042a981a5010a 0x18ac34581df087a 0x29b42dc85f70cb6) (w 0x109c29c83270982 0x56c41c81610282 0x18d41b6817310ce 0x1194169800707fa)) (q (w 0x56c41c80b1043a 0x5cc433816107fa 0x2c405c863506da 0x219c0ad883902c2) (w 0xff431a836d02e6 0x109c20f85be800f 0x5cc43381610162 0x109c23d863506da))))) (q (q (q (q (w 0x219c0ad88390282 0xff431a836d02e6 0x5840a084270b52 0x5cc433815b1072) (w 0x1b641fe863506da 0xebc36e4007800e 0x125a042c65b0bb2 0x24c380409b84f6)) (q (w 0xb2c40a864a8163 0x6bc33f836d0cce 0x170c3e086ca8173 0x58407d86db0c02) (w 0x1c43cd814102b6 0x6bc33f836d0cce 0x1ad4038c7010172 0x2e6325870109b2))) (q (q (w 0x136461581d90a79 0x1c415789890e02 0x21a205dc36d0c96 0x2e605d80b901fa) (w 0x1c0438484d9087d 0x192c15780b90cfe 0x2ee0b180cc8173 0x5bc066c5bb0829)) (q (w 0x2e40ab8bfc820b 0x3dc37485ea82af 0xdb44c441638172 0x5de05c816f83a6) (w 0x107458580e30d4d 0x1d4c3008c2b128a 0x7c07888690d96 0x5dc449802701fa)))) (q (q (q (w 0x19c05c8071055e 0x1c02071c1630c3a 0x30ac0bbc6fb09a6 0x69629e8071055e) (w 0x38e14286db01c6 0x16520efc6a709ae 0x15c0eb81df1546 0x77e05c80af0166)) (q (w 0x87637984d50e01 0x37c0728bc90d95 0x4b430e40e58dd2 0x77e0ef813c850b) (w 0x1c401e805d0509 0xabc05842858172 0x2c629d86a700e2 0x105c20d8a530d95))) (q (q (w 0x1c43be812a85a7 0xb4c2864395850a 0xe2c47086fb0c46 0x2e410a88a10e02) (w 0x1c7c4a642d38db6 0x83c1bc81e9036a 0x15403e807f05c2 0xdf41c585c302ce)) (q (w 0xac4300850d0172 0xb4c36d8575055a 0x2f2407641678162 0xa1403882af0dd2) (w 0x106c30086cb01e6 0x1b6c29d8167084a 0x2c638487010162 0x2322076c2870501)))))) (q (q (q (q (q (w 0x7545718b170492 0x3b444d41678172 0x26405285e30cce 0x19fa04cc0b90122) (w 0x72c40440ed8162 0x29404c803d0cce 0x2e40388971025a 0xa41bd4099824a)) (q (w 0x72e11188c8836b 0x7a648789450979 0xc9419d84210d95 0x2e402e821303d2) (w 0xa1626b87008503 0x38c14082878d4e 0x1c02140c0e302ee 0x1741b6815b03be))) (q (q (w 0x18040ab81a50172 0x19c05881bd0502 0x38a058c0e3050e 0x56c3004157850a) (w 0x4ec0ab86a701ca 0x2c406f81a500ae 0x2c605c81630cfe 0x3a43658bc9050d)) (q (w 0x146c01e88a70cfe 0x19c05c86e90b0e 0x694058861d01c6 0x41c2e140e58cce) (w 0x187403380710ad2 0x2e44b386a70162 0x6f40764157834a 0xf4094820f114e)))) (q (q (q (w 0x2c430e80670172 0x1b2c5348a5281db 0x1ba407080e90c02 0x7544bd8ae282c7) (w 0x3b409681630cfe 0x55c04883df0606 0x187403380b900e2 0x39435d81a50162)) (q (w 0x2c6c0e3816681db 0x1b2a0abc1a50172 0x38407486010eea 0x1cbc1fb81570cfe) (w 0x1ba409684570bc6 0x2c430e806700e2 0x39435d8667034a 0xd9420240e581da))) (q (q (w 0xe520abc0e300ce 0x19c3748bc9048a 0x58c0ab86a682c7 0x39401e88a70cfe) (w 0x187405c80ed07c6 0x31c433381a50162 0x2fb4071821d0172 0x2643c440e58172)) (q (w 0x1c4374812d12e2 0x1a9c058861d00ce 0x1c0426a86f309ae 0xcec358406781c6) (w 0x2c1c33f80e90d96 0x2c430e80b903da 0x1c603380df01ca 0x2c1c15582490395))))) (q (q (q (q (w 0x37c07280b903aa 0x12e204cc07100ce 0x104c103842909a2 0x1804365833b1792) (w 0x26433f80e101d2 0x187405c86e900e2 0x19c06f80e50162 0x38c0bb80e3050e)) (q (w 0x135c39540678db6 0x1c0fa8c2a80e3 0x5d204cc5d70bce 0xed428140b18a2e) (w 0x1d042ef40b98782 0x3962918c2a81c7 0x19a076c93f1855 0x2cbc61541579666))) (q (q (w 0xe9c0578abc82c7 0x174a0b3c36d0bb6 0x2dda09cc1391436 0x17441188177948a) (w 0x176c534813900ce 0x17642e785e50a3a 0xa941178176834b 0x177c09c81a501ea)) (q (w 0x19c3f5850910b2 0x179c1208b2f02ce 0x179428e85e10bb2 0x29a420b836d0b9e) (w 0x58a09cc4290bb6 0xdb42e7851d0282 0xcec47141678fd6 0x177c2ee85d300aa)))) (q (q (q (w 0x134c26a84d70b9a 0x2e14076417789b2 0x147409c8167074e 0xdb459785cf0bca) (w 0x3b60a085e102ee 0x14742f081771855 0x3b415e893f0bca 0x5041b68b2f0b9e)) (q (w 0x19c3f580e481db 0x174c2e688df09ca 0x3bc02c87e10046 0x173c07681490f62) (w 0x3b60a0836d165e 0x346409cc62d1841 0x3b62ec814101da 0x89c2e68b7b0bc1))) (q (q (w 0x1e403b837d042a 0x38a043c489010e 0xc0c588837d0722 0x22c42e9848505f6) (w 0x8c42918b2f11c6 0x38e1b685cf00ce 0x30aa0b3c43d0bbd 0x2cbc071845f02d6)) (q (w 0x4f404880250b4e 0x148c04380f70ba2 0x641b685cf00ce 0x58a043c04b0276) (w 0x1732071c36d1a22 0x177407184e30b2a 0x38e09d802506da 0x238c57481670ba5))))))) (q (q (w 0x175c20e808701c6 0x9406f85a70bb2 0x12c09d80f71a1a 0x17640a085c91a32) (w 0x10cc033408781da 0x175c59785a081c7 0x5042f2851d01da 0x1aa20b1c36d0b9e)) (q (w 0x19520b3c5c50082 0x1b720b5c5af0ebe 0x5de30f85c5029a 0x1b542dc88870d35) (w 0xd2c7ff0c7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950939722170374),(1,8295777898883607280199393268129810),(3,8389353535),(6,7822356348136871690385),(8,1094496220117393614),(10,6457139636505010118798),(24,114363102503057),(29,507612242114560930430376452250),(41,8043483056850581823504),(51,1982578),(53,66498631664601462463430801),(56,531487985532264507),(58,7674638252319962136712),(61,7986405406),(65,1753174),(66,6715299442756034215974),(67,7932802596809591758872),(70,990911227651121309),(71,534854176828936409132123234440),(73,549504033309188158),(74,62871116281940435107168392),(76,981868289570226200),(77,6604479378817808588825),(83,8929282580404407361690),(85,15772278959),(86,4169428084752130891790),(88,4612231017211802509374),(92,133605495578802),(93,4462667441651053929332178511077516),(100,118208171548817),(102,66196436950026726450782222),(108,65289373785574159936569492),(113,37783138157505163148353567),(114,549502383840280631),(118,986406526094942232),(127,544759510679549847462653173908),(129,11677450286),(130,4442367671264627556832459066957838),(131,129204428857489),(132,37887480728195765903539943364824760456),(135,1026941125456887965),(144,118208171557017),(149,279240771163602966),(150,279240771163602958),(151,279240771163570190),(152,279240221072211982),(153,601708682528739386011101020262),(154,1058472368484507790),(156,66194592298162647231897633),(161,6936682921528952782993),(164,86871620321313),(171,1058472919313989746),(172,62871780463769990797197343),(177,7932784559315566731288),(179,927820696128839695),(181,7600878292671528353824),(183,133053457752218),(184,1094495120404119727),(185,102262970736703),(186,563014832191529022),(187,86871083253793),(195,129207784415402),(197,10847144907794660253702),(198,102816284008621),(199,129207784661167),(201,56825306493165181198278796),(204,55616786528941771532173456),(207,15436021871),(209,13282191719156867989543),(210,8486430111096808144983),(214,1089998118585032911),(215,516155),(218,113812742430862),(223,8080583716078418067488),(224,3947959048583220944910),(225,194621209362531),(226,129208053096635),(227,12550791341),(232,62871558931738411075223692),(238,102816082641057),(240,8486470663288825045145),(241,120409074057373),(243,1026923531458699423),(244,599234011043888282374350626975),(245,1058470170803470504),(247,1277980),(248,8255373403),(249,12483256440),(250,119856968982552),(252,995364245313847356),(254,8671005662968670707854),(255,70730646787499302584705038),(258,15772434607),(260,1053962722951905358),(267,15436480623),(268,67078129041467),(272,6899870500373311791134),(274,1053929182143037470),(281,15436406921),(282,8634112167672546246718),(285,1053955570690605118),(288,10671595665),(294,8966135553749580988598),(295,8929070911222122463402),(296,7969808679346279465096),(298,14832607381),(299,16443408573),(306,8486430117692468551751),(307,1053900593431257113),(308,1058459723429658766),(309,126458200187035),(310,113262180917326),(311,7600896314768699547663),(312,8634058124472454217790),(313,133054732345422),(315,1094498968896454834),(316,6161892629037869097010),(318,71032804604059206840533146),(319,15704932475),(321,127008761389254),(328,126456051982448),(331,12550660253),(332,8634112150076065235006),(333,963870386419859479),(334,8486475169637500330190),(335,1040450275608510671),(336,711654513232322590),(345,1053968764830138430),(346,549505682375368766),(347,126459206049903),(354,7896026206101379940494),(355,125357010673832),(356,15638003893),(358,2914833287466285522966),(363,15436013623),(364,8707854096425366560916),(366,601708682971479263127449272524),(373,14499591248083033849922),(383,12550774941),(388,1035941726299537583),(389,10671284279),(390,4169459605551006162992),(391,8486434619096562925727),(392,119303521927200),(393,116561924391024),(398,1094503917571219657),(399,564567458592767445992035500180),(400,15637545097),(404,1035927976296177703),(405,1094503916833038551),(406,1486246157188956235),(407,69823878784447326914224270),(417,1089991520709853338),(419,1058470167984726170),(420,128655075237994),(426,119310770569368),(429,549505682375163959),(432,302090920856209824533436432410),(435,15772016785),(436,495439944778072078),(437,495439944778039310),(438,183),(439,15704383567),(440,113812742340767),(448,1010196854678518973768973959200),(451,12214329398),(452,414381199000559647),(455,508932599234945041),(457,14027440272),(461,711647914283884559),(462,7489927596308643373082),(463,842269898684211353),(468,121510397894811),(469,1035927979517992976),(471,4464503913093844484121),(475,562982392370028573),(477,1035949424760234190),(478,16443449524),(479,7637861882498644672544),(482,117657945636953),(484,819722209773486142),(486,4464643543925894299718),(487,981897974974726225),(488,531473140380385302),(489,531472590289027094),(500,3579078210303484485654),(503,544988886527975456),(504,4178562661588183828366884579508286),(509,8486430082507760713775),(511,1035947773277429850),(513,549489738181656602),(514,53332220182560),(515,113811198828689),(516,8523422700980582056135),(517,563014831788507183),(518,8523413693780991590574),(519,990912328639266973),(524,8634004020802041372698),(531,639039),(534,16241836151),(535,508960090112655377),(538,436896997308817433),(539,100067236380735),(540,73450582456316567190061210),(541,98967925956720),(543,68727396483131),(544,463918595744325646),(545,3210012709596625575950),(546,2914864812663677116438),(547,53332488683600),(548,53332488683552),(549,508960090112598033),(550,563016481593212990),(551,8043429002110180794399),(553,265729972281516054),(554,571996609764109536384212213782),(556,981886981267898464),(558,15705358563),(559,16242229475),(560,16242262243),(561,16443482301),(564,3210089279036695240729),(568,102266796621887),(570,927828391099752463),(571,14832845001),(572,64878568759355),(574,4353895526037841174575),(576,8375573975480476172391),(579,125357010518173),(582,963884131993116827),(583,549499633517707319),(584,8412701700842472407194),(585,517946946456313882),(588,69823436013043914066174088),(589,15638249672),(590,15638003880),(593,563014832191529019),(594,563012083009732682),(595,544998784213147710),(597,36876296263881447094837295),(598,64986625812833088214081599),(600,563003285104230429),(602,8966113030801896980662),(603,119309226336310),(605,810742502201974899),(607,8523413693780991590542),(610,103916399476766),(611,8486484158691322740766),(612,981870487184015392),(613,16242098299),(614,4612167954171159003215),(615,15906717868),(616,15906472108),(621,15705161839),(622,128655411290235),(624,549495785227149374),(627,309521584070648515997811310680),(628,63229301415995),(629,562999985160208413),(631,1094492921246458006),(633,8412701699742960402574),(634,1040450275608486038),(635,36876591452328370083913778),(637,100067236364351),(645,128658095792295),(646,53332488618016),(647,974944),(649,16443654356),(650,16443408564),(655,927828391167139870),(658,563016481592983602),(659,1035930181091385402),(661,8670996655769617293516),(662,126456051982432),(663,64878568890427),(665,113811266068650),(670,16242262139),(671,517974436394754110),(673,3579078211952684802070),(676,2535593388461463621562058521575471),(677,10738720918),(678,129206509240495),(679,534846318737317434148089176200),(680,12483674158),(684,73448811145479500027363354),(685,128655343706179),(687,126458401571015),(689,436899747497443360),(691,100067236323391),(692,2914864804417272725521),(694,3948040130970779901969),(695,4243021385370123362333),(696,1823994135250616326),(697,1842008533760098310),(699,8671005667914660831374),(700,113811198918822),(703,7674638252319962153096),(705,113810192195741),(706,129207314825403),(707,391843406298734618),(708,810742502202245148),(709,4612167936026263920666),(710,1035927978041524286),(711,15052993570294320398402),(712,1094498968359354550),(714,1035927981598785678),(715,1053962173397565454),(716,563003285641101341),(717,65894058065251029718654998),(720,531485235276660795),(721,4612194978516896579613),(722,396364600662482975),(726,463901001544753174),(730,7895909108658951888924),(746,1067450430144184464),(761,117660227149882),(771,2287607951916737413137),(775,1099011915513651410),(778,842274297200484505),(787,981897980947685454),(788,1058471271926030543),(790,120407261962385),(794,1294399),(796,118208238706841),(798,644048833722179606),(800,129207784546474),(802,114905475416096),(803,119303521828896),(804,114905475416152),(811,126458199982199),(814,111613048217770),(824,549504033309048879),(843,981886981669904411),(846,842274297200484497),(854,4612194978517702271008),(855,15436726383),(856,129206173704365),(857,680093575471693855),(860,14362214489),(863,117656066662489),(872,1035927981598662798),(873,549504031027347503),(880,846776247560437913),(899,941364485729689761),(902,1094495120471548102),(903,783705507583754289),(904,508960089509019718),(905,4464630033127280664598),(906,125359158403281),(907,113813011112078),(908,4464621029226963206169),(909,15436464239),(910,4243142982560129671199),(912,126454038577241),(913,10201464921),(914,1089982722804727988),(915,1058459725644046478),(916,1058459725644292241),(917,64878904459323),(918,37887237359087562859652910133361606792),(919,1026940026482163865),(920,126458467934310),(921,133605898174575),(922,1035907085978312785),(923,711647912471961630),(924,1058442131310518414),(925,963870384003596350),(926,121502545149984),(927,1053959972763656298),(929,102815746990234),(930,1094495670428688586),(931,8523422700980246069390),(932,8412692695292820635790),(933,1040449725382910150),(934,1026937277300465809),(935,508960090381090833),(936,1035945575932575886),(937,1058448728514674830),(938,549504032906395695),(939,100066296062006),(940,981870488190722141),(941,8670739917045080899614),(942,8080642294215360282803),(944,981886980864598043),(945,15705358447),(946,927828394320977935),(948,549502383840256055),(949,14362787959),(950,15436529783),(951,851272699154243614),(952,1040455773166624934),(953,10671595662),(955,463901001410535438),(956,1044962121573064870),(957,544988887400505376),(959,355810211233259542),(960,409860003831472150),(961,118211527385238),(962,111612242813098),(963,797205861105492048),(965,129758144102575),(966,129204361674911),(967,102266998014131),(970,129207784562863),(971,125356742115481),(973,10603716663),(974,932341340871843994),(975,12215115830),(977,14631256187),(978,8043618185727237677083),(979,1040455772025569454),(980,1040449725382910154),(981,563003285842771994),(983,549504033309384766),(984,120407194837134),(985,15704481912),(986,62871706577752443885592712),(987,65289410557456870878118033),(988,1058448728514699406),(989,517946396499173398),(990,113261912449102),(991,963870386419589150),(993,117659958714422),(995,986400482137440410),(996,113812004143263),(997,125356406612143),(998,1089990964510834750),(999,932341891634380959),(1000,563016481593065532),(1001,963869287847886934),(1002,98967590600828),(1003,1035923579995078718),(1004,1035914785915191329),(1005,100066162303006),(1006,113260301770782),(1007,129206509420689),(1008,96218006151322),(1009,1035946125889749142),(1010,16309330098),(1011,12617998514),(1012,537328847096122237376208683148),(1014,96217939001494),(1016,1062978718233223343),(1017,98967590600824),(1018,12214788192),(1019,4169243410226689130510),(1020,981888633891168346),(1021,968388282987126926),(1022,13960339654),(1023,13825605713),(1024,1089938187415642174),(1025,1040455773099507878),(1026,128653464559646),(1027,119857371389982),(1029,1094487969752801310),(1030,391843957598208031),(1031,8486430102296889712670),(1032,932347938948300959),(1033,1058472370632253582),(1034,1089973926376104090),(1035,1058472918575866025),(1036,1058470169796755610),(1037,129758144340138),(1038,102816082567322),(1039,66196252509633430609363084),(1040,981870487116439579),(1041,8707894651362940936298),(1042,102816149790879),(1043,1099011914909573335),(1044,16443654361),(1045,15704383591),(1046,1089990967060856892),(1047,977394931881607310),(1048,15704899695),(1049,7449870383),(1050,549505682576826430),(1051,128654538301536),(1052,14631010397),(1053,129206173802669),(1054,15906513068),(1055,14295900304),(1056,101716369547318),(1057,15436046432),(1058,101717040799896),(1059,120406858686539),(1060,126456320450662),(1061,1035941172181123134),(1062,792727553399988360),(1063,247715023680618510),(1064,113810125013137),(1065,8486484158686758821927),(1066,6715155322616464793626),(1068,4612235521361185693788),(1069,15705260155),(1070,1053921486031511568),(1071,113812742193233),(1072,128652525133840),(1073,6826015962937036996744),(1074,4612194984014454841361),(1075,102816552321087),(1076,16242131067),(1077,68613144909146062205116446),(1078,455616342022563348727372882056),(1079,544988887064903712),(1080,963836847220981792),(1081,4612231017210325721117),(1082,981886983012835344),(1083,563012083009683516),(1084,128657558560891),(1085,981902378725728346),(1086,103365435662481),(1087,819703515995095072),(1088,6862621191014107570198),(1089,1040450275608436886),(1090,436897546594680849),(1092,8412544056711290527897),(1093,990912328639144095),(1094,4464643554371321651225),(1096,8744783628215493673102),(1097,15772434587),(1098,128655075270710),(1100,1058466322848465038),(1102,15772434575),(1103,702614324535320603),(1105,120409073991837),(1106,8080642289268698595479),(1108,851274898848587872),(1109,4612231017210728341529),(1110,36876591447815424003498039),(1111,119854821285981),(1113,120410617757855),(1114,64683139718089551261589536),(1115,113810125045910),(1116,4464643520833666670617),(1117,11812593830),(1118,1040449725315416223),(1119,96218677321870),(1120,563014831989833787),(1121,539789010548593539012337336351),(1122,4169428079254035619857),(1123,129207784399023),(1125,12483256416),(1126,129207784661199),(1127,837768498281513018),(1128,986391134678106271),(1129,981886985562701887),(1130,1026941125591105679),(1131,1058466323049865370),(1132,1040418382992457758),(1133,8043465016612877893664),(1134,711654513232322591),(1135,1094495120404332698),(1136,563012083009585200),(1137,1040449725315760270),(1138,13960339611),(1140,8486484158688973414439),(1141,8043600154838469697559),(1142,1058460824954568874),(1143,8117414157133615947924),(1144,71032878224385271357874344),(1145,120410617782426),(1146,2914833287466285522969),(1147,113257751445536),(1148,12483543103),(1149,16242221173),(1150,120960977617099),(1151,14765744338),(1152,129205234262173),(1153,8486475169637500305608),(1154,69519064046692840702722062),(1156,129204361674894),(1158,981886981267898430),(1160,4169459609948985540622),(1161,86871888756769),(1162,779210707002671252),(1163,87971601793169),(1164,8043428996612623147089),(1165,1058466322915647630),(1166,1094477526070542490),(1167,102815948423322),(1168,981897974974750798),(1169,8043600124601765904416),(1170,119857371635742),(1171,515043206896254627164032450700),(1172,102265185591326),(1173,15436054639),(1174,517963990832963606),(1175,119310837670039),(1176,113812742299790),(1177,1094495120471548054),(1178,133605831188693),(1179,1089973376619864118),(1180,1058466322915647686),(1181,3579060206901097914393),(1182,102266796204086),(1183,102264782938136),(1184,1094503916765896861),(1185,102264246067216),(1187,102265051373596),(1188,127007620407462),(1189,133606435250331),(1191,128655343607866),(1192,702645112874147868),(1193,309521584070648515997811302488),(1194,4612167953620597465117),(1195,8966113033551817031834),(1197,133603213615258),(1198,4464643547774855872537),(1199,8043343427669947252768),(1200,133603213615274),(1201,1040449725517127830),(1202,129206509420719),(1203,1058472920455176367),(1204,309521584070639497802768932919),(1205,8966176092744169758924),(1206,1035894992423862319),(1207,968387730009694353),(1209,129758144356527),(1210,986376289995956366),(1211,1053937978504560702),(1212,114363102445713),(1215,896269657999597593),(1217,950307905725718559),(1218,124806650757288),(1220,1089973926376063130),(1224,563003285842886688),(1227,3357699267022003896351),(1228,125908511481958),(1229,133601266884638),(1232,102266796490815),(1233,129205167038618),(1234,3578947591070816616470),(1236,4464621029226963197977),(1238,101166680875153),(1239,113813011087519),(1243,4501442453732627988506),(1244,1035947773545898086),(1245,126456320352314),(1246,15435948128),(1247,1040418383730794526),(1249,544999332425162777),(1251,963869287847886937),(1252,1089973375009251358),(1253,133053390217312),(1255,113811198918825),(1256,8560329705974331457736),(1258,133605831114962),(1259,8966176092744169717970),(1263,1094504467595583690),(1264,508950193568473105),(1265,133055739748507),(1268,120410617757883),(1269,465521978694990563564387024926),(1271,128655343706208),(1272,810742502202261534),(1274,7896026206651471315096),(1282,563014831990071358),(1283,1058458625931321514),(1285,103916332564659),(1290,129207784677578),(1291,119854217388122),(1292,1058470171944542412),(1293,4501537040870077489214),(1295,644062579161038879),(1296,8929264583050610270409),(1300,13825335403),(1301,128655343706218),(1305,129207382007995),(1306,4353895520541424107599),(1308,698105774689484831),(1310,562999986703556637),(1318,8929206035155875692742),(1320,1026924630433398941),(1321,129207382007965),(1322,391843406298734606),(1326,129207784521915),(1332,1026942225773822109),(1334,508960090381475872),(1335,8560329705972183711912),(1336,133605830893746),(1338,8929070911221921120426),(1343,53199119357155448965939336),(1347,1044962122311327951),(1348,124807925784691),(1355,103366643761295),(1356,127008023118031),(1358,129206576603281),(1359,8412701696994047139994),(1360,7342335626572550955106),(1363,129206509420686),(1365,1067478470241165512),(1369,37783396506510983275405337),(1372,972895731106570441),(1375,8375353294700285845542),(1376,586853402463107160786244788366),(1380,6715425585332479049791),(1381,8966176092744169619654),(1385,819708464737247286),(1387,6715330998190666883126),(1390,927841585306673206),(1391,8375664084311025746090),(1396,1094503917571096746),(1399,123615100291544634567647238),(1401,102816485294234),(1402,819754099772031030),(1404,12214255646),(1406,56221765636780341953028118),(1408,113261912383542),(1409,126457662529583),(1410,4612185971318447603792),(1411,1058449279075868826),(1413,113813011087535),(1414,133049028092016),(1417,851280396406726710),(1418,133605361377451),(1419,1040428282691272873),(1420,702645112270495777),(1421,1058449279075877039),(1426,711654512695975969),(1427,508960090113040416),(1432,4612194978515822813201),(1434,1094503917638443174),(1435,120410617364623),(1437,121510666354899),(1438,113256207884305),(1439,819750799357239312),(1440,87421577068602),(1444,6715047236225407901710),(1447,6863008549519725232191),(1451,986391685037899935),(1452,1040455770481934478),(1454,100067235856447),(1455,119857237205085),(1461,100067235987519),(1463,100066162245695),(1464,810742502202212376),(1465,4169401059855294529565),(1469,508963937866612783),(1471,36574359983911165934452774),(1472,102816149790865),(1475,15638143144),(1476,981871586695684126),(1477,8523233530552564129959),(1481,1040455772025569327),(1484,7600878300365559554063),(1485,10201276503),(1486,86871888592929),(1487,5829855740962542395422),(1488,14362542169),(1491,1058472916629209118),(1494,1058445978594369566),(1497,35667112144808293027143702),(1498,8634098642579275219111),(1500,819754100107386934),(1504,65288783476248604570755208),(1506,133605830852786),(1508,8670996655768945770638),(1509,1026919682832416934),(1514,15369650290),(1515,4612231017210392829981),(1516,129204428857486),(1517,129204428857503),(1519,37783396492999086157029405),(1523,1035941172315086919),(1524,5571448188348534546502),(1526,11812593819),(1528,5829734140473732726814),(1529,127005338452137),(1533,126452159619177),(1534,96218006151325),(1535,96768768606367),(1536,1053941280395296874),(1541,8486430115490425069607),(1543,128658296397871),(1549,128655343706227),(1552,702645114417979425),(1554,98967590600800),(1555,1035926881885814886),(1557,67078129041470),(1558,8966144560948835467414),(1562,15704481888),(1563,14630740064),(1566,299617156619161784526542594073),(1567,13825335343),(1568,539805937133561809179447034001),(1571,128656685785135),(1575,34155954712645875041427470),(1581,644064778452729887),(1587,1058470169864003759),(1588,788217906391654545),(1590,65889999335705049120899103),(1597,100066028085276),(1599,66497856833787026402918545),(1600,53198971783200660266270860),(1602,133605897912431),(1603,12483256432),(1611,7674566196924947480712),(1613,55616823422429918951276689),(1615,15704481904),(1617,14630740080),(1619,36876591447815424607707186),(1620,1053962166686457949),(1621,63173938086708093874684044),(1625,126456051982451),(1626,6862891410292029530143),(1628,36574359938868021761269782),(1629,119858982215770),(1631,1053944577990287390),(1633,1040455770951762088),(1636,15704998011),(1637,12483256427),(1638,1053944579600900150),(1639,12214829175),(1640,128653464657950),(1643,99517682008208),(1649,981886983952359454),(1650,837768498281513083),(1653,16241868923),(1656,7600770206280807202849),(1657,102266796171322),(1658,119856432111632),(1671,12214788208),(1673,981886985562972214),(1676,711654513232846881),(1680,927825092632322126),(1681,981886981401468955),(1682,981883686357368922),(1683,837753100084912186),(1685,810742502202146832),(1689,86868868063262),(1716,4612194984014521950225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1122042c3290109 0x19a029c42f00a6 0x2bf432c41bd8a0a 0x77e2c380828397) (w 0x2c2a103c0f90fc1 0x1b7210ec305004e 0x2154122c603028e 0x187c078848d0d7a)) (q (w 0x87606f80f7043a 0x87610e836d0611 0xa9c3f981ed0a65 0x7b610e89cf15e6) (w 0x8763758af31795 0x29435e88df1185 0xaf430181450ad2 0x83c5c080230b8a))) (q (q (w 0x1e6c10e819b034e 0x1aa437581e70c3e 0x19a41538af303da 0x30aa0a2c16f123a) (w 0x14dc2f3416f924a 0x14dc35141e78bbe 0x14dc377421d8d56 0x92610e82fd17ce)) (q (w 0x1a0a140c2271225 0x5ce0d788d302e6 0x183a142c4410e61 0x103a143c9d70a22) (w 0x1aaa157c33d14d2 0x2e7c30f42d38a72 0xd961d3806685fb 0x19a11bc23700cd)))) (q (q (q (w 0x140403342398472 0xe5627f80668723 0x19a1d3c50300cd 0x13c428943c788b6) (w 0x1006278846087db 0x8fa207c4fd00cd 0x13c41d6423f89e2 0xe8e1d18066875b)) (q (w 0x90a1d2c3a500cd 0x237c033424389e2 0x1086278845e883f 0x2932214c9d500cd) (w 0x24d4033443389e2 0x11064ef8066887b 0x19a22bc4f11441 0x2b2c033445b8e1a))) (q (q (w 0x936126806688bf 0x2052230c4f11311 0x13c44f1446589e2 0xc7618e806688f7) (w 0x19a241ca7100cd 0x209c0334485978a 0x123627888fa8913 0x19a24ac4f11619)) (q (w 0x2c5403344978b22 0x12f649980668953 0x19a260cc2d00cd 0x1564033427784ee) (w 0x13fe574806689fb 0x19a280c80b00cd 0x321403345039336 0x6b627881ac8a0b))))) (q (q (q (q (w 0x33aa288c4f11059 0x13c4265451389e2 0x145e27889ca8997 0x19a28dc4f11391) (w 0x13c4216417182e2 0x460088066885b 0x19a2a9c74500cd 0x13c413942dd85ba)) (q (w 0x93e278824e84e7 0x1c922acc4f114e9 0x2cd4033456989e2 0x29e27880a68ad7) (w 0x20a22bac4f11001 0x13c4434458189e2 0x14f6278853c8b23 0xd0a2d3c7e500cd))) (q (q (w 0xcac033434389e2 0x16a64ab80668657 0x19a2ddc4f1126d 0x256c03345c39282) (w 0x178e4b080668bb7 0x19a2f5c96b00cd 0x12d403345f19296 0x4ce0998066896b)) (q (w 0x1f32277c4ef00cd 0x10e403345f989e2 0x7a627881e88873 0x19a05cc0b900cd) (w 0xa1c03344f18e66 0xa1e61f8c2a80cf 0xcc418982b705f1 0xade3b186af03d6)))) (q (q (q (w 0xc4e36c84d708b1 0x1e36080070dbd 0x212a198c4190d81 0x20743f044198eda) (w 0x32cc615445981ee 0x183e1e382048c03 0x1f3a09ac0570269 0x187602e88e30052)) (q (w 0x40a311c42d1855 0x1b1a2b2c56509be 0xf442f463b942e 0x17f40a386188c7f) (w 0x1936226866a8c97 0x1662333c3e30e79 0x112432d467f82a2 0xe1c25b864c8d4f))) (q (q (w 0x10b410c43878cd2 0x188a326c6510b76 0xbb41aa46b5896e 0x1aee2128bd686ab) (w 0x19aa35ec8f91855 0x1d5c35a46cb8a6a 0x52c57c46b58d96 0x196c0a68af88d97)) (q (w 0x196c0a386088db7 0xc7a374c5ed0f3e 0x325a376c2f30786 0x1ba2379c6e90282) (w 0xafc5dc46fb805a 0x197c06e871500d6 0x2ee2035c6e90282 0x1bec03b806b0112)))))) (q (q (q (q (q (w 0x1ae37481410de6 0x281433184ff0ed9 0x196420d88770fa2 0x19a401080230826) (w 0xb8415681150216 0x1d3432a866509ae 0x1b433587570116 0x504374865b00d6)) (q (w 0x7c396406d8cbe 0x50432f86fb00da 0x16a2036c06b0dd2 0x7c05a811b0d6a) (w 0x12c016804f0046 0x1ba40a080dd01a6 0x2ee4040406b80d6 0x2240368141005a))) (q (q (w 0x48a035c6e900d6 0xa2c5dc8b130212 0x1ba40a0865f0512 0x210401b80cf018e) (w 0x462036c06b0dd2 0x2ee45898077003e 0x1ba40a082890516 0x42637d806b017e)) (q (w 0xbe43c182b50105 0x7c153803b127a 0x195433284d70042 0x2c4c04080770e9a) (w 0xa2c4208bb90cd2 0x42406a82510116 0x197c035806d0df6 0x1ae37481410eae)))) (q (q (q (w 0x22c17c80210075 0x1ba40a0865f0232 0x64a01dc6e91626 0xec57a8089057e) (w 0x24005801f0dd2 0xee035806500d2 0x1ac0048b130dd1 0x4dc05e814280cb)) (q (w 0x1ac374814101d6 0x4c2036c0650076 0x18cc47280df1732 0x1cc03782270232) (w 0x24406180bd05c2 0x50403686090eae 0x1b603586e900ca 0xf741be87c3088d))) (q (q (w 0x35c420822900fa 0x196c01d86b508f6 0x1ba408c806d082e 0x1e3a084c14100ca) (w 0xbe41e083a701e2 0x2104114807d06a2 0x4de37481410cbe 0x4dc06c86ed07f1)) (q (w 0x1ba408c865f0752 0xd341bb40d98282 0x4427782f90e9a 0xec004810901b2) (w 0x197c3748a6900ca 0xee036806b0016 0xe401b8841063d 0x1ba40a0865f0076))))) (q (q (q (q (w 0x2ee4170403b80da 0x1ba40a080890196 0x1bc42082e080db 0x1b401d8123006e) (w 0x1ba40a0806b00ca 0xec36d85ae8077 0x173c365865a8077 0x10fc33540658076)) (q (w 0x1b619a855280d7 0x1be3b5842d0021 0x3663048065025d 0x124a084c3c7118d) (w 0x2954041413781be 0xc7e0e485328287 0x30aa19ac89f0d81 0x10243d343a98596))) (q (q (w 0x17f40a985be8813 0x5ec5ed819688f7 0x1b6e14381028d97 0x1ba62fa81470d81) (w 0x1bce2a085230ce1 0x10e237dc0fd0499 0x154a21cc6fb0952 0x1a9a37dc36511fa)) (q (w 0x1bec20b83e300ca 0x3e44d286088d4f 0x117432d88d701be 0x1941af829f084e) (w 0x12f4048843906ca 0x114c2f647018d4e 0x3e42e186510c12 0x12f404880650b0a)))) (q (q (q (w 0x107a229c3650d4e 0x7e2229c4530682 0x29a42f682b1112a 0x10e422e83030cd6) (w 0x1bec32f86a708b6 0x182456b844883f3 0x141c1d3822f076e 0xd94032865103f2)) (q (w 0x29a42f684bd082e 0x1174181866b0cb6 0x197c353845b0872 0x18ca0fcc4530df6) (w 0x12a401184450426 0x1e7c304863513d2 0x114c22e847f03f2 0x116c21c836500ca))) (q (q (w 0x195435384bd0122 0xd1453641f98e02 0x1c440018593065a 0xff403286530c4a) (w 0x19941c184d7093e 0x196c0fc80830142 0x135c03586508007 0x7e404183cb0cca)) (q (w 0x103465940038006 0x28622c863480d7 0xa9408e824b047d 0xcb626b867c854b) (w 0x9c2189c3130d35 0x11b44e84271800e 0x14244e1434585e2 0x19bc049867c8797))))))) (q (q (q (q (q (q (w 0x19443f865487fb 0x3dc23244398f86 0x114e2358344888b 0x200a283c8af0db9) (w 0x20422c9cb5900ba 0x1f820cac445032a 0x10042c9444582be 0xd122c9c8170322)) (q (w 0x6542c98185130a 0x93c17041958572 0x2c9c213434586da 0x170e07484928b27) (w 0x11bc235833b0965 0x18ce51a8c268c4b 0x1a9e0c1823d0b4d 0x40c53784e3184d))) (q (q (w 0x6040be846b0306 0x208a37dc36d08da 0x11bc23586fb09a6 0x18ca237c6e71856) (w 0x1f4c4e3869f08a6 0x1b8c1cc875d0c4a 0x14dc2d38bd50d86 0xdb423784bb0a72)) (q (w 0x60c0c0817d0faa 0xb2c22c864288a7 0x5f41b6865f1592 0x1baa237c1830302) (w 0x12ee1b6865f0a3a 0x114e25d846f08a5 0x1b9c25d81750fa9 0x5f40c18181169e)))) (q (q (q (w 0x13a2237c36d08a6 0xbc45438999056e 0x1a9c33b846d05ee 0x5f4235836d08a6) (w 0x13dc3e942b78306 0x11ac50c86c3056e 0x60467284bb05ea 0x197c118817d0306)) (q (w 0x123423786e30cee 0x5f61b684530d4e 0x1a9c0be80710d3d 0x1b9c25d84530cee) (w 0x1d344bc407186da 0xdd20c0c07102fb 0x303a0c1c04f0e9a 0x9c08d42b7867e))) (q (q (w 0x18f41bd42f1803a 0x60e038818285eb 0x1b1217bc6bf0e15 0x2d2229c6c909aa) (w 0xf640be446b86da 0x5f6038846b0746 0xaa641d82a91219 0xec0a687770b79)) (q (w 0xf41af8427025e 0x185c627861a8077 0xd7c213803b0c12 0x1e5c0dd403b807a) (w 0xaa40c2803b042a 0x6741a982f90632 0x12e420785050206 0x16c00f802106e6))))) (q (q (q (q (w 0x109c3b6833f113a 0xee03883a306be 0xaa64b383c70f4d 0xcfc18d8aab0971) (w 0xd4e03887fd0042 0x1b64194870f0fed 0x16c08183530076 0xe8c048835f084e)) (q (w 0x11ac1ec82a902fa 0xdca01dc03d06da 0x5fc19f802111da 0x2a9c23583d90076) (w 0xdb4057846b07b2 0x5f61b680ae8077 0x220208dc1650235 0xcfc17a42a98a1a))) (q (q (w 0xefa17ac35f084e 0xbd43098b89067e 0x7c00b811a85eb 0xbd4489833f06f6) (w 0xed41dc809102fa 0xf541ec803b0866 0x52c2e8403b88d6 0x52c2eb417d8c16)) (q (w 0x1f7c01d42f58c22 0x20f201dc46b07b2 0x12e44a4819702f2 0x259401088d50842) (w 0x24e444c833b0c52 0xdb401d836500e2 0x30aa01dc46b07b2 0x109c585883100d6)))) (q (q (q (w 0x14f41ec836d06be 0xec23583650802 0xd7c21382b280d7 0x1ae19e806a86a7) (w 0xd7c213807b1855 0x1824035885b100a 0x6721dcc03b06da 0x89c29943bf881a)) (q (w 0x13c1bd8029077e 0x10041b687fd107e 0xf541ec84330076 0x84a1dfc06b08d6) (w 0x109c14c805b036a 0x1ac1ec885b06be 0x11ac1df87711966 0xa661b6803b0802))) (q (q (w 0x40c61586070755 0x1d8c1af84270612 0xefe20782aa8757 0x4cc0148319150e) (w 0x4ce3a5847306f6 0x16c01083bf0819 0x7c49841338266 0x2440c083ab0266)) (q (w 0xec035885b07aa 0xf6414c83a30772 0xffa099c36d08d6 0x253a0c0c5270f02) (w 0x1b021d5c63b0f02 0x1d2c1be82a90a1a 0x1ac65d41818302 0x106c34142a986da)))))) (q (q (q (q (q (w 0x60415487810cea 0xf6403583b90266 0x606048836d08d6 0xd7c2138a990565) (w 0x109c1d58c2a8553 0x4cc0c0885b06be 0xee401d806b0122 0x14cc04487ca8267)) (q (w 0x16c58581b505e2 0x1d34489897700e2 0x1ac42d835f084e 0xf6414c83a30076) (w 0x4cc0a080af08d6 0xbe20c0c07106da 0x60c199801d03a2 0x6041544183809e))) (q (q (w 0x11ac01d806b10b6 0x746199842a8303 0x6040e88b0b12ed 0x1ac42d835f084e) (w 0xf6414c83a30076 0x1d340c1403b88d6 0x14740bb406b80e2 0x504032806b0076)) (q (w 0xf641b680af0266 0xee23582990746 0x4ce05983d906e1 0x60608182b71855) (w 0x1f820c1c36d0165 0x103418c861d0e0e 0x141461541d1950e 0x2a640e882df0f9e)))) (q (q (q (w 0xccc014813b06a6 0xd7c2138059004e 0xf64219885b06da 0xec0c1833d07aa) (w 0x74403d879e83a3 0x74601d836d024a 0xec02c836d097d 0xa642ca81808533)) (q (w 0x100402c8029085a 0xcf442d81d10746 0xec1b6835f084e 0x4ea0c0c33f0306) (w 0x604013805902be 0x1c427981818076 0x20a0c1c03b00b2 0x24417d83d907a6))) (q (q (w 0x3e40c141d18732 0x19141bb41838076 0x196c335841b00b2 0x20c0e8887b0a52) (w 0x6041b6803b07b2 0xec0c089af0306 0x5041b681328303 0xdc2099c03b0302)) (q (w 0x20c29481d10282 0x19401d81330152 0x1dca01dc36d0302 0x16441a940a980b2) (w 0x4ce01d829f1966 0x22ec03b81ab1111 0x1e5c00d8165044e 0x125a0c0c0710392))))) (q (q (q (q (w 0x16540eb845d0266 0xec1b6829f0612 0xfd43a4413380b6 0x4ca0c1c07107ae) (w 0x16540148717055e 0xdb402d8183053e 0x1052099c0710076 0x2ae20e4c33d01e6)) (q (w 0x12d408c41d18076 0xa660b2836d0236 0x1942154c5910c01 0xaa2157c65908f2) (w 0x1c6c1af842706da 0xec0e4829f0266 0xace1b680b5015e 0xe5421483c1023d))) (q (q (w 0x2404153845d0036 0xe9a178c2bd01e2 0x2f404485150a9e 0xd4e08f81190786) (w 0xcc00d801704d1 0xe5c0618a7e802f 0x5e43588a071112 0x7c472802504d2)) (q (w 0x6121cac07102ca 0xb4416a80bd0376 0xd4c14c82bf1076 0x125c22e8017072a) (w 0x6740b2849b05e2 0xdb40e88133053e 0xa6200bc0710076 0xe9c15f85150116)))) (q (q (q (w 0x72a0e8c36d1416 0x5a14cc60900ca 0xdb405a80af0566 0x1d0c1548496802f) (w 0xadc01480270392 0x109c05781330206 0x5c19f845d06be 0xdb405a803b053e)) (q (w 0x1c6c15484b4802f 0x46c39682bd0f52 0x109c0b2836d0232 0xd419981c906be) (w 0x7c0c141c980e2 0x31c062872f0392 0xec09980170182 0x1c41b680af016a))) (q (q (w 0x282c12b83a6802f 0x7261b6801101fe 0xd441158a5101fd 0xd44d6807900ee) (w 0x1c407880f3003e 0xd7416084ce84af 0xdb420c42b381fe 0xa0a15bc59111f2)) (q (w 0x941ab881b0802 0x124c427860a85e3 0x64448443338eca 0x61c4c283330206) (w 0xacc15682bf0582 0x1ad415b82f101fe 0x37c01a836d0392 0x940798027003e)))))))) (q (q (q (q (q (q (q (w 0x95c1c980f111f2 0x1c439783f502ca 0x72647c86da830f 0x724111878b0475) (w 0x46c1ab836d00de 0xaf440f87a311f2 0x46415f82c1030a 0x1c4397803502ca)) (q (w 0x30406380c5030e 0x2d4048892f07aa 0x1be00b836d015e 0x148c060c8f9050d) (w 0x31445d8102818b 0x6c414c80c791f2 0x1e5c0c280dd0356 0xaf416080110f46))) (q (q (w 0x207c08c811b057e 0x1c40b2836d006a 0x7263d186bc830f 0x143c65d817707d1) (w 0x7243ed851d19e6 0x31c1d1849709e2 0x2d40c382f90532 0x2bc03780170122)) (q (w 0x31e03887a306da 0x31c1d08a6911fd 0x6ac0d882f90c2a 0x1bc0c3800f0012) (w 0x30c04880b5002e 0x31e038836d015e 0x9620c3c071090d 0x72622d824307da)))) (q (q (q (w 0x72212bc3ad0021 0x16a423b836d08c2 0x4c1778315003a 0xb40b2811d0232) (w 0x464019801b030a 0x2d406180c7030e 0x5c1b680af02ca 0x1e5a063c07100de)) (q (w 0x59406380dd122a 0x1c4037836d015e 0x4422b82a8818f 0x7fa0e4cc3f06da) (w 0x1c408184010812 0x93416e845c83ff 0x7241a0874303fe 0x1d94015834d05f2))) (q (q (w 0x10dc081805f023e 0x87c01981e5135a 0x594170821506da 0x741a941c980e2) (w 0xd9420f84a90e86 0x7fa0f2c16506da 0x59421b83370682 0x44c20941ff86da)) (q (w 0xe4c4528322850f 0x7fc143811f14d2 0x2f40f2823f03c6 0x6cc43e82150116) (w 0xb8404481850446 0x1c41b68165017e 0x7fe1b6842c83cb 0x189a11fc5911856))))) (q (q (q (q (w 0xc0c3b68c2b06d6 0xa9c17c832305f6 0x6c01a83930ffe 0x79411f8011023e) (w 0x10dc0818c3f0eca 0x61443e81b30446 0x59405a82e10392 0x2f405f806f002e)) (q (w 0x2bc063808b0112 0x1e8a01ac07106da 0x16320e4c27f14a6 0x23e40818c3f06da) (w 0xc0c24c41e5857a 0x7961c9818703ca 0x294c19b81db0055 0x32ec2b685c483b7))) (q (q (w 0x14741a487f50f7a 0x30fc615823f8fb6 0x1212143c8f90206 0xac1ae84af018a) (w 0x23e408182870672 0xdb414c839300be 0x7240f282f903b6 0xaf4160809100be)) (q (w 0x64420c402b80e2 0xac11181c91176 0x2f4044808b0222 0x61c05a801700de) (w 0x282c0638115015e 0xd415e88f906da 0x333c45784cc8057 0xd243fa87bd1976)))) (q (q (q (w 0x7441cc80c10a3a 0x188c1b682bd0532 0xaf447c836d0972 0xb041158075107a) (w 0x1342098103187e 0x213403b81c90046 0x44447c802b0456 0xaf45058187022a)) (q (w 0x24406380bd006a 0x5c1b680af02ca 0xd647c823a8057 0x17e14c87a3047e) (w 0x30fc47c884f02dd 0x15ac16b40758eca 0x40c02f80750a46 0x6ac0d882990416))) (q (q (w 0x1e5c06e80090372 0xdb416081870216 0x3cc00f80df02ca 0x1c407888f9004a) (w 0x13fc0e0834880eb 0x7fc3b687bd19e6 0x216c01a40c186da 0x31647c80d8806b)) (q (w 0x13fa063c84f1209 0x31406380350bf2 0x30fc3b280c106da 0xb8410a88f90206) (w 0x21f41708223006b 0x30606f81650516 0xb64062c5f90021 0x3c447c80f3017e)))))) (q (q (q (q (q (w 0x59411685d5006a 0x3c401280c101be 0xd6048802701e6 0x23e405f80c501fd) (w 0x4c23b80fe817f 0x87c0c28bc10112 0x59405f82e1006a 0x3c401280750182)) (q (w 0x1bc015802701e6 0xdb405a80af002e 0x4a01ac0710122 0x1f2c1448bc108ae) (w 0x30fc27f8103041e 0x1c40b284db0d5e 0x24403a80c1006a 0x3cc01280f111f2))) (q (q (w 0x1bc015801f004e 0xdb405a80af002e 0x9641e083ec806b 0x61407f80110486) (w 0x1e411482db017a 0x6400f816500fa 0x3c401280750182 0x1bc015802701e6)) (q (w 0xdb405a80af002e 0x61203cc0710122 0xb844d680731782 0x218a039c07102ca) (w 0x59403c80730186 0x1d40608019003e 0x9c07980f1004a 0x2bc00b806f0056)))) (q (q (q (w 0xd400cc09106da 0x10b427f805e806b 0x9401a80190eda 0xac01380f301e2) (w 0x5e00b836d0122 0x158a00cc5131855 0x3322015c6c71952 0x1c417c403589ba)) (q (w 0x1be038872e80bf 0x1c52039c0710309 0x1c4534407580e2 0x2f6038845e80f3) (w 0x124205fc0710e8d 0x1c427940c180e2 0x31e03887ca818b 0x130206cc071058d))) (q (q (w 0x1c454f411580e2 0x616038827c82df 0x22420dcc0710e99 0x1c408741c180e2) (w 0x726038832e821f 0x17aa0e8c0711791 0x1c42bb41db80e2 0x7fe038852a83cb)) (q (w 0x1bb2033c07100cd 0x1c43cb420b80e2 0x27bc1858c2a80e3 0x196c116c675035e) (w 0x1b5c36c84d306da 0x134c4f78c2a8477 0x8fe33a81af0dae 0x27bc13ec2190ce9))))) (q (q (q (q (w 0x3dc11f86d8850f 0x5d436f423f8fc2 0x1b641af84270a1e 0x1e1c36f42998dae) (w 0x1ffc36c86d7104a 0xa64287823f02c2 0x15bc33a423b8476 0x1fd461a8c2a847f)) (q (w 0xdb432d823b0f36 0xa6636b86d909a6 0xaa61708b170edd 0x2240cc81330169) (w 0x88c113821f13e2 0x4ce1b681650552 0x231c2f1886b0545 0x188447086190eb6))) (q (q (w 0x186c1b687db03ee 0x1cdc4f8860b0572 0x8541118227043e 0x128461542a98c26) (w 0x167c100838f0346 0x2dec23384c305d6 0x86c18683b109da 0x1a520d1c42f0a1a)) (q (w 0x68c17482e5094a 0xf40fb8565059e 0x15442b284aa8347 0x127c2ad82e905ca) (w 0xec27a42018cda 0x14dc34a429f853e 0xba42a088ac8567 0x14ec34a42b785ce)))) (q (q (q (w 0x10a421e88fe858f 0xb8c1e642cf86ca 0xb8c23e42d985ce 0x11643cd42dd85d2) (w 0xbc626c83a885d7 0x14d434a42f98d22 0xb7616e868c8617 0xbc634882f10c6d)) (q (w 0x1a2419d836513d1 0x14dc29a85390d1e 0x1a4a17cc69505f2 0xbe617c830d8a3a) (w 0x1a4c345852905b1 0xb6631b82f90d0e 0x1a2c17282e30e21 0x1a4416c868505c7))) (q (q (w 0x13642d0868885b3 0x9341e382dc85cb 0x18dc165825b05ca 0x804347866d0d22) (w 0xc3415b82d9061a 0xbc2100c2d90cda 0xb1c10086870a52 0x2332100c2d90cda)) (q (w 0xf1c20642d9878e 0x109c460869485bb 0x96c184866d06be 0x804348868d09aa) (w 0x1a14171869084b7 0xbac100425b84b6 0x424163866c85c7 0xacc34742c78402))))))) (q (q (q (q (q (q (w 0xace12d830b058e 0xb1e0d782e30cd9 0x804171c3c70f29 0x1a3c12d84d70d0a) (w 0x30ac15b869109a6 0x1d4a15bc2c70566 0x25cc3ca833f1582 0x13e4117805b031a)) (q (w 0x1a1415b866d0212 0x30ac26984d70d1e 0xb1c34882e705d2 0xc34159820104b6) (w 0x4241b686528213 0xa7c03a87a88213 0x5ec11b8a6e831b 0x2e2c0f54201878e))) (q (q (w 0x7ae1e3856b0402 0x144c1b680fd08c1 0x14f428981d90b22 0x8de19d841e8403) (w 0x20a0bcc17911e1 0x96e17d83050b4a 0xace30281510dbd 0x1b7a15bc2970f45)) (q (w 0xacc15b86210296 0x216c43c81148567 0x17c0ed8882856f 0xb963fa8312858f) (w 0x7ae11e82c903d5 0x7ac242817b1985 0xbb4320834f03ae 0xf1c24b83a3058e)))) (q (q (q (w 0xb1c1d183dc83d7 0x29740f542c783b6 0xdb416383c7069e 0xb1c32080290882) (w 0xdb45b74029878e 0xdb422c8b6a83d7 0x30ac0d7867d03d6 0x173416585ce83d7)) (q (w 0x2cc432742c78ace 0x2d740f7879f0596 0x10dc0b0815b167e 0xb261b684fb16d6) (w 0x12b44d040a18142 0x349c55942cb86da 0xb2c2e886750d02 0xb2405086510d06))) (q (q (w 0xb261b68561035e 0x174434183cb0d01 0x6bc32882c90106 0x3e422241af86da) (w 0xdb42388173035e 0x168c2da41af8c6a 0x2212165c4270b26 0x22d2173c5c1078a)) (q (w 0x109c11d82e70596 0x56c0af81610282 0x18d41b681af10ce 0x654210423b8592) (w 0x8ec4638b071346 0x6bc164863501f6 0x2d741f3844a832b 0x6545b582c7167e))))) (q (q (q (q (w 0x6bc43381610106 0x656164863506da 0x1ffc0ca88db000d 0x219c0a0816102be) (w 0xb2431a8083035e 0x1e1b6842706be 0x1fb416f81710165 0x3e4222836d0fc2)) (q (w 0x2844d0800708e2 0x2841b6817306da 0x30aa050c4e1000f 0x1c5024173800e) (w 0x6be003825e832b 0xd8211dc1b91539 0x37c58d80f10502 0x106c4c28af30572))) (q (q (w 0x116446381c7102e 0x30fc081870503aa 0xd7c0b9836f0d5e 0x1b241b68d0f0db2) (w 0xa0a12fc0071946 0x20c40f54281860a 0x74c48081eb993e 0xdb468782bd0e86)) (q (w 0xd5c40d428381e2 0x2062163c1d91466 0x76427f83c7004e 0xb2e27181728593) (w 0x17fc30d81470db1 0xba6003857485cf 0x1c0a175c00712ed 0x287c0e842f1892a)))) (q (q (q (w 0xc2e3b1817285f3 0x294202836307a1 0xc4e3918448861b 0xc8e3ac8b190891) (w 0x5ca197c0071879 0x20ac0c543339946 0xd36003848e8673 0x4aa1a7c0070fad)) (q (w 0x1c101412b800e 0x4be003812e8407 0x4c2096c0070259 0x1c1304131800e) (w 0x976003825c84c3 0x1132131c00704c5 0x1c4d24351800e 0xd5e0038a1a86a7))) (q (q (w 0x15ca1aec1090ae1 0x4242c7435f8212 0x6084800086c7 0x40a1b7c007094d) (w 0x4245774103800e 0xe4e0038442871f 0xeba1cac0070a91 0x1c2a14397800e)) (q (w 0xeae00388348753 0x11521d7c00707e1 0x1c3fb43b1800e 0xefe003853e8773) (w 0x5d215ac0070569 0x1c2054175800e 0xf1600387ae8787 0xd6a11ac0070469)))))) (q (q (q (q (q (w 0x1c1e4435b800e 0x42608483808793 0x1d521c0c0070ce1 0x1c2fc43cb800e) (w 0x4160038104879b 0x1b4a049c0070125 0x1c04243d7800e 0x2c600380b0810b)) (q (w 0xfea1f3c0070c45 0x1c1fe43e9800e 0x66003801887db 0x1cea072c00701c9) (w 0x1c37943f1800e 0xff6003890c87f7 0x40a003c00712d9 0xa441a743ff8efe))) (q (q (w 0x102e26d81728813 0x27a220acc9f060a 0xb2420a4419866e 0x7aa20ac36d1a1e) (w 0x1b220f5c2c908b2 0xf5436c83a90832 0xf6a1d4c09100de 0x136c1998365082a)) (q (w 0x2bc2ff83a9053e 0x186c1b682c9002e 0x1aba199c36d1a1e 0xea60b9871b0612) (w 0xdb409283330522 0xdb420443d59946 0xdb468781ea87b7 0x116465183da83d7)))) (q (q (q (w 0xcf41dd843087b7 0xeee4f4841111e6 0x3dc0f583db06ca 0x3f41dd41eb852e) (w 0xccc1ea801706ca 0x4520f5c1eb0c36 0x328c1d4433381fa 0xdb414881eb0666)) (q (w 0x2341d182568523 0x841ef83e1017e 0xa4415e8743082a 0x1c12046c1eb0666) (w 0x10541f08399147a 0x7ac19982910d92 0xeba046c08d0bfe 0x1643ac8d0f0e46))) (q (q (w 0xa5c090813f0db2 0x328c1b6808d0c36 0x1a92046c1eb0666 0xa4400f80bf04be) (w 0x2360f58333011a 0x40a09fc22f035d 0x49446e41af8612 0x95c59d41eb8542)) (q (w 0x97e1b6846084af 0xcba148c5191971 0x135c1b542a18a32 0xcbe19e80c48613) (w 0x20a199cc0f02e5 0x2e6c20242e985d2 0xcf447186d086d7 0xcf4062836d00b6))))) (q (q (q (q (w 0x9441b543a380b6 0xb7c063829907f2 0x6e448980130106 0x3cc1bb837d0e2e) (w 0x22fc1b680f9016a 0x84c23f88cd17da 0xe8c3a88b0b004a 0x20fa109c33d00b6)) (q (w 0x2fb41bb8213044e 0x17f2109c33d00b6 0x84c062425189a6 0x5ca109c33d00b6) (w 0x1d3c2d742df8a6e 0x5ca1b5c6650cb6 0x1d41ba43a38a7a 0x53446543758abe))) (q (q (w 0xd3c1d4c9431252 0x20c29480210e86 0x13c489836d00ca 0xebe109832f00b2) (w 0x252218dc31b0ff9 0xc5c06d828b032e 0x43c18083730636 0x2d41d781491226)) (q (w 0x13c109836d067a 0x43e0a0832f00b2 0x6342068a530801 0xc06109836d067a) (w 0xc0421088cd0665 0x40c489825f0a26 0x164010804f0426 0x43c20f8523065e)))) (q (q (q (w 0x43e1b68065067a 0x23346598c0f0745 0x107c209818d0842 0xdb41098103067a) (w 0x198c1c581a2831b 0x16aa0d1c5af0cca 0x68a12fc61b0e9e 0x43c197804f143e)) (q (w 0x40c1b6818d0106 0xcbc01e8b490426 0xdb40c68083021e 0x1efc1e186188347) (w 0x84c08181a30c42 0x6341b6832f00b2 0x97e12f86128347 0x97c04182f906d5))) (q (q (w 0x63420984170346 0xcbc0278059021e 0x5ca02cc33d06da 0x5fc41e410f9252) (w 0x7042a980b9047a 0x12e448d88130842 0x941b6833d119a 0x2e602c80fd003e)) (q (w 0x9aa0c6cc1b02e5 0x3f41b6818d049a 0x2e4607845d00b2 0x195a0c6c2130206) (w 0x11740c68cb3049a 0xdb402c80fd0172 0x182c65f82188173 0x17bc0a38674831b))))))))) (q (q (q (q (q (q (q (q (w 0x136407e85130ed2 0x40c07980f905ce 0xdb402c80650426 0x82c3c783a68347) (w 0x7241d288ff0782 0x3f4079891303d6 0xdb400f88e3016a 0x16419e814101f2)) (q (w 0x146c0b941c18172 0x13640e081a30393 0x40c032852905ce 0x3e407e80f30426) (w 0xcf405c88e30106 0x68e1b68059003e 0xdf431084b10c25 0x7c19e81a306ee))) (q (q (w 0x16407c80f30bd2 0x7040d18a388383 0x7c19e88e30106 0x19aa05cc0b900b2) (w 0x2e42f6865b0962 0x7c1bb837d0346 0xcf41b6805901e6 0x2e6593870480b3)) (q (w 0x10420d1cb270d55 0xbdc20241c186ca 0x37c1a9420b870a 0x97e26b87048427) (w 0x5ca135c03d0259 0x20ac0b942f98fba 0x15c08381488603 0xf1c241431b97b2)))) (q (q (q (w 0xcce1b385c6865f 0xccc45586cb0c3d 0xdb40bd819b065e 0xcbe26c8103048e) (w 0x146028805d0b65 0x1702199c5830b65 0x504610833309ae 0x31a2199c155016e)) (q (w 0x5440f783330282 0x84402a87dc8667 0xcbc30d433d844e 0x1cc3b782e1100a) (w 0x15405b8191002a 0x186a00ac2270fba 0xcf400a87d909aa 0x5240f5836d00ca))) (q (q (w 0x55405b81410666 0x34cc08140158296 0x13942c186a4865f 0x50458c810309b2) (w 0xcbc08184d9016e 0x160a00ac14b002a 0x135c2f040b78282 0x15c61f8102865f)) (q (w 0x16ca05bc0b70ee6 0x1f740a685c109ae 0x53430d4333816e 0x5c0cc433d8b82) (w 0x504044828906d7 0x87c18f43738292 0xcf426c81030666 0xdcc695431f816e))))) (q (q (q (q (w 0xdcc111854c86e7 0xccc0a685bf063e 0xcf426c810309a6 0x75c099431f816e) (w 0x4cc16d854c8267 0x40c18f88050c2e 0xccc19e84d909aa 0x13fa05bc0b70292)) (q (w 0x9c012890903d2 0x16fc2d980510f3a 0x134c26b81030b7a 0x5042e084d909aa) (w 0x7ba012c0b7164a 0x9605b802502a6 0x412028c3c7092d 0x4ce02480b78706))) (q (q (w 0x5ca0f4c0a50e25 0xd540ff431f8cae 0x135c17841ff853e 0x135c364427384e6) (w 0x97c49042f18d32 0x22e212fc2f10836 0x32d430543338462 0xaf42e185d086ab)) (q (w 0x540b94373855a 0x52c032807b06ef 0x24a44808cd08717 0xdb40a58d190716) (w 0xebc15e810e875f 0x52c03d80151a32 0xe2a087c36d00ca 0x2cdc3d8438b86da)))) (q (q (q (w 0x50409c836501de 0x14e414b85f481df 0x3bc1c582b30f46 0x1712077c10f02a2) (w 0x194100824106b6 0x43c0aa801506da 0x18b41e6413981de 0x43c07781391842)) (q (w 0x52c03d80150282 0x6200ac36d00ca 0x43e14780ef8a46 0x4e61b683fb00c9) (w 0xab42e880e30bcd 0xdb442289ac81c7 0x177c16e85dc82ab 0xace081856509c6))) (q (q (w 0x8ac34e80e305c1 0x13641ad40e38bae 0xe2e1c0810285bb 0xafc2f082e1044e) (w 0x179428e80e316e2 0x3b42e5836d00ca 0x34640a481550282 0x5407681f5002a)) (q (w 0x5407681f481c7 0xcbc15985d2875f 0x179428e817306da 0x541d7836d00ca) (w 0xe4428581b48567 0xa3412982470636 0x15410782110352 0x5241b682b3044e)))))) (q (q (q (q (q (w 0xcbc0b940e381c6 0x179428e80e30ba6 0x541d7836d00ca 0x1794197836e81c7) (w 0x177426a8162836b 0x94e00a87790bc2 0x38c12981b50ba5 0x6a40db80ed0bae)) (q (w 0x52468c815516e2 0x7541c541b5802a 0x106c28488590bbe 0x5f41a285e10bce) (w 0x164428e8141036a 0x172c2f280e306e6 0xdb403280ed0bae 0x34640aa8b710456))) (q (q (w 0x8ac1708149002a 0x5240aa814116e2 0x34642e580e306e6 0x19400a80ed0bae) (w 0xb7408141b586da 0x5240a082e1044e 0x34642e583730bc2 0x177a0eac36d00ca)) (q (w 0x89c0b184d30636 0x38c0a481390206 0x58e00a85e1002a 0x1942e583730fcd) (w 0x16440ea824706da 0x3b42eb85e501c6 0x34640b1817d036a 0x21c61040e3802a)))) (q (q (q (w 0x58e29183cc810f 0x1ec04c417d80ca 0x4940438241004a 0x19400a80ed01c6) (w 0x219436c401586da 0x14b40b940878dae 0x13fa076c36d01c7 0x232c04380ed021e)) (q (w 0x16e41b680650cea 0x8c01086df0482 0x2ff408184e50276 0x504054869b01d6) (w 0x4ec0108743002a 0x245a043c14101d6 0x652054c28f1682 0x162c36b85f10a5a))) (q (q (w 0x1b042fb82b10926 0x1b7c26c8675066a 0x3b636c836d00ca 0x6d611381070531) (w 0x4ec054862d01d9 0x6d408181410096 0x21c2fb814f0b72 0x1a0a043c0150bb2)) (q (w 0x5ca054c68106a2 0x1ec0b940ed987e 0x75643981ee829f 0x21c00a81b50291) (w 0xa36465817284a7 0xa340f181950d81 0x94c08186d909b2 0x309412386df0a1e))))) (q (q (q (q (w 0xafc170801502aa 0x540a08155184a 0xb844d688a882ab 0xdb461a83c8848f) (w 0xdb41e442b3906e 0x94c00a82b285bb 0x20cc00a82dc8567 0x40c00a869d1196)) (q (w 0x1de436a431b84a6 0xcbe27284e30d36 0x210a130c32904c1 0x5cc194c5350ad6) (w 0x6a4287832f0dbe 0x554159831b036e 0x5561298103002a 0xb408c824b0fcd))) (q (q (w 0x30940d4c0f1057e 0x9820dbc2290456 0x986287810306da 0xace36b89ef0795) (w 0xdb4032827b0db9 0x55a18dc0150bb2 0xacc033802907b2 0xc6c087850f04c2)) (q (w 0x13640db8675032e 0x184c36c8c25012e 0x5040aa822b0452 0x542ec836d00ca) (w 0x561298103010e 0x7aa033c85b02e5 0x21c0a48087002a 0x1340768102802b)))) (q (q (q (w 0xe403b8081071a 0x148c289800900de 0x1b744578446809b 0x1e8c1c884f106b6) (w 0xd2c060804d077a 0xfdc037837d071a 0x95408880bb07c6 0x5c069810b01b6)) (q (w 0x24145839f047a 0x540bd822b10fa 0x1360a0836d00ca 0x3fc0658a7f00e1) (w 0xdc3ea408785c2 0x2ee170811f0512 0x30615f82c10fa9 0x2ec087c01f010d))) (q (q (w 0x50400a804d0182 0xdc087811e8177 0xb841448d25021f 0xb0408741498ff2) (w 0x106c1238289184a 0x50400a80bb0292 0x3cc05dc417009a 0x526016811e821f)) (q (w 0x43e20b8141021e 0xe6411885250fe5 0x55409b841082ab 0x3044c288cf049a) (w 0x43c15682bf0582 0xdb403284170176 0x1f443f940bb809a 0xb040608985049a))))))) (q (q (q (q (q (q (w 0x1341b682ad057e 0x1c4170410f8176 0x4de00a8141021e 0x1e406587830101) (w 0x5c079811f0232 0xb8400a8137006e 0x249a087c141021e 0x6e401c8c41003e)) (q (w 0x1edc1da825700be 0x4de07f83dd07be 0x1bc06880750f69 0x20207fc0ff026e) (w 0x44e08982570372 0x121400f8c7f1309 0xf741d68113010e 0x3fc04580cf0196))) (q (q (w 0xdb417082890f1e 0x1340a08015002e 0x170c27e4087821e 0x233a07fc8cf01d2) (w 0x3fc06041138712 0xb043b787f91416 0x43c04382ad057e 0x1341b680650176)) (q (w 0xa2417f8072810f 0x13400a80870c2a 0x5040d48072810f 0x2ee0438229009a) (w 0x3fe03a88e50021 0x3fc121858104b1 0x35c08c812301e6 0xa240448017005a)))) (q (q (q (w 0xfec126402d86da 0x2614467836d00ca 0x2ec016807281ff 0x8a40268141002a) (w 0xe640de402d810e 0x349420d81390226 0x10ec4c28c2501fe 0x1dbc50580c1119e)) (q (w 0x40c01682bd057e 0x13404382270452 0x51c612402d86da 0x202026c58913e2) (w 0x1bc068884d1956 0x107c1724087805e 0x7c0278023123e 0x8a41b6884d00ee))) (q (q (w 0x654374402f805e 0x50401780c3097a 0x5ca017c0150a1e 0x21c01780bb8402) (w 0x143c0da810309b2 0x1b64114801505c2 0x1ce2017c1470282 0xbc5ce408780aa)) (q (w 0x54016887d009a 0xbc01681ee805f 0x13640438102805f 0x21e30d87dd100a) (w 0x21dc30c88d902f1 0x27ac1aa82b10d76 0xeaa060c5e9084a 0x8bc12e40c38a76))))) (q (q (q (q (w 0x30c30581cf0546 0x1ec5d386170312 0xf0c32540c38c3e 0x30408180bb0186) (w 0x184c13a861b173a 0x187c1b6806500f6 0xbc043822905c2 0x5443e804d0282)) (q (w 0x282c242402f805a 0x2fc4281814e810f 0xaec5ce8929084a 0xbc156836d00ca) (w 0x30601685e90c26 0xb406084c50585 0x15a425c40c1805e 0x23c17984d103b2))) (q (q (w 0x1bc1638510811f 0x1b6405886d7011e 0xb0c0f781470dba 0x24156836d173a) (w 0x13400a828b0282 0x23e016802f0182 0x17da058c64b0dad 0x51c0f740c3847e)) (q (w 0x30c060802d01a3 0xdb4032808f0576 0x30401782ad005a 0x136446582dc811f) (w 0x6ea061c1b50206 0x1b6207fc49b033a 0x30401680d10186 0xbbc18c800c8187)))) (q (q (q (w 0x67407f81bb05da 0x8ac1b681b50592 0xa2c0f781470012 0x2c2006c141002a) (w 0x51c287800d02ea 0x2345ce804d03de 0xbc01680c30576 0x187a006c08f0182)) (q (w 0x140c0b9402f8d76 0x184c305807b005e 0x2e740f7836d00ca 0xe04173402f805a) (w 0x1340da8102809b 0x7bc01781470a1e 0x51c494402f805a 0xb401789471196))) (q (q (w 0x24944df81c4805f 0x19403d817309ba 0x40c26c8b9d06da 0x50415c82e1044e) (w 0x34144802f05ce 0x2ea026c02d002a 0x1f9a047c10309b2 0x51c287808f0472)) (q (w 0xb9c11381ef009a 0xa2401782b905c2 0x540a0802d001a 0x2fc0c1829e801b) (w 0xa240bd836a805b 0x244c00a81410112 0x3cc08e402f801a 0x88c0d588ba809b)))))) (q (q (q (q (q (w 0x23e0a0819901a6 0x30600680171225 0x304006808f0029 0x30e477811c811f) (w 0x244c0a0808f05a2 0x50406140d1801a 0xcba061c00d1226 0x43e0b980ff804a)) (q (w 0x6ac089c1770a3a 0xdb40328321030e 0xaf43d180d10206 0x34600689130186) (w 0x30406882d101a5 0x30e00a81410186 0x5ba068c0f31225 0x3c068811b003a))) (q (q (w 0x304168819901a6 0x3448980150282 0x504061804d0186 0xf7a007c00d1226) (w 0xfdc06080d5062a 0x244c00a814100f2 0x44a026c00f001a 0x23c30a81030f46)) (q (w 0x4c14581ab0362 0xdb4032832108ee 0x3c0068913002a 0x1d4472408f809a) (w 0x35403783590232 0x34c1688913001e 0x5400680c1011e 0x65c08740c38282)))) (q (q (q (w 0x442c88bed0206 0x1474145804d0186 0x4641b6806502ee 0x3c06a806f06b2) (w 0x23c06982d11226 0x5400681410182 0x354069828b170e 0x540608141011e)) (q (w 0x30404780d305b6 0x5ca007c0150282 0x23e28e804d804a 0x17a061c36d00ca) (w 0xea40b940d18606 0x171c0a6862081ab 0xcdc0b7410f8dbe 0x30e1d480c28227))) (q (q (w 0x1414278854d0dad 0x30c36c827d09a6 0x42c08983ad010e 0x6c41cf82e10752) (w 0xf7c18a805f0026 0x1474045802f07ba 0x36c1b6806502ee 0x5400781410182)) (q (w 0x1b62009c00d1226 0x1474026851d0702 0x352061c36d00ca 0x147448980d585fe) (w 0x65c07f836d00ca 0xb04170821f0206 0xdb40a08073093a 0xfdc0bb8913005e))))) (q (q (q (q (w 0x36e00680150026 0x23a061c3a90185 0x30c0bb408f8752 0xd6c0bb40c3801a) (w 0xa0c26c836d00ca 0x1b207fc00d1226 0x3344492806d80f2 0x1b42df40798402)) (q (w 0x14dc03c814d19ea 0x30c1fb80ff0402 0x244c00a801300de 0xca461a4013801a) (w 0x6cc0d380130702 0x244c06186150506 0xdb403281770a3a 0x4e06d800d002a))) (q (q (w 0x22ec0c88217087d 0x1940bb851d0cea 0x40c111861506da 0x244c00a80db0026) (w 0x23c0bb406d801a 0x1b41b68065001a 0x4c08182230c2a 0x34489801501b6)) (q (w 0x5dc28e80d48027 0xa2c039836d00ca 0x940178913002a 0x210a036c013001a) (w 0x14740b982010052 0x3041b6806502ee 0x2382037c00d00da 0x1bc14c86d70e1e)))) (q (q (q (w 0x1be03686d9001a 0x1ddc081821f1175 0x18c14f86d50336 0xdb403287ff00c2) (w 0xa2c039806d0b72 0x4c067800d005e 0x1a6a017c015001e 0x135426b86d5053e)) (q (w 0x1b436c802f00de 0x3c00a8013019e 0x18e2006c00d021e 0x3600a800d0282) (w 0xada007c2d702e5 0xf1436c40138052 0xbe00f807c802b 0x50414b862d08f5))) (q (q (w 0x16fc43e807280c3 0x2c40a682bd05fe 0x216c66480610c32 0xa5c2fe4061806a) (w 0x177c0a581510c32 0x2d2030ccc900c2 0xd5c37c40638096 0x22c036c1b90d46)) (q (w 0x1dc040806301a6 0x341b6873f00c2 0x3004145822b0012 0x1be0a082c1057e) (w 0x10441d3892d0d8d 0x25418b805f0766 0x340418a0b00c6 0x300411582bd06da)))))))) (q (q (q (q (q (q (w 0x2441f182c1057e 0xe406e80d3077a 0x1bc08b8111021a 0xb04600828b0012) (w 0xbaa01cc141057e 0x300414482e1044e 0x1cfc0308141006e 0xe443e800d06da)) (q (w 0x18e03187e8806f 0x18641ba825b06f1 0x18c069885100d2 0x9e013836d0cc6) (w 0xdb406b80eb0169 0x9c1ab86a280c7 0x48c03183e300ea 0x300404486f90326))) (q (q (w 0x1840a089ad05c2 0x21f4006836d0e7e 0xba013c0370072 0x64c09184170c92) (w 0x1bf41f280370282 0x3004114800d0106 0xe443e80270512 0x32c0368080805f)) (q (w 0x3004114802f0116 0x1840a080270512 0x21f4006836d0e7e 0x177a013c0370072) (w 0x1cfc030802706ee 0x184026800d06da 0x9e006836d0e7e 0xd5c351840705d5)))) (q (q (q (w 0xdb439f80610df2 0x192c0a985bf001a 0x1a8a013c0270bfa 0xf9404986b712de) (w 0x18b442d86fd0df2 0x11241b6834902be 0x1b1c12085fd083a 0xbe0af80270c5a)) (q (w 0xe1435180591951 0x16fc01384050892 0xec09e402f805e 0x57c31c403780ba) (w 0x1361f286fc8073 0xbc01c805d8d6e 0x1861b68348805f 0x1a629e806382e6))) (q (q (w 0xa7c26d406d8ec6 0x1a8a034c06900da 0x9c37c81ad164e 0x1a603483e30802) (w 0x1a437783ab0df1 0x1a8a034c53d0dfa 0x216c1b280590266 0x18640b9806d804e)) (q (w 0x1be40348061005e 0x1bba037c6ef1056 0x2c2bf40758602 0x104481829d0b7e) (w 0x101408283e3007a 0xd9402c86a30706 0x1d442d84dd018e 0x1864013806f0206))))) (q (q (q (q (w 0x1be40348061005e 0x19a005c6ef1056 0x1bbc415800b049a 0x1a4030836d08ba) (w 0x93402c84f08017 0x316c016406f86da 0xbc30c802709b6 0x18c03786c70016)) (q (w 0x18e664867b00d2 0x74c4f480c70f09 0x155c26e806d0206 0x18c37c802f0c32) (w 0x1a8a031c06906ca 0x1be403080590126 0xf8c015406380c6 0x18c42d840b053e))) (q (q (w 0x2e03080270016 0x1b1c01389910dfd 0xae00586b7009a 0x2c35b80270b0d) (w 0xdb4331802f0c32 0x198c38e867a80c7 0x1adc017861906da 0x15ec19c40698016)) (q (w 0x6840fd80050002 0x161c073817304c6 0x1adc0528061004e 0xbc30c853d0016) (w 0x198c33d82310c5e 0x9c52a806906da 0xdb4331800b0d6e 0x98a000c02f0c32)))) (q (q (q (w 0x2c02e4005800a 0x112202ec0270892 0xaf41524061804e 0x105c21285fd02ca) (w 0x1bfc03180df00ba 0x47a000c36d0002 0xaf407a82a70036 0x88c170401b82ca)) (q (w 0xcc600405d8516 0x104a019c16500ba 0x176081877f0412 0x47408f80890066) (w 0x2c35b80a5004e 0xbc30c836d0cc6 0x105c21285fd02ca 0x9c02e40338056))) (q (q (w 0x17620b86b7014a 0x88c45d8bb5010d 0xb0415f8c0100ba 0x18641b686630066) (w 0x17f400d800b005e 0xac0008417084a 0x1adc05280270426 0x18641b686630016)) (q (w 0x13403086ff005e 0x177a000c00b0d6e 0x1be2000c00104ce 0x1a8c0008027164e) (w 0x6e09f827e8017 0x112465480590015 0x6a000c001004e 0x1dfc2e9400b84f6)))))) (q (q (q (q (q (w 0xae0e381028037 0x40a017c1950dbd 0x1e0436640338f72 0x1764928172809b) (w 0xec2030c27b1019 0x10d2031c3c712fe 0xbc3604069901e 0x1a60348612805f)) (q (w 0x1b61b6821f02f1 0x1be0c5835d0af9 0x1ae41f284d30df9 0x1de4cb863a80eb) (w 0x5ca03ccad3136d 0x134340407d9376 0x9442ff404d814a 0x5600a86d48103))) (q (q (w 0x1952043c34d0105 0x1aa2001c0a50006 0x1a62044ca6d0ef6 0x106c1b0408b85a6) (w 0x23e2ab865b0cd6 0x24405280290105 0x2c605a80d6812b 0x562060c9970105)) (q (w 0x24c36c40c3860a 0xa7c2f940cb8d36 0xa7c04140cf87c6 0x356135802c81a7) (w 0x2ba06bc281053d 0x36e02a80bf005a 0xc206ec00d07e1 0x108c2864031871a)))) (q (q (q (w 0x63c08140eb86fe 0x3fe20b8a5281eb 0x352085c213037d 0xc141fb818501be) (w 0xe94028410d853e 0x1dec04487028223 0xd8c1f581088113 0x412075c0eb07de)) (q (w 0x1aa42e28167070a 0x199c10981c0820b 0xa7c1b289630122 0x45e024812c8213) (w 0x5ca08cc1150105 0x14740fc411b99e6 0x244109411d8ed6 0x48e3b183a2823f))) (q (q (w 0x1aba099c20b0b8d 0x29408c40ab8156 0x2b7443741198122 0x6e43fd805e826f) (w 0x4e63b6817280bf 0x4fe53684170655 0x104a0aac86f0106 0x3cc0894157942a)) (q (w 0x44e0fc831e81e7 0x1be0d0816d00dd 0x5662028991079d 0x89c0b3c181041d) (w 0x171401e80490206 0x2dcc4f0836918f6 0x25c37e85e5064e 0x348c1c1812b012a))))) (q (q (q (q (w 0x14743de8cbb1a1e 0x5b61fe836d0a1e 0x19620b7c2990205 0xdb40e541798f02) (w 0xc9c3d5866a82f7 0x2443b580290cc6 0x195432c865b02f6 0x5cc1b6816d0f4a)) (q (w 0x5b61b6816d1a26 0xdb4157417b82c6 0xf741cc80788303 0xdb41c386590b22) (w 0x60429080830d66 0x196c32c87a50ca2 0x1e61b6816d02f6 0xf741ef83a101a1))) (q (q (w 0x112420b88fe81a3 0xd9425e83e30532 0x2444687416d8122 0x40c02483d70a1e) (w 0x4c04a836d02da 0x1e41b283e105f6 0x244052808301de 0x19bc3de821882db)) (q (w 0x294041801302da 0x5b6077836d0122 0xa640bdc3c7031d 0x41411381708307) (w 0x5cc08e876b06ca 0xffc03c818306da 0x3322082c16d01de 0x3bc08283ff02f6)))) (q (q (w 0x5ca082c16d00f2 0xdb408287bd04da 0x39c0378262820b 0x1be29182310f76) (w 0x39e1b681050c99 0x41407381f90871 0x58a03cc36d00f2 0x1012073c07900b2)) (q (w 0x41612d812f0c7e 0x16ec1c3829f05d1 0x39e03c836d01ce 0xdb468982d91999) (w 0x2db 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704342625),(1,4766908536861892264854642502131735),(2,4353679326864226770951),(3,126452025442351),(5,70726698891498369059069974),(6,1761313),(7,126452025376823),(8,995415378846400626),(9,1040449721489907826),(10,126452025442400),(11,10604486807),(12,102262501171310),(13,62265287732038586954088470),(18,79172287078433),(19,128649974784033),(20,1058472920454709362),(21,12550774830),(22,1040449725315358862),(23,119854687174752),(24,13893214353),(25,1058448728111824942),(26,15704957051),(27,950373332574011551),(28,14429708441),(29,14161666199),(38,65893319898272497706205215),(40,8671010161618616500338),(41,65892213201728762660192288),(44,1794255),(46,981871588105109534),(47,7933054828629254611086),(48,4464503909245218185241),(49,4766938221730504733202942062174230),(50,12214255649),(51,128657491148910),(52,69520835398016119452450841),(53,7822351841238105399441),(54,129208052736173),(55,2332729662021641504676528798220294),(56,12416549017),(57,12081004712),(58,8634040057845733072983),(59,579421828938295995913197584415),(60,8523323605839014789151),(61,7986405406),(62,1035930177064845370),(64,128653330341916),(65,1753174),(66,8486322012607902048303),(67,117655932354615),(68,927794855726997536),(69,119860592861262),(70,118210050277488),(71,55010220379520991393742874),(73,67078129066063),(74,8671010108833265868823),(76,981868289570226200),(77,6604479378817808588825),(80,67077122220111),(83,8670811987840037240947),(84,102262299803706),(85,129208052736111),(86,4169428084752130891790),(88,534854781291855223646099546260),(91,4442367672172428807261992662589454),(92,558499686014115872),(93,7919788142),(94,1058472919448469618),(95,1040449725315334286),(96,7895616323553063075871),(97,571993285587427803139313762335),(98,986402131404865678),(99,12081045679),(100,118208171548817),(101,113257885909088),(102,66196436950026726450782222),(103,1040445325859037242),(104,8523382169133892862102),(105,127008090218582),(106,69823399115025767599431706),(107,127008761372879),(108,12685107368),(109,69823399115041720115642513),(110,100063746310177),(113,1035927978041524320),(114,67077927714871),(115,8523233494813804593183),(117,123315045831701140211359776),(118,113257885909039),(119,102262299803703),(121,120410282197149),(122,129207784661038),(127,129207314391133),(129,1425454),(130,571990863640075441368765554710),(131,129204428857489),(132,571994494771501847447356047391),(133,66196141545404270488313878),(134,581901642010853766051817324575),(135,86871083286561),(136,71032915284526946693070962),(137,69521315121467672371249206),(138,986406526230118514),(139,355810211233259546),(140,8080367521303252688919),(141,837769594437222458),(142,986388382073413746),(143,698140961880145951),(144,118208171557017),(145,128658296455283),(149,17594266632214),(150,17594266632206),(151,17594266599438),(152,17044175241230),(153,7895855050070260572192),(154,1058472368484507807),(155,62266394869985119838847008),(156,126456052007022),(159,581898015085366054331448156192),(161,963800558974787598),(162,8486344543255389225080),(164,8117414157133615939729),(167,67077591719966),(170,4766908511169561956139437757423648),(171,1058470171944501402),(172,8043708226386589843488),(177,119854485848119),(179,6494042130202483630222),(181,7600878292671528353824),(182,8523328109439515246646),(183,15704260654),(185,8188248174),(186,68727396507755),(187,86871083253793),(188,65893172049582187274821654),(190,981884782043316257),(192,981886981267898422),(193,1040451922190811232),(198,8633913982896099409950),(202,68727396483163),(204,55616786528941771532173456),(207,15436021871),(209,7600617066851046457376),(210,8486430111096808144983),(214,1040455773166624883),(215,1035941726299537454),(223,8080583716078418067488),(225,194621209362531),(226,129208053096635),(228,6862900429039982198814),(232,1058466322848104590),(234,5755947167478973161531),(237,1058472920589369458),(238,102816082641057),(239,963800558974787610),(240,8486470663288825045145),(241,120409074057373),(242,1058472368820052110),(243,128653062004760),(244,36574249231378683204657183),(245,86871888822305),(246,932347938948333688),(247,1277980),(248,8255373403),(249,12483256440),(250,119856968982552),(252,986406528108871734),(254,8671005662968670707854),(255,8671010166568365187224),(256,1007731),(257,495421800352890894),(258,15772434607),(259,120408268603551),(270,128656685883470),(272,6899870500373311791134),(274,1053929182143037470),(278,8633913983445318238263),(281,15436406921),(282,1053968770467840118),(283,8670956121173276180594),(284,102816485367922),(285,129206845038737),(290,85769960300575),(292,8634112167668318134343),(294,8338914727845095194738),(295,6936818046562150465651),(303,981897975914307677),(305,531454995955236886),(306,8486430117692468551751),(308,1058459723429658766),(309,78617229123610),(310,113262180917326),(311,7600896314768699547663),(312,1053962173397516384),(313,113257550340207),(315,1017933376915914866),(316,6161892629037869097010),(319,15704932475),(322,69521277962247903201845262),(323,1053944575305826400),(326,102262501130336),(328,4464575989931483717654),(331,12550660253),(332,15704907872),(333,963870386419859479),(335,127008090284239),(336,4464575984431777832985),(340,797233351915683870),(346,67078330368087),(354,7896026206101379940494),(356,129208119943282),(357,67078128984111),(358,2914833287466285522966),(359,124259512541298),(366,8188182624),(367,68727396483179),(369,1058472919918043250),(370,981897980948168800),(371,86871888494625),(376,119860592762970),(378,8043492068447883051041),(379,14362312793),(380,927828392845164574),(382,711652310518538270),(383,12550774941),(388,508950743660150798),(389,128658296488054),(390,2393599185239316608915135606816799),(391,8486434619096562925727),(392,119303521927200),(393,684608722521784352),(398,1058472920589344882),(399,1035945574254198894),(401,8043483061249635000408),(406,102262031114298),(408,8634058124470977789978),(409,36574359992890324420911129),(414,711647913478725665),(417,986405979695562867),(419,1058470167984726170),(422,67077591982135),(423,126455515136118),(425,436866758121570326),(427,549504033309335631),(431,224852409729030),(432,302090920856209824533436432410),(434,120410953375858),(435,15772016785),(438,183),(440,113812742340767),(448,67078129066031),(451,119309226369078),(455,15089702383366206349318),(457,391830761847857166),(458,309520677302424758491462107183),(459,544983387358937113),(461,711647914283884559),(462,7489927596308643373082),(463,842269898684211353),(468,837756401774190625),(470,119860996235379),(475,562982392370028573),(476,508933149326360590),(479,63229301317719),(481,68727396458543),(482,67078129066087),(483,129208120270962),(485,67078129016879),(488,531473140380385302),(489,531472590289027094),(491,67078128787503),(499,100063746351214),(500,1035941172181123119),(502,927843786007953466),(504,117659958984814),(510,119859250643054),(512,15705333875),(513,549489738181656602),(514,53332220182560),(517,128656685875318),(518,8523413693780991590574),(519,124808731189362),(532,124259042738290),(534,12214788211),(535,508960090112655377),(540,117661570089014),(548,53332488683552),(551,8043429002110180794399),(553,126458467835994),(556,12550791327),(558,15705358563),(561,16443482301),(562,842273197621723251),(564,3210089279036695240729),(570,927828391099752463),(572,64878568759355),(576,8375573975480476172391),(580,1099002568590942322),(586,66528306159728),(593,563014832191529019),(596,120410953048178),(597,36876296263881447094837295),(600,563003285104230429),(603,119309226336310),(611,8486484158691322740766),(612,981870487184015392),(613,14362304627),(616,15906472108),(621,15705161839),(627,309521584070648515997811310680),(629,562999985160208413),(631,968391028141899890),(632,124808395112559),(639,1058472919582457970),(640,927828392308236318),(641,86869069914142),(642,124806247628911),(643,14630715485),(647,974944),(649,12483256435),(651,102262836715616),(653,837756400364838942),(655,927828391167139870),(659,1035930181091385402),(663,64878568890427),(670,15704481907),(677,10738720918),(684,6936818044912748806259),(690,11677851755),(700,113811198918822),(705,113810192195741),(706,129207314825403),(707,391843406298734618),(712,14630740083),(715,1053962173397565454),(716,563003285641101341),(717,65894058065251029718654998),(726,463901001544753174),(749,102816485163122),(753,102816485294194),(761,117660227149882),(775,129208119844978),(790,120407261962385),(797,128657491091546),(803,119303521828896),(811,126458199982199),(814,111613048217770),(831,563003285641076761),(843,981886981669904411),(854,4612194978517702271008),(855,15436726383),(860,14362214489),(861,4612231017210728374301),(880,846776247560437913),(884,981870486713802783),(904,508960089509019718),(908,4464621029226963206169),(909,15436464239),(912,126454038577241),(913,10201464921),(915,1058459725644046478),(916,1058459725644292241),(917,64878904459323),(920,126458467934310),(922,1035907085978312785),(924,1058442131310518414),(935,508960090381090833),(937,1058448728514674830),(942,8080642294215360282803),(944,981886980864598043),(945,15705358447),(946,927828394320977935),(949,14362787959),(950,15436529783),(959,355810211233259542),(966,129204361674911),(967,102266998014131),(970,129207784562863),(975,12215115830),(977,14631256187),(978,8043618185727237677083),(985,15704481912),(990,113261912449102),(993,117659958714422),(995,986400482137440410),(996,113812004143263),(1005,100066162303006),(1009,1035946125889749142),(1016,1062978718233223343),(1020,981888633891168346),(1023,13825605713),(1026,128653464559646),(1027,119857371389982),(1040,981870487116439579),(1047,977394931881607310),(1048,15704899695),(1049,7449870383),(1051,128654538301536),(1052,14631010397),(1057,15436046432),(1059,120406858686539),(1060,126456320450662),(1064,113810125013137),(1065,8486484158686758821927),(1069,15705260155),(1070,1053921486031511568),(1072,128652525133840),(1078,455616342022563348727372882056),(1080,963836847220981792),(1081,4612231017210325721117),(1082,981886983012835344),(1086,103365435662481),(1093,990912328639144095),(1094,4464643554371321651225),(1097,15772434587),(1098,128655075270710),(1102,15772434575),(1105,120409073991837),(1113,120410617757855),(1115,113810125045910),(1118,1040449725315416223),(1122,4169428079254035619857),(1126,129207784661199),(1128,986391134678106271),(1132,1040418382992457758),(1140,8486484158688973414439),(1141,8043600154838469697559),(1146,2914833287466285522969),(1147,113257751445536),(1152,129205234262173),(1161,86871888756769),(1163,87971601793169),(1164,8043428996612623147089),(1167,102815948423322),(1168,981897974974750798),(1169,8043600124601765904416),(1170,119857371635742),(1172,102265185591326),(1173,15436054639),(1174,517963990832963606),(1181,3579060206901097914393),(1183,102264782938136),(1185,102264246067216),(1191,128655343607866),(1192,702645112874147868),(1193,309521584070648515997811302488),(1194,4612167953620597465117),(1198,4464643547774855872537),(1199,8043343427669947252768),(1202,129206509420719),(1203,1058472920455176367),(1204,309521584070639497802768932919),(1210,986376289995956366),(1217,950307905725718559),(1218,124806650757288),(1224,563003285842886688),(1236,4464621029226963197977),(1244,1035947773545898086),(1246,15435948128),(1247,1040418383730794526),(1268,120410617757883),(1271,128655343706208),(1274,7896026206651471315096),(1285,103916332564659),(1300,13825335403),(1301,128655343706218),(1308,698105774689484831),(1322,391843406298734606),(1326,129207784521915),(1334,508960090381475872),(1348,124807925784691),(1355,103366643761295),(1360,7342335626572550955106),(1375,8375353294700285845542),(1391,8375664084311025746090),(1401,102816485294234),(1404,12214255646),(1408,113261912383542),(1409,126457662529583),(1410,4612185971318447603792),(1421,1058449279075877039),(1426,711654512695975969),(1427,508960090113040416),(1438,113256207884305),(1451,986391685037899935),(1455,119857237205085),(1471,36574359983911165934452774),(1476,981871586695684126),(1481,1040455772025569327),(1484,7600878300365559554063),(1486,86871888592929),(1488,14362542169),(1491,1058472916629209118),(1494,1058445978594369566),(1497,35667112144808293027143702),(1519,37783396492999086157029405),(1524,5571448188348534546502),(1529,127005338452137),(1533,126452159619177),(1535,96768768606367),(1541,8486430115490425069607),(1562,15704481888),(1563,14630740064),(1567,13825335343),(1571,128656685785135),(1581,644064778452729887),(1587,1058470169864003759),(1590,65889999335705049120899103),(1600,53198971783200660266270860),(1603,12483256432),(1613,55616823422429918951276689),(1615,15704481904),(1617,14630740080),(1619,36876591447815424607707186),(1625,126456051982451),(1629,119858982215770),(1636,15704998011),(1637,12483256427),(1639,12214829175),(1640,128653464657950),(1643,99517682008208),(1649,981886983952359454),(1656,7600770206280807202849),(1658,119856432111632),(1673,981886985562972214),(1680,927825092632322126),(1683,837753100084912186),(1716,4612194984014521950225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x39c0b6836d07e1 0x316c32c417180f2 0x2440b881f9017e 0xdb432880e700f2) (w 0x10141be80c2817f 0x5e2061c29f07c6 0x5b405f83f103f2 0xdb432880e700f2)) (q (w 0x5b62978000817f 0x161c01e80df03a2 0x20c05f807914aa 0x33220b8c36d0ed6) (w 0x33c0b9810b0676 0xdb43b5807902e2 0x5c605f8083014a 0x27bc36b81c30955))) (q (q (w 0xe3c0e883250b3a 0xf402280df018a 0x40c3158a550b0e 0x2fc03c84730306) (w 0x19d40b8808301ce 0x5b4143404582e2 0x39c1b6824d078e 0x4242878675008a)) (q (w 0x1160738079008a 0x29403c83e50209 0x1b3436080bf018b 0xdb43b5804508f2) (w 0x31404141058106 0x19d40828681017e 0xc7405e40bf820a 0x2f6182829f10b6)))) (q (q (q (w 0x39c02280bf02e6 0x30c65d40c580f2 0x2fc062850f06da 0x2f408d8079008a) (w 0x1e41b68045017e 0xdb432d404581ce 0x2f614c883680f3 0x8c452a81fb04c5)) (q (w 0xdb42728655014a 0xdb421c40bf8aba 0x1403785868187 0x8c423980c594aa) (w 0x16405f855d014a 0x20c02c80c3008a 0x19442f9830c817f 0x15741b680bf0cde))) (q (q (w 0x2fe0418059008a 0x1b62061c36d1601 0x1ba073c69b09ae 0x15740528231000a) (w 0x30c61f8a550b0e 0x11cc05f86750106 0x3d2002c059008a 0x1be26d8c3f09e2)) (q (w 0x1aec27380ff03dd 0x1bc26d86a50d56 0x2fe022805911ee 0x1b94382835f01d5) (w 0x28c05f84d70c62 0x23dc1b68b01013e 0xd4a04fc04500b2 0x3ac0978047071e))))) (q (q (q (q (w 0x135c31886e50e0a 0x16447b809f017e 0xbb40794047808a 0xedc0f7801701a2) (w 0x8c409286ab013f 0x28e1f1836d1602 0x28c26b809f0e09 0x14118804707c6)) (q (w 0x164580812500de 0x19ba002c36d008a 0x1140028047865a 0x11402c80e700b2) (w 0xdb43e18922800b 0x1b240f48702813f 0x8c405280c48147 0x20c04f80a309b2))) (q (q (w 0x3542f040a38aba 0x2fe3b087030666 0x2fc26c89650205 0xc140d684b70802) (w 0x11cc1b680a3053e 0x28e00280450aba 0x19f405fc9530d05 0x28c3408673019e)) (q (w 0x27a051c005008a 0x1d842c3409f800a 0x30e041810309b2 0x27c06182e300ed) (w 0x28c02280050106 0x36c02d882e80ef 0xa7c18280d70a0a 0x114092836d00ee)))) (q (q (q (w 0x1e54081405b8146 0x19f403bc3c709b2 0x114051805b129e 0x19643d2808e80b7) (w 0x23e022836d0caa 0xd8435284e70d55 0x3a42ab88f704be 0x14022805b05e2)) (q (w 0x1361f2804c813f 0xe641ee801703a9 0xd8435486ab0806 0xf8c026808304be) (w 0x155c09280e9013e 0x11402d82f1011e 0x16c0228047000a 0x195404a859a809b))) (q (q (w 0x20a047c4e5188e 0x13c410240958112 0x134047810309b6 0x14022836d00b6) (w 0x40c26c86d9009b 0x20cc081405b808a 0x253c0d680c0811f 0x20a04fc63b0802)) (q (w 0x27c02d8c6d12ce 0x114002804d00f2 0x20a03cc04d0cea 0x14026865b18da) (w 0xf1c14c400586da 0x13402d800501ae 0x16026867500f2 0x114002804d01cd)))))) (q (q (q (q (q (w 0x1160068086800b 0x1361b680dd0009 0x1202dc5290e55 0x24b203cc36d02fa) (w 0x1e426c86c90d72 0xdb403280a500b2 0x40c002800d0106 0xdb402d8064810f)) (q (w 0x24b202dc00d0106 0x29431d829900ea 0xdb4032800d0106 0x1cc3fc86e080eb) (w 0x15439c82110322 0x1b0401282f5044e 0xe74259409f8282 0x154394873909a2))) (q (q (w 0x43a051c00d0106 0x494051817712d2 0x20c2c8807501d2 0x27c1b68065001a) (w 0x2e72051c075024a 0x28c374824503aa 0x2fc33a40a3824a 0x1a0433980cf0cfa)) (q (w 0x49404f86e8817f 0x1d40518451194e 0x14a403c80bf0462 0x14032800d0106) (w 0x1642c8808706da 0x14a461f801880eb 0x34041836d00ca 0x2a200cc075000a)))) (q (q (q (w 0x9202dc00500b6 0x16c07384db06ce 0x640818075000a 0x159401388368033) (w 0x9e01386d680b7 0x13403ac5451455 0x19429483fc80f3 0x14006808306da)) (q (w 0x2c204fc059010f 0x9dc11e878f0496 0x942f0803103b6 0x20c404784d90296) (w 0x4941b681030a0a 0x64002800d0282 0x89c0b385e08063 0x94269808100aa))) (q (q (w 0xa6401381470296 0x16404f80310c1e 0x10a2018c019000a 0xdb403282f71306) (w 0x64002800d0106 0x1408880dd0a76 0xdb400c8079078e 0xd9c0814079810e)) (q (w 0x39c26d8c3f004a 0xc6002803100f2 0x1402d8cc90099 0xf1c1a08156809b) (w 0x6402683c71126 0x19f426c80868033 0x6601880190206 0x20c29481750cf5))))) (q (q (q (q (w 0x1a0c33e836d00ca 0x41c002800d0062 0x5342d88019044e 0x1600280310cea) (w 0x4e2000c0010dad 0x1d400280198ec6 0x3418f403186da 0x1d6659872a809b)) (q (w 0x1403cc36d0271 0x20601880050156 0x49408a801703dd 0xbdc02c81a2802f) (w 0x1e8c06f80170e0a 0x384040853b0a82 0x21e0028842802f 0xf8200bc081002e))) (q (q (w 0x15542ab80911542 0x2fec095808f86ca 0x9342288849190e 0x1e8c0ef800506da) (w 0x20c02c8136813f 0x196c32c81f90cd2 0x151c29d8017013e 0x5e1b680810a82)) (q (w 0x3a040cc0b04c5 0x1c9c02f409f8e36 0x1400b809e80bf 0x1438d8074813f) (w 0x14089407586da 0x1db40c040a386da 0x1438d80750146 0x1d61b6809f002e)))) (q (q (q (w 0x4a408c88530405 0x9bc097409f81be 0x202051c125046e 0x20c02c8a550092) (w 0xa4c06f85550146 0x15042a38295013e 0x2042d689b88103 0x15041498295013e)) (q (w 0x1643f140818a8e 0x20c048800506ca 0x45c34c409f814a 0xfc02f88748147) (w 0x13bc051812d007a 0x294041809f11d6 0x2042a385410122 0x5c081871b00ea))) (q (q (w 0x4ac1b680050062 0x40c018836d0102 0x1d400280170e36 0x1954001877e80bf) (w 0x344c0fc808300b2 0x40c03a854100be 0xe018836d002e 0x14001836d0099)) (q (w 0x13602a81fc802f 0x1400b80250d5e 0xd3c001800d0062 0xdb4001800d0cae) (w 0x1432b8015000a 0x17e1b68003001a 0x1fc1be8b051255 0x8440cf83e50466))))))) (q (q (q (q (q (q (w 0x1c6c229822700aa 0x50400b80250d5e 0xc0068083000a 0x1432b801500be) (w 0x5e1b68003001a 0x9b202fc0050ded 0x49c0068083015a 0x1540e8869680eb)) (q (w 0x17c1d48c8700ea 0x5c29d8031024a 0x212202fc00301be 0x1402f81030b5a) (w 0x1940068083014a 0x5c149800306da 0xf4202fc017010e 0x1b3c02683e504ca))) (q (q (w 0x195c09283a903e6 0x1940068083014a 0x14421800506da 0x1d60fe87a2809b) (w 0x494098803d04de 0x3404180a5000a 0x40c02f836d00ca 0x5c2a3853b009a)) (q (w 0x1f2001c0310006 0xc1b680050a4e 0x934228808e802f 0x1643d140318f46) (w 0x5a02fc017009b 0x20c018807d8a26 0x122c1b68651014a 0x1a0400286790cfa)))) (q (q (q (w 0x1e8a018c003002e 0x17c3378675027e 0x2eca03fc003002e 0x1f403f80830be6) (w 0x149c02f866f0062 0x19e433e867506da 0x5c6648003000a 0x17e55f88cc8063)) (q (w 0x34002805500e9 0xc33a814d0b62 0x17c3d14055802e 0x149c02a81030312) (w 0x19e433e848b0aae 0xdb43288681000a 0x15600b80030062 0x19e402a82910cdd))) (q (q (w 0x20c0528681000a 0xc41b68651001a 0x8f2001c0030cea 0xdb4001827f006a) (w 0x1603d8003802e 0xf8c1f280d30c2d 0x188440384e709aa 0x184c281861f0c36)) (q (w 0x13400281730006 0x160c0f7401780b2 0x1c1433e870310e6 0x4d438d40318d92) (w 0x2a244b2405586da 0xdc02882050f1a 0x214466b82e0806f 0xec3c7823d1416))))) (q (q (q (q (w 0x22f41e3805104ee 0xdc08184d90062 0x140b9836d00aa 0xc600b8059009a) (w 0xbec04186b917d1 0x15c1b888bd027a 0x4418876309a6 0x5cc00b8031017a)) (q (w 0x2be200bc04d000a 0x19aa018c36d0006 0x5c57c404d832a 0x72200bc00306da) (w 0xd1a02ac5230006 0x224c1a3405781f2 0xc28d82f880bf 0x81c08140758a46))) (q (q (w 0x1d40778c3f00fb 0x145c065407f802e 0x3e41a083428103 0x23e03f8162810f) (w 0x40c2a582790f19 0x23c0238c3f0462 0x148c03f859105f2 0x2e2023c003002e)) (q (w 0x248428383e502b2 0x102a03fc0830112 0x11c29e8523002e 0x5cc0aa8ce2808f) (w 0x18341b68bad0a02 0x187c001851f0c36 0xc02380170c26 0x21c41b281e0811f)))) (q (q (q (w 0x21241c189a9127e 0x9b43d181f3190e 0x3c0478047002e 0x17a007c00f1086) (w 0x11c007809f878e 0x13c402f400f811e 0x11c007808f002e 0x11e001814e801f)) (q (w 0x1ec17c405f89b6 0x332400b805e811f 0x1ab432c400f801e 0xdb40078af8802f) (w 0x59417e400f8006 0x2e2430f81d509ce 0x16430880550c42 0xc30586130c36))) (q (q (w 0x10942734055801e 0x17e33e86830d02 0x14a051c0530645 0x349c02f40a99742) (w 0xf8c14f872080bf 0x2a426a80530157 0x21cc364405382c6 0x17c02987030e0a)) (q (w 0x57c02c816303de 0x3c02a815b02c2 0x1b0427586de80a7 0x19d42fb823100b2) (w 0x3c02a815b00a6 0x16c4693842e80a7 0x2f40b940558cfa 0x1d6029807480bf)))))) (q (q (q (q (q (w 0x2a669080930e45 0x14c435d827b0bcd 0x9cc0f780a911ee 0x144c1f680ef0a46) (w 0x1d40ad815f0a46 0x148c0408053001e 0x254438c405380a6 0x1d62e485fb0c06)) (q (w 0x186c30b89290789 0x24fa040c00300f6 0x5cc42481f31352 0x1c14391867e8153) (w 0x56c05485e10bfe 0x1ec007808102be 0x2cf420240a98006 0x24fc4a188cd07e6))) (q (q (w 0x5840b987a303e6 0x2a45d383c702be 0xc03d8053001e 0x1d425886f68153) (w 0x1c8c2cc407589aa 0x1d2056c5ff0e0a 0x1d605684d50e6a 0x1364056c2050205)) (q (w 0x12c438240b1878e 0x28a058c1ef0162 0x1ffc06b88cd1742 0x56c03a83c70162) (w 0x2a4281815f02c2 0x1d6029800f0006 0xa344de807701cd 0x14c03a86d9000a)))) (q (q (q (w 0xc03d818d000b 0x5cc2a2805480eb 0x3c03a815f02c2 0xc03d80050002) (w 0x56c5af831280ab 0x136c281805902be 0x3c001805509a6 0x3e002800100a6)) (q (w 0x3c30980bd0459 0x2a002c003000a 0x2ac5d0400f813a 0x156113810280a7) (w 0x40a03ac1d70205 0x74c0814077841a 0x28e0fb871a813b 0x20c2054c2230205))) (q (q (w 0x1fc408140ab83ee 0x2e623281028163 0x40a05ec1f70819 0x1d4c08140bf818e) (w 0x30e5ff81028183 0x40a062cadf0205 0x319c08140c783ba 0x34658d8102819f)) (q (w 0x40a069c2210205 0x116408140d58af2 0x36e0f2810281af 0x40a070c1f70349) (w 0x7b408140e9828a 0x3be09a810281d7 0x40a079c2a90205 0x1b408140f597e6))))) (q (q (q (q (w 0x16e0fb805a80db 0x40a07cc30f0205 0x340414037806e 0x2041b680ee81ff) (w 0x28c02c83fc81df 0x1407f852901de 0x40e357834c81df 0x18b2082c3570d41)) (q (w 0x41e04080050282 0x250a03ec14100f9 0x40c643826d118a 0x414378407d80fa) (w 0x1f2081c6d51092 0x20400280ff020e 0x3fc294810301de 0x14a41fe80ef000a))) (q (q (w 0x3bc357800501fe 0x3fc294823480fb 0x20403e836d01f2 0x5ca040c0050282) (w 0x404084df1996 0x1407f852900fa 0x20615a85c480fb 0x3be006814113e9)) (q (w 0x186c29483570c19 0x139c07240f981fe 0x16440384a311b2 0x188449483e501f2) (w 0x182c309861b0c3e 0x1407f85290006 0x8427f400380fa 0x5044ba8341010e)))) (q (q (q (w 0x18b404040f9801a 0x204043806e8103 0x50407c81ef02a6 0x15a037c0ff001a) (w 0x39c0728057878e 0x1be000814100de 0x4037851300ad 0xc03e80050282)) (q (w 0x28a40b9405780b2 0x1407f852900b2 0x11a02bc0571996 0x142023c0570f46) (w 0x1ae4048803b125a 0x9426c88510d92 0x15c07f800d008e 0xc0028141006e))) (q (q (w 0x27a01dc36d00fa 0xec36c84d901ca 0x5041b68001006e 0x1e8c001807d000a) (w 0x154061403780ae 0x11c26f8025804a 0xdc00180050282 0x14a401b849f00be)) (q (w 0x15c3d1800501fe 0x11c61f8024806f 0xdc00180050282 0xdc02b836d05ca) (w 0xdb43cf40038062 0x9626c83be800b 0x5ca018c3810e09 0xd9405b40378156)))))))) (q (q (q (q (q (q (q (w 0x11e29083808077 0x14632a87c3164d 0xa026c04d0cb1 0x6bc0014057851e) (w 0x1be0e2800280bf 0x34a03eccb30245 0xa040cb25028e 0x20400140879146)) (q (w 0x27e05c80028103 0xa05bc2390005 0x73c00140b98572 0x34e0ec80028187) (w 0xa072c0fd0005 0x3dc00140e781f6 0x3c6078800281ef 0xa07cc2bd0005))) (q (q (w 0xa9c00140fb8546 0x40e155800281fb 0xa04ec09d0005 0x24040014105839a) (w 0x2c60588002820f 0xa088c9e90005 0x247c001411396ae 0x3060608002822b)) (q (w 0xa08bc5850005 0x364001411b8cba 0x316062800281b3 0xa063c0c70005) (w 0xa5c0014123873e 0x4a652e8002824f 0xa095c24f0005 0x33c001412d8ab2)))) (q (q (q (w 0x4be4458002819f 0xa068c0d10005 0xac00140338066 0x29e05380028057) (w 0xa098ca970005 0x178c00141358bb6 0x35e06b8002826f 0xa06dc0db0005)) (q (w 0x3a4001413d83c6 0x4fe579800281d3 0xa075c0eb0005 0x1f24001414591a2) (w 0x15e02b80f2829b 0xa079c2c90005 0xbfc001408d811a 0x1f6037807c8007))) (q (q (w 0x19920a7c6570615 0x1174167405180a2 0x53c03ec07d00de 0x211c1e9414f80de) (w 0x92451c80a50e22 0x327c61a821d19a2 0x20c32b814f112a 0x1bc02c807d029f)) (q (w 0x406080808080fb 0x1d8c04382df1739 0x195c037809d004e 0x9e1b6807d001a) (w 0x1be36f81330d55 0x9c03a885b0031 0x1f635781388033 0x48c0f7413380be))))) (q (q (q (q (w 0x120403b40a98152 0x328c39880ad0916 0x9c05f807d10b6 0x3a402f86af0eda) (w 0x244a00cc019027e 0x9ac06d407781e2 0x9c099892501be 0x1db401380670032)) (q (w 0x261205fc05f0d5e 0x52c09b81f50152 0x249403a889300da 0x40403e859110b6) (w 0x64013805f017e 0x26f442181388033 0xefc30840198032 0x17e35784c6804f))) (q (q (w 0x1b3200cc36d0031 0x35c00c406d83e2 0x10442e839a8033 0x334410e889514aa) (w 0x1d604e81028083 0x1ca03ec09d0229 0x1d405b807d01ea 0x1d600c809d013e)) (q (w 0x9a03ec0f501b1 0x255465d4027900a 0x5ba04fcccf0f7a 0xdea040c1ef0102) (w 0x4c408d80d51512 0x1f600c807d019e 0x39403a40a9813a 0x7e00f8032817f)))) (q (q (q (w 0xce01580b91309 0x2e603a8893003e 0xa6a065c3530195 0x32c04883e10332) (w 0xeb402a80c700ae 0x2c454484d105e6 0x46c0bf824b0182 0x4b407d812b0262)) (q (w 0x37c00f80b901a2 0x224c2c8842d013a 0x7e03a80a9017e 0x198c3358bdf0cb1) (w 0x7bc01385870cca 0x3ac0d6808301e2 0x27403a80df0032 0x102c05f801f0802))) (q (q (w 0x7e216801f0a7a 0x27403e80f10101 0x1da013c075003e 0x31401982e100aa) (w 0x6407a802b015a 0x7c04e80750282 0x14f4013840a803f 0x1ca00fc01f085a)) (q (w 0x6407a81370056 0x661b6801f013a 0x199432d8a6d0ca9 0x9e4108330803f) (w 0x326a00cc0d70031 0x62015c28b02d2 0x1566598033800e 0x15202bc3830611)))))) (q (q (q (q (q (w 0x2f400c40558402 0xde01b801880eb 0x2ea03bc10d03fd 0x6461f807d8a46) (w 0x2764df81728103 0xc400c40a98c42 0x50a018c2010a46 0x257a03ac40100ea)) (q (w 0xa7c36c83e300ee 0x6403e84d90286 0x178203ac0750062 0xa7c01683e3111a) (w 0xb435c8990805b 0x16436484950db2 0x6403e84d90e06 0x1d401e80310a46))) (q (q (w 0x272016c0550102 0x188400c861b09b2 0xb601680550a46 0x19ac29a842d07ad) (w 0xc601680190caa 0x14d400c83810cc9 0xa7c04185210cd6 0xb41c380550062)) (q (w 0xcfc094402d86da 0xb400684ca8063 0xb407f852102e6 0x15600c8c3f007b) (w 0x15203ac05b02e5 0x94173405580b2 0x16a012c0ff0dd2 0x9407c803d020e)))) (q (q (q (w 0x9602a802d0032 0x3fc3108535008d 0x6401680250c36 0x57402582c4804b) (w 0x29c012402d922e 0x11e07b8024807b 0xf9a01ec36d0079 0x64623853d06da)) (q (w 0x12e01280f7007a 0x405e8cb30795 0x6401e84010a7a 0x11e023804b06da) (w 0x22dc0a6815f0165 0x14f401b404b86da 0x11c0418521007a 0xa2012c02501ee))) (q (q (w 0x8740b94029815e 0x11e44a8172807b 0x3ca02ac365022d 0x12a40894077804a) (w 0x1f4231812e80fb 0xd442d875d0912 0xa8436a403584fe 0x6403ec5d90dba)) (q (w 0x2761f480188103 0x3e3d9800f03cd 0xc2053c0e701dd 0x1b72056c025078e) (w 0xdb43b5811d0212 0x16449240af804a 0x2ce1c0808c8163 0x1cc40fa82a100d9))))) (q (q (q (q (w 0x6416586f48173 0x7d447483968177 0x1dfc35440bd80da 0x18c23a8392817f) (w 0x18e0128ba70032 0x6c031877f0ca9 0xa4041829b017e 0xdb40128019174e)) (q (w 0x18e01280548053 0x2fe04e82cd0115 0x2643b68019012e 0x1db400c8b0300c6) (w 0x184a04bc36d0052 0x172c30b861f1352 0x940468029012e 0x25c0fc804c812f))) (q (q (w 0x2c0c1b680250eda 0x173a04bc0190052 0x1aa2060cb990726 0x642348c0b072e) (w 0x6e1b680190036 0x6e00d80690b95 0xa6c00d80c10c11 0xdb400c80970106)) (q (w 0xec2eb401b8052 0x6402480250d5a 0x20c0fc80168053 0x5e01280191276) (w 0x23d42f380290bb1 0x640128c47011a 0x6c00c80490286 0xa43de803c8053)))) (q (q (q (w 0x6400d8c4706da 0x199400b865a8053 0xa432a85cf0cd6 0x1f6c112401786da) (w 0x6c623836d002e 0x26c0f340178032 0xdc2aa87b304fe 0x264465d401b80ee)) (q (w 0x143c6678029815e 0x11cc029836d0036 0x1f6c054401b802e 0x1dc055836d0036) (w 0xa4023401b8032 0x6c304866b0cb6 0x11cc02980770156 0x6e00b836d0032))) (q (q (w 0x1cc403689a903e9 0x23400d884300b2 0x42a014c025002e 0x5c00c80850676) (w 0xdb414d80830036 0x6c00c80bd1742 0xee014836d0106 0x9fc0f3822f00c1)) (q (w 0xa4041803b0f66 0xca014c0170162 0xa41b6801b0eda 0x14e402c86588053) (w 0xdb4014866b002e 0xa433084e302e6 0xdb400c801b0eda 0x122c13d895c802f))))))) (q (q (q (q (q (q (w 0x1cc403681f5186e 0x155401280551946 0xd040df401b80ee 0x6c5d0801701ce) (w 0x6c04180770102 0x1dc00d80830172 0x2c3d9401b8032 0x94009809103ce)) (q (w 0x20a005c01b0aaa 0x1172007c555001e 0x6c00780350016 0x2e012801706da) (w 0x2c01280b30031 0x3e00b812500f6 0x2c00c80ad01d9 0x4e00b812500f6))) (q (q (w 0x5c073804b0139 0x2e84009807d0992 0x6403d800f0106 0x2c00b8127024a) (w 0x4e0828114801f 0x5c092807b006d 0x16da005c00f0016 0x12007c6cf1ad2)) (q (w 0x41a002c0170016 0x140f5800b81f2 0x30d40a581e6802f 0x5c02d817319a2) (w 0x19407f85290032 0x26200bc36d000a 0x7bc051808502a2 0x19407f85290032)))) (q (q (q (w 0x1400b80a7024e 0x29a00dc07706da 0x5e00b800506da 0x3fc29480750031) (w 0x216c1b6800500ca 0x52002c01b002e 0x29405f4015986e 0x22c0b940178106)) (q (w 0xa6188829e8037 0x38a016c0f70059 0x3240024033986e 0x1c0c46286a8806b) (w 0xb5464040378dea 0x454011801d00e6 0x12a4088813501fa 0x5a4012836501ca))) (q (q (w 0x4d4039401d800a 0xf601280e50077 0x2401580f910d9 0x4c01e807110fa) (w 0x9405a80e5026a 0x26002816906da 0x4643bf4013803a 0x64668821d112a)) (q (w 0x1ef200ec36d004a 0x39400e8173019a 0x30fc1b6800d06ca 0x1ffc00c876500ee) (w 0x5ca00ec0250026 0x20c00c8c3f0082 0x43a015c36d0ed6 0x743b5802b0786))))) (q (q (q (q (w 0x6403b80010026 0x18c004401386da 0x92402480568013 0x334410e8c35193e) (w 0x1db400c8b0302e6 0x4c22e82cf0106 0x261b68009004a 0x183430b88c50c35)) (q (w 0x243b28a550b56 0x38402880130032 0x6400480630106 0x48a00ec01306da) (w 0x2dc0618073042a 0xf9409e8087072a 0x5dc489833d19e2 0x20c070801d021e))) (q (q (w 0x24002802500c6 0xdb4009876d0032 0x1174167814e803b 0xdb400e80250026) (w 0x43c29b8006807b 0x74000876d007a 0xdb400c80130012 0x5cc536808a8013)) (q (w 0x64581802f1606 0x2441c836d0eda 0x1dc012808d0016 0x2c0c02f804d002e) (w 0x1dc004876d0032 0xa140b9400b86da 0x4e1b6876d0706 0x28200bc08b0089)))) (q (q (q (w 0xca00ec6f11946 0x64024801d0026 0x5c02e836d01fe 0x64581800b00ca) (w 0xdb403b80090eda 0x33d43a78ca28017 0x30fc41c8173186e 0x86c1dc40138032)) (q (w 0xdb400c8cf511d2 0x216c049801a803b 0x64623836d013e 0x234004800b0002) (w 0x23c304401b804a 0x7bc00d80948067 0x216c0198839004e 0x6e1b680090016))) (q (q (w 0x3e400281690291 0x1fc012801101e2 0x9c2008c01b0012 0x2400580110a1e) (w 0x64623836d01ba 0x46004800b10b6 0x311c2cb8195001d 0x1ab465d400f8ffe)) (q (w 0x3c2878ccf0f7a 0xdb4012802b011a 0x1d9400580010012 0x372007c0110032) (w 0x64623800f06da 0x26004800b10b6 0x2e1b68b930031 0x429482df00dd)))))) (q (q (q (q (q (w 0x103c20b889d003e 0x8c0a288b30826 0x4ec041862d0042 0x941b680e70242) (w 0x30fc004800502be 0x22461b400f8032 0xd4041876b02e6 0x20e400c8c3f06da)) (q (w 0x460048127001e 0x6e00480390009 0x216c0b9852902d5 0x3c41c8019187e) (w 0x20c0088009024e 0x4a00fc36d0036 0x6c00f80770cae 0x49c1b6800f0022))) (q (q (w 0x21840b9400f8012 0x2c07081ef02a6 0x103c176889d060e 0x8c0a287c71166) (w 0x39c09d862d0042 0x240af8025024e 0x3400c8c3f000a 0x3fc1b680650a52)) (q (w 0xdb4016400b801e 0x1dc0334011801a 0x1942948019187e 0x3c00580ff06da) (w 0x33d402182848027 0xdc2e2401b8032 0x4c00b801b056a 0x19400580110ffe)))) (q (q (q (w 0x6461f800f01fe 0x164004c00906da 0xc141fa806a8017 0xfc40028169053e) (w 0x216c00c80ab06da 0x3e005800900ee 0x13bc134811f0229 0x249411d804f01a6)) (q (w 0x2c0128009000a 0x1db400c80a302e6 0x28c017836d001e 0xdb4007876d0032) (w 0x6405180670016 0xdb4005800f0eda 0x3c4001803a8023 0x2dfc6514003804a))) (q (q (w 0x28c39888e900da 0x4e1b6876d0032 0x4c22483e50175 0x20c005800f0eda) (w 0x19a008c36d0022 0xdb43b680090062 0x28c41c801108a2 0xdb43b680150032)) (q (w 0xa007c00b001e 0x3c001c0f910fa 0x51c02e400f800a 0xdb4006876b005e) (w 0xb9c0f7801909b2 0x14001800b001e 0xa7c48c86468007 0xfc40048025011a))))) (q (q (q (w 0x216c00c80ab06da 0xa4004400f80ee 0x2ac1b683f1001e 0xb7403b885b0032) (w 0x6403b80ab10b6 0x72007c00b0006 0x249467a8ca3007e 0x3c00580030032)) (q (w 0x6405180788023 0x2007c00f0022 0x43c00c80770786 0xdb4006876b0006) (w 0x113c61b4001801e 0x2c0008007124a 0xc007800d0ed6 0x532000c36d0032))) (w 0x14004800102be 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h67 h69 h95 h96 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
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
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1154 u151 151),(R Z2297 u173 173),Z3958⟩,⟨Z405,Z1423,(R (R Z2641 u119 119) u123 123),(R Z4063 u124 124)⟩,⟨Z671,Z1778,(R (R Z2960 u123 123) u125 125),(R Z4162 u120 120)⟩,⟨(R u82 Z912 82),Z2016,Z3525,(R u82 Z912 82)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1211,Z2341,(R Z3980 u126 126)⟩,⟨Z525,(R Z1494 u95 95),Z2709,Z4108⟩,⟨Z722,(R u98 Z1841 98),(R u63 Z3030 63),Z722⟩,⟨(R u18 Z972 18),Z2091,Z3816,(R u18 Z972 18)⟩⟩,⟨⟨Z309,(R (R Z1286 u73 73) u81 81),(R u63 Z2399 63),Z4026⟩,⟨Z595,(R u96 Z1540 96),Z2755,(R Z4124 u112 112)⟩,⟨Z777,(R u69 Z1898 69),(R u63 Z3137 63),Z777⟩,⟨Z1038,(R u98 Z2160 98),(R Z3914 u120 120),Z1038⟩⟩,⟨⟨Z362,(R Z1366 u155 155),(R (R Z2539 u81 81) u97 97),Z4044⟩,⟨Z621,(R u96 (R Z1653 u95 95) 96),(R u63 Z2823 63),Z4142⟩,⟨(R u96 Z811 96),Z1961,(R u63 Z3243 63),(R u96 Z811 96)⟩,⟨(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),(R Z3936 u120 120),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z184,Z1161,Z2307,Z3964⟩,⟨Z497,(R u96 Z1432 96),Z2647,Z4083⟩,⟨Z702,(R (R Z1795 u67 67) u97 97),Z2966,(R Z4166 u126 126)⟩,⟨Z935,Z2028,Z3632,Z935⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u96 Z1222 96),Z2364,Z3995⟩,⟨Z545,(R Z1498 u125 125),(R Z2724 u181 181),(R Z4112 u124 124)⟩,⟨Z735,(R Z1874 u5 5),(R u63 Z3037 63),Z735⟩,⟨(R u82 Z998 82),(R (R Z2112 u73 73) u97 97),Z3896,(R u82 Z998 82)⟩⟩,⟨⟨Z320,(R u82 Z1319 82),(R (R Z2458 u64 64) u176 176),(R Z4030 u120 120)⟩,⟨Z604,(R u63 Z1569 63),Z2776,(R Z4129 u120 120)⟩,⟨Z782,(R u34 Z1922 34),Z3185,Z782⟩,⟨(R u69 Z1052 69),Z2180,Z3918,(R u69 Z1052 69)⟩⟩,⟨⟨Z385,Z1375,(R u34 (R u18 Z2561 18) 34),(R Z4048 u124 124)⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u64 64) u184 184),Z4148⟩,⟨(R u96 Z820 96),(R Z1982 u167 167),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u96 Z820 96)⟩,⟨(R u82 Z1108 82),Z2233,Z3940,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1180 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3971⟩,⟨Z512,Z1455,Z2655,(R Z4095 u120 120)⟩,⟨Z714,(R u98 Z1827 98),Z3001,Z714⟩,⟨Z950,(R (R Z2058 u112 112) u120 120),Z3661,Z950⟩⟩,⟨⟨(R u69 Z277 69),Z1248,(R (R Z2381 u112 112) u126 126),(R Z4009 u120 120)⟩,⟨(R (R Z560 u67 67) u73 73),Z1510,Z2745,Z4116⟩,⟨(R Z750 u143 143),Z1881,(R (R Z3094 u64 64) u188 188),(R Z750 u143 143)⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3902,(R u82 Z1008 82)⟩⟩,⟨⟨Z334,(R u82 Z1328 82),Z2488,Z4034⟩,⟨Z611,(R u128 (R u96 Z1645 96) 128),(R (R Z2805 u120 120) u126 126),(R Z4133 u112 112)⟩,⟨Z790,(R u98 Z1942 98),(R (R Z3200 u64 64) u190 190),Z790⟩,⟨(R u69 Z1059 69),(R Z2195 u171 171),Z3924,(R u69 Z1059 69)⟩⟩,⟨⟨Z395,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z4054⟩,⟨(R u69 Z652 69),(R u98 Z1737 98),Z2912,(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,Z3325,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),Z2241,Z3949,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1189,Z2331,Z3976⟩,⟨Z519,(R Z1470 u157 157),Z2683,Z4104⟩,⟨Z718,(R u98 Z1837 98),(R u63 Z3023 63),Z718⟩,⟨(R (R Z966 u67 67) u81 81),Z2064,Z3765,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z288,Z1268,(R u63 Z2392 63),Z4022⟩,⟨(R Z586 u140 140),(R u96 Z1527 96),(R (R Z2750 u119 119) u125 125),(R Z4120 u120 120)⟩,⟨(R (R Z773 u95 95) u111 111),(R u69 Z1888 69),(R u63 Z3127 63),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),(R Z3909 u112 112),(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z341 69),Z1337,Z2513,Z4040⟩,⟨Z615,(R u96 Z1649 96),(R u63 Z2815 63),(R (R Z4137 u112 112) u120 120)⟩,⟨Z805,(R u98 Z1949 98),(R u63 Z3239 63),Z805⟩,⟨(R u69 Z1069 69),Z2211,(R Z3931 u112 112),(R u69 Z1069 69)⟩⟩,⟨⟨Z401,Z1403,(R Z2616 u179 179),Z4059⟩,⟨(R u69 Z659 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2938 u185 185),(R Z4158 u120 120)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3496,(R u82 Z906 82)⟩,⟨Z1132,(R (R Z2270 u112 112) u124 124),Z3954,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1155 u151 151),(R Z2299 u173 173),(R Z3959 u124 124)⟩,⟨(R u1 Z420 1),(R u96 Z1425 96),(R (R Z2642 u119 119) u123 123),(R Z4064 u126 126)⟩,⟨Z674,Z1780,(R (R Z2961 u123 123) u125 125),(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z914 82),Z2019,Z3561,(R u82 Z914 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u96 Z1213 96),Z2343,Z3981⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),Z2719,Z4109⟩,⟨Z723,Z1850,(R u63 Z3031 63),Z723⟩,⟨(R u18 Z974 18),Z2093,Z3866,(R u18 Z974 18)⟩⟩,⟨⟨Z310,(R (R Z1287 u73 73) u81 81),(R u63 Z2401 63),Z4027⟩,⟨Z599,(R Z1551 u126 126),Z2756,Z4126⟩,⟨Z778,Z1905,(R u63 Z3138 63),Z778⟩,⟨(R Z1044 u5 5),(R u98 Z2161 98),Z3915,(R Z1044 u5 5)⟩⟩,⟨⟨Z373,(R Z1367 u155 155),(R u34 (R u18 Z2551 18) 34),Z4045⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R u63 Z2824 63),Z4144⟩,⟨Z814,Z1964,(R u63 Z3244 63),Z814⟩,⟨(R u18 Z1094 18),Z2223,Z3937,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z185,(R Z1176 u95 95),Z2309,Z3965⟩,⟨Z498,(R u96 Z1437 96),Z2652,(R Z4085 u112 112)⟩,⟨Z703,(R (R Z1796 u67 67) u97 97),Z2971,(R (R Z4167 u124 124) u126 126)⟩,⟨Z940,Z2031,Z3633,Z940⟩⟩,⟨⟨(R u69 Z244 69),(R u96 Z1225 96),(R (R Z2376 u112 112) u126 126),(R Z3999 u112 112)⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R Z2726 u181 181),(R Z4113 u126 126)⟩,⟨(R Z747 u143 143),(R Z1875 u5 5),Z3079,(R Z747 u143 143)⟩,⟨(R u82 Z999 82),(R (R Z2114 u73 73) u97 97),Z3897,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1322 82),(R (R Z2459 u64 64) u176 176),Z4031⟩,⟨Z605,(R u63 Z1571 63),Z2789,Z4130⟩,⟨Z784,(R u98 Z1932 98),Z3194,Z784⟩,⟨Z1053,Z2190,Z3919,Z1053⟩⟩,⟨⟨Z386,Z1381,(R u98 (R u82 Z2577 82) 98),(R Z4049 u126 126)⟩,⟨(R u69 Z646 69),(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u64 64) u184 184),(R Z4150 u124 124)⟩,⟨(R Z825 u112 112),(R Z1983 u167 167),Z3317,(R Z825 u112 112)⟩,⟨(R u82 Z1109 82),Z2235,Z3943,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1181 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),(R Z3972 u112 112)⟩,⟨Z513,Z1466,Z2664,(R Z4099 u124 124)⟩,⟨Z715,(R u98 Z1828 98),(R (R Z3012 u124 124) u126 126),Z715⟩,⟨Z952,(R (R Z2061 u112 112) u120 120),Z3670,Z952⟩⟩,⟨⟨(R u69 Z281 69),Z1260,(R u63 Z2385 63),Z4017⟩,⟨(R (R Z562 u67 67) u73 73),Z1519,(R (R Z2747 u119 119) u125 125),Z4117⟩,⟨Z751,(R u69 Z1882 69),(R (R Z3096 u64 64) u188 188),Z751⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3906,(R u82 Z1009 82)⟩⟩,⟨⟨Z335,(R u82 Z1329 82),Z2499,Z4036⟩,⟨Z612,(R u96 Z1646 96),(R u63 Z2808 63),(R Z4134 u112 112)⟩,⟨Z792,(R u98 Z1943 98),(R (R Z3201 u64 64) u190 190),Z792⟩,⟨(R u69 Z1063 69),(R Z2196 u171 171),Z3928,(R u69 Z1063 69)⟩⟩,⟨⟨Z398,(R (R Z1393 u95 95) u123 123),Z2594,Z4055⟩,⟨(R u69 Z653 69),(R u98 Z1739 98),(R Z2933 u185 185),Z4155⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z3327,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),Z2242,Z3950,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1192,Z2332,(R Z3977 u120 120)⟩,⟨Z520,(R Z1471 u157 157),(R (R Z2694 u120 120) u124 124),(R Z4105 u112 112)⟩,⟨Z719,(R u98 Z1838 98),(R u63 Z3024 63),Z719⟩,⟨(R (R Z967 u67 67) u81 81),Z2065,Z3773,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z293,Z1274,(R u63 Z2394 63),Z4023⟩,⟨(R Z587 u140 140),(R u96 Z1528 96),(R Z2751 u125 125),Z4121⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,(R u63 Z3128 63),(R (R Z774 u95 95) u111 111)⟩,⟨Z1021,(R u98 Z2154 98),Z3911,Z1021⟩⟩,⟨⟨(R u69 Z342 69),Z1341,Z2525,(R Z4041 u112 112)⟩,⟨Z616,(R u128 (R u96 Z1650 96) 128),(R u63 Z2817 63),(R Z4138 u112 112)⟩,⟨(R u96 Z806 96),(R u98 Z1950 98),(R u63 Z3240 63),(R u96 Z806 96)⟩,⟨(R Z1071 u81 81),(R (R Z2217 u111 111) u123 123),Z3933,(R Z1071 u81 81)⟩⟩,⟨⟨Z402,Z1404,(R Z2619 u179 179),Z4060⟩,⟨Z660,Z1746,Z2947,Z4159⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3500,(R u82 Z907 82)⟩,⟨Z1148,(R (R Z2275 u112 112) u124 124),Z3955,Z1148⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1156,(R Z2300 u173 173),(R Z3960 u126 126)⟩,⟨(R u1 Z424 1),(R u96 Z1426 96),(R (R Z2645 u119 119) u123 123),Z4079⟩,⟨Z677,Z1789,(R (R Z2964 u123 123) u125 125),(R (R Z4164 u120 120) u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2020,Z3603,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1214,Z2345,Z3983⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R Z2721 u181 181),(R Z4110 u120 120)⟩,⟨Z724,Z1852,(R u63 Z3035 63),Z724⟩,⟨(R u18 Z983 18),Z2096,Z3868,(R u18 Z983 18)⟩⟩,⟨⟨Z317,Z1288,(R u63 Z2402 63),Z4028⟩,⟨Z600,(R u63 Z1566 63),Z2767,Z4127⟩,⟨Z779,(R u34 Z1910 34),(R u63 Z3139 63),Z779⟩,⟨(R Z1048 u5 5),(R u98 Z2163 98),(R Z3916 u124 124),(R Z1048 u5 5)⟩⟩,⟨⟨Z380,Z1369,(R u34 (R u18 Z2557 18) 34),(R Z4046 u120 120)⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R u63 Z2826 63),(R Z4145 u120 120)⟩,⟨(R u96 Z815 96),Z1968,(R u63 Z3245 63),(R u96 Z815 96)⟩,⟨(R u82 Z1103 82),Z2229,(R Z3938 u124 124),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1177 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3969⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1444 u124 124),Z2653,Z4091⟩,⟨Z705,(R u34 Z1813 34),Z2972,Z705⟩,⟨Z941,Z2041,Z3639,Z941⟩⟩,⟨⟨(R u69 Z275 69),(R Z1231 u120 120),(R (R Z2378 u112 112) u126 126),Z4005⟩,⟨Z557,Z1500,Z2732,Z4114⟩,⟨(R Z748 u143 143),(R Z1877 u5 5),(R (R Z3092 u64 64) u188 188),(R Z748 u143 143)⟩,⟨(R u82 Z1000 82),(R (R Z2115 u73 73) u97 97),Z3900,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1323 82),(R (R Z2460 u64 64) u176 176),(R Z4032 u124 124)⟩,⟨Z606,(R u63 Z1572 63),(R (R Z2800 u120 120) u126 126),(R Z4131 u124 124)⟩,⟨Z786,(R u98 Z1936 98),(R (R Z3198 u64 64) u190 190),Z786⟩,⟨(R u69 Z1057 69),(R Z2191 u171 171),Z3922,(R u69 Z1057 69)⟩⟩,⟨⟨Z389,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z4051⟩,⟨Z647,(R u98 Z1735 98),(R (R Z2883 u64 64) u184 184),(R Z4152 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u167 167),Z3318,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),Z2236,Z3944,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1182,(R (R Z2328 u111 111) u125 125),Z3974⟩,⟨Z517,Z1467,Z2665,(R Z4101 u126 126)⟩,⟨Z716,(R u98 Z1829 98),(R (R Z3017 u124 124) u126 126),Z716⟩,⟨Z961,(R (R Z2062 u112 112) u120 120),Z3706,Z961⟩⟩,⟨⟨(R u69 Z282 69),Z1262,(R u63 Z2388 63),Z4018⟩,⟨(R (R Z564 u67 67) u73 73),Z1520,(R (R Z2748 u119 119) u125 125),Z4118⟩,⟨Z752,Z1886,(R u63 Z3125 63),Z752⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),Z3907,(R u82 Z1010 82)⟩⟩,⟨⟨Z336,(R u82 Z1331 82),Z2511,Z4038⟩,⟨Z613,(R u128 (R u96 Z1647 96) 128),(R u63 Z2811 63),(R Z4135 u112 112)⟩,⟨Z795,(R u98 Z1944 98),(R u63 Z3237 63),Z795⟩,⟨Z1064,Z2200,Z3929,Z1064⟩⟩,⟨⟨Z399,Z1394,Z2603,(R Z4056 u112 112)⟩,⟨Z654,(R u98 Z1740 98),(R Z2934 u185 185),(R Z4156 u124 124)⟩,⟨(R u18 Z894 18),(R Z2006 u111 111),Z3328,(R u18 Z894 18)⟩,⟨Z1126,Z2253,Z3951,Z1126⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1201,Z2333,Z3978⟩,⟨Z522,Z1479,(R (R Z2699 u120 120) u124 124),Z4106⟩,⟨Z720,(R u98 Z1839 98),(R u63 Z3025 63),Z720⟩,⟨(R (R Z969 u67 67) u81 81),Z2076,Z3774,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨Z300,(R (R Z1282 u73 73) u81 81),(R u63 Z2396 63),Z4024⟩,⟨Z593,(R u96 Z1529 96),(R (R Z2752 u119 119) u125 125),(R Z4122 u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1893 69),(R u63 Z3135 63),(R (R Z775 u95 95) u111 111)⟩,⟨Z1023,(R u98 Z2157 98),Z3912,Z1023⟩⟩,⟨⟨Z346,(R Z1363 u155 155),(R (R Z2537 u81 81) u97 97),Z4042⟩,⟨Z617,(R u128 (R u96 Z1651 96) 128),(R u63 Z2820 63),(R (R Z4139 u112 112) u124 124)⟩,⟨Z808,Z1955,(R u63 Z3241 63),Z808⟩,⟨Z1076,(R (R Z2219 u111 111) u123 123),Z3934,Z1076⟩⟩,⟨⟨Z403,Z1410,(R Z2620 u179 179),(R Z4061 u120 120)⟩,⟨(R u69 Z664 69),Z1763,Z2958,(R Z4160 u124 124)⟩,⟨(R u82 Z909 82),Z2011,Z3505,(R u82 Z909 82)⟩,⟨(R Z1151 u151 151),Z2276,Z3956,(R Z1151 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨Z146,Z1158,(R Z2302 u173 173),Z3963⟩,⟨Z459,Z1428,(R (R Z2646 u119 119) u123 123),Z4081⟩,⟨(R Z694 u142 142),(R (R Z1794 u67 67) u97 97),Z2965,(R Z4165 u124 124)⟩,⟨Z917,Z2021,Z3613,Z917⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u96 Z1216 96),Z2362,Z3993⟩,⟨Z544,(R (R Z1497 u95 95) u125 125),(R Z2722 u181 181),Z4111⟩,⟨Z726,Z1866,(R u63 Z3036 63),Z726⟩,⟨(R u82 Z997 82),Z2102,Z3895,(R u82 Z997 82)⟩⟩,⟨⟨Z318,(R u82 Z1316 82),(R (R Z2456 u64 64) u176 176),Z4029⟩,⟨Z601,(R u63 Z1568 63),Z2768,Z4128⟩,⟨Z781,(R u34 Z1916 34),(R u63 Z3140 63),Z781⟩,⟨Z1051,Z2170,(R Z3917 u126 126),Z1051⟩⟩,⟨⟨Z382,Z1370,(R u34 (R u18 Z2560 18) 34),Z4047⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),Z2862,(R Z4146 u120 120)⟩,⟨(R u96 Z817 96),(R Z1979 u167 167),(R u63 Z3246 63),(R u96 Z817 96)⟩,⟨(R u82 Z1107 82),Z2230,(R Z3939 u126 126),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1179 u95 95) u119 119),(R Z2324 u111 111),Z3970⟩,⟨(R (R Z510 u66 66) u73 73),Z1447,Z2654,Z4093⟩,⟨Z711,(R u98 Z1826 98),Z2978,Z711⟩,⟨Z948,Z2044,Z3641,Z948⟩⟩,⟨⟨(R u69 Z276 69),Z1235,(R (R Z2379 u112 112) u126 126),Z4007⟩,⟨(R (R Z559 u67 67) u73 73),Z1507,Z2733,(R Z4115 u112 112)⟩,⟨(R Z749 u143 143),Z1880,(R (R Z3093 u64 64) u188 188),(R Z749 u143 143)⟩,⟨(R u82 Z1007 82),Z2117,Z3901,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1325 82),(R (R Z2461 u64 64) u176 176),(R Z4033 u126 126)⟩,⟨Z607,(R u63 Z1573 63),(R (R Z2801 u120 120) u126 126),(R Z4132 u126 126)⟩,⟨Z788,(R u98 Z1937 98),(R (R Z3199 u64 64) u190 190),Z788⟩,⟨Z1058,(R Z2193 u171 171),Z3923,Z1058⟩⟩,⟨⟨Z391,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z4053⟩,⟨Z648,(R u98 Z1736 98),(R (R Z2884 u64 64) u184 184),Z4153⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3319,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),Z2240,Z3945,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1186,Z2329,Z3975⟩,⟨Z518,(R Z1469 u157 157),Z2671,Z4103⟩,⟨Z717,(R u98 Z1836 98),(R u63 Z3019 63),Z717⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3756,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z287,Z1265,(R u63 Z2390 63),Z4020⟩,⟨Z565,(R Z1521 u32 32),(R Z2749 u119 119),Z4119⟩,⟨(R Z772 u111 111),(R u69 Z1887 69),(R u63 Z3126 63),(R Z772 u111 111)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3908,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z340 69),(R u82 Z1332 82),Z2512,Z4039⟩,⟨Z614,(R u128 (R u96 Z1648 96) 128),(R u63 Z2814 63),(R Z4136 u112 112)⟩,⟨Z804,(R u98 Z1948 98),(R u63 Z3238 63),Z804⟩,⟨(R u69 Z1065 69),Z2205,Z3930,(R u69 Z1065 69)⟩⟩,⟨⟨Z400,Z1398,(R Z2615 u179 179),Z4058⟩,⟨(R u69 Z658 69),(R u98 Z1742 98),(R Z2935 u185 185),(R Z4157 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z3488,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,Z2258,(R Z3952 u112 112),Z1129⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u96 Z1210 96),Z2339,(R Z3979 u124 124)⟩,⟨Z524,Z1490,Z2700,Z4107⟩,⟨Z721,(R u98 Z1840 98),(R u63 Z3029 63),Z721⟩,⟨Z970,Z2088,Z3794,Z970⟩⟩,⟨⟨Z308,(R (R Z1285 u73 73) u81 81),(R u63 Z2398 63),(R Z4025 u112 112)⟩,⟨Z594,(R u96 Z1538 96),Z2753,(R Z4123 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1894 69),(R u63 Z3136 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1032,(R u98 Z2158 98),Z3913,Z1032⟩⟩,⟨⟨(R Z351 u67 67),(R Z1364 u155 155),(R (R Z2538 u81 81) u97 97),Z4043⟩,⟨Z618,(R u128 (R u96 Z1652 96) 128),(R u63 Z2821 63),(R (R Z4140 u112 112) u126 126)⟩,⟨(R u96 Z809 96),Z1958,(R u63 Z3242 63),(R u96 Z809 96)⟩,⟨(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3935,(R u18 Z1081 18)⟩⟩,⟨⟨Z404,(R u96 Z1421 96),Z2636,Z4062⟩,⟨(R Z667 u73 73),Z1777,(R (R Z2959 u123 123) u125 125),(R Z4161 u126 126)⟩,⟨(R u82 Z910 82),Z2013,Z3506,(R u82 Z910 82)⟩,⟨(R Z1153 u151 151),Z2286,(R Z3957 u120 120),(R Z1153 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
