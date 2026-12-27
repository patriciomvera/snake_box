import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446953) (lf 66528037642343) (lf 138551351017536)) (node (lf 44533509398543) (lf 66524816023607) (lf 2039929) (lf 44533509398543)) (node (lf 1946378259) (lf 1745101) (lf 3309863) (lf 1946378259)) (node (lf 127005875314855) (lf 133055135768722) (lf 3375481) (lf 127005875314855))) (node (node (lf 10134610055) (lf 132504104607913) (lf 139104396091597) (lf 10134610055)) (node (lf 5570453523) (lf 136901614297241) (lf 942139) (lf 5570453523)) (node (lf 33537051025421) (lf 15638012103) (lf 3350935) (lf 33537051025421)) (node (lf 15637749927) (lf 188021991850006) (lf 105562780467216) (lf 15637749927))) (node (node (lf 2885804043) (lf 133603213598867) (lf 132506990739632) (lf 2885804043)) (node (lf 1677910035) (lf 3959775259) (lf 3219847) (lf 1677910035)) (node (lf 157232310435854) (lf 13758980237) (lf 3457359) (lf 157232310435854)) (node (lf 7315267629) (lf 1663131) (lf 138548666662936) (lf 7315267629))) (node (node (lf 918820095555379338) (lf 1396146674501828646) (lf 2007157) (lf 918820095555379338)) (node (lf 119307280507029) (lf 1581121) (lf 3490073) (lf 119307280507029)) (node (lf 105563922071696) (lf 663569) (lf 3490145) (lf 105563922071696)) (node (lf 97318524510375) (lf 6241853521) (lf 126456051843126) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 132506789404873) (lf 136354877866086)) (node (lf 6493974569610265067656) (lf 66524816023593) (lf 1693419988130136120) (lf 6493974569610265067656)) (node (lf 3959644171) (lf 843847) (lf 3506479) (lf 3959644171)) (node (lf 819750800968704134) (lf 7852433429) (lf 3539321) (lf 819750800968704134))) (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 131957301805228) (lf 13355901063)) (node (lf 12013723795) (lf 106115288604825) (lf 8389501021) (lf 12013723795)) (node (lf 121506840682651) (lf 14564270217) (lf 3473729) (lf 121506840682651)) (node (lf 15637881001) (lf 991321) (lf 133050571571216) (lf 15637881001))) (node (node (lf 11476770955) (lf 1482805) (lf 1990771) (lf 11476770955)) (node (lf 3691175955) (lf 12550750362) (lf 3326211) (lf 3691175955)) (node (lf 270365) (lf 14832738445) (lf 3277139) (lf 270365)) (node (lf 15906218155) (lf 6241820701) (lf 126454307012636) (lf 15906218155))) (node (node (lf 3154255887) (lf 101717107957927) (lf 139104933028083) (lf 3154255887)) (node (lf 119307817394325) (lf 1441187618913386528) (lf 3391773) (lf 119307817394325)) (node (lf 1482921) (lf 5436416017) (lf 3211625) (lf 1482921)) (node (lf 96768768688270) (lf 1884387) (lf 136351656640566) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 132503030849705) (lf 136905372803273) (lf 2031736)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 136904835801273) (lf 7674638256168252833928)) (node (lf 102814874558603) (lf 7047028807) (lf 3326259) (lf 102814874558603)) (node (lf 1384489) (lf 14564368533) (lf 3391869) (lf 1384489))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 62129454063665) (lf 92919001391241)) (node (lf 29139004497941) (lf 9150449853405433594024) (lf 14020088509751603462204) (lf 29139004497941)) (node (lf 720662262378037388) (lf 13691871370) (lf 3178821) (lf 720662262378037388)) (node (lf 102816082665643) (lf 8120901657) (lf 100065759117336) (lf 102816082665643))) (node (node (lf 11476885643) (lf 7852204085) (lf 7718330451) (lf 11476885643)) (node (lf 450583) (lf 35738222026781) (lf 3514795) (lf 450583)) (node (lf 532513) (lf 183623811153990) (lf 3490135) (lf 532513)) (node (lf 1062946280693907596) (lf 12839492372788570325020) (lf 136349911810076) (lf 1062946280693907596))) (node (node (lf 122891) (lf 101167352135830) (lf 139104664576181) (lf 122891)) (node (lf 119309428072601) (lf 12953518256) (lf 3473695) (lf 119309428072601)) (node (lf 30239724216359) (lf 131955422757064) (lf 3457393) (lf 30239724216359)) (node (lf 35737416622125) (lf 128108608643239) (lf 131953878499386) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 106114751766673) (lf 1117020816129196200) (lf 138554572243056)) (node (lf 1812127763) (lf 106115288719513) (lf 136904768684216) (lf 1812127763)) (node (lf 12550627467) (lf 5973286921) (lf 3522871) (lf 12550627467)) (node (lf 7046897705) (lf 5973270551) (lf 85771570872336) (lf 7046897705))) (node (node (lf 1138699) (lf 133603213615283) (lf 1657386792259289136) (lf 1138699)) (node (lf 117108525703317) (lf 4094124083) (lf 16980541660) (lf 117108525703317)) (node (lf 990878240020267148) (lf 5436448781) (lf 3293509) (lf 990878240020267148)) (node (lf 95669055742090) (lf 1810643) (lf 1245208) (lf 95669055742090))) (node (node (lf 112710479093899) (lf 16443154611) (lf 134156727894226) (lf 112710479093899)) (node (lf 100065692762246) (lf 35738221912093) (lf 3457297) (lf 100065692762246)) (node (lf 106113677893785) (lf 1712209) (lf 3318163) (lf 106113677893785)) (node (lf 1360113478899417126) (lf 14832738461) (lf 131953073193006) (lf 1360113478899417126))) (node (node (lf 96216999387275) (lf 35737953558581) (lf 1135043461982863540) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 696397) (lf 3195173) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 7718199315) (lf 3277173) (lf 100617059377319)) (node (lf 62125695688721) (lf 1044962122311188646) (lf 1572928) (lf 62125695688721))))) (node (node (node (node (lf 141838208024582) (lf 62125695639569) (lf 66528037642313) (lf 1884262)) (node (lf 82209907429036952849072140) (lf 66524279136297) (lf 66527500640313) (lf 82209907429036952849072140)) (node (lf 1946378251) (lf 14228750536) (lf 3326247) (lf 1946378251)) (node (lf 100617059360903) (lf 6241820755) (lf 3424633) (lf 100617059360903))) (node (node (lf 11208351879) (lf 132503030800529) (lf 139104396091565) (lf 11208351879)) (node (lf 10403094675) (lf 106115288703129) (lf 2072701) (lf 10403094675)) (node (lf 51131384569883) (lf 14564335817) (lf 3375425) (lf 51131384569883)) (node (lf 12416589993) (lf 1777753) (lf 126453501706256) (lf 12416589993))) (node (node (lf 5033287691) (lf 837769598330101906) (lf 132506990543024) (lf 5033287691)) (node (lf 3691192343) (lf 102816351084699) (lf 3227907) (lf 3691192343)) (node (lf 1318945) (lf 14832771277) (lf 3490127) (lf 1318945)) (node (lf 4094009357) (lf 120960373571738) (lf 100066027552796) (lf 4094009357))) (node (node (lf 918828891648401546) (lf 1396146674501828630) (lf 68727597867123) (lf 918828891648401546)) (node (lf 101715631349911) (lf 35738222010417) (lf 3522841) (lf 101715631349911)) (node (lf 434217) (lf 7583965201) (lf 3514795) (lf 434217)) (node (lf 97318524477583) (lf 193520221224992) (lf 1490998) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 132503030849709) (lf 132506789404841) (lf 138553901154406)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 1693419987324829752) (lf 7674566190327676371080)) (node (lf 10404224881745549475850) (lf 581639) (lf 3522863) (lf 10404224881745549475850)) (node (lf 1035923583082487942) (lf 16443416787) (lf 3187075) (lf 1035923583082487942))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 138554371571884) (lf 13356032135)) (node (lf 14161207443) (lf 136902151184553) (lf 8389500989) (lf 14161207443)) (node (lf 86322065875085) (lf 15638012041) (lf 3506497) (lf 86322065875085)) (node (lf 15637749897) (lf 729113) (lf 136349106503696) (lf 15637749897))) (node (node (lf 13624254603) (lf 4094074931) (lf 7852679251) (lf 13624254603)) (node (lf 188435) (lf 102816283967642) (lf 3350935) (lf 188435)) (node (lf 4362346521) (lf 15906480269) (lf 3342675) (lf 4362346521)) (node (lf 11879686285) (lf 8389369933) (lf 1277980) (lf 11879686285))) (node (node (lf 139279) (lf 101717107957911) (lf 136905641320661) (lf 139279)) (node (lf 101715094446217) (lf 1441187618644951072) (lf 3359007) (lf 101715094446217)) (node (lf 1482925) (lf 7583965201) (lf 3309929) (lf 1482925)) (node (lf 96768768655502) (lf 1982691) (lf 138550679928886) (lf 96768768655502)))) (node (node (node (lf 4764803079) (lf 106114751783057) (lf 136905372803241) (lf 2064508)) (node (lf 1204243) (lf 101717107974297) (lf 136905574121688) (lf 1204243)) (node (lf 10537361547) (lf 4899528713) (lf 3359031) (lf 10537361547)) (node (lf 3288670247) (lf 16443482325) (lf 3416479) (lf 3288670247))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 1657386792527921232) (lf 110511187435657)) (node (lf 46731190542357) (lf 9150418326558640242840) (lf 139104664527069) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 1679437) (lf 3195205) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 136903762026649) (lf 102264782405656) (lf 96218878664843))) (node (node (lf 13624500363) (lf 7852171285) (lf 134706483716307) (lf 13624500363)) (node (lf 100615582834835) (lf 68723839311931) (lf 3547567) (lf 100615582834835)) (node (lf 4362346525) (lf 183623811153934) (lf 3539287) (lf 4362346525)) (node (lf 1433647) (lf 16980353237) (lf 138548935098396) (lf 1433647))) (node (node (lf 3154239495) (lf 101167352037526) (lf 139104933028053) (lf 3154239495)) (node (lf 6789122479188201341064) (lf 12953518240) (lf 3490079) (lf 6789122479188201341064)) (node (lf 30239724199943) (lf 114912656949392) (lf 3482023) (lf 30239724199943)) (node (lf 35737416622121) (lf 128108608413863) (lf 133053390143546) (lf 35737416622121)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 1117024664621220008) (lf 136355683172466)) (node (lf 5570224147) (lf 136902151184567) (lf 1121530463204868280) (lf 5570224147)) (node (lf 1286173) (lf 7047028745) (lf 3178809) (lf 1286173)) (node (lf 11879653543) (lf 188022394601542) (lf 95667175669776) (lf 11879653543))) (node (node (lf 1006739467) (lf 102816619585683) (lf 132507057856689) (lf 1006739467)) (node (lf 954862087250813074) (lf 4094124075) (lf 16980476124) (lf 954862087250813074)) (node (lf 990879889489035404) (lf 6241755149) (lf 3342661) (lf 990879889489035404)) (node (lf 102266125508746) (lf 1810587) (lf 131951596797976) (lf 102266125508746))) (node (node (lf 95118293082253) (lf 16443187381) (lf 134156727894194) (lf 95118293082253)) (node (lf 1253401) (lf 68723839311917) (lf 3490065) (lf 1253401)) (node (lf 106113677893777) (lf 663629) (lf 3375457) (lf 106113677893777)) (node (lf 1360113478899417102) (lf 16980353181) (lf 136351119769646) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 1117027414004367540) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 178126521466952) (lf 3260709) (lf 7969822190145161576584)) (node (lf 96218610196615) (lf 1522279351851835410) (lf 3309941) (lf 96218610196615)) (node (lf 35737416605713) (lf 127558852591782) (lf 131954281152576) (lf 35737416605713))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 13282160193960348811304) (lf 131956831289446)) (node (lf 82209907429036952849072136) (lf 66524279136281) (lf 1693419988130267224) (lf 82209907429036952849072136)) (node (lf 3959660571) (lf 1630279) (lf 3359023) (lf 3959660571)) (node (lf 127005875364007) (lf 7852499029) (lf 3449251) (lf 127005875364007))) (node (node (lf 13355835527) (lf 132504104607889) (lf 132507057627309) (lf 13355835527)) (node (lf 12013707411) (lf 136902151184565) (lf 8389566557) (lf 12013707411)) (node (lf 51131384569869) (lf 15638077641) (lf 3408193) (lf 51131384569869)) (node (lf 11879653513) (lf 729173) (lf 1179664) (lf 11879653513))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 132506722107568) (lf 2885902347)) (node (lf 204823) (lf 12550815914) (lf 3285391) (lf 204823)) (node (lf 2214830105) (lf 15906513101) (lf 3539279) (lf 2214830105)) (node (lf 11879686315) (lf 1810525) (lf 102265050841116) (lf 11879686315))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 13724918087124272185396) (lf 1171471)) (node (lf 119307817394327) (lf 35737953509409) (lf 3244315) (lf 119307817394327)) (node (lf 160532187676712) (lf 7583965261) (lf 3539297) (lf 160532187676712)) (node (lf 792729753094504590) (lf 193520221159456) (lf 131953610063926) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 106114751783081) (lf 136904835915977) (lf 1966192)) (node (lf 7674638247921714299016) (lf 94300641405253634983526424) (lf 136905641238745) (lf 7674638247921714299016)) (node (lf 102814874558611) (lf 13423403142) (lf 3277107) (lf 102814874558611)) (node (lf 1035927981128999046) (lf 14832836821) (lf 3219847) (lf 1035927981128999046))) (node (node (lf 9740205152083657170950) (lf 1466419) (lf 1974385) (lf 9740205152083657170950)) (node (lf 12013756563) (lf 136902151184537) (lf 8389369917) (lf 12013756563)) (node (lf 121506572230805) (lf 1663051) (lf 3522881) (lf 121506572230805)) (node (lf 8560118009301034123400) (lf 8120901657) (lf 138548129792016) (lf 8560118009301034123400))) (node (node (lf 10403045515) (lf 7852171315) (lf 7852679219) (lf 10403045515)) (node (lf 3691175943) (lf 35738222026805) (lf 3449251) (lf 3691175943)) (node (lf 270361) (lf 8707854109071898132620) (lf 3359063) (lf 270361)) (node (lf 15906250925) (lf 6241755165) (lf 131951865233436) (lf 15906250925))) (node (node (lf 3154255887) (lf 100617327796375) (lf 136905641320629) (lf 3154255887)) (node (lf 119307280490633) (lf 106115288670369) (lf 3408159) (lf 119307280490633)) (node (lf 12081004712) (lf 132505178579089) (lf 3309933) (lf 12081004712)) (node (lf 96218677297294) (lf 57731273252903) (lf 126456320278586) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 136904835670185) (lf 133057014022256)) (node (lf 1812111379) (lf 136901614297269) (lf 136905574121656) (lf 1812111379)) (node (lf 12550643867) (lf 7047094345) (lf 3424567) (lf 12550643867)) (node (lf 3825541159) (lf 14832803989) (lf 3383707) (lf 3825541159))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 1657386792527921200) (lf 110512261243017)) (node (lf 86321931657363) (lf 9150449853405299277976) (lf 139104597410012) (lf 86321931657363)) (node (lf 990879889489084564) (lf 6241787981) (lf 3227973) (lf 990879889489084564)) (node (lf 102815948431499) (lf 136903761928345) (lf 105563317338136) (lf 102815948431499))) (node (node (lf 86321394720907) (lf 12416622771) (lf 134706483716275) (lf 86321394720907)) (node (lf 100615582834823) (lf 35738221977629) (lf 3383707) (lf 100615582834823)) (node (lf 4362346521) (lf 183623811121166) (lf 3244381) (lf 4362346521)) (node (lf 26941189316623) (lf 14832803997) (lf 105564793733166) (lf 26941189316623))) (node (node (lf 122887) (lf 100617260679318) (lf 139104933028021) (lf 122887)) (node (lf 7969714099905612644488) (lf 12953452704) (lf 3522847) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 1728595) (lf 3506545) (lf 56628540203047)) (node (lf 35737416622097) (lf 127558852821190) (lf 136351925076026) (lf 35737416622097)))) (node (node (node (lf 10134560903) (lf 132503030833297) (lf 1941613) (lf 138554706460786)) (node (lf 3422773267) (lf 101717107875993) (lf 1024115) (lf 3422773267)) (node (lf 33537051025429) (lf 14027399367) (lf 3211577) (lf 33537051025429)) (node (lf 12416524455) (lf 188022394601494) (lf 100065222246416) (lf 12416524455))) (node (node (lf 1812045835) (lf 133603213631667) (lf 132506789224625) (lf 1812045835)) (node (lf 954862087519248530) (lf 4094124059) (lf 3162371) (lf 954862087519248530)) (node (lf 157232310468630) (lf 14027432139) (lf 3342667) (lf 157232310468630)) (node (lf 4094009387) (lf 14832787611) (lf 133051108442136) (lf 4094009387))) (node (node (lf 112710479126669) (lf 1499191) (lf 134156727763122) (lf 112710479126669)) (node (lf 84628054252200188107210772) (lf 68723839311901) (lf 3522833) (lf 84628054252200188107210772)) (node (lf 106113677861009) (lf 663625) (lf 3440993) (lf 106113677861009)) (node (lf 1360113478899384334) (lf 139103053717661) (lf 102266795671606) (lf 1360113478899384334))) (node (node (lf 79174434898054) (lf 35737953558569) (lf 1135041812513849524) (lf 79174434898054)) (node (lf 7969822190145161560200) (lf 1679561) (lf 3309861) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 16309199059) (lf 3342709) (lf 127005338443943)) (node (lf 62126769446957) (lf 127008761233574) (lf 133053792796736) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 106114751783085) (lf 136905372803303) (lf 133056342933606)) (node (lf 114909770817679) (lf 66524816023605) (lf 1693419988130267192) (lf 114909770817679)) (node (lf 3959644179) (lf 598087) (lf 3457327) (lf 3959644179)) (node (lf 127005338427527) (lf 6241820693) (lf 3506553) (lf 127005338427527))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 139104127393965) (lf 11208417415)) (node (lf 10403111059) (lf 136901614280857) (lf 8389566525) (lf 10403111059)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 3440961) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 729161) (lf 131951059927056) (lf 15637815465))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 1085497268139327664) (lf 10403029131)) (node (lf 3691192343) (lf 12550815898) (lf 3293443) (lf 3691192343)) (node (lf 4362346525) (lf 15906611405) (lf 3162451) (lf 4362346525)) (node (lf 11611234445) (lf 8389369941) (lf 105563585773596) (lf 11611234445))) (node (node (lf 1140973575) (lf 1396146124410372118) (lf 13724936101522781667380) (lf 1140973575)) (node (lf 101715631349909) (lf 1441187618913452064) (lf 3326235) (lf 101715631349909)) (node (lf 1417385) (lf 5436448785) (lf 3359079) (lf 1417385)) (node (lf 96768768688294) (lf 193519952724000) (lf 133053121708086) (lf 96768768688294)))) (node (node (node (lf 1006706695) (lf 97318524493969) (lf 136904835915945) (lf 1982578)) (node (lf 7674638256168252850316) (lf 94300641436780481642561560) (lf 136905641238713) (lf 7674638256168252850316)) (node (lf 10537361555) (lf 5436416071) (lf 3309875) (lf 10537361555)) (node (lf 1035927981531652230) (lf 16443449557) (lf 3375485) (lf 1035927981531652230))) (node (node (lf 84122371432583) (lf 11289920815357093109778) (lf 62129722499121) (lf 84122371432583)) (node (lf 14161436819) (lf 136901614182553) (lf 68727329235005) (lf 14161436819)) (node (lf 121506840682645) (lf 181424519471114) (lf 3547567) (lf 121506840682645)) (node (lf 1400875) (lf 8120901705) (lf 85772107743256) (lf 1400875))) (node (node (lf 11476787339) (lf 4094107701) (lf 64329148424243) (lf 11476787339)) (node (lf 188423) (lf 35738222026797) (lf 3482023) (lf 188423)) (node (lf 270353) (lf 5436399631) (lf 3424599) (lf 270353)) (node (lf 15906218125) (lf 8389369885) (lf 133051376877596) (lf 15906218125))) (node (node (lf 3154239499) (lf 101167352135846) (lf 139104664576213) (lf 3154239499)) (node (lf 119307817394313) (lf 106115221553312) (lf 3440927) (lf 119307817394313)) (node (lf 1368103) (lf 132505178546321) (lf 3375473) (lf 1368103)) (node (lf 1450033) (lf 1612345848116297798) (lf 1523770) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 1080992019110232232) (lf 136355548954736)) (node (lf 3422724115) (lf 106115288719529) (lf 136905573990584) (lf 3422724115)) (node (lf 12550627475) (lf 5436416009) (lf 3506487) (lf 12550627475)) (node (lf 3825541129) (lf 16443416725) (lf 83572547584016) (lf 3825541129))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 1657386792527724592) (lf 900812294115631238)) (node (lf 99516339658901) (lf 1531963) (lf 16980541676) (lf 99516339658901)) (node (lf 990879889489084556) (lf 7315529805) (lf 3260741) (lf 990879889489084556)) (node (lf 102816082649227) (lf 119311240331416) (lf 126454038577176) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 12148170901) (lf 134706483585203) (lf 95118293049483)) (node (lf 83573018345606) (lf 68723839311925) (lf 3326217) (lf 83573018345606)) (node (lf 88521223381137) (lf 183623408467982) (lf 3293533) (lf 88521223381137)) (node (lf 11142049619144025096206) (lf 16980353229) (lf 1425454) (lf 11142049619144025096206))) (node (node (lf 385039) (lf 1515577) (lf 136905641074869) (lf 385039)) (node (lf 7969822190145161576596) (lf 106115221553312) (lf 3178789) (lf 7969822190145161576596)) (node (lf 10847144907794660253702) (lf 5704933395) (lf 3539313) (lf 10847144907794660253702)) (node (lf 62126769446959) (lf 127558852821158) (lf 138550948364346) (lf 62126769446959)))) (node (node (node (lf 11208302727) (lf 106114751733905) (lf 1639371844329504812) (lf 138555109113976)) (node (lf 5570256915) (lf 136901614297257) (lf 1024059) (lf 5570256915)) (node (lf 51129237069845) (lf 14564270279) (lf 3277117) (lf 51129237069845)) (node (lf 11342766217) (lf 188022394503190) (lf 102264245534736) (lf 11342766217))) (node (node (lf 1812062219) (lf 133602945163411) (lf 132506990739664) (lf 1812062219)) (node (lf 1237015) (lf 3959840795) (lf 3187075) (lf 1237015)) (node (lf 157232310468622) (lf 15906480331) (lf 3359055) (lf 157232310468622)) (node (lf 4094042157) (lf 1728667) (lf 136349643374616) (lf 4094042157))) (node (node (lf 112711552966797) (lf 31339772698647) (lf 133605831098546) (lf 112711552966797)) (node (lf 84628054252200188107210760) (lf 95509714816837451367415836) (lf 3424537) (lf 84628054252200188107210760)) (node (lf 88521156264080) (lf 925777) (lf 3473761) (lf 88521156264080)) (node (lf 1360112928808026126) (lf 139103053652125) (lf 105565330604086) (lf 1360112928808026126))) (node (node (lf 95667109314694) (lf 35737953558553) (lf 1135043461982617780) (lf 95667109314694)) (node (lf 1269787) (lf 1745097) (lf 3326245) (lf 1269787)) (node (lf 100616656707719) (lf 16309182611) (lf 3252619) (lf 100616656707719)) (node (lf 35737416572945) (lf 1908841) (lf 136352327729216) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17560fc82050ba9 0x17542cd81f70b41 0x175619183028b37 0x159a310c06903b5) (w 0x165427545678b2a 0x4f4312c5230c47 0x18a62ca85228c4f 0x18ae30b83b10b75)) (q (w 0x14aa296c4d30a59 0x18b627982eb09a2 0x160a317c0ff058d 0x18ce29386318b0a) (w 0x13d424484d30b11 0x18de2ca85048c6b 0x160e2c185850ab9 0xf9a31cc48907ce))) (q (q (w 0x188c2ad463b82a2 0x160231fc1410c7b 0x16542ad46418b2a 0x18a631485048c87) (w 0x1752320c6410a25 0x160c244433d867a 0x191e26885868c8b 0x136a324c4d309e9)) (q (w 0x6bc16444db8ac6 0x4fc0ed80ff0c97 0x135626a84eb0a0a 0x9ca275c23d04e1) (w 0xbaa282c0d50306 0x15cc278464d83ee 0x120c21c464f8a0e 0x156c2b782eb07ce)))) (q (q (q (w 0x90400544838a46 0x194614082608adf 0xfce19083f30831 0x133c278862f027d) (w 0x72425b46538a0e 0x131427d81648cab 0x19660c283f68caf 0x189617486250281)) (q (w 0x14de262853705f5 0x2a32dc2a302d9 0xb2411d865d836e 0x158c2b0465f858e) (w 0x1502331c52b0cc3 0x158c2a145418ae6 0x1452332c5090a87 0x18f41f244cd899a))) (q (q (w 0x43c089800a8a2b 0xbec265853a8ccf 0x73417a466989fe 0xaa432d466b8976) (w 0x19be0c281e68cdb 0x144a283c4cf0a0d 0x191c24446718b2a 0x18ce31984888c8f)) (q (w 0x153a339c6710a45 0x19d6277854f8b0a 0x16542a64677873e 0x19e626684ee8a9b) (w 0x142a33dc0a701b1 0x191c2a844d389a6 0x191e10382f48a17 0xc0a33ec18504e9))))) (q (q (q (q (w 0xea42f4467f87ae 0x1a0e2a6855a8d03 0x13ca2c8c5930b21 0x163427c44d189a2) (w 0x5b2279c1650a3a 0x1314286451d840e 0xbea262c4fb045e 0x132c27f44fb8a62)) (q (w 0x11a424b44cb82ca 0x1436106851c89ff 0x147617881c50589 0x130626084f902c9) (w 0x13e616380510589 0xba2342c6370ab5 0x13cc14646878cc6 0x1a2610a82f089e7))) (q (q (w 0x2a345c46908b5 0x10e42dd468d8476 0x14fe2ca853e8d1f 0x18622cac3550ab6) (w 0x124a348c60b080e 0x1504278469388d2 0xfea34bc3550d2b 0xbd234cc17d0816)) (q (w 0x86c17a469b8a1a 0xfca34fc16d0d3b 0x19dc0a043f38342 0x1a8e0c283fa8d43) (w 0x1a9616982d10ba5 0x1a9e2e782d10be5 0x2f2316c62d0281 0x28e0518395025a)))) (q (q (q (w 0x7a2096c2570179 0x193c0a04257836e 0xc9420c439583ba 0x172220cc4430882) (w 0xb122e4c5ed020a 0x8ec13846a98462 0xc9c22246ab81a6 0x133c2b846ad8646)) (q (w 0x15c61d485da899f 0x176e0b3816b0565 0x912357c1f505d5 0xb14358c2c9015a) (w 0x12402780888d67 0x11041a2842a8d6b 0x5ac1584345888a 0x8b4162442b82ce))) (q (q (w 0x95416346b7835e 0x6c40d1816c8d73 0x12f235dc1eb03da 0xc27b86bd8b16) (w 0x7bc22146bf82ca 0x1b0e1c880bc8d83 0x18a60ed862905d1 0x12f625f84bd0005)) (q (w 0x12fe13286410915 0x7b40f581c50375 0x9fc14085be8c83 0x1b16142848884ff) (w 0x19fa363c4610971 0x19cc131467f87a6 0xe2c1c046c985ce 0x1b3620e84ba8d97)))))) (q (q (q (q (q (w 0x12ea367c409087d 0x162c2a346d18726 0x12222c5c5310a8f 0xffc24546d388c2) (w 0x17640fa85a68dab 0x1b5e0e981f70bb3 0xad22ecc59b0bb1 0x8b416546d982ce)) (q (w 0x1b761ff84988db7 0x98a36fc50703b5 0x1af429846e1899a 0xaca298c2fb0006) (w 0x1af617a82f30346 0x592371c23d04e9 0xc7c18646698cd2 0x1a1e34383e28dcb))) (q (q (w 0x15d2373c36b07cd 0xeac1f145758ac6 0x124c0d484968dd3 0x113426281648dd7) (w 0x19d41ce444d849a 0x31409e44c5827a 0x1bb611e845e8ceb 0x1bbe13186790281)) (q (w 0x11ea378c2dd05cd 0xb9a379c25908ae 0x101c22246338c66 0x1bde34183e68deb) (w 0x56417946f9873e 0x7bc1ff84448df7 0x1bf614582eb0916 0xf9a37fc2590589)))) (q (q (q (w 0x1c0e09f87018c7a 0x4f2382c06b06c2 0x15d42b04707820a 0x15d633c82628ac3) (w 0x10ca33cc7010279 0x19dc09e470986be 0xfda385c0d10cef 0xf9a386c1810816)) (q (w 0x87c17b470f86ba 0x5fc14e82728e23 0x14ee29d82fa8e27 0x190c289471586b6) (w 0x190e13183e30a27 0x1bc22a8c5630aa1 0x146238bc5650a5a 0x1c6613385198a5e))) (q (q (w 0x10da38dc63d027d 0xe8c1f1471d86be 0x9c4013818a8e3f 0x34409e472184de) (w 0x14e42ac857a8e47 0xe72392c2fb08ce 0x1262393c55d0a9e 0x1ca620783f7033a)) (q (w 0xc3229ac53505f5 0x1cae1fa83f70056 0x12d2396c4070925 0x68420b472f88d2) (w 0x11b411a845c882f 0x14e629c82fa8e63 0x502399c5830909 0x13d629780bf09ea))))) (q (q (q (q (w 0x162e1bd858b05f5 0x12d239ac0d104c5 0x1c5c1f1473787a6 0x7bc1ff84408e2f) (w 0x1cee203843e8e73 0x9ba39ec06b027d 0x4fa39fc271004e 0x125a34bc06b0d2e)) (q (w 0x29409647418536 0x4b617085d8814b 0xa2ecc0d50e25 0x132400144c7898e) (w 0xe26180028993 0x592261c4f702c9 0x14cc17d416589fa 0x13a62c984e885f7))) (q (q (w 0x136226fc58509bd 0x158c27044d98ae6 0x137629784dc89c3 0xbea271c52f09c5) (w 0x15fc00142fb8b1a 0x13de2bf85348007 0x131a27ec5590aad 0x156429c44c78ab2)) (q (w 0x135e29084d68a5f 0x140a273c52109cd 0x148428845038a42 0x132629084c88a23) (w 0x1c12290c38b0de5 0x1440dc4533829e 0x143e263850e8a6b 0x117a29cc51904c5)))) (q (q (q (w 0x13221c5c45b0716 0x155e0a080cf0196 0x10da2acc46b0e59 0x11fc22e4563899e) (w 0x15ce1f8826e88ff 0x13122bfc23d058d 0xaac0b64585818a 0x31c1ce458d854a)) (q (w 0x1bce011800a8b27 0x1222382c22102d9 0x1d0e2c087138d8e 0x14bc2b647458a9a) (w 0x354005441f883e 0x18c429186fc8adb 0x1bc237ec4ef0c46 0x3fc09e474784ee))) (q (q (w 0x1d2e23984b88e93 0xb1a3a6c0ff0e45 0x664202474f845a 0xf741ef83028ea3) (w 0x1d4e12c82c687bb 0x1d5622183250881 0x119a3abc2250889 0x946242848b04a2)) (q (w 0x13223acc47108b5 0xd541a88043002a 0x26c1bd854b002b 0xcc204dc39b073e) (w 0x1d44244475b867e 0x2ac0054751890a 0x13dc2aa83d08157 0xd44021832e89ef))))))) (q (q (q (q (q (q (w 0x198c1f1404386aa 0xe425e432f85ce 0xff419083f68073 0xd4639383e28643) (w 0x6e22aac3e90dd9 0x45416346ed80a6 0x1d7628a813c8e4f 0x5b23afc22d04c5)) (q (w 0x4441644761833a 0x1d8e11e826e8223 0x1d961ec83d50605 0xbc23b3c2ad05e5) (w 0xac0c447698536 0xe82015c3f707ea 0xc0a1bcc3790196 0xc7c395476b8822))) (q (q (w 0xecc181431f87ea 0xab417b476d876a 0xe341a185d48edf 0x1dc615684988bab) (w 0x1be23b9c4750971 0x14f23bac14d018a 0x10c03880750992 0xde6184837906aa)) (q (w 0x125a3bbc3590de9 0x8c41634779852a 0x1df614f84988ef7 0x11123bfc47502d9) (w 0x11b43bc478186b2 0x1cbe33f872e8ef3 0xf9a3c1c0c30279 0x8e422e47858cc2)))) (q (q (q (w 0x11a425b478788da 0x1e2e21184b68f13 0x62a3c6c3eb07f9 0xc0a3c7c413080e) (w 0xeac2c9479188e6 0x1e4e05482c68b27 0x155e09f81030aad 0x132a2c1c58307c5)) (q (w 0x4fa3cac1fd0402 0x3440a0479781fe 0x14bc2bd84648f33 0x196e10c865a8f37) (w 0xf9a2bdc52f0af5 0xf9a3cec4330ac2 0x1ccc1f3479f8752 0x1e8621084ba8e67))) (q (q (w 0x12623d1c42302d9 0x10a23d2c40f055e 0x158421c47a78602 0x1ea61b586e70ac3) (w 0x1bba3d5c475092d 0x11c425c47ad8186 0x1ec610d87048f5f 0x12623d9c4230b19)) (q (w 0x123421f47b58556 0x12da3dbc421096a 0xe3c23e47b9839a 0xd0403147bb892a) (w 0x2ae01380aa8683 0x1a1a38bc3cf0e2d 0x17a23dec2dd079e 0x15941f247bf8516))))) (q (q (q (q (w 0x1f0e10285e48f83 0xcba3e2c6610dcd 0x1322197c3b10516 0x5923e3c1070212) (w 0xb223e4c1f103e6 0x1ec0f547cb822a 0x1a8606286a08f9b 0xbda128c57b04a1)) (q (w 0x5b22bdc21f0552 0x196c17a47cf8432 0xa8c179465b85e6 0x1f4e10c82f48fa3) (w 0x79a086c10d0269 0x2b416247d582fa 0x156c1f147d78592 0x1f6e0b781dc8fb3))) (q (q (w 0x12fa3eec41d086d 0xfd41fe83ff02de 0x1f7e1f4845e897f 0x1f860b3820b0831) (w 0x5b23f1c0a90015 0x6f435f47e58392 0x1fa60c282728fcf 0xfd41fe81a10311)) (q (w 0x99c0d786da8fd7 0x1fb60fb85d68db7 0xbc23f7c259096d 0x941fe47f18436) (w 0xb6c33447f38046 0x1fde21384ba8feb 0x1a5a3fcc411087d 0xd8c21c47fb86c6)))) (q (q (q (w 0x1e761af879c8ffb 0x16823ffc0d10739 0x4142e64801829e 0xf3c1f148038be2) (w 0x201e0d18494900b 0xd4a404c0d10ddd 0xf1425d435386be 0x1bca406c41d1017)) (q (w 0x1360f481e7009a 0xb22379c1b102d9 0x1f5c026480f8cba 0x6c4409c2c91023) (w 0x9d240bc16d102b 0x122213ac18301aa 0x9a415845838b06 0xc3240cc19d04aa))) (q (q (w 0x6740f3481b8642 0x1b4423d481d8346 0x1f8621187e08da3 0x5b440fc1b10591) (w 0x208e157816c9043 0x11e2412c2550589 0x91416344798da2 0xa440b646d18d72)) (q (w 0x118c2d44827852e 0x7140b648298b5a 0x3ca416c1a31057 0x10a2361c0fb0d86) (w 0x20be25c84b7068e 0xbda3b0c6b90ec1 0x5ec3e648318556 0x1ec03c800a9067)))))) (q (q (q (q (q (w 0x5ec03d81e4906b 0x9c0f541e5841e 0x20e63f188378042 0x5b241dc27304de) (w 0x105a41ec2110416 0x20fe24a8497064e 0xe3c17f84170931 0x18e21c7c83f08fa)) (q (w 0x14416348418752 0x79a421c2590dfe 0xf92422c1c9039a 0x13c0dd484786be) (w 0x59c40e884983d6 0x5b240ec1a3033a 0x1b3421b484b8446 0x1b361f3855f099e))) (q (q (w 0xd5418c80130059 0x4e1b0808507ce 0x1102016c67f0975 0x11d425b484d880e) (w 0x214629a86b8909f 0x106a429c36f0605 0x124624881a9064e 0x16c2332c66503b9)) (q (w 0x126242ac5e9075a 0xeac2df48578536 0x96413748598752 0x21761d585b890b7) (w 0x5b442fc20705e1 0x218e02781e690c3 0x9cc13780a9048d 0x218e43181ea90cb)))) (q (q (q (w 0x12ec023834b00c5 0x7aa023c1350276 0xd12031c1a70342 0x5143c1434b8826) (w 0x1e0e1b085a4828b 0x219e1d1849910b1 0x21a61f4817d02d9 0x3f223bc4770605)) (q (w 0xd7c1f3486b816e 0x1db4153886a90db 0x12e025834090d7 0x1f421a0c1511001) (w 0x11bc39b480182b2 0x1cde1d5877488df 0xd2a0a9c1530f79 0x554197434b82ce))) (q (q (w 0x1dd60e48428865f 0x5b22edc5db05e1 0xa4417847bd80c6 0x21c61b085ac90df) (w 0x7aa439c3610b31 0x9ca43ac06502de 0x21240f348778042 0x9cc0c2883e90f3)) (q (w 0x21f6028804c90f7 0x106a40ec81d0569 0xff2190c3f70642 0x9640b6481b9036) (w 0x220610d876890ff 0x12ea29ac535058d 0x11e43c548838846 0x72416248858846))))) (q (q (q (q (w 0xbd410c8826910f 0x8c40b6482785e6 0x1aa40f082f09113 0x147e32b851e8d53) (w 0xaac445c20d05e1 0x1aac282800a8557 0x223e10b81e8911b 0x2222448c07b03d9)) (q (w 0xb12449c219043e 0x9c1384895847a 0x9c244bc23d0ec6 0x5fe013817f1112) (w 0x12e223cc479096d 0x1e9c23d43bd877a 0x96c3d3c82f08f2 0x226e06a80f89133))) (q (q (w 0x126243bc02310ed 0x11f2191c3250646 0x7b2192c23d0462 0x73423c489d8306) (w 0x240dc489f8f4e 0x228e0c2826e9143 0x9c413981811111 0x229e0c0881a914b)) (q (w 0x215c13980e501ad 0xbcc44481a70336 0xd52454c2c70ed2 0x1eec42b48ab86b2) (w 0x26e184809a8f77 0x19a238fc71f0931 0xf9419d81c3032e 0x20c04282e905d6)))) (q (q (q (w 0xe9426c85230ab6 0x14cc2788623074e 0x22b603583610e7a 0x65c18c83a50cd1) (w 0x18ec1f2833b0386 0x20c04282e905d6 0x188c26c85230ab6 0x5e4139408589e2)) (q (w 0x10841b94197853a 0xbc20e1c441088a 0x108401643198442 0x9ba016c4730606) (w 0x10ec24a42338466 0xc643bf82f1096e 0x172a18cc2f10436 0x11a424a433b820a))) (q (q (w 0x183c25085ee8877 0x22be1b683028eff 0xc623d9c7b30631 0x123c22048b18b1a) (w 0x22c410d8319096e 0x6ec0f443198f66 0x16ca247c0050046 0x3142d847b3818a)) (q (w 0x1a140ed48b181a2 0x17a40ba86089167 0x211c03b863e916b 0xc2403b8356916f) (w 0x22e6068826486af 0x7740ec80410fcd 0x1e6417282648083 0x134c324851903ba)))))))) (q (q (q (q (q (q (q (w 0x34403b83570a8a 0x103c3da41d982ea 0xd5e03b839485cb 0x1ed60fa80690c59) (w 0x17ea288c5110af9 0x8a22cdc6d70b36 0x696047808b034a 0x5b444486a904dd)) (q (w 0x8a6178885f041a 0x79a354c21305e9 0x208a36bc2c504d2 0x8f422e48bb854e) (w 0x22fe1848354917b 0x211236cc16b0db1 0xf1409b48c1830a 0x5ee0bd81ea9187))) (q (q (w 0x15ba462c3c70a5d 0x231e43181eb00f6 0x2326104820f02d9 0x232e1e583c70a75) (w 0x23121d7c3af0e1d 0x464005470f8796 0x10dc25483e4918b 0x14ac3308529099e)) (q (w 0x233e06a80f6919b 0x206a12bc07904ad 0x101c24a481b8fe6 0x1ff610287fc91a3) (w 0x7aa469c16f04cd 0x21243ea48d580ca 0x11b415284968fab 0x1db42ac83029093)))) (q (q (q (w 0x156637a836d06de 0xf9246bc2550d11 0x1984406c437101a 0x2366294852b099e) (w 0x4fa46dc7550cfd 0xafc09e48dd8c46 0xae437048df8c46 0x1b8615e813d09de)) (q (w 0x126246fc8df0a45 0x108420988e18eda 0x11a425c48e3855e 0x239e259849291cb) (w 0x23a620886ad0eaa 0x110c35683470605 0x23ae12f8140868f 0x76a476c17504cd))) (q (q (w 0xe1423348ef83de 0x1cc03784c691e3 0xd1e1c6834691e7 0x23d622c837f0485) (w 0x1daa47bc64f03b5 0x10962218445084a 0x10943b5c36d10a5 0x18dc3ed827290a7)) (q (w 0xba43128523017e 0x23e611a87208fb7 0x1fa413788631071 0x9641c74839830a) (w 0xee422e438f907e 0x23ee11a8471107f 0x2a41dc8631075 0xc9c1ee48fd81a6))))) (q (q (q (q (w 0xf7627f843b11ca 0x1d6236ec3a30db9 0xdbc3674759846a 0x10241b784448d9f) (w 0x10341da84988813 0xe8c27f48ff8542 0x5bc05f82729203 0x4ea482c1411207)) (q (w 0x1c82483c16d00b6 0x242614d8407042a 0x188630081f50c41 0x1842485c28105cd) (w 0x143c117490d8752 0x243e03587988a1f 0x24461f185650c92 0x160417384af0911))) (q (q (w 0x8b432886710a46 0x7ac0b78281058e 0x144c45c46518bf2 0x1804438828107ce) (w 0x7ac0b789110ca2 0x50c08a86110bc6 0x178a289c161121a 0x19462b286490f32)) (q (w 0x1944488c36107cd 0x156c488491380ca 0x59248ac7990c46 0xba413c827d03f6) (w 0x7fc042491785ce 0x245c16d82d70996 0x148c1f288cb0e1e 0xb5e3cc86230ab6)))) (q (q (q (w 0x1a042ff861f06c2 0x19448983a9074e 0x76a289c1430a26 0x159426989138c96) (w 0x1a41b083e71233 0x245248dc5df03ea 0x45448d491580ee 0x9f43fa4915922a)) (q (w 0x18b4312836704f2 0x1a43fac0d105ae 0x1a042ff861f03ea 0x24541d483a7074a) (w 0x5840a185130bae 0x246e31f83e68a27 0x178c068836100d6 0x187c03587f4923b))) (q (q (w 0xe9c1d286810bfe 0x144c0f7891d0752 0x5bc0eb45138286 0x2fc1648273035e) (w 0x192409f814101fe 0x60c40741d789a6 0x1fd608a86ab1076 0x203e0eb85651221)) (q (w 0x1fd63fa85d703ea 0x7ac0f481830cb9 0x1fd403280770bae 0x75a3fac5f90d56) (w 0x60c41d491183ea 0x4460db8110923f 0x248e48f89218016 0x2482088c1111119)))))) (q (q (q (q (q (w 0x714164488d8a0a 0x203a113c2271243 0x4442eb81ef00d2 0x12742fe47f58fea) (w 0xe6425686248bfb 0x15941b083e506aa 0x7d403481d70a8a 0xfea407c9230bae)) (q (w 0xd543048923860a 0x69c0cd8361117e 0x75c2a28115044e 0x7bc08885d700d2) (w 0xea42ff861f101e 0x58428986ab0fea 0x12bc1f145138286 0x156c257c48905ce))) (q (q (w 0x13bc31186310a46 0x148c2c084ae8a8b 0x12be28b86710cc2 0x21d63cc88751171) (w 0x1c8c13180ff0e9d 0xa042a284af01a2 0x16842d681430b3a 0x13ac2d445a18752)) (q (w 0x19240a0849d017e 0x144c2d244eb8aca 0x1ae4311874c8a27 0x68c17582b10a46) (w 0x24723a6c27703de 0x16aa3a7c143121a 0x1d3e3a785a18b42 0x1b8c0b6820b0c29)))) (q (q (q (w 0x78433382ca923b 0x118c48e82690306 0x18c433084890dce 0x7bc17585270a56) (w 0x7860a1881704ee 0x198424484a507c5 0xbac293852b0c62 0x50c0f085d703ea)) (q (w 0x1b5a0f0c16104ee 0x1b5e0b684638362 0xbac30c87c50a55 0x9dc36b81ef0416) (w 0xd6411384448daf 0xf9c07f83ff0c32 0x198409f848b0dce 0x149c29586230c62))) (q (q (w 0x7d403482eb0a46 0x7840b686d70bae 0x78613b81430752 0x89e16481c70271) (w 0x58436bc16d022a 0x1f161b083e48dcf 0xa4c14e80e70dcd 0xb9a289c5130e9e)) (q (w 0x148c39183e30246 0x145c33884d10cc2 0x1d3e08b800a8dcf 0x172a48ec2810bc5) (w 0x178c43a81ef02a6 0x24741d484af0a8a 0x7bc2228618923b 0x122c17583ff0862))))) (q (q (q (q (w 0x188c1ac86310a46 0x18bc09e867909de 0x3443738263045a 0x10c62f585d30502) (w 0x1844317c3a9123a 0x1b9e0a1851302ae 0x33c0658103098d 0x1dc48ec141027e)) (q (w 0xa1c2b281650c92 0x1c5c1f181f303e2 0xea42e183cf02a6 0xc272810a924b) (w 0x1bc272c09d0007 0x98c0a0813d02e6 0x151425787171172 0xea4492828101a2))) (q (q (w 0xadc1d4843102e7 0x1c8c08088f28863 0x15943e486490f32 0x54c38b83e304f2) (w 0x1dc3cc44af879e 0x12c424e846491e7 0x132c297857d066e 0x7c413e82790f92)) (q (w 0x156c17483e50de2 0x13b431185910a46 0x12bc1d383a511e6 0x17442f483cf05ba) (w 0x1b9c2eb84310c3e 0x144c0ab81430bf2 0x15f632e82ca88cb 0x19413882c303d1)))) (q (q (q (w 0x3fc09e813f017e 0x82444482c48dcf 0x1e40f681e902f2 0x1414355800b036e) (w 0x1d2605f8748924b 0x504327c64f03bd 0x5bc05f81af124f 0x24a613782710596)) (q (w 0x1bc03981010d7d 0x9c405f8141027a 0x24ae11e860e80df 0x1594324849d00de) (w 0xf8c0f981f1050e 0x172c1e781530e2e 0x1be1d489250bae 0x1652492c1c90591))) (q (q (w 0x165618383af06ba 0x1be308806f0c25 0x17f2496c14302ae 0x1d2416345fd847a) (w 0x159432485fd04e2 0x171c1e783a907c6 0x171e49685ff0c02 0x144c0ab814308ca)) (q (w 0x9dc38b85ca88cb 0x17f630985f90752 0x23cc3a688750ae1 0x15c62ff82770bd2) (w 0x14c23a4c49d0c35 0xee06583390076 0x4f409f8127019e 0x1d2411e82c701fe))))))) (q (q (q (q (q (q (w 0x13a433083e50ae2 0xe9c1d286230ce2 0x1c5c29185250a56 0x174437883cf05ba) (w 0x9dc2fe85ff0c3e 0x50c289815708ca 0x144e113816c88cb 0x17922b8c7bd0bad)) (q (w 0x152a3a6c16d0826 0x27c1bd810b09ce 0x139e1b0859c8217 0x152e2ce82050e99) (w 0xfc04f80190005 0x1c8c3ff87bd873e 0x15342f180d10f32 0x21d615b83e30ab6))) (q (q (w 0x152c3a688cd05d1 0x7ac2eb454b89ce 0x7bc032816f03aa 0x27604e850e83ab) (w 0x14ac330834f07c9 0x27413381d505d2 0x6401f82b704f2 0xd3c2728262869f)) (q (w 0x19c42a683a10032 0xadc01f810b01a2 0x107422185a6869f 0x7bc1ac8081085e) (w 0x163c17483e50962 0x1c8c1a785230ab6 0x1264230854b0f32 0x21d41d183a5092e)))) (q (q (q (w 0x1d404e4081893a 0xb9c0ea827904ce 0x154c296851905d2 0xd3e01f80d10ffe) (w 0xe8c24c80770ae1 0x19401f810b069e 0x2041e387990e46 0x2062f1849d056e)) (q (w 0xc3c38789170b49 0x3441f1839f07ce 0x10bc19b841e869f 0xcde25883e50382) (w 0x1694306836b05ad 0xe8c1d384990826 0x99c17481d5069e 0x13342a785230ab6))) (q (q (w 0x20406884ef0c46 0x1892040c22d02da 0x16941a7c07703ea 0x20416481b10bae) (w 0xb1c2f1811b01a2 0xecc1c083c28103 0x8dc09c84970096 0x5ac05b823904b2)) (q (w 0x10d41b085a68097 0xe8c24c83ff0826 0x98c1f283e305c6 0x188c26684cf0ab6) (w 0x169211bc4ef09e2 0x8dc3cc436b80d6 0x1e6211bc5e301a2 0xe062f181f511ee))))) (q (q (q (q (w 0x5b40d885d70b4a 0xb240d7836b046e 0x12c04084ad0956 0x55c025c2c7045a) (w 0x3442f1441f8286 0x107e20f8464885f 0x10d631183a30fb1 0x107a258c1ff05d5)) (q (w 0x15d4391441f822a 0x1b5a287c0d109cb 0x107c15382af01ce 0x147c16f40e788ca) (w 0x39e073861285bf 0x5e41c7820b1111 0x175c13986e70fd2 0x4fc09e8069017e))) (q (q (w 0x9c21c7c23d01fe 0x89c444441f8ada 0x39407482730342 0x3a61508497092a) (w 0x4e2113c5d90a25 0x89c00582c90092 0x8c407483250172 0x45416382a10d56)) (q (w 0x292073c0e708ca 0x3a624b80f908d6 0xe8c2e584af0bc5 0x178c4768602844f) (w 0x12be09e84ef099a 0x115405f802907fa 0x175c113849701d2 0xff6017822d1122)))) (q (q (q (w 0x89c2eb82091021 0x5b41fe802701d2 0x2b412282c301fe 0x2fc2574227805e) (w 0x3a611680e90f4a 0x1b2417482790f91 0xf1c25685c30a5e 0xe7c1f1830f079e)) (q (w 0x188c2a785230ab6 0x10bc09e867909de 0x3a41d1876d0666 0x3fc11381e50bae) (w 0x2b412282c3045a 0x3a6056800b005e 0x8e40f2c49d0c1d 0x50c08c80e981d2))) (q (q (w 0x89e23280e702c2 0x22da1e3c3cf0b95 0x214c2f1860d01a2 0xff60d881c50bae) (w 0xb7425587090b99 0x12bc19b82e8895f 0xe9424c83ff0826 0x156c1f183a3074e)) (q (w 0x188c2c884cf0a46 0x12be39184ed09e2 0x7dc2f2874d0689 0x12bc2f1451383de) (w 0x11ac1e383fd02da 0xefc0f2845d08c2 0x173a257c0ff058a 0x1e1c0f2451f893a)))))) (q (q (q (q (q (w 0x50c11384af077e 0x89e073816108ca 0x1fb22a5c03101f1 0x89c30945718362) (w 0xb142b885cc844f 0x5b423581ef10a6 0x148c22e86f105d6 0x1c8c2878623045a)) (q (w 0x49c01d83e48ae3 0x13a4330813d027e 0x148c292852b0c46 0x1bc400683a7074a) (w 0x2c1e782dd0e2e 0x45c2b8800d8b86 0xee07f8119077e 0x188c29186f10a3d))) (q (q (w 0x46408b800d0e46 0x182a006c0ff0076 0x7dc0ba8619109a 0xb140d881c90bae) (w 0x148c45c82eb03de 0x13bc311822d099a 0x17ac0b687230a1e 0x9dc15382af001a)) (q (w 0x3fc2328143044e 0xd4201dc0e702c2 0x1e1c24b83750746 0x75438c422788da) (w 0xe8c1f186870aca 0x8b412c849703ab 0x1dc40f85d686a3 0x13c417186de8a3f)))) (q (q (q (w 0xe943cd83368a4b 0xf8c1ae835b0ae3 0x148c2ad82e907ca 0x15d627686230b22) (w 0xf8c19c83a70ae1 0x148c2ad812705d2 0x13b431184e90b22 0xb7406887230eba)) (q (w 0x125c2308336824f 0xf8c1d183a7074a 0x1644291855b05d2 0x1bb219bc4ed0c46) (w 0x147c0b682c900c6 0x125c24c84570786 0x1e640ea8065058e 0x8b42e582dd066e))) (q (q (w 0x7560688227058e 0x89e03880750005 0x2a0eac1d503c9 0xb2410781b702f6) (w 0xf1c0ea417b82da 0x1194073803b0286 0x13a619b81408673 0x172a19cc3390bc5)) (q (w 0x19c429184ed8de2 0x15c611680d104c6 0xce413b82c70bc6 0xee01d80e70286) (w 0x175a073c76d092d 0x14943cc43399042 0x149606880770dde 0xd4424b84350f31))))) (q (q (q (q (w 0x1be21a8c0d104b2 0xc1e18383a706ba 0x226a01dc03b0c25 0xc941cb800b005e) (w 0xe5e15086ab092e 0x10d60b7804503bd 0x1aac08c892b083d 0x183a20fc49d0542)) (q (w 0x127420f858f8afe 0x164610e8852883f 0x119401d841f0c25 0xf9431e87988077) (w 0x5b2232c36100d6 0xec2fc451f8a3e 0x1b5e421816c8077 0x1b9e27784cd11a5))) (q (q (w 0xe7238cc0650f31 0x146c1d184bd013e 0x92412c828f092e 0x65400b81eb0a1a) (w 0x98c032803f02de 0x3443cc872304ce 0xa3e240822d05c2 0x15941b586490f31)) (q (w 0x1f661d483e28f37 0xf8c3f4c3a90b55 0xdac3cc47ed8f8a 0x1e6e0a1879a9023) (w 0x20862e888730f3d 0xf3c30f88710f3d 0x178a421c7ed1042 0xf923cdc8430f36)))) (q (q (q (w 0x21d61e388738f06 0x178c3cc86230ab6 0xa3c2f1489180ee 0x156c32485190a9a) (w 0x22442eb88750aca 0x1a42147c2ad01b6 0x4c1fd817703f2 0x65430583050616)) (q (w 0x99c45f835502de 0x133426c85410ab6 0x13c431184d70a06 0xf241e6853b09de) (w 0x119418387991012 0x16b443880d100d6 0x8b414785d30bd6 0x20442f1401381b6))) (q (q (w 0xa3e43985650c92 0x9240e082030995 0x1a440b687090872 0xe8c3b882e507fe) (w 0x156c45f83e70c16 0x13c431184cf0a82 0x1ac18387990a76 0x21c41e483cd01a2)) (q (w 0xf1c2e985eb0b5a 0x50c009851d051e 0x4e156815d02b2 0x56400981430f35) (w 0x104c444401382ba 0x248417841c19102 0x68436b800a8407 0x39406a87710e82))))))))) (q (q (q (q (q (q (q (q (w 0xa3e138826f0a3a 0x80c05f88a50c0d 0xe3c185c141117e 0x15942ad86490a7e) (w 0xd8403583cf07ca 0x8f424e85cf0b52 0x5740ac81430c26 0xa3c01d80130532)) (q (w 0xec00982990d56 0x14fc07f830a851f 0x15942ad85330c92 0x210c1d4836100d6) (w 0x8f424e861b0b52 0x15f42eb430b8c26 0x50409e807701fe 0x2fc42185650c92))) (q (q (w 0xc2c13880d504e2 0x5740ac8143051e 0xec00982990d56 0x175c03483808077) (w 0x8da147c1af0362 0x8b40b680810956 0x11942f3423786d6 0xa3c24e82370472)) (q (w 0x184c11bc5a5078a 0x4a416481430bf2 0x1842147c03b02c2 0xa0432143818502) (w 0x17ac30f80d10752 0x19443e2438f8c02 0x50c01d83c506d6 0x5ea147c28f0b42)))) (q (q (q (w 0xb742748065103e 0x34411c82410b96 0x13a20bdc49d0c1e 0xf142e582dd00ee) (w 0xf140bd85d701a2 0x178c0bdc5f90776 0xec14781570286 0x18bc2eb43c78c26)) (q (w 0x18442fc82b702e6 0xa3c0ab83c7071e 0x8b401d83c50286 0xa3e1dd82c682e7) (w 0x20220b9c03b02e6 0xeec2f1822d0a3e 0xa9c13b803b0286 0xec1478173055e))) (q (q (w 0xf8c03487e8871f 0x145c0f586610bae 0x344404826300ca 0xd143e182ea878f) (w 0x1a041f185650a5a 0x55c1e385df0b3a 0x9dc01d83c50286 0x68c40c822d0856)) (q (w 0xe3c12a82b10352 0x17f430842b182e6 0xe3c0b981430562 0xc920b9c03b051e) (w 0x24442fc42b18726 0xf8c2b285a500d2 0x22240d885d7064b 0xe8c07282730342))))) (q (q (q (q (w 0x50c1508497092a 0x55c0b982b1078a 0x4a601d81290592 0xc941d4880f0b55) (w 0xc960e281b10bae 0x1fb21c7c3a90fe9 0x1a40fa81d70aca 0x16921e3c3a90b56)) (q (w 0x55c0b981430fea 0xea41e385fe8857 0x22342eb83c50856 0x50c01d817302ae) (w 0x16b41c7861e878f 0xf8c4148644871f 0x50c30883a903c2 0xec0ab8231078a))) (q (q (w 0xf1c14e80e304ee 0x5cc11d8129047a 0x107c0b940e38bf2 0x50c2e341298c26) (w 0x4a4071816102e6 0x17f43a4861e83c3 0x8f40a181e1078f 0xa3c09480e302e6)) (q (w 0x229420b40e38076 0x3941da81c104e6 0xc2c14c8497092a 0x80c0ae81430562) (w 0xa6401d81590776 0xeec16380e30026 0xc9c1db40138076 0x125c24a838d0077)))) (q (q (q (w 0x6c410481e881c7 0x18140ec85e48253 0x1dc40441738bf6 0x9fc3df85b08383) (w 0x5043de839c83b3 0x156c324854d0cea 0x5020f0c0c50aca 0xac6062827f80ee)) (q (w 0xc2e107817903d5 0xe3623a82a7092d 0x12ec12281c91141 0x2a407c441791ca) (w 0x13fc2398245014a 0xe3401882af0dd6 0x107e1c6816d0153 0x2a215c8a10489))) (q (q (w 0x1aba232c73f09f2 0x7d429681d704ee 0x135e2ec816c8957 0x160a26cc24d0139) (w 0x12dc25d8461078a 0x105e20b82c689d3 0x1f2c1ed81150ee6 0x19fc47244f982c2)) (q (w 0xb2228fc4ff076a 0x15f60e484b90776 0x15f420f80f10a3d 0x1ac22d0c15708d2) (w 0x1f5a2e3c16b0392 0x11d412280090372 0xf0a2e9c5c7105e 0x1db420f45fb815e)))))) (q (q (q (q (q (w 0x16842e984210846 0xff22d0c01302ae 0x12dc16483c50726 0xd7c36643fd8976) (w 0x6b40f781730c03 0x175c1f587eb031e 0xcb419e843f000e 0x19fc25a83c3091a)) (q (w 0x3bc07886e502da 0x107c1d183b50766 0x1c08b80af07fa 0x16844278789048a) (w 0x4c27c81570286 0x3be29a82c4815f 0x5ce05780f1910e 0x11020c7c28f0975))) (q (q (w 0x63a147c4130446 0x2be00980af02e6 0x6bc0b9c8b307c9 0xcf625d82c9078a) (w 0x19fa147c8e3051d 0x1bb41e143fd876a 0xb1c25d8521124a 0x1f2c1ed81150972)) (q (w 0x10fe47985e8883f 0xd7c27cc56309e1 0x14d630b843f03ee 0x18d22b1c1f70c01) (w 0x158c2f287230502 0x3fc1dd86c70752 0xd7c46c864c8ac7 0xa040e045a183ee)))) (q (q (q (w 0x120c31b81da8383 0x179403b81f706be 0xb1c0d7822d0382 0x14d40e0c5630592) (w 0x14841e14483883a 0xffc3c045218972 0x156c242822307ce 0x188c230816d0c62)) (q (w 0x4fc25c86ff09de 0x14d607f83bb0586 0x159404684d311dd 0x19fc1f1803306de) (w 0x1240278521078a 0xb240d781b900a6 0x175c07780770a6a 0x120c21186110752))) (q (q (w 0x202c45b45358bae 0x7042f4861701a2 0x99c36788b48383 0x63c25d822d0cfe) (w 0x34427784cd0bd2 0x13a221fc5e9087e 0x1212274c3a90502 0x134c31881db0e72)) (q (w 0xb242b2855d035e 0xf141dd846107c6 0x1dc300c4bb096e 0x14d40e0843f0752) (w 0x1012303c5d70286 0x112c233825102c6 0xbec2bc85690ea2 0xc241af835b0a6e))))) (q (q (q (q (w 0xe7c1f383e30706 0x18c42a7855b0ffe 0x16541d484ef0c46 0x17fc2ef80d10f32) (w 0x128c0a1860700ee 0x2bc20f81610bae 0x14c3ad40af8026 0x239425d86cb0786)) (q (w 0x1f2c1ed81150972 0x133c384860c82c7 0x94603b813f09e2 0x3fc12883ff11c1) (w 0x10741508925084e 0xbee0fb871c84a3 0x4643b984d70015 0x112e15086ab0776))) (q (q (w 0x20bc1eb86cb0785 0x176400580530852 0xb1c11e823102da 0xa84355844b0592) (w 0xa3c0b6425184a2 0x108c077828f8462 0x112e2eb814304a2 0x222406a81b50fc5)) (q (w 0x1264019841501f2 0x2f4150876d0606 0xeec1eb83930592 0x58c25d84b7031e) (w 0x135e42782a10d56 0x198421c86dd07cd 0xba4294852b099e 0x135a294c1f706be)))) (q (q (q (w 0x1aac0b181610896 0x112e00980af0542 0x11e2303c8e30881 0xb1c0b6823d124a) (w 0x18d614e82930c5f 0x2c01788770119 0x225423d82ff06e2 0x220c0e78427039a)) (q (w 0x12e4355816b0392 0x5fc00544278976 0x464213856d04e6 0x2320bfc6ab0776) (w 0x124027867f06de 0x6e402985210446 0x18bc49280310f4e 0xb1c11e823108f2))) (q (q (w 0x24a2046c17f0592 0x234009417f80ee 0x4c225841f02c2 0x21042ff436f815e) (w 0x1184306835f0b42 0x5b41dd84b91106 0xa7414982770c5e 0x2bc225836f084f)) (q (w 0x2be00981430bae 0x211a1b7c1670c5d 0x112e0fb835f0ac2 0x175c3c1859b02e5) (w 0x110c1a1837282e7 0xb7430c43438eaa 0x198c326447b8b9a 0x23ac0ee4561908e))))))) (q (q (q (q (q (q (w 0x14b426986490d5e 0x19243cb456d83ea 0xf940d785650592 0x1f222ffc78302e6) (w 0x15b43e046438a5e 0x6f416f456d86c2 0x105e20b82c885bf 0x76c144828705bd)) (q (w 0x14b426986af05d2 0x135626a852285bf 0x33412f84d30081 0xf9445b85650192) (w 0x107427c404186be 0xf1409184bb027e 0x9e413e82e90082 0xd7c03b85a111b2))) (q (q (w 0x1354175404183ee 0x33646d84ba8193 0x97e1e683c90a75 0x97a13ec3c507c9) (w 0x188c265855b075e 0x48c064813f0512 0x135603b82d505b2 0x40c00d84c904bd)) (q (w 0x4fc0ee83af0132 0x14ac31186370cc2 0x135417486250a46 0x156c1d744c980ee) (w 0x1f2409f852f0c46 0xf3403b82d50246 0x7d416f43af8792 0x1356068834e85bf)))) (q (q (q (w 0x1b7a27cc2790109 0x172a2d0c4f10576 0xc1c16b463785a2 0x167c2fb80d106c2) (w 0xaec1a742d78bba 0x127c28385ad0c42 0x1dc068879909e2 0x188424f85ea8c43)) (q (w 0x1ed216bc07705ae 0x1e641b081f509f2 0x1dc2ee859f01a2 0xd3c15d81da89f3) (w 0x13c428385a503ea 0x188603b80d10f32 0x50c27cc4f90bc6 0x22fa322c0af0bae))) (q (q (w 0x1d1a331c1750cca 0x50431183370a46 0x34403b83cf05ba 0x19962ee85f70b8a) (w 0x1994348c49f0c25 0x97c203871e8ccb 0x5d413b84cb0bda 0x5c61ca862d02e2)) (q (w 0x5d41f287770bd9 0xb8c26588b904be 0x17c40b881ef03e6 0xc1c16a82d90082) (w 0x156c27784cd01a2 0x10603b87990c46 0xf8c1f283a50e29 0x7cc13c84cb04be))))) (q (q (q (q (w 0x10431282e703e2 0xc1c31185230ab6 0x171403b80d10f32 0xae429240418bba) (w 0x240430741718576 0x180a15cc3090e16 0xae4306860f0ab2 0x7dc13b85cb020a)) (q (w 0x5c431282e703de 0x1e6425086230a46 0xae62f180d100ee 0x175c0a186650082) (w 0xe56057864502ae 0x12243ff80a10899 0x7c40f986310a9e 0x1e64316880909de))) (q (q (w 0x17d403b83a90502 0xe04173444d81a2 0x1e640b886230a46 0x97a0b8c44d00ee) (w 0xa1c0f883818996 0xb9c17483e30512 0x4fc31185230ab6 0x1dc16881050b2a)) (q (w 0x17742f486810b86 0xe54322815702e2 0x17e405785d70286 0xe5605785ee82e3) (w 0x150c1aa85570e29 0xd5c284839909a2 0xe941d3807703ba 0x7dc42985f086af)))) (q (q (q (w 0x6840b6835703de 0xe34239886502de 0xe8c24c849709fe 0x97a2a1c2a10bae) (w 0x155c31d83e306ba 0x13ca1aec4d10cc2 0x77416a82d9032a 0x142429582e905d6)) (q (w 0x125c208802c8aaf 0x1692016c2a10932 0xaf4456464583ea 0x1b1e24f85ac8d63) (w 0x1b2e35280770fb5 0x1b3620988f902d9 0xb3447286b10b51 0x1ac603b87db0942))) (q (q (w 0xed40e1848d0971 0x1ac40f7812d005a 0xa840a1816107b6 0x5c41ca86910bae) (w 0xff61fe84fe805b 0x1f6c250851f0d4d 0x4fa28fc2a100ee 0xf1425c433b8676)) (q (w 0xe8c353c55b07c6 0x4fc27f84690c46 0x50c358c8030c2a 0x1edc07346cf8542) (w 0x18ec1f18359078a 0x50c27f84690746 0x188c2ad860f0542 0x1dc25086cf0676)))))) (q (q (q (q (q (w 0xb40ab851f03ee 0x2bc2eb81430d22 0x2372016c39502e2 0xba431485230582) (w 0x50413b890281cf 0x134c32486af03ba 0xd8431d85650a5a 0x54c2e281570b3e)) (q (w 0x24720a9c0770286 0x15943e482c18c92 0xf3c38b83e3050e 0x7d42cf81570b8a) (w 0x1dc1d4814302a6 0x18ec16f856482a7 0x167c0b083610236 0xf8a16fc0770286))) (q (q (w 0x9cc12f80bf0c7e 0x9dc144816f0996 0xbac0ee82d505b2 0x14fc455439585d2) (w 0x10142ad84450612 0x122c1f1856907fe 0xb5417183af0982 0x1dc1ae85870b2a)) (q (w 0x7c40fb81ef0752 0xb042b243af83e6 0x1f24265825f07c6 0x17c41d782e7050e) (w 0xe540fb81f103e6 0x17141ae852b0a12 0x16540a982df02ae 0x50c2fa83a900ee)))) (q (q (q (w 0xb0615e813e82a7 0x39c16fc0770b42 0x54c32280770286 0x2bc2eb8171005a) (w 0xb7c03b80e6872b 0x172c1e4864281cf 0x18ec14383350b2a 0x148c2ad82e707c6)) (q (w 0x184419d83a90c46 0x55c073863700ee 0x175c0a18153072a 0x17e40168171015e) (w 0x5bc13b8272805b 0x141c29181dd05d6 0x1262057c4f10c46 0x22943014153880e))) (q (q (w 0x5443ed4171817e 0xcee03481f505bf 0x5b21cac88702d9 0x22e22c3c3950b8e) (w 0xffc21c45a18ce6 0xf861d183e10932 0x171e47285870975 0x18de0b684150f21)) (q (w 0x1db231fc23901dd 0x4d409884970692 0xd2605b82a70ea6 0x130a321c05d0115) (w 0x1684175467385b2 0x129431945a182a2 0x5ec16346cf895a 0x9e409380ff03aa))))) (q (q (q (q (w 0xf3c240815104ee 0x2224163417b893a 0x1b5e0da82c883ab 0x225236ec05b026d) (w 0xe44052405180a2 0x2221c8c0fb01e6 0x5b4164805b038a 0x1dec01785d910ee)) (q (w 0x1b9608c874e8dbf 0x1d942ff83230849 0x71409b83c507aa 0xd240b682c9038e) (w 0x3442f54425822a 0x166c31280810ddb 0x2062eb807702a2 0x1d94312804b0dd9))) (q (q (w 0x12641a283b503de 0x175c03b80810826 0x2060a88167022a 0x14942f582370095) (w 0xb1c164822d035e 0x175c03b84250102 0xb408a834902a2 0xb240e381308097)) (q (w 0x1d943aa85fe8103 0x71c0e28137078a 0x8de08a89250592 0x5442f484d50b55) (w 0x1e64140854489ab 0xea448a859d0b5a 0x12b42b6454582a2 0x17a42d5861f09aa)))) (q (q (q (w 0x151603b81510a8a 0x105a025c5d70096 0x45420f83db0ee6 0x54411b816c882f) (w 0x1ae415785d700ee 0x105c0258545022a 0x242025c5d7005a 0x4dc0e287650646)) (q (w 0xbc0b6805b0592 0x2d40054237822a 0x5b404086d7082f 0x181211bc115046e) (w 0x5d40d6840f0826 0x1b6c0ef454582de 0x244c0f781f70a8a 0x13bc27884cd0a0e))) (q (q (w 0x15160a880d10f32 0x18a412782db09e5 0x54416481af0192 0x15142f584810a26) (w 0x8dc0b381910062 0x45403b80db0692 0x20242f242378bae 0x8b40e281f710a6)) (q (w 0xb1c16480c90172 0x1dc0b681510102 0x8dc13b86b9055e 0x43211bc1150bae) (w 0x8dc1ed8163016a 0x12743878574821b 0xa0413c861f0f92 0x1894311852305ce)))))))) (q (q (q (q (q (q (q (w 0x5440688799060e 0xb8c404423780ee 0x141c1638913045a 0x5443cc823709e2) (w 0x4542eb85e300ee 0xb4025810d083e 0x43636b800a8097 0xb6e15081510849)) (q (w 0x26406780390015 0x146c268813f0282 0x76c127828d0a12 0x1dc0a880c90c52) (w 0xd2c096403984ba 0x1764146c03903de 0xb240d782db0322 0x1aac240807701b6))) (q (q (w 0x58c2eb81150542 0x22216dc2a10d56 0x7141cb807f01da 0x222402d80810dae) (w 0xd2615086df0592 0xd2e0f786b50015 0x1d9216fc07705bd 0x13c09b808b0646)) (q (w 0xc4164800b00aa 0x58c16d86df0692 0x54415086ab02fe 0x752027c1150bae) (w 0x230c1924163822a 0xb41c78163038e 0x8ec164841f02a2 0x16a216dc115058e)))) (q (q (q (w 0x3240fa85ad093a 0xb1c11e82db04ee 0x107c08a81510bae 0x1fb216dc5d700ee) (w 0x75c16f8565095a 0xb6c14e838f0c8a 0x107c2eb807702a2 0xb6e016804b009e)) (q (w 0x127425687d90c35 0x5440eb82df0aca 0x1b7c08641d780ee 0xc96355877b02da) (w 0x1fcc20c849d0c29 0x3ac1f5808900fe 0x16c49280810dae 0x1d9409b408182da))) (q (q (w 0x186402d89250eaa 0x7bc0fb808102da 0x54416380c9047a 0xc9413b877b00ee) (w 0x2062eb8115083e 0xb24309834b03ad 0x1aac0a8817f047a 0x204018829d0bb2)) (q (w 0xb6c20f81150bae 0x12e016804b009e 0x654279856d0b31 0x93c0de82dd095a) (w 0x3240ed82e903ba 0xcda027c07702a2 0x5442cc83cf05ba 0x2040fa804e8103))))) (q (q (q (q (w 0x148c27885070902 0x93c174404f8c46 0x21c40fa86af010a 0x148c03b81510b5a) (w 0x1dcc2e340818c46 0x4fc0278081010b 0x54403b80ff0776 0xf94330855681d7)) (q (w 0x167427383cf03ea 0x54402787990b86 0xf92027c48100ee 0x16742738083024a) (w 0x149426d86610b86 0x5440ed86290a12 0x2494221412580ee 0x23a41a8837302da))) (q (q (w 0x149404283c507ae 0x7d4096859d0b5a 0x8b40d7812503de 0x175c0a882c70592) (w 0x3ae2eb804f01d6 0x239425d824501e1 0x45c09f808101e3 0x1dc0a880ff0776)) (q (w 0x70a0dec1690bae 0x104c2a284990652 0x7d4096859d0b5a 0x6bc09241c383de) (w 0x49616382c9045a 0x13c07581bd0386 0x13e2eb807701b6 0x166404282dd0101)))) (q (q (q (w 0x188c29182e70d5e 0x54407f83bb027e 0x20242ce40eb80ee 0xb1c064822d03ea) (w 0x9dc15780eb02a2 0x12c2eb8077009e 0x179c1e78126809f 0x9243c3849d0b9e)) (q (w 0x12040a880e9095e 0x21430940c981fe 0x3c430940e98776 0x3a40b481170776) (w 0x12c1df81190192 0x5ec2e540c9809e 0xb1c2f181510ae2 0x5b4429860c81d3))) (q (q (w 0x2141e283d306a2 0x18940f781f70c26 0x1dc0a880d10a4a 0xb240d782c7045a) (w 0x1d340d640eb8bc6 0x77c0f781f702de 0xe8c1ae85090aae 0x15142e185eb0152)) (q (w 0x36c0b481670062 0xb1c240807702a2 0x3a407582c9035e 0x13c02585d70192) (w 0x182c0e4884c8063 0x22e41168175058a 0x11ec2f5816d1012 0x19340f78085001a)))))) (q (q (q (q (q (w 0x133429182e705d6 0xeec09f84ef0c46 0x178a006c15101fe 0x1dc163822d1012) (w 0x9dc15382af001a 0x175c03b81510062 0x3ba006c04f0096 0x12e4241888310fe)) (q (w 0x1352018c5d70976 0xe02027c1511216 0xb5416c80310322 0xeec0688307009e) (w 0x20843f688430a46 0x3fc09f86230ab6 0xc60a885d700ee 0xc42ce86810a65))) (q (q (w 0xb7430f403181fe 0x54421882370ba2 0x704274843e810b 0x5442eb80850a6a) (w 0xd6429a86c0810b 0x18ec21885630992 0x170c34085e907c6 0x188c2ad8031010a)) (q (w 0x1dc0a880ff027e 0xc6006804b0bae 0x7d409683af0b55 0x156c489804f1042) (w 0x13c431185070a46 0x175c03b81510f32 0x16740fa8124809f 0x702027c5d7009e)))) (q (q (q (w 0x17a421885350c02 0xc402780850d02 0x12c2eb807702a2 0x7c1c8400d801a) (w 0xc606a873f04e6 0xa32027c2dd0675 0x8c40da816d0322 0xb240d7815102fe)) (q (w 0x2c2eb8481118a 0x4b42098606810b 0x36c0c8803903de 0xa8435584810bae) (w 0x2a6355810c8073 0x222416481af0071 0x5442eb817f0152 0x36c46280850542))) (q (q (w 0x3415080310d56 0x231201cc02d0096 0x79430940858d56 0x2140bf823d0153) (w 0x3260a882a10062 0x135c1288925051d 0x5442eb82a102fe 0xc401c80850192)) (q (w 0x12c2eb802d0542 0xc40424039801a 0x1744378861e810b 0x148c04282770bfa) (w 0x54407f813f0c46 0x32421380848193 0x175c03b8151005a 0x12ac27585ac810b))))) (q (q (q (q (w 0x1bc0a888430aca 0xe42eb807702a2 0xf1a037c04b001a 0x54403782c7047a) (w 0x12c0068039010a 0x159427a80f280df 0x19fc3f680a5006a 0x14c29083c507a6)) (q (w 0x1dc164862f0372 0x175c0bf823106de 0x1bc31a808d02a2 0x12c0168039010a) (w 0x127c2f8400d801a 0x190c43540358c32 0x125a01cc00b005e 0x21ac3b6803308ee))) (q (q (w 0x12c1ef84b88097 0x362037c2a708ea 0x21607d808b0042 0xc0c046c41502d9) (w 0x126431b8496814b 0x17406cc76d0193 0x3a636e88bb026e 0x73407d834d0ed9)) (q (w 0xbc04580910042 0x12b421e86188117 0x2240f782e907c2 0xe8c24c80fb0042) (w 0x22c1ac83e50c76 0x1862045c02f02a2 0x2e41f28853095a 0x7bc048813b06b2)))) (q (q (q (w 0x9dc32682eb05ce 0x544005802f0116 0x12b42fb408b80b6 0x76c17483e30576) (w 0x24407d81ef0746 0x69403f802f0042 0x1fe2eb807702a2 0x3dc07e801d0cf5)) (q (w 0x7602e812b0eda 0x117c0b687a507d1 0x4ea075c24308fa 0xe8c24b80eb016e) (w 0xc8c1b8863b0602 0xb5c016807f06b2 0x141c1df83bb021e 0x188c2ad852309e2))) (q (q (w 0x175c03b80ff027e 0x1fe089800d02a2 0x1db418184110931 0x3ae075849681e3) (w 0x3ac076884b0121 0x3ca048c13b0172 0xe4005802f0042 0x126201cc091016e)) (q (w 0x1db40b680918826 0x1fc01c836d0096 0x156c04583bf003a 0x13c426786230a46) (w 0xf0403b80ff027e 0xb5c089810f0776 0xb42eb800d02a2 0xeec016808b1176))))))) (q (q (q (q (q (w 0x148c27884cf0782 0x3fc09f86230ab6 0xb5c089810f00ee 0x762eb800d02a2) (w 0x1db401983230109 0x16c09b83d90eca 0xe405a81308073 0x164401a403980b6)) (q (w 0x1b741e283d50ac2 0x175c0a8803904ee 0x4d405c80a48073 0x174025876d0932) (w 0xffc225407f826e 0x1db40788499006a 0x1fc1e283d907aa 0x7401c88bb02a2))) (q (q (w 0x175c0a8802d05ae 0x54427c401d801a 0xe617d860c806b 0x1fe25d841d0846) (w 0xe6210841d0071 0x12ec01c882301b1 0x4fc27884cf00fe 0x175c03b815101fe)) (q (w 0x1bc07483db00de 0xb400e83db006a 0x3f200ec00d0bae 0x3c417f80b9006e) (w 0x1db404880358eda 0x2e446740378542 0xa843b680f1006a 0x4d201ac0370bb2)))) (q (q (q (w 0x23418180b90726 0x12c3b68499092e 0x2e409940378542 0x2dc079403987aa) (w 0x1c8413680fa8097 0x11cc18188ff0656 0xa843b68499092e 0x2161ef87f680ff)) (q (w 0x2141ee807f10c9 0x1fe150816b02ce 0xa843b6838d0191 0x13fc0d08864810b) (w 0x2dc023408b8932 0x22e045816c808f 0x9cc12381a10875 0x16409980e104e2))) (q (q (w 0x22c0b685d90016 0x3ca045c3df0542 0x34c0b68273033e 0x2ba045c08b016a) (w 0x43c09f800b01aa 0x2360a880ff0226 0x2c19580d501f5 0x4dc05c80570606)) (q (w 0xaec2f840a5826a 0x2be2eb81730896 0xf1409a80b50149 0xffc16f808d015e) (w 0x1db401a84990b36 0x175c03b82a102a2 0x32624f859e814b 0x23409f81f50102))))) (q (q (q (w 0x36603b815101fe 0x3641ec805f026d 0x22202fc5d7014a 0x2c0f7802f10ee) (w 0x16c089810f011a 0xf14225860c805f 0x12641ff80f1026e 0x175c15081510eda)) (q (w 0xf6409b408980b6 0xbc01c8089011b 0x16c2eb80770542 0x7c025402f80be) (w 0x3542ec827302da 0x17dc04082c0803f 0xffc16f80af095a 0x1db401a84990b36))) (q (q (w 0xa842eb807702a2 0x16420b8134806b 0x199c01a83d9026e 0xd6150802f003e) (w 0xd401b805d0119 0xa84017801f0cce 0xd6150808a805f 0x199c01a806f008d)) (w 0xa8403f8085003e 0xb400e802f07b6 0x1d801a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2139948428184489377798),(6,864793944470528065),(9,138551015776409),(10,15090940898555117887506),(14,9187343335503860801601),(21,8560329705972183711912),(22,105564794527897),(24,6789226065828324253831),(28,7859033637662647066764),(29,128107668996248),(32,5132066180085202666155921130250272),(33,1504383700329660486),(38,792729753094414482),(39,55617339773589610435944465),(40,1094477526070419595),(49,128104850071694),(66,9335174009766716735641),(72,1121528812863422633),(77,103375480515559020693192784),(78,34456525915544701768908806),(81,121508115734677),(84,2064626),(85,116009685147786),(100,102264246083600),(102,139104396083376),(113,1121530462466408600),(115,292766414593712160),(119,102816284000428),(133,34457485285851971472023562),(136,6899911046515867754649),(148,842269349196734606),(150,1080959577744744497),(162,1288059731944095769),(169,1121528813870317752),(177,842273747176325277),(178,222104838832168),(184,6899911046515665977367),(199,139104060137650),(203,824254950418882710),(234,842273747176325274),(236,1116992773347090489),(240,13023797664694136963097),(242,1982589),(257,869297544769151130),(275,261224173362364431),(276,869297544769233071),(281,828762948898177171),(299,842269899086766219),(303,224306613780509),(314,824256600088977543),(318,193528878202912),(319,157233317150742),(341,136902151102633),(344,157233317150745),(348,42041886137346601798718595987210100768),(367,6789226013595078623279),(370,1121523315305357481),(387,4899209238),(389,824254950418817166),(396,139104932995265),(399,127558852821209),(400,9150666051479267508390),(401,136903225057464),(407,544986136809275417),(412,842272097640333358),(413,6789226013595078615057),(414,5132033993945379341221385044492302),(416,12886081569),(417,1085497267400867984),(418,1135039612819210412),(419,1085489020795486384),(423,2398346971400554856465),(425,183626025746446),(427,3283736643743487623197),(430,15827702767746279514126),(437,1179663),(444,12619077211921706516556),(453,133605831123122),(454,1139547609419391129),(458,1067455928105058472),(478,139104597205147),(496,111230362711819051514667056),(505,136355079839911),(510,9335174031209743712409),(516,1085494517279621265),(527,1139547057717362845),(533,73146727512274246242238635),(535,1490967),(538,11142585547498675355659),(541,1139547611231748280),(550,74960263297668294092644384),(561,6899915550115562381485),(562,842274297670418578),(567,139104530301141),(572,1139547061408858292),(575,76171477315273469722001586),(583,6862981525173181931655),(584,131957033476281),(600,11806208971938969419793),(606,213856219643910),(607,571996609764109550677930729494),(608,216057524879400),(609,213308745809960),(610,396361849333039126),(611,222652312666118),(613,224853617901608),(614,3449143),(615,3481969),(616,3514655),(617,3547439),(620,35365286342613526883942406),(622,3547409),(623,3449113),(624,3514649),(625,3547417),(626,2066283061724913549334),(627,100065222467638),(630,11806618837439822102560),(635,4575211411229903487004),(637,213310893555784),(638,3318109),(639,1139547611231617208),(641,3350823),(642,828762948495417479),(643,3481903),(645,1544801200426909752),(646,106114953126063),(647,252231819058216986),(648,3055923),(650,157786093256736),(652,3547447),(654,869297544769192109),(655,344407131318339850018820343174010004430880),(660,75262421181772287288139808),(662,3547457),(663,222656742391880),(664,3099395317538511470598),(665,5905793041),(667,220457719136328),(668,1950089428668399638),(669,224306009833544),(671,3383631),(672,3481935),(673,2821383219759840095920020617169348981602648093),(675,3187027),(677,65288783422201560281809041),(678,3383639),(679,3449175),(680,3514711),(682,1094501167382618295),(683,71116131824593964777567902478633205774),(684,75264598474125004569256081),(691,3383655),(695,1094477525801844870),(697,8597223194669492920498),(701,869287647553724561),(702,1139544862049657005),(703,133603213631642),(705,4464634533977927385120),(706,396361849333039129),(707,8929291587603662274728),(709,4206235996809310306322),(710,136902151184556),(711,102816619380850),(713,188021991727129),(714,66525352689678),(720,292764765796040742),(740,1035930179346415643),(745,5132066197012304327931928233009326),(746,14832836817),(748,100616656593031),(749,9150454355355390812312),(765,990902980709662867),(784,5312955059643414339616),(785,3383583),(787,176473763954710),(789,1117024659184681049),(790,2398328957551801188366),(791,76473708517959602950963354),(792,3449209),(793,36574286084320138514333728),(796,4464634531778367258656),(797,193519952724033),(798,2892063),(799,1094477525936357548),(800,837765749099577482),(803,106114617548960),(804,3547423),(805,12550619179),(806,11806425149669892284448),(807,1292558934397468686),(808,194076016377870),(809,1364693503376097294),(810,139104596893867),(811,220455571390504),(812,1044962122311065775),(813,869287097797910673),(814,842269349062525062),(815,842273747377537158),(816,3514721),(817,3800389597394148646926),(818,623997042295111205533688127520),(820,3099395317540793450536),(821,1139531664957218976),(822,106115288629401),(823,1040432131049119914),(824,3383607),(825,14314966168712985772061),(826,157232310468633),(827,396355252263272470),(828,396360749821411350),(830,1040432131183337622),(831,16980353224),(832,136351656386614),(833,2892119),(834,2892079),(835,3394597262067920928800),(836,132504104665263),(837,1139547611231699122),(838,842273747645841542),(839,111230030526305587991805976),(840,2064443),(841,1139547611231748312),(842,2744607),(843,360326455244308497),(844,1085494517078286505),(845,106114953109664),(846,132504104575136),(847,1085473625149341856),(848,396355252263264270),(849,1044962120432017583),(850,1134992872366907451),(851,1855622151072841760),(852,106114617442449),(853,842274297670213779),(854,132505715417264),(856,42041886280956714443217516701803610126),(857,1089973926376145066),(858,6494024117452704669832),(859,12549775403),(860,102816753819802),(861,6899915548466227757198),(862,9150454355355659141272),(863,1918659564040838266886),(865,455616342022563348727372857480),(866,13872496542762075086873),(867,138548129259536),(868,19647258430258388293386262),(869,5111622837368789891062566918414368),(870,5050921703014736480825304619008172),(871,37783396393906147640672288),(872,8929066406522781909138),(873,1693488158186602552),(874,1693481561116835896),(875,102815948292235),(876,1116998273120706712),(880,2250768520160596983830),(881,1094477526070509718),(882,12550627462),(883,1292624905967648790),(884,193520220766233),(885,136905573990569),(887,2066283061724913516558),(889,842272098110234792),(890,1121528813870252208),(891,188572150399008),(892,396360752371597334),(893,106115221397657),(894,710650428004830577800832614425),(895,134702725243050),(896,157785824821280),(897,396360749821411342),(898,1085473625149415596),(899,1288061931168702486),(901,396355253806825498),(902,1085494518957400233),(904,869295894494970001),(905,13873091075089707499576),(908,157239759790112),(909,194065949999118),(910,202317723697200),(912,8486331036855090659496),(913,157233854021658),(914,37481017459623294560436276),(915,12550815901),(916,1121523315976634537),(917,127558852821192),(918,1121530463808970968),(919,1139547611231781064),(920,1121529911972389045),(921,4464634540574997348384),(922,170428060852274),(923,5369282585),(925,1121528814205984976),(926,157232310468625),(927,101167352135815),(928,1121530462130938039),(929,15201256648396795215928),(930,12655605966224877092920),(933,139104932823253),(936,931039717331005828323848421448),(938,132506990485680),(939,1085495067505336465),(940,1139544311555612853),(942,414375148330893334),(943,1396214294534086678),(944,842274846687944858),(945,1094477526137757862),(946,14832697501),(947,136902150979737),(948,136902151168176),(949,132505379938449),(950,136903761952921),(951,1121502421899804825),(952,1121523865061171353),(953,139104932823221),(954,131957301805227),(956,1121529912375042229),(958,1121523865061089449),(959,1982650),(961,1179729),(962,235851150393376),(963,1121529911972421813),(964,139104933011692),(965,139104597450925),(966,133056410730662),(967,9187564044322335940742),(969,102814673199251),(970,1842034374364004401),(972,157233854021646),(974,508966138500808736),(975,193522167316512),(976,139104395952333),(977,1139543212782157992),(978,1121523315305160857),(979,9335169527061635563692),(980,4169432583401338306577),(981,1139547609419415733),(982,2066283061724913541134),(983,139104530170037),(984,132504104632497),(985,102264782405655),(988,139104596926637),(989,623997044361371742119478616244),(995,224854087524358),(996,1819489987075645487),(998,792729752825897095),(999,869293696008650897),(1000,106115020095641),(1001,106114483224721),(1002,69822329064270008021229734),(1004,193522167414816),(1006,1657454962584191024),(1007,133606099534002),(1008,9335169526511208620205),(1009,98416425255046),(1010,130304208887976),(1011,18438037404183536125165574),(1015,139104060088499),(1016,132504104665261),(1020,1121528814205796553),(1021,508945242947534865),(1022,1657386792259166225),(1023,188022394601527),(1024,106115020071065),(1025,1080966175620202523),(1026,1585335794216992797),(1027,1121530463204548777),(1028,252231819058216974),(1030,111234163051846609098113056),(1033,102816149790890),(1034,102816149790893),(1035,842272098177376424),(1037,127008760971407),(1038,74960485203602560897114264),(1039,102816082665626),(1042,102816753819818),(1043,106115154313361),(1045,98967926169768),(1046,101716906614955),(1047,139104597442732),(1048,1121502421899878560),(1049,792729753027223687),(1050,96217066512527),(1051,96768768532615),(1052,1040432681274704047),(1053,828762948562706598),(1054,132503232192687),(1055,134156727853234),(1056,544999331955408928),(1057,12987642871347533709344),(1058,130303873360038),(1059,193521630543904),(1060,1121529912375124149),(1062,1121528814205984944),(1064,6899915549015916511403),(1065,9187564032777598115985),(1066,1116992773347287094),(1067,1121523865061171383),(1068,16644243545),(1069,1103483076057931942),(1070,1245273),(1071,106115221545133),(1072,869295895233290408),(1073,96768768655499),(1074,8929061902373466046630),(1075,127555698098265),(1076,1022416083205062823),(1078,193521630511136),(1079,106115154485424),(1080,138548129792081),(1083,101167351849095),(1084,837766299459616934),(1085,75264635363083714307678358),(1086,792729752087707787),(1087,134702188298408),(1089,139104395952301),(1090,9335169527061702672557),(1092,842273747646120104),(1093,106115221545129),(1095,1085463728873414798),(1097,7121285486199533084817),(1098,133603213631658),(1099,1094477526137757831),(1100,76473708779200820958142636),(1102,824254950485901447),(1103,9335169527061635563697),(1105,1040432681274720431),(1107,1040455771018829958),(1108,5050797892688501385405315809427590),(1110,2398310943153291739153),(1111,1085484072456224913),(1112,12215058455),(1114,9150620988537844391975),(1116,170428060852262),(1118,1099011913835569335),(1119,183625354706958),(1120,1067480117562171565),(1122,102814740267142),(1123,73449143430113391803678865),(1124,98967926202513),(1125,224308761436232),(1128,1121530463808970936),(1130,96768768655375),(1131,1085473625216540847),(1135,1445687919401762838),(1138,139104933011676),(1139,9335174027911947329752),(1144,13724936101522781741108),(1146,73753441132027985081565363),(1147,1292559484488859662),(1149,1139544311220068533),(1150,824242854582894726),(1154,10552366373101231144974),(1155,66497561663363848913191057),(1156,616566985941803192001534238888),(1158,2031705),(1159,157233854021649),(1164,13024243573834878672910),(1165,396360749821378574),(1167,828762948562706567),(1169,127558852329543),(1170,130304678666394),(1171,1734183115005916004366),(1173,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e0a886650bad 0xd3c29983990d2d 0x167427382d1020a 0xae40a886210b86) (w 0x5442eb801f0082 0x171200fc01d001a 0xbe2fb859f009e 0xbc352833b0d8d)) (q (w 0x11ac432402f8bae 0xecc24c84970f1e 0xd6150816b10a6 0x8d401bc49d0be5) (w 0x104c203816d0e42 0x17c40f78035068a 0x171416e852905be 0xa842eb81510bee))) (q (q (w 0xd142ac86cc8083 0x127c30c80350c3a 0x1b2c29481ef0942 0x175c01780410d4a) (w 0xf92017c2a102a2 0xb5433088ad0246 0x7d41b0833b0aae 0x9740a8859f0b8a)) (q (w 0x62c432403580ee 0x108c3aa884d0e5e 0x1e82020c16b02ce 0xa84020808507ae) (w 0x147c0f7812d0083 0x5442eb80db006a 0x17c201ac2a10902 0x155c0f781f70082)))) (q (q (q (w 0x171403b854306ba 0x974240815101b6 0x1ac201ac5d7006a 0x128402081f702a2) (w 0xd428f81ef00ee 0x7c1508031005e 0x5442eb802d003a 0x11342ee401d801a)) (q (w 0x237c364401f82a2 0x184414086e105ce 0x7c2f1815101a2 0x21fc25c401f8bae) (w 0x9cc21a84c6805b 0x50405f80cf0196 0xbe2698649027e 0xc60a880e70bad))) (q (q (w 0xd61ad838509ed 0x156c24488f107c5 0x4fc27786230c62 0x195c2bc84a1057a) (w 0xb3416982e30752 0x1dc0f981f102a2 0xe6c18487508083 0x97c1e88383070a)) (q (w 0x162431d83e306b6 0xbc2b485530aca 0x1f2426084cb09fa 0x7dc1d48277050e) (w 0x1dc2ca81f303e2 0xd41f1402f82a2 0x14ac330835d0c76 0xea401782e70c66))))) (q (q (q (q (w 0x127c0a880770b2a 0x17bc30880310082 0x175c006801d003e 0x98435b81de801b) (w 0x13bc27884cd0a0e 0x7e3f78478803b 0x26a017c2af0121 0x1222018c53f0a9a)) (q (w 0x342fc4035894a 0x1061168266801b 0xb12023c46d0929 0x2b419e40418082) (w 0x3bc23a85d3048a 0x1aca025c5d7105e 0x1e0c025816b038a 0x7bc0a1815d00ee))) (q (q (w 0xc643bf82f105e6 0xf8a025c5d7001a 0x13e1e283bb1232 0x3bc12c87050f4d) (w 0x13c25d84b9039a 0x50c03b86110752 0x1dfc17882f303de 0x12e2eb800d0096)) (q (w 0xa8c3bf858708f1 0x3402582ad0552 0x12c24e86128097 0x41409f404b8c1e) (w 0xc64308404f8292 0x1a7a02cc6130c1a 0x13a02dc2a90546 0x13e2f785cb00ee)))) (q (q (q (w 0xaa402ec66b02d9 0x20040ac86fb07b6 0x69c0cd83f680bf 0x184415684fe80df) (w 0x166203fc3a30752 0x13a040c149029e 0x2163c180810e02 0x214044c57b0cb5)) (q (w 0x22e03f805f0bae 0x1fc045815d0109 0x12c2eb800d00be 0x1694036866280bf) (w 0x7439e406d8c06 0x180c2d28175029e 0x3d200ec0770bc6 0x106c0c4832b004e))) (q (q (w 0x7401583210922 0x12dc07f80a308aa 0x7140e682c9058a 0x19b434e866b0432) (w 0x9dc15682a90546 0x762eb82f305ea 0x9e10d863f0f61 0x19b421183431105)) (q (w 0x178a013c02705e2 0x1e0c2eb806d80da 0x740ae82f103de 0x1fe006804b00be) (w 0x20bc115845500dd 0xeec25d406f81de 0x1fc0378203039a 0x740ae802705e2)))))) (q (q (q (q (q (w 0x1be006804b00be 0x12dc22c83bf1249 0x22e1ca818e80ff 0x134c0ef88411169) (w 0xf941648565035e 0x4fa046c3c50776 0x202434040918c92 0x249407f871b07ce)) (q (w 0x22c116808d0976 0x1dc1f4807f08c2 0x15f425b407f8f06 0xf9434281de811b) (w 0x12ec0e883c5035e 0x10cc24386168137 0x3fc04885770b12 0x18404d841d124a))) (q (q (w 0x5bc0c482fd000a 0xac19083ff0836 0x22c046846108aa 0xa8c176866d00fe) (w 0x1bc13b82ad0552 0x57403b80270f06 0x175c00e814302b2 0x76006805f0096)) (q (w 0x13a013c15d05e9 0x17e421802b8c7a 0x16c030c2f30019 0x127c2f7405b801a) (w 0x1b6468806d10e2 0x7bc036846d0e09 0xab42eb815d05e2 0x7402582ad0fe2)))) (q (q (q (w 0x57402f800d00b6 0x3402d814302b2 0x3202dc01d0bae 0xeec09d406d8ece) (w 0xee409b406f8262 0x2d4121847f077e 0x5b40e5806f0172 0x200417a80610552)) (q (w 0xea40424061801a 0x18404485d70c22 0x74036804b001a 0x7e425485ac8097) (w 0x156c21c843307ca 0x13c2788623099e 0x1dc41ff87830c1a 0x57402f80850746))) (q (q (w 0x16c025814302b2 0x12e00e85d7001a 0x210a02dc66d0df5 0x87c03b80810ca2) (w 0xbd43e8805b02da 0x342eb801d0ece 0x20438d884280b7 0x1dc16480ff022a)) (q (w 0x1d9c02d8219038a 0x12c2eb800d05ea 0x740258013003a 0x12e14c82f2803b) (w 0x172c1d481050a65 0x16e2f786110b4a 0x17e23888fb0971 0xa6437d831900b5))))) (q (q (q (q (w 0x3400e804b02ba 0x156c1f0884680c3 0x13c43118533099e 0x13c02d81f9020a) (w 0x17bc30685a50b96 0x5a40b5822a809f 0x1b613e84ba80b7 0x50c0ae8061009d)) (q (w 0xa642eb86fb0096 0x17ba025c00d003a 0x12e025804f8d22 0x86c3d8823101dd) (w 0xbc2037c2f100c3 0x3400e80610532 0x1b5c45440618096 0x119406a87e30232))) (q (q (w 0x142203fc2990d56 0x5bc0ee83570f0a 0x8f444f807f04e6 0x1bec35585cb08ca) (w 0x1e0c0a182f103de 0xa64179815d00ee 0xbc4179815d00b6 0x3400e82990bae)) (q (w 0xbca02dc0610096 0xa64025805b0026 0x1c1a006c00d003a 0x127c30e40138292) (w 0xdc2fb401d8942 0x1cfc47e401d803a 0x1b94163403784e2 0x11c4417404b8e7e)))) (q (q (q (w 0x12e2030c16b00b7 0x21623a807f81c6 0x2360a8814d0b69 0x209a048c8830059) (w 0x342dc409b82b6 0x5343e785968147 0x2140b640a5829e 0xbcc0af821f0432)) (q (w 0x5242d740858ed2 0x8940af40ad829a 0x1c02057c2f305e2 0x183405cc2b106be) (w 0xd7c08287028197 0x16bc2dd85b300ee 0x1852065c0cb01b3 0x36405c85f10942))) (q (q (w 0xbc4449804a81b7 0x5b402f80db0097 0xbc40af8219043e 0x3442c80af05e6) (w 0x74c006808503a6 0x74c00680ca80bf 0x86c21180cc810b 0x16da042c08502da)) (q (w 0x2e43ce85bf0802 0xfac20e860d0642 0x9a411e84bb0122 0x214317808b0776) (w 0xa5c0e9800d10b2 0x2b402f82910536 0x18e202fc1d3001a 0x56c02e40858f06))))))) (q (q (q (q (q (q (w 0x17625c8461010a 0x21642df80b90c2d 0x74c006885900ba 0x1761ed84bb0f46) (w 0x172042c15b0fa5 0x9dc148829b052e 0x24140ee405d80be 0x1b2045c4d30c92)) (q (w 0x165a036c1cd0f06 0xf941b085ab0762 0x1bc3bf409187c6 0x2441e284b908e2) (w 0x34115831902da 0x56c2b2806d03a6 0x18aa036c2f105e6 0xf1424c84bb0fba))) (q (q (w 0x1e0c1f383e50746 0x15dc0368221034e 0x7bc03b808b0aca 0x17417982f102b6) (w 0x17602f81d3001a 0xbd414882970149 0x17402fc14305e6 0x1ea202ec1d3001a)) (q (w 0x1742fc406d8802 0x1be14a87aa80bb 0x165a048c08502d9 0x1702056c16d010a) (w 0x7842d940cb8562 0x159432480cb093e 0x26c2d540db8236 0x21401a88708137)))) (q (q (q (w 0xac4277816d0c62 0x9dc1b0809b015a 0xa6c06d83e307ce 0xd60e9800d0522) (w 0x32c24f82b10b65 0x74c00685650c92 0xf3c15885ae810b 0x26e0e9800d0196)) (q (w 0x1712056c3cf0ba1 0xf8c30983cf093e 0x3442c8035010a 0xbd201ac29b03a6) (w 0xa4401a8143014a 0x22a01ac1d3001a 0x2960f7808580ee 0x215c10d887f1211))) (q (q (w 0x2942b240cb8e82 0x3261b080c8814b 0x322000c00106f5 0xf9c43882f302b6) (w 0x50c0e9800d10b2 0xf9a064c2f302b6 0x1e0c34740db8f06 0xeac43380cb07fe)) (q (w 0x22c2bb80db0746 0x3240f781d3001a 0x50c0ad80a500ee 0x22e01a82f105e6) (w 0x2e430c83cf0b99 0x16f2052c3e301b2 0xeac3bc85b30942 0x74c00680a50746))))) (q (q (q (q (w 0x34052885902da 0x57c10c802b03a6 0xbc40a1808b015e 0x74c006803505e6) (w 0xe8c42b88588057 0x159201ac1d3001a 0x69c01a80db010a 0xbc40a181ef043e)) (q (w 0xae015829705e6 0x80a01ac21b02c5 0x57c01a822b022a 0xac02581d3001a) (w 0x187a01ac2f105e6 0x1d5c30c404b815a 0x122c24483ff094a 0x26c27786310096))) (q (q (w 0xd6406d809106be 0x3442c83e707c6 0xa6c148827703a6 0xac42dc4035806a) (w 0x159432481d3001a 0x3142dc4035806a 0x76c08a864a8097 0x21641f3856509a6)) (q (w 0x1dc3c181d3001a 0x69c0af87630f76 0xbc40f7821f0336 0xd40b4829705e6) (w 0x17c01581d3001a 0x165a015c1d3001a 0x17e201ac14f029a 0x1a82015c05d0056)))) (q (q (q (w 0x5ac442405d8612 0x21601086e280bf 0xaa045c07700b9 0x15c09c402b85c2) (w 0x24624f861e80af 0x26e03b835f1235 0xd12052c7b9105d 0x2b60b382210816)) (q (w 0x182a057c1cd0455 0xfda05cc5ed093e 0x1c42064c181034e 0x56417740cb82ba) (w 0x36e18c805e81b3 0x167a070c3ad0b71 0x61419040e78942 0xac2eb40e987d6))) (q (q (w 0x186c25085f481d7 0xea42fa40ed8752 0x3ce10682f681e3 0x1f7a07ac17910c5) (w 0x1a1a07bc23f06fe 0x152a07ec4a7094a 0x6d40ea410d853a 0x3dc3bf411b8592)) (q (w 0x1e5412f40f78016 0x5442fc4123908e 0x49e03c888e824b 0x3d2095c2890961) (w 0x96425c40f58422 0x23c01988ae825b 0x15403c86b50072 0xb2a019c217024e)))))) (q (q (q (q (q (w 0xa142dc4039836e 0x51c2e540558bc6 0x49e209877c811f 0x3ca098c2ab02d9) (w 0x85c20440f38552 0x4e614384c28267 0x4ee0a186a90069 0x17e20a8c15b0d51)) (q (w 0x8e4379408f811e 0x1f320adc2c9058e 0x30c13f4163830e 0x36615480d882e7) (w 0x19b20bdc4df0a4d 0x5fe3448215102a 0x2272028c0510afd 0xc2430140218042))) (q (q (w 0x62640485e08303 0x6320c5c8090b61 0xa94359418d8046 0x1634178419f85e2) (w 0x5020cfc19f0362 0x216c24b41a580d6 0x19431641ad852a 0x46e08c811a836b)) (q (w 0x5020dec69506a5 0x2406b41c191ee 0x25429841c3800a 0x5ec06e41cb870e) (w 0x6543f3417b8c9a 0x76c04c80450036 0x134c0a0813f03ba 0x1bd200dc24f0c92)))) (q (q (q (w 0xba2022c73b039a 0x6e29682eb0036 0x30406e80950279 0x30612d84b8812b) (w 0x1c4a0cac00910f9 0x1c920e8c4ef0c62 0x3f41c2825306ca 0x12241f383e30806)) (q (w 0x14ac31886610916 0xa2c326817b0a4e 0x144411740fd83ee 0x96c35d417b88ce) (w 0x2ac2aa41d5917a 0x1a32055c763030a 0x75e13982710306 0xeda0edc29304e1))) (q (q (w 0x68c00684990646 0x68e20984410422 0x77620988070889 0xba0f0c1050a1d) (w 0x2094359402f8eda 0x7ce153849a83e3 0x20ea0fac8e7088d 0xc741fa420382f2)) (q (w 0x18c1fb421b8e56 0x19d2031c3211036 0xa5c44542218296 0x8be20584448457) (w 0x8de0d882071025 0xc32023c2a5008d 0x341db4247804a 0x7a40c681e684a3))))) (q (q (q (q (w 0x94e3b684fe831b 0x7c212ec3d30e95 0x7c60e281cd0f12 0x20ba130c3ff0ff9) (w 0x91a13ec16b08ea 0x8bc0f583f9063a 0xa117c40b02fa 0x2144412403d807a)) (q (w 0x1bac2ea81dc848f 0xe941d3853a83bb 0xbd441682f2850f 0x10c00a853c8513) (w 0xc41cd82f906ee 0xf9c2ad853f0a9a 0x7fc09c40158612 0xc617482e703f6))) (q (q (w 0x10e1b3836909f5 0xb9a09cc3750b09 0x6dc05541fb8c4e 0x1224227839c8157) (w 0x51427786310a9e 0x5161d680c30a1e 0x7fe42f820708c5 0xe72053c0a70f25)) (q (w 0x6c2b2428d8dee 0xa3e03b81f7108e 0xa5625c86ff0d65 0xd1a151c54d0b25) (w 0x1ac02e42a58baa 0xe8c01a86030b72 0xc2c0d385a50932 0x841f5882b0192)))) (q (q (q (w 0x21dc118823d123e 0x86135868d01aa 0xd4046889305ed 0x2174045405d8286) (w 0x842eb86030b72 0x1a3413580d500ba 0xa4136823d0f1a 0x46432f40218d1a)) (q (w 0xa62eb8021000a 0x1411d800d01ad 0x1601481d30042 0x8601582290bad) (w 0xa5c14881ff02d9 0x1dfa010c02101d6 0x160a014c4b708e2 0x218413b805d88c2))) (q (q (w 0x22c0a1869a8117 0xa4430829910b2 0x8ac25b84bb078a 0xee422c40298042) (w 0x236115816c8117 0xa4434480610efd 0x326010822b02da 0xe2c25980bb00ad)) (q (w 0x240ca877f08b6 0x81c0af83e902d6 0x7240f4807d0c8e 0x1e407b4057840e) (w 0x9a40c181e900ae 0x211446081c90532 0xa4064885f040e 0x244014c6110042)))))))) (q (q (q (q (q (q (q (w 0x76a02bc0210bea 0xa40274079846a 0xa6c42f40918042 0x8d407440918122) (w 0xa440c288a3035a 0x21ec014801c8177 0x9c446b8259046a 0x16b2064c2910042)) (q (w 0x3a61d4861900da 0x17c42cf80f100d9 0x15c05c80e9093e 0x8540f780210052) (w 0x39401d40298426 0x1cc43bc804706fa 0x1fa00ec021003a 0x74037847501ca))) (q (q (w 0x50c06482910052 0x39405d401d90de 0x20e410a80c902d2 0x1902014c291003a) (w 0x8406b81c310ee 0x61406480290466 0xa441798291003a 0x74048808c803b)) (q (w 0xd8c1aa401d81d6 0xeac063839e8053 0x11e12c882e8077 0x9ca02bc4690149) (w 0x8c042406d800a 0x1be053800a8047 0x1aca03fc1d10e45 0xea403f408582d6)))) (q (q (q (w 0x214214407f8502 0xd7c406408d8eea 0x15dc2b280a90c1a 0xc241fa86028123) (w 0x2174062839f060a 0x12ec210802f0b72 0xbe20980a907d6 0xe8c2d2822303e9)) (q (w 0xf941f1835906c2 0x2a40178413078a 0x5b404885650aa6 0xf14423860c8123) (w 0x1692053c4b90f16 0xd842088447043a 0x211c1f2860d06b2 0x2e61e2867f0966))) (q (q (w 0x1074211871d0c19 0x2a405380b90976 0x7ca053c5770aca 0x1ba41f185b90746) (w 0x9f41e2867f0822 0x29c048877308ea 0x1f62048c5650152 0x2e605484b9078a)) (q (w 0x16e400682170889 0xa2c1ff860d0b4a 0x12141ac835f06c2 0x15941d483e70912) (w 0x2e423086110b12 0x24405dc6110aca 0xf1414785d68123 0x107430184bb0cb2))))) (q (q (q (q (w 0x10e421b83ff0802 0x6a064c0a907d6 0x22fc0b8401b80ee 0xda06bc77f0282) (w 0x223c18581b71112 0x35c032806b0b4a 0x2a4064860d00be 0x6c2eb82770c92)) (q (w 0x178c3bf828b0b72 0x14b417586110502 0x133c2ad853f0122 0x11441cd405f8abe) (w 0x180c1ff830907de 0x169410b8839088a 0xd641af83610c1a 0x156c2a6856700be))) (q (q (w 0xea400d85d704ee 0x183c30882810bc6 0x17e048852d05d6 0x141440986ab0cb9) (w 0xd8430685a5042e 0xea402f83e706be 0x16e400d85d704ee 0x184414085e30516)) (q (w 0x1dfc048852d05d6 0x33c090803c80bf 0x1ac0d280830132 0x6dc0eb403d8e7a) (w 0x3fc05f85e30592 0x1dfc09f81410f32 0x89c25e86728107 0x64418582450126)))) (q (q (q (w 0xb2416381b102da 0x1943bf82b701fe 0x46a04cc07500e2 0x32613981d702f2) (w 0x1c8c09e85e3017e 0xf42d280830132 0x175c13b824f04fa 0x137400d82eb05d2)) (q (w 0xadc048852d0c92 0x67a00dc0a90efe 0x175c2d282130ed2 0xf63bf807700d6) (w 0x19242eb80a70261 0x3443cc81af0382 0xf400e85e30d66 0x1dfc00d85f904fa))) (q (q (w 0x1e9442e401b8152 0x22fc1f386030746 0x13c431185410ab6 0xccc1bc403d8f32) (w 0x1e9425d8603011a 0x211c1d1885d078a 0x153c2a0855b07ce 0x183427784f10c46)) (q (w 0x1dfc35981b102da 0x20e054827d0c1e 0x130c13c82d50d91 0x9140498227097a) (w 0x1c8c07f82c7045a 0xf403880750106 0x6c410081fd02da 0xadc0cf86b30bf2)))))) (q (q (q (q (q (w 0x6c0f7860d0efe 0x178c06880a904fa 0x217401385a4807b 0x7dc04d81f90bf2) (w 0x178c068803d0bae 0x9e00d81ef0c1a 0x9ba01ec8170efd 0xf40bc810d000a)) (q (w 0x2a4150877f04fa 0x1408880bc800b 0x180c18486f90746 0x97415088390d56) (w 0x163bf80a904fa 0x3fc30181630cbd 0x217439b86790612 0x175c3bf80050b72))) (q (q (w 0x17e410285a503ee 0x18340f780270ed2 0xa8406440058036 0x1405f80c50b72) (w 0x1da42fc81f70bae 0x7bc306877f004e 0x1b413740058036 0x9e20984448037)) (q (w 0x172a01ec0bf04fd 0xd7c002406d822a 0xc640a4805900e3 0xf6c00f85cb0902) (w 0x79405484bb031e 0xb0c2fd40758efe 0x19e2041c12d048a 0x172c0a48005121a)))) (q (q (q (w 0x20c16380ff022a 0xd7c1eb833f052a 0x1dfc054860d011a 0x172a046c5e301a2) (w 0x9dc2dc813b028a 0x1a240bf80ff022a 0x36c3bf80ef058e 0x79421680590152)) (q (w 0x2419840918c1e 0xa5409682450106 0x175c13b86888107 0x192428c827f04c6) (w 0x172c0a480b90aca 0x8b404183db0966 0x10b421080590122 0x7940548075011a))) (q (q (w 0x1662f180d10efe 0x120414085390175 0x4942fc85e301a2 0x95424a407580b2) (w 0x18440ee841102da 0x20c33f84b300ea 0x108c210877f045a 0x5b203ac0a9011a)) (q (w 0x18442a78773005e 0xeec391807f09de 0x108c03a82c701fe 0x178c3bf80a9011a) (w 0xbe02c81250bf2 0x3343fc81a31055 0x1d4038860c80eb 0xeec12c801f0592))))) (q (q (q (q (w 0x12dc0c7867f07a6 0x494017801f8976 0xbe3bf80a900b2 0x84092801f0151) (w 0x175a00fc77f005e 0x17c44f81f7102a 0x18341af80050f4e 0x8409285f90152)) (q (w 0x32002c77f005e 0x1be42dc80bf032e 0x1dfc01081250e6e 0x5b438686030612) (w 0xbc054801f0846 0x175a02cc00507d6 0x6a441d8273007a 0x1641ac84450342))) (q (q (w 0x17c1d4864903de 0x4942fc86110176 0x5b43bf802f0042 0x2a400f80050846) (w 0x6c0cd86ac8043 0x97414f81270606 0x1084211816d0042 0xbc3bf80a9000a)) (q (w 0x3042324005803e 0x8c416381170776 0x2a43bf802f000a 0x96c1df88bc800b) (w 0x9c200dc0050afe 0x3bc00d801f8156 0x6e0b58005112a 0x8c0a5813903a9)))) (q (q (q (w 0x18442dc806f01c2 0xa7c14e85f90dc6 0x7c0b6829702f2 0x2254028801b0362) (w 0x7e002857f01fe 0x184c291811509d9 0x8840a587890c46 0x3fc00285f9056a)) (q (w 0x35401585b904ee 0x14028857f00de 0x50c327813e8043 0x8e0d7828900ee) (w 0x194a015c07703bd 0x1b2015c02b00ee 0x8c2fc802b028e 0x5bc0d7857f01fe))) (q (q (w 0x22540e480210dc6 0x7c2eb80ef02ce 0x9c200dc0050036 0x14400d889700de) (w 0x474001401b800a 0x37415e803f001e 0x3e0a0809501be 0x14b432484e305ce)) (q (w 0x52c262839d0aa6 0x3c09e401f818a 0x18cc2c4864909c6 0x118423486110912) (w 0x31400f837508ba 0x6c0a5804f000a 0x9dc2dc85f9001f 0x12e4206867e8043))))))) (q (q (q (q (q (q (w 0x11a434983e90047 0x841d188590d16 0x6c0278005003a 0x1a2c2b983e88043) (w 0x13c002802b8876 0x3a010c0210036 0x18442dc88590516 0x3e010801d0bf2)) (q (w 0xaa010c01d0bf1 0x6c02780050542 0x228c006402b801e 0xf61f4800f005f) (w 0x6cc0f781b503d9 0x2fc069800b10c6 0x340c2867d04ea 0xa4c2fc816d024a))) (q (q (w 0xf413b8299053a 0x111201ec00f07d2 0xffc07a816d0416 0x121401b83590c1a) (w 0x160413b83e710da 0x11842a687450ab6 0xea422f83b908b6 0x3c006802b0c22)) (q (w 0x13c002803d0eb2 0x19f4301401b8036 0xe741cd80bf0612 0x3c00683a90036) (w 0x117c1ba802b0c22 0xa32007c005007a 0x74092401b8752 0x2394002400f801e)))) (q (q (q (w 0x16e404485a48057 0x50c092814d029e 0xf60b58246806f 0xca028c211045d) (w 0xec407e403382ae 0xce089803280b3 0x201202fc0370e45 0x58c2d2406d8746)) (q (w 0x18340fb82050bae 0x117a037c1ef02a6 0x1b403783e9077e 0xb9c13b82810c22) (w 0x188c291855b05d2 0x172c2f182dd00be 0x3c00285f90c26 0x2c08a80ff006e))) (q (q (w 0x1b60278119022e 0xfb40bb809b0809 0x15241bd80a104ce 0x14bc29b85030ad6) (w 0xf8c1e6838304be 0x103c0c0406f8622 0xe8c424849902da 0x13bc2a787ff0742)) (q (w 0x1406880ff00be 0x18341d1886c80e3 0xfa40b680ad05ca 0x1c41ba845f0f0e) (w 0x188c2ad80370a3a 0x1407f804f00be 0x2174402407180da 0x1b401b8071055a))))) (q (q (q (q (w 0x3fc02f86230ab6 0x13c08a86130b96 0x1b4486880480db 0x188c2ad86130b96) (w 0x45407f803700be 0x5c26c405f809e 0xfc45c87350912 0x17c163804e80db)) (q (w 0x5ea02fc00f0bc6 0x98c1268389012e 0x31c14286c501ba 0x154c28c84e3075a) (w 0x1172038c54d0b02 0x8c3494075877a 0x153435340238746 0xe1418a866880ff))) (q (q (w 0x122c0c9824b066a 0x99413183e30912 0x153428c855b0b02 0xea400d839d0aa6) (w 0x14b417382eb037e 0xea4140839d0aa6 0xae015805e8037 0xec18980970b15)) (q (w 0x153406f80dd04c6 0x16242c084e30a32 0x160c24483350706 0x117414284610c72) (w 0xdc00284490c22 0xeac00785e3018e 0xff4015403b86ea 0x20e02f8005055a)))) (q (q (q (w 0x1c415f85190e69 0xec3ff85850aa6 0x128c01b80050892 0x120400785e300be) (w 0xf1402e80a480e3 0x19b4335869d05ea 0x17c01b80710b72 0x15c17a405d84ee)) (q (w 0x17202bc0050632 0x17c02b86110752 0xac04180e280af 0x17602f800508d2) (w 0xbca038c28500e1 0x1d4163405780ae 0x20e1d4858280eb 0x18440418461107d))) (q (q (w 0x9dc1e28037000a 0x224234883e8113 0x5da044c05f000a 0x12142d283ed00d2) (w 0x11840ae850104ce 0x11742dc84c7013a 0xec00c827b0506 0x40c080806d06ea)) (q (w 0x1e6438387ff073e 0x14642a686310e46 0x15942ad855d0c92 0x17430883a907c6) (w 0xf141ed85cb0112 0x17c01b80050892 0x3c2f180d100ae 0x664000806e8077)))))) (q (q (q (q (q (w 0xf2402185470912 0x1ffc1cf83e307ce 0x13342a7855b090a 0x243c27786230c62) (w 0x5740ac85a50b96 0xea406880050892 0x3c03885e28003 0xec01586110752)) (q (w 0xf2425e804280bb 0x1e641f183e700ce 0x154c2a686490ab6 0x13141ce81030202) (w 0x1184000404381a2 0x172c021837508ba 0x16e40ae81590b4a 0xdc00283a900ba))) (q (q (w 0x184400785e300ae 0x7a000c03b0056 0xdd400d401f875a 0x3c2f180d1006e) (w 0x1afa00dc0010bf2 0x27c01f80190496 0x1ffc1cf81bf0326 0x1c8c3cc826504c6)) (q (w 0x192428c854d05d6 0x12242c485810a5a 0x117423083a90c66 0xdc00282810036) (w 0x178c06880010bf2 0x1fc1ce4001801e 0x8c002846901a2 0x11a422e83e906ea)))) (q (q (q (w 0x178c00086110d16 0x17c01b800f000a 0x3e08c80388003 0x235200cc1bd0281) (w 0x2403e401b83de 0x5843614007800e 0xfa443487d48013 0x8e4000402382ce)) (q (w 0xe6184839a8057 0x178201dc35f0871 0x12842f3404381a2 0x48c17440578bba) (w 0xa9202ec5230ab6 0x159429682eb03de 0x17e42dc81550dd2 0xc643498277076a))) (q (q (w 0x10441e280050876 0x41f488f480bf 0x14e42ee4067800a 0xed413485650f66) (w 0x1a4c1fd884704ee 0x17c20685f10876 0xdc000867f045a 0xfa4002804f078a)) (q (w 0x13c234808b060a 0x10340334069800a 0x94c349838d0542 0xd7c39b85b3076a) (w 0xf5c33f805f0be2 0x14027846900d2 0x1d743b6804a80cf 0x10341af81050d26))))) (q (q (q (q (w 0xdc1f4860d0b96 0xf6c1eb867f00be 0x141e284690116 0xd02025c04f00ce) (w 0x9a02fc14301e6 0x12c47240278422 0x10a025c005009e 0x10e1ce839b0612)) (q (w 0xe643686830071 0xd2033c2110405 0x8b4000403580be 0x1a6161800080bf) (w 0x72a015c02b0009 0x20cc2b7406d862e 0x4002802b02da 0xe7a037c2570252))) (q (q (w 0x86a038c3090752 0x1b62022c045080e 0x740dd800b01a6 0x20e411a883c80fb) (w 0x2264417407f9146 0x1a603488128113 0x179423083630c71 0xbc413b801d105e)) (q (w 0x622046c2f50286 0x23434c86a10612 0x1eb442a85e90b3a 0x50c116818b0b1a) (w 0x74178827705ea 0x56c2b78833004a 0x6dc0328069058e 0x1d2012c2371026)))) (q (q (q (w 0x674161816d08e2 0x940f540698ec2 0xbc411b881300d2 0x1a6035859c804b) (w 0x92046c06b0b55 0x9617882370cda 0x834103805b02d9 0x20ba012c025042a)) (q (w 0x964000405b842a 0x16e106816d00b6 0x24635c83bb0181 0x57c00381150da1) (w 0x67422281eb010e 0x224048816d0352 0xbc417a819f0cda 0x16e012801d00b6))) (q (q (w 0x9402d81b10109 0x11a42ed4025803a 0x16e00e8655038a 0xbcc17a81f10d79) (w 0x176a042c16b003a 0x7425d88e5015e 0x94006408782ce 0x184402a80828113)) (q (w 0x12dc3c483c508c2 0x1fc410c81cd010e 0x50c012801d05e2 0x1560028089010a) (w 0x5ac15983bb11c9 0x16c02a82c902ce 0x15600e80050112 0xc6402a8469105d))))))))) (q (q (q (q (q (q (q (w 0x1acc21580ee80b7 0x154012801d08ea 0xc6402a882f00b6 0x6bc266804080b7) (w 0x5d40a0892709de 0x21611680ee8083 0x21e179803d0d79 0x22602d8025003a)) (q (w 0x1d6238823900e9 0x22c2048c01d0bc5 0x2143774093803a 0x175c3048077050a) (w 0x154c3248172810b 0x1540428309073e 0x216404485d70286 0x216049802500b6))) (q (q (w 0x2142db80770081 0x9404485d70286 0x10600e85e30126 0x11e07780470f4d) (w 0x145c2a88923073d 0x6a4077822d04c6 0x87c1788277033a 0x5b403a804680ef)) (q (w 0x24442c88b100ee 0x74012805b0082 0xf4178404780aa 0x1dc0b68047044a) (w 0x15401288591162 0x244020801d00b6 0xf420f815e807b 0x16c043805b004a)))) (q (q (q (w 0x940068025003a 0x11a404588e4804b 0x5b440f8250807b 0x10618f840f081a) (w 0x15442c9815b0145 0x1ca413b87350a2e 0xefc1be8041092e 0x178c116845906ea)) (q (w 0x4025823d0056 0x5341d5809a8083 0x3442eb800d0b72 0x1b9c3cc40478bc6) (w 0x15606880651036 0x7b440f81871189 0xbd4092405b8362 0x206c0f180550286))) (q (q (w 0x114306804700b6 0x904116872902da 0x12c11e802b0bc6 0x123418f40458002) (w 0x1e62020c041008a 0x16c11b8065024a 0x16e40a68172808b 0x5b402285d7001a)) (q (w 0xe7c18283fb033a 0x1cd428b84d10aa2 0x8b401585e301a2 0x90424a82770002) (w 0x10422a804b047a 0xea023c3a30002 0x79c27881ef099e 0xee30681b1008a))))) (q (q (q (q (w 0x342dc814d0135 0x1834068803b0bae 0x103c203816d0bc6 0xe8c02383ff07e2) (w 0x12c11e82410056 0x42a022c0010082 0xf8c01f8387023e 0x1eb406e813d0ffe)) (q (w 0x1544330814d0756 0x145c2dc84e109a2 0x34401d8735001a 0xffc1f8816d0bc6) (w 0x1cb424986eb04ee 0xac2248045092e 0x8f415b8241045a 0x402084550096))) (q (q (w 0x7ac01a87188077 0xc9c0d38251118e 0x99c13b816f092a 0x154c324851904c6) (w 0xdd41be83a30086 0x34411684590dd6 0x20c40924035847a 0x192438c40418286)) (q (w 0x21b42eb856503d6 0xf0a021c0d10136 0x3ec004832d025e 0xaac41b801901f2) (w 0xb0c005806500f6 0x340f3886303d6 0x10402183ab0b72 0x104c24681a10c1a)))) (q (q (q (w 0xac00081ab034e 0x175a004c0d10096 0xd7c306827f004e 0x154c32486f906b2) (w 0x8340064019873e 0x4940a680410b72 0xabc0048498804f 0x641d183ab0b72)) (q (w 0x90401a8457004e 0xfa40c085e301a2 0x4025823d0076 0x9e416e805c8013) (w 0x17e42cc86230b5a 0x45428787230ff6 0x82c0ad860d01fe 0x6c40c682070412))) (q (q (w 0xeac2dc816d001a 0xc1c0048181045a 0xf411e85e301a2 0xfa4000804b0056) (w 0x9fc19c40198076 0x1c2c2a980ff0c92 0x178c0688019073e 0x8f401d802b0302)) (q (w 0x2600480010096 0x16e4006850d0edd 0x240a18125029a 0x19a004c04b0056) (w 0x14540d24019853a 0x8d4307402786c2 0xee11c860e806b 0x183a01ec4710c1d)))))) (q (q (q (q (q (w 0x1174307404188b2 0x11622a860e8087 0x183a023c4530c1d 0x904307405586fa) (w 0x17611f860e80b7 0x183a032c46f0c1d 0x1d64307406791ca 0x186030860e80eb)) (q (w 0x1203bc44901d9 0x1ebc30740058892 0x15e224805680f7 0x183a03fc07f0c1d) (w 0x24307407980f2 0xac41d587008013 0x21e1ba8040810b 0x22630883a90e65))) (q (q (w 0x4027812d0485 0x37403680de8117 0x43c09a406d866a 0xbac00d81408123) (w 0x110a00dc52d0c92 0x17c13140978ed6 0xea43814099899a 0x184204dc6090b92)) (q (w 0x27629f855b0f3e 0x19da04dc8bf0135 0xea41848105002a 0x2342d1859f0b32) (w 0x20404e809b00d6 0x1ac07340158f06 0x14cc2d3408d8136 0x984010409f9006)))) (q (q (q (w 0xc1402b80a18d46 0x39c03580290f32 0x157c32484cf013e 0x23403b83e70aca) (w 0x20404e80810f06 0x178a02bc783001a 0xa43cc83050142 0x1ac04e8649099e)) (q (w 0x169430685650abe 0x5400683a907ce 0x1844040878300ae 0x1a8c13b86d4802b) (w 0xc1400285e300fe 0x19243cc809b06aa 0x18c42ad853f0aca 0xdac1d483e70aba))) (q (q (w 0x184400a800d0102 0x9a00ac04b0f06 0x5a40114027829e 0xa60a680848047) (w 0x2202bc48f10f1 0x61400d4077800a 0x21604c855c8103 0x1c02043c461010d)) (q (w 0x30c272408d8752 0xd6437e4099850a 0x27605a89068137 0x27e0cd81a707f5) (w 0xa1c1cf830f07cd 0x362050c3cb1196 0x1240b681b9041a 0xec1648137038e))))) (q (q (q (q (w 0x13c0ac8727022a 0x1425183cf0b96 0x1a6c006403b878a 0x184c002807b02b2) (w 0x1b4a024c3c50076 0x217c25c83a904ee 0x1ec033816d0c22 0x13bc31883c5000a)) (q (w 0x17bc02485cb0026 0x34401d8613004a 0x52009c01d0bc6 0x12400982a90196) (w 0x3401d8613004a 0x16940ae86a88027 0x178c068800d004e 0x10a009c013003a))) (q (q (w 0x159423085190ebe 0x1b12013c3e30106 0x19842c087d9094a 0x184c13185170ce2) (w 0xa1401b8025018e 0x742f180130b72 0x4c42e8001045a 0x9403b8610804b)) (q (w 0x1ac0a885a4804b 0x8b43d681e10b96 0x1dc30882850002 0x178c01b80250bde) (w 0x9600985b9003a 0x30c142805f09c9 0xf8c008806c8077 0x156c06f826507ce)))) (q (q (q (w 0x13bc31184df099a 0x4240b983b1050a 0x942eb80370076 0x178c06180770c22) (w 0x4600985b9003a 0x138426880950005 0x1eb428b803f00e6 0x1c9c116809904c6)) (q (w 0xdc06180110bde 0x178c14280250bae 0x1dc30883b1003a 0xe2e580130b72) (w 0x24a008c3db00f5 0xcd439240258026 0x122c05980b10636 0xf9c1f188050d8a))) (q (q (w 0x19842c080dd01be 0x98c28b867109c2 0xa140008005045a 0x184400180250762) (w 0x178c00985b900ee 0x20a001c037003a 0xa2c367832f094e 0x7440e807e8027)) (q (w 0xa2012c92b006a 0x942eb82b10136 0x2042eb402590ba 0x183443680590aca) (w 0x4145885d004a 0x11842854025818a 0xfa4301804100e2 0x31400f8375004a))))))) (q (q (q (q (q (w 0x18442fc885d0516 0x8200ec01d000a 0xa8a00ec01d02aa 0xf8c013855b06ea) (w 0x1d0c3388262803f 0x8600083c5045a 0x184a012c01d0bc5 0x764009801f0042)) (q (w 0x9430888b1000a 0x17e2009c85d003a 0x1ba009c0130006 0xdc009401d9192) (w 0x992009c0770b72 0xc200dc01b02de 0x131c25e8165059e 0x19240958141019e))) (q (q (w 0x41c08485650a5a 0x16741b0853307ce 0xd4137401f80d2 0x1400981850526) (w 0x6600c80128043 0x6a012c8c10975 0x14030401b8a32 0x8440118050804f)) (q (w 0xa610b80968047 0x1dac01680550085 0xd14222867f007a 0x12fa016c16b000a) (w 0x178c06880318502 0xb41f8890d0c22 0x85c43c8057061a 0x840b585f90266)))) (q (q (q (w 0xb60098015001a 0x140168061009d 0x17433e402d8096 0x19bc0b1800b00fa) (w 0x5b410488631076 0xa201ac005030a 0x34002842300ca 0x21b2014c16d0026)) (q (w 0x178c0688281010a 0xa4308860d0752 0x540068035009e 0xb42fc808f0026) (w 0x83c43c40298096 0x4c006816702fa 0x4c00a8029005b 0x460028010802b))) (q (q (w 0x1774340801f0bd1 0x1594050401f8bbe 0x1a1c00b87c70aa6 0x18b42d081fb0036) (w 0x17bc14080d105a6 0x24342fc86110bc6 0xd043098013001a 0x17e40188610802f)) (q (w 0x92400f80d1121a 0xd04009800d0042 0x21e41a283f307e2 0x840b5801703de) (w 0x540088013001a 0x15c048800a8023 0xcc09982170eca 0x2dc0b5801102ae))))) (q (q (q (q (w 0x46009800d002a 0x12c0088027009d 0x341ed80248023 0x440b6804f0026) (w 0x1c0454017802a 0x2740268136800f 0x12ec3f2801302ae 0x7340e781e9000e)) (q (w 0x341ed84bb0fca 0x5b400b804f0026 0x12d2008c0150022 0xbf4214804f07b6) (w 0x20e4022809f061a 0x176400c88a7005e 0x340b38005053a 0x11c25c40178026))) (q (q (w 0x7b408980530786 0x141ed80070c82 0x18c00a802d002e 0x4c006817d0046) (w 0x1e025804f0022 0x183400c87e102d9 0xc2403a86f906be 0x1844301804f0752)) (q (w 0xfa4009800d000a 0xe404380888023 0x1f84306835f0802 0x180c027816d0752) (w 0x2fc0cb80790c22 0x4c00680050022 0x46092800707d2 0x34400d855300e1)))) (q (q (w 0x184430185e30502 0x1c009800d0bf2 0x1e02580370022 0x9d400581170b1d) (w 0x34002892b001e 0x2340d2400b8026 0x3e30885a506c2 0x3400788350039)) (q (w 0x402d802b0026 0x2c2178007000a 0x4940028009000e 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h94 h95 h109 h111 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1200,Z2652,Z4078⟩,⟨Z363,Z1401,Z3071,Z363⟩,⟨(R u15 Z619 15),(R u98 Z1739 98),Z3505,(R u15 Z619 15)⟩,⟨Z952,(R (R Z2114 u97 97) u107 107),Z3858,Z952⟩⟩,⟨⟨(R u65 Z125 65),Z1226,Z2793,(R u65 Z125 65)⟩,⟨(R u1 Z426 1),Z1430,(R u63 (R u61 Z3137 61) 63),(R u1 Z426 1)⟩,⟨Z679,(R u98 Z1828 98),Z3613,Z679⟩,⟨(R u82 Z1000 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3903,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R (R Z2907 u119 119) u128 128),(R u1 Z206 1)⟩,⟨(R u15 Z513 15),(R u61 Z1467 61),Z3320,(R u15 Z513 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1938 98),Z3684,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R u111 (R u109 Z2317 109) 111),Z3939,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1363 u31 31) u59 59),Z2965,(R Z295 u66 66)⟩,⟨Z595,Z1606,Z3437,Z595⟩,⟨(R (R Z827 u79 79) u112 112),(R u48 (R u39 Z2020 39) 48),Z3762,(R (R Z827 u79 79) u112 112)⟩,⟨Z1156,(R u48 Z2446 48),Z4044,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2679,Z4156⟩,⟨Z400,Z1412,(R (R Z3094 u59 59) u64 64),Z400⟩,⟨(R u15 Z632 15),(R u43 (R u39 Z1763 39) 43),Z3542,(R u15 Z632 15)⟩,⟨(R Z964 u81 81),(R u34 Z2137 34),Z3864,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1230,(R (R Z2802 u114 114) u117 117),(R u65 Z129 65)⟩,⟨(R u65 Z446 65),Z1437,(R u61 Z3185 61),(R u65 Z446 65)⟩,⟨Z701,(R u98 Z1840 98),Z3617,Z701⟩,⟨(R u82 Z1011 82),(R u48 (R u43 Z2229 43) 48),Z3915,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1288,Z2912,(R u65 Z226 65)⟩,⟨(R u15 Z524 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3327,(R u15 Z524 15)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1949 98),Z3703,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1109 82),(R u48 Z2342 48),Z3955,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1369,Z2992,(R u15 Z308 15)⟩,⟨Z604,(R (R Z1630 u31 31) u64 64),Z3452,Z604⟩,⟨(R u82 Z907 82),(R u48 Z2029 48),Z3794,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4048,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1215,Z2690,(R (R Z4160 u53 53) u117 117)⟩,⟨Z405,Z1421,Z3117,Z405⟩,⟨Z652,(R u34 Z1802 34),Z3561,Z652⟩,⟨Z970,(R u98 Z2158 98),Z3874,Z970⟩⟩,⟨⟨Z184,Z1262,Z2878,Z184⟩,⟨Z471,Z1442,(R Z3203 u64 64),Z471⟩,⟨(R Z718 u94 94),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3632,(R Z718 u94 94)⟩,⟨Z1051,(R u48 Z2242 48),Z3923,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R u61 Z2929 61),(R u65 Z237 65)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1503,Z3337,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3722,(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1126 u94 94),(R Z2354 u45 45),Z3959,(R Z1126 u94 94)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1390 u95 95) u123 123),Z2998,(R u39 (R u15 Z315 15) 39)⟩,⟨Z610,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3464,Z610⟩,⟨Z922,(R (R Z2058 u103 103) u112 112),Z3829,Z922⟩,⟨Z1184,Z2624,Z4061,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1222,(R Z2697 u114 114),Z4164⟩,⟨(R u1 Z417 1),Z1426,(R (R Z3122 u123 123) u128 128),(R u1 Z417 1)⟩,⟨(R u109 Z664 109),(R u34 Z1814 34),Z3579,(R u109 Z664 109)⟩,⟨(R u18 Z985 18),(R u43 Z2179 43),Z3896,(R u18 Z985 18)⟩⟩,⟨⟨Z194,Z1268,(R (R Z2884 u55 55) u64 64),Z194⟩,⟨Z498,(R u61 Z1454 61),(R (R (R Z3226 u94 94) u125 125) u128 128),Z498⟩,⟨(R Z722 u94 94),(R u34 Z1918 34),Z3639,(R Z722 u94 94)⟩,⟨(R (R Z1072 u81 81) u117 117),(R u111 (R u109 Z2303 109) 111),(R (R Z3935 u53 53) u117 117),(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z282,(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),Z282⟩,⟨(R (R Z564 u79 79) u107 107),Z1514,Z3395,(R (R Z564 u79 79) u107 107)⟩,⟨Z815,Z2011,Z3756,Z815⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2364 109),Z4030,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1395,(R Z3013 u114 114),Z329⟩,⟨Z615,(R u34 Z1723 34),Z3489,Z615⟩,⟨Z948,(R u43 Z2080 43),Z3847,Z948⟩,⟨Z1192,(R Z2643 u119 119),(R (R Z4074 u53 53) u117 117),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1201,Z2664,(R (R Z4153 u53 53) u117 117)⟩,⟨Z377,Z1403,Z3091,Z377⟩,⟨(R u15 Z620 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3506,(R u15 Z620 15)⟩,⟨Z960,(R u34 Z2122 34),Z3860,Z960⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2794,(R u65 Z126 65)⟩,⟨(R u65 Z437 65),Z1432,Z3177,(R u65 Z437 65)⟩,⟨Z681,(R u98 Z1836 98),Z3614,Z681⟩,⟨(R u82 Z1007 82),Z2223,Z3912,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u81 81),(R (R Z2909 u119 119) u128 128),(R u1 Z207 1)⟩,⟨(R u15 Z518 15),Z1490,Z3321,(R u15 Z518 15)⟩,⟨Z777,(R u98 Z1942 98),Z3686,Z777⟩,⟨(R u18 Z1093 18),(R (R u109 Z2327 109) u125 125),Z3944,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1364 u31 31) u59 59),Z2966,(R Z296 u66 66)⟩,⟨Z597,Z1617,Z3439,Z597⟩,⟨(R u18 Z891 18),(R u39 Z2021 39),Z3763,(R u18 Z891 18)⟩,⟨Z1161,(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R Z4045 u53 53) u117 117),Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1212,Z2680,Z4157⟩,⟨Z401,Z1413,(R (R Z3096 u59 59) u64 64),Z401⟩,⟨(R Z643 u45 45),(R u43 (R u39 Z1764 39) 43),Z3543,(R Z643 u45 45)⟩,⟨(R Z966 u81 81),(R u98 Z2151 98),Z3866,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1231,(R (R Z2804 u114 114) u117 117),(R u65 Z130 65)⟩,⟨(R u65 Z447 65),Z1438,(R u61 Z3186 61),(R u65 Z447 65)⟩,⟨Z702,(R u98 Z1841 98),Z3618,Z702⟩,⟨(R u82 Z1012 82),(R u48 (R u43 Z2230 43) 48),Z3916,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R u61 Z2918 61),(R u65 Z227 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1499 u95 95) u125 125),Z3328,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u15 Z783 15),(R u98 Z1950 98),Z3706,(R u15 Z783 15)⟩,⟨(R u82 Z1114 82),(R u48 Z2343 48),(R (R Z3956 u53 53) u117 117),(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1370,Z2994,(R u39 (R u15 Z309 15) 39)⟩,⟨Z605,(R (R Z1631 u31 31) u64 64),Z3460,Z605⟩,⟨(R u82 Z910 82),(R u48 Z2031 48),Z3799,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4049,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1216,Z2691,(R (R Z4161 u53 53) u117 117)⟩,⟨Z406,Z1423,(R (R Z3118 u123 123) u128 128),Z406⟩,⟨(R u109 Z653 109),(R u34 Z1803 34),Z3572,(R u109 Z653 109)⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3875,(R u18 Z971 18)⟩⟩,⟨⟨Z185,Z1264,(R (R Z2880 u55 55) u64 64),Z185⟩,⟨Z472,Z1444,Z3220,Z472⟩,⟨Z719,Z1905,Z3633,Z719⟩,⟨Z1052,Z2265,Z3924,Z1052⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1308 18),Z2946,(R u65 Z239 65)⟩,⟨Z541,Z1504,Z3339,Z541⟩,⟨(R u48 Z793 48),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3724,(R u48 Z793 48)⟩,⟨Z1129,(R u109 Z2361 109),Z3960,Z1129⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),Z3003,(R u15 Z317 15)⟩,⟨Z612,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3465,Z612⟩,⟨Z934,(R (R Z2059 u103 103) u112 112),Z3830,Z934⟩,⟨Z1187,Z2630,Z4062,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,(R Z2699 u114 114),Z4165⟩,⟨(R u1 Z421 1),Z1427,(R Z3123 u128 128),(R u1 Z421 1)⟩,⟨Z671,(R u34 Z1815 34),Z3581,Z671⟩,⟨(R u82 Z997 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3900,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1273,Z2898,(R u1 Z195 1)⟩,⟨(R Z509 u66 66),(R u61 Z1456 61),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z509 u66 66)⟩,⟨(R Z723 u94 94),(R u34 Z1923 34),Z3641,(R Z723 u94 94)⟩,⟨(R (R Z1074 u81 81) u117 117),(R u111 (R u109 Z2306 109) 111),Z3936,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z287,(R u82 Z1329 82),(R (R Z2960 u123 123) u125 125),Z287⟩,⟨Z565,Z1515,Z3397,Z565⟩,⟨Z817,(R u48 (R u39 Z2013 39) 48),Z3758,Z817⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2365 109),Z4032,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1398,(R Z3015 u114 114),Z332⟩,⟨Z616,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3493,Z616⟩,⟨Z949,(R (R Z2089 u33 33) u45 45),Z3848,Z949⟩,⟨Z1196,(R (R Z2645 u119 119) u123 123),Z4075,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,(R Z2670 u50 50),Z4154⟩,⟨Z378,Z1404,(R (R Z3092 u59 59) u64 64),Z378⟩,⟨(R u15 Z621 15),Z1746,Z3536,(R u15 Z621 15)⟩,⟨Z961,(R u34 Z2134 34),Z3861,Z961⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2795,(R u65 Z127 65)⟩,⟨(R u65 Z440 65),Z1433,(R u61 Z3183 61),(R u65 Z440 65)⟩,⟨Z691,(R u98 Z1837 98),Z3615,Z691⟩,⟨(R u82 Z1008 82),(R u48 (R u43 Z2224 43) 48),(R (R Z3913 u53 53) u117 117),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),(R (R Z2910 u119 119) u128 128),(R u1 Z211 1)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3324,(R u43 (R u15 Z519 15) 43)⟩,⟨(R u15 Z778 15),(R u98 Z1943 98),Z3688,(R u15 Z778 15)⟩,⟨(R u82 Z1103 82),Z2329,Z3945,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),(R Z2989 u50 50),Z300⟩,⟨Z598,Z1623,Z3445,Z598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2025 48),Z3764,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4046,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1213,Z2681,(R (R Z4158 u53 53) u117 117)⟩,⟨Z402,Z1418,Z3111,Z402⟩,⟨Z650,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3559,Z650⟩,⟨(R Z967 u81 81),(R u98 Z2154 98),Z3868,(R Z967 u81 81)⟩⟩,⟨⟨(R Z165 u2 2),Z1235,Z2859,(R Z165 u2 2)⟩,⟨(R u65 Z449 65),Z1439,(R u61 Z3187 61),(R u65 Z449 65)⟩,⟨Z704,Z1852,Z3619,Z704⟩,⟨Z1021,(R u43 Z2233 43),Z3917,Z1021⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R u61 Z2919 61),(R u65 Z231 65)⟩,⟨(R u15 Z529 15),Z1501,Z3333,(R u15 Z529 15)⟩,⟨(R u48 (R u15 Z784 15) 48),Z1955,Z3716,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1115 82),(R u48 Z2344 48),Z3957,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1381,Z2995,(R u39 Z310 39)⟩,⟨Z606,Z1649,Z3462,Z606⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2053,Z3816,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2604,Z4059,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,Z2693,Z4162⟩,⟨(R u1 Z411 1),Z1424,(R (R Z3119 u123 123) u128 128),(R u1 Z411 1)⟩,⟨(R u109 Z654 109),(R u34 Z1811 34),Z3575,(R u109 Z654 109)⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3881,(R u18 Z972 18)⟩⟩,⟨⟨Z187,Z1265,(R (R Z2881 u55 55) u64 64),Z187⟩,⟨Z486,Z1446,(R (R Z3224 u125 125) u128 128),Z486⟩,⟨(R Z720 u94 94),(R u34 Z1916 34),Z3635,(R Z720 u94 94)⟩,⟨Z1057,Z2269,Z3925,Z1057⟩⟩,⟨⟨Z275,(R u82 Z1316 82),Z2947,Z275⟩,⟨Z546,Z1512,Z3341,Z546⟩,⟨(R u48 Z796 48),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3745,(R u48 Z796 48)⟩,⟨Z1135,(R u109 Z2362 109),Z4019,Z1135⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1393 u95 95) u123 123),Z3004,(R u39 (R u15 Z318 15) 39)⟩,⟨Z613,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3467,Z613⟩,⟨Z935,Z2064,Z3831,Z935⟩,⟨Z1190,(R (R Z2641 u119 119) u123 123),Z4063,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1224,Z2753,Z4166⟩,⟨(R u1 Z423 1),Z1428,(R u63 (R u61 Z3125 61) 63),(R u1 Z423 1)⟩,⟨Z677,(R u98 Z1826 98),Z3582,Z677⟩,⟨(R u82 Z998 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3901,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z199 1),Z1274,Z2904,(R u1 Z199 1)⟩,⟨(R Z510 u66 66),(R u61 Z1457 61),Z3317,(R Z510 u66 66)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1932 98),Z3670,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u109 Z2309 109),Z3937,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,Z1341,(R (R Z2961 u123 123) u125 125),Z288⟩,⟨Z588,Z1516,Z3399,Z588⟩,⟨Z820,(R u48 (R u39 Z2016 39) 48),Z3760,Z820⟩,⟨(R (R Z1154 u31 31) u55 55),Z2374,Z4034,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1399,(R Z3016 u114 114),(R (R Z348 u79 79) u103 103)⟩,⟨Z617,(R u98 Z1735 98),Z3495,Z617⟩,⟨Z950,(R u109 Z2096 109),Z3849,Z950⟩,⟨Z1197,(R (R Z2646 u119 119) u123 123),Z4076,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1210,Z2678,Z4155⟩,⟨Z388,Z1407,(R (R Z3093 u59 59) u64 64),Z388⟩,⟨(R u15 Z630 15),(R u43 (R u39 Z1751 39) 43),Z3540,(R u15 Z630 15)⟩,⟨Z962,(R u34 Z2135 34),Z3863,Z962⟩⟩,⟨⟨(R u65 Z128 65),Z1229,Z2799,(R u65 Z128 65)⟩,⟨(R u65 Z443 65),Z1436,(R u61 Z3184 61),(R u65 Z443 65)⟩,⟨Z695,(R u98 Z1839 98),Z3616,Z695⟩,⟨(R u82 Z1009 82),(R u48 (R u43 Z2228 43) 48),Z3914,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),(R Z2911 u128 128),(R u65 Z225 65)⟩,⟨(R u43 Z522 43),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3325,(R u43 Z522 43)⟩,⟨(R u15 Z780 15),(R u98 Z1948 98),Z3697,(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),(R u48 Z2341 48),Z3946,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1367 u31 31) u59 59),(R Z2990 u50 50),(R u15 Z305 15)⟩,⟨Z603,(R (R Z1629 u31 31) u64 64),Z3449,Z603⟩,⟨(R u82 Z906 82),(R u48 Z2026 48),Z3784,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4047,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1214,Z2682,(R (R Z4159 u53 53) u117 117)⟩,⟨Z403,Z1420,Z3112,Z403⟩,⟨(R u109 Z651 109),(R u34 Z1800 34),Z3560,(R u109 Z651 109)⟩,⟨(R Z969 u81 81),(R u98 Z2157 98),Z3873,(R Z969 u81 81)⟩⟩,⟨⟨Z172,(R Z1260 u17 17),Z2875,Z172⟩,⟨(R u65 Z452 65),Z1440,Z3196,(R u65 Z452 65)⟩,⟨Z710,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3620,Z710⟩,⟨Z1023,(R u48 Z2240 48),Z3918,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),Z2922,(R u65 Z232 65)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1502,Z3335,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u39 Z1965 39),Z3719,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1121 82),(R u48 Z2345 48),Z3958,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),Z2997,(R u15 Z314 15)⟩,⟨Z609,(R (R Z1653 u94 94) u95 95),Z3463,Z609⟩,⟨Z917,Z2056,Z3826,Z917⟩,⟨Z1182,(R (R Z2615 u55 55) u59 59),(R (R Z4060 u53 53) u117 117),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R Z2696 u114 114),Z4163⟩,⟨(R u1 Z414 1),Z1425,(R (R Z3120 u123 123) u128 128),(R u1 Z414 1)⟩,⟨(R u109 Z663 109),(R u34 Z1812 34),Z3578,(R u109 Z663 109)⟩,⟨(R u18 Z984 18),(R u98 Z2163 98),Z3895,(R u18 Z984 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,(R (R Z2883 u55 55) u64 64),(R Z190 u66 66)⟩,⟨Z497,Z1447,(R (R (R Z3225 u94 94) u125 125) u128 128),Z497⟩,⟨(R Z721 u94 94),(R u34 Z1917 34),Z3637,(R Z721 u94 94)⟩,⟨Z1063,(R (R Z2271 u107 107) u112 112),Z3934,Z1063⟩⟩,⟨⟨Z281,(R u82 Z1322 82),Z2948,Z281⟩,⟨(R (R Z560 u79 79) u107 107),Z1513,Z3359,(R (R Z560 u79 79) u107 107)⟩,⟨Z814,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3747,Z814⟩,⟨(R Z1150 u31 31),(R u109 Z2363 109),(R (R Z4029 u53 53) u117 117),(R Z1150 u31 31)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1394,Z3007,(R u39 (R u15 Z320 15) 39)⟩,⟨Z614,(R (R Z1657 u95 95) u128 128),Z3488,Z614⟩,⟨(R Z940 u17 17),(R u43 Z2068 43),Z3832,(R Z940 u17 17)⟩,⟨Z1191,(R (R Z2642 u119 119) u123 123),Z4064,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1225,(R (R Z2776 u50 50) u53 53),Z4167⟩,⟨(R u1 Z424 1),Z1429,(R u63 (R u61 Z3128 61) 63),(R u1 Z424 1)⟩,⟨Z678,(R u98 Z1827 98),Z3602,Z678⟩,⟨(R u82 Z999 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3902,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R (R Z2906 u119 119) u128 128),(R u1 Z205 1)⟩,⟨Z512,(R u61 Z1466 61),Z3318,Z512⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1937 98),Z3680,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R u111 (R u109 Z2315 109) 111),Z3938,(R u18 Z1087 18)⟩⟩,⟨⟨Z293,Z1349,(R (R Z2964 u123 123) u125 125),Z293⟩,⟨Z590,Z1525,Z3434,Z590⟩,⟨(R (R Z825 u79 79) u112 112),(R u48 (R u39 Z2019 39) 48),Z3761,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2375,Z4035,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1400,(R Z3017 u114 114),(R (R Z352 u79 79) u103 103)⟩,⟨Z618,(R u98 Z1736 98),Z3496,Z618⟩,⟨Z951,(R u109 Z2109 109),Z3854,Z951⟩,⟨Z1199,Z2647,Z4077,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
