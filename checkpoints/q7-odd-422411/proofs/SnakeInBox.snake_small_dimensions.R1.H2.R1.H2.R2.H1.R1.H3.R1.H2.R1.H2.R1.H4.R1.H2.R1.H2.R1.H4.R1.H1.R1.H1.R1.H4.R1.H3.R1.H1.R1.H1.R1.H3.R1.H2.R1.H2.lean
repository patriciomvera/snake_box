import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2559922 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218610196615) (lf 62127843434513) (lf 1139548161054703804)) (node (lf 113809185431687) (lf 1450033) (lf 15101141145) (lf 3490139)) (node (lf 100615985488019) (lf 100617260679318) (lf 7047274535) (lf 126454307012636)) (node (lf 1288047087694561294) (lf 1745101) (lf 1085498367919587536) (lf 131956428636256))) (node (node (lf 11208417415) (lf 7046897705) (lf 132505178579089) (lf 3178765)) (node (lf 7600842271574514024582) (lf 132504104607917) (lf 1126020867820241050) (lf 3375473)) (node (lf 50029859676187) (lf 846779546229620890) (lf 1071983720075411622) (lf 105564793733166)) (node (lf 53328528793629) (lf 13490512009) (lf 1126034063570518226) (lf 138554706460786))) (node (node (lf 13624254603) (lf 95669055742090) (lf 16309248211) (lf 3326245)) (node (lf 5570224147) (lf 133602945179827) (lf 139103053766869) (lf 95667175669776)) (node (lf 120407194820755) (lf 106115557187741) (lf 1941613) (lf 119859250413626)) (node (lf 53330676293649) (lf 113263389532298) (lf 136905641074869) (lf 53330676293649))) (node (node (lf 112711552868493) (lf 8707709976289488486540) (lf 1630359) (lf 3408193)) (node (lf 117110136348821) (lf 16443154611) (lf 9298154428528259072156) (lf 102264782405656)) (node (lf 121506840682651) (lf 9298010295745849426076) (lf 16040911055) (lf 119860592590926)) (node (lf 123705863905425) (lf 1695823) (lf 16712114409) (lf 123705863905425)))) (node (node (node (lf 9799024774) (lf 127004935774343) (lf 62128917192721) (lf 2056431)) (node (lf 96217938911371) (lf 62126769446959) (lf 1794139) (lf 3408225)) (node (lf 10671546503) (lf 35737953542169) (lf 128108608643239) (lf 136349911810076)) (node (lf 88521357582479) (lf 127007486189767) (lf 1085497268139327664) (lf 131956831289446))) (node (node (lf 13745036271623) (lf 11879653513) (lf 132506252353681) (lf 3522833)) (node (lf 97317584773263) (lf 132503030800529) (lf 53332555817045) (lf 3539313)) (node (lf 32437673615371) (lf 1126002723126591642) (lf 13282196222757367775272) (lf 102266795671606)) (node (lf 35736342749201) (lf 1908937) (lf 1126033512673722546) (lf 35736342749201))) (node (node (lf 11476885643) (lf 7315234859) (lf 1089990970819895442) (lf 3408175)) (node (lf 14161191059) (lf 133603213631667) (lf 139103053766813) (lf 113259361976336)) (node (lf 120409073868947) (lf 103916399599773) (lf 1639378441399271468) (lf 131953878499386)) (node (lf 123705863954589) (lf 7315496973) (lf 1135043461982617780) (lf 123705863954589))) (node (node (lf 1171471) (lf 1360113478899417102) (lf 2040021) (lf 3547567)) (node (lf 1237015) (lf 1499191) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 103914654638221) (lf 1441187618913452064) (lf 1974385) (lf 131955220676686)) (node (lf 8265006124671624773784) (lf 1504245711217672206) (lf 16980598971) (lf 8265006124671624773784)))) (node (node (node (lf 4765048839) (lf 127005875298439) (lf 123709085573321) (lf 3195139)) (node (lf 113810124955783) (lf 97318524526737) (lf 1558295504352788506) (lf 3539297)) (node (lf 1253401) (lf 33539064422427) (lf 131407143526599) (lf 113260301500446)) (node (lf 87971601793174) (lf 127007486173319) (lf 138005152948403) (lf 1966192))) (node (node (lf 900812294652502150) (lf 1400875) (lf 8855446076609906933904) (lf 3359007)) (node (lf 114910844559497) (lf 8855301943827497320592) (lf 68725718605853) (lf 3219847)) (node (lf 102815008792731) (lf 68723839311931) (lf 136904835915977) (lf 123157516910646)) (node (lf 35736342732825) (lf 50033081294923) (lf 68727597867061) (lf 35736342732825))) (node (node (lf 9887797121270329483274) (lf 12684992683) (lf 16443416787) (lf 3277107)) (node (lf 12013756563) (lf 1089971177462849682) (lf 123709890863261) (lf 1179664)) (node (lf 8043618172539944263826) (lf 139101174472885) (lf 139104127393965) (lf 119859653066816)) (node (lf 123705863954577) (lf 13758980237) (lf 942183) (lf 123705863954577))) (node (node (lf 25840603750411) (lf 131403519221927) (lf 1843353) (lf 3359055)) (node (lf 100615582834835) (lf 3691405351) (lf 15101305041) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 1657386792259289136) (lf 123159932829786)) (node (lf 1417385) (lf 1071971074416656526) (lf 1135045111048782010) (lf 1417385)))) (node (node (node (lf 13355786375) (lf 1384489) (lf 123709085573265) (lf 3350935)) (node (lf 7600770206283894702214) (lf 132503030849705) (lf 138003407855819) (lf 3244397)) (node (lf 10805780629) (lf 103916399648939) (lf 1071984270166999238) (lf 1294366)) (node (lf 1318945) (lf 7047094345) (lf 138005018599635) (lf 133057014022256))) (node (node (lf 2885902347) (lf 96218878664843) (lf 1522279351851835410) (lf 3522847)) (node (lf 7674638247921714299016) (lf 63225878470707) (lf 123709890978005) (lf 3383707)) (node (lf 102814874558603) (lf 68723839311917) (lf 136904835670185) (lf 136351656640566)) (node (lf 53330676293661) (lf 113813212455051) (lf 139104664576213) (lf 53330676293661))) (node (node (lf 112709673787531) (lf 15906250925) (lf 16443482325) (lf 3506491)) (node (lf 1220629) (lf 7852204085) (lf 9298167940976811344076) (lf 138548129792016)) (node (lf 1286173) (lf 139100905971869) (lf 138554371571884) (lf 131954281152576)) (node (lf 106113677893777) (lf 15906611405) (lf 2039929) (lf 106113677893777))) (node (node (lf 87420906365067) (lf 1071953480082866342) (lf 16711950549) (lf 3277139)) (node (lf 10671562903) (lf 12282380454) (lf 1884387) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 12953452704) (lf 132507057856721) (lf 136354072559706)) (node (lf 1368103) (lf 62127843434573) (lf 139105067245757) (lf 1368103))))) (node (node (node (node (lf 1138823) (lf 127005338443943) (lf 62128917192781) (lf 1139548161054572732)) (node (lf 96217938927759) (lf 35737416622125) (lf 16711950489) (lf 3539291)) (node (lf 10671546515) (lf 35737953558553) (lf 6912794663) (lf 1277980)) (node (lf 1288046537603203086) (lf 14228750536) (lf 1085498367919587504) (lf 136354475212896))) (node (node (lf 13355901063) (lf 11879653543) (lf 132506252353737) (lf 3195149)) (node (lf 1187857) (lf 132503030833297) (lf 1126020867820175514) (lf 3457393)) (node (lf 50029725442067) (lf 1126003273486450858) (lf 1908841) (lf 123156980039726)) (node (lf 18144022437905) (lf 1712329) (lf 1126034063570518194) (lf 138555109113976))) (node (node (lf 10403045515) (lf 102266125508746) (lf 14698569875) (lf 3162407)) (node (lf 10134659219) (lf 133603213615283) (lf 121510733455517) (lf 100065222246416)) (node (lf 102815008776331) (lf 139101174472891) (lf 68727060930637) (lf 123157785346106)) (node (lf 88521357631641) (lf 119860459298954) (lf 1135043461982863540) (lf 88521357631641))) (node (node (lf 112711552966797) (lf 1433647) (lf 14161600663) (lf 3473729)) (node (lf 954848893111279762) (lf 12685058197) (lf 9298167940976408625308) (lf 105563317338136)) (node (lf 103914386186381) (lf 9298023808193998979228) (lf 16040911023) (lf 123159127523406)) (node (lf 123708011454617) (lf 44535523139599) (lf 16712106216) (lf 123708011454617)))) (node (node (node (lf 4764803079) (lf 100617059360903) (lf 123709085573325) (lf 2048238)) (node (lf 113810124955787) (lf 62125695688721) (lf 1558296054712647754) (lf 3473761)) (node (lf 12282224791) (lf 35737953443865) (lf 131407277777095) (lf 138548935098396)) (node (lf 87421577519247) (lf 15503794375) (lf 1990771) (lf 133056342933606))) (node (node (lf 40133852274697) (lf 15637815465) (lf 8855446076609906966728) (lf 3522841)) (node (lf 114909770817679) (lf 132504104607889) (lf 53332555817037) (lf 3252619)) (node (lf 50031738740763) (lf 1548349) (lf 136905372803303) (lf 105565330604086)) (node (lf 53328528793617) (lf 1646729) (lf 2007157) (lf 53328528793617))) (node (node (lf 13624369291) (lf 7315365933) (lf 7852433491) (lf 3457327)) (node (lf 10403111059) (lf 133602945163411) (lf 139103322218709) (lf 119856431841296)) (node (lf 120409073868939) (lf 139100906021037) (lf 139104396091597) (lf 136351925076026)) (node (lf 88521357598865) (lf 14027432139) (lf 991347) (lf 88521357598865))) (node (node (lf 25840603766799) (lf 1360113478899384334) (lf 1745049) (lf 3178821)) (node (lf 17044108140563) (lf 3825655859) (lf 193520556802080) (lf 126454038577176)) (node (lf 121508719763613) (lf 1441187618913386528) (lf 1657386792527921232) (lf 133054732320846)) (node (lf 8265006124671624741008) (lf 131405532684431) (lf 16846315739) (lf 8265006124671624741008)))) (node (node (node (lf 9597689991) (lf 819750800968704134) (lf 132505178595529) (lf 3227907)) (node (lf 113811198697607) (lf 132503030849709) (lf 138003542139091) (lf 3211625)) (node (lf 10330428900450345598996) (lf 1414163272303001626) (lf 131407143526567) (lf 119857371365406)) (node (lf 87971601793166) (lf 15503777927) (lf 134706483716307) (lf 1982578))) (node (node (lf 1138699) (lf 32438747504683) (lf 8855446076609772716176) (lf 3408159)) (node (lf 114910844690577) (lf 8855301943827497287824) (lf 68725987057749) (lf 3375485)) (node (lf 120407194837147) (lf 68723570860077) (lf 136904835915945) (lf 126456051843126)) (node (lf 53328528777241) (lf 50033081278475) (lf 139104933028083) (lf 53328528777241))) (node (node (lf 9887797121271134789642) (lf 15906218155) (lf 1810645) (lf 3309875)) (node (lf 14161240211) (lf 1089973376486105234) (lf 139103322218653) (lf 131951059927056)) (node (lf 8043618172539944263818) (lf 106115557073053) (lf 138554573168844) (lf 123158187999296)) (node (lf 123708011454623) (lf 14832771277) (lf 942135) (lf 123708011454623))) (node (node (lf 25840603750407) (lf 131403384971431) (lf 2040009) (lf 3457359)) (node (lf 10268893331) (lf 3691307031) (lf 15101304993) (lf 86871887822876)) (node (lf 8117414157133615939732) (lf 12953551024) (lf 132507192107185) (lf 126458467762266)) (node (lf 1482921) (lf 1071971074416623758) (lf 2072701) (lf 1482921)))) (node (node (node (lf 10134610055) (lf 3825541159) (lf 132505178595473) (lf 3482023)) (node (lf 7600842263877932630150) (lf 106114751783057) (lf 138003407855771) (lf 3260781)) (node (lf 720660063086346376) (lf 103916399648923) (lf 1071984270166999206) (lf 131951999451166)) (node (lf 18144022470681) (lf 14027399367) (lf 138005018599603) (lf 136355548954736))) (node (node (lf 9597722763) (lf 102815948431499) (lf 14698586323) (lf 3178789)) (node (lf 7674638256168252850316) (lf 11289920813158069854226) (lf 123709890977997) (lf 83572547584016)) (node (lf 120407060603019) (lf 68723839311901) (lf 1080992019110232232) (lf 138550679928886)) (node (lf 35736342700049) (lf 120410282221707) (lf 139104664576181) (lf 35736342700049))) (node (node (lf 95118293049483) (lf 12684992653) (lf 14832803989) (lf 3522875)) (node (lf 15944596496403) (lf 7852171285) (lf 8265136760400524181660) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 16175194343) (lf 133053792796736)) (node (lf 123705863938193) (lf 14832738445) (lf 8121131113) (lf 123705863938193))) (node (node (lf 96216999387275) (lf 1071953480082866318) (lf 15101239449) (lf 3293523)) (node (lf 100615582834823) (lf 12282380438) (lf 1982691) (lf 113260167282716)) (node (lf 1302559) (lf 178126521466952) (lf 132507057856689) (lf 138553095848026)) (node (lf 56628540203047) (lf 53331750412361) (lf 139104664527037) (lf 56628540203047))))) (node (node (node (node (lf 1204359) (lf 100616656707719) (lf 62128917192777) (lf 1139548160517701820)) (node (lf 113810124972175) (lf 35737416622121) (lf 16711753881) (lf 3318163)) (node (lf 12282159251) (lf 66524816023607) (lf 131407277777123) (lf 131951865233436)) (node (lf 88521357615255) (lf 1630279) (lf 1085498367919390896) (lf 138553498501216))) (node (node (lf 13356032135) (lf 11342766217) (lf 123709085524113) (lf 3244301)) (node (lf 82209907429036952849072140) (lf 106114751733905) (lf 1126020317460381850) (lf 3482023)) (node (lf 50031738724379) (lf 1126003273486450842) (lf 66528037642343) (lf 1425454)) (node (lf 35736342749209) (lf 15638077641) (lf 1126034063570387122) (lf 35736342749209))) (node (node (lf 11476787339) (lf 3288703019) (lf 16309182611) (lf 3211559)) (node (lf 10403094675) (lf 133602810945683) (lf 139103053766861) (lf 102264245534736)) (node (lf 120407194820747) (lf 103916399665309) (lf 68727060930605) (lf 126456320278586)) (node (lf 88521357631633) (lf 119860593516682) (lf 1117027414004367540) (lf 88521357631633))) (node (node (lf 774704907479523466) (lf 26941189349391) (lf 14094483606) (lf 3506497)) (node (lf 954862087250813074) (lf 16443220149) (lf 1843297) (lf 113259898847256)) (node (lf 121508719730843) (lf 1581121) (lf 16040714415) (lf 126457662455886)) (node (lf 123708011454609) (lf 1504246261309063182) (lf 16980599027) (lf 123708011454609)))) (node (node (node (lf 2617368583) (lf 127005875364007) (lf 132505178595533) (lf 3162371)) (node (lf 113811198697611) (lf 62126769446929) (lf 1558296054712647706) (lf 3490145)) (node (lf 12282159239) (lf 66524816023577) (lf 131407277777063) (lf 102265185058846)) (node (lf 720663361889681550) (lf 15503843527) (lf 64329148424243) (lf 136354877866086))) (node (node (lf 900803498022609030) (lf 15637749897) (lf 8265082710607389065360) (lf 3391773)) (node (lf 114910844559503) (lf 8855301943827497320616) (lf 68725987057755) (lf 3342711)) (node (lf 87421711769747) (lf 35738222026797) (lf 132506789404873) (lf 113261912113206)) (node (lf 53330676293663) (lf 15638012041) (lf 68727597867123) (lf 53330676293663))) (node (node (lf 13624500363) (lf 7315234829) (lf 1745107) (lf 3506479)) (node (lf 12013723795) (lf 133603213598867) (lf 123709890928797) (lf 123154966773776)) (node (lf 6862900449933387776138) (lf 139100906021021) (lf 139104396091565) (lf 138550948364346)) (node (lf 106113677910169) (lf 14832738507) (lf 991335) (lf 106113677910169))) (node (node (lf 43432789811215) (lf 1360112928808026126) (lf 1843401) (lf 3342661)) (node (lf 17044108140551) (lf 3825655847) (lf 1585320401323032608) (lf 1245208)) (node (lf 121508719730829) (lf 1441187618644951072) (lf 1657386792527921200) (lf 136353267253326)) (node (lf 8265006124671490523280) (lf 1071971074416656582) (lf 16846315707) (lf 8265006124671490523280)))) (node (node (node (lf 10134560903) (lf 1035923583082487942) (lf 114912858284177) (lf 3285391)) (node (lf 113811198828687) (lf 106114751783081) (lf 121510733439131) (lf 3342697)) (node (lf 10330428900450345598984) (lf 1414163272302936090) (lf 127008828350631) (lf 123155906297886)) (node (lf 87971601760398) (lf 1035941177416278150) (lf 134706483716275) (lf 2031736))) (node (node (lf 1812045835) (lf 32438747488267) (lf 1728595) (lf 3473695)) (node (lf 6493974569610265067656) (lf 8855301943827363070096) (lf 68725987057741) (lf 3391869)) (node (lf 102814874558611) (lf 68723570860061) (lf 136905372803273) (lf 1490998)) (node (lf 35736342732817) (lf 1486230763086635018) (lf 136905641320661) (lf 35736342732817))) (node (node (lf 86321394720907) (lf 12685025453) (lf 2007253) (lf 3359035)) (node (lf 14161436819) (lf 1089973376620322962) (lf 139103053717661) (lf 133050571571216)) (node (lf 8043618171440365453450) (lf 139101174472877) (lf 138554573168812) (lf 126456722931776)) (node (lf 106113677893785) (lf 15906513101) (lf 843831) (lf 106113677893785))) (node (node (lf 43432789794823) (lf 131403384938639) (lf 1646745) (lf 3490127)) (node (lf 87421443301511) (lf 100617327796375) (lf 15101206689) (lf 100066027552796)) (node (lf 8117414157133615939724) (lf 12953551008) (lf 132507192074449) (lf 1785946)) (node (lf 1482925) (lf 1071970524325265550) (lf 1711436585662906428) (lf 1482925)))) (node (node (node (lf 11208351879) (lf 7046766631) (lf 132506252353741) (lf 3514795)) (node (lf 7600842271574581174410) (lf 132504104607919) (lf 1126020867820241098) (lf 3342701)) (node (lf 1269787) (lf 138001394393267) (lf 1044962122311188646) (lf 136350046027806)) (node (lf 18144022470673) (lf 1646791) (lf 138005018468531) (lf 138554572243056))) (node (node (lf 10403029131) (lf 102816082649227) (lf 16309199059) (lf 3227941)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 139103322218715) (lf 85771570872336)) (node (lf 120409073885339) (lf 106115557187765) (lf 1117020816129196200) (lf 105565599039546)) (node (lf 53328528744465) (lf 120410416439435) (lf 139104933028053) (lf 53328528744465))) (node (node (lf 112710479093899) (lf 15906349229) (lf 1728711) (lf 3350935)) (node (lf 46731190542357) (lf 12685058227) (lf 9298167940976811344028) (lf 86871619387416)) (node (lf 85837127663781805736280076) (lf 7084401006900703232156) (lf 16175194319) (lf 136352327729216)) (node (lf 123708011454621) (lf 15906480269) (lf 8121131065) (lf 123708011454621))) (node (node (lf 113809185431691) (lf 1071953480082833550) (lf 16711852185) (lf 3359067)) (node (lf 10268893319) (lf 100617260679318) (lf 1892455) (lf 119857237147676)) (node (lf 1288047087694594070) (lf 1679561) (lf 132507057660081) (lf 126458870415456)) (node (lf 10847144912192706764806) (lf 62128917192783) (lf 139104664395965) (lf 10847144912192706764806))))) (node (node (node (node (lf 1204363) (lf 127005875314855) (lf 53331750363153) (lf 1139544861982818492)) (node (lf 113811198713999) (lf 35737416622097) (lf 1117015867118911640) (lf 3375457)) (node (lf 100615985488007) (lf 66524279136281) (lf 128108608643271) (lf 133051376877596)) (node (lf 88521357615247) (lf 13893181639) (lf 1085498367650955440) (lf 1884262))) (node (node (lf 7305658333200028598407) (lf 15637749927) (lf 132505178546321) (lf 3457297)) (node (lf 82209907429036952849072136) (lf 132504104607913) (lf 1810525) (lf 3506545)) (node (lf 32437673615379) (lf 1126003273486385306) (lf 66528037642281) (lf 131953073193006)) (node (lf 53328528793625) (lf 14027399305) (lf 1099011914909499570) (lf 53328528793625))) (node (node (lf 13624270987) (lf 4094009387) (lf 133605361344659) (lf 3359023)) (node (lf 12013707411) (lf 102816619585683) (lf 121510733389981) (lf 105562780467216)) (node (lf 120409073901723) (lf 139100906021045) (lf 1639371844329504812) (lf 1523770)) (node (lf 106113677910173) (lf 1679437) (lf 1135041812513849524) (lf 106113677910173))) (node (node (lf 918828891648401546) (lf 1360113478899417126) (lf 1843413) (lf 3522881)) (node (lf 954862087519273109) (lf 1098981675319574676) (lf 193520556802128) (lf 119856968712216)) (node (lf 103914654638229) (lf 1441187618913452080) (lf 1080995317645164718) (lf 1687630)) (node (lf 8264866511433774596240) (lf 1504246261309030414) (lf 16980599003) (lf 8264866511433774596240)))) (node (node (node (lf 2617434119) (lf 127005338427527) (lf 114912858316945) (lf 3187075)) (node (lf 96217938911367) (lf 106114751783085) (lf 1558296054712582170) (lf 3514795)) (node (lf 6715326495144419672198) (lf 1531963) (lf 128108608413863) (lf 105563719991326)) (node (lf 720663361889681550) (lf 13893165191) (lf 138005152948451) (lf 138553901154406))) (node (node (lf 900812294115631238) (lf 1044931881915957384) (lf 8855446076609906966672) (lf 3522845)) (node (lf 97317584773261) (lf 8855234388183685070992) (lf 53332555816989) (lf 3187075)) (node (lf 87421711769739) (lf 35738222026781) (lf 132506789404841) (lf 119858981978166)) (node (lf 18143888220177) (lf 1663051) (lf 68727597867093) (lf 18143888220177))) (node (node (lf 7453250302387237781643) (lf 11879686315) (lf 14832804051) (lf 3522863)) (node (lf 14161207443) (lf 837769598330101906) (lf 139103322218701) (lf 126453501706256)) (node (lf 8043492070650799079562) (lf 106115557138589) (lf 132507057627309) (lf 113262583201856)) (node (lf 106113677910161) (lf 15906480331) (lf 991287) (lf 106113677910161))) (node (node (lf 43433863553039) (lf 97318524477583) (lf 2040033) (lf 3162443)) (node (lf 30238650343447) (lf 3825655831) (lf 193520556703776) (lf 131951596797976)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 1657386792527724592) (lf 138552290541646)) (node (lf 160532187676712) (lf 936862535504150670) (lf 16846119099) (lf 160532187676712)))) (node (node (node (lf 11208302727) (lf 1035927981128999046) (lf 132506252353743) (lf 3326211)) (node (lf 6420178585566483398790) (lf 97318524493969) (lf 121510733373595) (lf 3178861)) (node (lf 10805780631) (lf 1414162721943142426) (lf 131407143297191) (lf 126454441230366)) (node (lf 87421510402190) (lf 4899528713) (lf 134706483585203) (lf 2064508))) (node (node (lf 2885787659) (lf 102816082665643) (lf 63228026200147) (lf 3490079)) (node (lf 7674566190327676371080) (lf 1466419) (lf 68725987057693) (lf 3416479)) (node (lf 120407060603027) (lf 68723839311925) (lf 136905372803241) (lf 131953610063926)) (node (lf 53328528777233) (lf 120410416455883) (lf 136905641320629) (lf 53328528777233))) (node (node (lf 95117487743115) (lf 11879686285) (lf 1745045) (lf 3391803)) (node (lf 7748434236364146507923) (lf 4094107701) (lf 139103053652125) (lf 136349106503696)) (node (lf 8043618172539877081226) (lf 139101174472861) (lf 131957301805228) (lf 1572928)) (node (lf 123705863938201) (lf 14027432077) (lf 1684412238985478198) (lf 123705863938201))) (node (node (lf 43433863667727) (lf 792729753094504590) (lf 2039961) (lf 3539279)) (node (lf 100615985504407) (lf 100617260679318) (lf 123709823778976) (lf 102265050841116)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 132507192074417) (lf 131956025983066)) (node (lf 12081004712) (lf 1712209) (lf 1711436585126035516) (lf 12081004712)))) (node (node (node (lf 13355835527) (lf 3825606697) (lf 123709085556881) (lf 3547567)) (node (lf 7600842271574581174406) (lf 106114751766673) (lf 990912328639266970) (lf 3285391)) (node (lf 32437673631771) (lf 138001260044443) (lf 1071984270166769830) (lf 138549069316126)) (node (lf 35736342749213) (lf 15638012103) (lf 133605898215603) (lf 136355683172466))) (node (node (lf 11476770955) (lf 102266259734699) (lf 133604958691475) (lf 3260709)) (node (lf 1812127763) (lf 100617462112403) (lf 123709890977949) (lf 86871082516496)) (node (lf 102815008776339) (lf 106115557187757) (lf 1117024664621220008) (lf 113262180548666)) (node (lf 53330676293657) (lf 119860593524939) (lf 139104933028021) (lf 53330676293657))) (node (node (lf 112710479126669) (lf 15906218125) (lf 1728663) (lf 3375425)) (node (lf 117108525670547) (lf 12148170901) (lf 9298167940976811278492) (lf 100065759117336)) (node (lf 103914654638235) (lf 9298023808194401697964) (lf 16175194287) (lf 138551351017536)) (node (lf 106113677861009) (lf 8707854109071898132620) (lf 8121032761) (lf 106113677861009))) (node (node (lf 87420906365063) (lf 1071952929991475342) (lf 16711950537) (lf 3391835)) (node (lf 12282175639) (lf 12282282134) (lf 7047274567) (lf 123155772080156)) (node (lf 1288047087694594062) (lf 1745097) (lf 132506789224625) (lf 1835104)) (node (lf 100617059377319) (lf 53331750412305) (lf 1139548161054703836) (lf 100617059377319))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8e366828b0e45 0x1c86145828d0e41 0x1c8436082890d8d 0x1c861d183828d83) (w 0xe6e1fa839b07e1 0x197c318c6b90c61 0x197a3d3c17d0f4b 0x1e941b547a98d72)) (q (w 0x1eb602280968f57 0x1ebe043840f07e1 0x1992333c61f0ccd 0x1ec631b836d0c3a) (w 0x121a3d9c12b0e85 0x11d41c147b58746 0x1ede35c864688eb 0x1a1a3dcc1ad09dd))) (q (q (w 0x1ef60c087bb8c62 0x1b3a32ac6b90ca9 0x1afa3dfc7890812 0x191a3e0c71b0812) (w 0x89c29f46478f52 0x1f1602380088f87 0xfcc3e3c3cb0e41 0x103c20a83828f93)) (q (w 0x1f361dc83828f97 0x18e23e7c04b0011 0x8c419346398c3e 0x1f4e10582fe8fa3) (w 0x1c123eac28906d9 0x18d23ebc777095e 0x5fa3ecc64b0d4a 0x1f760d687db8256)))) (q (q (q (w 0x1cca3e4c7c907e9 0x1e323efc5cd0b9e 0x1e363ef87390baa 0x1f7e0d681a90d99) (w 0x65a3f0c2cd0011 0xcc41b347e38216 0x161c1ea85828fcb 0x5c01847e78c12)) (q (w 0x941c582148fd3 0x1fb63ec817e8fd7 0x1fbe12882530c01 0x7ba3f8c6550cbd) (w 0x1f1a30ac6150c7e 0x83428d463f889a 0x1fd62d985a48fe7 0x1fde1b587a50301))) (q (q (w 0xb1c3fcc23d0011 0x1a223fdc325064e 0x6423fec6b50d6e 0x1a3c34647ff81f2) (w 0x13b4401c6651003 0x19ce3528672900b 0x193433ac68f0ce9 0x20261a881f6900f)) (q (w 0x1982405c7bb09d9 0x22406c6b50d6e 0x22407c1370276 0x19f2408c1350272) (w 0x205634388138d72 0x18cc32bc6b70cad 0x2066402836a902f 0xde440dc25506c1))))) (q (q (q (q (w 0x1864336481d86ea 0xfb240fc64106f6 0x132c1c14821871a 0x9641bb44cb899e) (w 0x13141db84a2899f 0x11ac23a48238bce 0x183c33783b488eb 0x192a1dac37b0cd6)) (q (w 0x198c135864b8c36 0x209604580088cdf 0x5460a9800702a1 0x11ec0a9c40b0705) (w 0x22413c4f70902 0x20ae0a08829828a 0x1aa2416c2b70625 0x1cb2417c5710c3e))) (q (q (w 0x1c62418c76d0b9e 0x193a419c7570fee 0x13141c148358c3e 0x1ad635b86b4906f) (w 0x1e0a41cc61d0c6d 0x20ee3988753060a 0x7da41ec08b0325 0x25413d483f851e)) (q (w 0x9ac30e864c9083 0x19ac1bd461d8c6e 0x7bc30c86408c6f 0x50c09f80088c33) (w 0x20fe14a883e8c83 0xcfc1b9824f0645 0x211619e81f69087 0x9ac423c7b70d0d)))) (q (q (q (w 0x212e401836a9093 0x65a426c3cd0781 0x21460a1884f8112 0x1d6a429c095032d) (w 0x1d723adc75d0b96 0x1e0a42ac72b0b9e 0x182a42bc7310b9e 0xa741b948598aca)) (q (w 0x21761de800890b7 0x2242fc5b30b45 0x179c3054861858e 0x2196337836a90c7) (w 0x19c2433c1410321 0x1ae634386718d72 0x1adc33f486987ce 0x21b61c683f290d7))) (q (q (w 0xf9c437c6730c69 0x21ce0ff81f690e3 0x25a43ac2a106ed 0x21de1f983ed008e) (w 0x13dc1f683cd0705 0x21ee16e82f890f3 0x13a43ec40b10f1 0x21ec41f487f82a2)) (q (w 0xef424e4881841a 0x8342b1851e9107 0x221e106827e910b 0x2226198832f0e15) (w 0x222e3a2832f0e01 0x9ea446c7b10301 0x602447c08d047a 0x5da448c26b0fb2)))))) (q (q (q (q (q (w 0x14f2449c4d706b6 0x22562c28583074a 0x225e170859105a5 0x22660ff829504f9) (w 0x1d1438b811f0e01 0xcf415e83229137 0xe8c1d48586913b 0xe8c1e58432913f)) (q (w 0x1a8a450c3f307ea 0x12c43b848a38c36 0x10ca452c6ff0f0a 0xfca453c37f0702) (w 0xf2c1e148a98722 0x160c1ea85589157 0x14f42c348ad8b0e 0x15641be83d5115f))) (q (q (w 0x70c0c848b1912a 0x129245ac0f91167 0x22426c4a1109a 0x20341b448b78122) (w 0x22ee09681909173 0x22f608481030011 0x20a606581091051 0xc9419482510481)) (q (w 0x2306357860c917f 0x230e0f780010c76 0xba462c0950e49 0x191c1b5402f8756) (w 0x183400048c784d2 0x404004460d8c1e 0x93c121460f820e 0x1bc2464c27f04fa)))) (q (q (q (w 0xc52465c303060a 0xd841b947f18fe2 0x7cc467c2a7119b 0x104c1c148d183e2) (w 0x187e30f865a91a7 0x198a32dc0910329 0x20da30dc6a30c36 0x1a8e24e84c18982)) (q (w 0x20de128825504f5 0x155a46ac22304f5 0x1164302457d8afa 0x2366047800891af) (w 0xa2439382870da5 0x8c4194472784c6 0xc1e183875c91b7 0x11941c384670705))) (q (q (w 0xe561ce839491bb 0x110425248df88ca 0xb4c17d48e18bd6 0x15841c683f491c7) (w 0x20862b0882091cb 0x1192473c4bb0705 0xe0a474c021004a 0x941f748eb88a6)) (q (w 0xe1c1f648ed803a 0x23c61db838291df 0x16042c2822b0a79 0x119c236838291e7) (w 0x23de12a835c91eb 0x13da47cc38f08c9 0x11fc1c148fb8392 0x23f615b830088ff))))) (q (q (q (q (w 0xe0a24dc49b032d 0x11400448ff889e 0x12e625c88e69203 0x17fc301825d0aad) (w 0xacc0f882b091cf 0x54e20881528563 0x193a159c25d099d 0xc405b4411905e)) (q (w 0x133e03c80bb054a 0xdec00088c10cd5 0x36c01580290c9f 0x6bc089811501ba) (w 0x19ae16e83748053 0x158c27c482f859e 0x240e17285c89183 0x23042d149058bfa))) (q (q (w 0x108e2118382920f 0xc02484c0790325 0xb24194490b8592 0x243e19f8326921b) (w 0x207c0f749118c12 0xde412a8374903f 0x24562ad84f89227 0x181248bc3a309ed)) (q (w 0x7440c949198656 0x212c275491b80f2 0x13741c084de9097 0x137e20484ee89bb) (w 0x1682353c68f0d4d 0xe74232491d88b2 0x24863dd84ea923f 0x474253892382fa)))) (q (q (q (w 0xf342504925893a 0xb242d44927894a 0xafc17d49298bda 0x24b635b86329257) (w 0x193e1d883b30c9d 0x128424e804b0781 0x24be19d83688783 0x160a498c3d90ab1)) (q (w 0x1ae42734933854e 0xc249ac3fd07ca 0x161a00cc0190742 0x4ac0be43a18a56) (w 0x24e60ea8374926f 0x24dc33fc92d0cfd 0xe0a496c12b091e 0x11fa49dc48108f6))) (q (q (w 0x1074211447f88f2 0x160412c8930883b 0x8e40fb44238b0e 0xb8417283229263) (w 0x24fe3dd84ee927b 0x1b41ff894182fe 0x251608f817c9287 0x1b6a4a3c5ed0c15)) (q (w 0x17fa4a4c6bb033a 0x4c018494b8bca 0x1192009c0bd0176 0x12b4247494d871a) (w 0x159446a827e929f 0xfcc00e887691ab 0x12c02183f092a3 0x255640a84ea92a7))))))) (q (q (q (q (q (q (w 0x1a9c3464957891a 0x1a9e16485a28d1b 0x15aa49fc93f02f9 0xa941bc495987fa) (w 0x1e40e7818c92b7 0x25761118214831b 0xdea4afc3411271 0x20342fb437b8cda)) (q (w 0xfc400f83ec8cdb 0x258e19a831292c3 0x15ba3ddc7bb02fd 0x8410a496587fa) (w 0x25a617c82fb12cf 0xbe417d81f312cd 0x205640a84ec92cf 0x168a4b5c0cf05f5))) (q (q (w 0x14824b6c5b70582 0x1f0c290496f8722 0x16cc4a547c38a32 0x25c6113853a9297) (w 0x121a4b9c12b091d 0x17224bac46501fe 0x25de2d085a905c2 0x13b24bcc07f0011)) (q (w 0x1a0235cc3e50d72 0x52c25246818d1e 0x19f63d4867c8d1f 0x16023d4c11d0919) (w 0x10c0ca497b8a56 0x1b40bf497d8322 0x2606181836c92ff 0x21c6036887102fd)))) (q (q (q (w 0x24123f4c2250fd1 0x18c449490588b2 0x223e2b2888e80c7 0x21f23d7c5650f5d) (w 0x185c000487d86fa 0x184630880008c2f 0x7ba000c6130001 0x18f40f746138c76)) (q (w 0x175e35685d683df 0x189a316c6b70c59 0x19a431446278d4a 0x18ae334862a8c53) (w 0x190a317c6690c5d 0x1ac4311463b8d5e 0x184635886108c47 0x7ba000c6ab0001))) (q (q (w 0x1a7c34d41ef8d56 0x190e342867a8c7b 0x15f230bc65d0c2d 0x6ac4a1457d87aa) (w 0x9640f888ae8cbb 0x4944b146698ab2 0x1a1600b82148cf7 0x161234dc32f06d1)) (q (w 0x190c329469f87b2 0x902321c2bb0872 0x34c45f46538092 0x113c48e46a5800e) (w 0x168c22885a88d57 0x1ab6437817e88a3 0x156c30543e987d2 0x1ac602383c28d5f))))) (q (q (q (q (w 0x156235bc3f307da 0x21be2c0858704b2 0x5c219cc3390c31 0x224e09781930076) (w 0x392336c66d06d5 0x5c40ba80c305c6 0x76c27b40c38322 0x7da0edc4d1083e)) (q (w 0x10d42d248af8542 0xf924a1c2b7123b 0x140aa46ad8d5a 0x1b420086ac92c7) (w 0xbea4c2c1a31307 0x262616589878202 0xbea4c5c52b0845 0xa04336498d856e))) (q (q (w 0x14ac2c085870a82 0x263e1a186048cdb 0x4144c8c10d0011 0x224cac4651327) (w 0x88c17c49978726 0x266e22284649333 0x224cec39308c9 0xa9c0fb499f803a)) (q (w 0x268e03f81949343 0x9544d2c34f03ed 0x95415749a7854a 0x239a4d4c37906ea) (w 0x12c424648e78b7a 0x3544b549ab8242 0x5d406280e4935b 0x7c23240c582f2)))) (q (q (q (w 0x26c60dc884a935f 0xe0a4d9c1f90a35 0x7da26ac4d509ae 0x26de15489b58546) (w 0x14624dcc1bf06d1 0x26ee1c5855b0a5a 0x26f62c283a50b05 0x16e44dfc43d0b41)) (q (w 0x16ec2d145b98bca 0xdf4296886e9383 0xb040fb452d8ab6 0x271615281f69387) (w 0x4344ce49c786a2 0x1a5630c8694933b 0x17d43fec7fd09d5 0x272e40184ea9393))) (q (q (w 0x84418049cd86d2 0x14841cf851a939f 0xca41a5824093a3 0x27561a1832693a7) (w 0x26c24b3c9670b91 0xb7416849b1865e 0x5f24ebc329064e 0x3cc00449d99016)) (q (w 0x34417d40f381fa 0x276e20e84f681fb 0x277629183850a31 0x276a352c0d50d49) (w 0xb2417c49df88ce 0x278e1a581f693c3 0x130e26384c30705 0x178a4f2c2ab06f1)))))) (q (q (q (q (q (w 0x1ad42fa89e78b56 0x19b41fb84ed0d12 0x94109466d8a56 0x27ae2a585fe93d3) (w 0x27a628d89e90a31 0x27b6083821105fd 0xe0a4c5c55b1315 0x11a41c149ef8a6a)) (q (w 0x14c428c49f188e6 0x121423e838293e7 0x12164d3837888fb 0x1c8622983d30e41) (w 0x12824d3c33106d1 0xcc41b549f5826e 0x27e62df85e293ef 0x171a4fdc2c70601))) (q (q (w 0x16fc0fb49fd85ca 0x2806198884a93ff 0xbea45cc8b90be9 0xa8c2c44a0388be) (w 0xe8c29642a38a9e 0x281e12e8602940b 0x28261ec83cf0939 0x27c2505c4c51295)) (q (w 0x28362f584411412 0x1692507c2c90649 0x282a508c5b70586 0x1802505c9f1141a) (w 0x152c4a54a0d8a9a 0xcfc1b94a138706 0x285e1648968942b 0x146250cc22b0a75)))) (q (q (q (w 0x148250dc561071a 0x1f40044a1d89f6 0x14dc2958214943f 0x239e47383829443) (w 0x15ba511c0cd0649 0x1141f84a258d1a 0x28a60f38378944f 0xde41ba829f138d)) (q (w 0x20261aa8808938f 0x84a515c37f09b5 0x7641ba4a2d803a 0x28c61e688ea945f) (w 0x28ce21e85b50b41 0x14ac41083cf0b01 0x234a51ac40d0aba 0x14d443748d3881a))) (q (q (w 0x28de2ae83830826 0xfca477c41311dd 0x1ac61c688210d62 0x1ada51cc04b0325) (w 0xf3c3344a3b870e 0x28f616e82ce8cd3 0x24ca334c66911e5 0xe7c43749338a5e)) (q (w 0xdf42ae85eb0d6e 0xf3447f4a3f8826 0x29062068a3691ff 0x15ac521c68d09dd) (w 0x25be108896e8ad7 0x27d62f5844713e9 0x2532522c44d0891 0x1f0a523c0d30196))))) (q (q (q (q (w 0x27ca524c5190752 0x178a1c4c5610712 0xe042ab49f38a66 0x293634685709497) (w 0x7da527c40909be 0xdf451d4a5186a6 0x2956080819094a7 0x294a52bc5e90c15)) (q (w 0x27e40fb4a538aba 0x296e15082a714b3 0x160252ec5bb0c05 0x146252fc38307b2) (w 0x159c3054a618a56 0x299612c860094c7 0x192533c28106e5 0x11542e34a698076))) (q (q (w 0x137a536c5e314d7 0x2722512c409144a 0x652537c4b7036e 0x2140ca4a7181ee) (w 0x29d61e8806694e7 0x2253bc1250919 0x12b45004a7980f2 0x29ee1c6878c9403)) (q (w 0x27da53ec30d0e71 0xf0a53fc4ad100a 0x1f22540c3f5081e 0x2a0e47c838f089a) (w 0x185a542c34503ed 0x17d2543c1270252 0xb6619b836905b2 0x2a2626884cd0705)))) (q (q (q (w 0x26c2545c5ed0d5d 0x12bc4ab4a8d895e 0x26fe22a89be951f 0xa1c53f4a918706) (w 0xa4c13d4a938382 0x2a5e04683f4952b 0x85e46a821704fd 0x13aa162c2c50b4d)) (q (w 0x6c4804a99894e 0x64c1928327019a 0x106427b49018322 0x26961a989a49537) (w 0xc9254ec34f06e9 0xeb40094a9f859a 0x168a116c0bd045a 0xde21d6c2c30b6e))) (q (q (w 0xcfc4224aa1839e 0x5cc12d80669547 0x4840bf406782e2 0x20ec23b86e8954b) (w 0x6dc379483b8606 0x1a8e2f386a2954f 0x2aa61c7808107e5 0x2aae2f384c10941)) (q (w 0x16a2556c1f904d5 0x10c24f4aaf8bd6 0xef41f683f50e42 0x23404980089563) (w 0x2ab641a8aac9567 0x2255ac5410add 0x1a3a55bc0cd1106 0x1044135468f8bde)))))))) (q (q (q (q (q (q (q (w 0x2ae61e5842c8823 0x2aee0818141032d 0x223f8c7f106d5 0xb841674abd819a) (w 0xfca55fc5a90b42 0x12446448ab9156 0x18fe31f83f29583 0x237a433c10310cd)) (q (w 0x11042d44ac38886 0x168417085a8958b 0x91c4614ac78882 0x2b1c16785a8848f) (w 0x157c13d48c38882 0x2b2e10588c89593 0x84a566c20d05fd 0x84e28c8521044e))) (q (q (w 0xdaa567c1bf0dcd 0x1cc2568c32f036a 0x113447c483b9076 0x22a62b088a895a7) (w 0x148256ac1030321 0x5140c94ad7871a 0x2b6e1c6821295b3 0x238a461c5eb1185)) (q (w 0x238e17f821503e6 0x182a56eca4508c9 0xf6426d4adf8bca 0xc6c570c6030c02) (w 0xa243924ae38b46 0x2b9e0e786d095cb 0x1802574c3d30865 0xa244c04aeb85c2)))) (q (q (q (w 0x239431f894c95db 0x191c133463f871a 0x2bbe1508a148c8f 0x6000862500a1) (w 0xe52028c5fd13f9 0xbfa1cac465003e 0x1482312c8e3003a 0xc9a578c01d003e)) (q (w 0x208c1c14af38bde 0xdf41d18a3a95eb 0x274e4e983249477 0x155a57bc60f032d) (w 0xdcc3008af984b2 0xbe40838abc95f7 0x15743054afd85fe 0x21bc1cf83f295ff))) (q (q (w 0x146a209c55d0826 0x88c4664b018a56 0x8540f98b0383e2 0x2c1617d82f9020e) (w 0x7da583c3c307e9 0x162c27d4b0984ba 0x184432281fc9617 0x48c06d815a8c23)) (q (w 0x17a42d986a68247 0x2c36290853a8c8b 0x2c3e03780770d7d 0x2c3c388806b0d91) (w 0x2c462008570961f 0x1b1a2b5c3fd0ad5 0x2c4e3a9870f0356 0x1cfc388811f0df5))))) (q (q (q (q (w 0x2c5e25b84ea962b 0x1c3a58cc0ef1119 0x263a58dc74f00ee 0x944121498f8bd2) (w 0x9e4021899e963b 0x22446c499f84f6 0x2c7e11b81f691b3 0x2c8624a844f0891)) (q (w 0x2c8e10580fb0601 0x268a592c55f04f1 0x2b0413f41cb8396 0x235e46b85c49583) (w 0x9041ec855f0aad 0x18243f786030c02 0x155c2af82408fdf 0xe0422c860504a6))) (q (q (w 0x14723f7c7ef0c12 0x17bc2514b2789f6 0x170a595c4a71653 0x10243b445c391ae) (w 0x12bc38548d787fe 0x26741ca4b2d895a 0x8de11b8724872b 0x14f2483c609120d)) (q (w 0x13ec28d4b2f8752 0x2cce24f85f09663 0x2b5259ac67107c9 0x111446f4b37825a) (w 0x2b5609f8ad49673 0x65a59dca4511d1 0xc0259ec109011e 0x1e44bc4b3f8416)))) (q (q (q (w 0x244522839492f3 0xe560a181470012 0x65a579c14715e5 0x26c0cb401f803e) (w 0x7a5a1cabd1683 0xe04243401f8212 0x17b454f4b4586fa 0x1bf425b877a953f)) (q (w 0x17b456e4b47965a 0x2d264df897695bb 0x18025a5c24f03ed 0x114c2704b4d8b66) (w 0x182c18f827e969f 0x18041ec8556863f 0x16ac48e4b518c06 0xdf41bf84e0923b))) (q (q (w 0x22965a388a496a7 0x225a3c5e916a1 0x17b45984b5580f6 0x107c21283829663) (w 0x6c010827c884b 0x2d6614981f696af 0x130426d4b5b8532 0x116426a83d30996)) (q (w 0x2d7e1d4897096bb 0x2d8e5358b618bc6 0x10be217837d0861 0x22218c3810859) (w 0xff42764b658102 0x9f4022824296cf 0x2dae1a1837296d3 0x14b61bf841d0a59)))))) (q (q (q (q (q (w 0x2d763008b5d0c09 0x2db6295855b0b05 0x14f25b7c04b0299 0x2dc62c285890ab6) (w 0x180a213c4270705 0x14cc28d435986b2 0x2dd6025815696e7 0xfc25bbc5610c15)) (q (w 0x161a5bcc419010e 0xf3435b4b7b8aba 0x217e2f2885e96fb 0xde25bfc1070011) (w 0x3541694b81852a 0x2e1617085971707 0xe9429d857f1591 0x221e2b18886874b))) (q (q (w 0x2872564c1050011 0xeec24f4b878ac6 0xd540fb44bb8976 0xa3c1aa83729713) (w 0x2e3602282789717 0xbfc17c80cd05a5 0x2e462ab8606971f 0x24ea5c6cb8d04f9)) (q (w 0x10a45874b9386fa 0xc7417c4b95882e 0x89c13e4b97971e 0x19043f14b998456) (w 0x104e1be84129737 0x2d325cec5371159 0xffc3684b4d8bca 0xc9c11e8abc973f)))) (q (q (q (w 0x158c3054ba1864a 0x1afc0e087149747 0xff439647df8fbe 0x16ac1734ba58e6e) (w 0xc4c2fa80d9056e 0x18b432b86b502b6 0xff427740d9866a 0xcbc0dc8818974f)) (q (w 0x2ea623684b89033 0xf7402f835d0c09 0x15f612c857c9757 0x2c82028c45900a1) (w 0x10453a4b2181a6 0x25ee2ad897a94eb 0x2a723efc7df1625 0x156c4994b1383aa))) (q (q (w 0x2de62b28b789267 0xa8a562c5eb1589 0x17b41d642a38842 0x3d607a81ca875b) (w 0x2b5a0e5c6091661 0x43459f4ad78ac2 0x294e1d18a529663 0x21f21b2c3651075)) (q (w 0x159410b483b8702 0x21f62b08ada842f 0x133a56dc1f11739 0x1845d544cf8006) (w 0x2cfe4a6884c80c3 0x19b2571c5e915c5 0xc04f466d8ab6 0x1574477409d813a))))) (q (q (q (q (w 0x23be2f58ac6813f 0x2b724eac5e913a9 0x15843584ac78bde 0x18fe2b0863e8d63) (w 0x182267c1cf099d 0x94c2ab406187b6 0x12c24b83c295bb 0x11442e485a2892f)) (q (w 0x26be00d89ae973b 0x2eae00180050299 0xde41ba82951349 0x2c7658e8276975b) (w 0x13aa4b1c00312c5 0xd441b94baf9002 0x1b625d9c1f71763 0x1bea5dac76f07fe))) (q (q (w 0x90a5dbc6bd07fe 0x2ee613c8b8d04a6 0xbea495c1011255 0x1410a4bbb85ba) (w 0x157c3924bbd85a6 0x2f0600d82fe977f 0x29525e1cb6904f1 0x8345b04bc5825a)) (q (w 0x4041658300978f 0x2f2e5e382fe9793 0x267a5e6c1b30df1 0x274429f499f8092) (w 0x79435f453f8a36 0x3f452a49d18e2a 0x4bc0c94bcf8202 0x2f4e5e7800897a3)))) (q (q (q (w 0x2f5619a85ad14dd 0x6425ebc5eb0c15 0x1a542944bd981ee 0x2f6e28985a28d2b) (w 0x2254ec1c71539 0x178a5eecafd0416 0x10043b14bdf85ca 0x2340044be18d9a)) (q (w 0x178c17082fa97c7 0x18041ec8afa97cb 0x40407e4be78c06 0x2f74307885301fb) (w 0x27062f289c08c1f 0x16062c083dd10dd 0x2fa620d841703cd 0xc925f5c1350011))) (q (q (w 0xcf40fa889d0ca6 0x227615383728ca7 0xc8a5f6c0ff05f5 0x81c27c4bef8bda) (w 0xb244f08bf1973a 0x15342e18a0c97e7 0x2fd626888f4941b 0x27825fbc5230a39)) (q (w 0x1e525fcca170446 0x7da2d6c7930b5a 0xa3c50a4bfb857a 0x2a8e0ff8aa297fb) (w 0xfca5ffc29506e5 0x11042d04c01804a 0x185e07686169807 0x30160fb8bfb0ca5))))))) (q (q (q (q (q (q (w 0xde419f833d1389 0xd245fd49c586ea 0xc82603c329064e 0x2fea604c345057a) (w 0x2fba605c29f054a 0x8c17f4bef8592 0x278401082fa981b 0x2fec17d4c0f8592)) (q (w 0x7da608c021040a 0x76415748439086 0x30562f486009827 0x305e0668b570011) (w 0x23aa60cc5c31829 0x2b22475c465073a 0x292c2e24c1b9662 0x292e5a385e91832))) (q (q (w 0x2f02504ca090aad 0xaf42e34b47803a 0x4e460445c78592 0x307610381f69783) (w 0x224f1c34713c5 0x96460c4c1f968e 0x10c60f4c199496 0x308e08282fa9843)) (q (w 0x2fea612c20d05f1 0x309e17d82ff040e 0x2476246891d0be9 0x29b2614c53714d9) (w 0x42c5664c2b8a66 0x29863048a60985b 0x30be12985630481 0x30c62f483470649)))) (q (q (q (w 0xbe2619c3cb0b11 0x101c1da4c35857e 0x13a411a843707fe 0x200418b8a77091e) (w 0x1924326865710d6 0xfc43b34235824a 0x8d4135806900de 0x1e4c3ba82b903f6)) (q (w 0x1e1c3a387350efe 0x38a0fdc7030da2 0x7ea11ac2e70232 0x30d20fdc7250332) (w 0xae600281f71442 0x2bf417f80fb03cd 0xc5e08f86fc81f7 0x1874203c17f0fb6))) (q (q (w 0x1c6458784e98e8e 0x3ec0fc8021032e 0xaac1408961168e 0xae40aa80090332) (w 0x179c5a6828103f6 0x28c4295857f094e 0x14d41c183c709aa 0xaac15084530bc6)) (q (w 0x18042798725113a 0x30541b983750c0e 0x42c0f340fb90b6 0x8d20fdc8e3022e) (w 0x1c0fb81fb05aa 0x13cc26a80fb0006 0x114c2f185350a56 0xdd460a8b4d0c0e))))) (q (q (q (q (w 0x22741b982ab0542 0x15ec2f140fb90b6 0xc8a07dc37301f6 0x14ac4f441fb8bd2) (w 0x22744ff80fa846b 0x296a07dc3730542 0x3ee1b980fb0aee 0x3ea15cc52313cd)) (q (w 0x47c38142d59012 0x101c31986570626 0x15ee2d985e28a6b 0x1e4c30ec5d10f0d) (w 0x178c2fd8933113b 0xb5429b857b01f6 0xb56095831681f7 0x30520fdc34303f5))) (q (q (w 0x174c39a43178686 0x6dc0d986ba8bf7 0x174c39c49338e06 0x172c3c9479f8f3e) (w 0x1bca3cfc79f13cf 0x1b324f4c1250256 0x1f6a4ffc1a3034e 0x9a2518c2690fb2)) (q (w 0xd441ba4847908e 0x28c60358a3094b7 0x1e4c60ac5cb0f29 0x179461cc0fb186f) (w 0x30f62ad851a9877 0x12825bdc41b16f5 0x30fe220892711d6 0x31065b380770f79)))) (q (q (q (w 0xdaa621c2c31381 0x6941b44c458512 0x8742944c478606 0x1dc3b1421d8a02) (w 0x312603b88908a53 0x2232625c67f1355 0x1d62626c28700d6 0x1d5a360c7270d82)) (q (w 0x24ea393c7970fca 0x8a415647e589a2 0x2fba627c0bb016e 0x1692628c33f0476) (w 0x23041204c538592 0x315e14f837698ab 0x97e12f82590175 0x3166095806b02fd))) (q (q (w 0x7da19bc3370671 0xdea148c291052e 0x2e3a19cc4b50966 0x88434a44b38b16) (w 0x9a400681fc8443 0x2e6429f400d84ce 0x18ec00644b58a36 0x3a40be400d8c26)) (q (w 0x20604088a88c27 0x1a56165896b0b51 0x22a6276811d0f75 0x9ea4b5c4ad09d9) (w 0x4bc4844b99811a 0x273262dc0091213 0xfc22eec9c90bba 0x317603e89cd877a)))))) (q (q (q (q (q (w 0x178a094c1290c19 0x80c5b94c5f8a56 0x24ee0ed893a96e7 0x2472630c28d1621) (w 0x9f248ec6b510d6 0x157c3054c6380d2 0x25ae204896a98cb 0x12dc1898baf0cb1)) (q (w 0x2762633c335023e 0x216a4ecc12b095a 0x5c0174c6985ba 0x276a017c2e30236) (w 0x11ec212411b88f2 0x16cc301442589ee 0xbac18944798bca 0x2ba41f84c6b86d2))) (q (q (w 0x2da45924ae98736 0x31b6299857a96d3 0x161444f83d90705 0x2dee1558b7a913f) (w 0xdd2093c1270251 0x12b42fa4129934a 0x11fe268847e98df 0xa041354c7189ee)) (q (w 0x31d606a82ce98e7 0x227a63bc1e51535 0x1f64134489f88a6 0x161c2a789ee8fb3) (w 0x1084213454f8b0a 0x27be1608968884f 0x305a498c93104f5 0x83456682f9171a)))) (q (q (q (w 0x2d841708b62982f 0x15ec1d48a1898f3 0x11e41d484d49433 0xea429d4c7b8af6) (w 0x270263fc9f918fb 0x3c0934c818582 0x320e03b87da824f 0x1092642c1ff171d)) (q (w 0xbc17b41e183c2 0x2017c2dd03e6 0x3b41e48037049a 0x57418a85f701d6) (w 0x18bc30f86b5128a 0xcd434886890c72 0x202462b4001823e 0x12b43bc403783ee))) (q (q (w 0x1ef4277424d8f46 0x10960a4800885ef 0xc94194825106c5 0x315e3fc83288c5f) (w 0x22643c2c90f25 0x24743194c89981e 0x32363d2817e9917 0x1c92591cb230e49)) (q (w 0x10243ce4c8f84fa 0x1fe63fc87249923 0x324e12e825516d9 0x1b424d5c86b1355) (w 0xffc36748d791ae 0x4844914c958eca 0x147e299851e9247 0x13bc25683ff0ec1))))) (q (q (q (q (w 0x29f436f4c9789d6 0xc1c3714a7d9196 0xc0c37643079196 0x317c22a85c69197) (w 0x326603b81808b8f 0x1e6264dc5b30f25 0x248a64ec6d5144a 0xff43b34923895e)) (q (w 0x328629185e2993f 0x1d924b2c28912c9 0x1e1a651c72d0baa 0x329e39a8ca58baa) (w 0x32a639885d50ef9 0x32ae4b2868d16cd 0x1e445b3868d12b1 0x25661448b1a8d1b))) (q (q (w 0x29361fe8a4d16cd 0x32b636c84ad0d95 0x10b2657c2891499 0xbcc1354cb187a6) (w 0x1dda659c65f0f6e 0x1f5265ac7050242 0x32e65b38cb79006 0x32ee36185d50d9d)) (q (w 0x32f63bc85cf0e5d 0x32fe3d185cf0e75 0x1cd4660c5cf0f29 0x331625384ec9987) (w 0x1b52556caad05fd 0xb245f64cc78b96 0x332e2e587a09993 0x2a4a666c06b0da1)))) (q (q (q (w 0xa1c3684a9387fe 0x27be4f781f6999f 0x2e3a40fc4a9103d 0x31643684cd1840e) (w 0xdac132831498b3 0x1c22132c6650cb2 0x278237ac6f50b9e 0x33560fb8cd3840e)) (q (w 0x22618cc3103ed 0x2fec6184cd78422 0x33665fd89689863 0x336e0018005029d) (w 0x1932212c14b0849 0x172c36b4baf975e 0x1c1a66fc6d519bb 0x8ac5364707896e))) (q (q (w 0xc002815699c3 0xbb41778c4882af 0x32ce659888c99c7 0x1daa672cce306da) (w 0x173c39a4ce78b96 0x33ae16482fa99d3 0x18c432b865f18d5 0xb045f64c6b8c66)) (q (w 0x6e40e086bc99db 0x335e66b84f899df 0x1e42678c2890f21 0x33d63b38cf387fa) (w 0x1bea67bc4c90c09 0x8943424cf98372 0x33ee25687748d0b 0x96c0b84cfd8f2e))))))))) (q (q (q (q (q (q (q (q (w 0x16dc62f4cff86be 0x340e2db85e29a03 0x1be22cac5950bc5 0x12bc37c4d058342) (w 0x34262a5897a9a0f 0x1cca685c25d0b05 0x5fa399c5d30ba2 0x3ec3ca4d0d823e)) (q (w 0x1d1c62c87189a1f 0x1dc0d0840698b3 0x1d043b087130dfa 0x12bc4058aa49a23) (w 0x34560d586d09a27 0x345e0d081ab0d79 0x34660fa835116a1 0x1b4268dc34306e9))) (q (q (w 0x344268ec7910516 0x15c43c84d1f954a 0x1d343ed871e9a43 0x88c07f82fe9a47) (w 0x7cc0fa82ae9a4b 0x34a60ef89e49a4f 0x2a9e68b8aa70d7d 0x34ae39f80770e19)) (q (w 0x1b22696c4b71881 0x344a697c7690516 0x6844a24d3187fa 0x34d668f86f69a67) (w 0x173c3a54d37880e 0x7e411747298e52 0x6760ce86fe845f 0x2edc68f867b0e19)))) (q (q (q (w 0x20046888d2309da 0x192432686571072 0x319c37d4bb7961e 0x2edc1354d1f8ede) (w 0x344c3654bb7961e 0x31643ba4d138d7a 0x1a44691c63918b3 0x34ee0d087029a73)) (q (w 0x24e269ec40d0b09 0x3a46994d3f934a 0xde41a989a09a83 0x1bbc0df87589343) (w 0x6b40d386e29a87 0x6b40df86dc9a8b 0x1b8464186dc9a8f 0x1e6a6a4c6e50dce))) (q (q (w 0x1baa6a5c7370b9e 0x2e3a36fc6df0baa 0x1bae10385330af6 0x35363bc89230e11) (w 0x353e0d381a10db5 0x353c36e81b30de5 0xdcc15581e69a9f 0x1dc6984d5186ea)) (q (w 0x1d942e8876a9a63 0x9ac29386109aa7 0x18462e6828b0ae2 0x1b42292c525149d) (w 0x34ac69a4d5580de 0x12dc3844d358e1a 0x1bec25b876e9aaf 0x13ac2568bb49ab3))))) (q (q (q (q (w 0x12dc3824d5b89de 0x43b74d5d8f3a 0x1a4431c8c830df6 0x1bcc06c81f68003) (w 0x34d44f480010e3e 0x1a242448b2d1a92 0x1e8a596c6910c72 0x339c3b64d499aae)) (q (w 0x355e281878699cf 0xde26afcbe90b09 0x358e1528d6183b2 0x88c11589e114d9) (w 0x6f436e4d6583e6 0x69c35d4d678356 0x29426b3cd670d7e 0x35a60e38375153a))) (q (q (w 0x9aa6b5c9c305f5 0x6cc3824d6d8516 0x21ec5c74d6f8dde 0x1db42e687649ae3) (w 0xbec31986128ecb 0x39206cc11f01b2 0x5be0b7817508b6 0x116e2568921126d)) (q (w 0x7da309c1d90251 0xdda6b9c91512da 0x2f5a6bac35303b2 0x7644f24d778ac2) (w 0x35ee0d387189af3 0x7dc6bec1d91225 0x1cfc22d87609aff 0x2c3c46b82f688b7)))) (q (q (q (w 0x23366b188cc9b03 0x79a517c357145d 0xdcc14f825919ee 0x6c4854cf786ea) (w 0x132450486049b07 0x2d441528b8503ce 0x28260f8837506e6 0x28cc1c185e10545)) (q (w 0xe041e042a388e6 0x79c15185c9120a 0xa84489837306a6 0xb04601844103ee) (w 0x1abc27c84e512d2 0x9446f45c98bd6 0x16a26c2c2ff08ca 0x16526c3c2f90a26))) (q (q (w 0x145c23245958a0a 0x14726c5c2ff1b13 0x24942524d8d88c2 0x76422984e29b1f) (w 0xeec1e084e51b02 0x7dc55e89131b1e 0x362c0748d870582 0x2f5c2b38441133a)) (q (w 0x2c526c8c5eb04c6 0x364e0c0817d00ee 0x4440d385c91b21 0x110425045c984c6) (w 0xdcc1b0815f02d6 0x7cc2f582a706f2 0x358c58a4d9183e2 0x6040be8077161e)))))) (q (q (q (q (q (w 0x129c27586910c72 0x363c55e804b0942 0x26746c58d8701d2 0x17ac1318bd70ace) (w 0x69c2e48d910882 0xc414f80b88b93 0x79c390803d0086 0x12740b0814d1756)) (q (w 0x23c422085eb11c2 0x244c16584731466 0x23bc2f58ac503ee 0x2c562f589be91df) (w 0x13e458a88ef12ed 0x139422085eb16ee 0xdcc15281e691df 0x7c40f9836106ea))) (q (q (w 0x5840b283749757 0x11042f588e1093a 0x25dc2398bab11e2 0x11045bb84f9162a) (w 0x13942e488ef0bd6 0x11cc29d45c98222 0x24dc68848ef8bc6 0x23c634886391a6a)) (q (w 0xd4c1b9825702ed 0x2e412d8372962b 0x2c540f34d91853e 0x244c6c884d9162b) (w 0x121c3da837d03ee 0x4345a382ff002e 0x23c4275401782ae 0x2502478c4e5114a)))) (q (q (q (w 0x4740ec8b0f11ae 0xf120bcc17702f2 0xbfc1ef82150006 0x117c4f8857509ba) (w 0x178c1a9825b04ba 0x25a41508b8506e6 0x15d630586af1ae6 0x365622f850d05fd)) (q (w 0x159c5018b850bc6 0x79a2bac60b0aea 0x244c1b983530546 0x24546b985a10542) (w 0xa8e305811109ca 0x16542d085e11b19 0x159c6c58d8705ea 0x182c27285750546))) (q (q (w 0x1bdc4d587408547 0x34dc29a86330e9a 0x35ce1d7892c9357 0x1dc695804f0ec2) (w 0x22940a889ab00d2 0xcac1a9825b04a2 0x3a40fb82a106e6 0x5c10a800905fe)) (q (w 0x25a415b82c101ca 0x111421a84e504c6 0x325c3bd4151887a 0x96e2758d5b195a) (w 0x26ae27288a51241 0x34d4688812b12ad 0x69c27288a51356 0xdcc6098374992f))))) (q (q (q (q (w 0x2e742d181f505ca 0x304e2ad82f90a26 0x13640b083cd009d 0xdcc0bc809d049e) (w 0x244c1a9805b03b2 0x39400b800903ee 0x4442728c130582 0x10d464b843d088a)) (q (w 0x172413181a70546 0x159a609c60b0ab6 0x182c0888c1302a2 0x98c2e481a70546) (w 0x244c0ec8d8082a3 0x3a416081f711e2 0x17240d38d8b1b0e 0x244e305855b02a2))) (q (q (w 0x54448984f91691 0x5462e482630546 0xa8e58787bd04b5 0xdc222dc45b0edd) (w 0x116c6248281134a 0x3a40fc82a303b2 0x11923dec2fb05f2 0x167450149138a2a)) (q (w 0x178c28485a69827 0x22441a98a66992f 0x98c4d48b0f03ce 0x356e2f0851894cf) (w 0xbe464b858f08c2 0x325e609860905f6 0x365e17a84610a41 0xbfc6ccc50f08c9)))) (q (q (q (w 0x166c2c885e31b2e 0x304e3048c13192e 0xbec3de80e911e1 0x26ac0c047bd834e) (w 0x116c29f8d7900ee 0x69c07482f50546 0xa84685837291e3 0x16c0bc4c978c12)) (q (w 0x1ac000417986a6 0x13ac69b8d351a22 0x325c0bc88a51356 0x121c22b845303ee) (w 0x1194004838b0a1e 0x16744ce88f105fe 0x1ef416082cb0b36 0x172408884e51826))) (q (q (w 0x60a88609034e 0x26aa0bcc4630a41 0xa7c03b81811aea 0x69c151845b03ee) (w 0x1ef60748d848717 0x25a4160859d0716 0x40a885c904c6 0x2eac6b182a28003)) (q (w 0xe2e48a85a882a3 0x2eaa478cb850bc5 0x542685c2a51ac2 0x30ca0a8c4e501d2) (w 0x34ba1dfc3bf079e 0xebc1df88d707ca 0x9ac1368231009e 0x1a4434388350ce2))))))) (q (q (q (q (q (q (w 0x57c587809d04b6 0xde41b98d0b02d2 0x2427282631756 0x7e411382050446) (w 0x54417d82ff0596 0x17240d381110002 0x32b467d8c908003 0x60204ec4ef09d6)) (q (w 0x2743488639199a 0x1d34095877a82a3 0x1ad40be85f5077f 0x13ac34886890c72) (w 0x35f41b988a50656 0x7dc2d58151053e 0x2ddc4b488ef0582 0x3a4272826315fe))) (q (q (w 0xd4c12e8d5e9867 0x23bc150837306f2 0x25a416081f70b22 0x98c61986091826) (w 0x32460d381509867 0x5f444d85cd1a99 0x33ee6be8ccd9356 0x25a41608c9103ee)) (q (w 0x69c1318aff16ee 0xb9a697c0010b92 0x286c2c788d301c2 0x3861a783730afe) (w 0x22bc69ac9a506e5 0x35cc36240e181c2 0x1a403583f50d96 0x139445289ab0302)))) (q (q (q (w 0x229c3da4d61834e 0xe344a88d6101c2 0x1394131896905f2 0x182400085c90222) (w 0x14f464b40e19a5e 0x7dc56b8c91147e 0x38416082f50b36 0x17240008c331a5e)) (q (w 0x3860748111034e 0x1e5a648c3cf0b09 0xfdc3a3877513b2 0x26ac0c0806907e6) (w 0x98c4b4838d0c26 0x33ea4d5c0e9034e 0xbd42cd81f715ae 0x182407089ab0582))) (q (q (w 0x69c0888c331a5e 0x38607485c90002 0x137c3df85cd0f35 0x16744a649ab89de) (w 0x23bc00b4c3396ee 0x16745c280e515fe 0x30cc10a88f915a6 0xbec16582c105fe)) (q (w 0x444272826301c2 0x5da00bc0010b92 0x69c66640e1823a 0x28ec2cc87c2999b) (w 0x15845bb894d071a 0x69c69c809c8f87 0x17343c34a3b8b92 0x2a42697c79519f7))))) (q (q (q (q (w 0x10563048415081e 0x544153855d15b5 0x276436c4a9181d2 0x60403586cb0d8a) (w 0xfdc27786910c72 0x13aa69cc55d0cd2 0x604318868719fa 0x14bc69c804f00d2)) (q (w 0xdcc456816902be 0x157457f8a3f06f2 0x13946858bab054e 0x5a613181f1047e) (w 0x1ac365812b0d89 0x18e469cc18102fa 0x240b4809d0d22 0x3a408681051522))) (q (q (w 0x342c00085c9034e 0x2762728111002e 0x28ec0b4c55d1159 0x27417f82270446) (w 0x408884e51a16 0xbe2000c01703e2 0x264200bc1f317e2 0xcfc62883250196)) (q (w 0xb242f6865303ee 0x172628984f8813b 0x24a204ec09d19d5 0x81c17d84f908be) (w 0x4164809d05f2 0xd3c1b9400184c6 0x7d44d482af03ce 0x356406c86fa813b)))) (q (q (q (w 0xa04624873f0ede 0x274172861306e6 0x1abc2868a6d0bc6 0x25a4272860b16ee) (w 0x36617c81f904c6 0x7da4c8c46114c1 0x28ee131809d14ce 0x1d9c3c88d2d0e05)) (q (w 0x28ec533c6130f2e 0x98c4b484e51322 0xbe406c84fb03f2 0x117c5584a9181d2) (w 0x308c1c680210012 0x36430485f11522 0x44413182f912d2 0x3660748001034e))) (q (q (w 0x2a4649383bb1249 0x1a4459686391a21 0x27c454888a509d6 0x27405181d90012) (w 0x148462f8ad70c12 0xdd40fa84e504c6 0x1d9c5cf84ee965b 0x2c3c0c086310d0e)) (q (w 0x15fc2bb8877173f 0x118459688ef0556 0x178c27d810d08be 0xb4c16e82e106e6) (w 0x98c06c80cd05ea 0x3a400081a70222 0x2294490818081b3 0xa8c22d8d7900ee)))))) (q (q (q (q (q (w 0x1e2a151c1a709ca 0x79a22dc5cb0b9a 0xa041b98379134a 0x1e823c5cb0f1122) (w 0x172c27587078e0e 0x364c31886870f2a 0x444272878b1af2 0x1e2e00080e9034e)) (q (w 0xdcc1bc89a51abd 0x286c43b857f0af2 0x13ec0888263071a 0x15e62ad80210002) (w 0x9742ac83b707d9 0x2dec2c283730a1e 0x1e2c2bc841b0556 0x4357855b0be2))) (q (q (w 0x28ea2bcc1f901b2 0x1e2e0d3811109ca 0x172c6ac83fd0f31 0x1a1c3ca84eb09de) (w 0x1e2a3d0cd930c62 0x7e407481a714ce 0x26961c68a488f17 0x15e43c58a3b8ac2)) (q (w 0x36413182f912d2 0x2b5a2bcc00109f6 0x1ac66f478b89f6 0x116c3ca4a498302) (w 0x1efc2e686d688b7 0x18c434384ef1356 0x13bc1fe8d5c8f7f 0x69c5cf4a679ab2)))) (q (q (q (w 0x4ec24f4b2d81d2 0x118c004866916f7 0x129c1fb8877070e 0x157406684eb09de) (w 0x1a4431c8a48973f 0x1e2c2f8810d173e 0x35441558b2d15fe 0x69c08884e504c6)) (q (w 0xbd443d837301d2 0x292600080cd05a6 0x24923d0c1a70f41 0xfbc027860908c6) (w 0x2b5c66683bd07e2 0x76408680090f42 0x27405780b30152 0xdd427d823f1492))) (q (q (w 0xb4c43d81f506e6 0x3642bc80cd05ea 0x444272826301d2 0x1192057c001034e) (w 0x29b4169850f01aa 0xbfc17d8c79013a 0x8fe5f28a6c81b3 0x15e63b583ff0da9)) (q (w 0x13bc2bc85d11929 0x2c3c135864d1002 0xaac2bf857712a2 0xb4c16e83730502) (w 0x14ac5108005004a 0xf7a2bcc1f904c6 0x15541b983750166 0x2402c81f505ba))))) (q (q (q (q (w 0x126424989f105a6 0x17c417d846501aa 0x844286850f0c16 0x8fc2bc8c7901b2) (w 0x139413182fb05fe 0x9ac1408d3481b3 0x1a4441a86391a6e 0x124e0d38b0f04b6)) (q (w 0x26ec004805d0705 0x1ed42c044998422 0x10ec3048499165e 0x5dc53a849f0946) (w 0x5fc275811d094e 0x9ac32688391002 0xb7c1b98d510502 0x13940fa82dd057e))) (q (q (w 0x13ec17f81f905f6 0x325c0fb4499961e 0x85442684650a1e 0x14003844301a2) (w 0x98c249849905a6 0xbec08881a701b2 0x405782ff03f2 0x20842bf8a1a8927)) (q (w 0x12661088009077a 0x126410a86251505 0x98c16e82bf06e6 0x85224cc55d09f6) (w 0xb4c0028443129a 0x98c57f85f10932 0x160a2bcc2fb05fe 0x8542328d8b0a1e)))) (q (q (q (w 0xd8400280d504ba 0x35e41b982dd05a6 0xbfc2bc84930556 0x4057826305f6) (w 0x1e8c63387088927 0x10ac6c845798e96 0x1fac243838103ee 0x35405084650032)) (q (w 0x6617d82d3000e 0x3562050c5cb0f31 0x10ae27584ef07fa 0x9ac03b8d1f1a55) (w 0x200453384ea8b07 0x76414085830c9a 0xadc16e837506e6 0x1394131809d05f6))) (q (q (w 0x1e543088cc68b07 0x7e413687910072 0x18e4451817f05fe 0x3b4348868b106a) (w 0x235c6c084ef01d6 0x36424982e9161e 0x4440d38001015e 0x8442c1801881db)) (q (w 0x98c27282ff03f2 0x405780d90926 0x28ec0768111034e 0x2bc06c849309f6) (w 0x3b608881a70002 0x69c05780d908b5 0x2be07680010222 0xbfc3128c0111c5)))))))) (q (q (q (q (q (q (q (w 0x3b60f98cd081b3 0x18242ac83cf0945 0x13bc1fb85870b12 0x60415186310d0e) (w 0x26b46c242a3834e 0xa8c07488e30927 0x3b40f88263161e 0xde40b5815f1a16)) (q (w 0x4445d582a706e6 0x2e3c113820509ca 0x5a400080af03e6 0x7c40f98b8f044e) (w 0x57e05782a70002 0x3b40af8b6308b5 0x2bc00081f3171e 0x171c4c882fa815f))) (q (q (w 0x1abc00084fb186e 0x2bbc66c415f815e 0x2bc131815f02d3 0x1dc1fe82f682bf) (w 0xbde15e86528547 0x160e5fd8c0b1429 0x182c17b850d14d9 0x1bec09087608b8f)) (q (w 0x18e40c0817d00ee 0x17bc45284eb0d22 0x160c17c86130b8e 0x139413180e91b02) (w 0xb1c56385c68c23 0x8fc17d82ff0a1e 0xf4c1eb80e08b8f 0x10cc1a0893f01ca)))) (q (q (q (w 0x25440f383f7114e 0x38627289a9013a 0x1a41f9840f13e1 0x13ac34886390302) (w 0x4140708613114a 0x2ddc2f7838d15ae 0x3a430883890ac2 0x139413184fb0b8e)) (q (w 0x171e2c1884281c3 0x30da308cc7306e5 0x69c00080af01c2 0x1e6a070c15f0222) (w 0x31f453640a18142 0x194e4b482bd0c27 0x57c070826308b6 0x1aba070c0af0002))) (q (q (w 0xdcc0f98207172e 0x7cc614415f854e 0x1e860af845b0ed7 0x1fae67383fd0141) (w 0x1a4467386391931 0xdcc1a080a10856 0x13ec56b8d81054a 0x81c6158c2701d2)) (q (w 0x1e22215c1f103e6 0x1e663cc89258ba2 0x2272524c2630acd 0x2bc07087a10856) (w 0x2cd2000c1a70002 0x2d72057c68707fe 0x153415085890746 0x32042f281f706aa))))) (q (q (q (q (w 0x156c07d8b2f122a 0x3ec69740e195be 0x336a215cadf0ab6 0x1aba24ac161092a) (w 0x10ac61c454d9876 0x117c2d0442b8002 0x143428282ff0f43 0x299e2f285b30af6)) (q (w 0x363c250804b1579 0x43407484411b0e 0x1d8449186fa94eb 0x29d4596c7d707fa) (w 0x1a1c27584ef094e 0x36045178d930c62 0x2b7c2f28b7701d2 0xdf45c48afa94eb))) (q (q (w 0x362c2dc8b85090e 0xbfc16082070a26 0x13945338a7505f6 0x1d8253ac5e515be) (w 0x5f403b8d2b0256 0x16e42434afb8302 0x2cbe232839d0a22 0x10ac0d3811114e9)) (q (w 0x159c56f4a758002 0x33da5cbc26316bb 0x241455b4b9f86aa 0x16cc5cf81f71412) (w 0x17942208ac51806 0x29965328b509413 0x1e823dfc7bf1a71 0x1dca3d0c5e50b66)))) (q (q (q (w 0x35342e687011246 0x28243d087bf145e 0x2e5c27c8c81021a 0x69c08880e909ca) (w 0x1efe53a80010856 0x1e6c3bc8d310e11 0x10ac5244a098eda 0x2ade53a800115be)) (q (w 0x2e5e232839d090d 0x300c22085b90b66 0x2d825cfc4f90bca 0xf0c4764bab8b66) (w 0xc24387b506fa 0xe0c1c383ee8787 0x1f405c80590082 0xd5c0f34415882a))) (q (q (w 0x88c1bc841506e6 0xf0c0048215044a 0x13e45cf85b91756 0xbec17f82cb156e) (w 0x10ac08884e504c6 0x1efc53a800115be 0x10565c48ae0844b 0x25a43dac22306e5)) (q (w 0x2a440a647bf85f2 0x11cc22f89f11556 0x1fac08280e90bce 0x1a1c27584ef165a) (w 0x36045178d930c62 0x10ac00081a701d2 0x28bc071414d844a 0x2761a8809d05ce)))))) (q (q (q (q (q (w 0x38e1c685610f91 0x22441408b8906e5 0x11a404e80e300d2 0x2b5c0fc82f51ab6) (w 0x3a4272838d020a 0x3b427d82630ac2 0x53427d8561134a 0x10ac00081a70222)) (q (w 0x11a4224409d844a 0xa7c0f3414d81aa 0x31c1b9837500c6 0xb4c0fb85f901a2) (w 0x27c428789f90bc6 0x218c305814d08ca 0x18e17f82fb01da 0x18c6c5850d11e1))) (q (q (w 0x894000811109ca 0x53604e82ff05f6 0xd442ab844f0c0d 0xb4c5a2844903ea) (w 0x2e42173c0d5170a 0x26a2227c1f506a2 0x7dc00c80d1162a 0x115c229844f05a6)) (q (w 0x3b45cb838108aa 0x6617f821105f6 0xb9c16985e71a31 0x53400c80d5170a) (w 0x444272826305f6 0x10ac000809d044a 0x13ec03189a48033 0x139404e80190ac2)))) (q (q (q (w 0x10ac00082250222 0x2e5a00cc225113a 0x242c10880090d4a 0x1a4431c817d01d2) (w 0x263c5a684a709d6 0x13941318c2f0fde 0xc94024811d15be 0xd0c5f785e90592)) (q (w 0x69c08882630ace 0x1254004406395be 0x26b404ec98f06ee 0x9044948253049e) (w 0x124031856109f2 0x2b7c1648bef064a 0xd0c2f4842b04c6 0x171a031c0010032))) (q (q (w 0xbdc0748d81054a 0xb1c224414d84c6 0x309c17d8d8b19ee 0xdcc53285bd029a) (w 0x295c1a185e909ca 0x89660c8b6a829b 0x17a417b8343029a 0x5844c7414d84c6)) (q (w 0x79c1278259180e 0x159c52b42e797f6 0x2fea0a6c14d04c6 0x2dac17d82ff0446) (w 0x69c088814c889f 0x18c00080190856 0x25a42e382e6829b 0xd0c1ba83730bd2))))) (q (q (q (q (w 0x28942e886ce85cf 0x263c2a08799193a 0xa940f3847309aa 0xbdc5bb84e505ce) (w 0xdcc14083750bd2 0xd0c17b82250686 0x10ac03182630bd2 0x53400c8111034e)) (q (w 0x22b2000c7190002 0x660f882a70a5e 0x20845b883cf0d6d 0x5a2031c38d0aba) (w 0x34c04e41118ed6 0x24a4192824f04a6 0x17a41648c5117de 0x4376409d8686))) (q (q (w 0x8963dd84de829b 0x1c0c368811f00d6 0x77c173c7910e8e 0x2942215c93906ea) (w 0x18e46a044959626 0x13ac15b869105f6 0x125438184b718ce 0x10ac286c7470f2e)) (q (w 0x7dc1a78d4e8857 0x30cc0fc8bb68aaf 0x3a45f682ff056e 0x13ac34886391a72) (w 0x24e427285eb114a 0xdcc140837503be 0x16f435782e68b7b 0xb9e49c837503be)))) (q (q (q (w 0x3602286c14d0a1a 0xa9c15281511aee 0xb9c1b081d506f2 0x81c17f80e90dda) (w 0x428681f303e2 0x1aec685855682a3 0xdd41bc825509ca 0x12541ba42e78332)) (q (w 0xa9436844958332 0xde41738703092a 0x5440cc81a10356 0xa2c42441518002) (w 0xaba0d5c06b09be 0xd841b842e784b2 0x1bdc090874086e3 0xb9408b83748243))) (q (q (w 0x14ac62f8a6d047e 0x1b445ea8702892b 0x1e5c3a387930f2a 0x1bb469484951a7e) (w 0x12560a880ed0002 0x424a842b0dd9 0x34fc69d815101da 0x40a880ed0dda)) (q (w 0x1e6c0d586d68003 0x2840d586d482a3 0x15c20a8c1510b96 0x19d435083e713ba) (w 0xff4135864d0f6e 0x2844d28ce700ee 0x349c17283728357 0x9ac28183e68857))))))) (q (q (q (q (q (q (w 0x1aa435088350ce2 0x140e5b18b8e892b 0x119417f838f0429 0xdc2286c0ff1b0a) (w 0xdc60f981f1054a 0x155e4b48bbd171d 0x34fc0ea8d2506f1 0x16f613189ee83ab)) (q (w 0x1c020eac1d50299 0x171e3a2878f18ce 0x15e2303c4770299 0xadc2e386070b9a) (w 0x754553826312d2 0x34941b945798002 0x15e40f981f106c2 0x16f22bcc1d5029a))) (q (q (w 0x77c1ba837904aa 0x5342bc81df06e2 0x155a2dec00103aa 0x77c1b889690cd6) (w 0x5342de81d50af2 0xbfa000c00104c6 0x75607f8ced183a 0x532000c0010e31)) (q (w 0xdc600083571272 0x15e60a684770f29 0x10f45c284410829 0x33b417f8d8b040e) (w 0x2b7c27280ff17da 0x5341b887870bca 0x16f62bc85cd0002 0x345a2e3c28b149d)))) (q (q (q (w 0x2822303c199138e 0x13ec4318477134a 0x2e145f3466b9a1e 0x3fc5f68d8b1012) (w 0x343c076866b0c12 0x41b8814d0b7a 0x3b423b845a81db 0x16f44f3814d0b7a)) (q (w 0x1c641b880010c0e 0x3b662881f68003 0xdc61648017142d 0xcf419f8d6503ed) (w 0x2e722dec37506f2 0x27844a382f70a26 0x542303c5ed0592 0xbfc0f881f90b06))) (q (q (w 0x181c07f8bed184e 0x53435782630bb2 0x6aa0a8c0010af2 0x2bbc50a81f90502) (w 0x13ec07f8c2705fe 0x15e42ec814d0c0e 0x544304800104c6 0x3b6076800882a3)) (q (w 0x6ae103822b0a35 0x176413185ed06e1 0x116c00081510af2 0x5462bc85d902a2) (w 0x30121b8c7ed04d1 0x34540a8451b95de 0x40a88199138a 0x144c4e0884282a3))))) (q (q (q (q (w 0x2b7c16489e117f2 0x22a2289cb6b0bd2 0x93c4c789d5094e 0xabc17388d7161e) (w 0x17a413186af16ee 0xd0c1ba819916d6 0x146a2bcc00102a2 0x2c84286451b8bd2)) (q (w 0xb9c127898f13aa 0x144c2bc851b055e 0x5440a68b6b04c6 0x45c22742af8002) (w 0x5340f8834306ea 0x5360a88001055e 0x53414f82a51809 0x42f4826316d6))) (q (q (w 0x35aa000c71902a2 0x16746cc414d8216 0x53417d82ff192e 0x156c00c86af0216) (w 0x26841ba41518002 0x14360e38a9d055f 0x42c6c284410ae9 0x54413184e515fe)) (q (w 0x11a452045138002 0x16742c2810b1b0a 0xdcc12e85130c12 0x2c1416081f70542) (w 0x40a882630a1a 0x2d1c0aa8af68a27 0xbfc22082150006 0x146e4c4810b1b0a)))) (q (q (q (w 0x28fc29e8c970299 0x98c289851b15fe 0x53600081510a1a 0xb040a681f1119d) (w 0x98c0a8850d160a 0x118411f414d8002 0x54627d852b14c2 0x8fe42e882507e1)) (q (w 0x14366a485cb0e0d 0xb4c41a82dd0c21 0x26c27580070d22 0xb4a289c06904c6) (w 0x57c4a684990886 0x126428685128933 0xbfc0fc882b032e 0x24cc4f6810b05f6))) (q (q (w 0x40af85f11ad2 0x57e0a686af02a2 0x2a741bc82a70aad 0x41c11f4499838e) (w 0x189424d423f81b2 0x17c411f810b1b0a 0x178c2bb857f0c16 0xb741b982e11256)) (q (w 0x126458288d10aae 0x53422d800104c6 0x42c17f414d82be 0x71c4d4820702bf) (w 0x6aa11fc2630002 0x8fa24cc6090b36 0xae4537423f829a 0x1c0c19a828b0ae2)))))) (q (q (q (q (q (w 0x1d1c3cb87910da2 0x13bc34588a30573 0x24cc5bb849b91ae 0xae2289c14d047e) (w 0xae63c886d10812 0x14f635e84090e09 0xae634588a30571 0x17d2289cc130a25)) (q (w 0x171c25b83350bb6 0x1e4436887030f2a 0x13bc34486b50e8e 0x1f0a2bac79711ae) (w 0x45bb85eb0216 0x24cc0a685130aea 0x4bc41e423f847e 0x26a4111815e8a27))) (q (q (w 0x53400081c706f2 0x2c0c10a415f84c6 0xbfc5b08b8511f2 0x24cc0a6849b0216) (w 0x98c0af8b050582 0x8fc6978001047e 0x29b421585e2847f 0x1af42e387048937)) (q (w 0x12dc15c84ea8aeb 0x1b642e3879c8573 0x126c29185750572 0x5340af893304c6) (w 0x16b42fa414d847e 0x1a2435a8703066a 0x24cc3a3850d09d6 0xae466587a28573)))) (q (q (q (w 0x53611f815f029a 0x6440ca812f183d 0x8fe5e2810b02bf 0x57e4c48b7f02bd) (w 0x2b6215cc10b05f5 0x84457e449b80f2 0xf5412f450d8012 0x28e212fc5550aa6)) (q (w 0x41c4d1455380f2 0x15de5e28c5b0aeb 0x15e6000814d039e 0xa7c1b0810b1775) (w 0x15e40e7837506f2 0x6520a6c001029a 0x6522bcc9790216 0x2f1407b81911842))) (q (q (w 0x2f3c60f4583839a 0xde4017881a8b3b 0x3dc0e6858306ea 0x160e0218bd2805f) (w 0xbc07a8191032a 0x40a681cd01ee 0x1dcc2e68778805f 0x16b6045863e829b)) (q (w 0x176e2f58145187d 0x10c04d8a470011 0x2ec1d380308c0f 0xd4c43a40b5816a) (w 0x6443038194874f 0x42c67546078216 0x4440a886ae8c23 0x54604581968223))))) (q (q (q (q (w 0x40858aef184d 0xf3424b466b805e 0x19d62f68c52892f 0x1a9a350c2630d81) (w 0x158c3f946a78bda 0x1b062f68a108d6f 0x305a36ac1c51211 0x3ec3b547078ac6)) (q (w 0x1e662f489d28ed7 0x31323ddc1f51419 0x15746af47eb8352 0x1fce0f98bf28fdb) (w 0x30fa404c5e91831 0x156c11a481b8bd6 0x1bae0f986ea846b 0x1fca0d0c1a11245))) (q (q (w 0xdfc21847f38bda 0x444335845a8863 0x98c000802f0c22 0x6441ca81948223) (w 0x93c488439595aa 0x171c368466b942a 0x1d9c6aa83e4907b 0xb1c41243e5875e)) (q (w 0x182c17d8b470ace 0x210e1f38766904b 0x15c42918519070a 0x2854422837290bb) (w 0x7dc1038824908b 0x1da2412c2ff121e 0x88c1f3821510ba 0x2b1c1b983850502)))) (q (q (q (w 0x228c4128609063a 0xaf4343868b0ce2 0x235c022806909f6 0xb1c5a380090116) (w 0x1f8c08582ff05f6 0x2cac12d4825839e 0x22c023882509d6 0x6643f18b470012)) (q (w 0x42c17d82c7039e 0x51c59d8b9a84b7 0xb1c12d8825830e 0x98c08582ff05f6) (w 0xe54088802f0002 0x33ac000810b005e 0xbe000802f0216 0x44636584af0d79))) (q (q (w 0x17142e1838115f1 0x2a3a12dcd2714ca 0xa2c2924395824a 0x1d243a2874b0d8a) (w 0x170e36a80088a4b 0x17161a88d2706e5 0x17a41a1825b06e5 0x8441e1856684b7)) (q (w 0x1fbc0a3813f0012 0x242c5f783250092 0x17a452b825b0592 0x7340e7810b0686) (w 0x3544a68b4284b7 0x1fbe169800701a2 0x286c135806f19cd 0x171c3488523106a)))))))))) (q (q (q (q (q (w 0x28466f828b09be 0x27b43f7830103f2 0x17140cc810b08b6 0xbc12d84fb039e) (w 0x28613184e50002 0x20044d5811109d5 0x65c08e83130cb2 0xbfc1e180090116)) (q (w 0xadc2cb8ae10656 0x2e5c220844505f6 0x13e429285670b72 0x73c0e381990216) (w 0x1394000825b039a 0x28456f85e504c6 0x81c20a4111805e 0x171417d82ff0b2e))) (q (q (w 0x10f422085e504c6 0x42c0888adf165e 0x40e681cf038e 0x28601780a109ca) (w 0x113c0f880e10f75 0x3612070c3430bd2 0x2baa088c2fb1706 0xd441b982fb0ae6)) (q (w 0x30ec3058aff0222 0x494381411181c2 0x1c242e6870084b7 0x10d43a38775072a) (w 0x4442dc8b970882 0x71c0cc84e509f2 0x42c05080e1039a 0x2842a6802f0002)))) (q (q (q (w 0x209433540a1805e 0xbec52b844f058e 0xdca070c10b05fe 0xfac111860b0bf2) (w 0x2d0c2328b610aae 0x34406a87ef0fc6 0x3841698005000e 0x171408582ff05f6)) (q (w 0x2eaa06ac1cf01f6 0xbfc06a8adf14ce 0xbc13180a101f6 0x1672050c0010216) (w 0x42c0c881950086 0x28600080a101ab 0x4460e980e18efe 0xc020e6c1d30efd))) (q (q (w 0x53c065809d0b92 0x904129898f097a 0xb245f783250092 0x2dba04ec5e50686) (w 0x16a4250849d0596 0x94e5e7850c829f 0x1af2180c1070cb5 0x252436e43958346)) (q (w 0xf0c0cd83948787 0xfae23d89da872b 0x2f5a20ac1f319c1 0x1c92227c5eb17b6) (w 0x158c29f447b8ac6 0x1c1c392450d841a 0x225412e88b08a4b 0x15ce0ff8bc28a9b))))) (w 0x23442a6459d83ee 0x171644083748a9b 0x2a9c366819d0e29 0x33b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,869295344000442415),(6,6125540256393235927987932551790632),(9,515043509127709532471063355532),(11,76171551124784803315335337),(12,9298244511517197738153),(15,109412078534791),(20,693269393656551586287864389642),(23,1135013221251162159),(27,9334921794992437723281),(40,134706416558269),(48,626473225306158197038409457805),(49,5030634338628059618454927270346920),(51,544755278406032920444406988938),(64,1040445877024596103),(78,42041764584034999813546497955484385436),(79,132505044336841),(80,106115153797167),(87,13023838208638473871374),(90,435805674616520401644369838214),(97,544757696257681158551681302668),(98,544757697290793403921059741836),(106,12282232991),(108,40213974655494664104585766853405753490),(112,123158255820847),(113,127007821783182),(118,601697196663397760725157036166),(121,10268893322),(122,87421443252359),(125,139104932995265),(126,100615985520787),(136,869295344202276911),(141,1121528813467697312),(144,8043618171433854951451),(145,703177750965524787600633831443),(147,14351832623166603354135),(148,106114147680413),(166,136354878668890),(167,41543304053427705141847441148231270556),(168,932332544376094859),(169,123709286916303),(171,981886983952621703),(175,8965941866526252703882),(180,72846267003352858871840936),(183,465519862336850895076083253388),(188,8781690634858644422807),(198,7121159369465101688971),(206,1008893188419747873),(208,436899193714614294),(213,8781690634856765464745),(229,1130531065322496166),(230,106113677910112),(234,1094501715326369945),(237,123708816728209),(240,123709823328401),(247,218256548134952),(253,1139516821147631786),(265,71939609680754869359984774),(267,69520872399639044158505094),(270,1621361843598065703),(272,36271648864101102483046444),(274,34155733216595806089519118),(278,70427603630808318149271692),(279,1044931881915711527),(282,75264524642109965081100456),(283,102815948431406),(287,100616052662429),(291,18438037404183536125165574),(294,9298276025712023183453),(297,1040432129975246986),(301,85768014356507),(303,9298240007363049431182),(306,1059696320886729280101571313679),(328,98967926202513),(337,34155733428273785071722518),(343,1085473625149276317),(344,1080969475564880016),(345,130305081319584),(348,12282380447),(354,9003105606938620502163),(362,981870484633411611),(364,114859759342597481028821024),(371,8855504605810728960144),(379,9224241334399477915822),(384,932345738918355079),(387,1116998270905163831),(395,1139544861982597307),(399,8781492448434473623694),(411,1842040971433844776),(412,1837537373954220104),(428,9335178535359059763357),(434,1008906378532102201),(440,14508844018487257410519054),(445,224306009833544),(452,1121523315976560841),(453,9224466544071418724530),(458,5829873772406635765791),(461,1071970524325290126),(464,9187564047074940551344),(466,70428415436174596618125454),(467,1085473624679514269),(470,1121529913046163637),(474,3099404326940615180298),(479,9298140900131283918875),(480,9224362949183415107788),(481,5829873772406635765784),(498,12323352894371313352751),(500,23879015370781403396653070),(501,1085491220019675289),(515,86446239585456102966550542),(520,34155991687194967395319822),(521,1135039611141693582),(522,1135044011536818345),(526,132506252378321),(529,9298244511517265076432),(530,120409073868934),(531,132505379938449),(533,9039985566143269421200),(535,1080987069898670224),(536,1008923428546789520),(551,9003105609688003526823),(552,1126033512673747122),(557,16644980966),(570,1671321),(572,1139547611231649980),(573,16040910894),(574,16711778457),(575,136904298963101),(578,869298642670035089),(585,1035941176275026067),(586,111527207249060129654824974),(587,14832722075),(588,75869061338869934805360809),(589,986376289995858059),(601,837770148085809267),(602,614090803816416128956676489358),(604,123709890977992),(605,8302021236950171861131),(608,139103053766856),(609,121510733349021),(613,139103322218696),(615,515043509754858294182025461899),(618,139103053611165),(622,1135030266232520860),(623,1585329197751205905),(628,4422025854440556377974452540137486),(641,623997044361407791257596911796),(646,74962256293718160435437736),(649,932333094467510411),(653,4929195048371969911148858706223260),(655,9187550532425552830630),(658,127005875372078),(660,8265069139324829949967),(662,1135039612752502985),(666,539789007449265799106931187726),(670,8855139796093801996316),(671,74962256325246109491724454),(678,41875712501565594118926996805231444124),(679,75264524673627467636146349),(681,914318695957930123),(683,73148498426729119549341864),(693,4169450606599229530144),(697,71937949280121356425724073),(698,824246703410520199),(699,824246703410618513),(700,824246703410528401),(701,139104933011688),(702,15906513073),(704,9298244511517264969869),(705,6752228994339652624518),(714,9187573054823951261875),(718,71937949280123555516113068),(726,1040445324047597707),(732,139104530219221),(734,9298280515572252205216),(737,716158662213771398),(738,8523265057399088996512),(739,4169432588349073522705),(747,1837534626316075062),(749,1094495116645810315),(750,37783396411922745173442592),(765,1491059),(771,69822218374790119299350662),(774,213856219643910),(775,932345739924988042),(776,133603213631647),(777,76171514204273412018700456),(778,220455571390504),(779,15089576277628300705802),(780,224853617901608),(781,3023169),(782,1884275),(783,3547451),(785,3219725),(786,599232499111764944048062873743),(787,3481873),(788,3547409),(789,3547417),(790,3416349),(791,623997344747949569275357003930),(792,3383583),(795,213310893555784),(796,3547423),(797,3186983),(798,3285357),(799,127007485771918),(800,102815008776326),(801,34457485285849774059577362),(802,9335174031210079281335),(803,1445681871819456550),(805,3481903),(807,27506161805062804009533446),(809,5111783787408652625982783657197736),(810,3383611),(811,3416379),(814,436892596644823057),(819,3547457),(820,623996742093050392255105949896),(821,1076466426364403866),(822,5050916748228279694518374927663136),(823,1445681871819423758),(824,3383631),(825,3481935),(826,1099011913835569335),(829,11585118278274758623261),(830,2842945),(831,2842911),(832,3514715),(834,126455515504777),(838,72539534142025365480661024),(839,986403780672577675),(842,1126033512673501331),(845,11806208973589243494429),(847,8892402621749313249456),(848,1080969473349263407),(849,1139531116342493384),(850,1126015917870137491),(851,1099011914909311159),(853,1126033512673812693),(854,24181431311140196295327758),(855,16779190503),(856,1040451374650351820),(858,3416445),(859,1044962122311065775),(860,29319845686895725909377038),(864,1121529911972421813),(874,87421711687819),(879,126456052252696),(885,9335174024610325127337),(890,136351656935452),(899,127005875372207),(912,1810641),(913,8264925050529462878257),(915,11807051219837286547504),(916,136351925583930),(921,15436529779),(941,136355683762240),(946,136354878570574),(949,1121529364297031849),(965,133056410804390),(966,16644882614),(972,9334894772295564476554),(975,16644980918),(976,1139547611231699095),(978,2629919),(979,1445673074652561430),(980,1558330689396105298),(981,1292568831210160160),(982,6420237140058287759494),(983,932357836364963985),(984,1292568830941724704),(985,8264979067335235330075),(986,106115489931431),(987,3383599),(988,1585320400517603359),(990,1035943376842055703),(991,8486371572000851640494),(992,8855148803293056737310),(993,74962367014717750467223702),(994,111610229284998),(995,14228791499),(996,1071973273439879310),(997,116562259992721),(998,954876934080757899),(999,111610833289350),(1000,1126003273486254123),(1001,100617059221639),(1002,11806425149669892284448),(1003,8855419025868775497821),(1004,1292559484488859662),(1005,10551947470165694996494),(1006,86441775180659589822799886),(1007,1008911880251637793),(1008,1094477525801844870),(1009,100615985512590),(1010,123709890470041),(1011,1130536013192077488),(1012,109962371203209),(1013,2398328957001978265617),(1014,596758433196655324194147631256),(1016,19647258443765338347929626),(1017,9298276039460415529129),(1018,9335178538109382574258),(1019,19647258394216945615552526),(1020,842267148361449518),(1021,75564800543959785588080774),(1022,209463475404832),(1023,87971601793177),(1024,3514721),(1025,2892097),(1026,1445708812874547232),(1027,2744623),(1028,626472622208523625060424384689),(1029,1292586425543950368),(1030,3121473),(1031,120407060603014),(1032,102814874558598),(1033,3383643),(1034,1562802403186180128),(1035,2580767),(1036,29319845686888028321480733),(1037,133605360877718),(1038,9298028310144358809756),(1039,240188478504319548031469191208),(1040,127007553347786),(1041,1139531116141191322),(1042,599219503048451557601918017682),(1043,1013430876330262681),(1044,120407194820759),(1045,120407194820742),(1046,1414228693312036890),(1047,7121280982050149761170),(1048,136353267761230),(1049,58034268782871860673167374),(1050,3547439),(1051,1071960626908471438),(1052,3514655),(1053,8781663602815117344928),(1054,5313171257167358320672),(1055,106114953126063),(1056,8781582520977380950175),(1057,1504315530608689166),(1058,106115422879912),(1059,1589797059895312398),(1060,1589797059895279630),(1061,3579082717203525926944),(1062,9224358440635716550794),(1063,788217356300238987),(1064,842269348257251467),(1065,932341340804694166),(1066,136352328237120),(1067,136354475720800),(1068,16778911919),(1069,132504104698031),(1071,1139547611231699122),(1072,842273747645841542),(1073,16980492507),(1074,19647258394225192422604814),(1075,120407261962387),(1076,1589814654229069838),(1077,3416411),(1078,1071983718867525774),(1079,9298244511517264969932),(1080,24181431293125797785845777),(1081,824257699600760999),(1083,589322330480304826479157575814),(1084,589327468599550683531280171168),(1085,103916131229862),(1086,8523413689381267292294),(1087,4422065477593258662771390460035211),(1089,9224362949183415115915),(1090,1044962120432017583),(1091,1040432130981970062),(1092,1134992872366907451),(1093,8486340029205837258813),(1094,19647110820264355939139598),(1095,932347939015483531),(1096,14508844000472858901004302),(1097,8117288055794293702795),(1099,1130538209128112274),(1100,8781519474430888452238),(1101,8486340030308973068315),(1102,1982694),(1103,1085498366912757936),(1104,72544330835976965502140558),(1105,3481969),(1106,1135030266030686301),(1107,1080987070167130256),(1109,71939129979843309844152458),(1110,9298244511517264707756),(1111,1085473625149415592),(1112,623996742093050392252958212264),(1113,716158662750707862),(1114,87421711761561),(1115,932332543839166602),(1116,37783211921949166198521888),(1117,720663362091008147),(1118,10671546506),(1119,9224214307853307166858),(1120,16040878255),(1121,8966135553747634798738),(1122,113810124955694),(1123,19647258394225192691040270),(1124,8781487944834846146698),(1125,83567246254135),(1126,623980117333627604528285425809),(1128,9298244486775166017692),(1129,132505379938511),(1130,932341341543014542),(1131,1080977169931051089),(1132,96217938935951),(1133,1126002723126460459),(1134,1013425378772484246),(1135,1035943376841785478),(1136,133605361270938),(1137,599232499111764944048062873734),(1138,127007486197902),(1139,76473782584190413452181704),(1140,14094229639),(1141,121510129402006),(1143,1121530463741853864),(1145,74962293218737005958660296),(1146,1843404),(1147,7084401006900703273116),(1148,115462613680263),(1149,1013430876397363357),(1150,100616455241779),(1151,121510196502728),(1152,9224218816399797379226),(1153,1135043461982617789),(1154,136355885326525),(1155,1099011915781652655),(1157,1094477526070509718),(1158,9224466514380846350490),(1159,9224241334398806737050),(1160,8818412964777196601498),(1161,1040456322586566806),(1162,16175194339),(1163,123709823721632),(1164,1139548160517701693),(1165,1013397337668722827),(1166,8458383848191200402402953375744026),(1167,14094508182),(1168,157786428899360),(1170,131956831314032),(1171,1126020317460406426),(1172,1094498968359362743),(1174,27808651491856696322809878),(1175,11806479192865420607517),(1176,71937727887666724293689483),(1178,4169401060405050687502),(1179,10551947470165694996502),(1181,123705595469969),(1182,1126034609567867050),(1183,3579028655864109285398),(1184,3579028655864109285390),(1185,1126034063569346611),(1186,10551803340134145040406),(1187,16309403835),(1189,1139547611231781084),(1190,127007687565462),(1191,12765709902292852490266),(1192,589322330480304826479761670288),(1193,1071971074416271499),(1194,190771777732640),(1195,3579082731498653351962),(1196,62266763971508573785415695),(1197,106114214789265),(1198,1035925232752582790),(1199,106115422724249),(1200,1071971074416656519),(1201,981886983818403975),(1202,111225344855148633803726895),(1203,623996742240588306150480822446),(1204,1035928531555958952),(1205,106390084321065885076029457),(1206,9224493566767821938869),(1207,8781690634858376126599),(1208,1080992019110232231),(1209,12765561280205473407007),(1210,74961665912330613857763511),(1211,76171551124784806201295058),(1212,87420973490319),(1213,1121528814205984976),(1214,87971601760395),(1215,10551893412126692425745),(1216,11806208971389683367961),(1217,34155069322960886986653713),(1218,34155069322960336895287313),(1219,100617260621971),(1220,133602944999571),(1221,9298280541963484373200),(1222,12282150963),(1223,1139540462862344379),(1224,9261387053816065310871),(1225,12282159242),(1226,115462009970826),(1227,127006948868234),(1228,100617260769449),(1229,133603951558803),(1230,127007687368839),(1231,8781442908837834277003),(1233,720663361621205127),(1235,11806479192865622130720),(1236,8855306445777454497936),(1238,14161469587),(1239,14094033031),(1240,3579082717203458818077),(1241,1071984270166999079),(1242,1085466478122434705),(1243,132503232192657),(1244,11806353092076122865689),(1245,132506655146185),(1246,1085498367919333552),(1247,137455262777557),(1249,1094475326778867880),(1252,4612208489316651335712),(1253,176478126571552),(1254,8781636581767242694795),(1255,1040432131183132807),(1256,7121168378859754864656),(1258,1139516821147566234),(1259,75566792792319196128297106),(1260,309514329630138465305336471574),(1261,1085491220020101280),(1263,132506252443808),(1264,133603213631654),(1265,139100906021032),(1266,132504104468625),(1267,1982585),(1268,711654509138894875),(1269,9335178535360469369037),(1270,127005875232903),(1272,2040012),(1273,136905574113449),(1274,1094495670428213395),(1275,11806479192865622065184),(1276,139104932921525),(1277,842273746773524627),(1278,1135041812513849533),(1279,1008885483583037465),(1280,37782510941170765541015584),(1281,14161469618),(1282,138554640228553),(1283,9335178535360200933549),(1285,139104933011675),(1287,9224466514930870706330),(1289,76473745663681218024734920),(1290,106115422879917),(1292,9335174031211019157681),(1294,1090001967211135142),(1295,932325396946477190),(1296,9187564044322335940742),(1297,9224218816399394660499),(1298,4169450602747650113553),(1299,8781587041621250498699),(1300,67706967134352091976499344),(1301,8265136760399987286172),(1302,819750800968704143),(1304,225322920576877649162462814225),(1305,1126036812349587669),(1306,1121528813870244045),(1307,9298280541962209190092),(1309,1117024664487215311),(1310,851282596369686674),(1313,202866405539872),(1314,133055538421906),(1316,1080995317645164591),(1317,626472622208523625060424384684),(1318,34155991763780352463994912),(1321,132505782575305),(1322,824246703410593939),(1323,16980492475),(1324,1139547610493059240),(1325,139101174407328),(1326,9335178534809304006837),(1327,72846562326917117336223944),(1328,9261387053816065310918),(1329,1126031863674683566),(1330,9335178535360401998001),(1332,774704907479539853),(1333,138554908754100),(1334,1135044011537268916),(1336,824246703410585742),(1337,932333094467453073),(1339,12765561280206010277917),(1340,716152614832693382),(1341,136353335009462),(1342,1116992773347090489),(1343,309514329630138468605683433504),(1344,589325352868681384936845983882),(1345,1071970520835145863),(1346,851283145454321821),(1347,1842004685268148230),(1348,123709890822301),(1349,133606837903547),(1350,3579078213603831447581),(1353,309514329630133965006056054801),(1354,8892402596458196713614),(1355,8781582535272575656075),(1356,193528878342176),(1357,1013430876330262673),(1358,106115020087453),(1359,1094478076094660755),(1360,106114684543121),(1361,7121294495598079500455),(1362,10551947455322220896270),(1364,1071971074416189575),(1365,1139531116342476954),(1366,15975704609030874193934),(1367,1094498968963530930),(1368,8781636582866754781323),(1369,113811198722191),(1370,1657454962584191024),(1372,8265082710607321956496),(1373,120407194755214),(1374,98416425255046),(1375,75566829861463123251609746),(1376,8781487944834846253198),(1377,8486488675484553076870),(1378,133605831172274),(1379,1130512370671730834),(1380,100615448510598),(1381,71937949280120804455039111),(1382,127005875363990),(1383,8043465016613079097377),(1384,11806208973588706598929),(1385,117111881121927),(1386,102815075917971),(1387,127008761307302),(1389,9298280541963953766569),(1390,131957301805227),(1391,16980533486),(1392,626473226745148367570164220060),(1393,42041784876348427154792627861454028955),(1394,95665095450673),(1395,106113677910032),(1396,594283158208386356740013293710),(1398,96718234826095207838384153),(1399,132504104689837),(1400,1071983720074961031),(1401,986391685037899935),(1402,9335038906177552973978),(1405,5801308950768048777592174132060182),(1407,16779190479),(1408,9187564047074940698790),(1411,71939129979843859599966346),(1412,130304812941480),(1413,1859699),(1414,594283158540450264216363139238),(1415,927828394320977935),(1416,13577312602188029493265),(1419,1585335794820972573),(1420,160949132097932079029763121166),(1421,7600923336362504347663),(1422,57128607958316401283940490),(1423,842272098110234792),(1424,133055739748507),(1425,824256598612434990),(1426,1085464278964977830),(1427,1089998668676251814),(1428,990912328102273178),(1432,100617260753031),(1433,623997648824227515585594343578),(1434,1860030631871332366),(1435,87971601817747),(1436,8966153560996902494342),(1438,96217939001479),(1439,75566387108080154683031690),(1440,510083890325488161882828259462),(1442,136354475909272),(1443,12282093703),(1444,9298285049412207788242),(1445,98967926169768),(1446,1139547611231781052),(1447,1135028616763637916),(1448,9335178535360401997996),(1449,1135028616763613340),(1450,788210208870621318),(1451,1071953480082710663),(1452,1085466478122492072),(1453,132503232192687),(1454,9335147007963316207790),(1455,131957033582759),(1456,1121530463741853863),(1457,76171514204273412018700455),(1458,932325396946477194),(1459,12987016787981905813536),(1460,72846562119726792982233254),(1461,139101174456496),(1462,1121528814205984944),(1463,7490215850328657715346),(1465,9187550532427431927977),(1466,8043694749126906568850),(1467,16779108559),(1468,1013423729169260689),(1469,8117553796212875042955),(1470,71939240709850097386086598),(1471,824246153117843594),(1472,106114617516192),(1474,134704335896755),(1475,1089998116705656998),(1477,139101174358189),(1478,1071953480082833547),(1479,1089973376687440038),(1481,15101141145),(1482,8892344068353730928655),(1483,9150593983438795243670),(1484,8781582520977380950155),(1486,76171551124784806201032882),(1488,75564800543955386132258950),(1489,16779108527),(1490,8855364996965891448886),(1491,1585329197751590944),(1492,15101305051),(1493,9335174031211019157671),(1494,106114617442461),(1495,166582521921568),(1496,139101174407344),(1497,1139516820409385128),(1498,9298086833846011830353),(1500,8781717634463827353766),(1503,16175194158),(1504,6899906541816393212043),(1506,824246703410618515),(1507,9187577558970112794791),(1508,1094475325906346131),(1509,9187577558970112794774),(1510,7084252339176946802713),(1512,720663362090942603),(1515,16309403867),(1516,824246703410593945),(1517,75566866831528410274480295),(1518,824254949747736714),(1519,136904768463029),(1520,8265069165717538734161),(1521,932341339932188806),(1522,1121523862846480534),(1524,72845492303137862524829848),(1525,842259452384067718),(1526,12282380441),(1527,1094478076094898346),(1530,15101304989),(1531,1040455772025438313),(1532,8966153550553756868782),(1534,106115422871725),(1535,106115489980585),(1539,75564763632450092364177562),(1540,6899906541816393212058),(1541,7121285486199533084817),(1542,109413689245831),(1543,133603213631623),(1544,842273747176317063),(1546,2031731),(1549,824256600088961162),(1553,12282380435),(1554,127005875388591),(1555,1040434330542112918),(1556,9298280542513910939817),(1558,127005875363999),(1560,9334894775044209442970),(1562,100617462005907),(1563,2031858),(1566,1085495069049110694),(1568,279803768724178316658479456278),(1569,1139544311555645621),(1570,11806425149670160719904),(1571,11806208974138932191257),(1572,23878056036510077672480790),(1573,10588994098295986184221),(1575,4868293345967603203088656224075916),(1578,1076485117055426698),(1579,75564763609934842066780294),(1580,86446239720618525129564192),(1582,8781636581767242719371),(1583,136905574195431),(1584,13577312602188029632529),(1585,1071953480082833423),(1586,16779190447),(1588,1085473625216540847),(1589,86742825904327642453377050),(1590,1139547611231740073),(1591,14020088509750865256508),(1592,1121520016233332893),(1594,950361788171845811),(1595,1013430876330533009),(1596,76171514204273412018692263),(1597,1139547611231387805),(1598,131957033582760),(1599,9335174029561080225960),(1601,86441553765684210439553055),(1602,8929061901823508865193),(1603,102816619585650),(1604,1094477526070345866),(1605,5821670599716483247289810708561946),(1606,1445673074652561422),(1607,1071953479478657070),(1608,8892402614602286325936),(1609,1121528813870096557),(1611,1130536013191979181),(1612,10551893420373096783894),(1613,139104933027954),(1615,113257281757265),(1616,16712106089),(1617,126457663111246),(1618,1884215),(1619,1884342),(1620,126458871070816),(1621,279807093454708262015361998880),(1622,9298140877039728304144),(1623,279805884528888647386187292704),(1624,8265136755452319170704),(1625,6510814431904284138174343830298638),(1626,8855419025868774957083),(1627,13023910258534722691104),(1628,279803768724178326555694850080),(1629,126456052187152),(1630,136354073067610),(1631,138555109589116),(1632,2031671),(1633,2031798),(1634,1585388571379499040),(1636,133603213631641),(1639,79169199677487),(1641,1094501715594895529),(1642,8966158054153384263852),(1643,1022417731935420554),(1645,981871590655615111),(1646,136349106462736),(1649,23878388113937700028153887),(1650,195614173281016867888986054670),(1651,136355683876942),(1652,1491065),(1653,133603213631638),(1654,133602945179801),(1655,702640713217089569),(1656,131945757810735),(1657,131947905556559),(1658,131955220553809),(1660,7600761173241754034209),(1661,1884281),(1662,138553095626845),(1663,41875144472763757057525538908229812372),(1664,1121529914053157045),(1665,136905507012789),(1666,7084252339176946802719),(1667,7084252339178893434944),(1668,9335174030110903369933),(1670,10551803340134145040398),(1672,5801308950768048777652101878333487),(1673,4421951574413229725848783705735182),(1676,9335178535360402038965),(1677,139101174456480),(1678,131951059410991),(1680,1657456611247652912),(1681,130874263591456147300016160),(1683,1080963428250927248),(1685,7600896314764337471503),(1687,2031846),(1689,10551974491763392094230),(1694,8892402629995583348912),(1697,8855301930079440609313),(1698,864774697848676383),(1699,711652310518341665),(1701,136355549462640),(1705,133056343687246),(1706,79170139185167),(1707,15435620391),(1713,106114214764689),(1715,711652313672720417),(1718,11142342353119535570958),(1719,8855139800492855271457),(1720,1089975026156232870),(1723,133606166716623),(1724,132504104444049),(1725,86867928424473),(1726,106114483200145),(1727,869293695404581009),(1729,8965959893569615552647),(1730,1035943376842055830),(1731,75566829920021464890138802),(1732,1076487318628786326),(1733,1076487318628917398),(1734,1044962122310926487),(1737,5801279234161443803717103689916438),(1738,1076488419550060727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559922,get4 s2559922 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559922 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa2e4c4fb0a19 0x12141ba465b895a 0x157c00b8968890b 0x1eee4a382c90bda) (w 0x157c14e854d10b5 0x22c41138b688a9b 0x15341a9855f115a 0x1eec392829d10b6)) (q (w 0x1eee15e88728a9b 0x32b23f7cc230011 0x250c53b485d8812 0x21ce32a88130626) (w 0xdca43ac1f31909 0x552440c353051e 0x3b244ac19112fa 0x5c17b810d020a))) (q (q (w 0xb242f6856319d6 0x17ac24e4017928e 0x12c448e40ed8882 0x14d415b87751153) (w 0x101c3198335023e 0x47c18948cf8e06 0x1c0c478c33511db 0xadc6c986330cae)) (q (w 0x11046c58d8701d2 0x2c3c38c8747119e 0x21da467c60b16ee 0xe343e1810d09ea) (w 0x1b423e1c5eb0c12 0xadc17c81f91ada 0x18d432583350a6a 0x1f0c5878703080e)))) (q (q (q (w 0x233c2f587190e8e 0x7340cc877f03ca 0x279c00b87250142 0x7363cb87911a5e) (w 0x1c1c2cd82950a7d 0x14fe2b1820d05f2 0x34bc4f381cd1746 0x31dc41d8b4e839b)) (q (w 0x2f6a3e1c561071a 0x31243b3483b8c12 0x24260cd86ec919f 0x1f0c38c8703119e) (w 0x113c0fc80e90efe 0x21ec1728d2705f6 0x9541b082c119da 0x3541ba83790502))) (q (q (w 0x279c00b87250142 0xde2227c1cd1a5e 0x34bc0e6844f0b8a 0x113e0708724839b) (w 0x7341a0837503ba 0x1f0e0ee877e8b8b 0x233e39280a1039a 0x18cc32b83130e8d)) (q (w 0x1740b8811d0306 0x119c47a80e509a2 0x1c6407482b70efe 0x4345bb8009161e) (w 0x75417f82cb0932 0xd4c1a7820705f2 0xdd41bc89a90656 0x1dd20c1c72501aa))))) (q (q (q (q (w 0x60a0eac86b091a 0x12143928d2f0142 0x7342e288cf13ce 0x73614a87068307) (w 0x14fc0c18d2f0b92 0x1e5469781831746 0x44608887248307 0x1a45ca886d161d)) (q (w 0x14b41c144858ab6 0x1b140358aa48933 0x194229fc7410dee 0xb6c15d85470c7a) (w 0x17dc2fa82330792 0xc540ae815b0246 0x1bb419a88f10962 0xb543ba87970e06))) (q (q (w 0x18cc31686570d6a 0x1c640adc747080e 0x113c0f181e5090a 0x1c942c5856905d2) (w 0x2843e181110332 0xe540ad41118e4a 0x11c44f284850e32 0x162c2b482e9089e)) (q (w 0x156c5eb81110e4a 0x2f5c08880d50252 0x34bc2ad80170032 0x116a00bc183186e) (w 0x60c00b82630a9a 0x60c00b829d0e0e 0x292c4048a14802f 0x4461a185e905ee)))) (q (q (q (w 0x25a2094c4bd029d 0x1104094414f9332 0x6bc35f41298bca 0x56e1ca83c30de6) (w 0x1c320aec83f1261 0x27408841838a7e 0x7740e9801714ae 0x12c4ca409d889e)) (q (w 0x4a4250849d0a22 0x4462f28441097a 0x149c0fe863b0d2d 0x15bc13580110a92) (w 0x21c411983b11622 0x464c288a30c96 0x18d414584011462 0x1c6437686d10256))) (q (q (w 0x31643c887950ece 0x2c3c3a381110eea 0x30dc56f85e516ee 0x78c0f2809d0e4a) (w 0xba40cc81d303ba 0x5c69784fd0be6 0x256c01b409d889e 0x28c40088634806f)) (q (w 0x316468e82d50802 0x1c6437686d10eea 0x56c3c887950ece 0x17cc17484710222) (w 0x354587874709fa 0x27468d872515be 0x17942278d2f16ee 0x1812008c017186e)))))) (q (q (q (q (q (w 0xd5c27b83770afa 0xdc008411189a6 0x296c61b85e50222 0x4600b844f013a) (w 0x295c27d88750a19 0x34bc008856315be 0x2b7c61b4011802e 0x34bc00880378ab6)) (q (w 0xb1c6114011802e 0x2760ff8b8c802f 0x2e5a088c2cb1845 0xb2c08285a508aa) (w 0x351c3874129888a 0x6f4363415b9a8a 0x99c4ac826c83a7 0x78e2e6875483bb))) (q (q (w 0x2e744f082731279 0x17b416488c1120e 0x7f60e28a5483cb 0xaee25087cf0939) (w 0xb6e25687fd18dd 0x17a4193834b1861 0xdde04181ec86af 0xd2c0fb81ff13c1)) (q (w 0xe5611e8bef068e 0x30c21d8c2c70f31 0x2bd21abc3570476 0x4c448043c3870e) (w 0x8c419588c68793 0x1bca200c329064a 0xdaa242c1430272 0x199c3ea44b18c8e)))) (q (q (q (w 0x14365218570897b 0x143434885df0979 0x1b8a25ec28909de 0x341438741d383a6) (w 0x123422583b48a4f 0x15941fa43b5891e 0xdb42ef85708a7f 0x153668387508a8f)) (q (w 0x149c0dc81ad0de5 0x15a60d687568a4f 0x2432264c4c90941 0xb7c0bb457d8bda) (w 0x172604487e28b8b 0x177e1658447155d 0x289a2f9c1c317b1 0x291446f463b809a))) (q (q (w 0x191e19885dc8c7b 0x238a04ec2990139 0x234c1f64651935a 0x34406985a88d2f) (w 0x7040df86ba81a7 0x13262f384c88f33 0x33bc37c81b70d8d 0x2bcc02287e2836f)) (q (w 0x157420d8c5c8f87 0x19644c683128f9f 0x24c2b288c88ffb 0x6a436848098416) (w 0x17bc305486d8e32 0x2b4c22488f890e3 0x167c17e4449800a 0x5140a848c795ae))))) (q (q (q (q (w 0x243611e8328919f 0x25da491c04707e5 0x24ae237846708be 0x2372498c0e502ed) (w 0x102e2058153087a 0x1f1246ec3bb0939 0x2b0a3e2c4a30886 0x52c2514933820a)) (q (w 0xa2433743bb8776 0x264c4cd466f8faa 0xf0249cc4fb0012 0x12424f48dd91ba) (w 0x15e4303493d9192 0x250e1db88f48c0f 0x1ac24a4c0ef0dd9 0x1924acc821079a))) (q (q (w 0x6d435d4065807a 0x263608489a2930b 0x26560d881bb0d79 0x1cd24c2c9850db5) (w 0x88c56d49998606 0x266e11a852b187a 0x26124d0c1431235 0xc1c3954985932a)) (q (w 0x95e12b82b4860f 0x91433c821f0c29 0x112c21c89f705b2 0x1c0a10fc3690bea) (w 0x67c35e4245866a 0x242438c42d98352 0x112e4fb87568873 0x1d5230ac12b0919)))) (q (q (q (w 0x1dca33cc72b0baa 0x13b235ec72f0baa 0x704276472b8332 0x1c52484c7850ebe) (w 0x26966b386e913fe 0x1c642b4c5690efd 0x1d5c0e086d09353 0x48c32149ab8efe)) (q (w 0x18b40ea83130b9e 0x16bc32f86610caa 0x22e44d381250b62 0x2a24198830d0e06) (w 0x1dd43ab87950dda 0x11bc238846d0f2e 0x1dfc2f2858b094e 0x1bb40d887028247))) (q (q (w 0x11b454487570b5f 0x48e091877f08e2 0x1be4371819b0e1d 0x1c640cf87028337) (w 0x1b6a0cdc19b0b63 0x10e438c862d834a 0x190e54e81f68873 0x22e63ca801119d1)) (q (w 0x48c3bf89c188de 0x1a44333844a8247 0x1b42225c4a709d6 0x1d5c00481c101ea) (w 0x3e40c8812f025a 0x6fc33c40f58332 0x2b3c3a841c18dbe 0x1d5c0df86ec8cf3))))))) (q (q (q (q (q (q (w 0x112c07ac0f5138b 0xa043cb84e509ba 0x13641e98609113e 0x1794091845309ca) (w 0x20c0e280ba8897 0xa3414087250da2 0x1d5c3c88a010512 0x22ec00449c78eea)) (q (w 0x3d607a89c69177 0x1e5a4c0c28d1301 0xf4c26e844b01ea 0x114c27284d907b6) (w 0x87a07ac5e50246 0x185419883150182 0x1c643ab812b126e 0x18e430f88130d6a))) (q (q (w 0x1a4434386890cce 0x13943ba89a909d6 0x129c07a87970183 0x3d609185e50b16) (w 0x227c1d3822b0c85 0x13641e986090846 0x139426e81c708a6 0x358c0fb421f8bca)) (q (w 0xcac2d582da874f 0x148c45c83750bc6 0xb6e3c881c7149a 0x1dd416d828106f1) (w 0x35f41d342db838e 0x1bb40de86d1074f 0xb6c45c8477153a 0x129c10f87670f2e)))) (q (q (q (w 0x179409184e509ba 0x76405d421f81ea 0x1c9403486d10536 0x4ac64187db12fe) (w 0x1a4431c87190eea 0x22e216dc4a709d6 0x69c376842388ee 0x87c3b382db0e32)) (q (w 0x13641e983db01ea 0x179409184e509ba 0x3d62f6874708a6 0x322a091c6af1a5d) (w 0x67c29a8c83056e 0x27a438c870300ee 0x3194392421f8662 0x1234691868285b7))) (q (q (w 0x311c07787a68897 0x190e416891c8a6b 0x1a0e1be837f09b1 0x13b23d3ca010efd) (w 0x2be1ff806f015e 0x1e6437481bb0d99 0x2ed448486d88f33 0x1954321482d8f0a)) (q (w 0x320a321c65f0cc2 0x25fa484c65f0c62 0x1a7a4bfc3ff1016 0x354661469f87a6) (w 0x274e0e880d4938f 0x87c4eecba30e49 0x78e0f1875c843f 0x1b423aec30d134d))))) (q (q (q (q (w 0x1a245b349e592fe 0x27be53c818e93cf 0x69e0d380ef1881 0x25ca4ffc0770e49) (w 0x1c9240ac1ad102a 0x96c3214a099662 0xcc41448a7d06ce 0x1abc3ab80d50f22)) (q (w 0x11c42538ba30e4a 0x96e07a846f09e6 0x129c12d821f0ead 0x2fd43ba80f50ece) (w 0x25dc2228894843f 0x11bc18784f91256 0x1e543ae86ec84b7 0x67c31644398872))) (q (q (w 0x27a432184388c5b 0x11c40f1833104b6 0x3d4253814d08de 0x87c23784f308a6) (w 0x271a0a6c9c117ea 0x3043bf41e38386 0x162c25381e30183 0x1a0c229848709ba)) (q (w 0x6fc53f41e3829a 0x1bb41fe87570512 0x277410fc77f0f22 0x11dc4c587670eea) (w 0x13641e980f503c6 0x8b212dc14d08a6 0xa1c2c486d1038a 0x1bb40df87a70502)))) (q (q (q (w 0x319439287570efe 0x329c0858bca8873 0x190e19889c90b56 0x1e640e086950af1) (w 0x87c39286430332 0x1d5c27c8477094e 0xf4c26e84390efe 0x114c26c83db07b2)) (q (w 0x78c23b825b0ece 0x7063ba80f5029a 0x3020f1cc830e31 0x5342c584a70382) (w 0x1f8c0b081948183 0x22e406041c18216 0x14c3118692843f 0xecc0158545043a))) (q (q (w 0x29c2b7826b014a 0xa2c05785c700de 0x228c3488629106a 0xae1fe84e70d16) (w 0xaa053ca9d074d 0x1bb405386d1037a 0x329a015c5d902b2 0x1e4401587250ac6)) (q (w 0x1d9c157823f0c16 0xf1c25381c7153a 0x1c940508ca68057 0x29e1e9898b18ca) (w 0x1bb439a81a70e31 0x2e8c39280af8f22 0x5ac5ff4159994e 0x25b44408bad03ee)))))) (q (q (q (q (q (w 0x4392860b1182 0xac3b380a702b2 0x114c26c84dd094e 0x1dd423b80f50efe) (w 0x6060814d043e 0xae3b083fd0eed 0x1e5a053cacd0e49 0x25544b940018002)) (q (w 0x175439d40c1835a 0x56653b8702829b 0x69e2c488f70c01 0x1dfa091c0f50245) (w 0x149c3bf41ad938a 0x1a4431c81e2843b 0x87e1be8a2a83c7 0x74e3cc81d30ea5))) (q (q (w 0x8fe18789e90895 0x1bea12dc46d0995 0x33e43a742af951a 0xece269877e874f) (w 0x10e6000825b0efd 0x2a32225cba31a5d 0x1d5c38187910512 0x10e422587250a4f)) (q (w 0x33ea21cc0f50246 0xc1439780ff159a 0x1a44392866706d2 0xcbc4d884eb0512) (w 0x1dc437e87770372 0x121c21c87790ea2 0x4253825b043e 0xecc10fc12308a6)))) (q (q (q (w 0x32dc39243058002 0x6fc186888509d6 0x1db43b486e50eca 0x221469743b38e9e) (w 0x212c18888468873 0x235c3cc895709ce 0x1a44bc84350d42 0x129c08581c111d6)) (q (w 0x351c0f184ea8383 0x1c943ab84a70382 0x330c09483b30872 0x129c24383a9073a) (w 0x48c23a845301ea 0x410f84d709a6 0x221465e41c1860a 0x173465c87730e4a))) (q (q (w 0xe7433c86e7061a 0x1ddc26a84750752 0x1d843bc87510ee2 0x87c26984d70382) (w 0x22e400084a70246 0x706237877e8247 0x8740f480bd047d 0x1c9417f851b0fd2)) (q (w 0xb3c29b825518ca 0x117c22281a706ba 0x217c2d082dd086a 0xc3c253897b09f2) (w 0x16cc570847308ee 0xf641e980f50002 0x11bc22984db07b6 0xff46a140bd8246))))) (q (q (q (q (w 0x69e27584e7074e 0x13e42d0843502b1 0x204c29387251746 0x11dc05e81a70d0e) (w 0x409185b30382 0x21ca05ec4a701ea 0x5663438703024a 0x13ac27383fd1add)) (q (w 0x2f2a0acc1590ece 0x5620f1c4f90f42 0x129c0e080bd01f6 0x114c570832b08ee) (w 0x48c23780010b66 0x146c68840bd81ea 0x227c29b855f0e4a 0xf641e9830f12f6))) (q (q (w 0x18e4425828109b6 0x26e4181872f0af6 0x6cc27586910cce 0xcac3b884a70dfa) (w 0x42d9845315c2 0x11dc37380f508de 0x78a0acc7510246 0x1ddc14487250e0e)) (q (w 0x26e4181872f02b2 0x13ac14086910cce 0xcac25387511096 0x42d9845315c2) (w 0x1b9c37e81b301ea 0x11bc05e877108ee 0xbfc39741598246 0x1dcc27c85d50f42)))) (q (q (q (w 0x7dc2bd8533044e 0x56407d8d1906aa 0x114c07a8ae1017a 0x409185b308de) (w 0x48c239800109aa 0x1a9c16489668003 0x23cc2af878d017b 0xf643a386af09f2)) (q (w 0x3d422984f109c2 0x48e26e8b530002 0xc34497891d0cc1 0x1c14377871b196a) (w 0x1dc20041598f36 0x24743b3811d0e32 0x564144836b0cc2 0x273a0acc7970eae))) (q (q (w 0x78e56a86070216 0x336c02480170011 0x5641958bef064a 0x1c9466182c903c6) (w 0x129c00087471746 0x137409184f301ea 0x244d086ba8247 0x26520acc1b1036a)) (q (w 0x1b6c00484851236 0x26120acc17b02b2 0x564084819500fe 0x6c4379415995aa) (w 0x1d5c31681590dba 0x1d1c26e84f30246 0x79405e41238002 0x48c27c878d128e)))))))) (q (q (q (q (q (q (q (w 0x330a05ec0010e8e 0x43a380bd1992 0x48e2d88756817b 0x1dd426e84670179) (w 0x5660008746817b 0x60a05ec8b90179 0x1d3437b870d1896 0x11bc05e41838e82)) (q (w 0x134424c40bd89ba 0x262c24341e3899a 0x2c7a0f2c68308a6 0x87e19383250586) (w 0x242a11fc7e1117d 0x2faa161c211021a 0xc165f78a0f0092 0xd141a487f303ed))) (q (q (w 0x3d466182c3060a 0x792188c159017a 0x114c23b84d907a6 0x79605e81e30622) (w 0x280c494439d994e 0x5641ce83a78592 0x22d20f2c1e509f2 0x71c1e4439d8262)) (q (w 0xd9c3ab43b38682 0xf264f2871886cf 0x80e2b182030a3d 0x158c1c9820f0a41) (w 0x10062b18b72841f 0x2bb221cc0f51745 0x1cb437281bf1396 0x112e3b1874f0ed2)))) (q (q (q (w 0x1cd43c88aed0dd9 0x13ac34886670eae 0x4e40b781990efe 0x4d454f44858012) (w 0x33cc1f34135890a 0xc1409a8724890b 0x11dc360846f094e 0x1dfa09ac9f107b6)) (q (w 0x58405b87df0792 0x1c621e4c4a7023a 0x13ac34886391932 0xf240b781990efe) (w 0x42400a87250896 0xb0c4d7846501d2 0xf6c09a80050726 0x1b0423b89f10e42))) (q (q (w 0xc4423784390e8e 0x40f280f5017a 0x2bc3bf4015894e 0x1dfc0d684ea826b) (w 0x47424688130d0e 0x10d42cf8477064a 0xc442378747002a 0x56253800101ea)) (q (w 0x9ac39a82ed06cd 0x139c3488667106a 0x1a436a86a111ae 0xd9e56a81930012) (w 0x199c3ab8c450f21 0xd9c0ad84eb0d22 0x59423b877f0656 0x7dc669872502d6))))) (q (q (q (q (w 0x1d1c00a8349068a 0x40f280bd08de 0xd1621c8311094e 0x1a843ef8b0f1065) (w 0x1c84627819301d2 0x22fc2cf89af08ca 0x1c941a280030726 0x5940b6834902d6)) (q (w 0x43a380150656 0x2f4188846f03ca 0xc1200ac43901ea 0x8bc133416d8586) (w 0x235c3958691106a 0x8ec0fb85330efe 0x1a8401687e10462 0x71419283270562))) (q (q (w 0x1c94098839d1202 0x8be408823e805b 0x1ba414480771631 0x1cc43c083650e2a) (w 0x3bc64c43458ea6 0x1cdc38d86ef06cb 0x92c176800c86cf 0x32e46558c4505ae)) (q (w 0xd9c0ee87570512 0x1a4433388350c72 0x7dc10c834509d6 0x5bc118823b0332) (w 0x8bc4088007064e 0x1c9422583ad09fa 0xeb40168477060a 0x1ba40d28344805b)))) (q (q (q (w 0x2bc10cc7530e2a 0x9a2057c44b0262 0x8c4034877f175e 0x42419386a1032e) (w 0x1cd2117c199038a 0xd1638c8c4105e6 0xd9c1a287d103b9 0x13ac34888350c72)) (q (w 0x5bc0cc822f0432 0xb0c392844b015e 0x11bc253802d000a 0xb623b83ad07b6) (w 0x1ad440085f51059 0x7e413586490c9a 0x1a8429985ab0a3a 0x117c36a81f70b42))) (q (q (w 0x64411f806908c2 0x2be39283ad0326 0x18e41b38c450ead 0x56c27586910cce) (w 0x11dc39280af0432 0x82428e40af8ece 0x2bc1c981f70a66 0x5941a4816b074e)) (q (w 0x1d1c1d6802d0656 0x10e400a86ab09b2 0x129c188846f0d06 0x79405e800101ea) (w 0x5841ba40158eea 0xb61a08bff043e 0x257c25381350ecd 0xb40b683b30e4a)))))) (q (q (q (q (q (w 0xc4423787470682 0x2f400080f5002a 0x4c459e401583ca 0x2be00a8ca6805b) (w 0x315a098c14d0f1d 0xb24598830502ca 0x5362b38946826b 0x2bc27c8695026a)) (q (w 0x405e81e50e8e 0x1d5a000c0f5002a 0x65a00ac7030372 0x1d5a057c19106ee) (w 0x344c4bf8cb518c2 0x2eac291827700d2 0x1c6434588a30af6 0x8743bf88d7034e))) (q (q (w 0x15ea05ec7671432 0x7a450c80bd045a 0xf6c23b845f015e 0x2b8c26d831907a6) (w 0x241c2dc85a115c2 0x31945d18adf09f2 0x11bc2d98159094e 0x2be07a80011986)) (q (w 0x2f60fb85370af5 0x2f44f18c6d16b9 0x114c57083470696 0x330c23785b302b2) (w 0x2be05780f50002 0x2bc18b83d913e1 0x466185b302b2 0x2bc1a68c7a815f)))) (q (q (q (w 0x2be00081591986 0x322205ec25b0001 0x24145078bef0092 0x251c48a86950d4e) (w 0x283c0248bee826b 0x17f441d89e082c3 0x4161800902c2 0x2bc0ac89470592)) (q (w 0x584004416581ea 0x159c3538b31120a 0x251c164816509f2 0x3d40578159026a) (w 0x24e428888de826b 0x4a422280f10d2a 0x2f409a8005000e 0x56405780f5128e))) (q (q (w 0xd1c1a58cd4817b 0x1114161800902c2 0x191427c85b30cea 0x405780bd02b2) (w 0xcfc167400181ea 0x2be1b982dd03ee 0xdcc27a825d0b09 0x2f630482a106f2)) (q (w 0x270c078ca030b4d 0x2f62f18537017a 0x155a07ac0251819 0x4a60b4896905ba) (w 0x1f5209ac3b71041 0xa2467182891966 0xa343fb415980ee 0x1e944d3416580da))))) (q (q (q (q (w 0xa0429241698fb6 0x2b420b6c36b188a 0xf9a0b7c11f191a 0x1f41f941a7900e) (w 0x77615f8c228373 0x301a0f2c55f1529 0x1f640c0413d827a 0x86c133420980d6)) (q (w 0x3c10d82468433 0x9ac13480bf0072 0x18e441a818102fe 0x110c4a6400f85ae) (w 0x2fe2ad83a08073 0x1aba10dc97b04b2 0x7140c8422d8bd2 0x8fe4fb8548845f))) (q (q (w 0xdaa006c2190019 0x3e333836d001e 0x267a0f2c08903c9 0x4bc0b84219800e) (w 0x18e40c0405580aa 0xb7c08c80e4848f 0xfc0bb817508ae 0x4e40038327064a)) (q (w 0x99e1d5803084b7 0x9a61fe886909dd 0xa8625782891095 0xca2161c1471651) (w 0x1b8a16fc2c70196 0x22ac29f43058346 0xc5e02383c48623 0x65a192c20d0a41)))) (q (q (q (w 0x125c1f7431f863e 0x303c41282fe8653 0x12421a2c109027e 0x23402743678cfe) (w 0xdde1de89530c76 0xc521cec5e50b41 0xc1a18ac24b0492 0x1341ef430794fa)) (q (w 0xd9c3ed43a1807e 0x22c4e643678256 0x940018b06874f 0xbfa1d5c55d1442) (w 0x3fc56643c5820e 0x10e60d285348793 0x22640ff8b8d0131 0x2e4c54483ea8133))) (q (q (w 0x121e2f4860487d7 0x1246297855b0b0d 0x13b224bc07719c9 0x120426544998812) (w 0x16fc5a841e183c2 0x75c1f5448183ea 0x132e5358c5e87d7 0x1a2a268cd1d04d5)) (q (w 0x29605284ef0c4e 0x135624e8b6f0941 0xad226cc19f0d35 0x8f45c6827f00f6) (w 0x1bf44b986f689b7 0x4ac3a444e18de6 0x35143a944e78eee 0x13ce40b88f089e3))))))) (q (q (q (q (q (q (w 0x2544a980490749 0x7cc04a860f0fc6 0x146e1d18432874b 0x31f228fc5d10f25) (w 0x149628185e303e6 0x3112293c61b12c9 0x1a94426452f8cbe 0x288a0a4c0070292)) (q (w 0x149c62240cb8196 0x14d613f87248a4f 0x2c622a4c1c9122d 0x75c27b45798606) (w 0x59436745b189a6 0x1c6428f8d530eaa 0x11bc5aa87df02cb 0x16e646c801b01d2))) (q (q (w 0x45c2378b5503cd 0x16e45c083410312 0x14dc3c8832b0a66 0x29b411382ff0036) (w 0x16e628f877c8683 0x194a017c725005e 0x27544888461143a 0x93c60580970086)) (q (w 0x7dc50a8bfd15de 0x6c17a82bd0592 0x14cc2308b26849f 0x25c02189d48b9b) (w 0x17f65b58c0b0f5a 0x17342fe846f005d 0xb2417a801b049e 0x9e42b283408b9b)))) (q (q (q (w 0xa545ff8b6b0632 0xb1c164824f0b9a 0x1fea127c2f5057a 0x2e3444786090682) (w 0x6c17a82c70086 0x59213cc2c9057a 0x8ac2f143418656 0xaf41648a6b04f2)) (q (w 0x15c446b8be084f3 0x1c640c086351146 0x1e445d081cb0a46 0x132c26d828104aa) (w 0x1a407485630e0e 0x1f7c04680430036 0x184a0e5c07b0112 0x2c92265c2bd0592))) (q (q (w 0x9e40e584cb16b2 0x8f417a82bd0592 0x72e2378089049e 0x13c213ccc0b06f1) (w 0x56c3748715034a 0x6644d2827902b7 0xdac4068c6e84f3 0x136e086886086d7)) (q (w 0x20fc13b831906e5 0x1736164889c89e3 0x17342fec55b1601 0x180617a82c909f6) (w 0x1d9a307c139180d 0x13d445046138aba 0x117c34744f587e6 0x7dc14b81648c37))))) (q (q (q (q (w 0x1e44074832b04aa 0x13c444386010592 0x8f413b810b057a 0x1c5a0b2c2f509b6) (w 0x1dfc1fe851f127e 0x5945d0811d1aa6 0x3a4443827f0c12 0x1e44085800305ea)) (q (w 0x180416484db047a 0x1fec200834082cb 0x72c03d85e906ae 0x13ec0b28043049e) (w 0x42c26d800301d2 0x9e416486010f22 0x596392846f0216 0x221c13b822b0995))) (q (q (w 0xaf41648a6d0396 0x136c11e860105ea 0x59607f81648397 0x2b72127c4830335) (w 0x121c0ba832707ba 0x17a412784d30272 0xdd4085860109b6 0x1744f842978332)) (q (w 0xd0609c8a8902ea 0xf760cc8539049e 0x14c41a080ff0335 0xa5c53683dd0996) (w 0x42c26d82bd0592 0xa5e0cc83750c02 0x42c14b80ff04f1 0x27c426b825a84f3)))) (q (q (q (w 0x2c9c2b3425b8bd2 0x131457082978bc2 0x180a1a0c3810bd2 0x11843058341052e) (w 0x1dfa14bc5e913e2 0xa5a1a0c791149a 0x136c17a82c904b6 0x96e300816504c6)) (q (w 0x2d2c2908609180d 0x180417a822b0996 0x4e415e82c914da 0x8ec130422b89b6) (w 0xa5e299889c84c3 0x1374115826103ee 0xf341ed83d90c36 0x29b426d89f108c2))) (q (q (w 0xb2412d84fb057a 0x46422b80e48457 0xaf4163817702ea 0xaf414b8a6c87b3) (w 0x1d5a14bc2c904b6 0x1e44140828906e6 0x21c445287670682 0x1a821edc5230a16)) (q (w 0xdcc13081e904be 0x22943b383410502 0xc9c021814b007a 0x3fc1ed85210c12) (w 0x13ec536823b0a46 0x4e402d83d88477 0xa5c0fb84cb0476 0xbd415e82c90456)))))) (q (q (q (q (q (w 0x594085860109b6 0x16e237825b04f2 0xd5c307861b09b9 0xf3430585670a66) (w 0x1442f189f108de 0x8ae1dd89f080a3 0x1c4438a8caf0e1d 0x6843bb423b8e36)) (q (w 0x14a212dc7810e0a 0x1d5c14487f71096 0x3a410e823b04b6 0x14411588a50656) (w 0x16c18d831d0632 0x1804085816504c6 0xb24536852309b6 0x14cc017423b857a))) (q (q (w 0x29b411d890f03ee 0x16c18d831d0632 0xb2415e816504c6 0x18c42978752805f) (w 0x1d8211dcc990546 0x8ec37d87630342 0xa8438941a184b6 0x1c6c38a870f0de6)) (q (w 0xbc1a1821d0342 0x144115832b01d2 0x16c18d831d0632 0x1804085816504c6) (w 0x298a017c2c909b6 0xd346038a6d0a66 0xc6c18e82bd005e 0x594131805b0632)))) (q (q (q (w 0xbe23782c90c02 0x1d3c3b0828906d5 0x1463b4876f0ec6 0x16e46b8be10f01) (w 0xbc17a878b0b99 0x59617f802f8592 0x30a40b28c2718f1 0xbc15e82c903ee)) (q (w 0x8ae67687928343 0x2e3a11dcb471191 0x88212dc2231432 0x16dc07842218732) (w 0xd0c2de40f18582 0x2cc4a9425f86ea 0x13d2059c5650432 0x9bc14d821988c2))) (q (q (w 0xa5e106872484f3 0x1eea00dc01b17c5 0xa8617f82fb17fa 0x31e42c888590ecd) (w 0x7fc17081f71716 0xbfc17d8bcb159a 0x23456442bd8022 0x13e4078859d106e)) (q (w 0xdcc2b28b570e0e 0xb9428143198022 0xc646b88bc70bf2 0x2164008870706e6) (w 0xb9410c83748633 0x8345e3826f0a06 0x86614d85650022 0x6c2b2838d09e9))))) (q (q (q (q (w 0x3341ba82e10a4a 0x86417c8d71171e 0x14ea00dc29b0022 0x2e3c4fc83a915ae) (w 0x20fa10cc4fb0022 0x6c10c8bc70b7e 0x20fa00dc2950022 0x270c17c8bc70b6e)) (q (w 0xc6414a828f0036 0x6e00882bd0ece 0x8661fa83cb07e5 0x2840e0c1c10021) (w 0x224438a42bd8e4a 0x35c218cc7810e46 0xa9414f83751386 0xa9617c8aa1039e))) (q (q (w 0xde46b882551385 0xc6e17c895b06ea 0xc9e2f285b314c9 0x421a0c4f31289) (w 0x6c15e434d88de 0xd5414f83728037 0x118427d8b0c853f 0x2f1c19383a90c12)) (q (w 0x27e45d88d191796 0x2e2c0fb85bf06a2 0x340c5af82f8864f 0x2f407043578582) (w 0x33444b82d30b36 0x16e205ec01115fe 0x317c05e82c1069a 0xbe417f80cd112e)))) (q (q (q (w 0x6c57f80110142 0x317c2bf80d8817b 0xafc16082e117ca 0x21da06cc55d05ea) (w 0x234c2ae810b08c2 0x53c0108c5f0b82 0x8615580d905f6 0xb741728c5f12d1)) (q (w 0xeaa010c02106e6 0x16145a385eb081a 0x324c12e8a210252 0x15741b981f7192e) (w 0x4401088af15fe 0x8600d8725017a 0x123c27083350ef5 0x18cc32b886b0626))) (q (q (w 0x4205ec2d5080e 0x157401082a715b6 0x3ec00840218036 0x863b3801b0042) (w 0x36630a858d18dd 0x195c43586b50626 0x12b43ed812b0c66 0xa9e5c58bb28253)) (q (w 0x2fa40f3808707e5 0xbec1d2811708c2 0x157c6348bdf069e 0xa74383837910b6) (w 0x103423e42ab8022 0x97442085850fda 0xaac0fb888104a2 0xde442d855f0022))))))))) (q (q (q (q (q (q (q (q (w 0x7c42ce42ab853a 0xa742af82ab03e6 0x157c14e85728557 0xa9c23788b0857f) (w 0x105c2c2825d057e 0x1d9c42d87070556 0x6c010829d0abe 0x862f482f68037)) (q (w 0xd0c0088bff064d 0x132a153c44f0036 0xdcc3df8bf9082a 0xbe41138a6c8557) (w 0xcfc18e833d03ee 0x1d9a113c5ed0022 0xcf41b9827104f2 0x68417c81ff03ee))) (q (q (w 0x97c2278bfd0542 0xd3400d82a70022 0xa9e287897084f3 0x9e20b2c16505f1) (w 0xafe00d89470c26 0x53c17b84fb1321 0x7dc19e837310b6 0x68417d82bf0ed6)) (q (w 0x9e400d80fb15de 0x184c4a3401b8022 0x1114082846484f3 0x746c142bf871a) (w 0xb7c12880ca85ab 0x32e065800885eb 0xb6638c82d90ead 0x24a2065c5ed0195)))) (q (q (q (w 0xb7c06782f518aa 0x33e67580070bda 0x22a43b08c0f0849 0x1c440cf817d0c66) (w 0xcac3a786fb0ede 0xb241a4862f023a 0x17b400d81f50696 0x15942b0896885bf)) (q (w 0xb240f880e905be 0xb7c0a18b7e85bf 0x7d41a583490c5e 0x33c16485ed0036) (w 0x241c41d821485bf 0xbd60f982e510f6 0xd8c27c86451a5d 0xbd416f801b0272))) (q (q (w 0x2467582c9128e 0x278209cc947019e 0x1b1a17bc4b103f2 0x269417b870f0412) (w 0xfbc3e581530d42 0x114407f80e908c6 0x13e439285671252 0x24022804d047a)) (q (w 0x6c09c857d0462 0x9e4675832b019e 0x17b416489470c22 0xb7c16482f519aa) (w 0x33e607894719d6 0x33c0b08c0f0195 0x14fa065c5ed19d6 0x33e049838f076e))))) (q (q (q (q (w 0x65a09cc55f0b0d 0x10ec55542098122 0x14dc09c423186fe 0x81610281648273) (w 0x1a5a13cc20b0e49 0x244c27c42c98aba 0x21da16fcac50882 0x157c04e41b98372)) (q (w 0x5862f68160813b 0x6217ac5b30739 0x159454b40198ab6 0x7f609681fc85ef) (w 0x79218ec0051265 0x71402a41e58472 0xc9e44188dc80ab 0xdda10fc5ed043d))) (q (q (w 0x17bc09e43358aca 0xcf600383b0827b 0xc6a19fc1a50af1 0x5ec57d431b84be) (w 0xc462b2831086ef 0x5220b7c19f02dd 0xd0c11341498bde 0x6e600181b8833f)) (q (w 0x2532113c1430f85 0x92411f4399918e 0x7442308194847f 0x74620c808507de) (w 0x14cc1038d8d05fd 0xd161a280d48493 0x124a1cec55b1335 0xa5404c43a5820a)))) (q (q (q (w 0x18e24880628133 0x1ac14387ab02fd 0xea609988b2852b 0x318a1d5c14b1219) (w 0x5044cb43b18502 0x11042ed881b08ca 0xf2e08484648777 0x38a1e6c7211041)) (q (w 0x29721ecc87d15e2 0x96c008435186a2 0x7fc392425b83e6 0xf76375801087b7) (w 0xe7c153425b84b6 0xe7e2308a1c854f 0xbfa200c06f0da5 0x21d40ff84f90f42))) (q (q (w 0x445c581f707ba 0xf845ae8b8e882b 0x2d3220cc3dd0036 0xa7c5c7837305ce) (w 0x7d40f883551716 0x7da14fc01102ca 0x440b2829f0832 0xb042308b86853f)) (q (w 0xbfc17c81f318fe 0x2e2c2ab42e78022 0x286412d8c7f03ee 0xb9c0fb44198022) (w 0x16e2173cb8b041a 0x1c9414f80a11756 0xd540fb83dd069a 0x445b58bb106e6)))))) (q (q (q (q (q (w 0xa7e5d88b6b082a 0xa7c20c825b05cd 0x362212dc34d089e 0x7dc12c898f1642) (w 0xbc1a18bef13aa 0x9c40108b4b03f6 0x59411185e90c16 0x159c12d8011053e)) (q (w 0x5942f4860b04e2 0x6c1f0829f04b6 0x8ec55e40218022 0x158c6128acd02ca) (w 0x23ba017c011041a 0x84281887505c2 0x59417c82bd005e 0x2c741b941fb8022))) (q (q (w 0xd5c0b28b47107e 0x4415e802f03f6 0xbe417f80cd0012 0x2d8c2c887ee83f7) (w 0x9bc305837305ca 0x2d84105802104ea 0x4415e802f03f6 0x182434a80088477)) (q (w 0x7dc1478373106e 0x82c0ff801106ae 0xaf401784f903f6 0x31e43f7423b8476) (w 0x4401780210476 0xbe15e81fb0416 0x237c0fdcb8516c1 0xf8408582fb05fe)))) (q (q (q (w 0xbc00180110036 0xe0c2638a288477 0x11cc193883f01fe 0x17ac2208a3311be) (w 0x4400d83e106ae 0x13e40178003069a 0x1c9411d87870a3e 0x2f2a07fc1c10142)) (q (w 0xf8417d88df170a 0xbc00180110036 0x1a1c67e849884b3 0x96407481810c62) (w 0x704050872501fe 0x1e4400d806d0042 0x1b611d87190da2 0x2d8c18c80e919d5))) (q (q (w 0x1c9421580a1161e 0x841a6801b07c2 0x1b40b28b6103f2 0x45c0f340ff8022) (w 0x2ff40ff81f71782 0xbc07f823d0542 0x1b40b2834d04be 0xdbc42240ff8022)) (q (w 0x8f40e581ff0642 0x97c0b2802110a2 0x70601781430022 0x704215814d16c5) (w 0x1b40b28b6101fe 0x84008801b07c2 0xaac0cf8a6280db 0x44010801b07c2))))) (q (q (q (q (w 0x7fc14d884481ff 0x1b4008816501fe 0x1f1c076887e81ff 0x15c13380b90e42) (w 0x5740fb85b504e6 0x2d840ff82e50a06 0x1ec07f80030042 0x7645508373005e)) (q (w 0x4414d837903be 0x8e41b0405780da 0x76402b887b04ee 0xa6c03d837306f2) (w 0x3fc036802f0042 0x27441a086fe80af 0xa9415b80e903b2 0x4417c82ff0636))) (q (q (w 0x23320a6c7430146 0x8544ae81f303e2 0x1c940508785029a 0xd3403680ff00ae) (w 0x8601780030042 0x9bc11182e502b9 0xc5b0895d04e2 0x8ec23b89a480af)) (q (w 0xdd41bc80570636 0x44010819904be 0xe7a010c02f069a 0x158c0e6828f1386) (w 0xbe417f82bd0e0e 0x834227402f8042 0x861a68021005e 0x28142ac814f0b11)))) (q (q (q (w 0x8407d837d0746 0xe2c4fe402f8022 0xa041b988ad0fce 0x42c22f87151892) (w 0x178c22a802f0706 0x304400d82631442 0x97c0cc816503f2 0x2bbc0d082fb01d2)) (q (w 0xbe008802101f6 0x5940108aa310b5 0x28401740578022 0x2cca017c0570e4a) (w 0x15e00489ad0596 0x1614055847703cd 0x157c440883704ba 0x1c9414e837910b6))) (q (q (w 0x1b6010801101c2 0xbec0708c1b0e49 0xbec08b81e700f6 0x216c07d836118d2) (w 0x384392829d06f2 0x1b40108011005e 0xd3c04c81f680f7 0xf845a3807b1af2)) (q (w 0x1c9442d855f0036 0x1ee036802101c2 0xfc4f884210171 0x45c13381e70486) (w 0x7dc634834f05f6 0x9f413d88990416 0x216c2af806d00f6 0x384392829d06f2))))))) (q (q (q (q (q (q (w 0xfe0088021005e 0x20dc0fb8c690571 0x71c468885b0abe 0x1c9414e8379007e) (w 0x4407d802f01c2 0x1a7c02b406d8042 0x16144de8ab9085a 0xbec63481f704ba)) (q (w 0x2d1c0c481870112 0x73c0e388d100da 0x319442d8379007e 0x384392855f053a) (w 0x3ec00d83e1005e 0x4423780110042 0x6e2b28b988023 0x8637380ef0e5d))) (q (q (w 0x1d2a017ccff02e5 0x1b2a01fc6e1061a 0x1b1436386d914fe 0x1c7c53f870e80af) (w 0x1cfa036c7130e1a 0x1ee38887610256 0x1d5a044ca070bfd 0x5fa04cc7471112)) (q (w 0x252a050c4070242 0x252a055c4791612 0x269a070c47904ba 0x235c02b40fb85de) (w 0xcfc37440ff8d9a 0x4861988438822f 0x5361988cfd0bb9 0x1c3c38d828d0d7d)))) (q (q (q (w 0x45c398406d80da 0x53e2948714822f 0x1da20b9c4ad0edd 0xd620cfc71b00ee) (w 0x5cc3b041a18b76 0x7062b2872482e7 0x15c20e5c1c50ae9 0x1c8452f41cd993e)) (q (w 0x6d436641d988a6 0x6de0db86ff0ea6 0x77e3ac83fd0e9d 0x4e20f3c3fd0e91) (w 0xfec19c41398532 0x27a0f8c4eb09de 0x15741c388d31246 0x76e0ed88f4842b))) (q (q (w 0x17c211dc5e10b4d 0x2f74392423d8002 0x9665a687928487 0x1d4212dc12b0ee9) (w 0x5c212ec6e70606 0xa242b740c7818e 0x99e2b7879084bf 0x2ce2138c6091439)) (q (w 0xf5405f4275800a 0xbc4398428f96da 0x192c00888f104d6 0x18cc31a87530cae) (w 0xa2c0358d0d02de 0x1e143c086ff0e2a 0x1e7214cc0a3033a 0x18c42048687162e))))) (q (q (q (q (w 0x1ac08f8d0d1282 0x49c310429d8e32 0xd4029826b0302 0x2944a088350c72) (w 0x1ac34885450a86 0x1c2c26f828b144a 0xa74382853d0de6 0xd6051819d0532)) (q (w 0x1bfa029c1a90529 0x2a2447d40a38362 0x49e4a98150814b 0x17f45b682230469) (w 0x1b1c1f58304833b 0x6a41f586ba846b 0x1d5a11ac235034a 0xc040ad42998022))) (q (q (w 0x82214ec0110332 0x15844b7429f820e 0xa1c035800e8543 0x1e3c19d870080d7) (w 0xaae41e8790854b 0xaf61508d7709f5 0xc4c983990891 0x24da108c2bd0422)) (q (w 0x202215ec9a70f4a 0x2f438c42e18006 0x5c415b88a50306 0x3c40ab80e505fa) (w 0x291427c894b0196 0xf3c1e8829d0e4a 0x740f583af076e 0x23fc03480910126)))) (q (q (q (w 0x27c423b8473086a 0x2b4c5418aa912c2 0x141f0810d11f2 0x157423782110022) (w 0x55e20689f0817b 0x7ec17d40bd817a 0x84408688f905fe 0x13143024171817a)) (q (w 0x2b1c4f885510696 0x4342248c1118f2 0x303c0b2896901ea 0x2f41088005040a) (w 0x2c41f940f582e2 0x4341c788a1004e 0x1594049820b04fa 0x9e07a80bd08de))) (q (q (w 0xd72049c10d11f1 0xfb2044c6030112 0x4409140b196fa 0x16431d804e817b) (w 0x3d603e89530772 0x63a0b8cacb0e49 0x2f5a0c1c12f00f2 0x28043ab418f8ab6)) (q (w 0x22ba0d6c77f035a 0x6b400cc0191a06 0x12240008a130f2e 0x11a423b847308de) (w 0x1e4c660852b0502 0x1dd20d6c3e10ba6 0x174c3c981ad031e 0x662958018835b)))))) (q (q (q (q (q (w 0x643a781bf1401 0x7643b08a130ede 0x156c3b186e5031e 0x11a423b847308de) (w 0x27c200cc52b0502 0xa3c4f8418f946a 0x76200cc01903b3 0x1e4c0c78019035a)) (q (w 0x31aa00cccc10ba6 0x8641c141ad8662 0x1c844ac800083f7 0xba400c8ca6840b) (w 0x84622282c48033 0xbd42d184451479 0x24da13ec5b30bca 0x40c4a6429d81de))) (q (q (w 0xf642cc8009058b 0x182c048808b012a 0xb961c685610f92 0x10bc1ef82b30aa9) (w 0x22f403c803b13e2 0x17942f5823d062e 0x224a159c18908de 0x249c072881d0002)) (q (w 0x1fd44f885b70012 0x62c41782b30b4a 0x117c23484770312 0x20720c5c1030212) (w 0x9144e442b397a2 0x1d9a122c8a50f2e 0x249c12242e79aaa 0x16ac15981c7030a)))) (q (q (q (w 0x340c16785a50fea 0x2afc4f885050012 0x42422f846f0c16 0x11a4172818b0206) (w 0xc3c00c8cc1194a 0x61617485d30f26 0x1c942f185230555 0x14241d0827e8557)) (q (w 0x5740fa8d030aaa 0x244f882ab0406 0x40c08484610b1e 0x17ac11e86090316) (w 0x10bc0c285e5061e 0x11a4172846f0032 0x174c3c98ca51982 0x8ec28c420385d2))) (q (q (w 0x2d41408d208477 0x228c2f185230a66 0x133c27583f70d16 0x73c36a8059114a) (w 0x163c004820313e2 0x42423b847308de 0x11a4172818b0206 0xc3c00c8cc1194a)) (q (w 0x6142f585e505d2 0x1c1205ac5d30f26 0x7343ce87770cf6 0x1a44345861f1146) (w 0xa6c54e805b09de 0xadc05782cf0502 0x84c11d85230a66 0x17942f580b50a32))))) (q (q (q (q (w 0x6418781850c12 0x330423482e508de 0x117c2e98793194a 0xba4081810908c2) (w 0x18245788008815f 0x4bc09682cf0b46 0x2d60e38191032a 0x55422280d10b4d)) (q (w 0x6160c881950086 0x3440cb80691085 0x11942d38385059e 0xc3c2e9879305d2) (w 0x62e427800881a3 0x61e0c38af1145a 0x258c0aa815d0425 0x14842998187032e))) (q (q (w 0xb3c2d186090a32 0x2d40c2844508ba 0x19c4068415d8776 0xb940ae84ef0d0e) (w 0xc3c65280af08d2 0x174c3c98cc105d2 0x2d40c281cf00b6 0xb941dd846f061e)) (q (w 0x2bc00c8cc108d2 0xba42e98793194a 0xf7c056842e816b 0xc5c1a981630aaa) (w 0x6440ca837506f2 0x16ac2d98245038e 0x44f8846f016a 0xb9405780190776)))) (q (q (q (w 0xba46528cc108d2 0xf7a056c5d30f26 0xf7a05ac31714d2 0x65c03281550096) (w 0x17941a8404b816a 0x73c217804b0aaa 0x16dc54e8211030a 0x27c400080ad03ea)) (q (w 0x11bc00c830f0776 0x3294660846905ca 0xba42e98793015e 0x11942cc860a8097) (w 0x210a032c5070a0a 0xc3c5dc872505ce 0x163c2f140ad8ce2 0x3304057804b00ca))) (q (q (w 0x2d62e98793194a 0x144423285930bc5 0x12c03280b50c16 0x32942e98793015e) (w 0x49436d404b9982 0xbac12e83030626 0x1a44333861f06d2 0x22943ab84eb1112)) (q (w 0x2be346844a80cb 0x15ac14482af0ec1 0x148c05787d70a9a 0x2e8c2a08bdf0e4a) (w 0x16cc4a584790112 0xc3c00080650bca 0x330423b846f0032 0x174c3c9804b05d2)))))))) (q (q (q (q (q (q (w 0x11141624089994a 0x38c048808b0012 0xeec4148926815f 0x171205ac5eb0882) (w 0x2cd2068c2cf147a 0x13c343806f075e 0x944277805700a2 0x16c350832b06be)) (q (w 0x1540bb87250312 0x16dc0728ba3005e 0x643fa85a50b56 0x117c025847708de) (w 0x2402e812f01a2 0x22400081030212 0x11a405789f1016a 0x174c3c98ca51982))) (q (q (w 0x1c92017c2e9061e 0x20dc027805187ca 0x3940bb835f04a2 0x9ec0284055861e) (w 0x155415a83a107be 0x19c402a81f303ea 0x16c0c484ef0d0e 0x179436a80c3085e)) (q (w 0x174097802f0c12 0x6408481030012 0x224025847708de 0x2bc4f880b50002) (w 0x1e4c6528cc108d2 0x2b4343402f8ba6 0x16c18b84ef07be 0x1b540cb82b1085e)))) (q (q (q (w 0x2402e812f109e 0x11941c283930a2a 0x11bc00c86090b32 0x2d400080890096) (w 0x330423480af13e2 0xbc2e98793194a 0x1344176872680a3 0x1a44333883505ce)) (q (w 0x6402d86a109de 0x15e0e2818280ab 0x1a2c2a088a304cd 0x1a8402a84ef1296) (w 0x213c392805700b6 0x12c2378019025e 0x27c405a80010112 0x32946608469015e))) (q (q (w 0x15e01785d30f26 0x3840d089f303ed 0x27c405a80010112 0x1446608469015e) (w 0x241c984650b26 0x1e4c0178ca500ae 0x7144d140ad8ba6 0x2b45d1872500aa)) (q (w 0x12c23780510012 0x2bc02b802f0112 0x33044f880b508d2 0x1462e98793194a) (w 0x12c237822f00a9 0x27c405a8089025a 0x32946608469015e 0x174c3c9802f00a2))))) (q (q (q (q (w 0x11942838cc10af6 0x1e4c0178051088a 0x1b2202acca50ba6 0x1da4372874f1302) (w 0x1a1c333867107ce 0x20c02d84ef0d22 0x15439288c900d2 0x11941c285150a22)) (q (w 0xbc02b8051088a 0xc3c2e98793015e 0x11dc2378ca50032 0xbe0258cc108d2) (w 0xdb43ce828d0db1 0x14600c88cb134e 0x65c55d812d00c9 0xbd4025847708de))) (q (q (w 0x11140818cc1005e 0x1d5a02ac5d30f26 0x13bc348866700a2 0x154041805180b6) (w 0x111408182f5129a 0x329400c85d30f26 0x12c660847708de 0x640284055805e)) (q (w 0x20e04a80e280af 0x15a044c27d08f1 0x404480650b86 0x83c02a88c30106) (w 0x329418785d30f26 0x3304234847708de 0x156017804b05d2 0x263410984611175)))) (q (q (q (w 0x16a202bc1c50daa 0x17c222812d018e 0x1b544c689f10012 0x1940e280570c12) (w 0x32942e987930002 0xba4660847708de 0x15e02a802f0096 0x5040038103167d)) (q (w 0x1962f584411186 0x15a041c56107b1 0x15404180010112 0xbc652806508d2) (w 0x174c3c9830f1982 0x4044805105d2 0xbc02a80650106 0xc3c2e987930096))) (q (q (w 0x11dc2378ca50032 0x1dfc1748cc108d2 0x7ea017ccc108de 0x158c192404b871a) (w 0x156074819680a3 0x2202bc5a70f25 0x1964c686d5166e 0x22614588490931)) (q (w 0x12841d784a70d71 0x331424e4095894a 0x1ab431883af0d0e 0x25604a811d02fe) (w 0x2b629f804d0621 0x2d6a05ac20d13f5 0x31e61287070582 0x852068cc9306bd)))))) (q (q (q (q (q (w 0xadc61240e386fe 0x12a4255863681cb 0x55626389f08283 0xf9a0aecac50f25) (w 0x107463841638cee 0x17b43c94183899a 0x61e5458792830b 0x6262ae841707e1)) (q (w 0x1e4a0d0c5a90f25 0x73e2ad81c795be 0x252a0fdc7f50f25 0x9d43c942038002) (w 0x1afc0d286ba841f 0x6ec0d486dc8423 0xcc418941a98422 0x130c5bd42118256))) (q (q (w 0x10043b44213877a 0x8be2208792842b 0x1e4a11dc58b05a5 0x16dc3c9423d8bd6) (w 0x9462d08792848b 0x1e4a12ec5a50f25 0x167c3c942678fc2 0x9ee2cd879284eb)) (q (w 0x1e4a13ec58b05a1 0x10f43c9427f8bca 0xa3621f87928517 0x1e4a14dc4470f25) (w 0x165c3c942ab888a 0xace2c585f0855f 0x1e4a160c5b50f25 0xb2c3c942c5859a)))) (q (q (q (w 0xb362c5875a8597 0x1e4a167c8e10f25 0x251c3c942d19252 0xb964a5879285a7) (w 0x1e4a173c9890f25 0x11443c942eb8d56 0xbe6505879285e3 0x1e4a182c9bf0f25)) (q (w 0x230c3c9430f93ea 0xc5e2c588e28623 0x1e4a18cc6450f25 0x2b8c3c9431b875a) (w 0xc962c586248643 0x1e4a19cca9f0f25 0x2f5c3c9433f90be 0xd0e60787928683))) (q (q (w 0x1e4a1a6c6a70f25 0x27843c9434f97de 0xd4e2bd879286a3 0x1e4a1aac81b0f25) (w 0x11e43c943579886 0xd764b6879286b3 0x354a1b0c58b08b5 0x162c673436f8b16)) (q (w 0x57e0af879286e7 0x1e4a1bacbab0f25 0x162c43a43798b2a 0xe3e67587928717) (w 0x1e4a1cfc6950f25 0x162c32843a18bbe 0xe661cc8792875b 0x18f21ddc40b0f25))))) (q (q (q (q (w 0xe543c943d58b16 0x34e0698792872b 0x1e4a1eec58b0f3d 0x3b43c940018002) (w 0x5860b0879281db 0x1e4a10fc21f0f25 0xbd43c943df8afa 0xf96509879285eb)) (q (w 0x1e4a065c0cb0f25 0x162c53643e79a02 0xfee2c589d687d7 0x1e4a200c58b1489) (w 0x162c3c542df85be 0xb5616a8792880f 0x1e4a078c0f10f25 0x3843c942bf857e))) (q (q (w 0x2ae055879281c3 0x1e4a088c1110f25 0x2bc3c94205840a 0x102e5a48792815f) (w 0x1e4a20acbc90f25 0x35dc3c940c7818e 0x9c62c582708833 0x2b1a101c2030f25)) (q (w 0x14305831f004a 0x22944ab431f8212 0xd2c191441d8d7a 0xd5c19082af03ee) (w 0xa2c13988c10c12 0x474016877f083a 0x23c08481950332 0x10d4100820b0ac6)))) (q (w 0x51c00288e90802 0x11bc3c6402d967a 0xbfc2b1820b005a 0xb62b18ca70212) (w 0xb6016808f063d 0x2018c82 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666289266),(6,6125540257300004097690147737665578),(7,130868618266211813188427790),(8,1581239),(9,515043509127709532471063355532),(10,105563586043937),(11,12550856851),(12,16173719607),(13,932341891634380939),(15,109412078534791),(16,8043600154838469697559),(19,136903090692231),(20,693269393656551586287864389642),(21,8855419053355559501905),(22,102816082550919),(23,87415134281760),(26,623994323613861535828511416337),(27,139104865886439),(28,1040451924338589843),(31,9150422813657874776121),(37,8781690627161794871438),(40,1040455772025577647),(41,2398346971400487780369),(42,87421510336535),(43,1099002567986659442),(45,1080987069696835665),(48,626473225306158197038409457805),(49,614091105789558058893423739056),(50,87971601817745),(51,544755278406032920444406988938),(53,15975173127648921772049),(54,343044507118220237439298888728319677956126),(61,8043708259925788049435),(64,1040445877024596103),(65,8523413692131724148910),(68,279803768724034196522601160718),(73,115462613950599),(74,5071144682122309160996953009676302),(76,1135012671697158205),(78,1085468127255666827),(79,132505044336841),(80,86446239720617418101612558),(81,8264843959344669401113),(82,1013424278790725789),(83,127005875159086),(85,9335174018562608398450),(86,8043712770123626799246),(87,1040448076047966322),(88,8781645594464123216070),(89,7637740264971633303691),(90,8523238035801190350995),(94,100615918420001),(95,1121528813870252208),(96,29319845736432572427624479),(97,544757696257681158551681302668),(98,544757697290793403921059741836),(99,1085494516071653490),(101,102816619053134),(103,986402131606364295),(104,623997044324473749823011897524),(105,1126024162059640946),(106,12282232991),(108,517286689366230118061172669833153459150879),(112,1139547609687761010),(113,132505044328587),(114,127005875363891),(118,120960977551474),(120,1121520564311597170),(121,10268893322),(122,8781587041621451612299),(125,96718677547955176427749399),(126,100615985520787),(127,343044507239979073989135416893476788502544),(136,12282126450),(139,554652149332885408491537424398),(141,1121528813467697312),(144,37781330205429360616488985),(145,105563720744993),(147,8781587041618364645515),(148,2535585955985303143781221217329166),(152,138553901629564),(154,1040451924406165709),(156,1121528812326477993),(158,8080516178031825715357),(160,1747449987975569480),(164,986401580642582675),(166,623987670869231663152156336160),(167,8265069173412978876431),(168,932332544376094859),(169,123709286916303),(170,136904030511261),(171,136905372606671),(172,34155069282441135797829663),(173,1008911880251703329),(174,124259512238194),(175,6752228994339786801266),(176,846779546564911218),(177,1945599024791339022),(178,136901748514982),(180,309512515282083774287235506190),(182,96722588789153246367678496),(183,19647221500728248306376718),(184,71937949280102662244720686),(185,9298140911124588765262),(188,8781690634858644422807),(193,9187564039927443488925),(194,16845856882),(195,132506654826610),(196,1085491219147604110),(197,6457076582811557838982),(198,7121159369465101688971),(199,136905372786895),(205,864778000343957537),(206,75264524664630714949877934),(207,8855364983772758269967),(208,1126024165750882418),(211,1364634672860545038),(212,711652313672458273),(213,8781690634856765464745),(214,86745039536134485736423450),(219,1008911880117420065),(220,71938761044959085263569035),(224,16040714286),(227,16980492402),(229,824246153520488583),(230,13577731441902855397424),(231,139104396042354),(232,1013423729169129617),(233,1008911879848984609),(234,1878120897555611674),(236,136905372786864),(237,15100780689),(238,12282405011),(239,8855365002463449587776),(240,139103321661585),(241,9298244507668504617117),(242,1085463729074856075),(243,8855274878243026100282),(247,218256548134952),(248,15054128499941815476256),(253,9335178538107167719538),(254,824246153520504977),(256,102816082550939),(257,9335174027361251868786),(258,127008425853042),(260,932332544376094855),(263,1035941174060408946),(264,94905288935630121780789279),(265,8080619774019407945867),(266,8855364976076176875535),(267,69520872399639044158505094),(268,1071970524526592142),(269,1121528813870252205),(270,1008911880251736097),(271,6936818041063652671602),(272,36271648864106050285371436),(274,34155733216595806089519118),(275,8080520683831348682891),(277,100617461899378),(278,139104396042427),(279,14698569842),(280,139102919499930),(282,72846082531392026856136735),(283,102815948431406),(285,837768498751094899),(286,16846119026),(287,7383589410300383460056998363881504),(289,824246152782233646),(290,136905640812658),(291,1950076232918024206),(292,1121523315976364201),(294,9298276025712023183453),(295,9187491964187235811361),(296,1126034062429536370),(297,1040432129975246986),(299,8855301943827094438029),(300,1139547610761625714),(301,119850727104539),(302,1126034061355532402),(303,13577312604387119996975),(304,71333560175304735051579531),(306,1059696320886729280101571313679),(307,842271545871089778),(308,4169401053257620783118),(312,1130530513351917683),(314,124808731189362),(316,100616522227758),(317,138003944464498),(318,819754100241612915),(319,16980598898),(325,14295916658),(326,117112149532786),(327,1121528813870227632),(328,98967926202513),(330,19647258389713345988214801),(331,127005875298350),(332,1499200),(333,120410684416114),(334,86441553675610017862246425),(335,932345738851205255),(336,1040455772629557383),(337,34155733428273785071722518),(338,9298194926832661831741),(339,131957033328807),(341,14161174642),(344,1080969475564880016),(345,1135045109437907059),(348,12282380447),(349,9224362949183414616198),(350,309512515282083774287235506198),(351,1040445325658185842),(352,136905641074802),(353,990912328102273183),(354,102816350888050),(356,1085484072322023622),(357,100617327632498),(358,136352327688256),(359,120410080493682),(360,1017928977057505394),(361,15973441650),(362,842273745229897842),(364,864778000343892001),(365,16779190318),(367,986386186137419890),(368,932347389729431687),(370,1139547610761887858),(371,100615985455218),(373,1126024166489366642),(376,1126024165952209010),(378,1139547610090717298),(379,932356186829086859),(380,139104932814962),(384,932345738918355079),(386,137454121820274),(387,1116998272919207993),(391,990912325082046578),(392,8338914711901907861618),(394,1414190210337841178),(395,569508639874179046496250413171),(396,9335174021861613166706),(397,1121520564580032626),(398,1035948324644380819),(402,569508639874179046496250486899),(403,1126020867820241035),(404,8154397743114857177230),(410,8080610766818475344011),(411,1842040971433844776),(412,846779544618819698),(414,9334894775044343546003),(415,1139547610090455154),(416,15973703794),(417,102816619225202),(418,842273746303803527),(422,1099002566443196530),(423,846779546565165170),(424,102816619479154),(425,139104932921458),(426,120406859235442),(428,1139547609687883890),(430,9224493557419087405170),(432,16644882547),(434,86441110935733452277014553),(435,27506087995559712257204238),(437,309520072249192106574746091552),(439,126457662562382),(440,14508844018487257410519054),(441,136353267212366),(442,9335174029561080111218),(443,708167596529302768272017711126),(444,9187555036027126440050),(445,224306009833544),(452,1121523315976560841),(453,837770147750289523),(455,102816619348082),(458,9334894775044410531954),(460,8523328107793133781106),(461,1071970524325290126),(462,76171514199764864320585902),(463,1126024163938689138),(464,1017933924591100018),(466,126457663119507),(467,8781636581767242834059),(468,986375740105891990),(469,9224358427989453955211),(470,569516195771272647961903939699),(472,1071952929722081295),(473,1126006022265364637),(474,7018003428641322255550518705471498),(477,1013424829016227954),(479,9298140900131283918875),(480,9224362949183415107788),(481,9335038906177552965786),(482,100616455315591),(484,127005875363993),(485,115462009774215),(486,127008425763018),(490,69521278336081311319507059),(492,71939609680762567619166382),(493,100616656707630),(494,16644489331),(495,842273747041992818),(498,76473745654662473360932978),(499,1121528813870030962),(500,23879015370781403396653070),(501,1135044010865754227),(509,75564763627946491797192819),(512,119860928594035),(515,127007485902963),(517,9298285049411066806386),(520,34155991687194967395319822),(521,1135039611141693582),(522,824250001945419890),(524,127008291545202),(529,1581209),(531,132505379938449),(536,1008923428546789520),(570,1671321),(573,16040910894),(574,16711778457),(575,136904298963101),(576,9335178538109181067445),(578,12323505958480165519374),(584,1085494517749383337),(586,111527207249060129654824974),(587,23878683261842879380979743),(589,986376289995858059),(601,837770148085809267),(602,614090803816416128956676489358),(604,123709890977992),(605,8302021236950171861131),(606,36574175444396339576037408),(608,139103053766856),(609,121510733349021),(612,1139531116342124698),(618,619036518643388704525888225426),(620,11806208973589243486237),(627,8855419042361449373723),(628,4422025854440556377974452540137486),(646,4169432588351288246304),(649,932333094467510411),(653,1080987069898653840),(659,279807093454649707523289243680),(662,1135039612752502985),(666,1071950180943773742),(675,911220587444230069240163860512),(676,1013430875927601309),(679,75264524673627467636146349),(681,914318695957930123),(692,123158187483167),(698,824246703410520199),(699,824246703410618513),(704,9298244511517264969869),(705,6752228994339652624518),(718,71937949280123555516113068),(726,1040445324047597707),(727,85772108046369),(728,1139534414742790297),(739,4169432588349073522705),(740,824254949747802251),(747,1837534626316075062),(761,824246153520562329),(765,1491059),(766,1121528813870399654),(771,69822218374790119299367046),(774,213856219643910),(779,15089576277628300705802),(780,224853617901608),(782,1884275),(789,3547417),(792,3383583),(796,3547423),(799,127007485771918),(800,102815008776326),(803,37783396411922745173434400),(805,3481903),(807,27506161805062804009533446),(810,3383611),(811,3416379),(813,1585335794821455904),(814,436892596644823057),(819,3547457),(820,623996742093050392255105949896),(821,1076466426364403866),(822,5050916748228279694518374927663136),(823,34154552733070276633559054),(824,3383631),(825,3481935),(830,2842945),(832,3514715),(834,126455515504777),(848,1080969473349263407),(849,1139531116342493384),(855,16779190503),(856,1040451374650351820),(858,3416445),(859,1044962122311065775),(874,87421711687819),(879,126456052252696),(890,136351656935452),(916,136351925583930),(921,15436529779),(966,16644882614),(978,2629919),(980,1558330689396105298),(983,932357836364963985),(984,1292568830941724704),(985,8264979067335235330075),(986,106115489931431),(987,3383599),(988,1585320400517603359),(990,1035943376842055703),(992,8855148803293056737310),(994,75565981279711082828652678),(996,1071973273439879310),(997,116562259992721),(998,954876934080757899),(999,1085487920612253835),(1001,100617059221639),(1002,11806425149669892284448),(1005,10551947470165694996494),(1006,86441775180659589822799886),(1007,1008911880251637793),(1009,100615985512590),(1010,123709890470041),(1013,2398328957001978265617),(1016,19647258443765338347929626),(1019,19647258394216945615552526),(1020,842267148361449518),(1022,15791237168294584082458),(1023,87971601793177),(1024,3514721),(1025,2892097),(1026,1445708812874547232),(1029,1292586425543950368),(1031,120407060603014),(1032,102814874558598),(1033,3383643),(1034,240188176272882659873069162527),(1035,2580767),(1036,29319845686888028321480733),(1039,240188478504319548031469191208),(1040,127007553347786),(1041,1139531116141191322),(1043,1013430876330262681),(1045,120407194820742),(1048,136353267761230),(1050,3547439),(1052,3514655),(1061,3579082717203525926944),(1062,9224358440635716550794),(1063,788217356300238987),(1065,932341340804694166),(1066,136352328237120),(1067,136354475720800),(1068,16778911919),(1070,76170370064718250629636177),(1073,16980492507),(1074,19647258394225192422604814),(1075,120407261962387),(1078,86871082803233),(1079,9298244511517264969932),(1080,15973703867),(1084,589327468599550683531280171168),(1086,8523413689381267292294),(1091,1040432130981970062),(1093,8486340029205837258813),(1094,19647110820264355939139598),(1096,14508844000472858901004302),(1101,8486340030308973068315),(1104,72544330835976965502140558),(1105,3481969),(1106,1135030266030686301),(1107,1080987070167130256),(1109,71939129979843309844152458),(1115,932332543839166602),(1116,2031809),(1119,9224214307853307166858),(1122,113810124955694),(1124,8781487944834846146698),(1125,83567246254135),(1127,986402128519151755),(1129,132505379938511),(1130,932341341543014542),(1133,1126002723126460459),(1135,1035943376841785478),(1138,127007486197902),(1139,76473782584190413452181704),(1140,14094229639),(1142,11584825526706189361181),(1146,1843404),(1150,100616455241779),(1153,1135043461982617789),(1156,97019654687312215718232095),(1162,16175194339),(1164,1139548160517701693),(1167,14094508182),(1168,157786428899360),(1170,131956831314032),(1171,1126020317460406426),(1174,27808651491856696322809878),(1176,4462655056206179551408873255616652),(1178,4169401060405050687502),(1179,10551947470165694996502),(1181,123705595469969),(1182,39548995546995263852230228404205830286),(1183,3579028655864109285398),(1184,3579028655864109285390),(1185,123709756661963),(1186,10551803340134145040406),(1188,83566574952471),(1190,127007687565462),(1191,12765709902292852490266),(1192,589322330480304826479761670288),(1193,1071971074416271499),(1195,3579082731498653351962),(1196,1040453024588890319),(1197,106114214789265),(1201,981886983818403975),(1205,106390084321065885076029457),(1208,1080992019110232231),(1210,74961665912330613857763511),(1212,87420973490319),(1214,87971601760395),(1217,34155069322960886986653713),(1218,702645114417717281),(1219,100617260621971),(1221,9298280541963484373200),(1222,87971601719431),(1225,12282159242),(1228,100059920670745),(1230,127007687368839),(1235,11806479192865622130720),(1236,123158188507169),(1237,123158188392481),(1238,14161469587),(1241,1071984270166999079),(1242,1085466478122434705),(1243,132503232192657),(1245,132506655146185),(1248,1843393),(1257,123707340349585),(1260,309514329630138465305336471574),(1261,1085491220020101280),(1263,132506252443808),(1267,15348200029416728420384),(1269,9335178535360469369037),(1270,127005875232903),(1271,48362899542837422411882630),(1272,2040012),(1275,11806479192865622065184),(1276,139104932921525),(1279,95662813470735),(1280,37782510941170765541015584),(1282,138554640228553),(1284,100617260425262),(1295,932325396946477190),(1307,9298280541962209190092),(1309,1117024664487215311),(1316,1080995317645164591),(1321,132505782575305),(1323,16980492475),(1324,1139547610493059240),(1328,9261387053816065310918),(1336,824246703410585742),(1337,932333094467453073),(1341,136353335009462),(1343,309514329630138468605683433504),(1344,589325352868681384936845983882),(1346,851283145454321821),(1347,1842004685268148230),(1353,309514329630133965006056054801),(1356,193528878342176),(1357,1013430876330262673),(1358,106115020087453),(1365,1139531116342476954),(1366,15975704609030874193934),(1368,8781636582866754781323),(1369,113811198722191),(1370,1657454962584191024),(1376,8781487944834846253198),(1379,1130512370671730834),(1382,127005875363990),(1384,11806208973588706598929),(1386,102815075917971),(1387,127008761307302),(1394,95665095450673),(1395,106113677910032),(1396,594283158208386356740013293710),(1401,986391685037899935),(1413,1859699),(1415,927828394320977935),(1421,7600923336362504347663),(1425,824256598612434990),(1435,87971601817747),(1438,96217939001479),(1439,75566387108080154683031690),(1440,510083890325488161882828259462),(1442,136354475909272),(1443,12282093703),(1458,932325396946477194),(1459,12987016787981905813536),(1466,8043694749126906568850),(1467,16779108559),(1468,1013423729169260689),(1478,1071953480082833547),(1489,16779108527),(1490,8855364996965891448886),(1491,1585329197751590944),(1492,15101305051),(1503,16175194158),(1506,824246703410618515),(1510,7084252339176946802713),(1516,824246703410593945),(1522,1121523862846480534),(1526,12282380441),(1530,15101304989),(1531,1040455772025438313),(1539,75564763632450092364177562),(1540,6899906541816393212058),(1544,842273747176317063),(1546,2031731),(1554,127005875388591),(1558,127005875363999),(1562,100617462005907),(1570,11806425149670160719904),(1571,11806208974138932191257),(1586,16779190447),(1591,14020088509750865256508),(1594,950361788171845811),(1599,9335174029561080225960),(1601,86441553765684210439553055),(1603,102816619585650),(1607,1071953479478657070),(1608,8892402614602286325936),(1609,1121528813870096557),(1612,10551893420373096783894),(1613,139104933027954),(1616,16712106089),(1617,126457663111246),(1618,1884215),(1619,1884342),(1620,126458871070816),(1621,279807093454708262015361998880),(1624,8265136755452319170704),(1628,279803768724178326555694850080),(1629,126456052187152),(1630,136354073067610),(1631,138555109589116),(1632,2031671),(1633,2031798),(1639,79169199677487),(1643,1022417731935420554),(1646,136349106462736),(1652,1491065),(1656,131945757810735),(1657,131947905556559),(1658,131955220553809),(1662,138553095626845),(1668,9335174030110903369933),(1685,7600896314764337471503),(1687,2031846),(1689,10551974491763392094230),(1694,8892402629995583348912),(1701,136355549462640),(1707,15435620391),(1725,86867928424473),(1727,869293695404581009),(1730,1035943376842055830),(1738,1076488419550060727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559922 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39a105c22f1099 0x46422b816705c6 0xb1419c82ab01ae 0x2406bc10315aa) (w 0x39e100802d0ba6 0x1cd405a861d071d 0xb407380090206 0x17245d18ca6805b)) (q (w 0x61205ac201005a 0x172439a80b50ba6 0x213a016c02d0402 0x2cf40c540b5825e) (w 0x40e2b184b481cf 0x3c208cc46117c9 0x15b20b3c3e709f2 0x31fa0c5c56f0442))) (q (q (w 0x174413f41f383e6 0xbfc2fd42018f0e 0x1824100852108c2 0x1c92100c27f1616) (w 0xf5c061408f811e 0x9541af42218706 0xaae4c2875684e7 0x1c92157c12f0321)) (q (w 0x8e400d42c58526 0xc7e2a58d3c85c7 0xc8659b898d0011 0x1d4a051c1bf0145) (w 0x28e37680a3179a 0xa2433188a30ad9 0x3341aa41bf988a 0x8f4188815d01a6)))) (q (q (q (w 0x34e5858a3a819b 0x1e0a041c0830e65 0x4343e9424d849a 0xc8e2538b668623) (w 0x38e07187cd0591 0xb2603e87cb07dd 0xce636380350e79 0xd2e230846b0f91)) (q (w 0x1c9202bc4f900ad 0x30440b2427784ee 0xd7e1dc89f086af 0x27c21f3c27f1745) (w 0xfbe64d827f13d6 0x60220ec32f11d9 0x199c31c836d0762 0xe3423387c886db))) (q (q (w 0x138c1e043b18ac2 0x109607586168843 0xfba215ca85043d 0x14cc1f543ef8002) (w 0x4c12a82ac885b 0xab61a188108027 0xd0e3ab81a50dd9 0x2cfa217c7b102fd)) (q (w 0x10e61d28443020a 0x6941b287a5188d 0x10fe03f8196887b 0x1c3a220c1c50aed) (w 0x6a437186c70346 0x1b63e0806c8347 0x2d020d4c1050071 0x4b4003800503fa))))) (q (q (q (q (w 0x309439241fd8202 0xb601687248887 0x22222c2930a9d 0xe7c00444478742) (w 0x17442ea823d0e6a 0x112e61a84b28893 0xfb403e88f50a35 0x1584455444f87ea)) (q (w 0x11dc51d445191ca 0x34cc40b841c88ab 0x115e40087fc883b 0x269a20ac20d0829) (w 0x35a22dc4ad100a 0x209a06bc13f0ba6 0x139c090446b8fca 0x75c23541218e92))) (q (q (w 0x19e06f806683af 0xdd419f850906a5 0x7ee13f81fa81bf 0xf7a06fc0df05f9) (w 0x6145d142ad855a 0x2f60bd80bc86eb 0x12a08dc1830235 0x10044a6404b8ac2)) (q (w 0x233c22f84a48307 0xb3a235c3bd028a 0xdf447a4479877a 0x138c17a8d2e8907) (w 0xe6c2b084f90906 0x10c1de837d06fe 0x8bc003813b09aa 0x11ac1f080cb08f2)))) (q (q (q (w 0x31143ce4483847a 0x197c35985f50ebe 0xadc3a383130caa 0x1c9412881a10b56) (w 0x254c19a84f90aba 0x48c01e811d07a6 0x11ac00384d5094e 0x120c3518099047a)) (q (w 0x32c008822f077a 0x68623c813b07c2 0x6841c184f905d5 0x1c09d84d50906) (w 0xf840658479045e 0x1d4a0d0c23d08d6 0x200432f84ed02da 0x1d1c18986590caa))) (q (q (w 0x129c091811d0f22 0x4435180990972 0x116412e82b707ee 0x15841f883d30706) (w 0x120c1de80430342 0x32c003813b09aa 0x11e4117846b07c2 0xa543ab42eb847a)) (q (w 0x1f3c22cc7190da2 0x684443872505d6 0x48c24186a30132 0x12409d8043045e) (w 0x32c2358479023a 0x441de83e1047a 0x38c2268ab08343 0xb62071c55d071a)))))) (q (q (q (q (q (w 0xcd211ac7df046a 0xe0c46983ad00ba 0xc109845f0876 0x27e1de809f0342) (w 0x226c04680530e49 0xef41d383f10e2e 0x1e3c198809f02ae 0xd843a287550d9e)) (q (w 0x1f3c0d080110ba2 0x157443880e30aba 0xef4472861c80a7 0x1c6204fc1a10086) (w 0x38e05e81990326 0x38c03e808b05b1 0x11bc38e40e38022 0x1afc38685cb006a))) (q (q (w 0x1d2c0b78708806b 0x11bc16685cb19ba 0x128a0abc1a10022 0x7e41c683cd04e2) (w 0x6841de88650c3a 0x1a8401a81570672 0x1f4045808d0e4a 0x38c02981a100d2)) (q (w 0xd60088099013e 0x1b3c38b889b0529 0x1d5c2e888e50fc6 0x2e320abc0110132) (w 0x40c1248239056a 0x40e0088887041a 0x5be008838b0569 0x16744b8811906c1)))) (q (q (q (w 0x9c611c816f171a 0x13c46a82570035 0xbdc1cd810304e2 0x2c2c00883bd0aca) (w 0x55c392401b8342 0x14c0d083bd0036 0x6e04f803501c6 0x13e01a83bd11c9)) (q (w 0x1294071c45f062d 0xef400380030c12 0x114c24f41038342 0xfc43e581578876) (w 0xd41de804f0206 0x55a027c01b013e 0x1ebc1cd8383077a 0xd400d804f0aca))) (q (q (w 0x84a00dc3bd013e 0x159417b839b08ba 0xd600d83bd011a 0x84c1be8387089d) (w 0xe8c1f6404f877a 0x13c22f83ac813f 0x4ec0d080030206 0x5d416e823a82af)) (q (w 0x2c2c22a81eb05f6 0x22c226815308be 0x2084027807d0076 0x55c2b088e5079a) (w 0x1c00d813b006a 0x14c0d08011077a 0x128c1e6861c8037 0x6c0a583bd0bde))))) (q (q (q (q (w 0x27c41b0401b8342 0x52c41184a3079a 0x6c2f381a1077a 0xf0c081809e806b) (w 0x128c11883cd0982 0xd400d85e7077a 0xe1c1d18328809f 0x38c24e40538982)) (q (w 0x1c00188e500a6 0x6c2f381a1077a 0x21640278043006a 0x85a00dc01b0bce) (w 0xef4472801b0092 0xb3a01ac08d0006 0xef447280350e66 0x1cca01ac01b011a))) (q (q (w 0x2c2c0414049879a 0xb3c01a801b0876 0x12424f4035877a 0x6c1de82cf006a) (w 0x13e439980cc806b 0x239401a814b0036 0x6e01a8043077a 0xd611e822f0941)) (q (w 0x10e27c82751339 0x9aa024c43506cd 0x15c428084ff034e 0x4bc04c404f892a) (w 0x232439240538286 0xccc18a85f680fb 0x27e650850c8107 0x1f6a066c3fd0129)))) (q (q (q (w 0x22071c4ad1016 0x1a1c5d340398072 0x52e15484908207 0x15c20abc0e9014d) (w 0x686144800f0d52 0x69e2958be507d5 0x84e3a8812b0e79 0x6644ad8a9d1afd)) (q (w 0x6f436881b30e06 0x6ce3bf86ed1af6 0x6ca0dec46f1981 0x107c47a41b39382) (w 0x119c5fa80c2842f 0x8c61a5863e8187 0x26ac0d9c4230365 0x119203fc07f08e2))) (q (q (w 0x1fc0ca42578802 0x1b4203fc1090332 0x263437687570376 0x1fe03f81b30332) (w 0x26a2138c1db0345 0xaa623882958366 0x9c40cd42d980fe 0x1fc0d982d902b6)) (q (w 0x9c20cdc00900ff 0x9c614a81b30552 0x9c613881b30245 0x1fc47a84bb0011) (w 0x1fc415819910ce 0xb6603f882a8553 0x66e0cc88670335 0xbae0cc87ff0b5d))))))) (q (q (q (q (q (q (w 0x1bb40d7849b0d8d 0xbac37c80090ffe 0x664433807f0366 0x152411080a4835f) (w 0xb640d787ff097e 0x2960cc82a90876 0xea20cdc19b04e1 0x126c0e941af81f2)) (q (w 0x6cc0cd81af0332 0x27ba0cdc271014a 0x66c05181b701f2 0x664433807f0366) (w 0x9c44158271014a 0x6cc00a40a580fe 0x66403240158efe 0x8a40184065802a))) (q (q (w 0x2cda018c0b70176 0xabc03f80090332 0x6cc0e980f90332 0x30a00ac01500ca) (w 0x24238812f00ba 0x17603f8199166e 0x1960d984710555 0x54032805d11e9)) (q (w 0x66400084f680bb 0x1c0c0d882cc80cb 0x11bc0cc81b3166e 0x1bb403f80650012) (w 0xf44018406588e2 0x1fc0cc846d11ea 0x11c4032808503a2 0x17400a80a5042e)))) (q (q (q (w 0x17410b801480cb 0x23d402c8030814b 0x1e403f847108da 0x17403280a50332) (w 0x76c0914015802a 0x68a018c0150366 0x6cc00a803108e2 0x560d980151352)) (q (w 0x1c92018c2c100ad 0xa443924057810e 0x1b540e2832080b3 0x2041c88a8080bb) (w 0x1dc04a40658006 0x2062b1834080ff 0x4439a85d3194e 0xebc4108766814b))) (q (q (w 0x276449683f707fa 0x6438c879101de 0x1d1c3cb8cfd005e 0x329c2b182d3038e) (w 0x5405287750ba6 0x108c37680110e6a 0x33f41e782e4814b 0x129c1fb81351042)) (q (w 0x18c434384eb09de 0x2bc38c80ef0302 0x8641ec80691616 0x541c689f108d2) (w 0x108c37680110e6a 0x2de0088ca7014a 0x4405b8561194d 0x2ee49389f0816f))))) (q (q (q (q (w 0x18e41b28719028e 0x8bc3c88ba70d22 0x542e98ca70d5e 0x108c37680110e6a) (w 0x2dc3b380a50e4a 0x1fc38c40c38bde 0x8bc3c883fd005e 0x1d1c2e98019047a)) (q (w 0x4439a80150186 0x29439280b70ece 0x1c9400a82a280ff 0x3bc05b8767014a) (w 0x108c37680110e6a 0x640c387468187 0x3e665387350ba6 0x236c13641878022))) (q (q (w 0x174c0c282ed06f2 0xe5c005864e8337 0x44c08a80dd01b6 0x1bb424289350336) (w 0x329c05287250846 0x1a44315883505a6 0x12bc27686870ce2 0x1c640c283b30e06)) (q (w 0x4439a85d30186 0x1e441fe80150eea 0x2dc3b3807f030e 0x1bc57381928017) (w 0x294392800b00d2 0x30c38c80b70ece 0xf2a005c1870f22 0x50c2468009086a)))) (q (q (q (w 0x329c288800b023a 0x1a1c40980d705a6 0xecc38184af09da 0x174c0618719030a) (w 0x543ba80110e6a 0x1fc0c3879107fa 0x171a005c0b70ece 0x65c368801d17ee)) (q (w 0x10d44ab811d087e 0x54084839308ca 0x2241768028803b 0x6340cb86d100d2) (w 0x29439284230dda 0x4439a80c30e32 0x12bc27686910c56 0x1e441fe80150eea))) (q (q (w 0xf1c05b8767030e 0xa6019807f13e2 0x147419587b503ed 0x16ac2f08c6f0cd6) (w 0x118417a82510f2e 0x240a1802908be 0x1c94005831b003a 0x35c1698ca7014a)) (q (w 0x12bc27686890d6a 0x1c640c283b30e06 0x4439a85d30186 0x1e441fe80150eea) (w 0x2dc3b3807f030e 0x1b4403480888017 0x540a1818d00aa 0xa607480a50e4a)))))) (q (q (q (q (q (w 0x9d44ab811d117d 0xe4c00e8465086a 0x3a417980290012 0x29439280150016) (w 0x1c0c25780d7194e 0x30c38c81850766 0x1cd42e981870f22 0x2e03f87750022)) (q (w 0x1c64005802f0e8d 0x540c387910186 0x4466180110e6a 0x76401816c8017) (w 0xa62158349043d 0x9aa02ac7b30ee1 0x5343ca407f99e2 0x1e5c3a3877f0eae))) (q (q (w 0x5ec4d480370113 0x2de0748acc814b 0x1bb2061c0c71985 0x1e5c0b4830d08e2) (w 0x1dc3ab8795039e 0x30543a380c30e4a 0x134c0f140c3814a 0x8d4091842909ee)) (q (w 0x2940bd80c30332 0x39410840a58eea 0x2dc49b86330cae 0x29605287668187) (w 0xe3403180a912a1 0x105c2ad83b115ae 0x36e400826481af 0x119c06b895913b5)))) (q (q (q (w 0x3bc37840d7882e 0x3763c1893f08ea 0x2404680ad110d 0x1244ba40ad85c2) (w 0xdf41c083af00d2 0xe34358882107e6 0x3a449f877e8093 0xfdc469828b129a)) (q (w 0x396095855b0092 0x25c4c9804305f9 0x18c0dc8cd70152 0xec429680d713be) (w 0xafc1c6855b082e 0xafc05680e5040a 0xdc052817b071a 0x2532021c747182a))) (q (q (w 0x1a41b3843501e6 0x2d141dc80d7875e 0xe34358882107e6 0x24fc15e878481cb) (w 0xa2c183894d01d2 0xfdc20688d308ea 0x396095855b01ca 0x1a41838281085d)) (q (w 0xec4296847100c6 0x215409580e5082e 0x29401b8c150e52 0x35c5a240378086) (w 0x1ac441081b907e6 0x1dd2021c38d02f6 0xafc0564037806e 0x5401b40a5871a))))) (q (q (q (q (w 0x2b625e8794806f 0x250206bc0370f21 0x228420480e580d2 0x1a42079c7830dae) (w 0x18c4081410986da 0x1d1c3bf89370227 0xff425e80a6822b 0x1e5408a80e90efe)) (q (w 0x2e9a08accc30ece 0x1de4373830d0212 0x2dc10685630792 0x32f401584bd0e4a) (w 0x4543b087790ee2 0x1e5a084c0d7006e 0x1d1c60a80c307ce 0x1bb42d88702822b))) (q (q (w 0xc34197879707ee 0x31143ca89f70a8e 0x45439282890faa 0x18d431888a30cbe) (w 0x35e3a3810901ae 0x35c6418157126d 0x35e3ba87670e8e 0x76c18384d90e11)) (q (w 0x6b432f8cbf03c2 0x330a084c7390c62 0x2d9436240d781ae 0xfdc20483f30372) (w 0xafc0528725097a 0x15843a58743071a 0xfdc25e877e822b 0x1e5405280490e4a)))) (q (q (q (w 0xdc0bd8791022a 0x12606b8561182a 0x22340fc80e90731 0x1c9401f866f0512) (w 0xec4052847100d2 0xa24186842e807f 0x11c403487250dda 0x4ac3ca83b1014a)) (q (w 0xdc0248791007e 0xfe3ba80d7182a 0x8c42288007021d 0x158404380650c7e) (w 0x1a411286c28093 0x352c07988a10b9e 0x1ce2032c85714f6 0xfdc20784bd01ba))) (q (q (w 0x19402487250086 0x352c2b0817b10ae 0x10e65e812b14f6 0x197c13f891906d1) (w 0x25643188cbf079e 0x54c3ed81691042 0x119c47a8069060e 0x1ca402183b108e2)) (q (w 0x35c60a8037197a 0x1bb201bc757007e 0x5ec091886d1276 0x1d5c01b8569034a) (w 0xc2430c81f0806f 0x10e1fb80e4807f 0x2322032c46305fd 0x2512043c887009a)))))))) (q (q (q (q (q (q (q (w 0x12dc566892101d2 0x6c0d4800881af 0x112c00440dd8542 0x3b464883c081cb) (w 0xa0434384eb094e 0x2543fb863107ee 0x31c39280771932 0x8bc2ad81cf0132)) (q (w 0x1d9c01b8c15047a 0x1a1c54c80ec81e7 0x5fc1f48631075e 0x474566872500ee) (w 0x3a4232838506aa 0x305401b822f01e6 0x8f463240f38ece 0x8f418782ba821f))) (q (q (w 0x3a44908c98822b 0x45425384c3123e 0x1dba0a6c22f133a 0xd426484a70c8e) (w 0x43c392814d101e 0x26743a3879501e6 0x1dfc60a8037045e 0x1dc679809481e7)) (q (w 0x8f4117810f8ece 0x305401b80810e4a 0x5ec4d4877f01e6 0x5362ad886281e7) (w 0x3ce3ca80f319d1 0x30540798419006d 0xb7c17e40f38eae 0x45426a89930596)))) (q (q (q (w 0x8bc4ce8ba9064e 0xdc60a80f3047a 0x8f4357411582f6 0x55e01b8c1502a7) (w 0xf720c3c561038d 0x11c44a4418d822a 0x260c36b810902fa 0x3b401a83af023a)) (q (w 0x33a46a587351752 0x45407988310e52 0x1d5c0ab8037031a 0x2ea44a180ec8213) (w 0x4240798037031a 0x2a6c0d14037802a 0x842079c19903ae 0x195440986b501b2))) (q (q (w 0x366198865f0cc2 0x2201bc0371a5d 0xe8400d822f0126 0x42611e82ba8127) (w 0x2408ac2e10e49 0x1574334818882af 0x5fa0bec4170826 0xefc32e41899242)) (q (w 0x6363c2876f0db2 0x7ac58780c509d1 0x324c14984770e4a 0xa0411189f903ee) (w 0xa3c68483d307ae 0x14ac0bd89f10702 0x66e01b85fd03f2 0x66c0d1c2b30c15))))) (q (q (q (q (w 0x29620cdcb0b0ab6 0x696295821b0296 0x6960d28469084d 0x229404c884b0efd) (w 0x66c0d281a28353 0x178a0cdc0370ab6 0x3140d441a3848a 0x262c0f581a301a2)) (q (w 0xe0405f82810b02 0x14ac0e7855b10de 0x2fe01b817b08ee 0x199c14089f70e8d) (w 0x1ee41c18691051e 0x10c43bf8a05031a 0x66c0e780bf07ee 0x68c0fb40bf806e))) (q (q (w 0x66c295821b0296 0x1dfa068c0bf006e 0x52e45280990cda 0x34421382c10bc5) (w 0xdc295819b017e 0x34658586b6817f 0x6360f78699047d 0x66e5d1820d0401)) (q (w 0xc2c184818d0315 0x10bc451865f0466 0xa2431a863106e2 0x1e0437687db07f2) (w 0x1d0c3b1877100aa 0x504275414f829e 0x200449b80eb0c1a 0x199403880730c62)))) (q (q (q (w 0x1ec372842f0cbe 0x101414487d50e7e 0x207a039c17b07fa 0x3ae3f8884b0466) (w 0xdec21b84a912ad 0xc24075832d0c32 0x1ec37280730616 0x100c20282890e7e)) (q (w 0xac3c8817b07fa 0x5ec0cd8725029e 0x11dc05f84fd0bb2 0x2502039c5fb006e) (w 0x1ee0bd84e7033e 0x1094006869d047d 0x34ac03b80710dca 0x97c16b824b001e))) (q (q (w 0x1ec14487d5188a 0x228c1bb89f1078e 0x1a2c33388350c72 0x11dc0bd87b90d22) (w 0x13f40cd87250efe 0xdc03985fb05d2 0x27fc094400d817e 0x1e743a483310186)) (q (w 0x3640b6407187fa 0x1cfc3b781730662 0xac03880738ed2 0x5b4484872480e3) (w 0x1e143c083310186 0x1ee3a187630ee2 0x36607180c313fd 0x24fa071c7770f3a)))))) (q (q (q (q (q (w 0x320a05bc12b016e 0x2de05b87250226 0x5b433288010f71 0x2dc3bd80eb8662) (w 0x1d8205bc74701c6 0x1ec03880b700e6 0x3605f800d0bf6 0x6fa038c1e70e7d)) (q (w 0x1504392832b1942 0x41018ba306b2 0x1ce3c8827f1936 0x29fa05bc0d90f2d) (w 0x1dba061c0c315ca 0x1d1c3c880c3016e 0x1dec0758776816f 0x1ec67a80b70e82))) (q (q (w 0xdc05f800d00e6 0x253c33e89a680f7 0x1f7449b83e305de 0x4ac1fe879d035a) (w 0x2e9401580710ece 0x116c17789d88057 0xac3a387350f2e 0x2fc006877500e6)) (q (w 0x363bf807b006e 0x7da015c3ef0f2d 0x1ce09c855f088a 0x20c01f407b82ce) (w 0x195c35a86870616 0x18cc31884770dda 0x1c9403b8c8302d2 0x1d9c256812b00f6)))) (q (q (q (w 0x20e074845680f7 0x1ec1fb89d909da 0xac19884ad08d2 0x3430e87470256) (w 0x83a015c775006e 0x20c4ec407b820a 0x1872041c3fd16ce 0x117c17f40b7801a)) (q (w 0x2ae05582f503fe 0xcc425680830f21 0x13e407880ab0f2e 0x20e00087470256) (w 0x19cc03f8d570909 0x320c03b86350c96 0x1d9c3a380830e4a 0x2dc0158037001a))) (q (q (w 0x329a015c77f0eea 0xfaa006c02b001a 0x14640a6802b8232 0x342ad852b1616) (w 0x5e417f4083806e 0x1e44144841103f2 0x342f38ba30e4a 0x148c67980951b2a)) (q (w 0x179c5d1872500ee 0x2de0418b0b001a 0x18141ad81e90025 0x7dc47380610aa2) (w 0x192009c3f700b6 0x154448c40618a2e 0x14740fc81f710ca 0x1e44144860b00c2))))) (q (q (q (q (w 0x13044738013012a 0x92405b89f908e6 0x1c9423b80771616 0x340bd85e71746) (w 0x72009c083006e 0x129c2618b670132 0x18603b81a0803b 0x1a444380871279)) (q (w 0x1943c8801d04d2 0x158c1068051070a 0x14601b85311616 0x182032c0830f21) (w 0x144392806507fa 0x4c041800d0a46 0x1463488ba68027 0x1dc3c88289001e))) (q (q (w 0x4c58586b70e4a 0x1c92007c7670106 0x1c14087879d01ae 0x8bc11e8155003a) (w 0x21a009c03705f2 0x1dc3928563041a 0x3b43c880cd00d2 0x8bc11e81530026)) (q (w 0x1d1c007803708e6 0x1874007c767001a 0x7627c82f48027 0x8f4030c22f0175) (w 0x20e3de893e80cb 0x1c41178065023a 0x25601b823d18ca 0x33403a8a870105)))) (q (q (q (w 0x17643c485d707fa 0x8f41178c6505d2 0x249c0aa84e280eb 0x74234823d0942) (w 0xff4382401d845e 0x3a409d841d127e 0x47411788df0892 0x20e27c815d056e)) (q (w 0x74041810d1b09 0x8f4632822f00ea 0x3c0098095006e 0x23a417f401d801a) (w 0x13ac2538109021a 0x4740bf86310d0e 0x1dc117807b00ca 0x3c01b801d0e4a))) (q (q (w 0x1dfc3b3800d0026 0x24fa009c5fb001f 0x1b8449380ef023a 0x8f4038847713e2) (w 0x1e5a00ec735045e 0x3ec49f407185f2 0x249c348811d0cce 0xff403889f1174e)) (q (w 0x1d9c117823d0f22 0x3439a8153003a 0x3601b8013001e 0x2704005c00b0efd) (w 0x76234804a8027 0x91a01cc01b0071 0x13bc09586910042 0x25ac3c740219282))))))) (q (q (q (q (q (q (w 0x1d344b587488097 0x3b2038c7410d8a 0x1d609a83b707a6 0x20e19f8c7505e9) (w 0x25a04ac2630135 0x98c120409784c6 0x2de13787248137 0xac2046c08d0e49)) (q (w 0x8e439240bb84c6 0x30e1318950817f 0xc92066c263062d 0x98c43e40d784c6) (w 0x38e5bc872481b3 0x1c92075cab30e49 0x30b439240ed90a6 0x416131860681f7))) (q (q (w 0x1c92084c5c90e49 0x98c342409d813a 0x43e131839c821b 0x1c92089c263117d) (w 0x98c19e412983ca 0x4e61318148826b 0x1c9209dc3ab0e49 0xdd439240b38166)) (q (w 0x5262ce87248283 0x1c920a6c2630371 0x98c0ce40cf819e 0x55659e8724829f) (w 0x1c920b4c3950e49 0x39c39240c7818e 0x5ce171872481cf 0x1c9205ac0b50e49)))) (q (q (q (w 0xf9c39241799582 0xa601487248317 0x1c920c6c26303f9 0x5bc392419b882a) (w 0x206040872482df 0x1c92068c0d10e49 0x2ac392419d8716 0x21e04387248157)) (q (w 0x1c92024c0490e49 0xc4439240a5814a 0x1ce0398724833f 0x277a0c3c5d3030d) (w 0x11fc07941a18002 0x4c036871481e7 0x68e009875680db 0xde00980370e31))) (q (q (w 0x1202067c0cf13e1 0xba419f808305ba 0xb92041c5d304fe 0x19942a088010646) (w 0x32aa0d4cc450a4e 0xd6412c84a70a82 0x2ba0d4c1a90656 0x32057c9f10702)) (q (w 0x174c0c541ad8026 0x62e660808309f2 0x2c6c4a082f90425 0x71c2b081ad03be) (w 0x13e4009818b02f6 0x1dfc2e98cc10106 0x20c0c384f882f7 0x6a438840839982))))) (q (q (q (q (w 0xbc38787150e36 0x1d1c009817b0106 0x540c58cc10ba6 0x3020bdc7970107) (w 0x217441086cb075e 0x1a401083f70812 0xe3403a82190092 0x4c006847713e2)) (q (w 0x11ec0d180830ba6 0xbc66082e9194a 0x1d1c01787190e8e 0x1bbc03a81208043) (w 0x1c6c006847713e2 0x329401780210f3a 0x20c3a385d30026 0x363bf81a31982))) (q (q (w 0x1c6403a829d0ee9 0x11dc05789f10dda 0x845d387668043 0x197c33286311002) (w 0x174c144817b13ee 0x340d18cc10e8e 0x543bf8791194a 0x11bc01b400d837a)) (q (w 0x1b440da87028043 0x53c2a589f0805f 0x1d617c83ee8093 0x3600680190e8d) (w 0x153a00cc1c90235 0xfc2041cbbf058a 0x6ec37640af876e 0x5c400440c18da2)))) (q (q (q (w 0x3b446281c1025a 0x486006873481db 0x482076c0b501d9 0x34bc01b812d81f6) (w 0x5c600d8446829f 0x5260e081730291 0x5ce45288190e15 0x129c0ba847503d5)) (q (w 0x2dd402083b9102a 0x312020c013075e 0x10cc1eb847703d6 0xe6c1f88ae9114e) (w 0x1b6420481730082 0x106009875f0ef6 0x1043ab8a010ee9 0x1dfc3c8806d0026))) (q (q (w 0xa0413980590e8e 0x4c08880090292 0x5c407881c1038e 0x53c30e84f9004e) (w 0x44407540418242 0x10630e81210082 0x3b4059847703d9 0x42c3f18009032a)) (q (w 0x9c46280130222 0x53c30e80410242 0x16614b84068083 0x72036c0410242) (w 0x292062c9f106fa 0x1b402081210102 0x1b62378041802a 0x1b41b04081806e)))))) (q (q (q (q (q (w 0x296088800880db 0x42c00483bb024d 0x1b404081c10222 0x1b60208121022a) (w 0x2ddc0d5827b0885 0x2fc071816f056a 0x14d403e8c8f010e 0x48414b8081118a)) (q (w 0x1b402081c10026 0xee40ee80088083 0x103404183f103ee 0x1040e089f108d2) (w 0x27c401b406d822a 0xc7c05b80e480fb 0x704036808d00fa 0x104090819d022a))) (q (q (w 0x10340574081806e 0x20415981c100fa 0x19a03ec04105b6 0x19e1bf81370986) (w 0x204159801b02ad 0x21e090804105b6 0x1c0c08f84b70311 0x1d1c38c87970efe)) (q (w 0x28dc23e81eb00ce 0x7da033c01b0026 0x1034041808d83ba 0x15c04380670702) (w 0xacc0ce807d00d2 0x10401b82db0102 0x15e01b846f0242 0x2314697819d00d9)))) (q (q (q (w 0x52202bc12100ae 0x10404e81f7058a 0xc6146803080cf 0xb2c01888d300e5) (w 0x19c052403182ce 0x15c01b802702ce 0x7b2036c1210082 0x8ac0ca80b50166)) (q (w 0x19c462810b0fc6 0x4c08a817d014a 0x23140e08041038e 0x240b3806680e7) (w 0x1b403980270062 0xc6090804100ae 0xc4063812100b2 0xc600a80410242))) (q (q (w 0x41c21f81cb12c5 0x242a981d08083 0x65453881010182 0x2f1400440578332) (w 0x15c042808b005e 0x60a017c1990efe 0x42c06e8465135a 0x4846978b0b071a)) (q (w 0x22dc31f4057806e 0x15c08581110b5a 0x15e69780370242 0x1665e285130011) (w 0x6dc05180f714e5 0x66418080590332 0xc0401781a280b3 0x19e0138170805f))))) (q (q (q (q (w 0x482036c27f0609 0x187427c805700ce 0x1b44204809e80cf 0xd7c16480570efe) (w 0x1b4165800908ba 0x9c64d82f5067e 0x48430e84f900ae 0x1ce01881a30512)) (q (w 0x101420188130769 0xcc095865f06d6 0x1dd44fb833114fe 0x1dfc3cb800919fa) (w 0xa2403981110067 0x15c013803107c2 0x187403381a30e8e 0xd7c16440678242))) (q (q (w 0x1b617a806d08ba 0x19e38c80670f21 0x25c253805f02ed 0x1c06484eb0656) (w 0x28402a816d13e2 0xe40c1894d09ce 0x5fc0c0811d01d2 0x1edc41c88010cbe)) (q (w 0x7e4034807f0c9a 0x2c2c1c48ad7003a 0x68c0188057004e 0x7ea00ec12100ce) (w 0x6c00482cb0536 0x10c0a64039804e 0x4ac2b0838d018a 0x9c3bf87750012)))) (q (q (q (w 0x7401c80670062 0x10e3a380570242 0xb2c0fd845f01bd 0x7402b81210086) (w 0x12dc18787028087 0x198435a85f5094e 0x1dfc3cb833113ee 0xb2c14d825d0b56)) (q (w 0x9c00d823d0012 0x156018828900ae 0x15c01383e10065 0x10c02a80310512) (w 0x4840d1801d0e8e 0x740338121057e 0x15a00ec7190f22 0x7600e803388de))) (q (q (w 0x4c05e80f3052a 0x1c6400e80570242 0x10e079824e803b 0x7402b818f0c39) (w 0xf9446980b080ab 0x13e417a830508ba 0x48413f803914a6 0xe600e855d00ae)) (q (w 0x116202fc4f90125 0x10342ae800901ea 0x1e5c0d1825b0662 0x17c3a3811113e2) (w 0x48401380130072 0x15400e803100ae 0x1c6402b801d031e 0x740218295003b))))))))) (q (q (q (q (q (q (q (w 0x7b200ec0570026 0x25f40368477025e 0xe7c085800902a2 0x9c00e801304fe) (w 0x13ac3bf403180ae 0x14c3fe88a51002 0x42c3f1811d025e 0x2400d801d0116)) (q (w 0x187427c80310e8e 0x4c02b8121004e 0x7430e812105ce 0xe6085894c8063) (w 0x74004808b0189 0x15c09080270062 0x10c4d680388087 0xcc00e80310242))) (q (q (w 0x13940cc802e8063 0xc4006873500b2 0x1d5a00ec013003a 0x48400e8013001e) (w 0xf12017c719001f 0x20ac073403184f2 0x1872019c10b063a 0xe6090802f01f6)) (q (w 0xf52021c01d0ecd 0x42c17f82970066 0x36a019c01d033e 0x4cc1358ba71116) (w 0x7e412b811d0f6e 0xbfc01287e30206 0x33406b836f0e8a 0x1744085801d074a)))) (q (q (q (w 0x1f1455540558512 0x13ba02bc5e70982 0x2ab4348897900b6 0x42c41587e300d2) (w 0xa24017805513da 0xe4090801d0346 0x18244d9886480b3 0x1c0c684390132)) (q (w 0x2c2c0e6852300b2 0x1a455686a900ae 0xa24009882b0fc6 0x68c02a847313da) (w 0x42c60a8039003a 0xbea02ac121005e 0x95c15381190476 0x14202bc10b05fe))) (q (q (w 0x3f43f18069155a 0xa2408580570086 0x15e556816280a3 0x4c45280991095) (w 0x15402840598512 0x48401c8c150346 0x2ab201cc791005e 0x42c03489790d42)) (q (w 0x16c10a805680a3 0xe43bf40558ed2 0x42c0538d2e8073 0x7cc27c80aa80bf) (w 0x1b61178d8480cf 0x2421a87a90211 0x1d82039c10b11be 0x1a04400807316ce))))) (q (q (q (q (w 0x14c08e88a50ffa 0x4c0048109016a 0x90a029c10b003a 0x19c3a380530006) (w 0x74088806d0002 0xe4090805f0216 0x48408580a7005e 0x42c0364053805e)) (q (w 0x71a033c01d00bf 0x29fc3b7406d9492 0x1ce00e873f0ec2 0x13c348804b0ee5) (w 0x3fc039806f155a 0x1b402c844100b6 0x42c0d1828900ce 0xe401780130242))) (q (q (w 0x20aa025c01d00a6 0x13e1178355133a 0x10c033c3fd0159 0x13a036c0530346) (w 0x29fc3ba404f8216 0x2ab4348879700e2 0x16422080ff00de 0x13c02183fd0352)) (q (w 0x68c14481210216 0x14c017801300da 0xbe01c804b003a 0x1e4201cc079032d) (w 0x51401c402f805e 0xbe017877e8073 0x34ba025c1550011 0xbfa029c02f08de)))) (q (q (q (w 0xe9412b83d5004a 0x14a012c01d0216 0x48202cc037025a 0x1b6017803713a6) (w 0x19540fc88fd0625 0x494037865f10ca 0x1b443ba832f15a2 0xa2402180718e06)) (q (w 0x1cc0e480d480e7 0x14c017804f0216 0x68c60a874700da 0x1e4401b80590242) (w 0xbe00a802f08de 0x13e5ec858314e1 0x15d402784410145 0x94c06b40538332))) (q (q (w 0x3dc538824302be 0x74c5e285f3025e 0x6640098053036e 0x3a029c00d0e6a) (w 0x1cd2007c7190042 0xbc295800d01a2 0x48c08d89a8801b 0x3c01780130332)) (q (w 0xffc02b400f806e 0x13a010c06f050e 0x26b446f40378386 0x3400e810b0066) (w 0x3c60a81210062 0x10c46588930801b 0xec0fb821b1926 0x11cc103819717ca)))))) (q (q (q (q (q (w 0x33417f812f0a56 0xbc02e810b0012 0x6401b801d031a 0x3c0908c15005e) (w 0x4cc0124019801a 0x27b408380d7032e 0x34090818d0032 0x25200cc00f003a)) (q (w 0x7b40828195000e 0x1e085801d0026 0x6940ec842d1369 0xbc295810b17ca) (w 0x3c60a861d0242 0x942378006804b 0x3c09089ed08ee 0x18740068019182a))) (q (q (w 0x23c13c8178800f 0xba006c0090096 0x2240038d2f02a6 0x156c0038013038e) (w 0x68200cc02f1a5e 0x3c1a0801d0392 0x6401780070ab6 0x333c03840259a5e)) (q (w 0x274c08587470086 0x940d180190682 0xbc697855b000e 0x540a7800f0242) (w 0x8f4357805e8033 0xbc0038121003a 0x340074025801e 0x360178bbf0242)))) (q (q (q (w 0x2d4006819b00f5 0x484003801d0216 0x7403a4031801e 0xce0178019000e) (w 0xde3ba8a930da1 0x1d1c0d187970086 0x3c02e80250066 0x7da018c77f0062)) (q (w 0x32021c129013a 0x10c09080070222 0x48400c800702ce 0xbfa006c02f001e) (w 0xf44db80b9021a 0x25e421380090fc6 0x1d9c3cb80370082 0x42c23481110e8e))) (q (q (w 0x343bf81670346 0x3c0128033003a 0xbc00381210032 0x1c0a58796800f) (w 0x68c01280310066 0x64007801300a6 0x1e00c846f005e 0xd1c003400d94ae)) (q (w 0x4e1338006801f 0x1a00cc147000d 0x4fc003401d8286 0xbe2f78006804b) (w 0x1a018c185000d 0x8dc0034033990e 0xf61638006806f 0x1a020c349000d))))) (q (q (q (q (w 0xb4400340438c82 0x13e16980068097 0x1a029c319000d 0x2b1c003405795e6) (w 0x176604800680b3 0x1a02fcc07000d 0xd3c003406d869a 0x1c61a8800680df)) (q (w 0x1a039c811000d 0x5c003407d871e 0x1fe0b08006802f 0x1a040c113000d) (w 0xf7c0034083845a 0x21e09e8006810b 0x1a044c2c3000d 0x4d4003408b868a))) (q (q (w 0x24e09c8006811f 0x1a04ac0cb000d 0x50400340978276 0x2760b280068133) (w 0x1a04fc261000d 0xb5400340a187f6 0x2960b480068147 0x1a053c227000d)) (q (w 0xb400340ab8ff2 0x2b61ab8006805b 0x1a014c029000d 0x8bc2054007855a) (w 0x33c00940af805e 0x13e43c6801b02ba 0xbe43c640138e66 0xff449f401b8e66)))) (q (q (q (w 0x1dfc3b3871901de 0x19408e84770dda 0x13e43c88735015e 0x5400d80130e66) (w 0xd84019815c8027 0x27200dc01309f2 0x234055406587b6 0x6c0328037015a)) (q (w 0x28c13b408d8026 0xd8c004825504f2 0xe84037835d012e 0x21c30e803300a6) (w 0xbc00d8065011a 0x4e009801109f2 0x4e009802f05b5 0x240a00dc03105b5))) (q (q (w 0x1ec004807f014a 0x1b41f082f11412 0xd8401880950066 0x2aa029cca709f2) (w 0x279a01bc037015a 0x1c08e88a503aa 0x1ec21a8037010a 0x4c27c833f0096)) (q (w 0x1e4404a83e10066 0x329c029861d0036 0x1cc01440078efe 0x1c0ad821d1646) (w 0x14c032861d0066 0x11bc0168ca70022 0x305404c400780a6 0x17ec04c4013800e))))))) (q (q (q (q (q (q (w 0xa5c04e401b800e 0x1e00380130036 0x2e9a009c2070139 0x7e4135864d1002) (w 0x1dfc1448077013a 0x1c2fd87670532 0x30542378791182a 0x3e00784808037)) (q (w 0x298200dc01b0e31 0x1abc041852b0056 0x6e00d85fb1616 0xa1401f833706d1) (w 0x197c34381f10506 0x305400d861c8053 0x60c07488908037 0x37456b801703f2))) (q (q (w 0x5c50f402b800e 0x1c062802b0d42 0xae58580270022 0x6c01580690189) (w 0x187400d818f0bf6 0xac069801a8057 0x1e8a016c02b06c2 0xde3c187790cb6)) (q (w 0xe04245843512e9 0x106c41086b1075e 0x1a1c035881319ba 0x20c01b824d0d22) (w 0x26ec1c68011059a 0x462e587791616 0x18c43c80a90185 0x4420b83b108ce)))) (q (q (q (w 0xe3406e8ad71376 0xac2fd80071616 0xd8400d802d0aba 0x4600a87190056) (w 0x2400dc39304ad 0x9f40fa809a8057 0x2ab2016c0810142 0xde034810b19e2)) (q (w 0xe1404f8ab500a9 0x17c0fb80590082 0x1aa423b81ed00ba 0xdc05d86a100b6) (w 0x2403c80450076 0x42c3f18299020a 0xf44c340138026 0x4400389ed0026))) (q (q (w 0x1a4427740138bf6 0xff400b87e300a2 0x4c1b789250efa 0x17ec00880070ba2) (w 0x9404580088027 0x442fd8013003a 0x182445583f48027 0x5c004402f805e)) (q (w 0x9c085803b82a2 0x10c2fd80130022 0x4400985fb004e 0x9e1ee8013802a) (w 0x2e9c3c1403d8532 0xdc2e583730d22 0x4c00880070fc6 0xde3c88027007a))))) (q (q (q (q (w 0x4c01b80d306c1 0x9400d8360806f 0x9400481070032 0x4401b8027003a) (w 0x43a009c0150026 0x2c2c39980070092 0x95a00dc3dd0026 0x2d1c0cb401f803e)) (q (w 0x11dc60a4027820e 0x29c044816b03da 0x240c88039008e 0x9c049810b0fc6) (w 0x2600d8011000e 0x23c008810b07a9 0x7a013c083000e 0x23c013801f820e))) (q (q (w 0xf52013c011000e 0x4c00b810b034e 0x8466e40378022 0x25e41c2877f06e6) (w 0x5c14c810b04ae 0x4400387e3006e 0x4c00d8009004e 0x4c002801e8027)) (q (w 0x26008801b0012 0x2400380d90e65 0x8c01740139616 0x140488209005a) (w 0x4400380130006 0x42c00840038012 0xc008803b0006 0x24001829f0012)))) (q (q (q (w 0x42c01540038022 0xc0128019003a 0x2c30e801b0022 0xc2378c148007) (w 0x3264074807c8007 0x160018095000e 0x4c465480290dbd 0x1dc4468c990c62)) (q (w 0xa240d481168013 0x1dc00180750f22 0xc17c4011800e 0x1e440ac87348027) (w 0x125c39a4017800e 0x330c00381d90502 0x1d5c0ad8767002e 0x1e340088ca2802f))) (q (q (w 0x4600b875702b6 0x1c4a488cb0011 0x56c00887670e6a 0x2638c80170eae) (w 0x46004846f10a9 0x1e4403a81cf0f19 0x1cd4001800702b2 0x6e2378830802f)) (q (w 0x460048011002e 0x1b5c19d81db0de9 0x76c1524017997e 0xa0400b81d91976) (w 0x125c21e87eb0f22 0xc0c2e781590baa 0x6c39a80071292 0x2437680110eae)))))) (q (q (q (q (w 0x1c2004c7190686 0x1c144826b03f2 0x117c03e40118006 0xc02789150096) (w 0x18d43258010802f 0x254003800500ee 0x1e443ab87190006 0x160048015002e)) (q (w 0x3840fb853306a5 0xc400780130002 0x6403040018006 0x32e2004c0030062) (w 0x1bb2007c01519fa 0x1c004800f1332 0x1d5c3bf80010f22 0x64a000c767000a))) (q (q (w 0x11c210805702d6 0xd41058927009a 0xc400c822f059e 0x3c18186de8013) (w 0x1cd40048ca91946 0x45248469001a 0x1c3ab80050f22 0x5403340018006)) (q (w 0x1c3ab88571062 0x11bc07c87910002 0x12000c7351982 0xc00080330572) (w 0x1584001804e8003 0x25465340058002 0x14001800107c2 0x16237800b0003)))) (w 0x600288b90001 0x2002ccc308ee 0x14001803317da 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h53 h59 h92 h95 h107 h108 h111 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2559922 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z949,Z2021,(R Z3225 u128 128)⟩,⟨Z333,Z1182,(R u108 Z2267 108),Z3739⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),(R u59 Z2603 59),Z3955⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R Z2906 u128 128),Z4137⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z985 18),Z2053,Z3372⟩,⟨Z352,Z1223,(R Z2325 u111 111),Z3826⟩,⟨Z622,(R Z1494 u95 95),(R Z2646 u123 123),Z4019⟩,⟨Z781,(R u98 Z1829 98),(R Z2959 u123 123),Z4166⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1072 u81 81) u117 117),(R u107 Z2102 107),Z3496⟩,⟨(R u1 Z421 1),Z1265,Z2361,Z3900⟩,⟨Z657,Z1529,Z2753,Z4055⟩,⟨Z797,(R (R Z1901 u97 97) u117 117),Z3007,Z797⟩⟩,⟨⟨Z289,Z1126,(R u108 (R u107 Z2205 107) 108),Z3615⟩,⟨Z504,(R u82 Z1323 82),Z2380,Z3924⟩,⟨Z701,Z1551,(R u127 Z2849 127),Z4104⟩,⟨Z821,Z1958,(R u108 Z3111 108),Z821⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z953,Z2031,(R u127 Z3254 127)⟩,⟨Z340,Z1191,Z2276,Z3759⟩,⟨(R u107 Z556 107),Z1406,Z2624,Z3959⟩,⟨Z755,Z1778,(R Z2911 u128 128),Z4154⟩⟩,⟨⟨Z146,(R u82 Z1008 82),Z2057,Z3399⟩,⟨Z387,Z1227,Z2330,Z3832⟩,⟨Z632,(R Z1499 u95 95),(R Z2671 u50 50),Z4034⟩,⟨Z785,(R u108 (R u98 Z1839 98) 108),(R Z2964 u123 123),Z785⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1083 18),(R Z2115 u97 97),Z3538⟩,⟨(R u65 Z441 65),Z1274,Z2365,Z3906⟩,⟨Z663,Z1534,(R (R Z2778 u50 50) u53 53),Z4061⟩,⟨Z807,(R u34 Z1924 34),(R Z3017 u114 114),Z807⟩⟩,⟨⟨Z300,(R (R Z1153 u31 31) u55 55),(R u108 (R u107 Z2252 107) 108),Z3620⟩,⟨Z512,Z1341,(R (R Z2457 u44 44) u47 47),Z3931⟩,⟨Z711,(R (R Z1629 u31 31) u64 64),Z2859,Z4110⟩,⟨Z826,(R (R Z1984 u47 47) u55 55),(R u127 Z3154 127),Z826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z963,Z2042,Z3319⟩,⟨Z344,Z1211,(R (R Z2302 u47 47) u61 61),Z3764⟩,⟨Z565,Z1455,Z2632,Z3969⟩,⟨(R (R Z773 u95 95) u111 111),Z1791,Z2945,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1023,Z2062,Z3460⟩,⟨Z398,Z1232,Z2339,Z3868⟩,⟨Z647,Z1504,Z2681,Z4041⟩,⟨Z789,Z1854,Z2978,Z789⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1107 82),(R u98 Z2151 98),Z3559⟩,⟨(R u65 Z449 65),(R Z1285 u81 81),Z2370,(R (R Z3913 u53 53) u117 117)⟩,⟨Z667,Z1539,Z2799,Z4069⟩,⟨Z812,(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63),Z812⟩⟩,⟨⟨Z314,Z1162,(R u108 (R u107 Z2256 107) 108),Z3680⟩,⟨Z541,(R u59 Z1356 59),(R u108 Z2472 108),Z3938⟩,⟨Z719,(R (R Z1653 u92 92) u95 95),(R (R Z2884 u55 55) u64 64),Z4124⟩,⟨(R u82 Z906 82),(R Z2008 u111 111),(R Z3175 u117 117),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z970,Z2046,Z3328⟩,⟨Z348,Z1215,Z2319,Z3813⟩,⟨(R u108 Z604 108),Z1478,(R Z2641 u123 123),(R (R Z3976 u53 53) u117 117)⟩,⟨Z777,(R u34 Z1811 34),Z2955,Z4162⟩⟩,⟨⟨(R u1 Z211 1),Z1052,(R (R Z2088 u33 33) u43 43),Z3467⟩,⟨Z402,Z1248,Z2356,Z3881⟩,⟨Z652,Z1515,Z2693,Z4048⟩,⟨Z793,Z1882,Z2997,Z793⟩⟩,⟨⟨Z277,(R u82 Z1115 82),(R u98 Z2160 98),Z3595⟩,⟨Z459,(R u18 Z1303 18),Z2376,Z3917⟩,⟨Z671,Z1545,(R (R Z2804 u114 114) u117 117),Z4075⟩,⟨Z817,(R u98 Z1948 98),Z3071,Z817⟩⟩,⟨⟨Z328,(R Z1177 u95 95),(R u108 Z2261 108),Z3703⟩,⟨(R u107 Z545 107),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3946⟩,⟨Z723,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2897,Z4131⟩,⟨Z917,Z2014,Z3210,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z950,Z2025,(R Z3226 u128 128)⟩,⟨Z334,Z1184,(R u108 Z2268 108),Z3741⟩,⟨(R u107 Z551 107),Z1400,(R u59 Z2614 59),(R (R Z3956 u53 53) u117 117)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2907 u128 128),Z4139⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z997 82),Z2054,Z3373⟩,⟨Z353,Z1224,(R Z2326 u111 111),Z3829⟩,⟨Z625,(R Z1495 u95 95),Z2647,Z4025⟩,⟨Z782,(R u108 (R u98 Z1836 98) 108),(R Z2960 u123 123),Z4167⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1074 u81 81) u117 117),(R u107 Z2103 107),Z3498⟩,⟨(R u65 Z434 65),Z1268,Z2362,Z3901⟩,⟨Z658,Z1530,Z2767,Z4056⟩,⟨Z804,(R (R Z1903 u97 97) u117 117),(R Z3013 u114 114),Z804⟩⟩,⟨⟨Z293,Z1129,(R u107 Z2211 107),Z3617⟩,⟨(R Z507 u66 66),(R u82 Z1331 82),Z2381,Z3925⟩,⟨Z705,Z1552,(R u127 Z2850 127),Z4105⟩,⟨Z822,Z1962,(R (R (R Z3119 u92 92) u123 123) u128 128),Z822⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z960,Z2039,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z341,Z1192,(R (R Z2297 u47 47) u61 61),Z3761⟩,⟨(R u107 Z557 107),Z1411,Z2626,Z3960⟩,⟨Z761,(R u107 Z1780 107),Z2912,Z4155⟩⟩,⟨⟨Z159,(R u82 Z1009 82),Z2058,Z3439⟩,⟨Z388,Z1228,Z2331,Z3854⟩,⟨Z634,Z1500,Z2678,Z4035⟩,⟨Z786,(R u108 (R u98 Z1840 98) 108),Z2965,Z786⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1094 18),(R u34 Z2125 34),Z3540⟩,⟨(R u65 Z443 65),Z1277,Z2367,Z3908⟩,⟨Z664,Z1535,Z2793,Z4063⟩,⟨Z808,(R u98 Z1932 98),(R u63 (R u59 Z3019 59) 63),Z808⟩⟩,⟨⟨Z308,(R (R Z1154 u31 31) u55 55),(R u108 (R u107 Z2253 107) 108),Z3632⟩,⟨Z513,(R u59 Z1345 59),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3934⟩,⟨Z713,(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z4111⟩,⟨Z828,Z2003,(R u127 Z3162 127),Z828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z964 u81 81),Z2043,Z3321⟩,⟨Z345,Z1212,Z2308,Z3794⟩,⟨(R Z588 u44 44),(R (R Z1470 u31 31) u61 61),Z2633,Z3971⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z1792 107),Z2946,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨Z194,Z1025,Z2063,Z3462⟩,⟨Z399,Z1233,Z2341,Z3873⟩,⟨Z648,Z1509,Z2682,Z4044⟩,⟨Z790,Z1867,Z2992,Z790⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1109 82),(R u108 (R u98 Z2154 98) 108),Z3560⟩,⟨(R u65 Z450 65),(R Z1286 u81 81),Z2371,Z3914⟩,⟨Z668,Z1540,(R (R Z2800 u114 114) u117 117),Z4070⟩,⟨Z813,(R u98 Z1942 98),(R u63 (R u59 Z3031 59) 63),Z813⟩⟩,⟨⟨Z317,Z1168,(R u108 (R u107 Z2257 107) 108),Z3684⟩,⟨(R u107 Z542 107),(R u59 Z1361 59),(R u108 Z2474 108),Z3940⟩,⟨Z720,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2889,Z4127⟩,⟨(R u82 Z907 82),(R Z2009 u111 111),Z3177,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z972 18),Z2047,Z3335⟩,⟨Z349,Z1216,Z2321,Z3814⟩,⟨(R Z612 u92 92),Z1479,(R Z2642 u123 123),Z3977⟩,⟨Z778,(R u98 Z1826 98),Z2956,Z4163⟩⟩,⟨⟨(R u65 Z221 65),Z1057,(R u107 Z2091 107),Z3488⟩,⟨Z403,(R Z1259 u17 17),Z2357,Z3895⟩,⟨Z653,Z1516,(R Z2696 u114 114),Z4049⟩,⟨Z794,Z1887,Z2998,Z794⟩⟩,⟨⟨Z281,(R u82 Z1119 82),(R u98 Z2161 98),Z3596⟩,⟨Z460,(R u18 Z1308 18),Z2377,Z3918⟩,⟨Z694,Z1546,(R u127 Z2837 127),Z4076⟩,⟨Z818,(R u98 Z1949 98),(R u59 Z3073 59),Z818⟩⟩,⟨⟨Z329,(R Z1179 u95 95),(R u108 Z2262 108),Z3704⟩,⟨Z546,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3949⟩,⟨Z724,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2898,Z4132⟩,⟨Z935,Z2016,Z3221,Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z951,Z2028,(R Z3227 u128 128)⟩,⟨Z335,Z1187,(R u108 Z2269 108),Z3756⟩,⟨(R u107 Z554 107),Z1401,Z2621,Z3957⟩,⟨Z751,Z1746,(R Z2909 u128 128),Z4140⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z999 82),Z2055,Z3375⟩,⟨Z377,Z1225,(R Z2328 u111 111),Z3830⟩,⟨Z628,(R Z1496 u95 95),Z2652,(R (R Z4029 u53 53) u117 117)⟩,⟨Z783,(R u98 Z1837 98),(R Z2961 u123 123),Z783⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),(R u107 Z2106 107),Z3500⟩,⟨(R u65 Z437 65),Z1271,Z2363,Z3902⟩,⟨Z659,Z1532,Z2768,Z4059⟩,⟨Z805,(R (R Z1904 u97 97) u117 117),(R Z3015 u114 114),Z805⟩⟩,⟨⟨(R Z294 u66 66),Z1132,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3618⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),Z2435,Z3928⟩,⟨Z707,Z1606,(R u127 Z2852 127),Z4108⟩,⟨Z823,(R (R Z1982 u47 47) u55 55),(R u127 Z3151 127),Z823⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z961,Z2040,Z3317⟩,⟨Z342,Z1202,(R (R Z2299 u47 47) u61 61),Z3762⟩,⟨(R u107 Z558 107),Z1413,Z2627,Z3965⟩,⟨(R Z771 u95 95),(R u107 Z1789 107),Z2922,Z4156⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1012 82),Z2059,Z3452⟩,⟨Z389,Z1230,Z2332,Z3857⟩,⟨Z645,Z1502,Z2679,Z4038⟩,⟨Z787,(R u98 Z1841 98),Z2966,Z787⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1095 18),(R u108 (R u98 Z2145 98) 108),Z3542⟩,⟨(R u65 Z446 65),Z1280,Z2368,Z3909⟩,⟨Z665,Z1536,Z2794,Z4064⟩,⟨Z809,(R u98 Z1936 98),(R u63 (R u59 Z3023 59) 63),Z809⟩⟩,⟨⟨Z309,(R (R Z1155 u31 31) u55 55),(R u108 (R u107 Z2254 107) 108),Z3641⟩,⟨Z517,(R u59 Z1350 59),(R (R Z2459 u47 47) u64 64),(R (R Z3935 u53 53) u117 117)⟩,⟨Z717,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4112⟩,⟨Z829,(R Z2005 u111 111),(R u127 Z3163 127),Z829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z966 u81 81),Z2044,Z3324⟩,⟨Z346,Z1213,Z2309,Z3800⟩,⟨(R Z590 u44 44),(R (R Z1471 u31 31) u61 61),Z2636,Z3972⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1795 u97 97),Z2947,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z199 1),Z1037,Z2064,Z3464⟩,⟨Z400,Z1234,Z2343,Z3874⟩,⟨Z650,Z1510,Z2690,(R (R Z4045 u53 53) u117 117)⟩,⟨Z791,(R (R Z1875 u33 33) u53 53),Z2994,Z791⟩⟩,⟨⟨Z275,(R u82 Z1113 82),(R u108 (R u98 Z2157 98) 108),Z3589⟩,⟨(R u65 Z452 65),(R Z1287 u81 81),Z2374,Z3915⟩,⟨Z669,Z1541,(R (R Z2801 u114 114) u117 117),Z4073⟩,⟨Z815,(R u98 Z1943 98),(R u63 (R u59 Z3036 59) 63),Z815⟩⟩,⟨⟨Z318,Z1174,(R u108 (R u107 Z2258 107) 108),Z3686⟩,⟨Z543,Z1381,(R u108 Z2479 108),Z3944⟩,⟨Z721,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2891,(R (R Z4128 u53 53) u117 117)⟩,⟨(R u82 Z910 82),(R Z2010 u111 111),(R (R Z3200 u61 61) u64 64),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z974 18),Z2051,Z3337⟩,⟨Z350,Z1217,(R Z2323 u111 111),Z3817⟩,⟨Z618,Z1480,(R Z2644 u123 123),Z3979⟩,⟨Z779,(R u108 (R u98 Z1827 98) 108),Z2957,Z4164⟩⟩,⟨⟨(R u65 Z225 65),Z1063,(R u107 Z2093 107),Z3491⟩,⟨Z405,Z1262,Z2358,Z3896⟩,⟨Z654,Z1527,(R Z2697 u114 114),Z4050⟩,⟨Z795,Z1893,Z3003,Z795⟩⟩,⟨⟨Z282,(R u82 Z1120 82),(R u108 (R u107 Z2198 107) 108),Z3613⟩,⟨Z472,(R u82 Z1319 82),Z2378,Z3919⟩,⟨Z695,Z1547,(R u127 Z2840 127),Z4077⟩,⟨Z819,(R u98 Z1950 98),(R u59 Z3075 59),Z819⟩⟩,⟨⟨Z330,(R Z1180 u95 95),(R u108 Z2265 108),Z3733⟩,⟨(R u107 Z547 107),(R (R Z1391 u92 92) u123 123),Z2594,Z3951⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z2901,Z4135⟩,⟨(R Z941 u17 17),Z2019,Z3222,(R Z941 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z952,Z2029,(R Z3229 u128 128)⟩,⟨Z336,Z1190,(R u108 Z2275 108),Z3758⟩,⟨Z555,Z1404,Z2623,Z3958⟩,⟨Z752,(R u107 Z1777 107),(R Z2910 u128 128),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨Z139,(R u82 Z1000 82),Z2056,Z3395⟩,⟨Z378,Z1226,Z2329,Z3831⟩,⟨Z630,(R Z1497 u95 95),Z2665,Z4030⟩,⟨Z784,(R u98 Z1838 98),(R Z2962 u123 123),Z784⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),Z2109,Z3536⟩,⟨(R u65 Z440 65),Z1273,Z2364,Z3903⟩,⟨Z660,Z1533,(R (R Z2776 u50 50) u53 53),(R (R Z4060 u53 53) u117 117)⟩,⟨Z806,Z1905,(R Z3016 u114 114),Z806⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1151 u31 31) u55 55),(R u108 (R u107 Z2250 107) 108),Z3619⟩,⟨(R Z511 u66 66),(R Z1337 u92 92),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3930⟩,⟨Z709,(R (R Z1628 u31 31) u64 64),(R Z2855 u117 117),(R (R Z4109 u53 53) u117 117)⟩,⟨Z825,(R (R Z1983 u47 47) u55 55),(R u127 Z3153 127),Z825⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z962,Z2041,Z3318⟩,⟨Z343,Z1210,(R (R Z2300 u47 47) u61 61),Z3763⟩,⟨Z559,Z1447,Z2630,Z3966⟩,⟨(R Z772 u111 111),(R u107 Z1790 107),Z2943,Z4157⟩⟩,⟨⟨(R Z190 u66 66),(R Z1021 u92 92),Z2061,Z3458⟩,⟨Z393,Z1231,Z2333,Z3866⟩,⟨Z646,Z1503,Z2680,Z4040⟩,⟨Z788,Z1852,Z2977,Z788⟩⟩,⟨⟨Z244,(R u82 Z1103 82),(R u98 Z2148 98),Z3543⟩,⟨(R u65 Z447 65),(R Z1282 u81 81),Z2369,Z3912⟩,⟨Z666,Z1538,Z2795,Z4067⟩,⟨Z811,(R u98 Z1937 98),(R u63 (R u59 Z3025 59) 63),Z811⟩⟩,⟨⟨Z310,Z1161,(R u108 (R u107 Z2255 107) 108),Z3661⟩,⟨Z518,(R u59 Z1351 59),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3936⟩,⟨Z718,Z1646,(R (R Z2883 u55 55) u64 64),Z4113⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2006 u111 111),(R u127 Z3166 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z967 u81 81),Z2045,Z3327⟩,⟨Z347,Z1214,Z2311,Z3810⟩,⟨(R u108 Z598 108),(R (R Z1473 u31 31) u61 61),Z2639,Z3975⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1803 34),Z2948,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z200 1),Z1051,Z2070,Z3465⟩,⟨Z401,Z1235,Z2345,Z3875⟩,⟨Z651,Z1513,Z2691,Z4046⟩,⟨Z792,Z1880,Z2995,Z792⟩⟩,⟨⟨Z276,(R u82 Z1114 82),(R u108 (R u98 Z2158 98) 108),Z3591⟩,⟨Z455,(R u18 Z1299 18),Z2375,Z3916⟩,⟨Z670,Z1542,(R (R Z2802 u114 114) u117 117),(R (R Z4074 u53 53) u117 117)⟩,⟨Z816,(R u98 Z1944 98),(R u59 (R Z3042 u43 43) 59),Z816⟩⟩,⟨⟨Z320,(R Z1176 u95 95),(R u108 (R u107 Z2259 107) 108),Z3688⟩,⟨Z544,(R (R Z1388 u92 92) u95 95),(R (R Z2485 u111 111) u128 128),Z3945⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),Z2892,Z4129⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2011,(R (R Z3201 u61 61) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z981 18),Z2052,Z3339⟩,⟨Z351,Z1222,(R Z2324 u111 111),Z3823⟩,⟨Z621,Z1493,(R Z2645 u123 123),Z3980⟩,⟨Z780,(R u98 Z1828 98),Z2958,Z4165⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1071 u81 81) u117 117),Z2100,Z3493⟩,⟨(R u1 Z417 1),Z1264,Z2359,Z3897⟩,⟨Z656,Z1528,(R Z2699 u114 114),Z4053⟩,⟨Z796,(R (R Z1899 u97 97) u117 117),Z3004,Z796⟩⟩,⟨⟨Z288,(R u82 Z1121 82),(R u108 (R u107 Z2200 107) 108),Z3614⟩,⟨Z492,(R u82 Z1322 82),Z2379,Z3923⟩,⟨Z700,Z1548,(R u127 Z2841 127),Z4078⟩,⟨Z820,Z1955,(R u59 Z3080 59),Z820⟩⟩,⟨⟨Z331,(R Z1181 u95 95),(R u108 Z2266 108),Z3735⟩,⟨(R u107 Z548 107),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u59 Z2602 59),Z3952⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1736 98),Z2904,(R (R Z4136 u53 53) u117 117)⟩,⟨Z948,Z2020,(R Z3224 u128 128),Z948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
