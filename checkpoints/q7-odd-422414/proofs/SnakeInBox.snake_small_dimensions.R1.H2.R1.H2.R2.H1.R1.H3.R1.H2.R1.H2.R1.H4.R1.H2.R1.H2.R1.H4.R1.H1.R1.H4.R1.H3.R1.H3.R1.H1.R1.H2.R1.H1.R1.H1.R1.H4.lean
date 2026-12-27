import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 1657386792527921232) (lf 119860592590926)) (node (lf 7674638247921714299016) (lf 1548349) (lf 3490079) (lf 7674638247921714299016)) (node (lf 8043618172539944263818) (lf 128657491869899) (lf 85771570872336) (lf 8043618172539944263818)) (node (lf 7046897705) (lf 123160135155868) (lf 11677319203) (lf 7046897705))) (node (node (lf 84122371432583) (lf 12685058227) (lf 133605831098546) (lf 16913186940)) (node (lf 99516339658901) (lf 139101174472861) (lf 3473723) (lf 99516339658901)) (node (lf 1288046537603203086) (lf 62127843434513) (lf 138548129792016) (lf 1288046537603203086)) (node (lf 129204227498123) (lf 133056612294818) (lf 105564793733166) (lf 129204227498123))) (node (node (lf 86321394720907) (lf 101717107957927) (lf 942135) (lf 131956831289446)) (node (lf 118209782210711) (lf 1441187618913452080) (lf 3277139) (lf 118209782210711)) (node (lf 6509797401) (lf 119861130453138) (lf 136349643374616) (lf 6509797401)) (node (lf 26941189316623) (lf 16175145191) (lf 14362787894) (lf 26941189316623))) (node (node (lf 113809185431687) (lf 136901614280857) (lf 139104597409980) (lf 113809185431687)) (node (lf 50031738724379) (lf 118211393151111) (lf 3391851) (lf 50031738724379)) (node (lf 1417379) (lf 121510733439179) (lf 138548935098396) (lf 1417379)) (node (lf 106114751783085) (lf 129758144315562) (lf 131953878499386) (lf 106114751783085)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 132507057856689) (lf 128656685744206)) (node (lf 5570256915) (lf 68723570860061) (lf 3375405) (lf 5570256915)) (node (lf 121506572230805) (lf 6241755211) (lf 100065222246416) (lf 121506572230805)) (node (lf 12416589993) (lf 6510321745) (lf 12886237248) (lf 12416589993))) (node (node (lf 11342651529) (lf 16443187381) (lf 68727597867061) (lf 131956025983066)) (node (lf 30238650343447) (lf 1581243) (lf 3408193) (lf 30238650343447)) (node (lf 2080612377) (lf 14027448465) (lf 95667712540696) (lf 2080612377)) (node (lf 6862972516324592599178) (lf 1892455) (lf 119858445107246) (lf 6862972516324592599178))) (node (node (lf 94568470151309) (lf 101717107859607) (lf 16712106216) (lf 131957099724906)) (node (lf 7896026205551422750854) (lf 581699) (lf 3473755) (lf 7896026205551422750854)) (node (lf 4362280977) (lf 118211661586583) (lf 100066027552796) (lf 4362280977)) (node (lf 1360112928808026126) (lf 15638257833) (lf 128655075131446) (lf 1360112928808026126))) (node (node (lf 113811198697607) (lf 136901614182553) (lf 3187075) (lf 113811198697607)) (node (lf 87421711769747) (lf 1630345) (lf 3408241) (lf 87421711769747)) (node (lf 1482925) (lf 120960977551514) (lf 102265185058846) (lf 1482925)) (node (lf 97318524493969) (lf 68727060930667) (lf 14362869824) (lf 97318524493969)))) (node (node (node (lf 4764852231) (lf 133602810945683) (lf 132506722107568) (lf 14631485530)) (node (lf 14161191059) (lf 103916399665309) (lf 3457327) (lf 14161191059)) (node (lf 121506572181645) (lf 1504246261309063182) (lf 14362476560) (lf 121506572181645)) (node (lf 15637749897) (lf 15101296848) (lf 14631067738) (lf 15637749897))) (node (node (lf 13624254603) (lf 1499191) (lf 139104933028021) (lf 126458870415456)) (node (lf 87421443301511) (lf 1532087) (lf 3260741) (lf 87421443301511)) (node (lf 2080579601) (lf 15101206673) (lf 113259898847256) (lf 2080579601)) (node (lf 11611234445) (lf 127558852821158) (lf 128654538260526) (lf 11611234445))) (node (node (lf 43433863553039) (lf 66524816023593) (lf 16712007864) (lf 136355683172466)) (node (lf 101715094446217) (lf 1459221260487196738) (lf 3408225) (lf 101715094446217)) (node (lf 417827) (lf 14430027926) (lf 14362574876) (lf 417827)) (node (lf 1450033) (lf 1630362445917470794) (lf 138550679928886) (lf 1450033))) (node (node (lf 7600842271574581174406) (lf 1531963) (lf 3350935) (lf 7600842271574581174406)) (node (lf 120407060603027) (lf 127557309087880) (lf 3219847) (lf 120407060603027)) (node (lf 30239724199943) (lf 53332555816989) (lf 119857371365406) (lf 30239724199943)) (node (lf 106114751766673) (lf 68727060930605) (lf 128655746220096) (lf 106114751766673)))) (node (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 133605898215603) (lf 15705227370)) (node (lf 14161240211) (lf 106115557138589) (lf 3408183) (lf 14161240211)) (node (lf 990895282651873428) (lf 113813011087502) (lf 128652524994576) (lf 990895282651873428)) (node (lf 58827831894059) (lf 106994141352965631956762658) (lf 16107462768) (lf 58827831894059))) (node (node (lf 11476885643) (lf 3691405335) (lf 991347) (lf 136354475212896)) (node (lf 118207768879239) (lf 1499295) (lf 3359055) (lf 118207768879239)) (node (lf 6509813777) (lf 12470512450370236071954) (lf 126454038577176) (lf 6509813777)) (node (lf 12684992653) (lf 1908841) (lf 138550143057966) (lf 12684992653))) (node (node (lf 87420906365067) (lf 101717107875993) (lf 1711436585662906428) (lf 87420906365067)) (node (lf 101165338640520) (lf 15503843527) (lf 3309923) (lf 101165338640520)) (node (lf 1466531) (lf 1794139) (lf 128653330300956) (lf 1466531)) (node (lf 62126769446959) (lf 130307900334251) (lf 119859250413626) (lf 62126769446959))) (node (node (lf 114910844559501) (lf 1414163272302936090) (lf 3547567) (lf 114910844559501)) (node (lf 120407194820755) (lf 129207314800843) (lf 3473789) (lf 120407194820755)) (node (lf 127005875298439) (lf 123709890977949) (lf 131951999451166) (lf 127005875298439)) (node (lf 132504104607913) (lf 131957302050988) (lf 138551351017536) (lf 132504104607913))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 1657386792527921200) (lf 123159127523406)) (node (lf 936845489248256140) (lf 68723839311931) (lf 3522847) (lf 936845489248256140)) (node (lf 8043618172539877081226) (lf 119860593516682) (lf 86871082516496) (lf 8043618172539877081226)) (node (lf 11879653543) (lf 138553297944732) (lf 11678277678) (lf 11879653543))) (node (node (lf 10268778631) (lf 16443154611) (lf 2007157) (lf 123159932829786)) (node (lf 98966248267922) (lf 139100905971869) (lf 3522875) (lf 98966248267922)) (node (lf 10671579287) (lf 62128917192721) (lf 85772107743256) (lf 10671579287)) (node (lf 102816082649227) (lf 827491) (lf 11677491246) (lf 102816082649227))) (node (node (lf 95117487743115) (lf 101717107957911) (lf 843831) (lf 133056342933606)) (node (lf 118209782145159) (lf 12953559225) (lf 3293523) (lf 118209782145159)) (node (lf 4362313745) (lf 133055269986450) (lf 138548666662936) (lf 4362313745)) (node (lf 1360113478899417126) (lf 132506789404841) (lf 119858981978166) (lf 1360113478899417126))) (node (node (lf 113810124972175) (lf 106115288604825) (lf 139104597278908) (lf 113810124972175)) (node (lf 32437673615379) (lf 127008023044231) (lf 3457387) (lf 32437673615379)) (node (lf 1482915) (lf 120960977617098) (lf 10940039198) (lf 1482915)) (node (lf 97318524526737) (lf 1062978719843958954) (lf 136351925076026) (lf 97318524526737)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 132506990739664) (lf 131955220676686)) (node (lf 5570453523) (lf 68723839311917) (lf 3359023) (lf 5570453523)) (node (lf 121506572230797) (lf 6241755149) (lf 102264245534736) (lf 121506572230797)) (node (lf 11879653513) (lf 6510288977) (lf 13825761358) (lf 11879653513))) (node (node (lf 1812062219) (lf 12685058197) (lf 139104933028083) (lf 133055537627226)) (node (lf 30238650327047) (lf 1581239) (lf 3473729) (lf 30238650327047)) (node (lf 2080612369) (lf 123709085573265) (lf 100065759117336) (lf 2080612369)) (node (lf 90673421238059478307651596) (lf 7047274567) (lf 123156980039726) (lf 90673421238059478307651596))) (node (node (lf 1171471) (lf 100617327796375) (lf 136905574121656) (lf 136355146301546)) (node (lf 84122774184073) (lf 614467) (lf 3539291) (lf 84122774184073)) (node (lf 6509764625) (lf 14430126278) (lf 102265050841116) (lf 6509764625)) (node (lf 11879702695) (lf 16712081641) (lf 131953610063926) (lf 11879702695))) (node (node (lf 113811198828687) (lf 7084382990303170461848) (lf 3195139) (lf 113811198828687)) (node (lf 87421711769739) (lf 1908945) (lf 3457393) (lf 87421711769739)) (node (lf 98967590600866) (lf 120410617757850) (lf 105563719991326) (lf 98967590600866)) (node (lf 132503030849705) (lf 68726792478797) (lf 119859653066816) (lf 132503030849705)))) (node (node (node (lf 11208302727) (lf 133603213631667) (lf 1990771) (lf 15034138720)) (node (lf 10403111059) (lf 103916399599773) (lf 3506479) (lf 10403111059)) (node (lf 121508719730837) (lf 114363102478534) (lf 119856431841296) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 1843420) (lf 15033720928) (lf 8560118009301034123400))) (node (node (lf 10403045515) (lf 3825655859) (lf 136355885498548) (lf 128657893703776)) (node (lf 100615985504407) (lf 1532079) (lf 3342661) (lf 100615985504407)) (node (lf 4362330137) (lf 16174948497) (lf 14362542104) (lf 4362330137)) (node (lf 15906218155) (lf 1044962122311188646) (lf 131953073193006) (lf 15906218155))) (node (node (lf 25840603750411) (lf 136901614297269) (lf 2072701) (lf 138555109113976)) (node (lf 828746454143238280) (lf 1630279) (lf 3473761) (lf 828746454143238280)) (node (lf 811043) (lf 118211594469526) (lf 119857237147676) (lf 811043)) (node (lf 62125695688749) (lf 1630362445917470762) (lf 105565599039546) (lf 62125695688749))) (node (node (lf 7600842271574514024582) (lf 33539064487963) (lf 3449251) (lf 7600842271574514024582)) (node (lf 102814874558603) (lf 1663051) (lf 3375485) (lf 102814874558603)) (node (lf 127005875314855) (lf 68725718605853) (lf 123155906297886) (lf 127005875314855)) (node (lf 132504104607917) (lf 132507057873069) (lf 131954281152576) (lf 132504104607917)))) (node (node (node (lf 11208417415) (lf 8929043885775664726162) (lf 134156727894226) (lf 16107880560)) (node (lf 14161436819) (lf 139101174472885) (lf 3424567) (lf 14161436819)) (node (lf 990895282651873420) (lf 1712209) (lf 131951059927056) (lf 990895282651873420)) (node (lf 129204361732267) (lf 133606435250403) (lf 16644333688) (lf 129204361732267))) (node (node (lf 13624369291) (lf 3691307031) (lf 991335) (lf 138553498501216)) (node (lf 118209782161559) (lf 1433759) (lf 3408207) (lf 118209782161559)) (node (lf 6510092319) (lf 133605361377491) (lf 128653061865496) (lf 6510092319)) (node (lf 15906349229) (lf 66528037642281) (lf 102266795671606) (lf 15906349229))) (node (node (lf 96216999387275) (lf 136901614297241) (lf 1711436585126035516) (lf 96216999387275)) (node (lf 101165338624136) (lf 15503909063) (lf 3342691) (lf 101165338624136)) (node (lf 1859747) (lf 1558296054712647754) (lf 131951865233436) (lf 1859747)) (node (lf 62125695688721) (lf 130307900137643) (lf 123157785346106) (lf 62125695688721))) (node (node (lf 114910844559497) (lf 1414162721943142426) (lf 3383707) (lf 114910844559497)) (node (lf 120407194820747) (lf 120410416439435) (lf 3539325) (lf 120407194820747)) (node (lf 6715398561535624495238) (lf 139103053766813) (lf 133051511095326) (lf 6715398561535624495238)) (node (lf 132503030800529) (lf 138554371817644) (lf 1753155) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 1657386792527724592) (lf 13825253454)) (node (lf 936845489248256136) (lf 68723570860085) (lf 3178789) (lf 936845489248256136)) (node (lf 86322065875085) (lf 128656686538890) (lf 10939924496) (lf 86322065875085)) (node (lf 12416524455) (lf 138553499295900) (lf 12215148598) (lf 12416524455))) (node (node (lf 92919001391241) (lf 12685090997) (lf 68727597867123) (lf 126458467762266)) (node (lf 98966516703378) (lf 139100905906333) (lf 3350935) (lf 98966516703378)) (node (lf 10671546511) (lf 15101206735) (lf 86871619387416) (lf 10671546511)) (node (lf 129204361715851) (lf 860261) (lf 113261375242286) (lf 129204361715851))) (node (node (lf 95118293049483) (lf 12416639143) (lf 2039929) (lf 136354877866086)) (node (lf 6715326495144419672198) (lf 12953526449) (lf 3359067) (lf 6715326495144419672198)) (node (lf 6509797393) (lf 133055538421906) (lf 86871887822876) (lf 6509797393)) (node (lf 1360113478899417102) (lf 16712016103) (lf 123157516910646) (lf 1360113478899417102))) (node (node (lf 113810124955787) (lf 136902151184553) (lf 139104060407996) (lf 113810124955787)) (node (lf 32437673615371) (lf 1712327) (lf 3285391) (lf 32437673615371)) (node (lf 1417385) (lf 990912328639266970) (lf 95668115193886) (lf 1417385)) (node (lf 132503030849709) (lf 129207784521898) (lf 138550948364346) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 132506990739632) (lf 136353267253326)) (node (lf 10134659219) (lf 106115557187757) (lf 3408175) (lf 10134659219)) (node (lf 121508719730843) (lf 1695823) (lf 105562780467216) (lf 121508719730843)) (node (lf 15637815465) (lf 1585320401323098192) (lf 1753123) (lf 15637815465))) (node (node (lf 10403029131) (lf 16443220149) (lf 136905641320629) (lf 136354072559706)) (node (lf 87421443301523) (lf 1581231) (lf 3522881) (lf 87421443301523)) (node (lf 4362330141) (lf 132505178595473) (lf 102264782405656) (lf 4362330141)) (node (lf 11879686315) (lf 128108608643271) (lf 11677769774) (lf 11879686315))) (node (node (lf 25840603766799) (lf 12282290327) (lf 16712106168) (lf 138554169589866)) (node (lf 101715094462613) (lf 680003) (lf 3318163) (lf 101715094462613)) (node (lf 6510092313) (lf 118211594469526) (lf 105563585773596) (lf 6510092313)) (node (lf 11745452199) (lf 136905372803241) (lf 133053121708086) (lf 11745452199))) (node (node (lf 6420178585566483398790) (lf 9150449853405433594024) (lf 3293443) (lf 6420178585566483398790)) (node (lf 120407194837147) (lf 1712265) (lf 3482023) (lf 120407194837147)) (node (lf 1368103) (lf 1810525) (lf 113260301500446) (lf 1368103)) (node (lf 132504104607919) (lf 68726792478765) (lf 123158187999296) (lf 132504104607919)))) (node (node (node (lf 10134610055) (lf 133602945163411) (lf 134706483716307) (lf 1753189)) (node (lf 12013723795) (lf 139100906021037) (lf 3522863) (lf 12013723795)) (node (lf 846763051944411276) (lf 114363102478478) (lf 123154966773776) (lf 846763051944411276)) (node (lf 1400875) (lf 1843408) (lf 15435874339) (lf 1400875))) (node (node (lf 11476787339) (lf 3825655847) (lf 138554908754100) (lf 131956428636256)) (node (lf 118208171548823) (lf 1532063) (lf 3211591) (lf 118208171548823)) (node (lf 6509813785) (lf 1080987069898670224) (lf 119856968712216) (lf 6509813785)) (node (lf 12685025453) (lf 127558852591782) (lf 133052584837166) (lf 12685025453))) (node (node (lf 25840603750407) (lf 106115288719513) (lf 1711436585663037532) (lf 25840603750407)) (node (lf 84122707067016) (lf 1468229558381068294) (lf 3514795) (lf 84122707067016)) (node (lf 1368227) (lf 53332287332377) (lf 123155772080156) (lf 1368227)) (node (lf 62125695688745) (lf 1630362445917274154) (lf 113262180548666) (lf 62125695688745))) (node (node (lf 114908697059469) (lf 1414163272303001642) (lf 3482023) (lf 114908697059469)) (node (lf 120407060603019) (lf 58829979639883) (lf 3391869) (lf 120407060603019)) (node (lf 127005875364007) (lf 68725987057693) (lf 126454441230366) (lf 127005875364007)) (node (lf 132503030833297) (lf 139104127639725) (lf 133053792796736) (lf 132503030833297)))) (node (node (node (lf 13355901063) (lf 1482805) (lf 134156727894194) (lf 16242098290)) (node (lf 7748434236364146507923) (lf 106115557073053) (lf 3359035) (lf 7748434236364146507923)) (node (lf 990895282651824268) (lf 62128917192783) (lf 133050571571216) (lf 990895282651824268)) (node (lf 102815948431499) (lf 128658297348258) (lf 16912769148) (lf 102815948431499))) (node (node (lf 13624500363) (lf 11437233557518980268054) (lf 991287) (lf 15435874405)) (node (lf 118208171532435) (lf 864793395251757214) (lf 3457359) (lf 118208171532435)) (node (lf 1946361873) (lf 120410953375891) (lf 131951596797976) (lf 1946361873)) (node (lf 15906218125) (lf 13282196222757368004648) (lf 105565330604086) (lf 15906218125))) (node (node (lf 113809185431691) (lf 106115288703129) (lf 139104664527069) (lf 113809185431691)) (node (lf 1269787) (lf 14430036103) (lf 3342697) (lf 1269787)) (node (lf 10773348927599370633250) (lf 1558296054712647706) (lf 133051376877596) (lf 10773348927599370633250)) (node (lf 62126769446953) (lf 129758144512202) (lf 126456320278586) (lf 62126769446953))) (node (node (lf 792713258540826760) (lf 12685107379) (lf 3359007) (lf 792713258540826760)) (node (lf 120409073868939) (lf 129206509461643) (lf 3383707) (lf 120409073868939)) (node (lf 8486322024707295297670) (lf 139103322218653) (lf 136350046027806) (lf 8486322024707295297670)) (node (lf 132504104607889) (lf 138554573168812) (lf 15435874371) (lf 132504104607889))))) (node (node (node (node (lf 1335431) (lf 32439284424723) (lf 1657386792259289136) (lf 126457662455886)) (node (lf 936845489248239752) (lf 68723570860077) (lf 3326245) (lf 936845489248239752)) (node (lf 103914386186389) (lf 128657491845258) (lf 95667175669776) (lf 103914386186389)) (node (lf 15637749927) (lf 1843297) (lf 12483584058) (lf 15637749927))) (node (node (lf 10268844169) (lf 12416622741) (lf 68727597867093) (lf 128657491050586)) (node (lf 1237015) (lf 9298023808194401697964) (lf 3375425) (lf 1237015)) (node (lf 87421510402190) (lf 16174948559) (lf 10939990040) (lf 87421510402190)) (node (lf 129205167022219) (lf 958565) (lf 14362722350) (lf 129205167022219))) (node (node (lf 95118293082253) (lf 12416639127) (lf 136905641238713) (lf 138553901154406)) (node (lf 7896026202252887867526) (lf 106115490054320) (lf 3391835) (lf 7896026202252887867526)) (node (lf 6510092317) (lf 5973385299) (lf 10940022812) (lf 6510092317)) (node (lf 1360113478899384334) (lf 136904835915945) (lf 126456051843126) (lf 1360113478899384334))) (node (node (lf 113811198697611) (lf 136902151184537) (lf 3162371) (lf 113811198697611)) (node (lf 50031738740763) (lf 1908935) (lf 3375473) (lf 50031738740763)) (node (lf 1482921) (lf 120960977617050) (lf 100066161770526) (lf 1482921)) (node (lf 106114751783081) (lf 1941613) (lf 113262583201856) (lf 106114751783081)))) (node (node (node (lf 89070240874630) (lf 133603213615283) (lf 132506990543024) (lf 138552290541646)) (node (lf 10403094675) (lf 106115557187741) (lf 3440943) (lf 10403094675)) (node (lf 103914386137229) (lf 1504246261309063238) (lf 113259361976336) (lf 103914386137229)) (node (lf 15637881001) (lf 15101296848) (lf 1753251) (lf 15637881001))) (node (node (lf 11476770955) (lf 16443154581) (lf 139104664576181) (lf 138553095848026)) (node (lf 118207768879251) (lf 1581215) (lf 3195205) (lf 118207768879251)) (node (lf 6509813789) (lf 16175079633) (lf 105563317338136) (lf 6509813789)) (node (lf 12684992683) (lf 127558852821190) (lf 126455514972206) (lf 12684992683))) (node (node (lf 43432789811215) (lf 1515577) (lf 136905574121656) (lf 136355548954736)) (node (lf 101715094462601) (lf 811075) (lf 3375457) (lf 101715094462601)) (node (lf 6510092305) (lf 14430126230) (lf 113260167282716) (lf 6510092305)) (node (lf 11745419407) (lf 16712016041) (lf 136351656640566) (lf 11745419407))) (node (node (lf 7600842271574581174410) (lf 9150418326558640242840) (lf 3326211) (lf 7600842271574581174410)) (node (lf 102814874558611) (lf 1908873) (lf 3187075) (lf 102814874558611)) (node (lf 30239724216359) (lf 68725987057755) (lf 14362591262) (lf 30239724216359)) (node (lf 132503030849681) (lf 68727060930637) (lf 126456722931776) (lf 132503030849681)))) (node (node (node (lf 11208351879) (lf 133603213598867) (lf 134706483585203) (lf 15436791910)) (node (lf 14161207443) (lf 139100906021021) (lf 3162419) (lf 14161207443)) (node (lf 990878240020267148) (lf 114363102445710) (lf 126453501706256) (lf 990878240020267148)) (node (lf 58827831877675) (lf 1859683) (lf 15436374118) (lf 58827831877675))) (node (node (lf 13624270987) (lf 3691405351) (lf 138555110105268) (lf 133055940280416)) (node (lf 100615582834823) (lf 1499311) (lf 3293515) (lf 100615582834823)) (node (lf 4362330129) (lf 1728595) (lf 123155503644696) (lf 4362330129)) (node (lf 15906250925) (lf 127008761233574) (lf 136351119769646) (lf 15906250925))) (node (node (lf 43433863667727) (lf 136902151184567) (lf 1711436585663037500) (lf 43433863667727)) (node (lf 101165338640532) (lf 14430101703) (lf 3162467) (lf 101165338640532)) (node (lf 1400995) (lf 66526963769369) (lf 126454307012636) (lf 1400995)) (node (lf 35737416622097) (lf 1630361895557480490) (lf 14362820666) (lf 35737416622097))) (node (node (lf 114910844559503) (lf 1414163272303001626) (lf 3514795) (lf 114910844559503)) (node (lf 120409073885339) (lf 99739700883462732043010058) (lf 3416479) (lf 120409073885339)) (node (lf 127005338427527) (lf 139103322218715) (lf 128653464518686) (lf 127005338427527)) (node (lf 106114751733905) (lf 139104396091565) (lf 136352327729216) (lf 106114751733905)))) (node (node (node (lf 13356032135) (lf 12416622771) (lf 134156727763122) (lf 16644751480)) (node (lf 86321931657363) (lf 139101174472877) (lf 3391803) (lf 86321931657363)) (node (lf 1302559) (lf 53331750412305) (lf 136349106503696) (lf 1302559)) (node (lf 129205167038635) (lf 133056343859362) (lf 100067235512366) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 12416639155) (lf 942183) (lf 128658296356966)) (node (lf 118208171532423) (lf 1581121) (lf 3490127) (lf 118208171532423)) (node (lf 4362313753) (lf 133605092909203) (lf 133051108442136) (lf 4362313753)) (node (lf 1433647) (lf 136905372803303) (lf 113261912113206) (lf 1433647))) (node (node (lf 87420906365063) (lf 136902151184565) (lf 139104597410012) (lf 87420906365063)) (node (lf 32437673631771) (lf 127008023109831) (lf 3359083) (lf 32437673631771)) (node (lf 1384611) (lf 1558296054712582170) (lf 136349911810076) (lf 1384611)) (node (lf 62126769446929) (lf 129758144512170) (lf 128655343566906) (lf 62126769446929))) (node (node (lf 936828446616682632) (lf 846779546229620890) (lf 3408159) (lf 936828446616682632)) (node (lf 8043618172539944263826) (lf 129207314768011) (lf 83572547584016) (lf 8043618172539944263826)) (node (lf 1384489) (lf 138553499295962) (lf 138549069316126) (lf 1384489)) (node (lf 8855301943827497320616) (lf 62129722499121) (lf 14362984526) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168232ac33b0695 0x143232bc1db03be 0x195e32b850703b2 0xc5232cc31d061d) (w 0x11f232dc31905ca 0x4ec2ba447d89fa 0x197e09d857c8cbb 0xeba256c4790959)) (q (w 0x13f424546618736 0x127627e849c8917 0x139a331c015062d 0x11e4241466589fa) (w 0x199e24584e68907 0x1702334c0b906a1 0x171a335c61f087a 0x1912336c43b087a))) (q (q (w 0x19b633685cf0886 0x1452337c1990389 0x3a338c13b026e 0x1892339c159042e) (w 0x10e421d862b0736 0x121427784968c57 0xb02105c15d0416 0xb941a844978506)) (q (w 0x19de10f82188ceb 0x19e60d781b308c1 0x19ee15782ad0ac9 0x13ca33ec0b501a9) (w 0x13b425e467f88f6 0x1a061978394897b 0x124c25fc4d5097d 0x11ce239849a89ab)))) (q (q (q (w 0x126e27a84f70951 0x127a341c4fd0989 0x1a1e23f868589ee 0x13ca2c8c591001d) (w 0x167400746898d06 0x16262c4800e8d17 0x3a2c9c593001d 0x11c425945878b0e)) (q (w 0xe52259c48705a2 0xb7c189468d864a 0x124623a84908d1f 0x3fe080800901fd) (w 0x16fa080c20304ed 0x3a348c60d087a 0x11e424a45858b0a 0x13d627b84f4892b))) (q (q (w 0x5aa23bc4770901 0x16740b544818b1e 0x159c21e857c8b1f 0x57423884868b3b) (w 0x121e215844c88e3 0x17da349c33d069d 0x18e234ac5bd087a 0x126234bc5c5087a)) (q (w 0x10ac20e44998d0a 0x19fe33f84b88d33 0x12e234dc39b07bd 0x13dc263469d89fa) (w 0x1a8613380da8d3f 0x185a351c42b0891 0x1b2352c61b077e 0x1a9e18b8313006e))))) (q (q (q (q (w 0x3a354c2fb06c5 0x162c00745838b06 0x60c0c384108b17 0x103c175840c8d57) (w 0x1abe23a84ea8d5b 0x155431d83730c45 0x137e27e84de8d63 0x13f6144819904f1)) (q (w 0x9be0b2816904dd 0x1f2333c6670805 0x1032017c02f006a 0x63c178440d87f6) (w 0x12142778466831f 0x1452359c15d0002 0x119c00046b58256 0x13d4274446788d2))) (q (q (w 0x3e607c859288d3 0x127e24f84f70919 0x13a62f181990b6d 0x151235bc1290a6d) (w 0x11e425146b98282 0xe7e0ad839e88f3 0xc62251c49d09e5 0xdc1f246bb85f2)) (q (w 0x199425c46bd806a 0x13ac23a84aa8973 0x12ae094855488eb 0x13ae2a281450a05) (w 0x15aa332c1310a29 0x19942b946bf829e 0x1b0627684e28ccb 0x8b422f46c38942)))) (q (q (q (w 0x82413b46c588ca 0x1b1e0cc83d48413 0x1b0e1ea86c304f1 0x146a270c4f709c1) (w 0x6fc0ec85b303ae 0x1b2e1f4845a8d93 0x1012366c33b06d5 0x199c0e346cf87d2)) (q (w 0x1b4616f83188ccf 0xc4a369c3250bcd 0x8a421a46d585ae 0xd3a36bc44908a2) (w 0xb941ca46d98132 0x112236ec34b0db7 0x9aa36fc3b90846 0x149c00746e1843e))) (q (q (w 0x11ec279845a8a4f 0x81410386b288f7 0x11414e8114840b 0x57e0af800e8d67) (w 0xe52259c4b302b9 0xcec1a746e385d6 0x1b9e17c83128dcb 0x1422374c3cf0891)) (q (w 0x11fa375c59f009a 0xb941da44f789ee 0xec18246ed85d6 0x1312182c36706c6) (w 0xf4223dc35b08f6 0xefc20844c587d2 0x131e27b84c68ddf 0x104420581b707f5)))))) (q (q (q (q (q (w 0x138c27684c887f7 0xbd41eb835b09c7 0x13fc095852289db 0x1bc61b7835e89ef) (w 0x100a379c063062d 0x10021ddc3bb03ba 0x10401f46f5863a 0x1be601080d28def)) (q (w 0xd3a33dc67b0b41 0x168200ec34b003a 0xae42b2813b0556 0x1bf609d85648df7) (w 0x114237dc6fb0b3d 0x1bfe1e383b1030a 0xec211fc23f0839 0x11520b9c3c702e6))) (q (q (w 0x1122380c40108d2 0x10ac22f4703877e 0x4e40a7867a88bf 0x1c16073827a8cf7) (w 0xd7a383c02100fd 0x88c21b470981ce 0xc0a385c41b0842 0x1c361ef83dd007a)) (q (w 0xd2a387c14d0a51 0x95c226471185be 0xe760ad839c8e27 0x5f20bdc15502f5) (w 0x56c1d0417d82aa 0x86e0ac821a8743 0x8620d4c1570351 0x56433b421982b2)))) (q (q (q (w 0xb2616482d48cef 0xef2165c2cb05ed 0xb3419c42d5874a 0xbde0a98398859b) (w 0x20a8c1510415 0x11bc000420b88da 0x623580008673 0x6aa0aec48502b9)) (q (w 0x12bc16841ab8912 0xb4625882d08733 0x21d2c4ef09ad 0x13c41cc400189e2) (w 0xb4627282d08733 0x130a1dec4cd096d 0x1334105446b899a 0xce625283388417))) (q (q (w 0x3a0aac155001d 0x56c007416382c6 0x55e0ab800e82b7 0x3a0acc159001d) (w 0x158c007416182c2 0x11be2cb800e88db 0x3a242c599001d 0x166c00744898a8e)) (q (w 0x3e282800e894b 0x5aa003c00702d5 0x340b5400b8016 0xe8c16782f6801b) (w 0x5e60bc821882d7 0x562167c2430ced 0xc1a17bc00b000e 0xc6c1ca4307806e))))) (q (q (q (q (w 0x5ac19c84da8747 0x12c62348456895f 0x160a25bc1330ac9 0x130e005800d000e) (w 0x1592266c337083d 0xf9c22a44d78262 0x19fc18744e589e6 0x13be1f482f508aa)) (q (w 0x11ea24dc49b08b1 0xff2278c3e905ea 0xf74282c3e50366 0x158e01b85828a8f) (w 0xfbe1f883ef0965 0xd3a1f8c3e90801 0x23c05144b3866e 0x1bea2c1c11d0236))) (q (q (w 0xcdc1a54597887a 0x1a0c32c835b05a6 0x1c3c2d045998d3a 0x19fe17a835a8b37) (w 0xd3a164c0110591 0x64406c470f816a 0x1c5e0ca869a8e2b 0xd441a580970689)) (q (w 0xeba38dc2db0e33 0xeba38ec2db0782 0x2ec1a8471f85b6 0xd42391c2db0e43) (w 0xe6c386472585b6 0x1ca604482cc8e4f 0x1362395c0b506a1 0x2240b582cd08d6)))) (q (q (q (w 0x137c378835b07a2 0xb3622a84f30d06 0x11ae378872906b5 0xb2618882c9061d) (w 0x11ac26484bd0716 0xe6416884b50982 0x168c2d682cd07d6 0x22425742d185ea)) (q (w 0xd6c1e8802b0022 0xb221c5c31106be 0x440448001096a 0xc441af835b0056) (w 0x133c34e8683061e 0xe6c1ee4001871a 0xae16d83b48023 0x226106842f0839))) (q (q (w 0x5ea164c2990015 0xb6c1a543998036 0x106c235c39d07d7 0x12d62cb85b6895f) (w 0x42260c0f50d99 0x1072282c39b0a0a 0xb9c1d845978846 0x105438645ad876e)) (q (w 0x1cb617183508e53 0x125a397c2dd06a1 0xb02398c1dd04a2 0x109c1f7825103ba) (w 0x77622d84590852 0xe54128c2e50e31 0x109e1e083fa87df 0x30428384d70a51))))))) (q (q (q (q (q (q (w 0xe541a883310176 0x169c2d7859f05b6 0x16ac2db843b087a 0xe5c2cb44b5896a) (w 0x36c04680a489af 0x2fc396408d81b2 0x16de21f85ae8b2f 0xec41d7801f02f5)) (q (w 0x1bfc2288245003f 0xf141d742458762 0x1c7e1e2871e8e5b 0xd42261c1890985) (w 0xf1416d8451048e 0x16d422085a70b3e 0x99c2284247896a 0x16d412385b68e67))) (q (q (w 0x614124817a848f 0x11441a883b30036 0xece17586d68493 0x10022dac3b9075d) (w 0x134c35784550dbe 0x1132268c4d109ea 0x8b421a44d384a6 0x10d601280d8845b)) (q (w 0x166e12d82570b35 0x110c37d45b78b3e 0xb9c1a546d78b5e 0x134e21684d28dbf) (w 0x1bee25a83c50dad 0xe6c37fc6ff003d 0x166c2cf84430b5e 0x91c25a86fb08a2)))) (q (q (q (w 0x166427346fb8b56 0xbd418e83e90802 0xefc36b473586de 0x16c425a87350b66) (w 0xd1c1ad47378772 0xe3427982cd0d06 0x13bc26884550756 0xbd418e83e90e6a)) (q (w 0xc6c1fd42cd86de 0xbd42c085a30002 0x62dc836f0b62 0x91c209835505a1) (w 0x1c3c37e42d186de 0x99c00f85a1082a 0xb44294825b04d2 0x16cc22885af0002))) (q (q (w 0x1cdc2248423059a 0x91c20985b10b72 0x110c2db4001896a 0x1cdc25a84510002) (w 0x16ba000c5a70b72 0x166c2cf8443078a 0x91c2158449089a 0x1bec2d58001096a)) (q (w 0x1084121859e8003 0xb6c2d7839d0886 0xd3c1a586df08a2 0x12d412385a70676) (w 0x637d80010b52 0x912166c31d07e1 0x11c03e42458736 0x10441f984c285a3))))) (q (q (q (q (w 0xa5c1c043478816 0xd56215845f08c2 0x1c7a1f8c6e30001 0x30425b43f38736) (w 0x168412d852906a2 0x16bc221859f04ae 0x412386db07e6 0x12d422885a7096a)) (q (w 0x1a0c26f838a896f 0x11541d584f30d3a 0xfa417a84ef0e02 0x16042d184b70b62) (w 0x112421185b90826 0x16a425a824707e2 0x169c36d86548717 0xe2e000838b048e))) (q (q (w 0xe2c18d83950001 0x10b41a383fa8717 0xcbc1e5844908a2 0x4123838b0b66) (w 0xdb41c94347896a 0x11221a3c001068e 0xeae215838b8dc6 0xd1c00084b5048e)) (q (w 0x91e0d981a88003 0xd1e170866306a1 0xc621f8c2d70695 0xfd423044b580ba) (w 0xd1c2b18316896f 0xd42261c2df0d1e 0x1c4416f84c3012e 0x134601a83148987)))) (q (q (q (w 0xb5623884dd05a9 0x19ec26183290a0d 0x42d286d70b56 0xc4a261c5a70b56) (w 0xbf418a44dd85ce 0x13be16b8654862b 0xd3a283c3270da9 0xefc1224563867e)) (q (w 0x16060c48410848b 0xb7c3478307062d 0x8861108218860f 0x1122263c4c70241) (w 0x80c20e459b878a 0xd4404b87108b43 0x9a422845a385be 0xb6439645a9878e))) (q (q (w 0x16ae0c1817a85b3 0xd2a200c6af0801 0x16922d7c2d7067e 0x626180010d1a) (w 0x1182261c42f08c5 0x3841ae45a5836e 0x6c04b81548b63 0x16de17083508b67)) (q (w 0x17222dcc0e90b09 0x2d4295466387d2 0xd5e2e785c106ae 0x16e233dc39b07c9) (w 0x39419c45b981d6 0x2c2c2433981c6 0x4ec2de46d5801a 0x1b6e09c85088daf)))))) (q (q (q (q (q (w 0x1c36a46fb8ace 0x16d61cb85b48dab 0x159a37ec1370acd 0x1b5c2e2471f8276) (w 0x19c18c46d78ace 0x142437e85bc8e5b 0xa7414c86d48dfb 0x46c047811c8e6b)) (q (w 0x1cde1778086811f 0x11960da81b708c9 0x1ce6107842d0839 0x1cee12e82630da9) (w 0x1cf62aa812d0ae5 0xa2427e84a30d95 0xb8403083168947 0x1cfe16b831689fb))) (q (q (w 0x1d061a585b306a1 0x5623a1c0bf0b25 0x88c10c4745812a 0x10823a3c4210836) (w 0x88c21047498676 0x1082111c33b0836 0x88e19d82230432 0x1d2e05f80bd0b21)) (q (w 0xebc1db818702f5 0x1d3e16f83508e9b 0x15523a8c14d0a69 0x14523a9c5150286) (w 0x3ec07c47558292 0x1d5e175845081f3 0x9d23acc2db0e99 0x91c1ee449f893e)))) (q (q (q (w 0x53c007424787ca 0x1d6e0a6853087bb 0x3a3aec14b0a1d 0x2f4293475f8296) (w 0xb7c1db47618a66 0x1d960a384888ec7 0x100a3b3c2df0e99 0x11341dc84230962)) (q (w 0xbcc1eb44b188a2 0x1dae17383508ed3 0x5e00b8019076d 0x31e0018009018d) (w 0x1182205c3cb0815 0x87c17b83f5052a 0x26c22686e90cee 0xa56215841d0836))) (q (q (w 0x1db602880570a05 0x1db42b6804d0a1d 0x1dbe0a0854c8edb 0x180c2b6813b0bcd) (w 0x1dce19084068ee3 0x17b42b581390a19 0x1dde04386710eeb 0x1de62b384430ae9)) (q (w 0xad415483950eee 0x6dc1e282eb05de 0x19dc0cf83df037a 0x1ba4226821f05ee) (w 0x107420d809b0892 0x1dee18e83108eef 0x161a227c2eb089d 0x161e006800b000e))))) (q (q (q (q (w 0x34003800b08d9 0x1dfe0a785728efb 0x1e062a681450a19 0x61410f824104d9) (w 0x9061cd83b0843f 0x182a011c02301a9 0x1582136c31f0646 0x5aa18fc36f06e2)) (q (w 0xc3a1b8c47109b6 0x994003430f85ea 0xdd4317447184be 0x118218fc31f0aa6) (w 0xee41d847838856 0x133621184cc8f0b 0x1e1218fc31f0d61 0xfa42bb46b1872e))) (q (q (w 0xfe61fc84608f0b 0x11b23c3c0f506d1 0x352030c05d00c2 0xcbc2134789804e) (w 0x6140c182c6884f 0x15cc0f986be830b 0x1ab41998503065e 0x50c28143f787ee)) (q (w 0x5342b546bf8a8a 0x534292478b8a4a 0x1e3e0a585248f1b 0xd7a35cc6b90a49) (w 0x8fc3bb435f85ea 0x6641e9423f8736 0x1e461b7857087a7 0x1a6a3c9c2db0add)))) (q (q (q (w 0x5cc3be83f50cf2 0x10ac14a841d041a 0xf0428241738736 0x83420e8679885e) (w 0x6940d0874d0efa 0xedc0c38003007a 0x6863c986610736 0x6a404d817708d9)) (q (w 0x10b439c841b083a 0x11b40bb81a8834b 0x106c20e809b041e 0x6cc1ed877d0cf2) (w 0x19841cd83b7030e 0x6a20bbc1a10f26 0x6942ce81750562 0x1e4c1db81a102d2))) (q (q (w 0xcfc2b741a58736 0x5e60bc846c87b7 0xf1421b46798136 0x67c0d08679083a) (w 0x61c0d2877d08a6 0x1e4c330839b076e 0x1410a874c8cf3 0x10820bcc3b702f2)) (q (w 0x6840cd817907b6 0x61c0d2877d033e 0x1e4c330839b076e 0xf6e1fb840e842b) (w 0xc8c2b6868d0ae5 0x122c27384070ee6 0x20428181db0386 0xbac177846d002e)))))))) (q (q (q (q (q (q (q (w 0x15fc1ed8579042a 0x15940bc84210cf2 0x6b40d8819b033e 0x6840bb81a50efa) (w 0x61c0b683b9032a 0x1e4c330839b076e 0x1074106859c802f 0x5cc1fa877d085e)) (q (w 0x1e4c33083b7030e 0x5ce1cd801707be 0x5a40ba82b30431 0x1db40ed866682ef) (w 0x1af417e80810a06 0x5b433083b902f2 0xf9c1f28793076e 0x15941cd801707be))) (q (q (w 0x5e4109859c82f3 0xbbc21b841d02ee 0x1e4c33083b705d6 0x6f40db81690af2) (w 0x5c1ef817307fa 0x1e4c33083c50736 0x5ce3c986610782 0x5de3c983c10cc1)) (q (w 0x1df41fa83c50e15 0xedc0c3809b0422 0x5c1ef87930cc2 0x10da0b9c1730736) (w 0xff20bcc77d07ea 0xf140bc8169085e 0xf7c0bb8173083a 0x19841db8187002e)))) (q (q (q (w 0xd4200bc39b0f26 0x95c2284173849a 0xa7414c877c82ef 0x99412f877c82f3) (w 0x15d400b857a8337 0x68621d8439033f 0x11420d2c3cd0819 0x140a106c34b05ce)) (q (w 0x1d5a108c6710efe 0x7c436d4213858a 0x10b421f85cc842b 0xf1410a85c70daa) (w 0x63422682af0ace 0xe542e282c508a2 0x7dc36a42138426 0xde41c9421583e2))) (q (q (w 0xe54376866c849b 0xc8e24981c702da 0x48417680a701b1 0xde42e180e7072a) (w 0x152419184770726 0x4c409585c50a56 0x16ec16281d10272 0x1bac109859f0552)) (q (w 0x142415682af0ace 0xcc41004213842a 0x59c1568395065e 0x36a191c21302d2) (w 0xfde01383db8142 0x4bc284852b0a92 0xc8c2e28139026a 0xabc2b38213058a))))) (q (q (q (q (w 0x171415786fa8427 0xc8e1c985c4858b 0xabc207c5670272 0x89409181148acb) (w 0x48e05083db01aa 0x2b605680b10b09 0x1cea109c2ab0425 0x8443ba425584aa)) (q (w 0x18603180608423 0xbda031c0b30159 0x5940d240ad801a 0x1bc00180708167) (w 0x18ec097856080df 0x69621b841c80e3 0x6a217bc3370841 0x1a6c008803d035a))) (q (q (w 0x145419086028353 0x1a4033846c8643 0x14561fe83de80d3 0x1c005800d0949) (w 0x19c617e865a8ccf 0x116233cc2f507ad 0x138c1eb46db8d12 0x2c006815a89c7)) (q (w 0x340aa46eb800e 0x137617584dc82ab 0x1b3a37dc33b0039 0xf7a367c6cb08d2) (w 0x11621efc515036e 0x15da266c35d099a 0x114200bc57b002e 0x1d82132c265078e)))) (q (q (q (w 0x342934739817e 0x55a39dc0070016 0x7a3b0c00d000e 0x10ac225401f877e) (w 0x1b0e0cc86c28ee7 0x14ca3bac4430c85 0x126413d40a98152 0x3400385928933)) (q (w 0x39c2a2477f8016 0x2a42e040e181c2 0x34003846e8153 0x135418847938016) (w 0xcb420844d5838a 0x1e5e17286548f2b 0x1e662b981330a6d 0xc13082530189))) (q (q (w 0xefc22842538012 0x1e76220861c8f37 0x17ca3cfc6e308a1 0x7fa32bc6c90cae) (w 0xfa41e941ff8312 0x14e409985748d93 0x6f40db80828f43 0x168621185a08f47)) (q (w 0xdc224fc49f0385 0x185a1b8c4250852 0x1096221879d0736 0x119a214c3e70e2d) (w 0xefc22540e581ca 0x184407386f088cf 0xe52378c2f305f2 0xcc41ca47178656)))))) (q (q (q (q (q (w 0x184c09b85110f4b 0x17a42b787a78276 0x1a7c26647a98576 0x81c13d44cd89ea) (w 0x37c1268550840f 0x1a1e34381208aa3 0x154430847ab84f2 0x97c226455181ce)) (q (w 0xab43d447ad885a 0x1ebe21584628f53 0x1ec60e1823704e9 0x196a3d9c6a508a1) (w 0x110c30b47b58d7a 0x1ec421484568f6f 0x12a4245849d09ea 0x1142214c283094e))) (q (q (w 0x10a424b824f078a 0x1bfa214c79d0f6e 0x108c21481d90d4a 0x1edc1d484250eee) (w 0x17042d386210f3a 0x122c24e87b08853 0x8cc11a849e8f73 0xa0c3dc84a7092e)) (q (w 0x127e1998410846b 0x75c30d86a50a22 0x66411a81d103b2 0x1edc1d484290c32) (w 0x169c2e085d70cd6 0x75e2f486210f52 0x17fa214c16d0b59 0xe2417986f10622)))) (q (q (q (w 0x115c22c83e70022 0x124c34f84f5097e 0x462218617091a 0x109400884290391) (w 0x17fa008c4430c2e 0x108c008805705b2 0x169c2eb84250eee 0x110c30b86210f52)) (q (w 0x135c22b40118b82 0xfa43d942d987a6 0x80c299826705b2 0x138427a8275026a) (w 0x110c310848d0d0a 0x14cc13387b285b3 0x1b040b581350d92 0x9d419c84a109b6))) (q (q (w 0x5c411d82370f56 0x16342fd82d90392 0xb6622184130c42 0xe2630d86a50f29) (w 0xb2e26c83bd0595 0x1b2c0b5830906de 0x1b0427986c907aa 0x81413a84a1093a)) (q (w 0xe241f481d303aa 0x163430a85fb03a2 0xb2c0b541d38bfe 0xf4c1ea830b06de) (w 0x13cc1f681ab08b6 0x100c10e82d48357 0x7c430d848107d2 0x163430a81fd03ee))))) (q (q (q (q (w 0x1b24358840284eb 0x6ac13a838907d2 0x5b40b784a10d82 0x104c22281c30f62) (w 0x139c22186170bfe 0x1da432d41ab8f72 0x9e419c84db02d6 0x6ac246868509c2)) (q (w 0x1342ff851103a6 0x12c029805500ae 0x17ec008861905b2 0x18843d485a70b1a) (w 0x110c20981d70bae 0x99424040118b82 0x99c16381a9036e 0x75c3d481350a66))) (q (q (w 0x10943bb842d0c2e 0x3920d4c5c10886 0x1a1c13d40e381c6 0x8dc0b7815d01c6) (w 0x482072c1710476 0xdaa0b8c2730472 0xbcc233801f082a 0x5fc36483d70c36)) (q (w 0x38c26d815d02d6 0x163430a85fb0672 0x37430b84130b4e 0x100a0bfc0e70c22) (w 0x9d430d818107d2 0x8f409c851103fa 0x5c413d817f0156 0x14cc13382c703a2)))) (q (q (q (w 0x11cc23b84e7026a 0x124c245868509c2 0x3940e4848d091e 0x169c2c686150bf6) (w 0xa042e08443088a 0x8f2055c285050e 0x57410280e30932 0x93c13381d50152)) (q (w 0x70c0e882c70712 0x17042c686150bf6 0x9d436483888153 0x9ec25086af0d82) (w 0x5741d280e302d6 0x17ec11b816f0382 0x110c222858d0c2a 0x144402b85ff00aa))) (q (q (w 0x7f41c440e3809a 0xce4103415d8c36 0x5ac26c84db0416 0x1a14270815d0d92) (w 0x144407180a9091a 0x15402b804d0bfe 0x6a430c80ab00a6 0x441408287050a)) (q (w 0x17042c685fb0886 0x175c31087a90b4e 0x1bfa008c41303ae 0x110c2128617078a) (w 0x440cc861900a7 0x1ea42d385c10bae 0x1704335879d0c26 0x1c5c28840118ade))))))) (q (q (q (q (q (q (w 0x15602b804d0bfe 0x128411d84910391 0x9ea054c2790f56 0x124c342847702e2) (w 0xa1407281c9091a 0x17ec02a80a9050e 0x15442e0858d0c2a 0xbbc06c40558ade)) (q (w 0x186402985c08153 0x169c33580550332 0x175c3d480110c42 0x1702008c1d7055e) (w 0x10ac2cd40538886 0x19ac221879d0c2e 0xe4a008c0110b82 0xae4008405586fa))) (q (q (w 0xbd438440ab8ade 0x6b40db83e081c7 0x576023808281cb 0x127a0b5c4390c39) (w 0x13841e9416f8782 0x5fe17a86c682e3 0x2ae2f487a70155 0x18b20c0c0470239)) (q (w 0x11620d4c65306de 0x10643bb41ab86de 0xc7428d41c1882e 0x1d820e1c26d0a1e) (w 0x98422641c98016 0x1e442bf41d38862 0x152421e855e83ab 0x5760fa815c83af)))) (q (q (q (w 0x40a0fac0470235 0x7d2102c003000a 0xa8c08c4207854a 0x96421a420b8142) (w 0xfd41528782846f 0x8ee020807e8473 0x8f60a3814f0a01 0x67a0b5c16b0c3d)) (q (w 0x11320cfc4430882 0x182a12cc261085a 0x185a136c60907d2 0x34244405380a6) (w 0x15d2139c00b000e 0x9ee2be82758876 0x2c003800d0909 0x107404d8676850b))) (q (q (w 0x10b4225409b8836 0xb2e097854c850f 0x1c2216ac1990e09 0x115216cc19909c6) (w 0x6b40e443098d12 0x15ec22085668393 0x110421f85c68617 0xce43ba85cc8673)) (q (w 0x152c09785688713 0x15dc0978558874b 0xf4e0f986ea877b 0x9541eac43d0ccd) (w 0x170a1ebc25d04c6 0x14021f6c62d087a 0x199a20bc12f0272 0xfe220cc29f0536))))) (q (q (q (q (w 0x15fa212c1690536 0x10f4329407180e2 0x105c27544298ba2 0x67e0cf8566882f) (w 0x1552218c02700f9 0x105e20b85730d6a 0x10d62dd843d0bc5 0x14ba222c2ff02bd)) (q (w 0x1e32225c13b026a 0x10f432744678276 0x110c29c44738b96 0x1c2c844778a56) (w 0x148a240c00d0016 0x121635c8135025e 0xa160f881fd0509 0x13fa244c1390f1d))) (q (q (w 0x12262448503026a 0x122e30080510a25 0x144c24581db038d 0x9b430741c78c52) (w 0x123e3ae85308917 0x9b6307826d08b5 0xb1a248c0a30229 0xa64240449383e2)) (q (w 0x2b434c4499853a 0x6f418183e2893f 0xa7424941b18362 0xc1e196830687c7) (w 0xcb62ee843b0bc5 0x190a249c2e906a1 0xb22250c4390876 0x10fc32842c9853a)))) (q (q (q (w 0xb1a250c4a10c8a 0x1c0aa44bf851e 0x16941fc41558016 0x12de14f84b689af) (w 0x7e426cc3c30819 0xc7429844db82ca 0x139e16482c689c7 0x34a275c0730105)) (q (w 0x1b2c31440d3813e 0x1f417680828a23 0x147c028860c8a37 0x15660de83fc8aa3) (w 0x195a034c06b00d1 0x2d439c406b837e 0xf5e13383d6837f 0xdc2142c1f70509))) (q (q (w 0x18ca0a9c3a702a6 0x4c4280437187d2 0x13de27b8524874f 0xe9a2c6c2990efd) (w 0x16b2094c4f70252 0xcec1b143a782ea 0x149409e850286c7 0xb52094c1290a8a)) (q (w 0x10ec31c42d58406 0x4ac28544f78c62 0x14522d2c5690a96 0x112c3c5451582ae) (w 0x175e0a5850c8b4f 0x14b22fdc43b0bdd 0x9d22ffc5d3029a 0xaac2fd813b0572)))))) (q (q (q (q (q (w 0x180602e867084eb 0x1fa308c36f0d95 0x175c2974613804e 0xb2e165856a8baf) (w 0xb2c0a3813b0a89 0x18561bd83668597 0x134230bc65d0bdd 0xd141a7403d807a)) (q (w 0x1866193831289a3 0x186e0a7814d09fd 0x16da11ec23d0f01 0xdc18b40c38186) (w 0x187609985268b6f 0xc5230fc34906d5 0x56c3b1431580ca 0x168e16f85a30e82))) (q (q (w 0x5ea310c317006e 0xbc435581cb0026 0x4e1e08411076a 0x190e09f814309fd) (w 0x190c28081490a45 0x191605e85628c87 0xd3228ac1610a29 0x56c28a434d85ba)) (q (w 0x193e16d86548a2b 0x113437486e10839 0xec40c180b28cab 0xb0200fc01f077e) (w 0x2d433a40b388ea 0x36411380a48caf 0xadc00040a581aa 0x14b409f854a856f)))) (q (q (q (w 0x196e21e85c88a5b 0x1934307835f0c5d 0xd7428886268c9b 0x144627a869f0c9a) (w 0x6600c801506a1 0x140609b812d0a01 0x17ba313c0e706b9 0x180a326c5bd0886)) (q (w 0x10f4284448f891e 0x125433780510aa2 0x154617a835b0996 0x18cc28c814b0a75) (w 0x122433285368a33 0x1724221863e8913 0x18cc09d85f08c7f 0x199609d85ea8cbb))) (q (q (w 0x17e2343c7510bd5 0x1a7e31d857f0276 0x15da332c6650ae1 0x4ec2b4465d8cba) (w 0x14c409f854e8d4b 0x11dc0a6864c8d57 0x196e32d864a8d63 0x38c2bc46b58556)) (q (w 0x40426640e38c52 0x1ae621687028203 0x186e30d87550a6d 0x402332c6650c45) (w 0x40625384a9093a 0x224ec2ab0d2d 0x110c2e144a9855a 0x1b26340837e8d8f))))) (q (q (q (q (w 0x9b62f3828304d9 0x16fa370c0b50e49 0x15b4306843d0572 0x1bfe19b83ea8de3) (w 0xa0c32d870589e2 0x1c261b6869508e6 0x1ce636486f10572 0x15ac2bb82830e09)) (q (w 0xdb437887390af2 0x87421b46f18d92 0x22c19b841f02a2 0x9dc31381970406) (w 0x11e4341873104f2 0x10f427d84f3095a 0x179c306826d0506 0xdb4302860b0c12))) (q (q (w 0xada045c0e70826 0xd44053812100ae 0xcdc288847f05b6 0x1b241b6828307d6) (w 0xe9c000415181ce 0x1b041e8817f072e 0xbd41f4835f0992 0x1c240a885f30be2)) (q (w 0xdb437880e70116 0x168422c408b8d92 0x17ec2fb415184ee 0x13cc0a88283032f) (w 0x189c265868308f2 0x19b415c827b01ce 0x22c1ce870b066e 0x4cc29a408b86da)))) (q (q (q (w 0x15c416d83510176 0xfb421d86250572 0x22e04585eb0c5a 0x1324360817f0951) (w 0xbd41f5833706b6 0x19b423983e90d22 0x1b241b682ab0d6a 0xaac1f6421d8116)) (q (w 0x11ea045c08b043a 0x151c10ec33705e6 0x1c9c1cd83e70e16 0x14141f3821c84f3) (w 0x19041418278843b 0xfaa13cc36d0be6 0x8761b68727043a 0xcdc1a780bb0f41))) (q (q (w 0x774279868306ba 0x39c2ca85fd0c7a 0x68407381010bde 0xdb410e866d0572) (w 0x1b24045843b04f2 0x5a412581a48203 0xb6c1fe85ad06a2 0x17bc0d0c7270736)) (q (w 0x10ec08082830d2a 0x15f2080c6c90116 0x1e9428f41dd825a 0xae42be81370497) (w 0x17dc141821d0cda 0xdfc04586c90202 0x1c940b283988203 0xe6c1fe85ad055a))))))))) (q (q (q (q (q (q (q (q (w 0xcfc10c421d8e4e 0xaac10e866c84f3 0x406080808b0d92 0x40db8081038d) (w 0xbac24a8303006e 0xff433084fb05de 0xb6c0b6817508b6 0x151c2d683e70ab2)) (q (w 0xfb421d86250e4e 0x18b41b682830c56 0x5b6155821c8103 0x17ac0b6843b0c49) (w 0x22c080862d0102 0xcdc36e40818d92 0x40620a85468117 0xf1416d84150491))) (q (q (w 0xeba0b6c59b07d6 0xfac1e282db082a 0x71e04081758b36 0xf4416682d30b69) (w 0x1a7426f86af061e 0xfa418e84f309f2 0x16fa10ec2f50d96 0x18fa124c6070886)) (q (w 0x13cc341835b05ea 0xcdc1c5842308b2 0x9241b6839d0e8e 0x9c404086450572) (w 0xbcc08042b7838e 0x13cc19b868306b6 0x108c17284590696 0xadc080c38b072a)))) (q (q (q (w 0xade04086c906da 0xae415b82830c99 0x80c17b42b7838e 0x11e434182770c4e) (w 0x15b427d84f301ce 0x13cc0a8420384da 0x546265868308f2 0x38e2bc80e301ce)) (q (w 0x8342108095059d 0x13c4071426d869e 0x39c0a8862681c7 0x9b419b80e30aee) (w 0x9c41b6839d0406 0xadc04081c70d92 0x38c1b6810081c7 0xd7a071c0810d92))) (q (q (w 0x1b72080c3e90612 0x1a0c27241518e52 0x1b7419b835d02a2 0x112421181010be2) (w 0x17cc2b580e70dc6 0xadc07182830bce 0x38e04086c906da 0x406365868906bd)) (q (w 0xabc071c0e306fd 0x38c156816c82a3 0xb5420e416d8102 0xb64265839708f2) (w 0x80e07382f506be 0x9e215bc7850af1 0x113420d841d04be 0x15c00042798e26))))) (q (q (q (q (w 0x92416ac2ad059b 0x39c26584830242 0xcdc05387790c4e 0x1d5c136867504ae) (w 0x9c41b6839d072a 0x5b40a8808101c6 0x6c414e849082db 0x314001820508e2)) (q (w 0x99c1a5833f082a 0x1d5c172867504ae 0xe2c2168383072a 0x204071827102da) (w 0x110c2e540e382a2 0x110c28441518c82 0x38e071837e82db 0x77c211849b0581))) (q (q (w 0x1d5c2898449049e 0xdb41ca833105d6 0xa0c36486290102 0x1c1a0d8c0e30bd6) (w 0x6c41bf41df8032 0xbac0bb86c68363 0x38c0e38625072a 0x2061bf80810362)) (q (w 0x148439581490a85 0x17e41ca833105ca 0x4dc29040e38102 0x38c2bf83950662) (w 0x38e1bf80810bf2 0x189a0d8c2d50ef5 0x15fc073804f098e 0xd2c0538337055e)))) (q (q (q (w 0xcc417286750a42 0x18bc307836d072a 0x13e1bf80e30102 0x18e2040c2bb0001) (w 0x71e2fb80e38cbe 0x19b2102c3710c69 0x1e642f642578572 0xb6633f857685ab)) (q (w 0x131216ac5a705a9 0x1b1c31242f785ea 0xc3e35585e68613 0x1ac1f685510cb5) (w 0xcdc187808100d7 0xb9433a834b0182 0xe52187c3950662 0x1a04187835f8cae))) (q (q (w 0xc3e027837d06da 0xb6c1da81730025 0x1e9409440138782 0x15b409b850e82e7) (w 0x6e423043718bce 0x105401f8049037a 0xebc2d981cd039e 0x19d417282eb0dda)) (q (w 0xdc403580010cda 0x19d41a580bb066e 0x5cc3d2839505ca 0xdb418780ff0d02) (w 0x13c138837d0602 0x1ae16e86688093 0x4c3958333091d 0x13b42f5417385b6)))))) (q (q (q (q (q (w 0xccc28c861b0332 0x1c74009872b072e 0xfac19b817305b6 0x12415d800106da) (w 0x1cac3ad417384ae 0x6e630185e705b6 0x2d41ab843d0a81 0xe3432c82d306a2)) (q (w 0x166426484cf097a 0xc7417a814d06b6 0x11cc34a865b0d2e 0xfac19b836d0572) (w 0x1cac34341b98372 0x1240dc862305b6 0x17b20b9c25702e6 0x10820dcc2cb0e7a))) (q (q (w 0x7361a78747012a 0x73e2ce813b0d29 0x14da165c62705b1 0x15cc09982db0e42) (w 0x73a169c6970bda 0x169c16d83510176 0x4ec27b41cf85a6 0x1240e7827b032e)) (q (w 0x2bc06a404982e6 0xae43ac4173813e 0x73e1cd85970576 0x61c3bf80890d2d) (w 0xb6c1fa85ad0cc2 0x22602787270736 0xb4e2b6831d0af1 0x198216cc6810701)))) (q (q (q (w 0xe041ca82eb05ca 0x19d4060866c861f 0x2ec3364357872a 0xcc433a83570252) (w 0x1241878381072a 0x22421d8630861f 0x13c187837d0c72 0xfdc05640898092)) (q (w 0x169c3308187043e 0xfd422e841d0422 0xe6c0e782db076e 0x95c0c3c3870e4e) (w 0x13c0248089061e 0x65c09d827a839f 0x2241878187039e 0xb3a024c04f0092))) (q (q (w 0xe7436f841d067e 0x121c13883c50ed6 0x13c024842b0892 0x61e215823e8113) (w 0x17b20cbc3ab0701 0x1040e7c61b0bae 0xa8c11380eb022a 0x2fc14a826b02b6)) (q (w 0x87e19f872b0182 0x96c11fc4430b89 0x18c42b981330a6e 0x8e437542578bda) (w 0x169c130825b052a 0xb9c3b5821f04ae 0x61c36f819706fa 0x112437484870112))))) (q (q (q (q (w 0x12602780490856 0x188c30182030ae5 0x80c2bc40898c66 0x61e314860b0c92) (w 0xd3c20f80af0431 0x80e0cc84ec832f 0x254062421f8d6a 0xd3c00e841f032e)) (q (w 0xfb410f8690832f 0xcfc10c841d072e 0xab40008197066e 0xabc155842504e2) (w 0x124027836d05b2 0x6c0c2817a832f 0xe7400986750dda 0x19b2009c2ad0542))) (q (q (w 0xaac00981858e3a 0x4e0cb804f0092 0xee426481c30801 0x1bb41da835d0f46) (w 0x56c0bd80dd0066 0x9bc0668669022a 0x59419b83e7058e 0xb6c1a883f9037a)) (q (w 0xcfc10c841d073a 0x61c0448461095e 0x415084d7055e 0x65c1be82ab055a) (w 0x13c0248013084a 0xaac1f6836d04e2 0xabc02440138092 0x376097877e8113)))) (q (q (q (w 0xc420c3c46b0399 0x5fc02b81c507fe 0xbd415680010332 0x1ad4348859d08e6) (w 0x132424a84bd0d82 0x386070835d0996 0x15c43d2812b0a25 0x61c19b80e10aa6)) (q (w 0x2241c082ab04e2 0x226024836d05b2 0x167423982f50361 0x132425e849d0d6a) (w 0x61434883ed0596 0x61c19b8415055e 0xdf4138804906da 0xaac009804f0112))) (q (q (w 0x6c3a640138092 0x6e16d85ad06a2 0xab4044c66d0736 0xf6a009c0490026) (w 0x4a070c2190cee 0x15ca009c0490556 0x5fe24285550d6e 0x1bac25b83c50739)) (q (w 0x1124374827904be 0x124009842b090e 0x17b2009c04f04e2 0x1362024c555027e) (w 0x8fc318404f82ca 0x11541dd8152830b 0x1abc36084f305ee 0xd6c14584c90d06))))))) (q (q (q (q (q (q (w 0x1bfc1f482f509e2 0x17942e985e10bc6 0xea41b685d50bbe 0x132436082f682a7) (w 0x196c17a835b08e6 0xe5c1b686910852 0x61e1f582b1066e 0xac40c382b30035)) (q (w 0x5d400986c902a6 0x54e102863a8037 0x5d42ec82b107d9 0x10d200dc0130036) (w 0x6c00982ab0552 0xac4336401b82ea 0x61e009801b065a 0x65e31282b10d8d))) (q (q (w 0x112433b82430ed5 0x1154211841d089a 0xcfc1ad868309e6 0xfa41b6826d066e) (w 0x177c2f285e105ea 0x9220d8c39d0baa 0xe8c18841c58562 0xd6c02b84c9097a)) (q (w 0x18fc17a808b0ef2 0x7141598001056a 0x6c0c380130362 0x6c4158836d0d92) (w 0x1b2400d8013030e 0x6c0cb408b86fe 0x6e009808b0bb2 0x10d4340832d0342)))) (q (q (q (w 0x176a045c37f0026 0x110c2ee41878bfe 0x22a0d0c5bb032f 0xac400d80890566) (w 0x185c31840898116 0x6c638f85c48117 0xe5419881370a15 0x5d400981a0838b)) (q (w 0x3cc149827e82eb 0x1c3418183fd0366 0x11241a584150a8e 0x1a041ca82eb05ca) (w 0x5d61c1801b02ea 0x2240ba81c10db9 0x7142e9401b8036 0x4c00d82b90ad2))) (q (q (w 0x5de371817682eb 0x6c0bb82b102e9 0x176a00dc37f0112 0x176a044c5d30d4a) (w 0x166c0cb4175828e 0x16ec00d84350856 0xad40ee41778026 0x5dc21e855f0bee)) (q (w 0xad40968566832f 0x5dc0cb85490b7a 0x5dc15a81b8825b 0x38c21e81b0832f) (w 0x4b41be8177056a 0x5dc15486950036 0x4b6375849e81c7 0x65c00d83ab01c5))))) (q (q (q (q (w 0x4520cbc1770552 0x1ac066815901e6 0x1a6432a82170ed6 0x121c1fc839d037a) (w 0xa5c22483c50796 0x1cdc10841598856 0x7fc13f82b50216 0xf6437582b3041e)) (q (w 0x1ba40ac829507ea 0xf2c1be82eb090e 0xaa414b842b0892 0x38c0cb837d06aa) (w 0x1692071c01b02ee 0x174c29687a506be 0x4c2e9854b02ea 0xb6c39085fe8217))) (q (q (w 0xdf42ed85e304ea 0x38c00d80130216 0x56415880e282b3 0x1a620acc0e30556) (w 0xf143b5839d0486 0x10ac07184870892 0x161a0bac01b02b2 0x10ac11c86e909a6)) (q (w 0x38c00981750216 0xac4155801b02b2 0x140435f401381c6 0x10f422086508037) (w 0x173421c85ce81c7 0x4c4286410b81c6 0x155c14485dc82b3 0xaa4155801082eb)))) (q (q (q (w 0x5de116844c8023 0x1cca0cbc1330a7d 0x8c41c480e3078a 0x6f602081168367) (w 0xe540e0c37704a1 0x1b841c441c58726 0x101a0eec79d0462 0x93c1dc82c108ea)) (q (w 0x8160ec844d0892 0x4dc31b87a50a39 0x17d40ee830b0276 0x1c6a0d9c2310366) (w 0x8a413541dd86f2 0x85e09a8636841f 0x85a071c3b301c5 0x38c0d9853f072a))) (q (q (w 0x85a071c2310616 0x14fc3ce80e3038a 0x38e118830b0366 0x71617a819909a9) (w 0x18dc2ae81dd0725 0x17d209fc14d027e 0x8c41c4813f055e 0x1e7407181b30a7e)) (q (w 0x173415585f4827f 0xaac2e641b3827e 0x96c0cb41dd827e 0x15ec0ee85f50f3e) (w 0x17320eec13f0b9a 0x77410bc13f0572 0x87e02e831683bb 0x85c2bd8723032d)))))) (q (q (q (q (q (w 0x12840b582ab0bea 0x5ae09f85cd03ba 0x6cc09d82b90af5 0x4fc2e6816b0c6e) (w 0x5ae04f8788827f 0x45a0cbc05d0475 0x14320d9c04101d6 0x12e418841dd8256)) (q (w 0x2fc05e8588842f 0x11441e68580845b 0x90e00983ee847f 0x17b2124c0130bd1) (w 0x15ba11ec23d0ea6 0xafc3d380ab056a 0x2ac00885e88157 0x2ae1e184108023))) (q (q (w 0xa1a12bc09f022d 0x83c228425b84be 0x2fc008420f8892 0x9b622585ec84d7) (w 0x4ce27f81330a05 0x1012137c2f90f69 0x8406a4217842e 0x9e61e482f084eb)) (q (w 0x164a13dc0ef0229 0xa1e2c4846d0276 0x15d431881350a71 0x30606080108513) (w 0x138a021c0430a35 0xb4c380428b829a 0x7560ea8572852b 0x70e0e183210c69)))) (q (q (q (w 0x42160c4ab0a6d 0xf3422842cb8da2 0xb4e30a81b8859f 0xb1a16cc7970021) (w 0x15aa173c1f704c6 0x6e00d854d03ba 0xc12071c44101c5 0xdbc10e41dd8d52)) (q (w 0x98c12e8006843b 0xc1619484fc85ef 0x1d8c16f80030e81 0x10541a5430b8ece) (w 0xa6e14d84c2861f 0x472160c4850581 0x3fe08180ff005a 0x13e0bd8183009d))) (q (q (w 0x40a0b6c16d0a2d 0x46c0dc41838066 0x1ebc0dd845e8643 0x34e05780d2865b) (w 0xd56329841908c5 0x46204ec0af0139 0xc7424540ff81fe 0xdaa1abc4070806)) (q (w 0x9a409643438686 0xbfc26041d383a6 0x121c11c81d284d3 0x56c21041d38702) (w 0xd3c1b387450126 0xd8c19d801d05fe 0xd7621586e88473 0xb5c19385b70a0d))))) (q (q (q (q (w 0x9ee04f827a86d7 0x1a3a1b8c02105a1 0xe0616f83250b6e 0x1a3400883770485) (w 0xc4617a83108487 0x89e06c822701a9 0x2aa1c1c1890019 0x2cc20240ab83f2)) (q (w 0xd1c310868e8167 0xe2e36680128713 0x121c1ae82250259 0x136c1e942258f5e) (w 0x6660cc823486bb 0x1dba04dc09b0899 0x51c2974235829a 0x1221c6c5230a6e))) (q (q (w 0x892024c38d046a 0x10f428f4225865a 0xe5211ac6fd026e 0xc34124432d8da6) (w 0x8441bc8235065a 0xbf439642358036 0xcb62d182df0493 0x2c602f80b1024d)) (q (w 0x104051822b0235 0xaac2f4422b8012 0xbf401e83e08733 0xe8e3d2801a807b) (w 0xea615583a78372 0x1a5a1d5c4390abd 0x92e0a681490496 0x2d42a082af0bee)))) (q (q (q (w 0x110409f80110dca 0x92a1d7c43d0462 0xe4a125c43d0462 0x443a783b58026) (w 0x49a1dbc441027e 0x12921ddc0eb00b2 0x2d41dd80b10c8a 0x3a42cb84a48783)) (q (w 0x53c28f83bb0782 0xedc34b81470abe 0x150405a866d075e 0x10f415785f70496) (w 0x110409f82310022 0x92e21e857d01d3 0x2f405f875f037d 0x91402786ec875f))) (q (q (w 0x16aa027c2250b2e 0x198412082bb05c6 0x1bbc15d804e8483 0x1c72027c64f0026) (w 0x9161fd82e5061e 0xd7420a870f041d 0x90435186b90e06 0x83e3cd8189077e)) (q (w 0xec400f81e502a9 0x1e6c1208189041e 0x7e1df86a30d72 0x7c3778327009d) (w 0x4fc118801101d2 0xfcc122401f8882 0x441df87030d46 0x17da027c441027e)))))))) (q (q (q (q (q (q (q (w 0x7bc0f6851f026e 0x7c21e804f0afa 0xe4c09c869682ab 0x1b14204802a83cb) (w 0x11940f581cb0cce 0x7e414d86668057 0xae232802b057a 0x118424683e702e1)) (q (w 0x199c026842f0cde 0x7cc20c80010a3e 0x74415681fd03f2 0xaf40f78234809b) (w 0x8c4008802b009a 0xe5c00f857d04e2 0x110409f839b0c96 0xdfa015c43d009e))) (q (q (w 0x4fc00884270c9e 0x7f428f81e50882 0x55400081990d2a 0xe6c325802b0852) (w 0x15f4220813f0462 0x74400f843d009e 0x13611881e48057 0xae008802b0e39)) (q (w 0x10f41c982ad038d 0x5c638e801082ab 0xcec1b380930dc9 0x72c37d84a48397) (w 0x10f4008833b03ba 0x72e220813f0736 0x147a0eec7110021 0x10f42be804d0666)))) (q (q (q (w 0x10420f2c04f003e 0x55416641eb8056 0x72c1f680e70242 0x13c2be823102e2) (w 0x13a20f6c01f087a 0x11fc270867902aa 0xeb41a980a703da 0x77430681e503d6)) (q (w 0x192c1cb82710022 0x10f4220813f0736 0x7c0b881cb07da 0x80a0eec231009e) (w 0x2ac306835506de 0x1a5c0e383070666 0x5541c9851f0002 0x192c1cb857d009a))) (q (q (w 0x72c1f6843d0736 0x4419b804f003e 0x4fc0ee84150462 0xe22026c1710882) (w 0x55600980ab85be 0x4fa0b8c013064e 0x147a0e5c44105b2 0xe5434b813902de)) (q (w 0xac02681710396 0x10f400f804f0afa 0x110409f82310022 0x15d43878476803f) (w 0x44221812f0282 0x6dc1c1402b8462 0x9a4205841108de 0x8a437d81cd073a))))) (q (q (q (q (w 0xcec1e5820d0892 0x13e1ca8630809b 0x1342ab84430056 0x7c336844304e2) (w 0x4fc11880110676 0x4fc00887970882 0xfc4009404d8882 0x44220813f009a)) (q (w 0x15d409c816c82df 0xd1c1b5846e82e3 0x4c0b7833f064e 0x110409f8011009a) (w 0x11ba026c01f0886 0x8fa0b7c3470b5e 0x98435841b7879a 0x1e4c21687ad089a))) (q (q (w 0x4fc1c78631036e 0x8c4336804d0882 0x1ac20dbc01f0886 0x11ba0e5c231055e) (w 0x155c0ae83bb0032 0x17bc0a781470a2e 0x19140e580b5055e 0x110409f80110886)) (q (w 0x155c1f1851682bb 0x185c097813904ce 0x18c40ae85750512 0x8c4336804d071e) (w 0x1360db8443003e 0x5b419781390c61 0x8c4221804d0666 0xabc2f7415d803e)))) (q (q (q (w 0x18c422181b7829e 0x134199816d065e 0x110c0ae85750462 0x2bc144401f803e) (w 0xe14134846f0c8a 0x1bec11c86df0d46 0x9c40e6839d0dca 0x8c4008833b0cda)) (q (w 0x1b742218441027e 0x110409f80110676 0xdcc36d85b0809b 0x576138855702ea) (w 0x4fc008804d0769 0xeec12341758882 0x1ac428b80b50576 0x1a0c1ad82f3029e))) (q (q (w 0x116427884f30c7e 0x4422185ef0506 0xdbc00f815104e2 0x736118804d0612) (w 0x99c17383e30f25 0x6ac14486170502 0x4e4341851709e6 0x18c41b785750c4e)) (q (w 0x1ac420a870e83bb 0x110409f8011039a 0x77415784230462 0x89432386070612) (w 0x18c4008804d0026 0x10b4211844302ea 0x8c43368441027e 0x6cc0a5816c839b)))))) (q (q (q (q (q (w 0x1c3c23784770146 0x4c0ba86310c8a 0x19b42168443009a 0x440e68337003a) (w 0x76220813f0462 0x7414487330c2d 0x440e683370dbe 0x8c40ba86310cda)) (q (w 0xcdc015401d8886 0x108c00e855702ba 0x191c18481750c62 0x440268013044a) (w 0x8c43368441027e 0xabc144401d8886 0x812015c44d04ce 0x185c15d80010506))) (q (q (w 0x54418e802b0bde 0x5d4318801d003e 0x13400982250c8e 0x19b4220813f0022) (w 0x7622186070462 0x1cfc0e981250511 0x26c3b582eb073a 0x441c382250d46)) (q (w 0x74026844304e2 0x19b4220813f0856 0x1a34318402b8462 0xae00e84430056) (w 0x1452051c4430c2d 0xe7426e834705fa 0x26c22485af05d6 0x9c4220813f0022)))) (q (q (q (w 0x74118866d003e 0xeec237409b8056 0x53c170815d0a2e 0x1c3c2f78351066e) (w 0x19140e58267016a 0x19b4220813f0022 0x74118804d0612 0x108c221802b0c8e)) (q (w 0x99c14441258136 0x19b422881250146 0x110c11883950c62 0x18fc01e816e8147) (w 0x54400883e707d2 0xac323801d003e 0x8c4220813f0886 0x189c19b820c807b))) (q (q (w 0xf422a84f30d06 0x111c21180110aea 0xdbc04d866d0146 0x191c118804d0612) (w 0xabc01ec4430056 0x12c40ec8080809b 0x206118866d02a2 0x18fc18a834708dd)) (q (w 0x17bc141808107d2 0x4401e8645009a 0x7c0a88441027e 0x110c0158647003a) (w 0x8c433680a3088e 0xf6221804f0136 0xc94318832902e1 0x110c118801d007a))))) (q (q (q (q (w 0xca4318816d036e 0x74221803d064a 0xa74006401d8462 0x44406d403d8532) (w 0x13e0ac856a809b 0xb52040c0e70241 0x193c009409b8656 0x11dc2208381027e)) (q (w 0x13fa051c3930a56 0xae405141258f4a 0x52e220813e8147 0xae429541518d9a) (w 0x5b609f844102bb 0x5b432280190a4d 0x1914293416d8146 0x110400e813f0b2e))) (q (q (w 0x6fc0b6812682df 0x110c0ae416d8146 0x26429385970a72 0x5b405181bf069e) (w 0x14bc09b81248133 0x4a04cc0990a4a 0x4961c980a38f2e 0x4941c981c10765)) (q (w 0x14aa092c68d072a 0x5762a082ab087a 0x6ca04cc099024a 0x31c1dd41258456) (w 0x5be0b7853282db 0x119c15c852b08ce 0x5d6009814a82e3 0x5c4020816d0236)))) (q (q (q (w 0xd6423382b90a56 0x3ac0b7416d861a 0x119c15c852b02da 0x93c1f380b282db) (w 0xa2c0ec801308be 0xf1c29e813f0ee6 0x3a400f84410a66 0x14a4295846708ee)) (q (w 0xd6423382b90576 0xa8c39d8281061a 0xad40c3816d054a 0x14dc23382bf071a) (w 0xfcc29d416d8c36 0x110429e813f043a 0x14cc23b80e9003e 0x150c15a81870506))) (q (q (w 0xafc15c852b02da 0x1bca074c53708ce 0x14cc0b6c32905ae 0x186c23380e90a62) (w 0x17c29340e98a6e 0x6fc1a78127067a 0x52e134814a82df 0x1f429e82ef0819)) (q (w 0x6640e881d90086 0x492021c53b0a86 0x1040a5804306f6 0xad40c3816f00b2) (w 0x3b415d85290a66 0xae429580e90a6a 0xafc30d8467071a 0x193c07140438a6e))))))) (q (q (q (q (q (q (w 0x4fa071c4770a56 0xabc071414b8e92 0x10e021852f0556 0x15f428f81390c71) (w 0x5be1bb836681c7 0x4fa0b8c41302ed 0xabc2b341778842 0x20602b8080830f)) (q (w 0x9b20ccc563027d 0x4dc29241b3855a 0x9da099c1330292 0x1bda0dbc0e70506) (w 0x1a6c09f41bf80b6 0x72e19d813e8383 0x4fa0e6c41d027d 0xe6c09f41d3883e))) (q (q (w 0x796209843283bb 0xe820f5c673027d 0x105409f41ed8826 0x80e209821a83df) (w 0x4fa102c4130689 0x1b3409f420d867e 0x86e209839e841f 0x4fa10ec4130e31)) (q (w 0x104c38d42298cc2 0x8d620983b28457 0x4fa11cc41304a1 0x13bc09f423f8b5e) (w 0x88e111813e8483 0x4fa0d2c1a5027d 0x1d1c09f42458df6 0x9463cb813e848f)))) (q (q (q (w 0x4fa130c6e5027d 0x19ec09f426d899a 0x9de20984a084e3 0x42a144c41309a1) (w 0x4c09f410b8826 0xa2e1b1813e8027 0x4fa151c64f027d 0x1a8c09f42bd8c8a)) (q (w 0xb663d6813e859b 0xd0a12dc25b027d 0x4b409f42df8826 0xb861c5813e825b) (w 0x4fa14dc29b027d 0x55409f426984d2 0x896112813e82ab 0x4fa051c0a3027d))) (q (q (w 0x78c005413f84b2 0x40c08d41e383d2 0x5340744103811e 0xa840c0825481d3) (w 0x159c15785bc8303 0x9663d2850883d3 0x16f2109c213058d 0x84a0a4c2af0292)) (q (w 0x4ec29585bd04ce 0xf3c22842e3826a 0x159c09785490e6a 0xbbe13382c7055e) (w 0xb1c0c080cd0ce9 0xa6e150829b042a 0x84c231825d03c9 0x1424150829b05c6))))) (q (q (q (q (w 0x4e42de85490a56 0x17140d8812f026a 0x4a0f2c5670726 0xdec19482e5043a) (w 0x4bc09c85490a12 0x195c12185670b8a 0x4d40a681e88537 0x152409e825885c7)) (q (w 0x14ac17185c506fa 0x96612c85c4860f 0x9620a1c1470286 0x16f40c3812f0256) (w 0x53c0f441438286 0x15241be85c50272 0x1ac2c241478286 0x9c05a81730776))) (q (q (w 0x1fc020806283d3 0x7a40084259824e 0x21c14d85c083d3 0x97412a8215008e) (w 0x6c42de82a10426 0x51c284802703d2 0xc1c0a1854906fa 0x21c0f285c0828f)) (q (w 0x95410a80d1008e 0xa84109825d0302 0x1e940a381b10b7a 0x16e412b85848303) (w 0x1d603a805900be 0x49c0f2c0b50021 0x36212bc07503d3 0x18c15d846503fe)))) (q (q (q (w 0xabc199825701d6 0x9d212bc07500fa 0x18c09385b9020a 0x1d603a82570082) (w 0x16e4082806304e9 0x1d403f82590082 0x161404f80d480eb 0x1d402c805f00c6)) (q (w 0x81c10586d480eb 0x1d401080250b72 0x152203ac1470302 0x1d603a81438286) (w 0x15240a087a50b89 0x17120a0c0750a56 0x16f40a6805580aa 0x50403a852b055e))) (q (q (w 0x159c09a8054829b 0x1d42958141029a 0x14240a3840e80eb 0x1520a0c2af00ea) (w 0x14240a085bd029e 0x514191405580ea 0x1d428480550a92 0x1341c84055828e)) (q (w 0x85412c86d6809b 0x13406d80a1020a 0x1360a1807f010a 0x16142de80b10361) (w 0x43c082809f058e 0x1e406d81430082 0x18c06c40758662 0x16f40d881e901d6)))))) (q (q (q (q (w 0x1e9406d80a1042a 0x50c026807500fa 0x16402f8584809b 0x1d600a80d880bf) (w 0x10e42e482710cd9 0x170c1b780e70202 0x161401a803706d2 0x41c2dd85cf00ea)) (q (w 0x12fc17782810226 0x159c0d885bd058e 0xccc2df85cb00be 0x1542e8809f0652) (w 0x1e942e2804d00ee 0x542c240758286 0x36a03bc0330126 0x1e940d8407580ea))) (q (q (w 0x21c10a85bd00f3 0x1d400a85850082 0x36c04f805f0142 0x13606c804d0286) (w 0x1f403f833303fd 0x414058858480eb 0x10403180d5013e 0x9542de80790286)) (q (w 0x24e0268143008e 0x454058c1b5054d 0x3ac03e82b50246 0x1e940d8806300b2) (w 0x24c0a18055057e 0x452031c04d019a 0x85439a807d00ee 0x3340a1825d04c6)))) (q (q (w 0x1dc03185bc80ef 0x198a031c093009a 0xa0c18180b301ca 0xeec09385bb01da) (w 0x1b542e581b1056a 0xc6c19483330662 0x1f403f81d10312 0x13412780550ba2)) (w 0x50c03182270126 0x9b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,214),(9,995415378846400626),(11,1040418382992457758),(12,14429577351),(13,105563720745104),(14,15435522103),(15,16173719607),(17,84122707067015),(21,139103656435767),(23,792727552393306248),(30,869298643206906003),(33,1008926727483883544),(36,123158188490904),(38,55011770149252202993557558),(39,864777999537930265),(41,15436791990),(42,16980033590),(47,6715330995445109481526),(48,932325396946477086),(49,6715303976596124270646),(52,932341339932188702),(53,14429659271),(55,927837191354318991),(56,1135030262004154492),(58,475424894324984838671549169800),(60,819742003331342390),(64,86441553765684210439544854),(68,1008911882130800698),(69,1035951072483721318),(70,828761297952907400),(71,990895282651816076),(73,6715303973297320951862),(76,123709487775768),(77,7711671373497178980497),(78,64987511238522682488291475),(81,995413729176305778),(82,702645664576848008),(84,128105453920406),(85,127008023118031),(86,98968060395688),(88,9298023808194401697969),(96,12282224791),(97,118211393020039),(99,963870386017198219),(105,7932928700348475007112),(110,8264952087524080345117),(112,56221766033153742131576968),(113,1117015863494574200),(116,1008889885925007425),(124,8265127720761850642528),(127,544759510679549846363074363538),(129,544759510679549846363074297994),(133,16644489331),(146,66496786850569858340495499),(148,86871888822416),(150,9335173996571838972018),(153,86871620321345),(159,136901345615986),(161,12215091254),(164,819742546979921937),(165,1017933926738837618),(168,986406529451376695),(169,9298240005718076661856),(170,8523391177432659263602),(171,94018043199622),(172,864770297587556377),(173,124804368777350),(174,136352395100184),(175,92918531571846),(176,95117554827398),(177,99515601338502),(181,707149264204226705),(182,118211392823441),(183,1139534415481421978),(184,1135044007980105843),(185,968360241816297608),(186,995415378846400567),(187,124258908258418),(188,7121294485151041167390),(189,819750800968704134),(190,1035927981531652230),(191,123155906789528),(193,8043618172539877081231),(194,126458871070816),(195,106115086336030),(199,936857586560737416),(203,7674777866107433869448),(204,118207567519858),(205,9187347845151808798750),(207,129204831371294),(208,126456320933946),(210,9298276030114096889970),(212,9298276025712023183453),(213,14020088509750865256508),(217,1008902533999493151),(219,94905288935630121780789279),(220,123158188507292),(222,8117274542246028517515),(223,61057211016662830317445259),(224,1062978720179241074),(225,1080987069696835665),(226,264946674421302480245042307086),(227,1117015865776390264),(228,98967926169768),(229,120410953375858),(230,134155586650226),(231,123158188458128),(233,134154512908402),(234,9298167939323516395550),(235,136351656935452),(238,129208120270962),(239,7933036784539971715207),(241,810745251450986635),(242,10671562903),(245,842271545871089778),(246,15705333875),(247,134705409843314),(250,8117414164280441520273),(257,819754100241612915),(258,119860928594035),(259,9335043388333347782801),(260,11585073225236054728730),(262,118211661160562),(263,986406529451376754),(264,123158188507280),(265,106115490054198),(266,7121262966551994310710),(267,34156139261164601313984526),(268,837769598330101906),(269,15436898419),(270,119861197455475),(271,936862535235281035),(272,851282596369686674),(273,68312389450507019835555954),(274,139104932823154),(275,99516071198856),(276,1058473471284658290),(277,127008224501875),(278,7932964730244871307328),(282,138555176919155),(283,824251650810232977),(284,119861197545587),(285,7674552679528794251400),(286,123158188490896),(287,118211392725106),(288,120410953343090),(289,16980386013),(290,120410952753266),(291,8338874179505261527154),(292,1058459725174530187),(293,16643448862),(294,15101288605),(296,120410953359474),(297,9187311814154826997899),(301,1121523863517569138),(304,120410952876146),(306,136904701386921),(308,8670956121169920614514),(309,10671546503),(310,1032495794575179479632694444058),(311,1058470171944542347),(312,1058472919582457970),(313,810742502202245148),(315,16644882547),(316,1040445876420812936),(317,6936818031167041331340),(322,869293696008462448),(323,8265006123021551878278),(324,981902926334279795),(325,990912328974811250),(330,326705303069922623958370387649535482232862),(337,127008291610738),(347,8855491084563197567006),(350,118208171499634),(352,1008893188419813407),(354,1008912431618064438),(356,869298643206905995),(357,127007486197902),(358,139104932921458),(359,136905372401833),(360,6494033123002691993736),(361,76472823218374097180541082),(362,123158188507288),(364,136902151151730),(367,8080637785666051260531),(368,8154429267762761384050),(369,100062068129817),(371,869298093518168209),(379,869296444452053127),(386,118211392708743),(389,8523413693780991590574),(392,12322906976431257542670),(399,1135030266030686301),(400,67707963330606159138865292),(401,120958493655094),(406,8671010164368804798598),(412,15436529779),(422,118211594076295),(427,7464550728467797728579036809797680),(431,123709487833241),(440,53199119343642451060572295),(452,1040449725382910150),(460,14362796096),(462,15705358563),(465,123707944321180),(466,837756402579284026),(467,12886196380),(468,12282216604),(469,136349911769116),(471,7932816107058651807841),(477,716158662482206859),(478,1053929184693141601),(490,1116991675178483767),(491,106115288629401),(493,828761847775830152),(494,5387097863744826122305),(495,9298240006267967250602),(497,869295894763380881),(502,136354073067610),(504,14430126287),(523,123155906789520),(532,138555109589116),(536,792717656788680844),(538,136351925583930),(546,8670956114573656211590),(551,136905573933240),(564,3121521),(566,711649014735487006),(567,1035908187906162790),(569,136355549462640),(571,126456052252696),(572,3547451),(574,3383583),(576,981883686357368922),(577,3547423),(578,86871888822369),(580,123155906756752),(585,14429634697),(587,11806479192865622130736),(588,8043649714780571410522),(590,136354475810912),(593,309519165923766777377276010522),(594,1116972981198831736),(601,14429634643),(602,932356186828841099),(618,24181431311148993462222862),(621,9298244509318174482601),(627,7121271971551621914763),(629,4219251282054889266484086431629446),(632,309519165923766794971811274812),(634,3416445),(690,990898033107845137),(705,8117414168128732201100),(706,819735405792378934),(707,837768498281513018),(708,864771402066083904),(709,927821796849270862),(710,67706967192906584519057504),(711,1135006073687965820),(712,981864992377716826),(713,1008886590141939808),(718,136351656951838),(721,1040449725315235974),(724,136904701190297),(729,116009685147786),(768,129206508986507),(776,114852565058373787260248124),(777,936832844864536716),(778,1139531116342124698),(780,132505044336838),(782,5608467799828595220511),(783,8080642289268698595479),(787,12765561280206010277919),(801,85772108693569),(811,118211527041177),(813,136355146809450),(814,1053965470993203306),(818,1008926176184615002),(819,1116991675178483832),(821,16644751542),(822,16644882614),(824,129206508961931),(826,14430118038),(827,837771247731761298),(830,968361341327933576),(832,1974497),(833,3383643),(834,3416379),(837,1134987379708313724),(838,1843407),(840,136353267761230),(841,120410952876179),(842,136352328237120),(843,136354475720800),(847,1135030264285872252),(848,1121502420356202632),(851,62871780463815627174445190),(854,16175169712),(855,3481969),(857,7121222421509420777611),(861,1058466322848465038),(862,129207784038539),(865,32644945066126123295170586),(871,37783101309053563100954672),(876,118207903088787),(883,1058466322915647686),(885,124806650757288),(886,15503859878),(889,936862535235395729),(890,13577312604388730871887),(892,6789090952341408063623),(894,864791194617643062),(904,127008023134415),(906,1049439879589732502),(907,15101190289),(912,118210789040281),(913,127008022913177),(914,15503909014),(917,118210788843673),(918,932356186829086859),(919,14429634695),(921,136904768495769),(923,1049453074198962316),(925,810742502202212376),(929,67707778714526292569571424),(933,8043748777478558138458),(934,8523413684433464967302),(935,127008023109782),(939,16711819448),(940,8523413693779313803398),(945,1040455773166624934),(946,5756041752418271895617),(947,69823804979453883109982342),(950,927828394320977935),(952,1008919579114848334),(956,126456052301854),(958,810742502202261534),(959,1008905284121591904),(963,990912328102027403),(964,84122707067025),(978,1843345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x27c026805f00f1 0x1360a1806301aa 0x85404386750021 0x18c113804d0b7a) (w 0x1422026c0270126 0xc8a02fc04d0aca 0x142402f85bd029e 0xbd410b405f809a)) (q (w 0x19f4008406387d2 0x53c2e2839505da 0x13428485bd0dfa 0x8a4115801080ef) (w 0x10ec03185c70b92 0xab42cf805103b6 0xbb42e186a10b9e 0xcd41bc82eb05ca))) (q (q (w 0x50c02a85d10b96 0xc6c026850900ee 0x61a028c5bf00be 0x1a0402fc5c50272) (w 0x1dc026850900a2 0x14419282c480a3 0x17a028c077009a 0x142403b8051072a)) (q (w 0xd440084051809a 0x17141af801080bf 0x142415785bd029e 0x33402f4077809a) (w 0xe54089821305ca 0x171437e80510726 0x142403b85670272 0x159a026c143009a)))) (q (q (q (w 0x14ac28481310292 0x1712028c7a5009a 0x134295805105c6 0x19ac0858012809b) (w 0x17e1bc801280a3 0x2a03bc01f0869 0x3a03cc25d04c6 0x152049c5930272)) (q (w 0x39615580b38882 0xac12583c50599 0xaac02a856901ca 0xc3ac402b8552) (w 0x4a43d282c080ab 0x39416a4101823e 0x39608f810106fa 0xdf416a82b90165))) (q (q (w 0x394157802a8167 0x39605e87428057 0x1432059c02b0165 0x14bc080c13d0f4a) (w 0x41605980490a9a 0x41408fc7a50c85 0xae01580b30092 0x90c11e82af082d)) (q (w 0x9404640b38f4a 0xb4a082c263011b 0x254130412382de 0xce204ac2230296) (w 0x1d942c441418616 0x84402e82868287 0x2ec15582d4828b 0x16220a3c56f0d1a))))) (q (q (q (q (w 0x56404c41498c3a 0x51c15582110266 0x25c0a4414b8176 0x2ec06181470556) (w 0xaac04d83168187 0x30c0a5805d0176 0xb543d281328137 0x164c38b800e8187)) (q (w 0x4ec09b80c3016e 0x51c15580970732 0x51418c400f8136 0xaac17d83a9049a) (w 0xec08b40b78006 0x2dc1a040c38062 0x3e04b809b001e 0x3c04dc3490021))) (q (q (w 0x2de221846e801f 0x2ac10f81378b0a 0x3c04b8329060a 0x1d32055c0110692) (w 0x24a0a3c32d03ba 0x19b2033c06900ce 0x441a480b9028e 0x99c1084069801e)) (q (w 0x1a9c35e81ef089e 0x25c034806700da 0x4405c80ab0692 0x1a6049846c80cf) (w 0x2e4033831905fa 0x2ac0088349012e 0xd2410e80ab0912 0xdec20b40678022)))) (q (q (q (w 0x1bb40bd816507fa 0xd410d836907c2 0xbe413782490066 0xf92036c6e70d76) (w 0xca4036815702b6 0xbe437380150c32 0x25c03381cb0d76 0x19e0088349001e)) (q (w 0xce2036c0b90911 0x3c055c5b30ec6 0x4403381cb03da 0x51c3968140828f) (w 0x72c0f68349001e 0x2aa0a0c0670022 0x72c0f6814105f6 0x19e0338011001e))) (q (q (w 0x1bb2055c00f0ef1 0x5061a483890b66 0xbac12587330421 0x50400180c50652) (w 0xe240078567012e 0x2ae00880ab0692 0x872061c0c30371 0x19e00880670692)) (q (w 0x51e02e80410c25 0x17425a80310c25 0x526154821080bb 0x68202ec32900b9) (w 0xab43b3401d803a 0x99c22681ef003a 0x8440a4843d01c6 0xc062804d00ba)))))) (q (q (q (q (q (w 0x19c1a4800f012e 0x1b404940678022 0x4403380ab012e 0xca41a4831680db) (w 0x2da036c01100da 0x50404b806d002a 0x3c026801100ce 0x56060800f8d1a)) (q (w 0xf72033c5a3026d 0x3c15785890652 0x1b634680970b26 0x26c37983af0021) (w 0x25c346859300da 0x1b6007826b001e 0xc5c1578329039d 0x5434680c70692))) (q (q (w 0x794007806d00ca 0x561f8800f801e 0x28421b80e103a5 0x10da032c1150196) (w 0x8840e982a10532 0x54064406d8556 0x31200ac2ab0006 0xa615580030052)) (q (w 0x802049c2050025 0x4540228041055a 0x33c01484e70592 0xa61558003018a) (w 0xa406d86b300f1 0xa61558003018a 0xce204bc4430099 0xaac009809b8456)))) (q (q (q (w 0x7b402a83388157 0x2de151839c80ab 0xbfc15480550446 0x1bc08d803f0156) (w 0x78402281ad07c6 0x192022c2c70556 0xaa430a80310e66 0xc615581cb041e)) (q (w 0xaac001844500a9 0x196088836880ab 0xde419a861f05e1 0xc402a80650236) (w 0x79c0c682e70196 0x33416380a10016 0xaac399810a8063 0x196155809a80ab))) (q (q (w 0xcd417882db0cd9 0x19400983930e66 0x2c173818d0062 0x5406482c7008a) (w 0xa405080cb019a 0xc61558003018a 0xaac0c684510cd9 0x64c1e7866c808b)) (q (w 0xc155817d008a 0xb6c13c40458592 0xe4c19a82c9008a 0x1a5c09c851e808b) (w 0x112032c59d087a 0x33400a80c9055a 0xaac00180c50196 0x11601480310226))))) (q (q (q (q (w 0x11cc21481a909e1 0x196c34b869107da 0xa040368337087a 0xaac14782a1009a) (w 0x72036c2ab0216 0x1341f0806d0b52 0xe4c01b83fd06d2 0x1140fb802f00fa)) (q (w 0xa741648113021e 0x32c018828f0542 0xaac00180c50052 0x1940264029802a) (w 0x940c883930e66 0xb24083807901b6 0xc6155829d021a 0x10d413881c50cb5))) (q (q (w 0x1ccc336869107da 0x1db40e182ab00aa 0x11616381d10002 0x79c06d81090726) (w 0xb9c163818b031a 0xf14032405584c6 0x28400583e3008a 0xab400980ff0726)) (q (w 0xaac1098441003a 0x99c02880fe808b 0xc407980f5019a 0xc06280150052) (w 0xc402a80450556 0xec07a80f30072 0xc06280c90052 0x96a00ac0150556)))) (q (q (q (w 0x7403b800b077e 0xaa410981f30882 0xa616482ab058e 0x99c15480770099) (w 0x136a014c2ab0052 0x19b408581a503ba 0xa8416781670556 0x7e41548219058e)) (q (w 0xaac014816704c6 0xaac00180c5002a 0x99c21e84a48007 0xc05c82ab0b0a) (w 0xa605c8160802b 0xc6388800f0e9d 0xe6099804f0a5d 0x148201dc1dd0349))) (q (q (w 0x4d4098863b0f4a 0x2bc1a740458afe 0x14622082bc809f 0x15e202ac20d0139) (w 0x18d42f9813b056a 0x76118801c80cb 0x3a2001c0090005 0x24c1a0406d870e)) (q (w 0x1de07a83a680df 0x1dc17d820f0021 0xe9a03bc2ab0572 0xc4a03cc2ab0572) (w 0xfc400782d70cea 0xbec00482df05f6 0x1de03c80f500ee 0x13417d81510021))))))) (q (q (q (q (q (q (w 0xcc338407980ee 0x254029409380f2 0x1dc049839d0672 0xcc165807901fa) (w 0xd9a029c2fb00f2 0x1ac34540778396 0x1e60cc80450a86 0x1a2a049c20506a5)) (q (w 0xd3c3c4809105ba 0x246022854306a2 0xbb417281730125 0x18ec1c9839506f2) (w 0x148409581390ac2 0x1e402285430122 0x9406a40458afe 0x11c152811c80f3))) (q (q (w 0x17ac07385d28123 0x2e401082268127 0xaac125804c8137 0x8fc030409d826a) (w 0x7c422083290106 0xaac026819b008e 0xf3c3be40618912 0x1104041c2d908a2)) (q (w 0x1224242806107c6 0x4d41c382ab009a 0x20a030c2af013a 0xaac02684410336) (w 0x20e157809d026a 0xaac04ec4410099 0x9a412284ea8157 0x254151839d04a2)))) (q (q (q (w 0x1104060c5830026 0x5a414e804703e2 0x121415482ad0106 0x13403082af0912) (w 0xb62030c3870556 0x99400e40838156 0x134041873b0552 0x11da041c0610556)) (q (w 0x3042c1832902aa 0xaa414e804703e2 0x2ac04181690366 0x122402182ab057e) (w 0x1842928485070e 0x10e157806102ba 0x18616383e30b19 0x1cdc166824106fd))) (q (q (w 0x110406083290b06 0x97c161877f008e 0xab4154849d00c2 0xaac0268043055e) (w 0x127413281848107 0x1e9404182ab0086 0x110416c849c8107 0x7c40fb877f0183)) (q (w 0x13402180830f4a 0x1e940bf40438556 0xe52021c2af0086 0x1a3402f83790472) (w 0x10c24481290107 0x10c2448393055e 0x8e402f4043855e 0x20e041839280bf))))) (q (q (q (q (w 0x31609584390a3d 0xeac06284390af9 0xe4c0598395046a 0xc9405140b38106) (w 0x1e9405983950726 0x2e4001815e8147 0x98c06980d90167 0x212062c043004a)) (q (w 0x3fc06880cd0cea 0x24400640c7858e 0xb5c0394091813e 0x60c1a8811b0082) (w 0x3fc06380cd0032 0xab4163825d0122 0x11c2c740918542 0x326163811b04ba))) (q (q (w 0x33e14c829d0b1d 0x60c01980af0089 0x11c04780c681a7 0x32412e858f01a6) (w 0x31404880cf058e 0xcc06340c98086 0x11c08d8103011e 0xb1c12e84810067)) (q (w 0xa74019408f8932 0xdbc030825d0efe 0x10c05180c9011e 0x582019c36d018a) (w 0xb1c1eb80198032 0x252030c0f501e2 0x326375808f8882 0x974069c2ab009a)))) (q (q (q (w 0xdc40b040e18086 0x3c407a806101c2 0x10c1638033018a 0x214156807280c3) (w 0xbdc1a882e505ae 0x11c02080d1019a 0xb1c030811b0232 0x322030c36d0086)) (q (w 0xcc0308299053a 0xce06282ab009a 0x199a030c26702e1 0x1bac04a80610872) (w 0x10c1508299053a 0xb1a030c0c50556 0x1ce021806107ae 0x584010801905a1))) (q (q (w 0x34433a80868033 0x6400180f5022a 0xb1c0218073008e 0x2bc0b5401980c2) (w 0x66021801900c3 0x3402386d90229 0x21a039c0af013e 0x216088806f0652)) (q (w 0x6940c181f50dd5 0x8140428091018e 0x99c3c480d1069e 0xb1c12e80730cee) (w 0x97403980150556 0x640628043058e 0x91c007858a802b 0x11fc000812100ae)))))) (q (q (q (q (q (w 0x29c220826d055a 0x39c00386eb0556 0x108c0e6400f8b0e 0x11e427982090356) (w 0x1bac31384cb0d06 0x3c259858701ce 0x126411080cf0efe 0xa740bc82c9007a)) (q (w 0x5414082a10532 0xaac02680330032 0x3e15480c50146 0x35a00ac0b90df1) (w 0x35a00cc0a1015e 0x5400c81630006 0x13200ac25d0142 0x1abc1ab4019811e))) (q (q (w 0x189c264806707be 0x5dc39983370772 0xdbc0e882ab034a 0x2b437581c90b1e) (w 0xce003800d0016 0x2ac019812d07a9 0x1df43bf80d30902 0xaa400a8587050a)) (q (w 0xaac02680430146 0x3c0f881fd018a 0x9cc06e877c801f 0x99c097849c802b) (w 0xb9c00a81f1058e 0xce02180a3001e 0xb1c13382ab03ad 0x10c173801503e2)))) (q (q (q (w 0x92c019800f0146 0x540f882c704ce 0x10c155804d05ce 0xb0c019c00f0146) (w 0xee42118294807b 0x15e415b844d0062 0x67c00e801f0e66 0x1c41d283750496)) (q (w 0xaac026829f051a 0x28c2b980330086 0x19e01e800f0a8a 0x19c007808d0ef9) (w 0x18ca01ec043007a 0x41400a4067877a 0x28c0078043002b 0xc7c179828a80e7))) (q (q (w 0x54c25186c306da 0x1c431a855500ce 0x2140e08184810b 0x1cc14f81af0376) (w 0x176c06f82ad0002 0x28c00782ab0aaa 0x2ac01e80330502 0x1340e0801c80e7)) (q (w 0x11a437a40858556 0x108c2a783b908ae 0x99c22680310e66 0xfa415581d7003a) (w 0x6ec038808500ce 0xaac026829f035e 0x156c14080a30086 0x10c0398015025e))))) (q (q (q (q (w 0xf401980a3001e 0x1ab201ec2a90156 0xf40fe80330376 0x28c0078043002a) (w 0xaac22681d6802b 0x10c00a825d025e 0x9c06d400f801e 0x5412e800f045e)) (q (w 0xaac02680c10086 0x4fa007c0a3002a 0xaac026824b0882 0x3e00a800f0086) (w 0xaac026801f0bb5 0x5a40b382010552 0x105c12e8299058e 0x5602180a3001e))) (q (q (w 0xce09c801f0a15 0x134019801f0ad1 0xaac10082a9002a 0xa64163816902ce) (w 0x974051800f082e 0x1a200ac2ad0086 0x105c02180af0006 0x8a00fc0a3001e)) (q (w 0x124c06a40238172 0x7e0218023003e 0xce003800b00d1 0x1ccc13380b30e29) (w 0x2a40018028807b 0x99c399803d0066 0x10c00f809f002a 0xe051800f082e)))) (q (q (q (w 0x134001843d01c5 0xabc051800f0556 0x145c0a786308007 0x2fc397400f8bde) (w 0x143409e854c802b 0xb740c7401f8c86 0x842003c047000e 0xc0ef8029872a)) (q (w 0xe5416a4033802a 0x540018033007b 0x54001803c8067 0xe440888022807b) (w 0x26c00380d88047 0x2e401182110042 0x540018033007a 0x1c1ca81b8800f))) (q (q (w 0xe2003c0150006 0x8e16a80218f4a 0xb52019c2ed000d 0xc01040398f4a) (w 0x1bc1a64021802a 0x14192839306f2 0x29401080b9000e 0xcc00280210172)) (q (w 0x1403582d4800b 0xd92002c003002a 0xa1a003c33d01e2 0x6e400280070f0e) (w 0x1c8c02640078006 0xb8421f84410116 0x14143805301ea 0x1c00181b905aa)))))))) (q (q (q (q (q (q (w 0x8440dc82d500c2 0x48c02240078006 0x24057833d01e2 0x5600181b905aa) (w 0x364010c0bb0139 0x2c013807d0312 0xdc03b80a1040e 0xdec02080c301ea)) (q (w 0x1400a869f050e 0xc10881b905aa 0x2840584015800e 0xce02081bd0236) (w 0xb9401983610695 0xdc013807f00fa 0x8440dc82d50082 0xa1a01ec4530006))) (q (q (w 0x1401e804380c2 0xc10881b905aa 0x3d40788286807b 0x6e40038015007a) (w 0x934003c0050006 0x5400183a2802b 0x2f43494007800e 0xf61af811e802b)) (q (w 0x15341af81010131 0xf61268003007a 0x140ad82b90031 0x2da00cc007002a) (w 0x134220809504d2 0x6600380190572 0x49c02c81430b25 0x64024823d016a)))) (q (q (q (w 0xf400a80050006 0x50c07c4019800e 0xf400c80fb01da 0x140018007002a) (w 0x562208198800f 0x12405a80050b26 0x1440a140198006 0x1415c804d0032)) (q (w 0x19d430940198006 0x6402c8127005a 0xc02480b5047a 0x1d2c036822c8033) (w 0x492016c003016a 0xac1bf403d81d6 0x2d4016803d0026 0xae400a804c8057))) (q (q (w 0x1cac16d801c802b 0x542c8858900da 0x13400380050006 0x5b401583bb0572) (w 0x164a00ac019000e 0x13400283bb00a2 0xae00c80150572 0x39401e816d02e9)) (q (w 0x13400a802b016a 0x5600c80070572 0x1cac16d8443001d 0xc0e782b9009a) (w 0x17c1c9400f802a 0x7c04c40158d1a 0xe5400180150cae 0x3a00cc00f000e))))) (q (q (q (q (w 0x3c1ca80190662 0x6c0038014801f 0x56001800f0f4a 0x10f42208225038d) (w 0xccc10840198006 0x94c1ed401f8006 0xae21881e300f6 0x6e402082d500b6)) (q (w 0x13c400b402d8422 0x6da00bc57903aa 0x1a1425384970466 0x20423f847d03b2) (w 0xf40168000807b 0xa0c00b813b0c6a 0x7400c81c70d3e 0x199410e806f087a))) (q (q (w 0x1c840268771000e 0x14143801f05aa 0xcdc1a880a70112 0xc00780150696) (w 0x2bc1a8401785ca 0x5416a82e5002e 0xb5200bc003001e 0x5410881b900c2)) (q (w 0xaa00ec00f0006 0x20409080010096 0xdbc31384cb0906 0x22434a80190d3e) (w 0x24c2f687710cca 0xa1c02080170ad6 0x8440dc8005003a 0x5416a8721009a)))) (q (q (q (w 0x1c0098003001e 0xd2c19b8351014e 0x1c172821d05ca 0xc1948210802b) (w 0x543468015001e 0x5e0018028802b 0xa1a00ec0150729 0x6e4013819702e6)) (q (w 0x5c0028003003a 0x5c01c800f002a 0x5e00a800f0006 0x7e00780030045) (w 0xca014c0af0331 0x6240c1800b040e 0x364043807f044e 0x4c00a835105d2))) (q (q (w 0xa41438041000e 0xe9c0028017003e 0xc007821104ee 0x45c0c186128057) (w 0xe605d8096805b 0x3c001808b0056 0x9dc009838f003e 0x5e00a8007002e)) (q (w 0x8440dc814705a9 0x7c0148286803f 0xe5416a80050026 0x84144401f8006) (w 0x7c010c02702e6 0xe5416a82110372 0x840dc401f8006 0xe5400182d50422)))))) (q (q (q (q (q (w 0x86003800f002a 0x21c03f81830065 0xe41a882e90057 0x89401482870082) (w 0x1c002801f0042 0xb5404582110372 0xc0078015072a 0x1040154017802e)) (q (w 0xd441748172803f 0x3c00183a7015e 0x1c11580128043 0xb2014c0170062) (w 0xa1c0208007002a 0x8440dc80050042 0xa4001800f003a 0x13400c801e8057))) (q (q (w 0x1c00a80bb0196 0x8440028021050e 0x740dc802b0052 0x5c392800f0006) (w 0x1e001800f0046 0x9c12880370475 0x72c107804f050e 0x6e416a800501ee)) (q (w 0x3e00380030422 0x180402080130235 0x15200ac00701e6 0xa1c0f580ef013e) (w 0x6e416a8007000a 0x10ec04540178006 0x1d43ab81c70076 0x22a00cc21100fe)))) (q (q (q (w 0x6401b82710886 0xa5c158804d0082 0xa4c148800b004a 0x84416a800f002a) (w 0x69c00181b90566 0x5413e8007002e 0x6e400b8211001e 0x22a00ac0070006)) (q (w 0x63422182f105b6 0x94158804d010e 0xc8414982910016 0x1401f81450026) (w 0x104079800f0012 0xb5400381b9002e 0x17b200cc0030422 0x12ec0ec84f50c22))) (q (q (w 0x6418d831100c6 0x5432e866500ca 0x1dc402581bf0002 0xc8414b869f0502) (w 0x1401f81450026 0x104079800f0012 0x6e40038211002e 0x7ec04340198006)) (q (w 0x2c01280190666 0x4c19082930522 0xb54002803f028a 0x1c0798009001e) (w 0x8440dc80170082 0xa4408a40098006 0x1b3c34f40198142 0x15c140829703aa))))) (q (q (q (q (w 0x4c17a84d50642 0xc6c03283290ee2 0xbc03f81d103f6 0xd4000800b004a) (w 0x19940ca819d0346 0x6400a865d001e 0x5c07982110082 0x1c00182d50372)) (q (w 0x1fc19483008003 0xb5c02e401d804a 0x2c149811b0026 0x40048037003a) (w 0x3cc02080150032 0xb54003800f002e 0x600182110372 0x674158820304fd))) (q (q (w 0xa4c13d828701e6 0x1c0028169008e 0xc10881b905aa 0x2ec11b40098002) (w 0x2c0008211013a 0xb540dc80f30032 0x600480070006 0x27c00c80790019)) (q (w 0x414380ef015e 0x6e416a8007000a 0x600480030422 0x84400080410085) (w 0x1400182d50372 0x6a002c7a50003 0xc00080050106 0x88007056a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h55 h59 h95 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,(R (R Z2880 u55 55) u64 64),Z4104⟩,⟨Z402,Z1500,Z3465,Z402⟩,⟨Z668,(R (R Z1899 u97 97) u102 102),Z3896,Z668⟩,⟨(R u18 Z985 18),(R (R Z2377 u102 102) u106 106),Z3981,(R u18 Z985 18)⟩⟩,⟨⟨Z172,(R u82 Z1319 82),(R (R Z2964 u123 123) u125 125),(R Z4123 u43 43)⟩,⟨Z497,Z1542,Z3594,Z497⟩,⟨(R (R Z750 u31 31) u47 47),Z2021,Z3917,(R (R Z750 u31 31) u47 47)⟩,⟨Z1059,(R (R Z2539 u97 97) u114 114),Z4019,Z1059⟩⟩,⟨⟨Z275,Z1369,(R u63 (R u59 Z3031 59) 63),Z4154⟩,⟨Z557,(R (R Z1628 u31 31) u64 64),Z3703,Z557⟩,⟨(R u16 Z790 16),(R (R Z2112 u97 97) u106 106),Z3938,(R u16 Z790 16)⟩,⟨Z1135,(R u100 Z2679 100),(R Z4039 u43 43),Z1135⟩⟩,⟨⟨Z333,Z1436,(R (R Z3225 u125 125) u128 128),Z333⟩,⟨Z628,Z1790,Z3803,Z628⟩,⟨(R u82 Z902 82),Z2307,Z3960,(R u82 Z902 82)⟩,⟨Z1210,(R (R Z2750 u119 119) u125 125),Z4061,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2898,Z4109⟩,⟨(R u1 Z424 1),Z1510,Z3527,(R u1 Z424 1)⟩,⟨Z704,(R u34 Z1910 34),Z3901,Z704⟩,⟨(R u82 Z1007 82),(R u16 Z2450 16),Z3988,(R u82 Z1007 82)⟩⟩,⟨⟨(R u100 Z187 100),(R u82 Z1329 82),Z2978,Z4129⟩,⟨Z518,(R u127 (R u95 Z1583 95) 127),Z3615,Z518⟩,⟨(R u16 Z778 16),(R u100 Z2044 100),Z3922,(R u16 Z778 16)⟩,⟨Z1070,Z2594,Z4024,Z1070⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),Z1375,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4158⟩,⟨Z564,(R u34 (R u1 Z1663 1) 34),Z3738,Z564⟩,⟨(R u16 Z794 16),Z2211,Z3944,(R u16 Z794 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u100 Z2683 100),Z4045,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z345,Z1440,Z3318,Z345⟩,⟨Z645,(R u100 (R u98 Z1829 98) 100),Z3827,Z645⟩,⟨(R u82 Z910 82),(R (R Z2326 u111 111) u125 125),Z3965,(R u82 Z910 82)⟩,⟨Z1214,Z2755,(R Z4068 u43 43),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1271,(R (R Z2910 u119 119) u128 128),(R Z4114 u43 43)⟩,⟨(R u65 Z441 65),Z1532,Z3540,(R u65 Z441 65)⟩,⟨Z715,(R (R Z1982 u47 47) u55 55),(R Z3907 u43 43),Z715⟩,⟨(R u82 Z1012 82),(R (R (R Z2483 u80 80) u108 108) u111 111),Z3998,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z3004,Z4135⟩,⟨Z543,(R u127 (R u95 Z1592 95) 127),Z3637,Z543⟩,⟨(R u16 Z782 16),(R u100 Z2055 100),Z3928,(R u16 Z782 16)⟩,⟨(R u82 Z1108 82),(R (R Z2642 u119 119) u123 123),Z4029,(R u82 Z1108 82)⟩⟩,⟨⟨Z310,Z1412,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4165⟩,⟨Z605,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3759,Z605⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3950 u43 43),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R (R Z2721 u55 55) u61 61),Z4049,Z1182⟩⟩,⟨⟨Z351,Z1447,Z3328,Z351⟩,⟨Z651,(R (R u100 Z1850 100) u108 108),Z3868,Z651⟩,⟨Z934,Z2333,Z3971,Z934⟩,⟨Z1222,Z2768,Z4074,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1282,Z2958,(R Z4119 u43 43)⟩,⟨(R u65 Z450 65),Z1538,Z3574,(R u65 Z450 65)⟩,⟨(R Z720 u80 80),(R (R Z2010 u111 111) u119 119),Z3913,(R Z720 u80 80)⟩,⟨Z1038,Z2512,Z4010,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z1357 59),(R u63 (R u59 Z3019 59) 63),Z4139⟩,⟨Z547,(R u127 (R u95 Z1598 95) 127),Z3680,Z547⟩,⟨(R u16 Z786 16),(R Z2088 u43 43),Z3934,(R u16 Z786 16)⟩,⟨(R u82 Z1119 82),Z2647,Z4033,(R u82 Z1119 82)⟩⟩,⟨⟨Z328,Z1428,(R (R Z3200 u61 61) u64 64),Z328⟩,⟨(R (R Z616 u80 80) u108 108),(R u100 Z1778 100),Z3773,(R (R Z616 u80 80) u108 108)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z3956,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,Z2733,Z4055,Z1191⟩⟩,⟨⟨Z395,(R (R Z1471 u31 31) u61 61),Z3339,Z395⟩,⟨Z657,Z1892,Z3877,Z657⟩,⟨Z963,Z2359,Z3977,Z963⟩,⟨Z1226,(R (R Z2802 u102 102) u114 114),Z4078,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R (R Z2881 u55 55) u64 64),Z4105⟩,⟨(R Z403 u80 80),Z1504,Z3467,(R Z403 u80 80)⟩,⟨Z670,(R (R Z1900 u97 97) u102 102),Z3897,Z670⟩,⟨(R u82 Z997 82),(R (R Z2380 u102 102) u106 106),Z3982,(R u82 Z997 82)⟩⟩,⟨⟨(R u100 Z176 100),(R u82 Z1323 82),Z2965,Z4124⟩,⟨(R (R Z509 u66 66) u106 106),Z1545,Z3596,(R (R Z509 u66 66) u106 106)⟩,⟨(R u95 Z762 95),Z2031,Z3918,(R u95 Z762 95)⟩,⟨Z1063,(R u34 (R u18 Z2551 18) 34),Z4020,Z1063⟩⟩,⟨⟨Z276,Z1370,(R u63 (R u59 Z3036 59) 63),Z4155⟩,⟨Z558,(R u95 Z1633 95),Z3704,Z558⟩,⟨(R u16 Z791 16),(R (R Z2114 u97 97) u106 106),Z3939,(R u16 Z791 16)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2680,Z4040,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z335,Z1437,(R (R Z3226 u125 125) u128 128),Z335⟩,⟨Z630,Z1792,Z3806,Z630⟩,⟨(R u82 Z903 82),(R (R Z2323 u111 111) u125 125),Z3962,(R u82 Z903 82)⟩,⟨Z1211,(R Z2751 u125 125),Z4063,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,(R (R Z2906 u119 119) u128 128),Z4110⟩,⟨(R u1 Z426 1),Z1515,Z3536,(R u1 Z426 1)⟩,⟨Z706,(R u34 Z1923 34),Z3902,Z706⟩,⟨(R u82 Z1008 82),(R u16 Z2453 16),Z3994,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),Z2992,Z4130⟩,⟨Z529,(R u127 (R u95 Z1586 95) 127),Z3617,Z529⟩,⟨(R u16 Z779 16),Z2046,Z3923,(R u16 Z779 16)⟩,⟨Z1100,(R u59 Z2602 59),Z4025,Z1100⟩⟩,⟨⟨Z300,Z1381,(R (R Z3119 u123 123) u128 128),Z4160⟩,⟨Z593,(R u34 (R u1 Z1666 1) 34),Z3741,Z593⟩,⟨(R u16 Z795 16),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3945,(R u16 Z795 16)⟩,⟨(R u95 Z1160 95),(R u100 Z2690 100),Z4046,(R u95 Z1160 95)⟩⟩,⟨⟨Z346,Z1441,Z3319,Z346⟩,⟨Z646,(R u100 (R u98 Z1837 98) 100),Z3829,Z646⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2328 u111 111) u125 125),Z3966,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1215,Z2761,Z4069,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1274,Z2912,(R Z4115 u43 43)⟩,⟨(R u65 Z443 65),Z1534,Z3542,(R u65 Z443 65)⟩,⟨Z716,(R (R Z2005 u111 111) u119 119),Z3908,Z716⟩,⟨Z1021,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z4000,Z1021⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1345 59),(R (R Z3015 u106 106) u114 114),Z4136⟩,⟨Z544,(R u127 (R u95 Z1594 95) 127),Z3641,Z544⟩,⟨(R u16 Z783 16),(R u100 Z2056 100),(R Z3929 u43 43),(R u16 Z783 16)⟩,⟨(R u82 Z1109 82),(R Z2644 u123 123),Z4030,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,Z1424,Z3177,Z4167⟩,⟨(R Z612 u80 80),Z1746,Z3761,(R Z612 u80 80)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),Z3951,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1186,(R (R Z2722 u55 55) u61 61),Z4050,Z1186⟩⟩,⟨⟨Z352,Z1453,Z3333,Z352⟩,⟨Z652,Z1852,Z3873,Z652⟩,⟨Z952,Z2339,Z3972,Z952⟩,⟨Z1223,Z2783,Z4075,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1285,(R (R Z2959 u123 123) u125 125),(R Z4120 u43 43)⟩,⟨(R u65 Z452 65),Z1539,Z3575,(R u65 Z452 65)⟩,⟨(R Z721 u80 80),Z2011,Z3914,(R Z721 u80 80)⟩,⟨Z1053,Z2525,Z4014,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R u59 Z1361 59),(R u63 (R u59 Z3023 59) 63),Z4140⟩,⟨Z548,(R u127 (R u95 Z1599 95) 127),Z3682,Z548⟩,⟨(R u16 Z787 16),Z2102,Z3935,(R u16 Z787 16)⟩,⟨(R u82 Z1120 82),Z2665,Z4034,(R u82 Z1120 82)⟩⟩,⟨⟨Z329,Z1430,(R (R Z3201 u61 61) u64 64),Z329⟩,⟨(R (R Z617 u80 80) u108 108),(R u100 Z1780 100),Z3774,(R (R Z617 u80 80) u108 108)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2297 u47 47) u61 61),Z3957,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2736,Z4056,Z1192⟩⟩,⟨⟨Z398,(R (R Z1473 u31 31) u61 61),Z3341,Z398⟩,⟨Z659,Z1893,Z3879,Z659⟩,⟨Z964,Z2365,Z3978,Z964⟩,⟨Z1227,(R (R Z2804 u102 102) u114 114),(R Z4081 u43 43),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R (R Z2883 u55 55) u64 64),Z4106⟩,⟨(R Z404 u80 80),Z1507,Z3488,(R Z404 u80 80)⟩,⟨Z702,(R (R Z1901 u97 97) u102 102),Z3899,Z702⟩,⟨(R u82 Z998 82),(R (R Z2381 u102 102) u106 106),Z3984,(R u82 Z998 82)⟩⟩,⟨⟨Z184,(R u82 Z1325 82),Z2966,Z4127⟩,⟨(R (R Z510 u66 66) u106 106),Z1546,Z3613,(R (R Z510 u66 66) u106 106)⟩,⟨(R u95 Z767 95),(R u100 Z2042 100),Z3919,(R u95 Z767 95)⟩,⟨Z1065,(R u34 (R u18 Z2557 18) 34),Z4022,Z1065⟩⟩,⟨⟨Z281,(R u95 Z1372 95),Z3071,Z4156⟩,⟨Z559,(R u95 Z1637 95),Z3733,Z559⟩,⟨(R u16 Z792 16),(R (R Z2115 u97 97) u106 106),Z3940,(R u16 Z792 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u100 Z2681 100),Z4041,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z341,Z1438,(R (R Z3227 u125 125) u128 128),Z341⟩,⟨Z632,(R u100 (R u98 Z1826 98) 100),Z3823,Z632⟩,⟨(R u82 Z906 82),(R Z2324 u111 111),Z3963,(R u82 Z906 82)⟩,⟨Z1212,(R (R Z2752 u119 119) u125 125),Z4064,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,(R (R Z2907 u119 119) u128 128),Z4112⟩,⟨(R u65 Z434 65),Z1528,Z3538,(R u65 Z434 65)⟩,⟨Z707,Z1958,Z3903,Z707⟩,⟨(R u82 Z1009 82),(R (R Z2456 u47 47) u64 64),(R Z3995 u43 43),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2995,Z4131⟩,⟨Z539,(R u127 (R u95 Z1588 95) 127),Z3619,Z539⟩,⟨(R u16 Z780 16),Z2047,Z3924,(R u16 Z780 16)⟩,⟨(R u82 Z1103 82),Z2623,Z4026,(R u82 Z1103 82)⟩⟩,⟨⟨Z308,(R u95 Z1384 95),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4161⟩,⟨Z594,(R u34 (R u1 Z1668 1) 34),Z3756,Z594⟩,⟨(R u16 Z796 16),(R (R Z2218 u108 108) u111 111),Z3946,(R u16 Z796 16)⟩,⟨(R u95 Z1166 95),Z2691,Z4047,(R u95 Z1166 95)⟩⟩,⟨⟨Z347,Z1442,Z3325,Z347⟩,⟨Z648,(R u100 (R u98 Z1838 98) 100),Z3830,Z648⟩,⟨Z917,Z2329,Z3969,Z917⟩,⟨Z1217,Z2762,Z4070,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1277,Z2946,(R Z4116 u43 43)⟩,⟨(R u65 Z446 65),Z1535,Z3543,(R u65 Z446 65)⟩,⟨(R Z718 u80 80),(R (R Z2008 u111 111) u119 119),Z3909,(R Z718 u80 80)⟩,⟨Z1023,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z4005,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u59 Z1350 59),(R (R Z3016 u106 106) u114 114),Z4137⟩,⟨Z545,(R u127 (R u95 Z1595 95) 127),Z3644,Z545⟩,⟨(R u16 Z784 16),(R Z2061 u102 102),Z3930,(R u16 Z784 16)⟩,⟨(R u82 Z1113 82),(R (R Z2645 u119 119) u123 123),Z4031,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,Z1426,(R (R Z3198 u61 61) u64 64),Z317⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z1770 u36 36) u43 43),Z3763,(R (R Z613 u80 80) u108 108)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2236,Z3952,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1189,(R (R Z2724 u55 55) u61 61),Z4053,Z1189⟩⟩,⟨⟨Z383,(R (R Z1469 u31 31) u61 61),Z3335,Z383⟩,⟨Z653,Z1866,Z3874,Z653⟩,⟨Z961,Z2345,Z3975,Z961⟩,⟨Z1224,Z2788,Z4076,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1288,(R (R Z2960 u123 123) u125 125),(R Z4121 u43 43)⟩,⟨Z455,Z1540,Z3589,Z455⟩,⟨(R Z723 u80 80),Z2019,Z3915,(R Z723 u80 80)⟩,⟨Z1057,(R (R Z2537 u97 97) u114 114),Z4016,Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R Z1362 u31 31),(R u63 (R u59 Z3025 59) 63),Z4141⟩,⟨Z551,(R u95 Z1600 95),Z3684,Z551⟩,⟨(R u16 Z788 16),Z2103,Z3936,(R u16 Z788 16)⟩,⟨(R u82 Z1121 82),(R Z2671 u36 36),Z4035,(R u82 Z1121 82)⟩⟩,⟨⟨Z330,Z1432,Z3220,Z330⟩,⟨Z618,(R u100 Z1781 100),Z3800,Z618⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2299 u47 47) u61 61),Z3958,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1200,(R (R Z2747 u119 119) u125 125),Z4059,Z1200⟩⟩,⟨⟨(R Z400 u80 80),(R u95 Z1474 95),Z3460,(R Z400 u80 80)⟩,⟨Z664,Z1894,Z3881,Z664⟩,⟨Z969,Z2371,Z3979,Z969⟩,⟨Z1228,(R (R Z2805 u102 102) u114 114),Z4091,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1247,(R (R Z2884 u55 55) u64 64),Z4108⟩,⟨(R Z405 u80 80),Z1509,Z3496,(R Z405 u80 80)⟩,⟨Z703,(R (R Z1903 u97 97) u102 102),Z3900,Z703⟩,⟨(R u82 Z1000 82),Z2435,Z3986,(R u82 Z1000 82)⟩⟩,⟨⟨(R u100 Z185 100),(R u82 Z1328 82),Z2977,Z4128⟩,⟨Z512,Z1548,Z3614,Z512⟩,⟨(R (R Z772 u80 80) u111 111),(R u100 Z2043 100),Z3921,(R (R Z772 u80 80) u111 111)⟩,⟨Z1069,(R u34 (R u18 Z2561 18) 34),(R Z4023 u43 43),Z1069⟩⟩,⟨⟨Z287,(R u95 Z1373 95),Z3112,Z4157⟩,⟨Z562,(R (R Z1658 u80 80) u128 128),Z3735,Z562⟩,⟨(R u16 Z793 16),(R u34 Z2119 34),Z3942,(R u16 Z793 16)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2682,Z4044,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z342,Z1439,Z3317,Z342⟩,⟨Z634,(R u100 (R u98 Z1828 98) 100),Z3826,Z634⟩,⟨(R u82 Z907 82),(R (R Z2325 u111 111) u125 125),Z3964,(R u82 Z907 82)⟩,⟨Z1213,Z2753,Z4067,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1268,(R (R Z2909 u119 119) u128 128),Z4113⟩,⟨(R u65 Z437 65),Z1529,Z3539,(R u65 Z437 65)⟩,⟨Z714,(R (R Z1979 u47 47) u55 55),Z3906,Z714⟩,⟨(R u82 Z1011 82),(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z3996 u43 43),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1334 82),Z2998,Z4132⟩,⟨Z542,(R u127 (R u95 Z1589 95) 127),Z3633,Z542⟩,⟨(R u16 Z781 16),(R u100 Z2054 100),Z3925,(R u16 Z781 16)⟩,⟨(R u82 Z1107 82),(R (R Z2641 u119 119) u123 123),Z4028,(R u82 Z1107 82)⟩⟩,⟨⟨Z309,Z1394,(R (R Z3121 u108 108) u123 123),Z4163⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),Z3758,Z599⟩,⟨(R u16 Z797 16),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3949,(R u16 Z797 16)⟩,⟨(R u95 Z1172 95),(R u100 Z2693 100),Z4048,(R u95 Z1172 95)⟩⟩,⟨⟨Z350,Z1444,Z3327,Z350⟩,⟨Z650,(R u100 (R u98 Z1841 98) 100),Z3866,Z650⟩,⟨Z922,Z2332,(R Z3970 u43 43),Z922⟩,⟨Z1218,Z2767,Z4073,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1280,Z2948,(R Z4118 u43 43)⟩,⟨(R u65 Z447 65),Z1536,Z3553,(R u65 Z447 65)⟩,⟨(R Z719 u80 80),(R (R Z2009 u111 111) u119 119),Z3912,(R Z719 u80 80)⟩,⟨Z1032,Z2488,Z4006,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1356 59),(R (R Z3017 u106 106) u114 114),Z4138⟩,⟨Z546,(R u127 (R u95 Z1597 95) 127),Z3668,Z546⟩,⟨(R u16 Z785 16),Z2064,Z3931,(R u16 Z785 16)⟩,⟨(R u82 Z1115 82),(R (R Z2646 u119 119) u123 123),Z4032,(R u82 Z1115 82)⟩⟩,⟨⟨Z320,Z1427,(R (R Z3199 u61 61) u64 64),Z320⟩,⟨(R (R Z614 u80 80) u108 108),(R u100 Z1777 100),Z3765,(R (R Z614 u80 80) u108 108)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2242,Z3955,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,(R (R Z2726 u55 55) u61 61),(R Z4054 u43 43),Z1190⟩⟩,⟨⟨Z389,(R (R Z1470 u31 31) u61 61),Z3337,Z389⟩,⟨Z654,Z1874,Z3875,Z654⟩,⟨Z962,Z2358,Z3976,Z962⟩,⟨Z1225,Z2794,Z4077,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1316 82),(R (R Z2961 u123 123) u125 125),(R Z4122 u43 43)⟩,⟨Z486,Z1541,Z3591,Z486⟩,⟨Z724,Z2020,Z3916,Z724⟩,⟨Z1058,(R (R Z2538 u97 97) u114 114),Z4017,Z1058⟩⟩,⟨⟨Z244,(R u95 Z1368 95),(R u63 (R u59 Z3029 59) 63),Z4153⟩,⟨Z556,Z1606,Z3686,Z556⟩,⟨(R u16 Z789 16),Z2106,Z3937,(R u16 Z789 16)⟩,⟨Z1129,Z2678,Z4038,Z1129⟩⟩,⟨⟨Z331,Z1433,(R (R Z3224 u125 125) u128 128),Z331⟩,⟨Z621,Z1789,Z3801,Z621⟩,⟨(R u82 Z901 82),(R (R Z2300 u47 47) u61 61),Z3959,(R u82 Z901 82)⟩,⟨Z1202,(R (R Z2748 u119 119) u125 125),Z4060,Z1202⟩⟩,⟨⟨(R Z401 u80 80),(R Z1498 u125 125),Z3462,(R Z401 u80 80)⟩,⟨Z667,Z1898,Z3895,Z667⟩,⟨Z970,(R (R Z2376 u102 102) u106 106),Z3980,Z970⟩,⟨Z1230,Z2875,(R Z4103 u43 43),Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
