import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 92919001391241) (lf 13490512009) (lf 10603986974) (lf 92919001391241)) (node (lf 972878684850667668) (lf 118761685926038) (lf 1876064) (lf 972878684850667668)) (node (lf 100067236446375) (lf 139104127639757) (lf 100067236446375) (lf 100067236446375)) (node (lf 12416622741) (lf 3375457) (lf 12416622741) (lf 12416622741))) (node (node (lf 11611119757) (lf 15772377291) (lf 128654538260526) (lf 11611119757)) (node (lf 86322065875085) (lf 990912328639266970) (lf 86322065875085) (lf 86322065875085)) (node (lf 129204361732267) (lf 7584194641) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107875993) (lf 86871082516496) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 97316511015053) (lf 132505178595533) (lf 138550679928886) (lf 97316511015053)) (node (lf 87421510402190) (lf 995415378645057692) (lf 87421510402190) (lf 87421510402190)) (node (lf 97318524510375) (lf 136905641320661) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115557187741) (lf 95667712540696) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 100066162573463) (lf 133055269994707) (lf 138551351017536) (lf 100066162573463)) (node (lf 6510092317) (lf 127558852591782) (lf 6510092317) (lf 6510092317)) (node (lf 132503030800529) (lf 2072817) (lf 132503030800529) (lf 132503030800529)) (node (lf 106115490054320) (lf 113260167282716) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1171597) (lf 15638143177) (lf 131951999451166) (lf 1171597)) (node (lf 50031738724379) (lf 66526963769369) (lf 16241279072) (lf 50031738724379)) (node (lf 11879653543) (lf 925803) (lf 11879653543) (lf 11879653543)) (node (lf 1396146674501828646) (lf 3539315) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 112711552966797) (lf 15906480331) (lf 138550143057966) (lf 112711552966797)) (node (lf 121506572181645) (lf 1810525) (lf 121506572181645) (lf 121506572181645)) (node (lf 129205167055019) (lf 16175145169) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531963) (lf 105562780467216) (lf 1531963) (lf 1531963))) (node (node (lf 114910844559497) (lf 132505178595473) (lf 15369453626) (lf 114910844559497)) (node (lf 6509813789) (lf 1859683) (lf 6509813789) (lf 6509813789)) (node (lf 792729753094504590) (lf 134706483601589) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115557138589) (lf 113259898847256) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 84122774184073) (lf 16443416787) (lf 126457662455886) (lf 84122774184073)) (node (lf 6510092305) (lf 132506789404841) (lf 6510092305) (lf 6510092305)) (node (lf 102816619602099) (lf 1974465) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745101) (lf 126454307012636) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1269903) (lf 1663051) (lf 100067235512366) (lf 1269903)) (node (lf 120407194837147) (lf 136903762026649) (lf 16108003440) (lf 120407194837147)) (node (lf 12416589993) (lf 876647) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135830) (lf 3449251) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96217938927759) (lf 14832738445) (lf 119858981978166) (lf 96217938927759)) (node (lf 990895282651873420) (lf 68725987057693) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11611234445) (lf 1666395641519816786) (lf 11611234445) (lf 11611234445)) (node (lf 103366643826842) (lf 15369109520) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 936845489248239752) (lf 1080978823360118928) (lf 119859653066816) (lf 936845489248239752)) (node (lf 4362330129) (lf 1876195) (lf 4362330129) (lf 4362330129)) (node (lf 106114751783085) (lf 1693419988130267224) (lf 106114751783085) (lf 106114751783085)) (node (lf 139100905971869) (lf 131951596797976) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 119307280507017) (lf 16443482325) (lf 1753184) (lf 119307280507017)) (node (lf 1482925) (lf 129758144512202) (lf 1482925) (lf 1482925)) (node (lf 133053122248883) (lf 3383707) (lf 133053122248883) (lf 133053122248883)) (node (lf 127008023060679) (lf 138548935098396) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1663131) (lf 15772262603) (lf 119858445107246) (lf 1663131)) (node (lf 12550660251) (lf 1558296054712582170) (lf 128658296356966) (lf 12550660251)) (node (lf 15637749897) (lf 843823) (lf 15637749897) (lf 15637749897)) (node (lf 106115288719541) (lf 3539325) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 13892837519) (lf 114363102478478) (lf 128655075131446) (lf 13892837519)) (node (lf 87421510402190) (lf 139103053766813) (lf 87421510402190) (lf 87421510402190)) (node (lf 15906349229) (lf 134156727894194) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311931) (lf 133050571571216) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 100615985504407) (lf 120410953392339) (lf 128655746220096) (lf 100615985504407)) (node (lf 4362313753) (lf 1892455) (lf 4362313753) (lf 4362313753)) (node (lf 106114751783057) (lf 1711436585662906428) (lf 106114751783057) (lf 106114751783057)) (node (lf 1581121) (lf 95667980976156) (lf 1581121) (lf 1581121))) (node (node (lf 119309428007061) (lf 119311441748119) (lf 16107880560) (lf 119309428007061)) (node (lf 1368103) (lf 1941613) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 3506491) (lf 12685058227) (lf 12685058227)) (node (lf 126458200129735) (lf 105563719991326) (lf 126458200129735) (lf 126458200129735))))) (node (node (node (node (lf 110511187435657) (lf 14564335817) (lf 15369224222) (lf 110511187435657)) (node (lf 972878684850667656) (lf 118761685827734) (lf 15435874400) (lf 972878684850667656)) (node (lf 126455515512999) (lf 9298240007368016167116) (lf 126455515512999) (lf 126455515512999)) (node (lf 16443187381) (lf 3408225) (lf 16443187381) (lf 16443187381))) (node (node (lf 13758603405) (lf 1053962173398221003) (lf 131953073193006) (lf 13758603405)) (node (lf 103914386186389) (lf 120960977617050) (lf 103914386186389) (lf 103914386186389)) (node (lf 12550774955) (lf 7584161873) (lf 12550774955) (lf 12550774955)) (node (lf 106115288703129) (lf 95667175669776) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 97316511015049) (lf 114912858316945) (lf 105565599039546) (lf 97316511015049)) (node (lf 2080612377) (lf 1135028616763703452) (lf 2080612377) (lf 2080612377)) (node (lf 97318524477583) (lf 136905641320629) (lf 97318524477583) (lf 97318524477583)) (node (lf 103916399665309) (lf 100065759117336) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 117659959230615) (lf 133055538430163) (lf 14362984526) (lf 117659959230615)) (node (lf 4362280977) (lf 127008761233574) (lf 4362280977) (lf 4362280977)) (node (lf 132504104607889) (lf 2072769) (lf 132504104607889) (lf 132504104607889)) (node (lf 1679561) (lf 14362574876) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1269901) (lf 14564270217) (lf 133051511095326) (lf 1269901)) (node (lf 50031738740763) (lf 119311441764505) (lf 16643981408) (lf 50031738740763)) (node (lf 12416524455) (lf 925799) (lf 12416524455) (lf 12416524455)) (node (lf 1396146674501828630) (lf 3375481) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10671497359) (lf 14832771277) (lf 105565330604086) (lf 10671497359)) (node (lf 846763051944411276) (lf 68725987057755) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15772016811) (lf 132506789224625) (lf 15772016811) (lf 15772016811)) (node (lf 1414163272303001626) (lf 113259361976336) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 792713258540826760) (lf 132505178579089) (lf 131953878499386) (lf 792713258540826760)) (node (lf 2080579601) (lf 133606435250403) (lf 2080579601) (lf 2080579601)) (node (lf 96768768688270) (lf 9298276040563618513108) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557073053) (lf 10201333784) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 101715094462613) (lf 14295916693) (lf 128656685744206) (lf 101715094462613)) (node (lf 1417385) (lf 136904835915977) (lf 1417385) (lf 1417385)) (node (lf 133602945179827) (lf 138555110064320) (lf 133602945179827) (lf 133602945179827)) (node (lf 1876181) (lf 128653330300956) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1400975) (lf 129206509478091) (lf 105564793733166) (lf 1400975)) (node (lf 12550643867) (lf 1117012018962530504) (lf 16242221170) (lf 12550643867)) (node (lf 11879653513) (lf 876623) (lf 11879653513) (lf 11879653513)) (node (lf 101167352037526) (lf 3375485) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113810124972175) (lf 8707854109071898132620) (lf 12214599734) (lf 113810124972175)) (node (lf 8117414155484147122316) (lf 139103053766869) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 1666395641519816754) (lf 15906218155) (lf 15906218155)) (node (lf 103366643761306) (lf 126453501706256) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 99516339658901) (lf 1080978823360086160) (lf 12885688384) (lf 99516339658901)) (node (lf 6509813777) (lf 1908965) (lf 6509813777) (lf 6509813777)) (node (lf 97318524526737) (lf 136904835801273) (lf 97318524526737) (lf 97318524526737)) (node (lf 139100905906333) (lf 133051108442136) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 119309428007063) (lf 14832803989) (lf 1876182) (lf 119309428007063)) (node (lf 1876141) (lf 129758144512170) (lf 1876141) (lf 1876141)) (node (lf 133053390684339) (lf 3408183) (lf 133053390684339) (lf 133053390684339)) (node (lf 127008023109831) (lf 95668115193886) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1663147) (lf 129207314800843) (lf 11677728814) (lf 1663147)) (node (lf 14698143899) (lf 121510733439179) (lf 131956831289446) (lf 14698143899)) (node (lf 1400875) (lf 647215) (lf 1400875) (lf 1400875)) (node (lf 101717107974297) (lf 3383707) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13892968591) (lf 114363102445710) (lf 131953610063926) (lf 13892968591)) (node (lf 10671571094) (lf 139103053717661) (lf 10671571094) (lf 10671571094)) (node (lf 15906218125) (lf 134156727763122) (lf 15906218125) (lf 15906218125)) (node (lf 68723570860061) (lf 138548129792016) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 118208171548823) (lf 133605092925651) (lf 131954281152576) (lf 118208171548823)) (node (lf 6509797401) (lf 127008828350631) (lf 6509797401) (lf 6509797401)) (node (lf 132503030849681) (lf 1711436585126035516) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953559225) (lf 100066027552796) (lf 12953559225) (lf 12953559225))) (node (node (lf 119309428007049) (lf 119311441649815) (lf 16242098290) (lf 119309428007049)) (node (lf 127005338443943) (lf 139104396091627) (lf 127005338443943) (lf 127005338443943)) (node (lf 12148170901) (lf 3522875) (lf 12148170901) (lf 12148170901)) (node (lf 14027399367) (lf 113260301500446) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 109962438246537) (lf 15638077641) (lf 126454441230366) (lf 109962438246537)) (node (lf 972878684850651272) (lf 118211594469526) (lf 15704342624) (lf 972878684850651272)) (node (lf 126456052383911) (lf 9298240007368016167084) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443220149) (lf 3440993) (lf 16443220149) (lf 16443220149))) (node (node (lf 95118293082253) (lf 14027432139) (lf 133052584837166) (lf 95118293082253)) (node (lf 103914386186381) (lf 120960977551514) (lf 103914386186381) (lf 103914386186381)) (node (lf 15772000427) (lf 16175177937) (lf 15772000427) (lf 15772000427)) (node (lf 106115288604825) (lf 100065222246416) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 97316510998665) (lf 132505178595529) (lf 113262180548666) (lf 97316510998665)) (node (lf 2080612369) (lf 1135028616763637916) (lf 2080612369) (lf 2080612369)) (node (lf 792729753094504590) (lf 139104664576213) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103916399599773) (lf 102264782405656) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 117659959279767) (lf 14564368595) (lf 13825212494) (lf 117659959279767)) (node (lf 6509764625) (lf 1908841) (lf 6509764625) (lf 6509764625)) (node (lf 1466419) (lf 2040049) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 10469769244) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1400973) (lf 15638012041) (lf 136350046027806) (lf 1400973)) (node (lf 10671595675) (lf 119311441666201) (lf 16912449632) (lf 10671595675)) (node (lf 11342766217) (lf 925775) (lf 11342766217) (lf 11342766217)) (node (lf 1396146124410372118) (lf 3408249) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11745239183) (lf 15906513101) (lf 113261912113206) (lf 11745239183)) (node (lf 990878240020267148) (lf 53332555816989) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15772115115) (lf 1085497268139327664) (lf 15772115115) (lf 15772115115)) (node (lf 1414163272302936090) (lf 14362476560) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 936828446616682632) (lf 132505178546321) (lf 113262583201856) (lf 936828446616682632)) (node (lf 4362330137) (lf 133056343867619) (lf 4362330137) (lf 4362330137)) (node (lf 96768768655502) (lf 9298276040562678857908) (lf 96768768655502) (lf 96768768655502)) (node (lf 139101174472877) (lf 126454038577176) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 119307280507029) (lf 14832836821) (lf 131955220676686) (lf 119307280507029)) (node (lf 1482921) (lf 136904835915945) (lf 1482921) (lf 1482921)) (node (lf 133603213631667) (lf 3514795) (lf 133603213631667) (lf 133603213631667)) (node (lf 125358554317000) (lf 131951865233436) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 1663119) (lf 13893214411) (lf 113261375242286) (lf 1663119)) (node (lf 14698127515) (lf 1117012018828214424) (lf 16644874360) (lf 14698127515)) (node (lf 15637815465) (lf 876591) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 3391869) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 113811198713999) (lf 1695823) (lf 15369420854) (lf 113811198713999)) (node (lf 990895282651824268) (lf 121510733455517) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685025453) (lf 1666395641519685682) (lf 12685025453) (lf 12685025453)) (node (lf 102816283967642) (lf 128652524994576) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 117108525703317) (lf 1080978823225868432) (lf 15369502784) (lf 117108525703317)) (node (lf 6510092319) (lf 1941733) (lf 6510092319) (lf 6510092319)) (node (lf 106114751783081) (lf 2072701) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298023808194401697964) (lf 138548666662936) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 101715094446217) (lf 16443416725) (lf 15436791910) (lf 101715094446217)) (node (lf 1876149) (lf 129758144315562) (lf 1876149) (lf 1876149)) (node (lf 133053390700723) (lf 3359035) (lf 133053390700723) (lf 133053390700723)) (node (lf 117661570236615) (lf 100066161770526) (lf 117661570236615) (lf 117661570236615)))) (node (node (node (lf 909820593553129612) (lf 14698537163) (lf 15369355310) (lf 909820593553129612)) (node (lf 14698373275) (lf 121510733439131) (lf 131957099724906) (lf 14698373275)) (node (lf 102816082665643) (lf 1974385) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115288719529) (lf 83572547584016) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 113811198828687) (lf 113813011087502) (lf 133053121708086) (lf 113811198828687)) (node (lf 10671571086) (lf 139103053652125) (lf 10671571086) (lf 10671571086)) (node (lf 8707709976289488486540) (lf 133605831098546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115557187765) (lf 85772107743256) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 118209782161559) (lf 133605361377491) (lf 133053792796736) (lf 118209782161559)) (node (lf 4362313745) (lf 127558852821190) (lf 4362313745) (lf 4362313745)) (node (lf 106114751766673) (lf 16980549869) (lf 106114751766673) (lf 106114751766673)) (node (lf 12953559217) (lf 102265050841116) (lf 12953559217) (lf 12953559217))) (node (node (lf 828746454143238280) (lf 118211661586583) (lf 14630518874) (lf 828746454143238280)) (node (lf 127005875314855) (lf 132507057873101) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443154611) (lf 3359067) (lf 16443154611) (lf 16443154611)) (node (lf 14564270279) (lf 14362591262) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 109962438312073) (lf 14027399305) (lf 128653464518686) (lf 109962438312073)) (node (lf 1269787) (lf 1777753) (lf 16107044960) (lf 1269787)) (node (lf 126456052433063) (lf 9298240007367613317292) (lf 126456052433063) (lf 126456052433063)) (node (lf 9002857885867424759956) (lf 3359091) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 112710479126669) (lf 14832738507) (lf 136351119769646) (lf 112710479126669)) (node (lf 103914386137229) (lf 120410617757850) (lf 103914386137229) (lf 103914386137229)) (node (lf 12550791339) (lf 16175177905) (lf 12550791339) (lf 12550791339)) (node (lf 136902151184537) (lf 102264245534736) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 114910844559501) (lf 114912858284177) (lf 12483035194) (lf 114910844559501)) (node (lf 4362330141) (lf 1585320401323098192) (lf 4362330141) (lf 4362330141)) (node (lf 96768768688294) (lf 139104664576181) (lf 96768768688294) (lf 96768768688294)) (node (lf 139100906021021) (lf 105563317338136) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1253401) (lf 14832804051) (lf 15369617486) (lf 1253401)) (node (lf 6510092313) (lf 132506789404873) (lf 6510092313) (lf 6510092313)) (node (lf 63225878470707) (lf 2040001) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876169) (lf 15369207836) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1663117) (lf 8560262142083443769480) (lf 138549069316126) (lf 1663117)) (node (lf 102815008792731) (lf 136903762043033) (lf 15436914790) (lf 102815008792731)) (node (lf 15637749927) (lf 925743) (lf 15637749927) (lf 15637749927)) (node (lf 101167352135846) (lf 3424633) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892722831) (lf 15906611405) (lf 14362787894) (lf 13892722831)) (node (lf 990895282651873428) (lf 68725718605853) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992683) (lf 1990771) (lf 12684992683) (lf 12684992683)) (node (lf 103366643826858) (lf 9664462864) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 936845489248256140) (lf 1080978823360118984) (lf 14362869824) (lf 936845489248256140)) (node (lf 6509813785) (lf 133056612303075) (lf 6509813785) (lf 6509813785)) (node (lf 96218677297294) (lf 2039929) (lf 96218677297294) (lf 96218677297294)) (node (lf 139101174472861) (lf 128653061865496) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 101715094462601) (lf 16443449557) (lf 133054732320846) (lf 101715094462601)) (node (lf 1876137) (lf 9150666052578913616040) (lf 1876137) (lf 1876137)) (node (lf 102266796671155) (lf 3547567) (lf 102266796671155) (lf 102266796671155)) (node (lf 118211393167559) (lf 133051376877596) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1400987) (lf 14698520779) (lf 14362722350) (lf 1400987)) (node (lf 120409073885339) (lf 1558296054712647706) (lf 16913309820) (lf 120409073885339)) (node (lf 15637881001) (lf 843855) (lf 15637881001) (lf 15637881001)) (node (lf 66524816023607) (lf 3416479) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11745353871) (lf 114363102478534) (lf 126456051843126) (lf 11745353871)) (node (lf 87421510402190) (lf 121510733389981) (lf 87421510402190) (lf 87421510402190)) (node (lf 15906250925) (lf 134156727894226) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 131951059927056) (lf 1548349) (lf 1548349))) (node (node (lf 1237015) (lf 1728595) (lf 126456722931776) (lf 1237015)) (node (lf 1946361873) (lf 2007269) (lf 1946361873) (lf 1946361873)) (node (lf 97318524493969) (lf 1711436585663037532) (lf 97318524493969) (lf 97318524493969)) (node (lf 9298010295745849426076) (lf 86871887822876) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 119307280490633) (lf 9003002018649834406036) (lf 15705227370) (lf 119307280490633)) (node (lf 125356406571176) (lf 129207784521898) (lf 125356406571176) (lf 125356406571176)) (node (lf 12416622771) (lf 3391803) (lf 12416622771) (lf 12416622771)) (node (lf 126457663258823) (lf 102265185058846) (lf 126457663258823) (lf 126457663258823)))) (node (node (node (lf 10537279629) (lf 15772278987) (lf 126455514972206) (lf 10537279629)) (node (lf 981886983952629915) (lf 120960977617098) (lf 133057014022256) (lf 981886983952629915)) (node (lf 11745468587) (lf 7584194665) (lf 11745468587) (lf 11745468587)) (node (lf 106115288719513) (lf 85771570872336) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 79724190736521) (lf 1712209) (lf 136351656640566) (lf 79724190736521)) (node (lf 10671538318) (lf 1135028616763703500) (lf 10671538318) (lf 10671538318)) (node (lf 1433647) (lf 68727597867123) (lf 1433647) (lf 1433647)) (node (lf 106115557187757) (lf 86871619387416) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 118209782210711) (lf 119861130461395) (lf 136352327729216) (lf 118209782210711)) (node (lf 6509797393) (lf 127558852821158) (lf 6509797393) (lf 6509797393)) (node (lf 106114751733905) (lf 16980484317) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953526449) (lf 105563585773596) (lf 12953526449) (lf 12953526449))) (node (node (lf 972861642219094152) (lf 118761685926086) (lf 15369715802) (lf 972861642219094152)) (node (lf 127005875364007) (lf 132507057873069) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685090997) (lf 3490139) (lf 12685090997) (lf 12685090997)) (node (lf 15638012103) (lf 119857371365406) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2250c25d04fd 0x7b2251c30b061a 0x7ec11c44a58406 0xc3c20f44a7847a) (w 0xc6421144a98936 0x1022254c4a90616 0x12b624384ab81aa 0x1032257c0d50809)) (q (w 0x90c11c44b181aa 0xe441c744b3806a 0xe4616582dc871f 0xdd225ac28d03d9) (w 0x16c05f43758736 0x12e606a83fc896f 0xf3a25dc21b053d 0x43c17744bd81ce))) (q (q (w 0x6bc00b81b0897f 0x6c612e829e835f 0x8ec14fc2250949 0x130e10a81ec8983) (w 0x7b2262c0150475 0x53a123c243048e 0x4a41fb44c78252 0x91c11b44c987e6)) (q (w 0xc24188849a8997 0x1306260823c899b 0x87411e80110549 0x35406883ae899f) (w 0x134602f80c081a3 0xa0a0c1c1830699 0xbd2269c1fb0406 0x5ba26ac14b002a)))) (q (q (q (w 0x3fc16f44d782ee 0x136e0d180f689b3 0x105c26ec05b0175 0x16c21744df87e6) (w 0x2f2270c0bb00b2 0xdc41c944e3807a 0xdf61cd837c89cb 0xdda1b6c36d06f1)) (q (w 0xdb41bf4377872e 0xde61be839286db 0x136a1bec1f3046d 0xa2c25a437f834a) (w 0x5960b281aa896b 0x122a1cac3970729 0xe5e2198453032e 0x3da26dc0390179))) (q (q (w 0x11cc07b44e782a2 0x125e24b80f688e7 0x13a6204830d07f5 0x2f2275c03b029d) (w 0x4405d44ed806e 0x17c278c0bf09df 0x13d61bb837289e7 0xbca0c6c18d0356)) (q (w 0x5411b44f78596 0xc2420344f98476 0x3fc0a744fb8812 0x101418b83fa89fb) (w 0xfec189840689ff 0x104c18d844c8a03 0xc44185849c8a07 0x127418a84228a0b))))) (q (q (q (q (w 0xc3c18484208a0f 0xbd416745078a0e 0x8b418345098032 0x7a412a450b85aa) (w 0x4c025450d83ca 0xe6c1c3450f801a 0x144607483ac8737 0xe32272c4e5070d)) (q (w 0x3141d7438d872a 0x144e19f840c818b 0x103a28ac20b0009 0x7ec0fc45138a26) (w 0xf8228bc23d0472 0xf2a28cc44d01c2 0x36c1eb40c38186 0x147612281ec8a37))) (q (q (w 0xb321b7c36f06f5 0xdd41c942cd85a2 0x5c00c82f686eb 0x147e10d823c86f7) (w 0x1486009801505ed 0xe820c4c4f50311 0xeba27ac3d701be 0x52a065c4010196)) (q (w 0x97415345238212 0x149e0f9823c8a4b 0x2f2294c0110471 0x7b2295c14b002e) (w 0x7bc11b452d84da 0xdc41c383308a5f 0xdc613381ec8663 0x2f21c3c09b09b5)))) (q (q (q (w 0x6405e45318136 0x53a29ac23d0a67 0xf411e45378256 0x840e580aa8a73) (w 0x14f601580bc8a77 0x7d229fc1bf0365 0x7a4162454183fa 0x3a41d142c38586)) (q (w 0x150e01c80be858b 0x8da2a2c271066d 0x5640a545478436 0x152e16d82cc8a93) (w 0x153610281fb05c1 0x153e13e827b04ed 0xa122a8c201000d 0x148c0a7455383e6))) (q (q (w 0x14a600c85288a47 0x104a05bc02b016d 0x2341ec455581aa 0x7c00e455787e6) (w 0x3f417482de8ab3 0x157602f80be8ab7 0x5ba2afc1bb0355 0x4c17b455b8ab6)) (q (w 0x7dc13f45618472 0x15562aa83f28ac7 0xb7a2b2c1110325 0xce22b3c2ed01fa) (w 0xb722b4c34302d6 0x12fc171456b83ea 0xb1420944bf85ba 0xcf40be834c858b)))))) (q (q (q (q (q (w 0xd8c209456d866e 0x3842ab84de8adf 0x15413b44df81aa 0x155e00d82f084ef) (w 0xda4254457185e6 0x15d60f9827e8ae7 0x155a2bbc37506b1 0x2fa27bc4f70596)) (q (w 0xb5c1a545578022 0x60e16b81828697 0xbba16bc2d70699 0xb5418342ef85a6) (w 0xc0e16a8302860f 0x14da182c2d50609 0xb44167434d806e 0x142600b8508859f))) (q (q (w 0x15122afc0890abd 0x9a419e454584ce 0xde414c42698672 0x6ec157808906b6) (w 0xa6600480ac8113 0xde617b8133060d 0x12ec283457985e2 0x15f600c823c8af7)) (q (w 0x7b22bcc21b0af1 0x9da15ec2bb057a 0xf0213bc34504b6 0x104c26fc0e709be) (w 0x10a42c0c3630aff 0x1616131827e8b07 0x108c2bfc3690afd 0xb2c1784587861a)))) (q (q (q (w 0xd1412d83368b13 0x2f400a82a4868b 0x1636070856e8b17 0xb7a2c7c1c901ed) (w 0x4020ffc2e303fe 0x61416b459181d6 0x6cc0bc81708b27 0x24c0d94595836a)) (q (w 0x16122ccc12d0b2f 0x106a2cdc1e503e2 0xad40f645878b0e 0x24405d459d856e) (w 0x162e048858a8b3f 0x5ca2d0c10105bd 0x6560ca819302ee 0x129214fc265053d))) (q (q (w 0x20a252c26d0456 0x8ac0f645a38002 0x169e012804a8b4b 0xb722d4c0330179) (w 0x99425d45ab83e6 0x16b6017823c8977 0x16be0f984c506f9 0xd9c20984df0835)) (q (w 0x16c62ce82a489bf 0xcfc1a8831f06ad 0x158610f8560863f 0x95c1c082c90661) (w 0x12942bd82c7097e 0x7cc1be823f0406 0x105420e82870952 0x109c212833f0b0e))))) (q (q (q (q (w 0xe0613684ba8663 0xe141ca838f063d 0x1052163c2c70706 0x143218fc5870b5e) (w 0xe0e0f98585005e 0xe0c14382c70b05 0x105421184df084e 0x109418f823f0b0e)) (q (w 0x87c29343838836 0x12a42c384150706 0xc1a1c1c41b0afe 0x95417a854d0b22) (w 0xbc009805d0456 0xa0c14483c1099e 0x106c1aa8331058e 0x7cc26f8427084a))) (q (q (w 0x86c1be823f0a4e 0x108c2c384150706 0x9641c08574847f 0x8fc120824503da) (w 0x10741be85810852 0x10541c1821b0836 0x1604285423f8b0e 0xbdc0998561064a)) (q (w 0x86c11f82cd05e2 0x161c20a841b0706 0x86c29482a4847f 0x8fe11f8416864b) (w 0xd62198c21d06f9 0x81425f4359867e 0x16ac2d78329040b 0x105420b841d03e6)))) (q (q (q (w 0x8fc16784df0b0e 0xca4188841e8653 0xb0211fc23f0842 0xe341a8432983ca) (w 0xb1c190832306ae 0x137c21342c7867e 0xc8e113852c8643 0xb2c1c88205063d)) (q (w 0x161c20a81f3083a 0x8fc190834f0a0e 0x8e2102c4a9082e 0xd0419b423f843e) (w 0x90428e431f84b6 0x916122852e8643 0x106a1a0c17902dd 0xdc2102c2050afe))) (q (q (w 0x254152434f844e 0x10821b8c21b06af 0x244152821b0622 0x106415482b107b2) (w 0x105420d82050556 0x99413140918b0e 0xb7410484be8707 0xe360848100870b)) (q (w 0x105a1c7c22d03d9 0x81415584190662 0xcc62c384150836 0x141c04883690aa9) (w 0xaa41928331083e 0x106c10282ab0832 0x141a048c587082a 0xda4162432586e2))))))) (q (q (q (q (q (q (w 0x105404883250492 0xaac20c82a90b0e 0x81421482b107b2 0x87411c40918836) (w 0xe8c074856e858b 0xcc604685a8864b 0xd8c20980d507e6 0x24410282ad07b2)) (q (w 0xc942c384150836 0xab620d84190122 0xf641b1858b0aa9 0xaa404882ad0b1a) (w 0x2aa048c41b040a 0x23405e42058392 0xfd4192c02b055b 0x38406a83a507b6))) (q (q (w 0x10cc1b8c42b01d2 0xdc21cac43b06d2 0xf0a1d1c44106c6 0x441d280e509c2) (w 0x6d2209c4330056 0xc3c20844158252 0xda42a484198876 0xf6c20980e10856)) (q (w 0xbda20dc017011a 0x106c219441d8596 0x37c219441b874a 0x2f420d808d07b6) (w 0x84c25944138826 0x107e21a80f68837 0xf0c20980cf07e9 0x10d425a84218866)))) (q (q (q (w 0xe92211c42f03c6 0x50c1c6442781a6 0x9bc1328336871b 0xfd4069843284cb) (w 0xc3c1ca44298826 0x10a41d280350822 0xc341ca44418476 0x1104259c42d072b)) (q (w 0x104c06983f48883 0x12fe06a83f48977 0x109a267c15b0295 0xb2c13244df8492) (w 0x7b4121842684cb 0x10b42208423086a 0x109e20983f5072a 0x10fc06782910785))) (q (q (w 0x10f414382ab058e 0xe8c185843704ca 0x10cc21384df0876 0xfd41ca842d0882) (w 0x4426042918826 0x12941c0821b054a 0xe5421684350882 0xe0414884308703)) (q (w 0x92425d83a48523 0x10ec189842d0866 0x110414884390612 0xe0601d823c8523) (w 0xa441cac1f3085d 0x10ec18584370747 0x148c082814e884f 0x12d407283c28863))))) (q (q (q (q (w 0x10cc1d283a303f2 0x8e421382490482 0xec1488423086a 0x9061ca843683f3) (w 0x7e410f84390622 0xc6412041f98522 0x7e614881f90822 0x12ca120c41307e9)) (q (w 0x44c2a841f983f2 0x107a148c04d009e 0xde21cac1cb0392 0x51a1bcc5890596) (w 0x69420f43a381f6 0x31c20044118346 0x99c2d240c787ca 0x5ba209c2a7054a))) (q (q (w 0x5f619e833702fa 0xa0a19ec0170861 0x64a14fc23b053e 0xe429a442381fe) (w 0xb8c0878100884f 0x77c025443785ba 0xebc06e83e48873 0x38e07183ae81bb)) (q (w 0x5c20c4c1890355 0x6d60d981b5037a 0xb8a21ec22f060d 0x7ec209443f83e6) (w 0x10da220c23d0472 0x5cc0c844b383e6 0x65408180ed0216 0xb4c2d5848e8207)))) (q (q (q (w 0xa7c2a9410b85a2 0xb8214fc1f30a4e 0x7c414144bb83e6 0x986133826089bf) (w 0x1386179822905ed 0x113228ec0db07bd 0x148e23283fb01aa 0xea2297c02700a1)) (q (w 0x14d622983f901a6 0x3da17fc2ff05e5 0x55427345518926 0x112622480f689cf) (w 0x6cc2aac0110295 0x47620180f7023a 0x15be14e826704c5 0x10022bdc40301ed))) (q (q (w 0x115407b457f81d2 0xce413481828b03 0xccc27283588307 0xf7c06f83a889cb) (w 0x161e16582de8b07 0x111a2c5c26704bd 0x37c1ce458d8132 0x13b604784ec8b23)) (q (w 0x4722d2c1c103c1 0x4e409b80eb01e2 0x16a61108356823b 0x94612881e304a5) (w 0xfe2129c00300fd 0xefa2d7c3bf01ce 0x3941df45b381ce 0xefe28d83be8b6b)))))) (q (q (q (q (q (w 0xbba126c24d03d9 0xd4c08b851b8412 0x16de15583fe86a7 0x82610481fd0721) (w 0x15ea2dcc0fd02dd 0xde4099812d0ab6 0x156e165858905ee 0x4ec09c80b307ad)) (q (w 0x103c17c83070112 0x16ee0f983fc8113 0x15b22dec22104bd 0x7c42de833706ba) (w 0x6c179840303ca 0x5b42d0435d8596 0xbbc04483f7023a 0x1514179857b05fe))) (q (q (w 0x100c27081ed04d2 0xc6c1f940898596 0xc1c17482df01f6 0xd2413a808901d6) (w 0x7d412d8345066e 0x7b411083ff0032 0x6c17984e106ba 0xfec16584030422)) (q (w 0xd242ad40898b76 0x9a412d8345066e 0x6420b6c2cb03d2 0xbbc2d0816b0306) (w 0x45c0c9421181da 0xce40b780fd05be 0x9f410882d70af6 0x7b417e83010ada)))) (q (q (q (w 0x4ac09681f502da 0x162409985bb0806 0x226165808905ee 0x22604481f107f9) (w 0x2241b285bb09d1 0xbf417381ec8113 0xbbc0f18378822f 0x9a41a18347022e)) (q (w 0x10dc2bd816b0672 0x6c09581250b12 0xb2c171810f0806 0x13a20b6c0890722) (w 0xbcc17b82fb043e 0x5ba0fac2cb02da 0x47607880ff023a 0xce408e830f07e5))) (q (q (w 0x43c17781e505ae 0x1024044839105c6 0x7d4270830701e2 0x476165816d05e6) (w 0xbac0f6831f07f9 0x2241c88403023a 0x476165816d09c2 0xd2419b825b07f9)) (q (w 0x47417f81170af6 0xe44171810f0806 0xb2c0b682f30112 0x43e10d82388113) (w 0x63a08bc013028d 0x164278411d82e6 0x5740e581e080b3 0x72c0e4857a828f))))) (q (q (q (q (w 0x7d609584d482db 0xe8208bc1170299 0x107a068c0d10afe 0xbd2108c15d02be) (w 0x14c0424221845a 0xb8e0cf841084eb 0x1422068c0d10a69 0xa2c13b42e985a2)) (q (w 0x3241f842778576 0xb5c19c42bb891a 0xdc295426984d2 0xbae00b855485af) (w 0x7fe16f81ff05dd 0x164216fc0370559 0xc405f42fb81b6 0xc7e0dd835885ff))) (q (q (w 0xcde17984e1060d 0x145a1a3c49501ed 0x8340034349843e 0xde602e819086bb) (w 0x3da1c8c2d101ed 0x10f417a416982d2 0xa140fe852c87e3 0x4dc17941fd8502)) (q (w 0x4540ff4285866e 0x64c07e8168822b 0xe8c1f941698322 0xc2c18784c9080a) (w 0x7741b4840909f6 0xfee0aa83a287e7 0xfca208c30b0809 0x6fc0de857b0352)))) (q (q (q (w 0xfee09483fa87e7 0x12620c5c1670315 0x3da21bc319062a 0x123c07b443d8902) (w 0x7ec10184a0892b 0x100406683ca8993 0xbcc1938284819b 0x9be137834a850b)) (q (w 0x2bc0558027057d 0xc6c18a846a864f 0x13c601884ce89ab 0x4ee09d8137009d) (w 0x12e2284c02b017d 0xda4227847105ae 0xb5c0ad851085af 0x11e41b4844f08e2))) (q (q (w 0x12e601882ac85af 0x3841fe83ad07c6 0x144623880d501d2 0x45228bc0ff022d) (w 0x45628b84d901fe 0x113a26cc30f082d 0x7c05545118a22 0x144628884d88a57)) (q (w 0x52a275c12b09d5 0xc405e45358256 0x106e20d85788aab 0x11da2adc5210a69) (w 0x156e2ad84778612 0x7fc0a0828508ed 0xc2c23a855b02aa 0x14441b18367063a)))))))) (q (q (q (q (q (q (q (w 0x144618684628283 0x4ac2adc03b0295 0x144623b85110adb 0x15e618684eb08c5) (w 0x50c2bfc21f0479 0xc34231857905b6 0x50623b85110282 0x13640a0830b08e9)) (q (w 0x50e177856a8283 0xf8a16bc14105ad 0x3841d683fd0662 0x113c23880e901aa) (w 0x5060a0847906d2 0x105c0a0831b08c5 0xbc162414185ae 0x148400b8440858b))) (q (q (w 0x92c12642d785ee 0x13342828498849b 0xeb609385968663 0x13ec20480890821) (w 0x140404484fe87c7 0xc4c184846c8113 0x83610680048823 0x105e18d831908d1)) (q (w 0x11b2227c1530295 0x103a231c31b061e 0x3f408e44718b6e 0x11d601280b0823b) (w 0x141a23bc0010095 0x8ca23cc4a90596 0x15405644cd8032 0x168a27fc2b509b3)))) (q (q (q (w 0x5ac1bc41a18342 0x7c026419b8336 0x133626680b08a0b 0x144607080e9073d) (w 0xf7a2b5c08d016d 0x3241fb45798192 0x34c1cf459187ba 0x4040ff45978192)) (q (w 0xaee15d840e83ff 0x3da27ac59709e9 0x3141f2459785aa 0x116a062c4f50802) (w 0xf1a2d1c3d101ce 0x16ca2dbc0d5019e 0x3241de45b381aa 0x3da1dfc3bf019e))) (q (q (w 0x11fc07b45bb8922 0xec61d880f688ff 0xbec1de80e5073d 0x5740b185ba85f7) (w 0x16d606985b4873f 0x16d41d080cf0739 0xf2406d83e08743 0xf4406d83ec8b6b)) (q (w 0xd1e1b383468b7b 0x15422dfc15d03c1 0x72423f45c18392 0x89c00e45c38396) (w 0x171e0e5858e8b8b 0x16b2150c0950541 0x3b408e45ad843e 0xb7616982dc823b))))) (q (q (q (q (w 0xa0a2e4c50b05e9 0x4b417b45cb83e6 0xda418784088b9b 0x15022e8c0cf0b9f) (w 0xc3c1e8454184f6 0x17442eac3690ba7 0x176618a83ce8baf 0x50a2edc5c703c1)) (q (w 0x3dc2b081e30336 0xb54165850b060e 0x4e409b81e08287 0xda416585710286) (w 0x175c1b4813f0a0e 0x1740a0414386ce 0x50c07e81930337 0x165c2b840fd8bae))) (q (q (w 0x50e0e481cb0722 0x6429480170b91 0x51c029801f0156 0xc3c23183b7073e) (w 0x4740a181e101a6 0x174407e83690ba6 0xc3c06483ec81fb 0xda4283836901fa)) (q (w 0x3f609f8573027e 0x173a08ec36907a1 0xda420440fd81fa 0x3f40cf85d48287) (w 0x14fa07ec3630ba2 0x141a0c9c1230126 0x70609f81c10b32 0x16fa183c3e701ed)))) (q (q (q (w 0x44025439f837e 0x7061b481c08a7f 0x34c1b4830f076d 0xf9c0cd81688b2f) (w 0x165c1cf80c90382 0x15cc07e85d7033e 0x136a07ec5cf027e 0x23405d413f811a)) (q (w 0x66e02f814082d3 0x70617d80fd02d2 0x4ea1cfc02b0a61 0x4ee1828303045a) (w 0x1572181c02b0a65 0x70407e81410056 0x1a02cc0fd00b2 0x1e025804f040e))) (q (q (w 0x139a07ec11906b9 0x4cc07b41c1891e 0x81e0e4843c8267 0xcda1aec1c903c1) (w 0xc5c23643378272 0x119224dc4a30936 0x16ea251c483062e 0xec1a444db8616)) (q (w 0xabe157831e8a63 0x121a18fc31308d1 0xda402c8469861e 0x14ce1b4846880b3) (w 0x78202cc0590121 0xc54048455d82be 0xcc409582848ae7 0x1641b48363059a)))))) (q (q (q (q (q (w 0xecc07283cc850b 0x5ac26d81c08b2f 0xe820e0c15502a2 0x50427981c106f2) (w 0x1641b48159050a 0xcc42b6849a8383 0x7060e081e0850b 0xa121bcc02d0a69)) (q (w 0x1641b481c103ba 0x13ce18584868383 0x7042ccc48306d2 0x4405580c48383) (w 0x56429b834d0012 0x5ac167817b03ba 0x63c28b82d109ce 0xda402c80ff022a))) (q (q (w 0xc2c2cb40ff8382 0xedc07283d0822b 0x136c24a4115822a 0x45401a814b0242) (w 0x1641b483310936 0x6740cf81df0332 0x4c4003411581fe 0x77c28b40078296)) (q (w 0x166407f8059022a 0x16407f81df0a2e 0x3fe2db85ae80b3 0xf1208ac0e50751) (w 0x116a098c44301ce 0x7c027418f8956 0x676017823e8333 0xfe208ac115078d)))) (q (q (q (w 0x3541eb419f8af2 0x115a0cfc19f01c2 0x24c0cf41c1895e 0x20428a807c83bb) (w 0xf46001804c847f 0x133a059c17b0165 0xc7c24c43f9805a 0x12561908236863f)) (q (w 0xc7c188831708d5 0x3a4073839c863f 0x1266124819c873b 0x160a255c545057d) (w 0x35422a44af8a22 0x92416244038806 0xb7616e8384858b 0x12da17fc05b05fd))) (q (q (w 0x7b21c2c05b09de 0xc3424e44558922 0x22c14b449d8822 0x121425e8458852f) (w 0xe8406583ca897b 0x121406a84588197 0x114606a84508743 0x123420780d508c1)) (q (w 0x114622883fe88c3 0xfda267c3a1080d 0x16c0b444db81aa 0x16c2b583a682d3) (w 0x13be221813101d2 0x14460f181e5057d 0xf2a28ac1690585 0xc94071c39d01c6))))) (q (q (q (q (w 0xf1a1cec2c30a2a 0x145622980e50a2a 0xe7428a83250751 0x11621cec3690586) (w 0x11f21d4c44d0626 0x8bc255445188a2 0xcea23ec4f70596 0x99c138836f02ca)) (q (w 0x8bc1ad82bf0732 0x115a0b2c2a905f2 0x6b217cc44d062e 0xa5e045829706da) (w 0x22429183130741 0x46c11382f486b7 0x6e414b82bf02ca 0x158c17c825704ce))) (q (q (w 0x224045835b08fa 0x11441ce85110552 0x1182044c369073a 0x2261b48089073a) (w 0x596208849d08d5 0x11f424d42978112 0x2da044c2970112 0x12c424540b780b6)) (q (w 0x5a41ad429788be 0x9b414a847d0586 0x59214ac0890a22 0xa5623e829506ca) (w 0x105c17a812b0121 0xafc18f8227045e 0x22614a808904da 0x33607f80cd08a5)))) (q (q (q (w 0x3fe044836902c9 0x3fc23e83690935 0x3fe1b080898112 0x59214ac51908c9) (w 0x31c22940ff81fe 0xd7c27b40c7833e 0x8bc1a282c086b7 0xca21b6c4f70596)) (q (w 0xd6c24d432983c6 0x22607f808906c2 0x3fe071811508a5 0x100208ac0c90879) (w 0x30e1df83e50186 0x3661f280d908a5 0xe9a1adc12d05e9 0x35407483f705fe))) (q (q (w 0x22422184470262 0xbfe07d81168263 0xbfc07b84030879 0x56c1d681c3038a) (w 0xb0c09884ed01a2 0x35427783f68263 0x24217fc443088e 0x4c6098839989aa)) (q (w 0xc7a047c08f09b9 0x1692098c3690262 0x4c40b2431f834a 0x111c27782c28263) (w 0x111c22184db0112 0x112a161c3690112 0x22422282c3061a 0x99c13685628587))))))) (q (q (q (q (q (q (w 0xe7618d809084db 0xd6a1d0c4ad08b5 0xafc117835b844e 0x11f428882c304da) (w 0x70424141318262 0xb0e25f84328383 0xe9e22184db088d 0x110c22380e107b9)) (q (w 0x22417f43dd8112 0x1ac055408987ba 0x4c41b1808885ff 0x5941b081308113) (w 0xdb61b6813087bb 0x10461f680e1090d 0xca4136835b0581 0xf74098835f06da))) (q (q (w 0xeb41cc426d8112 0x2240e3835f09ee 0xd8424d813104da 0x12c06840898262) (w 0xabc1ba855e8263 0x6ac1ba8358838f 0xabe00f80ac84db 0x102c1f7856b0771)) (q (w 0x35407080e90653 0x154126804c86b7 0x16c23d435f80d2 0x102c1e9835b06db) (w 0xf4a1adc0d501ce 0xee4072836d86da 0x36c1b64375864a 0x11721b6c37507de)))) (q (q (q (w 0x15421bac3b90a92 0x14c025814702be 0x127a1ccc06900d6 0xeb622e8163061e) (w 0x12c000806f0bb5 0x5c1ba8425075a 0x1174249801f0022 0x15421bac3b907a6)) (q (w 0xc3423743ad8346 0xeb60d283ac87bb 0xfba1bac37507dd 0x57c23b4417803e) (w 0x2ac0e581c90aa2 0xe661f784170732 0x105e05684a50109 0xb401784630849))) (q (q (w 0x14420b8055049a 0x154400080090926 0x10961d681e10392 0x57c2a880530409) (w 0x51a020c4250082 0x10401281cb05fe 0xee41f783750732 0x33c06980c907a6)) (q (w 0xd6c22e836d0816 0x7b4269847a8083 0x9cc03a80510456 0x72c0a380b10156) (w 0x816249815d004a 0x7b424f824307b9 0x20c0288203049a 0x14c2a8815f0002))))) (q (q (q (q (w 0x8141d6849300aa 0x2ac00085c085ff 0x8141d682ff00fa 0xdb62ae855085ff) (w 0x29e1d68053014e 0x4022835d0aa1 0xeb417f80a700fa 0x3241dc83ef040a)) (q (w 0x117405d840b01a6 0x1f2053c04106b6 0x29405081e1008a 0xc8c11c83dc8143) (w 0x78405a80430092 0x400185510392 0x127c249807d0102 0xdb2052c3ad06d2))) (q (q (w 0x28405280a300a6 0x1d429f40a1875a 0x1fc2528050814b 0x1ec140847a840b) (w 0x29405a856f040a 0x57401281cb028e 0xee41f784930142 0xd6c22e80d30192)) (q (w 0x102a050c0a70082 0x10405380a10aae 0x39406d83288143 0x10405083d3019e) (w 0x11e02380b48083 0x1362020c0410911 0x23405640a1803e 0x3b417740a5803e)))) (q (q (q (w 0x6260b38188814f 0x37625780dd08a5 0xbfe0b282cb0935 0x142090c121089d) (w 0x8ea125c0270496 0xcc11d4329871a 0x99c14e825e8067 0xd6e00d823c853b)) (q (w 0x95202cc36700b1 0x4ac17b42038406 0x86c16b4255843e 0x52c08484c685af) (w 0x82c29641298252 0xf32105c07d0102 0xd762028483019e 0xbd2110c2250441))) (q (q (w 0x884127436d8432 0xe36238840086eb 0x31c0688093055d 0xeb620184808733) (w 0x5021dcc1f30281 0x4ac27e43d38a4e 0x17e01e805f0a62 0xf760ac82eb09c5)) (q (w 0x8ee11e82250475 0x4ca0eec09903b9 0x6940f0413385aa 0x8d424e42d582be) (w 0xa1614284a8846b 0x1e0a980eb000d 0xe3e253838f0471 0x104a111c2250445)))))) (q (q (q (q (q (w 0x2d2112c011002a 0x27e04f83ef8016 0x31a201c1090ac9 0x27c057440b8162) (w 0xa9413082a6813f 0xbc409982f684c3 0x10c416d82f68267 0x109c00c8017069a)) (q (w 0xf405f80bd00be 0xc84262824480bf 0xbc06842a783de 0x71e0b381c6869b) (w 0x1fa209c30b091d 0x8ca212c0830302 0x14940444443802a 0x96c1458280888b))) (q (q (w 0x112e073851c888f 0xef41e580e1078d 0x113c22580d8889f 0x6b62bb81ac81b3) (w 0x112e2aa801709e1 0xe0208cc1190419 0x115e0f9820d843e 0x826132820903d9)) (q (w 0xa409e822f0161 0x4f601584b68053 0x31c07380dd089e 0x9961f283df0282) (w 0x37222ec09b018d 0xb6c12a445f805e 0xf641f583e909d6 0xf8418783090616)))) (q (q (q (w 0xe40624255861a 0xf6618683e1005e 0xf841ec82550479 0x2f40634255861a) (w 0x87c18483ea87b3 0x95618683e104aa 0x9541f6836904c9 0x99619b82f284ab)) (q (w 0x16ac21f832b0651 0x8ec0f6432983e6 0x5bc1a080b28477 0x7cc085823a8167) (w 0x14e42a582f68217 0x8ee0f282a683e7 0xa9e13882670675 0x16cc0ec8325089d))) (q (q (w 0xf02071c0e30796 0x12c0ac81630ba6 0xda41ba40fd81fa 0xcae18983ce83b3) (w 0xb840f8829103b2 0xd8c1ea41d98792 0x76407c818d0376 0xf0c02081670a4e)) (q (w 0xbdc2ec418d80b2 0xc5c1e483dd0782 0xc0c0c683cd059a 0x2fc02b8017010e) (w 0x2c07e8099078a 0xf02043c02b017a 0x1641e683190862 0xf2204cc0bd002e))))) (q (q (q (q (w 0x264293841d0656 0x2f400b8303010e 0xf1c1de83bf0056 0x242043c3cb01c6) (w 0x38c1e34099882a 0x22c0dc81aa817b 0x3f6016855881c7 0x63610e859d0541)) (q (w 0x1020d5c4b70281 0xcbc0b941d984ba 0x5ae0b5804082e7 0x10212ec3430081) (w 0xcec02042918672 0xb2e16580408543 0xb3a170c32f0695 0xcbc0b842cf865e))) (q (q (w 0x98e197826282e3 0x5d212dc25b0081 0xcbc1744175865e 0xbde292804085d3) (w 0x1612166c32f0599 0xd140204303865e 0x9de13b80408657 0x166a19bc5890081)) (q (w 0x12840204339865e 0x40e19781028677 0x6d20cac32f0329 0xcbc2b741b5865e) (w 0x60e0c180408687 0x102134c2690081 0x1324020417d82fa 0xd2e2b48040868b)))) (q (q (q (w 0x1021bac41d0081 0x11e402043bd87c6 0x2260448040877f 0x1020d8c1b10081) (w 0xcbc13743c18b0e 0xf0e197859484df 0x9821c1c32f0705 0x11140204261865e)) (q (w 0x8261048040878b 0x7ca1e3c4470081 0xa9c02041f3865e 0x10617f8040854f) (w 0x84c22a841303d9 0x84e198849b0266 0x55e0ab815301ed 0x90621980c90481))) (q (q (w 0x10aa17fc0770099 0x93a197c0d506ce 0x16c0a043c986c2 0xf6a1eac0b9079b) (w 0x9cc10542418482 0x1414120427383d2 0xf8e00f824087b7 0xb0a1f4c1c90421)) (q (w 0x11c1f4842b014a 0x90421a8085094a 0xb0c04683d4808f 0x14c10880a58856) (w 0xf6c1f1804b008e 0xc3421d40478482 0x154123824d085a 0x105a1eac4350482))))))))) (q (q (q (q (q (q (q (q (w 0x10d41f183d50022 0x2121eac0470482 0xb0c21543db83f2 0xf5400f80510422) (w 0x9041ed802b00a6 0x81405a4047808e 0x68c0d28211072a 0x1e40398241086a)) (q (w 0x1cc28482c2840b 0x8121eac42b008e 0x9041ea82e3004a 0x4d40ea4205808e) (w 0x90419282c287ab 0x12c00880aa87b7 0x68c0d28211072a 0xb0a1f4c06b0482))) (q (q (w 0x104e215802b8056 0x11c1f483db0855 0x2fc16143db87c6 0x502015c02b07b6) (w 0x4401481ed09a6 0xe54028804b0026 0x10ac0d282e30422 0x1fc21280550056)) (q (w 0x11c10283e307b6 0xa2015c241086a 0x2ac02a81ed0026 0xdc2014c241086a) (w 0x10cc1208029072a 0x2ac0e484128053 0x904014841f00a6 0x10c00080030022)))) (q (q (q (w 0x292014c02b007e 0xac0008241072a 0x1a4295403f8052 0xac120808d0172) (w 0x1062021c03f0052 0x1bc0f0815902c6 0xfc02182c30856 0xa0421740478056)) (q (w 0x2ac02381f90686 0x135a052c03f0482 0x7b413882a10126 0xb8c0ae804f0456) (w 0xa4a05cc241086a 0xa7405c808104e6 0x2e612080ab086a 0x7b412382270471))) (q (q (w 0x29405c8089078e 0x10cc1fa832f0052 0x10c161842b007e 0xc21a82410b3a) (w 0x82a014c0470056 0xa4013802505c6 0xb0c2158241086a 0x782014c0470086)) (q (w 0x90402980750422 0x11417181e0808f 0x11c01480b5004a 0xfc02182c30856) (w 0xe92014c2410056 0xa621080290852 0x14d2015c11f0ab5 0xfe0768101006e))))) (q (q (q (q (w 0xec2021c15906f1 0x3a41d683e7064a 0x3d4077858101c2 0x84a022c48101e6) (w 0xb4c0f581e70b56 0x11cc07a80ef05a2 0x11e07780f501e6 0x1244023830d08cd)) (q (w 0x332022c04506d2 0x1252023c05d00b2 0x296022823b0986 0x16410e834d0479) (w 0x7c2be80ac8173 0x164063834d01a2 0x3c00c80ac817f 0x97c13580be81df))) (q (q (w 0x132a05cc0b90b16 0x11c05c40bf808a 0x11c13e8140808f 0x29401d83be808f) (w 0x50413e825b0a42 0x2e60a0827d0afe 0x87c11e80110531 0xc0c133826b018a)) (q (w 0x50413c827d0172 0x2e60a0827d0b5a 0x3ac28582b90189 0xa9417a854d0202) (w 0x440098225059a 0x147c10d82d7041a 0x125412380450a8e 0x76412c821b0a8e)))) (q (q (q (w 0x50413e80470172 0xe0428340b9808a 0x96413e849501d7 0x87402280b90282) (w 0x3d61ad814e81e7 0xca401d835b0ab5 0x10c208fc2cf0966 0x47c083803b06b6)) (q (w 0x41e2598106823f 0x41c06381590ab5 0x8f400d8019055e 0x13e408f850d005e) (w 0x9ac05c82cf008e 0x9e413e830304ce 0x31a083c0f30282 0xec07a411f81de))) (q (q (w 0x3d421b809081eb 0x504083843f04fa 0xd3a07ac0b9059e 0xbc05f801f07a2) (w 0x139a083c045048e 0xd6c077855b00a6 0x141c022803b0702 0x2e412380d1018a)) (q (w 0x9f407a825b014a 0x11402380610282 0x3c1e881ec81df 0x53e01780bf042a) (w 0x50413e80ef09f1 0x41c10a82c081df 0xd8c15f40bf817e 0x2fc07580d1042a)))))) (q (q (q (q (q (w 0x29405c80f301de 0x50413e80f504b6 0x53a023c04700c2 0x109a05cc045048e) (w 0x66c02340bf84fa 0x3ac05f806281d7 0x11e02383cd008e 0x4ac02385750661)) (q (w 0x11c02c85750862 0xa2c26040638076 0x18a05fc04504f6 0x18e01d80bf06d2) (w 0x18402385750952 0x3ae1b4805900ca 0x85420b837d0951 0x2fa077c0450046))) (q (q (w 0xa2c05280ef0022 0x1b40398071096a 0x19403180eb04f6 0x296022805900c2) (w 0x73c1a085930541 0x2fe02c8089013e 0x8ac0af858f013d 0x8c0a3804d0096)) (q (w 0x11404980950022 0x73c0e5830481d7 0xb72077c09f0466 0x5c117836d059e) (w 0x24407d853681e7 0x72c132839108c6 0x27c07781c9039e 0x8c05f849b01e6)))) (q (q (q (w 0x5c04a80190022 0xa3c07582510126 0x2fe02284b50516 0x592075c4630121) (w 0x8bc075815503ea 0x7240e580f7015a 0x11425a80230156 0x1b40398071017e)) (q (w 0x184032854104f2 0x242036c0a500b2 0x44c0528463022e 0x1142e34073821a) (w 0xae41708186817f 0x222077c33b02ea 0x6d407740f384c6 0xd8c28840ef80b2))) (q (q (w 0xd9c1e280ef01eb 0x140f28201001e 0x3dc00f80af0156 0x2fc0558021001a) (w 0x184032806f00e6 0x11403680a500b2 0x21429d837e801f 0x1b402c8061001e)) (q (w 0x544075400f808a 0x1714058402183c2 0x55407540238046 0x78401080f700e7) (w 0x3c029806b014a 0x3e022805900c2 0x55408b80fb0935 0x3c05f80a501d6))))) (q (q (q (q (w 0x8601680ea801f 0x434089814501d5 0x2fc051837f010a 0x11400b80110396) (w 0x69403981e080d7 0x9d419c800480e7 0x2440a584e70346 0x59424d846306ea)) (q (w 0x19400c8073008a 0x25400b80a500d6 0x184036800f0022 0x9c4170408580b2) (w 0x27c0448175030e 0x5740ef806901ee 0x2c008804f009a 0x254049806b00e6))) (q (q (w 0x184052806d001e 0xd8c1b3805900ca 0x9d407b40eb808a 0x1140f081470092) (w 0x12403784388093 0x1cc005801101d6 0x294036800f00d6 0xda4042805900c2)) (q (w 0x3e02281ec8017 0x3da024c0450969 0x1142524061808a 0x1b6022859c80d7) (w 0xa7a037c0450579 0x1142204073808a 0x2960228320810b 0x7f2075c0450645)))) (q (q (q (w 0x1142d840ef808a 0x41e022824c81ef 0x105a0a2c04506bd 0x114123414b808a) (w 0x58e02282d6829f 0x8220b2c045071d 0x1140c6419b808a 0x55e0228156831b)) (q (w 0x121a022c04506fd 0x6d624283690612 0x13ec274845707f9 0xc3c048830b080a) (w 0xe8c0b641e58812 0x18c03241e783c2 0x5442bd8053047e 0x1640f3815502b2))) (q (q (w 0x15d402385ca80c7 0x79e10e808480cb 0x7ae032806b06f9 0xb2c076816b0b41) (w 0x7b42dc813283db 0x120a099c2cb0782 0xc3418584650aa6 0xc9407f41ed890e)) (q (w 0xafc13380ee83eb 0x7e617683c081df 0x7f6007819b09bd 0x7f41808219066d) (w 0x4ca102c2cb0656 0x7fa053c16f014e 0x4ac053826901da 0x7f40f184e10452))))))) (q (q (q (q (q (q (w 0x29e165817d04b6 0x66c0fe825b0501 0x8a42e680a68267 0x29e09982cb05fa) (w 0x66e02c81d50815 0x5ac14885930815 0x29c02c84d10336 0x1584290800d078a)) (q (w 0x4940968337045a 0x13840f480170036 0x18200dc2cb0266 0x29e16585670696) (w 0x42408680c10261 0xdec030836703f2 0x31a084c2cb0a42 0x97414880c10166))) (q (q (w 0xf14053810906ce 0x864092812d00e6 0x13841bd8521001a 0x81400d82cb0266) (w 0x6e0a7819c801b 0x8dc13f802f0405 0x34c2044073847a 0x10240648486814f)) (q (w 0xc6c04c40b387da 0x23c2044099846a 0x116c20885a301aa 0x3cc2c540c1890e) (w 0x42604a80c681e7 0x42410e82f70281 0x342084c059070e 0x49616280590072)))) (q (q (q (w 0x29412c818d01b9 0x91416280590472 0x296092821d0282 0xf62092c05908b9) (w 0x4ce02c845f00b2 0x4ca081c0470205 0xec0424125824a 0x4ce0928095043a)) (q (w 0x6340f181ef00e5 0x4240818073843a 0x254084821d04c2 0x2c40bc81728207) (w 0xb3c2d583530322 0x1cc00485a9008e 0x504293806503d6 0x49404a81330206))) (q (q (w 0x260528109043a 0xe1c02c834d0109 0x26004809d043a 0xec10e8527067a) (w 0x50401d821d010a 0x12cc2d482ce8077 0xec004821d03d6 0xb340b18436808f)) (q (w 0xec04880c5008e 0xbdc0f38039005e 0x312017c21d0282 0x5bc078850b058a) (w 0x5940d882b3054e 0xbd40878349059a 0x5c004821d02c6 0x26c04e8011012a))))) (q (q (q (q (w 0xec0488437005e 0x874017801107a6 0xbe0ec82a28013 0x14d401b83790195) (w 0xee16581828073 0xaa40f2808d015d 0xa2418e8255058e 0x1ce02183ba808f)) (q (w 0x1cc023803f0819 0x16407681050076 0x76c0bb818106c6 0xeaa01dc30f0122) (w 0xbea018c031007a 0x12e401fc06705be 0xf7c02183ea808f 0x39c06d8313008e))) (q (q (w 0xf742da4043807e 0x39c06d806707be 0xfe01f80430972 0x13a2021c05f0899) (w 0x53401a804786d2 0xec204405f82b2 0x7841b4836709f6 0x3ec003806102da)) (q (w 0x564023803500ce 0xd741858142800f 0x32c061805f000e 0x36c033803f019a) (w 0x332003c0cf01ca 0x24418780670286 0xda409f846c8077 0xfe048830f0636)))) (q (q (q (w 0x19c01f83690b79 0x1c01d8091061e 0x126425e403f819e 0x19c01f850308b6) (w 0x244187857301ce 0x4fc1d5403f800e 0xc6c01d803f05f6 0x39406780070122)) (q (w 0xda4231400780ce 0x4fc15680370122 0xedc18683aa806f 0xdc1b484e901a6) (w 0xfe05383b68077 0x68c023c00b047d 0xaa02fc0cb00a6 0xc3c048803b02a2))) (q (q (w 0xae01b8369007e 0x15b202fc05f0761 0xed4015805f02aa 0x244184803b01a6) (w 0xdc1b4803f061e 0x17e09580628057 0x101402f81df0ad9 0xc2c048802b09f6)) (q (w 0xec1b4803f061e 0xdd2015c0370196 0x6400b853703e6 0xed41d5803109c6) (w 0xc2418680910766 0x13d41db830f0616 0x6aa00cc3690056 0xc3404883e1007a)))))) (q (q (q (q (q (w 0x6406f83ed061e 0xac27a82fb06d2 0x24402184588033 0x116c1878309061a) (w 0x37416f80d08057 0x37409f80d08063 0xc4048831b0756 0xb7c28140318032)) (q (w 0x3442a180dd01a2 0x34401880e9079a 0xc60038019017a 0xde015844b0a05) (w 0x24418d832507c1 0xc401b80e10896 0x104418682948077 0xfe165817c807b))) (q (q (w 0x118c04882df0079 0xde01880370076 0x38412a83cd0ad5 0xc400380bd0056) (w 0x9241dc80328057 0xae01880370056 0xc3c04883b90419 0xac0188499031e)) (q (w 0x63c0ad83788067 0xc6c0488031061a 0xae01580330a46 0x3440168199033d) (w 0x342019c0d1020e 0xca01bc15302a2 0xc3c048403382b6 0xf60f081590077)))) (q (q (q (w 0x5641848039079d 0x1c065830f0122 0xbea01cc007023a 0xc9400c4043810e) (w 0x1e00380390086 0x4fc23282df0739 0x163429e4039800e 0xde40da40438352)) (q (w 0x14cc048405f82b2 0x35c1d7806380be 0x1c1e5803907ca 0x19e1b181d68073) (w 0x32a039c1c704a9 0xe601c800700be 0x1c01c84690121 0x51c103400786d2))) (q (q (w 0x12ec241403983c2 0x21618d831908ca 0x7c055817b035d 0x82043c0930392) (w 0x92c02580510486 0x860008049004e 0x40d2800b0106 0x112046c00702be)) (q (w 0x78404f80750b4e 0x68c0128496813b 0x125a052c1e10162 0x272053c1c90396) (w 0x29c05280bd8022 0x296003808d06c6 0x2f601280bd0161 0x170c0f081a308fe))))) (q (q (q (q (w 0x10f40e580bc8187 0x30c15580390346 0xaa40468007014a 0x7c0584039812a) (w 0x23405f82a90072 0x29604680be8073 0x1c052804503c1 0x1d42698050808b)) (q (w 0x25405880ab00da 0x1c02280250016 0x13a012c0a503c2 0x53c01383270022) (w 0x99c079800f00de 0x9e04f828104a6 0x12403d806b0a5d 0x142013c09f004e))) (q (q (w 0x11605480f3029e 0x9a400884750721 0x98c0228363013a 0x15403c80750502) (w 0x68c26b81a7004e 0x1c005805903c2 0xd1a013c025011a 0x116045816704da)) (q (w 0xe44022836704d1 0x170c1a080a70892 0x73c0e481cb02da 0xe40128027036e) (w 0x9604680590052 0x16940d1819300c1 0x960468007004a 0x234043815d00c1)))) (q (q (q (w 0x14a40444027804a 0x9bc0c3403980d6 0x254037803902ea 0x2ac05a828f051a) (w 0x14c005801f0102 0x9c03080590346 0x940ae808d000e 0x15ea012c08d017e)) (q (w 0x18a013c307022a 0xd409040398192 0x2442328485006b 0x116187830d0612) (w 0xe601c802504a9 0x13ec18780350121 0xe41b4840909d2 0x9400382d5004e))) (q (q (w 0x103428984e4806b 0xb2417984068073 0xd9c20480390612 0x9a2031c16706d2) (w 0xda41de406b8682 0xaec2c882b100c6 0x7340df812f0272 0xd40db80590052)) (q (w 0x18e01283d70802 0xd401283f300cd 0xfec01d406380c6 0xc24242830b0906) (w 0x75c12a80c9090e 0xd4031802706c6 0x952013c369004a 0xd603180250192)))))))) (q (q (q (q (q (q (q (w 0xda401a8045090d 0x106c0484027804e 0xc3c27483ff0592 0x10340b380730072) (w 0x6ec1588309080e 0xa420083f7077a 0x9541b480b300b2 0x941b182bb06ce)) (q (w 0xe618780b2806b 0xda401c805f0121 0x9412a80350192 0x2cc0de803c806b) (w 0x9c0d1803506d2 0x11a012c025000e 0x1c02981a301da 0x45a013c025018a))) (q (q (w 0x8fc03e8155021a 0x9400580c4806b 0x9401a80068017 0xfbc05740358016) (w 0x31401a81db0073 0xe4062403b804a 0xc40424039804a 0x46405f810d0063)) (q (w 0x31401c803b0122 0x76c03e403b804a 0x1c01c800b0076 0x1fc10082828073) (w 0x1c036828d0016 0xee01c8025018a 0x43401a80310121 0x46407a8005034a)))) (q (q (q (w 0xec01c8025000e 0x2440808030806b 0x1640d282eb0063 0x1fc02482310156) (w 0x1f40ed80c50072 0x1c012800b006a 0xe41b4851a8073 0x1fc03e81a7034a)) (q (w 0x77c003800b006a 0x1c005803500fa 0xeec069840e806b 0x85c07b4039891a) (w 0x1042b684848077 0x642438309077e 0x28c01d826300d6 0x14089831f03c2))) (q (q (w 0xa041418201001e 0xd9c1b48055004e 0x2c041835500b2 0x940628007006a) (w 0x78401b8030800b 0x16403082ef0396 0xd9c1b480c5004e 0x940038005051a)) (q (w 0xda400c8468800b 0x3ec142400b804a 0x2440aa8369022e 0x62002c0050016) (w 0x194232400b804a 0x121c185830d0906 0x1c00280790016 0xe2002c369006a))))) (q (q (q (q (w 0xe14012800506c6 0xd5c0634005800e 0x41c1074007800a 0x128c24382e703e2) (w 0x3440668003061a 0x242005c0050a46 0xc3418d818f0066 0x1429180d10016)) (q (w 0x1b415b8049056a 0x31c0038009019a 0x55c1ce4007800a 0x3c001804b0017) (w 0x85c02980550a46 0x7c08f8009002a 0x31c06684610572 0x26003800501a2))) (q (q (w 0xabc058805307a9 0xa6c13f4019803e 0x13402581fb0032 0x13fc024800f0006) (w 0x33400f8015042e 0xd5400280d1018e 0x31c0038009012a 0x16c2cf4007800a)) (q (w 0x241cf80fe8013 0x372004c007000a 0x1400480d9016e 0x1e003809b000e) (w 0x1406c813d01b9 0x3fa012c3250013 0x24012800502d2 0x960f482628013)))) (q (q (q (w 0x9400780ef0141 0x33402e80d1018e 0x13f41ce4027800a 0x340138011002e) (w 0x1c1aa8313099e 0x1740fd81f70a46 0x9e0028009019a 0x3413181e90791)) (q (w 0x74c0e880608063 0xd618984ce8067 0x1c01384610062 0x1740fd81f70a46) (w 0x9e0028009019a 0x2400283130a45 0x15c416d81948063 0x8b401884cf001a))) (q (q (w 0x17401382810092 0x7dc0048005019a 0x41c1b5402783f6 0x344066828b051e) (w 0xe341ac4031800a 0xe6c1b7839301c6 0x59c19f83350712 0x6e4140800d04ae)) (q (w 0x10041bb80e2806f 0x59c0c5802b06e6 0x15c13e803f032e 0x1c22883a7006e) (w 0x1400484610052 0x8b41b2824e806f 0x4c03481308073 0x8ac11082af0032)))))) (q (q (q (q (q (w 0x15c41748365049e 0x344063801f019a 0xa5c01c827d007e 0x7dc0138031006e) (w 0xe6004800503f6 0x341b28025049d 0xdc14b80390502 0x9c01881fb03ee)) (q (w 0xd40048005000e 0x9600480050a46 0xd84013c30d0741 0x9400480050a46) (w 0xc340c781ec804b 0x41c0134031800a 0x334145852301a2 0x62201bc0050012))) (q (q (w 0x27c07c8397036e 0x96c133814906ca 0x22c083815b0052 0x100424384fd028a) (w 0x4ac016828304fe 0x70426780910056 0xc3418b83130636 0x1c22883a7019a)) (q (w 0x7c01b80250a46 0x1400480d1018e 0xde12d827e804b 0xea201cc00505f1) (w 0x114c01c803b8056 0x63a012c025000a 0x1403281c10616 0x12403281c109e6)))) (q (q (q (w 0x33406882430492 0x960128009000a 0x133a01cc00501a1 0x9401c8311033a) (w 0xe600280090382 0x1429183170381 0x6201cc0390012 0x7c028804d0022)) (q (w 0xb2417884ce8033 0xe2c1cd83330626 0xa1c19682e506a2 0xa40b3836b02b6) (w 0xcfc0f585230846 0xa6002829708c2 0xc4c01882fd099d 0xfe40484031800a))) (q (q (w 0xcfc0d6831b0236 0x1184068829706d6 0xd941868486807b 0xaa429183a7007a) (w 0x194044833900de 0x140638039000e 0x114406a808b0012 0x1bc23083a70372)) (q (w 0x1c03280890672 0x1400480c70072 0x10040158500807b 0x2401c8065007a) (w 0xec229402b800a 0xe403280050056 0x6403482808057 0x56c1ce401984c6))))) (q (q (q (q (w 0xee0568011009e 0xec1b080550031 0x1942918025000e 0x344063801f0072) (w 0x9c01580050012 0x2401c80650a46 0x153c01b4019800a 0xc540ad8090804f)) (q (w 0x3c119813b006f 0x6140bf8081004e 0x4d4267803300c2 0x13c1ba80010006) (w 0x27c0088017009a 0x1c01280ad023e 0x344063801f0072 0x6401580050012))) (q (q (w 0x1a40058050802f 0xe40328523004a 0x5c02980d1003e 0x2e0048005018e) (w 0x402881110105 0x4e4221804e8033 0x64019806107aa 0x2c14181f1001e)) (q (w 0x34400f8039004a 0x5c02a80530056 0x2e0048005018e 0x18400781370999) (w 0x13402780010006 0x154005840b0022 0x7c015801700a6 0x2400280c701a2)))) (q (q (q (w 0x4417f400b804a 0x344063840b016a 0x5e014839c8023 0x8bc068807100f6) (w 0x7ac291828b001e 0x31c146806f01d6 0xe7200cc005051e 0x22400c804d005a)) (q (w 0x4407581eb0a46 0xe9c1468039004a 0x344063801f000e 0x4600280090016) (w 0xd34016839d0a45 0x66002800901a2 0x133c11980370609 0x7c044800d023e))) (q (q (w 0x3600280d1018e 0x31c00f811f0465 0x3ac00b402781a2 0x341c18031004e) (w 0x1dc03d81350066 0x13c291800100e2 0x4400c810b009a 0x3441d3800f003e)) (q (w 0xa2c146828f018e 0x2400380050016 0x33401c82d9004a 0x1412003c0050012) (w 0x1b40018345002a 0x33404b802f05ee 0x1c00280d1018e 0x7c04480b08007))))))) (q (q (q (q (w 0x2600380930036 0x34406380fd0739 0x54094839c8017 0x70c29180610016) (w 0xc004801b038a 0x31c049812d01a2 0xfc2004c007000a 0x2240e2821f0932)) (q (w 0x15413b83990156 0xc066812d0012 0x31c00f80070126 0xd4004c00501a2) (w 0x24c00e834d0a46 0x31c00380d1003e 0x70c055400b800a 0xc6c291400d80a6))) (q (q (w 0x4440a58055029e 0x184000850f009a 0x48c09380130122 0x24c068801f001a) (w 0x1c00280cd018e 0x53c02a814a8023 0x13402582230222 0x7bc00740138002)) (q (w 0x8c04480550172 0x1840e280b10156 0x4400580150026 0x24c00f8009001a) (w 0x31c06680070006 0x6ca001c00501a2 0x1c0e280930246 0x82004c005018e)))) (q (q (q (w 0x31c068805d0806 0x92a005c005019a 0x264291400f82c2 0x30418484cf0036) (w 0x1240058171001e 0x404980030516 0x344066800900c2 0x2e00280c7000e)) (q (w 0x31c04983c30005 0x682001c007000a 0x24030800300ba 0x2c00280cd01a2) (w 0x3340638093001a 0x302001c005000e 0x143c26781610612 0x1840008003025a))) (q (w 0x3340038093001a 0x2400280d1018e 0x1406380d1003e 0x10c0ee80ba8003) (w 0x1406c80dd00b6 0x7d2001c0070002 0x1c0008003011e 0x141000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h16 h43 h55 h67 h69 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u80 := (R u16 Z777 16)
  have u82 := Z884
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨Z184,(R u98 Z1829 98),(R Z3972 u112 112),Z184⟩,⟨(R Z614 u80 80),(R (R Z2219 u111 111) u123 123),(R Z4134 u112 112),(R Z614 u80 80)⟩,⟨(R (R Z964 u67 67) u81 81),Z2787,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u82 Z1328 82),Z3758,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u69 Z281 69),(R u69 Z1898 69),Z4029,(R u69 Z281 69)⟩,⟨Z702,(R Z2324 u111 111),Z702,Z702⟩,⟨Z1053,(R u55 Z2862 55),Z1053,Z1053⟩,⟨Z1428,Z3897,Z1428,Z1428⟩⟩,⟨⟨Z382,Z2040,Z4049,Z382⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2377 u112 112),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,Z2994,Z1156,Z1156⟩,⟨Z1529,Z3922,Z1529,Z1529⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z2114 u73 73) u97 97),Z4078,(R (R Z559 u67 67) u73 73)⟩,⟨(R u16 Z793 16),(R (R Z2645 u119 119) u123 123),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1227,(R u128 (R u127 Z3292 127) 128),Z1227,Z1227⟩,⟨(R (R Z1653 u80 80) u95 95),Z3949,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u98 Z1839 98),Z3977,(R u69 (R u65 Z221 65) 69)⟩,⟨Z628,Z2242,(R Z4138 u112 112),Z628⟩,⟨(R u82 Z997 82),(R u63 (R u55 Z2808 55) 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3841,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z293,(R u98 Z1937 98),Z4033,Z293⟩,⟨Z715,Z2329,Z715,Z715⟩,⟨Z1064,(R u128 Z2902 128),Z1064,Z1064⟩,⟨Z1447,Z3903,Z1447,Z1447⟩⟩,⟨⟨Z398,Z2047,Z4058,Z398⟩,⟨(R u16 Z781 16),Z2488,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1178 u119 119),Z3001,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1538,Z3928,Z1538,Z1538⟩⟩,⟨⟨Z593,(R u98 Z2151 98),Z4108,Z593⟩,⟨(R u16 Z797 16),Z2680,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1262,(R u128 (R u127 Z3299 127) 128),Z1262,Z1262⟩,⟨(R u98 Z1739 98),Z3955,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1852,Z4017,(R u69 (R u65 Z231 65) 69)⟩,⟨Z648,Z2265,Z4146,Z648⟩,⟨(R u82 Z1007 82),(R u63 (R u55 Z2817 55) 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3861,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z334,(R u98 Z1949 98),Z4040,Z334⟩,⟨(R Z721 u80 80),Z2345,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u82 Z1108 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3911,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z405 u80 80),(R Z2061 u112 112),Z4069,(R Z405 u80 80)⟩,⟨(R u16 Z785 16),(R u98 (R u82 Z2577 82) 98),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1210,(R (R Z3092 u59 59) u64 64),Z1210,Z1210⟩,⟨Z1545,Z3936,Z1545,Z1545⟩⟩,⟨⟨Z600,(R u98 Z2160 98),(R (R Z4115 u43 43) u112 112),Z600⟩,⟨(R u82 Z910 82),(R (R Z2747 u119 119) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3341,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1780,Z3960,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u69 Z1888 69),Z4024,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u69 Z658 69),(R (R Z2300 u47 47) u61 61),Z4153,(R u69 Z658 69)⟩,⟨(R u82 Z1012 82),(R u63 (R u55 Z2824 55) 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1421,Z3879,Z1421,Z1421⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z2008 u111 111) u119 119),Z4045,(R u69 Z341 69)⟩,⟨(R (R Z772 u80 80) u111 111),Z2365,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1504,Z3915,Z1504,Z1504⟩⟩,⟨⟨Z544,Z2091,Z4074,Z544⟩,⟨(R u16 Z789 16),Z2594,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1216,(R (R Z3200 u61 61) u64 64),Z1216,Z1216⟩,⟨Z1606,Z3943,Z1606,Z1606⟩⟩,⟨⟨Z607,Z2200,(R Z4120 u43 43),Z607⟩,⟨Z917,Z2753,Z917,Z917⟩,⟨(R u82 Z1319 82),Z3595,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3966,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨Z185,(R u98 Z1836 98),Z3974,Z185⟩,⟨(R Z616 u80 80),(R (R Z2221 u111 111) u123 123),(R Z4135 u112 112),(R Z616 u80 80)⟩,⟨(R (R Z966 u67 67) u81 81),Z2800,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u82 Z1329 82),Z3759,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u69 Z282 69),(R Z1899 u97 97),Z4030,(R u69 Z282 69)⟩,⟨Z703,(R (R Z2325 u111 111) u125 125),Z703,Z703⟩,⟨(R u69 Z1057 69),(R u55 Z2865 55),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨Z1432,Z3900,Z1432,Z1432⟩⟩,⟨⟨Z385,Z2041,Z4050,Z385⟩,⟨(R u16 Z778 16),(R Z2378 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1161,Z2995,Z1161,Z1161⟩,⟨Z1532,Z3923,Z1532,Z1532⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z2115 u73 73) u97 97),(R Z4103 u43 43),(R (R Z562 u67 67) u73 73)⟩,⟨(R u16 Z794 16),(R (R Z2646 u119 119) u123 123),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1228,(R u128 (R u127 Z3294 127) 128),Z1228,Z1228⟩,⟨(R u98 Z1735 98),(R Z3950 u43 43),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u98 Z1840 98),Z3978,(R u69 (R u65 Z225 65) 69)⟩,⟨Z634,Z2253,(R Z4139 u112 112),Z634⟩,⟨(R u82 Z998 82),(R u63 (R u55 Z2811 55) 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3858,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u69 Z328 69),(R u98 Z1942 98),Z4035,(R u69 Z328 69)⟩,⟨(R Z718 u80 80),Z2332,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u69 Z1065 69),Z2904,(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3906,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z400 u80 80),Z2053,Z4061,(R Z400 u80 80)⟩,⟨(R u16 Z782 16),Z2525,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3012,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1540,(R Z3931 u112 112),Z1540,Z1540⟩⟩,⟨⟨Z594,(R u98 Z2152 98),Z4109,Z594⟩,⟨(R u82 Z906 82),Z2681,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1265,(R u128 (R Z3316 u112 112) 128),Z1265,Z1265⟩,⟨(R u98 Z1742 98),Z3956,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1881,Z4019,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u69 Z652 69),(R Z2270 u112 112),Z4148,(R u69 Z652 69)⟩,⟨(R u82 Z1008 82),(R u63 (R u55 Z2820 55) 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3873,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z335,Z1955,(R Z4041 u112 112),Z335⟩,⟨Z722,Z2361,Z722,Z722⟩,⟨(R u82 Z1109 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3912,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z497,(R Z2062 u112 112),(R Z4070 u112 112),Z497⟩,⟨(R u16 Z786 16),(R u98 (R u82 Z2583 82) 98),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1211,Z3117,Z1211,Z1211⟩,⟨Z1546,Z3937,Z1546,Z1546⟩⟩,⟨⟨Z601,(R u98 Z2161 98),(R Z4117 u43 43),Z601⟩,⟨(R u82 Z912 82),(R (R Z2748 u119 119) u125 125),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3574,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1789,Z3963,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1892,(R Z4025 u112 112),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u69 Z659 69),Z2307,Z4154,(R u69 Z659 69)⟩,⟨Z1023,(R u63 (R u55 Z2826 55) 63),Z1023,Z1023⟩,⟨Z1423,Z3881,Z1423,Z1423⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z2009 u111 111) u119 119),Z4046,(R u69 Z342 69)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2374,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1510,Z3917,Z1510,Z1510⟩⟩,⟨⟨Z545,Z2093,Z4075,Z545⟩,⟨(R u16 Z790 16),Z2636,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1218,(R (R Z3201 u61 61) u64 64),Z1218,Z1218⟩,⟨(R u128 Z1645 128),Z3944,(R u128 Z1645 128),(R u128 Z1645 128)⟩⟩,⟨⟨Z611,Z2205,(R Z4121 u43 43),Z611⟩,⟨Z950,Z2781,Z950,Z950⟩,⟨(R u82 Z1322 82),Z3596,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1826 98),Z3969,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u98 Z1837 98),Z3975,(R (R Z190 u66 66) u67 67)⟩,⟨(R Z617 u80 80),(R (R Z2222 u111 111) u123 123),(R Z4136 u112 112),(R Z617 u80 80)⟩,⟨(R (R Z967 u67 67) u81 81),Z2801,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1332 82),Z3760,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z287,(R u98 Z1932 98),Z4031,Z287⟩,⟨Z705,(R (R Z2326 u111 111) u125 125),Z705,Z705⟩,⟨(R u69 Z1059 69),(R u128 Z2899 128),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨Z1437,Z3901,Z1437,Z1437⟩⟩,⟨⟨Z391,Z2043,Z4053,Z391⟩,⟨(R u16 Z779 16),(R Z2379 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1176 u95 95),Z2997,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1534,Z3924,Z1534,Z1534⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u98 Z2145 98),(R Z4105 u112 112),(R (R Z564 u67 67) u73 73)⟩,⟨(R u16 Z795 16),Z2647,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1235,(R u128 (R u127 Z3295 127) 128),Z1235,Z1235⟩,⟨(R u98 Z1736 98),(R Z3952 u112 112),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u98 Z1841 98),Z3979,(R u69 (R u65 Z226 65) 69)⟩,⟨(R u69 Z646 69),Z2258,(R Z4140 u112 112),(R u69 Z646 69)⟩,⟨(R u82 Z999 82),(R u63 (R u55 Z2814 55) 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3859,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1943 98),Z4038,(R u69 Z329 69)⟩,⟨(R Z719 u80 80),Z2333,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u69 Z1069 69),(R Z2908 u119 119),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3907 u43 43),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z401 u80 80),Z2056,Z4067,(R Z401 u80 80)⟩,⟨(R u16 Z783 16),(R (R Z2538 u81 81) u97 97),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3017,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1541,Z3934,Z1541,Z1541⟩⟩,⟨⟨Z595,(R u98 Z2154 98),Z4110,Z595⟩,⟨(R u82 Z907 82),Z2682,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1274,Z3337,Z1274,Z1274⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3957,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u69 Z1882 69),Z4022,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z653 69),(R Z2275 u112 112),Z4150,(R u69 Z653 69)⟩,⟨(R u82 Z1009 82),(R u63 (R u55 Z2821 55) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3874,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z336,Z1958,Z4043,Z336⟩,⟨(R Z723 u80 80),Z2362,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u82 Z1113 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3913,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z498,(R Z2063 u112 112),Z4072,Z498⟩,⟨(R u16 Z787 16),(R u98 (R u82 Z2586 82) 98),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1213,Z3177,Z1213,Z1213⟩,⟨Z1548,Z3939,Z1548,Z1548⟩⟩,⟨⟨Z605,(R u98 Z2163 98),(R Z4118 u43 43),Z605⟩,⟨(R u82 Z914 82),(R (R Z2750 u119 119) u125 125),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1287 u73 73) u81 81),Z3589,(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3964,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u69 Z1893 69),Z4027,(R u69 Z244 69)⟩,⟨(R u69 Z664 69),Z2309,Z4158,(R u69 Z664 69)⟩,⟨Z1051,Z2859,Z1051,Z1051⟩,⟨Z1425,Z3895,Z1425,Z1425⟩⟩,⟨⟨Z346,(R (R Z2010 u111 111) u119 119),Z4047,Z346⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2375,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1126,(R (R Z2964 u123 123) u125 125),Z1126,Z1126⟩,⟨Z1527,Z3918,Z1527,Z1527⟩⟩,⟨⟨Z548,Z2102,Z4076,Z548⟩,⟨(R u16 Z791 16),(R (R Z2641 u119 119) u123 123),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1222,(R u128 Z3214 128),Z1222,Z1222⟩,⟨(R u128 Z1647 128),Z3945,(R u128 Z1647 128),(R u128 Z1647 128)⟩⟩,⟨⟨(R Z612 u80 80),Z2211,(R Z4124 u112 112),(R Z612 u80 80)⟩,⟨Z952,Z2782,Z952,Z952⟩,⟨(R u82 Z1323 82),Z3733,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1827 98),(R Z3970 u43 43),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u98 Z1838 98),Z3976,(R (R Z191 u66 66) u67 67)⟩,⟨Z618,Z2223,(R Z4137 u112 112),Z618⟩,⟨(R (R Z969 u67 67) u81 81),Z2805,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1337,Z3833,Z1337,Z1337⟩⟩,⟨⟨Z288,(R u98 Z1936 98),Z4032,Z288⟩,⟨Z714,(R (R Z2328 u111 111) u125 125),Z714,Z714⟩,⟨(R u69 Z1063 69),(R u128 Z2900 128),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨Z1439,Z3902,Z1439,Z1439⟩⟩,⟨⟨Z395,Z2044,(R Z4056 u112 112),Z395⟩,⟨(R u16 Z780 16),(R (R Z2456 u47 47) u64 64),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2998,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1536,Z3925,Z1536,Z1536⟩⟩,⟨⟨Z565,(R u98 Z2148 98),Z4107,Z565⟩,⟨(R u16 Z796 16),Z2679,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1248,(R u128 (R u127 Z3297 127) 128),Z1248,Z1248⟩,⟨(R u98 Z1737 98),Z3954,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1850,Z3980,(R u69 (R u65 Z227 65) 69)⟩,⟨Z647,Z2259,Z4142,Z647⟩,⟨(R u82 Z1000 82),(R u63 (R u55 Z2815 55) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3860,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1948 98),(R Z4039 u43 43),(R u69 Z330 69)⟩,⟨(R Z720 u80 80),Z2339,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u82 Z1107 82),Z2912,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3909 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u80 80),(R Z2058 u112 112),(R Z4068 u43 43),(R Z403 u80 80)⟩,⟨(R u16 Z784 16),(R (R Z2539 u81 81) u97 97),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3071,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1542,Z3935,Z1542,Z1542⟩⟩,⟨⟨Z599,(R u98 Z2157 98),Z4111,Z599⟩,⟨(R u82 Z909 82),Z2699,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3339,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1777,Z3958,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u69 Z1887 69),(R Z4023 u43 43),(R u69 (R u65 Z237 65) 69)⟩,⟨Z654,(R (R Z2299 u47 47) u61 61),Z4152,Z654⟩,⟨(R u82 Z1011 82),(R u63 (R u55 Z2823 55) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1401,Z3875,Z1401,Z1401⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z2005 u111 111) u119 119),Z4044,(R u69 Z340 69)⟩,⟨(R (R Z771 u80 80) u95 95),Z2364,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1115 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1500,Z3914,Z1500,Z1500⟩⟩,⟨⟨Z512,Z2064,Z4073,Z512⟩,⟨(R u16 Z788 16),(R u98 (R u82 Z2587 82) 98),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1214,(R (R Z3198 u61 61) u64 64),Z1214,Z1214⟩,⟨Z1551,Z3940,Z1551,Z1551⟩⟩,⟨⟨Z606,Z2166,(R Z4119 u43 43),Z606⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2752 u119 119) u125 125),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1316 82),Z3591,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3965,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),(R u69 Z1894 69),Z4028,(R u69 Z275 69)⟩,⟨(R Z667 u73 73),(R (R Z2323 u111 111) u125 125),Z4162,(R Z667 u73 73)⟩,⟨(R u69 Z1052 69),(R u55 Z2860 55),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨Z1426,Z3896,Z1426,Z1426⟩⟩,⟨⟨Z380,Z2011,Z4048,Z380⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z2376 u112 112),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1129,Z2966,Z1129,Z1129⟩,⟨Z1528,Z3919,Z1528,Z1528⟩⟩,⟨⟨Z557,(R (R Z2112 u73 73) u97 97),Z4077,Z557⟩,⟨(R u16 Z792 16),(R (R Z2642 u119 119) u123 123),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1225,(R u128 Z3217 128),Z1225,Z1225⟩,⟨(R u128 Z1650 128),Z3946,(R u128 Z1650 128),(R u128 Z1650 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z2217 u111 111) u123 123),Z4126,(R Z613 u80 80)⟩,⟨Z961,Z2783,Z961,Z961⟩,⟨(R u82 Z1325 82),Z3739,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1828 98),Z3971,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
