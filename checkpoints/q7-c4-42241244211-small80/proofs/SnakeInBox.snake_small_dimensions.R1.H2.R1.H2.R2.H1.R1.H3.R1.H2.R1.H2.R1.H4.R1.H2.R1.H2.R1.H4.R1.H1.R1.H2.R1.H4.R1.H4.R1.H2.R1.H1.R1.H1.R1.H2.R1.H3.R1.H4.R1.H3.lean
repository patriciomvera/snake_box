import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2573242 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136351925076026) (lf 548871) (lf 548871)) (lf 1384489) (lf 1925339) (lf 16711884985)) (node (lf 3422740499) (lf 1450033) (lf 66526426882121) (lf 3359031)) (node (lf 101715094462601) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3342709)) (node (lf 53328528793617) (lf 106115557187765) (lf 876591) (lf 133051511095326))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 1728595) (lf 139104597410012)) (node (lf 10268876947) (lf 12953460909) (lf 136903762026649) (lf 3440961)) (node (lf 50031738707987) (lf 35737953443865) (lf 893029) (lf 3383707)) (node (lf 10805780625) (lf 9298023808194401697964) (lf 16443662563) (lf 15033720928))) (node (node (node (lf 352267) (lf 15369715802) (lf 352267) (lf 352267)) (lf 6862972516324592599178) (lf 1744981) (lf 3383707)) (node (lf 30238650327047) (lf 100617462112403) (lf 14832853147) (lf 3539287)) (node (lf 120409073901723) (lf 136902151184553) (lf 1892519) (lf 136349106503696)) (node (lf 1400995) (lf 869298094524989600) (lf 139104664576181) (lf 119858445107246))) (node (node (node (lf 3154370567) (lf 16241279077) (lf 3154370567) (lf 3154370567)) (lf 15906349229) (lf 48934106587159) (lf 3195173)) (node (lf 118209782210711) (lf 4094074901) (lf 15101305051) (lf 3195235)) (node (lf 990895282853200012) (lf 103916399583387) (lf 15906726115) (lf 136349643374616)) (node (lf 30239724216359) (lf 1892487) (lf 1990839) (lf 15369420854)))) (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 128657491853450) (lf 1121530463204868280)) (node (lf 10403094675) (lf 35737416605713) (lf 66526963769369) (lf 3522871)) (node (lf 6789122479188201341064) (lf 12282290327) (lf 15101296856) (lf 3424633)) (node (lf 53330676293657) (lf 12685107381) (lf 1933544) (lf 12214255651))) (node (node (node (lf 1237127) (lf 16912449603) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 102157552558725185994768402) (lf 1139544861982818492)) (node (lf 14295408787) (lf 11879653521) (lf 136903761928345) (lf 3178821)) (node (lf 10671579275) (lf 94300641405253634983526424) (lf 1941733) (lf 95667175669776)) (node (lf 15100813457) (lf 1441187618913452064) (lf 1099011914909499570) (lf 15704809578))) (node (node (node (lf 11476885643) (lf 136354072559706) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 6241820693) (lf 3326229)) (node (lf 87421443301523) (lf 133603213598867) (lf 53332555817045) (lf 3440987)) (node (lf 14832378011) (lf 9150449853405433594008) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 434217) (lf 11953940565911115726914) (lf 136905641074869) (lf 126455514972206))) (node (node (node (lf 97316510998665) (lf 16912449637) (lf 97316510998665) (lf 97316510998665)) (lf 3288719403) (lf 188022394642454) (lf 3326245)) (node (lf 7896026202252887867526) (lf 12148170901) (lf 14832853197) (lf 3211625)) (node (lf 1288047087694594070) (lf 103366643826842) (lf 1941613) (lf 95668115193886)) (node (lf 88859811084653856798556166) (lf 7047094345) (lf 1117025763931635894) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 7046766601) (lf 1810637) (lf 1711436585663037532)) (node (lf 12013723795) (lf 97318524526737) (lf 119311441764505) (lf 3359035)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 123709823844512) (lf 3187075)) (node (lf 12953329823) (lf 16980091067) (lf 1900720) (lf 12885426211))) (node (node (node (lf 110510650499207) (lf 15369683030) (lf 110510650499207) (lf 110510650499207)) (lf 102816082665643) (lf 133605361361107) (lf 3260675)) (node (lf 17044108140563) (lf 63225878454323) (lf 9150593986187843141784) (lf 3293509)) (node (lf 14698111123) (lf 136901614297269) (lf 57731273482279) (lf 9664225296)) (node (lf 123708011454617) (lf 106115557171377) (lf 66528306159669) (lf 16644333688))) (node (node (node (lf 11611021453) (lf 128657893703776) (lf 11611021453) (lf 11611021453)) (lf 7315365933) (lf 16443416787) (lf 3522841)) (node (lf 100615985504407) (lf 8929061900174174208146) (lf 68725718605901) (lf 3318163)) (node (lf 12684845197) (lf 33539064487963) (lf 16712016073) (lf 10201096216)) (node (lf 1482915) (lf 1876181) (lf 9150688575524852891828) (lf 138550143057966))) (node (node (node (lf 96767761850508) (lf 136354877866086) (lf 96767761850508) (lf 96767761850508)) (lf 385067) (lf 14430134423) (lf 3309867)) (node (lf 48932092846103) (lf 16443187381) (lf 139103322218701) (lf 3285391)) (node (lf 10738720922) (lf 1548349) (lf 15906726093) (lf 10603749406)) (node (lf 100616656707719) (lf 1777865) (lf 1693419988130267192) (lf 117660227125306)))) (node (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 15637749927) (lf 14832738445) (lf 139104664527069)) (node (lf 14161436819) (lf 106114751783057) (lf 119311441666201) (lf 3522875)) (node (lf 50029859659795) (lf 66524279136297) (lf 1053968771944571042) (lf 3416479)) (node (lf 123705863954585) (lf 139101174472877) (lf 1666395641519816786) (lf 14362632278))) (node (node (node (lf 110511187435657) (lf 136353804124246) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 1089990970954121427) (lf 3350935)) (node (lf 47832447000599) (lf 92484965266054652776169490) (lf 190221686366234) (lf 3359063)) (node (lf 102815008776339) (lf 106115288703129) (lf 1908967) (lf 15369109520)) (node (lf 352291) (lf 106115490054320) (lf 112434528969722038816768052) (lf 102266258800686))) (node (node (node (lf 2080514059) (lf 15435874405) (lf 2080514059) (lf 2080514059)) (lf 15906218155) (lf 16443482325) (lf 3440927)) (node (lf 100615985488019) (lf 4094074931) (lf 12839492372788973043788) (lf 3490145)) (node (lf 14832279693) (lf 1414163272303001626) (lf 1925227) (lf 15369175064)) (node (lf 1876141) (lf 1646727) (lf 2040023) (lf 117659958689846))) (node (node (node (lf 1543675923) (lf 138554169589866) (lf 1543675923) (lf 1543675923)) (lf 96768768688294) (lf 66526426882133) (lf 3227955)) (node (lf 84628054252200188107194376) (lf 9002857885867424759956) (lf 16980353229) (lf 3424627)) (node (lf 18144022437905) (lf 68723570860085) (lf 16980484269) (lf 10604027934)) (node (lf 127005338427527) (lf 14564270217) (lf 16712114393) (lf 15369453626))))) (node (node (node (node (node (lf 155659) (lf 138550948364346) (lf 155659) (lf 155659)) (lf 3288670247) (lf 1794187) (lf 136905641238745)) (node (lf 3422773267) (lf 35737416622125) (lf 66526426882073) (lf 3408183)) (node (lf 119309428007063) (lf 1396146674501730326) (lf 1585320401323032608) (lf 3252619)) (node (lf 53330676293663) (lf 106115557187757) (lf 843823) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 63227757764691) (lf 139104597409980)) (node (lf 99516071190675) (lf 11879686289) (lf 136904298930377) (lf 3506497)) (node (lf 50031738707979) (lf 66524816023593) (lf 958565) (lf 83572547584016)) (node (lf 12953329817) (lf 1581121) (lf 16443662547) (lf 15435874339))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 8633859947400709554314) (lf 6241820755) (lf 3244303)) (node (lf 47830836371463) (lf 102816485367955) (lf 14698569883) (lf 3293529)) (node (lf 120409073868947) (lf 136902151184537) (lf 1908841) (lf 138548129792016)) (node (lf 1466531) (lf 680003) (lf 134706483601589) (lf 123156980039726))) (node (node (node (lf 1215997189231296518) (lf 16242221170) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 8707709976289488486540) (lf 188022394642514) (lf 3227941)) (node (lf 6715326495144419672198) (lf 7852171285) (lf 139103053766869) (lf 3309923)) (node (lf 990895282450497676) (lf 102816351084699) (lf 130307900334251) (lf 138548666662936)) (node (lf 56628540153895) (lf 126458200129670) (lf 1892567) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 6241787981) (lf 2072701)) (node (lf 12013707411) (lf 35737416572945) (lf 66526426767385) (lf 3211577)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 123709823844512) (lf 3449251)) (node (lf 53330676293649) (lf 139100906021045) (lf 15839592624) (lf 12215148598))) (node (node (node (lf 1368199) (lf 119861129461846) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 102158438002440724053245970) (lf 3162371)) (node (lf 12147957909) (lf 12953460881) (lf 9150593986187843240136) (lf 3195205)) (node (lf 12550660251) (lf 94300641436780481642561560) (lf 2007269) (lf 100065222246416)) (node (lf 15101075617) (lf 1441187618913386528) (lf 2007157) (lf 16241279011))) (node (node (node (lf 1269899) (lf 138553095848026) (lf 1269899) (lf 1269899)) (lf 7315234859) (lf 7852433429) (lf 3375385)) (node (lf 100615582834835) (lf 6863008549520194945170) (lf 53332555817037) (lf 3490139)) (node (lf 10403094669) (lf 9150418326558640242840) (lf 16712016103) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 1679561) (lf 139104664330421) (lf 128654538260526))) (node (node (node (lf 97317584773257) (lf 16913309820) (lf 97317584773257) (lf 97317584773257)) (lf 3288719399) (lf 188022327492630) (lf 3162407)) (node (lf 7896026205551489900678) (lf 16443154611) (lf 16980353243) (lf 3309929)) (node (lf 87971601793174) (lf 103366643761306) (lf 68726792233005) (lf 100066161770526)) (node (lf 100617059377319) (lf 5436416009) (lf 2039929) (lf 138550679928886)))) (node (node (node (node (lf 89070240874630) (lf 128655746220096) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 1941709) (lf 1711436585663037500)) (node (lf 14161207443) (lf 11879702701) (lf 123709622509769) (lf 3391803)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 1859683) (lf 3219847)) (node (lf 15100813471) (lf 12953559221) (lf 15839592624) (lf 12886237248))) (node (node (node (lf 92919001325703) (lf 126458199326806) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 120410819158163) (lf 3285391)) (node (lf 17044108140551) (lf 32439284424723) (lf 1794139) (lf 3342661)) (node (lf 12550627467) (lf 106115288719529) (lf 7047274535) (lf 117657408552976)) (node (lf 123708011454609) (lf 106115557171361) (lf 68727329415253) (lf 16912449571))) (node (node (node (lf 13758505101) (lf 133055940280416) (lf 13758505101) (lf 13758505101)) (lf 11879686315) (lf 14295916693) (lf 3244315)) (node (lf 118208171548823) (lf 8929061901273685835922) (lf 68725987057749) (lf 3375457)) (node (lf 14832328845) (lf 33539064422427) (lf 16712016041) (lf 117657945423896)) (node (lf 1417385) (lf 125358554317000) (lf 9298276040562678857908) (lf 102266795671606))) (node (node (node (lf 96767761850504) (lf 138553901154406) (lf 96767761850504) (lf 96767761850504)) (lf 385063) (lf 1761431) (lf 3326251)) (node (lf 48932092911641) (lf 12685058197) (lf 15101305037) (lf 3342703)) (node (lf 10738720918) (lf 35738222026805) (lf 15906726061) (lf 117658348077086)) (node (lf 127005875314855) (lf 1908937) (lf 1693419988130136120) (lf 119859250413626)))) (node (node (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 12416589993) (lf 15906480269) (lf 139104664527037)) (node (lf 7748434236364146507923) (lf 12953460911) (lf 136903762043033) (lf 3350935)) (node (lf 32437673615371) (lf 66524279136281) (lf 1089997568963535010) (lf 3441021)) (node (lf 106113677910161) (lf 16980123837) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 900812294115631238) (lf 138552827412566) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 981902380739747986) (lf 3449251)) (node (lf 30238650327059) (lf 92487031301390908245950482) (lf 190221619183642) (lf 3408215)) (node (lf 120407194820755) (lf 136902151184565) (lf 15638257831) (lf 126453501706256)) (node (lf 417827) (lf 106115490054304) (lf 112434676543674628493180980) (lf 105564793733166))) (node (node (node (lf 2080514055) (lf 15436914790) (lf 2080514055) (lf 2080514055)) (lf 12685025453) (lf 16443416725) (lf 3490079)) (node (lf 118208171532435) (lf 7852171315) (lf 123709890978005) (lf 3514795)) (node (lf 846764701211852940) (lf 1414163272302936090) (lf 7315742819) (lf 126454038577176)) (node (lf 1876149) (lf 14430052487) (lf 2039991) (lf 119858981978166))) (node (node (node (lf 1812111379) (lf 136355683172466) (lf 1812111379) (lf 1812111379)) (lf 11812593834) (lf 53332287348809) (lf 3277107)) (node (lf 84122774184073) (lf 1499191) (lf 9298167940976811344076) (lf 3506547)) (node (lf 35736342749209) (lf 68723570860077) (lf 15906480301) (lf 15369224222)) (node (lf 8486322024707362447522) (lf 15638012041) (lf 16712114361) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 1925259) (lf 136905641107641)) (node (lf 5570256915) (lf 35737416622121) (lf 66526963769429) (lf 3424567)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 1585320401054597152) (lf 3375481)) (node (lf 35736342700049) (lf 12953559227) (lf 201217742258222) (lf 138549069316126))) (node (node (node (lf 1122439) (lf 16241279043) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 63228026200147) (lf 139104597278908)) (node (lf 117108257235091) (lf 106114751733905) (lf 123709622395033) (lf 3522881)) (node (lf 10404369013426299748362) (lf 66524816023577) (lf 1876195) (lf 86871082516496)) (node (lf 15100813465) (lf 35738222010417) (lf 16443662515) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 8633913990596238000266) (lf 6241853525) (lf 3178773)) (node (lf 47832447049751) (lf 133603213615283) (lf 120960977617050) (lf 3359067)) (node (lf 8043618172539877081226) (lf 136901614182553) (lf 66527500755017) (lf 86871619387416)) (node (lf 1859747) (lf 811075) (lf 139104933028053) (lf 11677769774))) (node (node (node (lf 5436219409) (lf 16643981413) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 1540279456911474710) (lf 3260709)) (node (lf 7895918115861830975622) (lf 12416622771) (lf 14832853205) (lf 3342691)) (node (lf 990895282853150860) (lf 846779546229620890) (lf 15906726059) (lf 10603487262)) (node (lf 56628540203047) (lf 1646665) (lf 1892535) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 7315529805) (lf 68727329366077)) (node (lf 14161191059) (lf 11215841098488869093392) (lf 103972048106303450790821912) (lf 3277113)) (node (lf 7969822190145161576596) (lf 1515577) (lf 15101296800) (lf 3506553)) (node (lf 10805829785) (lf 12685107373) (lf 15839592624) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 123159664394326) (lf 22541666230281) (lf 22541666230281)) (lf 58827831894059) (lf 120410953392339) (lf 3187075)) (node (lf 14295441557) (lf 7084346957107568115856) (lf 8265118743802991411352) (lf 3227973)) (node (lf 14698143899) (lf 106115288719541) (lf 1892455) (lf 102264245534736)) (node (lf 106113677861009) (lf 1441187618644951072) (lf 68727597867123) (lf 16241680498))) (node (node (node (lf 1400971) (lf 15369764960) (lf 1400971) (lf 1400971)) (lf 4094042157) (lf 14564368595) (lf 3424537)) (node (lf 118207768879251) (lf 8929061901273753084066) (lf 68725987057755) (lf 3539291)) (node (lf 12684845205) (lf 9150449853405433495704) (lf 15638257865) (lf 102264782405656)) (node (lf 1384611) (lf 1745097) (lf 9298276040563618513108) (lf 133052584837166))) (node (node (node (lf 792721505079361672) (lf 128658296356966) (lf 792721505079361672) (lf 792721505079361672)) (lf 401455) (lf 1777879) (lf 3309863)) (node (lf 7896026205551422750854) (lf 12685090997) (lf 139103322218709) (lf 3342697)) (node (lf 87971601793174) (lf 846779546229620890) (lf 13429720636300764741676) (lf 102265185058846)) (node (lf 96218610196615) (lf 7047159881) (lf 66528305946681) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 1679501) (lf 1711436585662906428)) (node (lf 12013756563) (lf 106114751783081) (lf 136904298930391) (lf 3440955)) (node (lf 1269787) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 88521357598865) (lf 139101174472885) (lf 1990771) (lf 1335363))) (node (node (node (lf 110511187370119) (lf 128657222615126) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 120410953375891) (lf 3293443)) (node (lf 30238650343447) (lf 63225878470707) (lf 190221686366290) (lf 3162451)) (node (lf 14698111115) (lf 106115288719513) (lf 6913024039) (lf 119856431841296)) (node (lf 8265006124671624741008) (lf 106115557105825) (lf 68727597867093) (lf 16912769148))) (node (node (node (lf 13758734477) (lf 136354475212896) (lf 13758734477) (lf 13758734477)) (lf 12684992683) (lf 14832836821) (lf 3359007)) (node (lf 100615582834823) (lf 1482805) (lf 68725987057741) (lf 3408225)) (node (lf 14832607393) (lf 32439015923739) (lf 15638012073) (lf 119856968712216)) (node (lf 1482921) (lf 1761481) (lf 2040051) (lf 105565330604086))) (node (node (node (lf 792721505079361672) (lf 133056611369066) (lf 792721505079361672) (lf 792721505079361672)) (lf 97318524510375) (lf 1777753) (lf 3211569)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 16980386013) (lf 3359091)) (node (lf 10671571094) (lf 35738222026797) (lf 139104127639725) (lf 119857371365406)) (node (lf 100617059360903) (lf 1646729) (lf 1693419987324829752) (lf 123157785346106)))) (node (node (node (node (lf 319495) (lf 14630469699) (lf 319495) (lf 319495)) (lf 11879653513) (lf 53331750395921) (lf 139104664395965)) (node (lf 1220629) (lf 11879702673) (lf 136904298930389) (lf 3375425)) (node (lf 50029859659787) (lf 35737953542169) (lf 827491) (lf 3506557)) (node (lf 123705863954577) (lf 16980091061) (lf 1666395641519685682) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 123159932829786) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 1089988771796639890) (lf 3514795)) (node (lf 47830836371475) (lf 92487031319405306755432466) (lf 14832853203) (lf 3424599)) (node (lf 102815008776331) (lf 136901614280857) (lf 15638257831) (lf 128652524994576)) (node (lf 811043) (lf 106115489988768) (lf 139104933028083) (lf 11677491246))) (node (node (node (lf 3154370577) (lf 15704342629) (lf 3154370577) (lf 3154370577)) (lf 11879686285) (lf 9003002018649834406036) (lf 3522847)) (node (lf 100615985488007) (lf 4094107701) (lf 123709890977997) (lf 3539297)) (node (lf 990879889287708812) (lf 1414162721943142426) (lf 7315742763) (lf 128653061865496)) (node (lf 1026919682631073954) (lf 1892567) (lf 1990887) (lf 123157516910646))) (node (node (node (lf 3422724115) (lf 138554706460786) (lf 3422724115) (lf 3422724115)) (lf 11812593830) (lf 66526963769431) (lf 3309875)) (node (lf 101715094462613) (lf 31339772796951) (lf 1843297) (lf 3539315)) (node (lf 53328528793625) (lf 68723839311925) (lf 9298226494919463764140) (lf 126454441230366)) (node (lf 8486285992611741450374) (lf 1794253) (lf 16712016089) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 15772377227) (lf 136904835801273)) (node (lf 5570453523) (lf 35737416622097) (lf 66526963769417) (lf 3506487)) (node (lf 119309428007061) (lf 100617327796375) (lf 123709890961569) (lf 3408249)) (node (lf 53328528744465) (lf 139101174472891) (lf 15906709681) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 63228026216531) (lf 139104060407996)) (node (lf 12147925139) (lf 12953460905) (lf 136904298930329) (lf 3547567)) (node (lf 10671579283) (lf 94298575369917379513745432) (lf 1908965) (lf 10939924496)) (node (lf 12953329809) (lf 1441187618913452080) (lf 16309313715) (lf 15704342563))) (node (node (node (lf 1155211) (lf 133055537627226) (lf 1155211) (lf 1155211)) (lf 1417261) (lf 7852499029) (lf 3277077)) (node (lf 47832446984199) (lf 102816619585683) (lf 1810525) (lf 3391835)) (node (lf 12684894363) (lf 9150449853405433594024) (lf 66527500754985) (lf 10939990040)) (node (lf 368681) (lf 598083) (lf 139104933028021) (lf 15369355310))) (node (node (node (lf 44533509398537) (lf 16644874360) (lf 44533509398537) (lf 44533509398537)) (lf 26941189349415) (lf 1540279456911474710) (lf 3309861)) (node (lf 7896026205551489900690) (lf 12685058227) (lf 139103053766861) (lf 3178857)) (node (lf 1302559) (lf 103366643826858) (lf 129758144512170) (lf 10940039198)) (node (lf 56628540137479) (lf 5973352521) (lf 1761463) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 7315628109) (lf 68727329235005)) (node (lf 10403111059) (lf 106114751783085) (lf 123709622509781) (lf 3326265)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 15101264032) (lf 3539321)) (node (lf 10805829777) (lf 139100906021037) (lf 1933488) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 14362124374) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 118211795902611) (lf 3227907)) (node (lf 1237015) (lf 1466419) (lf 9150562459341049888920) (lf 3260741)) (node (lf 12550627475) (lf 101717107974297) (lf 7047274595) (lf 105562780467216)) (node (lf 123705863905425) (lf 11806208974138999439392) (lf 66528306159701) (lf 16643981347))) (node (node (node (lf 9731940491) (lf 126458870415456) (lf 9731940491) (lf 9731940491)) (lf 7315267629) (lf 14832804051) (lf 3490073)) (node (lf 87421443301511) (lf 8929043885775664726162) (lf 68725718605909) (lf 3244381)) (node (lf 14832328853) (lf 1531963) (lf 15638257833) (lf 105563317338136)) (node (lf 1417379) (lf 1745101) (lf 9298276040563618513076) (lf 136351119769646))) (node (node (node (lf 87970662154376) (lf 133056342933606) (lf 87970662154376) (lf 87970662154376)) (lf 3154468903) (lf 14430134423) (lf 3244331)) (node (lf 1253401) (lf 12416622741) (lf 15101305045) (lf 3309933)) (node (lf 87971601793174) (lf 102816283967642) (lf 16980484331) (lf 105563719991326)) (node (lf 127005338443943) (lf 7047028745) (lf 1693419988130267224) (lf 12482797626)))) (node (node (node (node (lf 73735) (lf 136352327729216) (lf 73735) (lf 73735)) (lf 11342766217) (lf 15906611405) (lf 1711436585126035516)) (node (lf 14161240211) (lf 11879702697) (lf 123709622509721) (lf 3506491)) (node (lf 32437673615379) (lf 66524816023607) (lf 133606435250403) (lf 3391869)) (node (lf 106113677910169) (lf 12953559213) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 92919001391241) (lf 133055269191766) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 133605361344659) (lf 3326211)) (node (lf 47830836387863) (lf 63225610002451) (lf 1558296054712647706) (lf 3342675)) (node (lf 14698373275) (lf 101717107875993) (lf 15638257891) (lf 123154966773776)) (node (lf 319523) (lf 869298094524989600) (lf 68727597867061) (lf 100067235512366))) (node (node (node (lf 918828891648401546) (lf 138553498501216) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 16443449557) (lf 3408159)) (node (lf 118207768879239) (lf 3825639475) (lf 12839366271999406669900) (lf 3440993)) (node (lf 12684796045) (lf 1414163272303001642) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 1482925) (lf 1892553) (lf 2040039) (lf 12214362166))) (node (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 96768768688294) (lf 53332287348821) (lf 3162419)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 16980353237) (lf 3391859)) (node (lf 1318945) (lf 68723839311931) (lf 16980484301) (lf 123155906297886)) (node (lf 127005875364007) (lf 15638143177) (lf 16712114409) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 53331750363153) (lf 139104127525053)) (node (lf 1243039680132456466) (lf 106114751766673) (lf 123709622493337) (lf 3408193)) (node (lf 50031738740763) (lf 66524816023605) (lf 860261) (lf 3539325)) (node (lf 123708011454623) (lf 16980091053) (lf 1666395090623021106) (lf 15033172003))) (node (node (node (lf 221195) (lf 14630559834) (lf 221195) (lf 221195)) (lf 129205167022219) (lf 1089990970954113170) (lf 3547567)) (node (lf 47832446984211) (lf 102816619602099) (lf 121510733439131) (lf 3490135)) (node (lf 120407194820747) (lf 106115288604825) (lf 1892579) (lf 133050571571216)) (node (lf 1368227) (lf 106115221553312) (lf 139104664576213) (lf 117659421818926))) (node (node (node (lf 3154370571) (lf 15705350250) (lf 3154370571) (lf 3154370571)) (lf 15906250925) (lf 1761367) (lf 3178789)) (node (lf 118208171532423) (lf 7852204085) (lf 139103322218715) (lf 3162467)) (node (lf 990895282853200020) (lf 103916399648939) (lf 7181459499) (lf 133051108442136)) (node (lf 1368103) (lf 1761415) (lf 1990871) (lf 12214640694))) (node (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 11745444006) (lf 53332287348761) (lf 3326259)) (node (lf 119307817394327) (lf 1396146674501828646) (lf 53332555800657) (lf 3309941)) (node (lf 35736342749201) (lf 68723839311917) (lf 876647) (lf 128653464518686)) (node (lf 8486322021408760414342) (lf 1925325) (lf 16712016057) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1952440c05d0e75 0x220e34e86558e42 0x12243ad488582d2 0x2226390869c910f) (w 0x1a92445c11f02d1 0x22361d686a58c7e 0x221e4388887109d 0x1a84447c70b0e11)) (q (w 0x224e1d685f11123 0xf4a44ac11f0fe9 0x1c2c36b48978932 0x1fea44dc7091133) (w 0x1b4a44ec843023e 0x1c84382489f8caa 0x18ec38485f29143 0x1a4639086909147))) (q (q (w 0x72c35886d10ccd 0x22441d648a58792 0x22043be48a78be6 0x228645086809153) (w 0x1972455c63d0e19 0x8ec13f465d8c7e 0x22be08a836a915b 0x222a458c12702e1)) (q (w 0x22d60c188b3818a 0xda245bc08f02e1 0x33c0b948b98272 0x60c0bf87369177) (w 0x70c1648012917b 0x19de3888676917f 0x23060e582bb0cbe 0x155a461c31705fd)))) (q (q (q (w 0xe9a462c3f30a7a 0xa4c13d48c786ee 0xb2a465c2331193 0x96431148cd85ca) (w 0x1a4434e48cf84aa 0xea4469c35711a3 0x5ca46ac18306ee 0x137c40c48d7833e)) (q (w 0x162246cc8091016 0x1c0c35648db8ade 0x135e26b83c90d9e 0x143a46ec33903b9) (w 0x1c6436a48df894a 0x34c0b948e18e2e 0x1efc069816e91c7 0x1e6400948e58ed2))) (q (q (w 0x23a6320871491cf 0x1b62475c3370211 0x23be35188ed8db6 0x1a12478c2a7077d) (w 0x1c6434f46858c76 0x4d400948f38e2e 0x1c8436248f58262 0x1a5a47cc6d311ef)) (q (w 0x1c6434948fb8c7a 0x1b2a47ec6570d27 0x23d43f948fb91f6 0x1e7400948f58f1e) (w 0x4dc09781330f3b 0x1ed400948f591ea 0x1e4e3c9801291ff 0x4a3d0c7a10025))))) (q (q (q (q (w 0x49c094878f8f1e 0xf4c278850c9203 0x240e28784a5093e 0x241627884ed07a5) (w 0xe64313825f0779 0x237619f88dc920f 0xeaa44bc491112d 0x65c0b8490991de)) (q (w 0x1a0639086809217 0x17ca486c8a10605 0x22442f948ab9156 0x244635283aa921f) (w 0xc0c489c6810d39 0x245e31e8686922b 0x188248cc65b0606 0x1af248dc5290a56))) (q (q (w 0x247e32c891d8e16 0x1c8435c492188d2 0x1962492c7051247 0x1e2c00949278d0a) (w 0x22ae45586be8f17 0x20e2494c28f0779 0x24ae40387d9062e 0x1fa2496c4e707a5)) (q (w 0x24be3ee87d908fa 0x1c5a498c9230da5 0x18f432d49338e32 0x196e44486b88c7b) (w 0x1f74405831710a9 0x1a2c3898660926b 0x1ed446e49378396 0x24e61c1838710d6)))) (q (q (q (w 0x199415e86330cf5 0x20c43cc81dc8c67 0x24ee35483c88f33 0x24f60e081c306cd) (w 0x24fe294852b0c45 0x77246ec93d11ba 0x23743dac86b0f6a 0x152246ec339067e)) (q (w 0x18e4334493d8b06 0x1ae423446398396 0x1ae604984c48cd3 0xd9a4a0c0c902dd) (w 0x250e1c183b904a6 0xee24a2c13d02e9 0x1a4c34149478536 0x252e28b85669293))) (q (q (w 0x1b1a4a6c1f704f9 0x254635d894f8e32 0x20ca4a9c427096d 0xa841de49558a96) (w 0x9fa4acc39912af 0xf8c026895b83ee 0x257e213884292bb 0x7f24b0c7870025)) (q (w 0xa5413e41fd837e 0xafc1b3496383d6 0xfdc2c849658702 0x1efc23e87ce92cf) (w 0x25ae2c0885092d3 0x7541a4496d8f86 0x75c1a54349869a 0xa1c1d6434d83a6)))))) (q (q (q (q (q (w 0x25c6140827c92df 0x1a5437cc70b0df1 0x25d639086f492e7 0x8842c849778d3a) (w 0x25ee0c6816e92f3 0x75c1a3497d81a6 0x8540fd497f83a6 0x260647983a883f7)) (q (w 0x1c6434149838c2a 0x23a437a49858dee 0x261e093816e91d3 0x1c2430a863b0e35) (w 0x37c06d80128c77 0x2626294857c8e13 0x262e2f185df10dd 0x262c41985dd106d))) (q (q (w 0xb9417683689317 0x263e4998706931b 0x18aa4c8c19711c5 0x1432f89938e22) (w 0x150c2f849958396 0x26662d785f2932f 0x1e0a4cdc4890be5 0x1c6437b499d8b5a)) (q (w 0x267e140858e8def 0x20cc2d685d71071 0x166a4d0c98b1076 0x20e237ac6410dea) (w 0x20ca4d1c8710bc6 0x268c4d2c5d70bb2 0x21dc18b88129347 0x26764ce8784934f)))) (q (q (q (w 0x26a62ea85d9106d 0x26a443d85df1071 0x1f642f088369353 0x179c2ef87e69357) (w 0x18ac00249ab9356 0x6440b8462b8c5a 0x26a24d6c12d0c5b 0xc0c182831b056a)) (q (w 0x4ec35c8174935f 0x26c62d6859c8d73 0x26ce1ab89490609 0x26d618188a10be9) (w 0x9f44dbc2530489 0x70413f49b984fe 0x26e64dc89bb837e 0x26f618a83170ec1))) (q (q (w 0x1f3a4dfc8d106b5 0x1eea116c801045a 0x13124e0c7b7062e 0x18fc34c49c38282) (w 0x1a662d686148c7f 0x5d24cdc31b1335 0x2bc0ba49c581b6 0x272606c8174938f)) (q (w 0x272e0e285250a35 0x1d5a4e6c6910e29 0xbec49a831b032e 0xc5c1d649cf90aa) (w 0x274e2b7856693a3 0x27560ef822704fd 0x5ca4ebc23b04f5 0xdc431249d98e12))))) (q (q (q (q (w 0x15bc31049db8b56 0x277e049817493bb 0x1f624f0c3170edd 0x167a4f1c5db0bb2) (w 0x175428d49e5856a 0x179428d49e78bae 0x138c49649e98bc2 0x27ae22b85d0925b)) (q (w 0xea44f6c9130601 0x1ddc02e873693df 0x131c2d5862493e3 0x27d60a184c493e7) (w 0x26bc4a4c94906ad 0x189c17a8620935f 0x96412f827a93ef 0x27ee12d827a93f3))) (q (q (w 0x84c13d49fd84aa 0x84c01381fe93ff 0x9fa500c27b04fe 0xd62501c9b90092) (w 0x65c3a94a05856a 0x281e17d892b0636 0x18942d482e70595 0x114421e4a098bc2)) (q (w 0x283619983b89417 0x1622507c2a500d9 0x15a42c44a118a9a 0x285614085909427) (w 0x1ad250bc4590c4d 0x17ca35ac6a90e22 0xe1c3124a198b56 0x28760ef83029437)))) (q (q (q (w 0x206250fc31b102d 0x9c0ba4a218c4e 0x130e26181749447 0x17c226ec4dd07a5) (w 0x11541e9490d921a 0x289e024827a944b 0x155a514c13b02e9 0x28ae2c4858f043e)) (q (w 0xf4a516c45707a5 0x1432517c48f0926 0x128c1e94a318326 0x267e2b4899e9467) (w 0x17ca26dc4db09b9 0x8f413f44dd8906 0x28de1f8850e946b 0xef23a3c7470025))) (q (q (w 0x185a51cc3bf05da 0x1aa2320c6410e2a 0x264e1e480051326 0x187630e82f50ba5) (w 0xd2a0e6c1cd0025 0x28ee1de83bb0436 0x28f61df825b0775 0x146251fc4570c41)) (q (w 0x242428045198a4a 0x290626f86249213 0x290e3db805d0e55 0x72a522c6250fa1) (w 0x227c28046338c66 0x292620884c4948f 0x195a525c0b702d1 0x178c28d4a4d8e32))))))) (q (q (q (q (q (q (w 0x243c1d4451b8bbe 0x15f620b857c921f 0x1b12527c14106d1 0x162a320c4b50c82) (w 0xfd401e4a51854e 0x152c2c84a53804a 0x11a4498850494ab 0x295e0d183ba9263)) (q (w 0x222c363ca4d0d8d 0xf4a526c11f0972 0x1642252c4a5093e 0x296e1408a598a86) (w 0xc941d68a5d8bea 0x28ce24e8a3294bf 0x16442c4825f0af9 0xbac17a836694c3))) (q (q (w 0x299644f850494c7 0x292c05b847f1241 0x29a626684b894cf 0x14024ffc9ff04fd) (w 0x29b625b8a6b91f2 0x1b2c2cc86db0df5 0x29c60ca817294df 0x5c2539c12b02e1)) (q (w 0x5dc1d44a75825a 0x29e615583be94ef 0x1afa53dc19502d5 0xabc1804917922e) (w 0x29fe493830094fb 0x22642804a8182d2 0x29940b448998d7a 0x314490816894cb)))) (q (q (q (w 0x5f409487689507 0x2a1e15283be950b 0x7f2544c19702d5 0xe6c1dd42138426) (w 0x2a360be87489517 0x2a3e26683910fa1 0x1b4c334c7210cd1 0x13345478a449523)) (q (w 0x2a442804a45898e 0x295a54ac0c51527 0x1acc1e44a97870a 0x2a661cd8a568d67) (w 0x2a6e2f885330605 0x1afa54ec8f30c2d 0x8740ee4a9f8db6 0x5dc2b985910226))) (q (q (w 0x140418685430e92 0x1b542f985ef1336 0x184438b87190e0e 0x15a43e38787099a) (w 0x116c22b85c30b56 0x1f0a22dc5bf0fa2 0x1edc22d8aa18a12 0x1f042ea87cf0bc2)) (q (w 0x142a22dc45908ae 0x120c3e18749034a 0x115c22c845b12d2 0x17543e785df0f7e) (w 0x2a8e0bb817088b7 0x1a9c3444aa58ed2 0x2a9e2ef83e28d13 0x25ea22dc40108b5))))) (q (q (q (q (w 0x28243e8497b819e 0x1e1c26384cd148a 0x29a41b888ae9413 0x1c8438e86c50c2e) (w 0x1c8636c86d30db6 0x1644457c221077d 0x22ec3a44a45854e 0x1eec0c181890ed2)) (q (w 0x1c842808177148a 0x1f1c3c382c503ba 0x177c2ea89690f82 0x2a540c887688e43) (w 0x230a54ac3bb02ee 0x1c1c34185f50a66 0xddc30b87170e32 0xb9c54a87bb1382))) (q (q (w 0x1c843dc82cb119a 0x28242b785730fa2 0x15842b285a9055e 0x15a43c387c312d2) (w 0x17843db80090f92 0x116c2ea87cf0f7e 0x1c5e2ef87c1154e 0x11a238cc1ab1489)) (q (w 0x1a1c35fc6db0d7e 0x2704504c3010e43 0x1c663db80c50e32 0x2a56014819302e5) (w 0xb140ee87190ed2 0x1efc2f087c70f0e 0xabc2ea87cf0bbe 0x2aa60d583ba8e33)))) (q (q (q (w 0x1eec4e089ed118d 0x2aa63db80c51552 0x5cc46b819d0559 0xa0455487690052) (w 0x75417385570b22 0x1c643dc82cb119a 0x1e1c2b785730fa2 0x1efc2f080090f8e)) (q (w 0xabc2ef85d50f9e 0x11d427785088e33 0x1c5c2b085a90e32 0x185a22dcaa708b6) (w 0x1b6636c86db0e3a 0xee238bc1770a19 0x100422d4719854e 0x15c41e9445b8bba))) (q (q (w 0x5a222dc7c708b6 0x1c4435448cd818a 0x1bfa354c3c90dbe 0xf242dd86b10da2) (w 0x1bfe48e84668b77 0x6243b488e30e91 0xf2246bc1770306 0x6c43a446ad8d5a)) (q (w 0x2a9e3db89c10636 0x1af438586c90969 0x5dc08a8a6c8d7b 0x1d243b488bb12f6) (w 0x1af423380b9018a 0x13343df87b707c6 0x113c3e08aa112d2 0x1f441e98431089a)))))) (q (q (q (q (q (w 0x177c2ea856f0ae2 0x116c21085dd0bc2 0x2a343b4445b8f8e 0x4c38480cd12f7) (w 0xffc1e947098f0e 0x2a8608f84b8951b 0xea2358c6b10791 0x4a44ec4aa99382)) (q (w 0x5dc0c188e50ed2 0xf223c3c45f0f0e 0xeac3dd46b58d6a 0x1eec155872891cb) (w 0x1b2a4ecc1830302 0x222436246cb8db6 0x222606283008d8b 0x1eea555c05702c5))) (q (q (w 0x3440b94aa99552 0x2abe44883a8955b 0x13b43104ab18bea 0x3143db44ed8b7e) (w 0x2ad61b883b89567 0x2ade28684550a1d 0x175422d87c71455 0x2ae61c2836888b7)) (q (w 0x150c2c54abb8256 0x2afe20087c0957b 0x2b0622b84590a11 0x17ba22dc5dd08b5) (w 0x273430a4ac38a86 0x14660e28518958b 0x1732168c1c305a1 0x14ac2e845cd8a56)))) (q (q (q (w 0xb3e0e182ce8ba3 0x912120c1c10481 0x70412142458382 0x7fe0df81fe8487) (w 0x2312169c1c305a5 0x14ac2e748c58a4e 0xb360e182cc8b9f 0x174a165c1c30595)) (q (w 0x149c2ab45d38a56 0x7ee0df81fa8aaf 0x279a4f5c52b13d5 0x7044db49e7838a) (w 0x27a60e289e8936f 0x146a30ec4590c39 0x6e4117451b838a 0x152628f8548845f))) (q (q (w 0xaf22dcc5230b71 0x6ec15d42bd8376 0xae60dd82b88577 0x10a22b6c5210ad9) (w 0xf0c21544298786 0x7a60db81e88857 0x24f228ac1bd0a29 0x24e446e493d8a3e)) (q (w 0x24e6503883891bb 0x23024ddc9bb1401 0x5e444548c18376 0x18d631a80049403) (w 0x1231bc6370009 0x18c4002462f8c5e 0x18c632f81ca800b 0x72a32fc6610395))))) (q (q (q (q (w 0x19940e546618cc6 0x72e33381ca8cc7 0xf22332c6ab0791 0x1bcc2c243c98d5e) (w 0x1936385864c8b0b 0x1942327c6db0c9d 0x1c4436f46518d4e 0x19ae388866a8ccf)) (q (w 0x197a353c7130dc1 0x1c4c332465f8e26 0x19e638186788ccb 0x1982317c7030c5d) (w 0x1c0c35646618e06 0x1637880048d57 0xf22331c6f10cc5 0x1b4436143c98de2))) (q (q (w 0x18d636886348d5b 0x1922357c6d10d61 0x1a6c33946498d36 0x19fe34d867e8ce7) (w 0x18da347c69b0d1d 0x6fc00946378d36 0x7460e88012837f 0x4a0e2c1c50025)) (q (w 0x70c00941c18382 0x73e0e780128387 0x4a34dc7950025 0x1e9400946b18ece) (w 0x1b463d680128d87 0x4a36dc7b10025 0x1c9c00946df8f52 0x2e00581dc8027)))) (q (q (q (w 0x772007c00f03b9 0xf1428a40118022 0x86446241dd8a3a 0x1876295861c8a2b) (w 0x299a370c00712b9 0x15fc3e546f182fa 0x1c0e34983588de7 0x97c0e985570b21)) (q (w 0x15fc3e4470b9312 0x116c389c7cb0e23 0x3c00581c28e4f 0x1e5620b858e8ecf) (w 0x1e962a285471149 0x19f23d4c0490485 0x2494233467d8c6a 0x1c0c32b47ad8be6))) (q (q (w 0x1ec634483008e07 0x1c9a452c5771455 0x97c4c447278bba 0xda2462c5890b22) (w 0xdfc31c495d8256 0x299e0948170940f 0xea2563c3970779 0x1b92564c377064a)) (q (w 0x6a42864acb8c6e 0x5ca567c4f3159b 0x22442fa4ad181be 0x16241408543075a) (w 0x2c4b04ad38b1e 0xa8456ac00f0022 0xeec1de833f0672 0x152c5304ad78f8e)))))))) (q (q (q (q (q (q (q (w 0x196424186fe95b3 0x2b6e1c386268dff 0x184255ac30d1569 0x25442334add8ad2) (w 0x109c24180b7096e 0x1eb605c87ac95bf 0x1f1c570c4ef07a5 0xcec1a08ad495c7)) (q (w 0x1b1c25b4ae58f8e 0x102400383e295cf 0x2bae2b9858e95d3 0x1ee232dc65b0759) (w 0x1892576c3770256 0xad45404aef88a2 0x2bce1c8862495e3 0x119a37fc0b70dfd))) (q (q (w 0xc6c3d64af58172 0x18ee31d85f28f5b 0x142257bc6af0dd5 0x2adc1e94af995c6) (w 0x2dc2334afb8f8e 0xea44ed85f295fb 0x1b0449186a50e0a 0x15b435786ee93b7)) (q (w 0x1522580c25115ff 0x772581c65f0dd2 0x248c2314acb9596 0x16b42f98705160b) (w 0x276c2314b07864a 0x1eec1928b070fa2 0x1efc3a484270356 0x2be423a848f093e)))) (q (q (q (w 0x1f1c1e98afb02ee 0x1c9c3e687cf15c6 0x2c1e06e817295f7 0x2c2618085970be5) (w 0x292a553c7b7154e 0x2a9c2334b0b82f2 0x1a1448e888f0bca 0x292c2bf86590f92)) (q (w 0x5dc0cf8769016e 0x223c34e8a5e954f 0x2582586c6590caa 0x292c3b4813b07c2) (w 0x1eec2bf87c9161a 0x14343e58177154e 0x1d2408a804b0802 0x113424f87bf098a))) (q (q (w 0x1f0457c8475091e 0x2b8c3e383d315f6 0x2a9e39387cd0f9e 0x22ba571c19911c5) (w 0x4ec4b048af843e 0xe0c1de4afb827e 0x127457c4b0f8542 0x2a9e3e383d3154e)) (q (w 0x189a57cc5c50c41 0xbd42e84b1185ea 0x2c5637c86c89627 0x2c4e3108b130c4d) (w 0x10aa56ac7c715a9 0x2a3c313442b8d6a 0x83c2a44a8f898e 0x13dc27c83d2962f))))) (q (q (q (q (w 0x28fa58dc6271633 0x2c765898a3f88aa 0x1eea58fc12712c1 0x15b23c3c78715ae) (w 0x15b6308861504a2 0x284a590c5e31455 0x2c8e2f786110a86 0xe6c592c2ab0779)) (q (w 0x61c3dd8729164f 0x2b52594c1770312 0xfcc2c44b2b8672 0x2cbe1558590965b) (w 0x17ca53aca750ed1 0x2b5258bc5ef162e 0x1ba458b4b318726 0x1b3c26c46658cca))) (q (q (w 0x21c21444d98d56 0x3a355c59b0b32 0x69c53c46cf8726 0x37c06b897a962f) (w 0x2cc456b47098e12 0x68c1df82a70542 0x25ee18685e71382 0x14021e0c2ab0781)) (q (w 0x2cd630a8b3391c2 0x2cde1d488ef0a01 0x15b635786ef0ad9 0x1bbe28181770f0d) (w 0x892355c6b50d55 0x3244b046b5806e 0x2cee33681e89673 0x162259ec38706d5)))) (q (q (q (w 0xb3a59fca2b0aaa 0x2d0e1b58b4185ce 0xfdc46d4b4586de 0x2d26099836a968f) (w 0x23125a5c0b708d1 0x2c8a5a6c3cb0a9a 0xf4a591c933111e 0x8ba274c4e909ca)) (q (w 0x5c2330c6610cde 0xc341d64b4f831e 0x2d4e2a883d296a3 0x2d5625484a107a5) (w 0x16225abc343077d 0x86c56a4b598ae2 0x2d761bb83a896b7 0xeaa5afc1310989))) (q (q (w 0xe2c3124b6186ee 0xb3a5b2c5c716c7 0x2d9e1b3836b012a 0x189a5b4c17702e5) (w 0x15d62ba8b6b873e 0x2a9a5b6c0370221 0x2b525b7c3cd079e 0x24225b8c39d073e)) (q (w 0x5dc0374b7386ee 0x2dde263857496eb 0x5aa5bcc3750c61 0x164a5bdc0af022a) (w 0x2dc431245938546 0x23bc2824b7d898e 0x2e0605a816896ff 0x1842598c3971661)))))) (q (q (q (q (q (w 0x284e26687151426 0x16242c8857316b5 0x2e0e2bc862296b7 0x1f225c2c3830771) (w 0x2e1e3e5857f0a96 0x2a94542870902e5 0x1c260bb817d0ed2 0x1da43dd8aed02e1)) (q (w 0xdc40bb89d90776 0x1b4c38a86170a02 0x16242c88b050ad2 0x2a163df842708ea) (w 0x2a962bf84010f95 0x1f245428aed8f82 0x175c2ec85fd0c02 0x18063e687c30fa2))) (q (q (w 0x1f242bf88db0f95 0x180630085d70bfa 0xa36146865f0ce9 0xf4a33ac47f15e9) (w 0x2b52542c92d15f2 0x9041c08589043e 0x15a42b3858f04aa 0xd0c52b83710c2e)) (q (w 0xa0430683aa95eb 0x15a4206858f0ada 0xa4012810e8c1b 0x2e260568af987c6) (w 0x175c2ff855107a6 0x2e2e1ff87c70bb2 0x16ac304833d16b5 0x1eec30686111716)))) (q (q (q (w 0x1d2423d847715ea 0x1c5433a85010a06 0x23dc352891d0daa 0x12d436686c9129e) (w 0x279c3de87c5080a 0x109c2ed87b70f8e 0x1f442ec87bf0ab2 0x1d245988ad68c1b)) (q (w 0x12d4364891d0cea 0x1efc2ed87b7148a 0x5ca57ac1770bb2 0x1da420288bb1672) (w 0x1eec0c481830e92 0x2b5257ac17715ea 0x233c31182410716 0x159c2fb8553080a))) (q (q (w 0x2bd4306856f11b6 0x1efc21387c713ce 0x175c3e486f30bb2 0x1f0c3e68601157e) (w 0x18062eb87c90de6 0x284a306c42708c5 0x2c8c36b4a139586 0x2c8e2808af58daa)) (q (w 0x15bc5a38a3f0955 0x284e3828a129663 0x109c2d68b39960a 0x2e36052809a9717) (w 0x2b5244dc89b0a01 0x1d225c7c399072a 0x1f3c2fa831b12f6 0x2bd25c8c5e70f6e))))) (q (q (q (q (w 0x150c46d87d10b5a 0x1f3c36b888f1722 0x223c4bd85f295eb 0x1f442d686150e36) (w 0x1e1c5228371171e 0x1c2446b87490f76 0x1f0c57a850102ee 0x2b743e847098f9e)) (q (w 0x1f3430087088f0f 0xdc420686ee8e13 0x1c5430a86110ada 0x15b63de87c50da6) (w 0x18442b483d51455 0x1bbe3e785ad0f8e 0x2584052812f0135 0xf541ef83d3080a))) (q (q (w 0x108415782b50f72 0x14bc05785990b36 0x1edc4bd85f11536 0xffc2f187c90bce) (w 0x15b44ba86810f8e 0x1c6c44785590b5a 0x178c3e787d10dde 0x15bc1ea8b20814b)) (q (w 0x1d242428487014a 0x18043e787090912 0x1bcc3e387c30f9a 0xc02052c5e30f92) (w 0xc6c33a856d8b2e 0x248c36e86890172 0x109c58246ef8da6 0x236c3c385888e13)))) (q (q (q (w 0x1c1438a85ef0a86 0x1e1c3848abe8f0f 0x87c5b847878f9a 0x15bc31188db0b1e) (w 0x1e1c2d585ad0fa2 0x25a43df87cd0f9e 0x1e1e3e18601014a 0x15a446bc5390b11)) (q (w 0xff4462497b8c22 0x223c54dc5ef0a86 0x1f442d6897b0e36 0x109c59c497b8f9a) (w 0x15fc3e4897b0f82 0x1efc3e587d10b5a 0x2e3c52b497b8f9a 0x1d2456ec591054e))) (q (q (w 0x266c2a1830d1382 0x1b5c44785ef0be6 0x15fc3e485e50f6e 0x2e3c3124af58f96) (w 0x1f1c2a6854f125a 0x179418689c115ba 0x2b741538b2a9643 0x15e414083ad0f76)) (q (w 0x167a56ec5890b22 0x150c56e4b2b8abe 0x15fc3e48b210bea 0x29145c74add8f96) (w 0xc344e083bb1643 0x16444ec8a749383 0x1f044e085f50a86 0x18343e08add02ee))))))) (q (q (q (q (q (q (w 0x2bd42d586ef0e92 0x15fc3e485e50f6e 0x1b5c3528923111e 0x1bbe3e586dd0da6) (w 0x2c7a4e0cb2115ad 0x1da40b888bb0096 0x1d244e087bb0306 0x1bbc28081771652)) (q (w 0x1f3c3e6878712f6 0x180405289690f7e 0xb5c46040a58f86 0x1bbe0d383ba8c03) (w 0x16223c3c4111449 0x1544462497b8826 0x28fc1e94a7587a6 0x164256ec56f168e))) (q (q (w 0xf3c2554af58436 0x104c3854b218796 0x25ee4bd88c48e17 0xef2385c70b1455) (w 0x153c5284b398322 0x2e461f988c4971f 0x44408582ef16b5 0x2e43b48749031a)) (q (w 0xfc423480af018a 0x1b4c49183f307ea 0x25a439387b70a02 0x17842ef87bf0baa) (w 0x1da25adc7c3014a 0x16444b089d91162 0x5dc1f983d9080a 0x1f0c052872716b6)))) (q (q (q (w 0x29439383cb1722 0x15bc596845a93b3 0xdc41c38aa896b7 0x1f245ad86f29553) (w 0x27043dd4b938bba 0x2ca43a481770316 0x2945c989d89383 0x140438486d2814b)) (q (w 0x2e4e23e850493b3 0x19a654d86690e09 0x1f0c05284cd157d 0x1f2c2f187109537) (w 0xfa43324abf8f7e 0x1b4c38285050bde 0x2e5621984c48ccb 0x16b42f28ab30cd1))) (q (q (w 0x13343e085d70f9e 0x2a6c55f87c3014a 0x1f2c38887cd0fa2 0x1c42334c7d11536) (w 0x117c33489690bae 0x1f0c54d87cb157e 0xad44f746698fa2 0x6340b849ef86ee)) (q (w 0x10b41ea83d29537 0x4b41fe84c50f8e 0x1f0426386690ed2 0x1f0c05287d1099a) (w 0x248c4e384669567 0x175c3e785ad0cca 0x1efc3de87c50a5a 0x4b426284211566))))) (q (q (q (q (w 0x19a43b487c1098e 0x133426984d50f9a 0x19a63e187d1014a 0x1f0c05284cd15d9) (w 0x2bb62eb8968957f 0x2acc55f87c90cd2 0x2d7a334c7c30fa2 0x17743344ab3886e)) (q (w 0x19a455287c88cd3 0x1f0c3e884cd0f82 0x178c3df4669814a 0x2afe0d0815e954b) (w 0x2e5e2b384050481 0x2a3e2b78b77151e 0x2a943e489cb0de6 0x29433487c30f82))) (q (q (w 0x2dde4e58a8e954b 0x23925ccc7050bdd 0x1bea472c3710736 0xa044724b9b953e) (w 0x153c37e858b0d4a 0x189c2d58b710b32 0x2a3c2b789dd0a26 0x109c3e180a5098e)) (q (w 0x19a43e087cd154a 0x1f0c052866916ee 0x15dc5894b778f82 0x153c50a4b9d879e) (w 0x16ac3128b7d11ca 0x1b0449186a50cca 0x131c3de87c508c6 0x132429685d70f9e)))) (q (q (q (w 0x1f0421380a50996 0x1f0c3348aa50f9a 0x23965bb87cb0e22 0x2943e18a8f0cd1) (w 0x175c3e489cb0de6 0x2a9422f88e512d2 0x1004472c7c30f82 0x2aa41ac87b892d3)) (q (w 0x16ac2cb862506e2 0x1b4c282840b0cca 0x195c32a86930d3a 0x14b43e187bd0f8a) (w 0x1f342f187bf0846 0x131c21084c5022a 0x179433488e5014a 0x2bea50ac5d70f9e))) (q (q (w 0x2854466876907c2 0x178c3df85e50f6e 0x131c21084c5022a 0xd5a472c8e5014a) (w 0x2aa43dc82b51656 0x18942f287b706e2 0xf4c22086650b56 0x102c2eb87cf173a)) (q (w 0x18fc37b86d70a0a 0x1aec48e89230d4a 0x1f1c1eb84630d82 0x131c3e187bd0f8a) (w 0x1efc2968669014a 0x1f344b487cb0bc6 0x1f0c2f18aed11ca 0x1f244b486f28883)))))) (q (q (q (q (q (w 0x155446d44418882 0x15bc3138b7108b6 0x2943348441098e 0x1f2c2ee871088b7) (w 0x184a220c44108b6 0x10cc5af445b8ab6 0x100c1fe896107a6 0x2b52332c7c707c2)) (q (w 0x2b5c1c98a45072e 0x10045a686648cd3 0x1f4426687c1098e 0x100438987c3014a) (w 0x2943e884cd0f82 0x109c23346658f86 0x1bc10e8b708de7 0x12c027816100e2))) (q (q (w 0x2d3c45d8b1e8e27 0x1eec0c187130ed2 0x2ca43a481770cd2 0x110405284c70cca) (w 0x11044e087290f86 0x243a052c6650f86 0x22fc1b444418b5a 0x1f3c1928ad28ccb)) (q (w 0x2a9c209874908ea 0x1622334c0a507e2 0xffc2098669170e 0x1eec05283f1154e) (w 0x14340bb81ab034a 0x5ba334c0a50a12 0x28dc553471381b2 0x1ca6052866909e6)))) (q (q (q (w 0x1f0e25a895108d5 0x10142b288bf06d9 0x109c3e688c50b12 0x2dc52687b90f86) (w 0xf541f983d90f7e 0x1da43a480a5154e 0x5240aa8193034a 0x13843e0872902ee)) (q (w 0x29433484c709e6 0xeac4cf861686db 0x1ca647d835a8cd3 0x15dc2c48a8d170d) (w 0x1f1c5b784a31466 0x18a23dcc0a506da 0xab40eb825b0ba2 0xf7425781ab035e))) (q (q (w 0x163c2c48a2b043e 0x2a9c48285770a1a 0x2941b687c716de 0x236a3dcc3f10f72) (w 0x142448287c587e6 0x2943e3836d0f72 0x1f2c1eb87108f93 0x142448287c90e23)) (q (w 0x2941b687c70f72 0x1c441b68b5b014b 0x10f2052c0a50e4e 0x137c28440998132) (w 0x1c46301858886db 0x1faa393c2f10775 0x2dca3dcc4cd0722 0x8e41b547c7899a))))) (q (q (q (q (w 0x1f2e093878a8f93 0xdba3e7c3250fd1 0x1240e047d18476 0x25a614c827c91cb) (w 0xd6c4cfc22704f5 0x1f2e09487ca9383 0xdba50aca9d16c1 0x11fc3ec4a37847e)) (q (w 0x291606480db0e96 0x2a3e2448325166d 0x2a7608b811b0c6d 0x2a9618f837d0751) (w 0xea4553c2df0c29 0xa143184aa986fa 0x26fc5b04ad78506 0x13cc57049bf86ee))) (q (q (w 0xea2576c50915c3 0x72a57dc373063a 0xdba58fc283050a 0x2cae1b58b2985ce) (w 0x1f945adc57f0fc5 0x44007878a96df 0x16b42cc4b718fc2 0x2dde09b836a96e7)) (q (w 0x2c8a5bec29b04ed 0x2dc2591c5ad099a 0x98419f8b718016 0xef41c9858f077e) (w 0x1d2c39587d50556 0x1f840be81810306 0x10444ee4b8782ee 0x2e7e46d8add0c06)))) (q (q (q (w 0x1f525d0c5fd0b11 0x61c0c4872b165e 0x2e2c3ec88970e96 0x1c6c44785ef0a86) (w 0x1f842668b230c22 0x1c52591c5ad08ea 0x14ec13b4ba38e12 0x2e9e10c8276974b)) (q (w 0x27625d4c3910c4d 0x16b45614bab899a 0x2ebe14e827a975b 0x1f625d8c23b06d5) (w 0x1fac2f187e91716 0x17743f389dd0bae 0x2b743f54b8b8fc6 0x2ed6226843a9767))) (q (q (w 0x9fa5dbc54104fd 0x8f45dcc9ff03fe 0x2ef617386249777 0x15fc3f1804d176d) (w 0x2e725dfc4050fca 0x13343f58add173e 0x1f843f389d9098e 0x1f925cfc7e508ea)) (q (w 0x2efc3db8581080a 0x1d2c56487d4977f 0x6ac0bb8ac98fd2 0x1154286849d093e) (w 0x1f7426684b4893f 0x14de29b85889783 0x28cc3f48bad0b11 0x109c5e084750fc2))))))))) (q (q (q (q (q (q (q (q (w 0x248c38286bb129e 0x11d420087db0c1a 0xffc1e98a3f0fd6 0x2eb63f387e107e2) (w 0x1edc5e0c56504fd 0x1f8c1f185830056 0x2f0e3ec8bad07e2 0x1f743a5817d173d)) (q (w 0xae2250c49d0942 0xb5c372849f0cfe 0x16642f987dd03ba 0x1fa42d68b230b3a) (w 0xf843c580770942 0x15645df8bc30a5a 0x1c1437b86c10d4a 0x109c5d685691246))) (q (q (w 0x11d43ec860d0d76 0xf4c20087db0fce 0x2ecc3f083f107fe 0xae623687e107fe) (w 0x1f5224fc46d1785 0x67c0bb874b14be 0x1fa43ee850d094a 0x115c22a85d71716)) (q (w 0x248c38286c10d4a 0x1dac23687d90c1a 0xf4c20087db0572 0x14b43f3847507e2) (w 0xae63f083ff093e 0x12943ec8b4b0e95 0x127e23a87e1145e 0x12862668b870a01)))) (q (q (q (w 0x82412780871181 0xd6453686170752 0x2aa408f837716c2 0x17d43f44087899a) (w 0xdc41dc830d0c0e 0x163c2a185690c2e 0x181e23a829b0b22 0x22fc591c02b04fd)) (q (w 0x1f4c1b8823b06ce 0x181c3ea80870cd2 0x13342ca87df170e 0x24cc36e863f0d4a) (w 0x128436b888f0daa 0xa6c13e408788ea 0x1fac5df80868943 0x1f8c2c187b715ba))) (q (q (w 0x10043ed82b90bba 0x2f02043c3ff0fc2 0x28bc51583e30056 0x1f8c2c187b71466) (w 0xfc41ff82b90bba 0x6340b946078fc2 0x175401484b11697 0x21c3b5846d07c6)) (q (w 0xae42ee86070fba 0x247c525408787e2 0x45409d876b093e 0x1d2c28684c502ee) (w 0xf4c2528455089a 0xf743ec83f10fc2 0x15fc3f183e10f16 0xff404387e5177e))))) (q (q (q (q (w 0x11b62ae86128573 0x1f8c1f08b5f0f15 0x2efc04387e50afe 0xfc41fe83d3089a) (w 0x2b64255449f8fc2 0xae424f8455125a 0x1f8c1ee83f10fc2 0xae604387e50afe)) (q (w 0x15fc3f1841311ad 0x102224fc0870fca 0x21e04382b9177e 0x21a15cc39d0c49) (w 0xa7413e4087893e 0x12c60c98170893f 0x1134262455d8256 0x16a42f4460788aa))) (q (q (w 0x23e425a48d78a32 0x254423148f98a02 0x4e43c549518976 0x1f845b84ad9827a) (w 0xa9419f83be96bf 0x2e1e19c83ba96e3 0xa7c5634b8b8726 0x2e7e1648368958f)) (q (w 0x57a5d6cacf0949 0x178c4974bb3825e 0xe4c1dd4bbf8bae 0x11fc4f187e89783) (w 0xe4c5af49e38912 0x29c5d94bc3872e 0x2f162a081fe9767 0x2260b0808902c9)))) (q (q (q (w 0x11ce014847301d1 0x9da5e3c21903fd 0x2541b34bc983de 0x96c2c74bcb86d6) (w 0xce419f8b5e979b 0xff41eb83d2979f 0x168c22885d097a3 0x2f4e0ef827e88a3)) (q (w 0x2f560ef828104f1 0x166a5ebc92d0989 0x96413d4bd9856a 0x2f76149858e97b7) (w 0xeb25efc3150ead 0x37c3d04be1922a 0x2f9604881c297c7 0x26e25f3c2391689))) (q (q (w 0xa6c13d4be983ea 0x7040df827e97d7 0x2fbe026827a97db 0x5b25f0c31517c1) (w 0x6243aa4bf18252 0x2fd656887a097e7 0x1d1a5fbc0db02dd 0x16725fcc75301b6)) (q (w 0xad417f4bfb856a 0x2ffe175862297fb 0x30061e2851d1329 0xbfa5c2c2a11709) (w 0x277a601c69d0d02 0x36447349df8276 0x340744c0581ba 0x263c3094c07800e)))))) (q (q (q (q (q (w 0x138c5778bd6931f 0x122431d44e3879a 0x10445194aef8b5a 0x3026208840897af) (w 0xf8a605c3f307c5 0x15442c44c0d87e2 0x30462098566981f 0x1cba609c0c508cd)) (q (w 0x3056405876f0302 0x8dc60bc5730acd 0x14240a4850e9833 0x307631a86709837) (w 0x218c007800b0da1 0xa54147800a983f 0x3c005878e9843 0x6fc13b4c238ff2))) (q (q (w 0x3096007800b0382 0x308a613c42714d9 0x446124c238022 0x1ac2614c9fd184b) (w 0x443bd800b001e 0x11642e84c2b8ef6 0x17c2616c6270c46 0x443c9498f931e)) (q (w 0x30be407800b001e 0x30c6064813902e9 0xdaa619c89b0be5 0xbb41b34c3593fa) (w 0x86c10a8276986f 0x30ee1c78b669873 0x174261ec44f0875 0xd40854a17942e)))) (q (q (q (w 0x31062bc8bdc987f 0x9f261ac2311869 0x311610d8c43842a 0x173a61bc2e5186d) (w 0x4e43d045cf942e 0x5ca50bc7f5027a 0x12243aa4c478332 0x15bc2c54c499092)) (q (w 0x2fde0938bf69897 0xdaa626c4cd14d9 0x3840ba4c4f8282 0x1d0c2d6873e98a3) (w 0x31562de862298a7 0x1b9a44cc8990de5 0xe2c1b346e78cd6 0x7b60f6827c98af))) (q (q (w 0x15a62cc1f904fd 0x316e0ad815f0832 0x235a62ec0271159 0xd041df48d78bba) (w 0x8ec2ee851898bf 0x2e7c04b8bcb0b52 0x131c23a850a973f 0x12fc61e4c618be6)) (q (w 0x30f62d485df097f 0xe9a631c1f904f9 0x9c13e4c039806 0xa5c1498c2a98cb) (w 0x1da62c1876898cf 0x30aa60bc233182d 0x2dda634c2a30552 0xe1c1dc4b778722))))) (q (q (q (q (w 0x15bc58889dc98d7 0x31b62a5858a9623 0x188a637c25504f5 0x1df2638c5c70716) (w 0x31ce3bf85d70afe 0x31de6388c758ade 0x1dfa57ac55315e9 0x154c6258c798afe)) (q (w 0x31aa63dc5d70efa 0x319c3b44c7d8682 0x30ac2eb877d18f6 0x319c120476998ee) (w 0x15bc2b38c4b009a 0x279c2eb877d18f2 0x1da42a981d50ef6 0xbb463a86228483))) (q (q (w 0x31e23b4c5c70c12 0x15bc3114c7593ba 0x31d43bd8b1898ef 0x175c3be87690aa2) (w 0x9061208c2b0b8e 0x152c3be860318e9 0x9043bd85511632 0x90446d8c728483)) (q (w 0x180e2c0877e8483 0x13123b4c2811119 0x13343ba4c73826e 0x1eb624187ac98eb) (w 0x18a263dc4c70c4d 0x1f0a63fcb19073e 0xa3c13d4c81884e 0x2004241874c9907)))) (q (q (q (w 0x1fa4241874a990b 0x11f42418756990f 0x1d8423f88549913 0x12243a94c8b9912) (w 0x12243a24c8d905a 0x322c6468838991f 0x1d7c23f88529923 0x3256119827a9927)) (q (w 0x325e1cb83931855 0x143a64cc41b00ad 0xa846154c9b894a 0x17743c04c9d854e) (w 0x1bcc5cd859e993f 0x86413e4ca1884e 0x2e42652c21f1947 0xf2c2044b918796))) (q (q (w 0x32a62a98590994f 0xda41b5823917c9 0xd0c1c283ba9957 0x1c940c58776995b) (w 0xa945af48bd917a 0x13842864caf853e 0x290e521876a9963 0x44a659ca2f0a1d)) (q (w 0x16ac17c4cb58156 0xf4a65bc09d055e 0xcf465a4cb98b96 0x33c3c54cbb96aa) (w 0xfec0894cbd8192 0x279a65fc55707ee 0x14944f449e78a4a 0x146e292851a93d3))))))) (q (q (q (q (q (q (w 0x30122bec5290af9 0xcd45e74c0581c2 0x22f645e8c14979f 0x2dc25c5c1a31715) (w 0xac5e24c15835a 0x2efe2f28bbe978b 0x32b2644cc891919 0x34465e4c8d8346)) (q (w 0x291606c8a44995b 0x1d9a5d9c3891765 0x33c53847678022 0x30060de8c00997b) (w 0x138a215c3c30855 0x76463f43d187a2 0x31fe0ed8cba89c7 0x3aa3d2c51f0f49))) (q (q (w 0x2e7a073c0e70012 0x345f340eb8592 0x2a3e0c48a8e8593 0x18e317864300c5) (w 0x130602584c10811 0x22aa321c7f91845 0x5ca3fcc60d0b5a 0x49c62d48ab804e)) (q (w 0x29e0068393014e 0x2e7e015853d178d 0x159402682590489 0x2f9e1e58988978f) (w 0x162a611c24504f5 0x155a62dc5270a52 0x49c3894be797ce 0x329e65383e29977)))) (q (q (q (w 0xc9e32f868b064d 0x30a232fc7870a19 0x5ba345c3bd109a 0x1440384c2981a2) (w 0x2a2e0c88a8a9983 0x2f021d8c3b10c45 0x3745f64bc18322 0x8f40b98cc381b2)) (q (w 0x3c0088bec998b 0xa3c14a8c21198f 0x7d406e830a9843 0x3c00886da9993) (w 0x20b2665c8670016 0x20ea666c83d0de6 0x275a667c8370b5a 0x8c44644cd18536))) (q (q (w 0x226e44d85f49193 0x3092669c371128d 0x145413e496392c6 0xe0c1c08c2499ab) (w 0x3366047836899af 0x259466dc7a906d1 0x2b6a4b2c38103ae 0xa9c5064cdd8ade)) (q (w 0x337e2bc8626941b 0x33862bc85cf1705 0xef2671c4f3145d 0x16b44354ce59842) (w 0x307a433c86710c6 0x4436d88ff0b5a 0x219e433800b001e 0x2c00780110389))))) (q (q (q (q (w 0xafc3b345258a4a 0x339e00881be90d7 0x21aa643cc870fb1 0x33a61b7836b071a) (w 0x1bca675c1f504f9 0x2e6c2ce4ced8906 0x33be0f5827c8b3b 0x1a625f3cbe70b21)) (q (w 0x238434c48e991d2 0xa545e448e18a02 0xcfc0d883be99e3 0x120c05c89b499e7) (w 0xad418049b58636 0x33de1c5836899eb 0x33e61d588f30d31 0x2fe622f80df17f1))) (q (q (w 0x33ee06c80dd0e8d 0x1d6400780110e8d 0x1b7a67ec7590016 0x217c008800f0016) (w 0x34061188bca99ff 0x340e008800b0381 0x25864b085810dbd 0x34162c1858110d9)) (q (w 0x160467f4d07814a 0x11541f883d29a13 0x15dc2c386090c4a 0x342e1dc86230a52) (w 0x2b540e089d31a11 0x1494008800f0016 0x251c685852b0b8e 0xe6c1dc82a10e32)))) (q (q (q (w 0x2b5637c86588e33 0x2b92685c57f0ff5 0x6fc0e08b7d0b02 0x3c008800b19fe) (w 0xcec294856f0af2 0x162a572c7190682 0x17fc2fd8ae50762 0xe1c1b343b18e32)) (q (w 0x1c662c186c28bf7 0x3092572c3870c45 0x7fc13e4b7d98b6 0x77c11382769a1b) (w 0x34462bf88349a1f 0x344e06280b50ea5 0x1d6a68ac5831065 0x160c4214d178b06))) (q (q (w 0x346e2c1886e9a33 0x1e8268ec58310e1 0x347e00780110016 0x308a690c11f1701) (w 0x8540fd81ff000e 0x1db405b87f083f7 0x2dc3ec4c238e9a 0x1cda691cd130e96)) (q (w 0x4a692c17902fa 0x213468f4d27801e 0x34a600586c29a3f 0x34ae42d800f0022) (w 0x307a696c3950775 0x1743b64c1f8022 0x1743c04d2f8e5a 0x1e0a699c73f1a63)))))) (q (q (q (q (q (w 0xc0a69ac74100ba 0x66c1de4d37818a 0x34ee11d89fe9a73 0x233269ec1f51159) (w 0x5ec1d44d3f9106 0x10c1174d41862a 0x7026a1c35706b2 0x13ea6a2c0cd01ae)) (q (w 0x351e0af815b00a6 0x2fea6a4c583109d 0x236c2e64bfb884e 0x16e433f87009a97) (w 0x18922dcc2db0576 0x20ec415867f89d6 0x353606481728e03 0x125c41884f30949))) (q (q (w 0x1d6c0bd877c9a9f 0x354e14f83bc9aa3 0x12e26aac19911bd 0x348c57847298e52) (w 0x9ec0524af18fb2 0x35664ff80a49aaf 0x1dca6adc5810f7d 0x1efc6aec73300ba)) (q (w 0x358626986ae9abf 0x281a6b1c4011055 0x4a44734a0786fa 0x5c26b3c8bb1acb) (w 0x30140b94d699aca 0x35b653987729ad7 0x35be26a84d30d65 0xda26b0c4d51ac1)))) (q (q (q (w 0x71c0f44d718586 0xad45fe801f1a86 0x71e348868119ea 0x350e18c83110c71) (w 0x239a6b9c12b169d 0x13346b14d75825e 0x35e6113835c9aef 0x35ee1c7838b0f31)) (q (w 0x2f6641b8ccf17b1 0x18c46bec66b03d1 0x7b44734d7f803e 0x360e0fc89b89b03) (w 0x36162cd897306ad 0x133426a89750d55 0x260c34e8485090e 0x18b2355c3a90882))) (q (q (w 0x47c394462d8256 0x358c6c3c377099a 0x201c41a82271b13 0x363608d862a9b17) (w 0x5dc1408cbf0b21 0x35041d488c70ea6 0x363e1bb86910d3a 0x363c1ad811f1ac5)) (q (w 0x24ac6c7c22706ee 0x201c3ec85dd0baa 0x262a6c8c8350ee6 0x36562ca8d938afe) (w 0x7543f88d931b21 0xe842ca82f305da 0x1a626c8c2550c16 0x20e44958ccf18c2))))) (q (q (q (q (w 0x201a630c8370c16 0x143a6c4c8351b12 0x20b40d28c61094e 0x1c5434a888f1b12) (w 0x1a4434e8d410ea6 0xddc41b82b506ae 0x4326cbc7d9100e 0x5760d2815d1a9e)) (q (w 0x23542bf83171345 0x124076815d105a 0x914003800d008a 0x35043a98d970ab2) (w 0xad41ab86910d3a 0xbb41798d91106e 0x182c3ec82550742 0x1dcc3f8880706ee))) (q (q (w 0x74181415d844e 0x1a441ad8a9d0182 0x121c34e8d6f0d02 0x24ac48783a91306) (w 0x1e5c417881b1072 0x201c0c183770fb2 0x182c56085d28743 0x2b062b2858e8ba7)) (q (w 0x201c4958a7718c1 0x12940d2850e94ef 0x14226c8c83118c3 0x222c23a882b09c2) (w 0x27432a864d01ea 0x350417c869d0d42 0x1d4c1a48d2302f6 0x201c3ec83ff1b22)))) (q (q (q (w 0x20d440383771256 0x1e6414b8ac0813b 0x20b441a8233013a 0x2762ea87731b16) (w 0x75417882f71b1d 0x20d440387d90ba6 0x16ac1d0882d1256 0x17742ea809d044e)) (q (w 0x5dc334409d8ee6 0xddc284850f098e 0x1d4c2f484a705ef 0x1f641bb87731a82) (w 0xe842eb8a768743 0x20b21d0c80706ee 0x1a7438a83a11b12 0xd5c34a8691111e))) (q (q (w 0x1f6404e8837056a 0x89c3b9880706ee 0xe862bf8832813b 0x174e14b82930f31) (w 0x1fc40ae8d950139 0x2f64667845a8cd3 0x201c1bb860b1072 0x15fc4d14a778fb2)) (q (w 0x1be438a8a770bd6 0xad41ab86950d22 0x57404e8669106e 0x201c1bb87d9044e) (w 0x47c534409d8fe2 0x28aa0aec4011056 0x23dc0ae4669965a 0xddc0c183a90d3a)))))))) (q (q (q (q (q (q (q (w 0xf942b08a2a94ef 0x133c210842b0b52 0x2a8425d82b309a2 0x165434888f706b2) (w 0x158608f85d50bba 0x350417b84a50ea5 0xddc418869d0e2a 0x14241f28a2c85ef)) (q (w 0x131c26884cf0856 0xd6455084bb0566 0xbdc34888f70ac2 0x20b4200882b023e) (w 0x20c441783ff14ee 0x9ea159c59506ee 0x24ac159442b8502 0x1dcc40387d90baa))) (q (q (w 0xbdc41642b3906a 0x1a5c34886cb02ba 0x1004415811f06b2 0xad41bb89cb1822) (w 0x2a74372415d906e 0xd645ec801f03ba 0x1a444ba88c319ea 0x182c3cb881b0d02)) (q (w 0xbde41b82b506ee 0x11141f6840f15fd 0x17c434c8613049e 0x1c1438a88c70be6) (w 0x24ac66782f70d3a 0x182c417881b1072 0x1f6441b880706ee 0x15863448bfc85ef)))) (q (q (q (w 0x18d43368671038d 0x175c17b41c78086 0x201c3ec815d0a5a 0x1dcc159815d906a) (w 0x197e32f850e8567 0x5dc0c1882d169a 0xa5c3cc466d9062 0x28b62eb892a8ce3)) (q (w 0x1ccc560cbad0a1d 0x30466ca82b2975b 0x167c35b85b30851 0x157c08f8a9d0b36) (w 0xd5c1ac80bb0182 0x1a04348897519ea 0xad41bb83a90d3a 0x1e5c40d866d145a))) (q (q (w 0x1f6441b88070c16 0x131c28444298ab2 0x333c220898308ea 0xe82336c8370c16) (w 0xacc60884298852 0x2763b987f1013a 0x60c0bf8bad1059 0x5ec3a9883102ee)) (q (w 0x185c2b486688567 0x45425846b7899a 0x30464ff8bc4975b 0x2eb41ad822704fe) (w 0x20c441586b7105a 0x1a7c34889330802 0x17541bb83a90d3a 0x23c01488e6975b))))) (q (q (q (q (w 0x2eb40bb817302e2 0x24aa5d6c5dd080a 0x2eb64038bad0baa 0x2bc6c4c11502e9) (w 0x1a4467a83591b17 0x6fa6c7c2b50d02 0x5c413e8c65011e 0x231c0bb828102e6)) (q (w 0xddc6c7869d0752 0x2a6e08a8a9a9b23 0xd6434b86cb14d1 0x2a6e4158a9b1b33) (w 0x20b26cdc1990a1d 0x2d542008d9b1536 0x17a46c883150ea6 0xddc418840507fe))) (q (q (w 0x2a6e3ec8837056a 0xd5c03f801f038d 0x1a4467a8bfd06b2 0xad41d4869d0d02) (w 0x1f643cb881b145a 0x1fe296880706ee 0x15220e3ca671b21 0x7c373c1e90dce)) (q (w 0x33d45fe820307da 0x1a0c46385f10be6 0x20da00fc69f0e0e 0x1fc5168177038e) (w 0x20d45d688371536 0x1fe40382650fb2 0x1bdc1ab855f17b1 0xad418b801f0d26)))) (q (q (q (w 0x17744c589a31342 0x1f6403f857f1066 0x201c1bb860b04ca 0x9fc0158bb8803f) (w 0x71e02488e680ff 0x27400fc01f0fe1 0x9ec63281c6813b 0xe8441a41c7811e)) (q (w 0x6146b38752945b 0x5dc0b98171011e 0xea46c7869c9537 0x28e43cc4bad86ee) (w 0x348c41681b119e6 0x18f438a888b0d6e 0x8cc1ad86970d22 0x20c408f827b044e))) (q (q (w 0x20d46b1829b0fe2 0x17742ea898b0afe 0x1ade3b9809d0b2a 0x358c2668a471401) (w 0x1ccc3a98d231922 0x6ac0d381a3105a 0x15fc41a829b077a 0xdc42ca85d51316)) (q (w 0x2743f886b71403 0x68c67246b78ee6 0x1e62523cd231716 0x291c4454ce5872e) (w 0xcfc3cc4a479062 0x2e2c1de83bf072e 0x6ac2864cf38346 0x9f26c7c4e11acf)))))) (q (q (q (q (q (w 0x33542c84d9183de 0x367e31f89c09b3b 0x29a26ccc11f1b31 0xdc45238657129e) (w 0x47c3ec82b51b32 0x366614d8cf2948f 0x1a5c31e888b1a46 0x47c3ec82b506b2)) (q (w 0x2e2c5784da18fe2 0xa54147830d0f32 0xdc40d583bd0776 0x47c523882d1b42) (w 0x77c4d74a478fe2 0x348c13d827d044e 0x33cc4d7c7d90ea6 0x1fc414d87d9056a))) (q (q (w 0x17ac1a64af1906e 0x1342bf82451346 0x33cc200827b106a 0x2bc41b8829b0772) (w 0x1dcc41b8a471056 0x89c0ef89b2948f 0x33924d9c27b04fa 0xefc6228af18726)) (q (w 0x33ce0d58ce5877a 0x1ade04e86b7148d 0x36860be8d990ea5 0x3684416829b19e5) (w 0x5e45c5875299e7 0xa6414787330f32 0x33cc3b94da3852a 0x20aa35bc09d0d6e)))) (q (q (q (w 0x20ca679c11f1b1e 0xa6c04e4d8f8bba 0x2740c88ce49b4b 0x20d204ecda50d6e) (w 0x262c495857f14ee 0x1ade2ca88070baa 0x33960d28a77905a 0x47c41584e114ed)) (q (w 0xddc34e869106b2 0x143453b4da5900e 0xa041d58da519ca 0x29de157880706ee) (w 0x1d4c69183150601 0xeac34e868114ee 0x201c1bb82af0fb2 0x27440382b30502))) (q (q (w 0x10a43b94a778fe2 0x29dc113815d0853 0xeac34e869106ae 0x27415782810566) (w 0x1dcc3f8880706ee 0x1ade35b87f094ef 0x24ac1d48da50a19 0x69440383770baa)) (q (w 0xabc35b882d135e 0x1fc44038377013a 0xc544f68d408d6f 0x26be3ec87531a46) (w 0x29dc35b82b3100d 0x89c6cb46b78ee6 0x1fc435b842902ba 0x304315415d8ee6))))) (q (q (q (q (w 0x1ade68783568853 0x26ca00fc01f02b9 0x366469187d90536 0xabc3b98da11402) (w 0x291c00f87f1013a 0x5763b9801f1b42 0x1c0e679870302d1 0xa5414782e50f31)) (q (w 0x1c0a4d9c3bd0776 0x6ac69189b306e2 0x27415787f11b32 0x5744168773003e) (w 0x366469183008e07 0xd6434a86850fb2 0xefc1b8830d19e6 0x1c0c0bb8da31366))) (q (q (w 0x1fc43b9815d105a 0x57600f809d055e 0x5ae048809502d5 0x1c0e17382e5128d) (w 0x1c0c165819102d5 0x7e0ae801f013a 0x2761ce839f0f31 0x312a0aec6911381)) (q (w 0xf5c0fd416b8a9e 0x7c41d856f04fa 0x26ce2bc858e8e07 0x9f42bf81ef1065) (w 0x163c4e0c56f106a 0x26cc500c79913db 0x29de6c98834948f 0x1e642e086230ade)))) (q (q (q (w 0xa5c04e85950526 0xbe43818b1899cb 0x170405586250c46 0x27b404e89b30f32) (w 0x7c41d883119ca 0x339614b809c8e07 0x266c41c4cf39076 0x33cc31285ab0b7a)) (q (w 0x222c41584eb19e7 0x1a743508655111e 0xc5441d882d075a 0x17043384d0f8502) (w 0x3394313862504be 0x20ec68784f50ce3 0x272672c7730fb2 0x7c41d8d0f93da))) (q (q (w 0x13ac526882a9b27 0x17043128d97898e 0x1fc44f689b30f32 0x348c00f883b1b26) (w 0x18942e08a4693db 0x348c67289ec9b27 0x201c38187530ee6 0x3442381c7f1003e)) (q (w 0x7bc10c88331896 0x368e01c807293db 0x16ac41a855f0b35 0x2743cc86251622) (w 0x25d41ab8293052e 0x201c1d5869d0d22 0xa043ec8837056a 0xdc4312883a8abf))))))) (q (q (q (q (q (q (w 0x14cc1038d7e9b4b 0x24ac2f888c319ea 0xad43cb882f1072 0xdcc1ba87d9106e) (w 0x14d44d14d7f900e 0x1041ae4da78bd6 0x2ec0608c010236 0x369c5fe83050626)) (q (w 0x36942d5859b1afe 0x1a043488975111e 0x20dc15a869d0d42 0x201c1b983750fb2) (w 0x18942e385d29803 0x99460083ad1256 0x201c1b882811076 0x20ec2af87731803))) (q (q (w 0x26cc2e387988abf 0x2ff404e892b0e02 0x89c13b81df13da 0x1a440ae8357023e) (w 0x20dc15a883b0d02 0x343c312409d8fb2 0x1c062e38a4682bb 0x1a741d4892b02ba)) (q (w 0x7c41d87f1013a 0x15342c8409d900e 0x15fc1e9883302bb 0x15bc3cc88350b96) (w 0x15e441889c10aee 0x1894313801f1076 0x291e00f883b1383 0x1fc42af809d06e2)))) (q (q (q (w 0x35fe3818773003e 0x157e41d86710abd 0x1a0434886b71185 0x20e449583a90d3a) (w 0xabc40387d90fe2 0x1fc42af809d0baa 0x2766bf8773003e 0x58c31481a11931)) (q (w 0x22c0eb82eb02be 0xb4c166800d012a 0xb342d28624859b 0x20ec6bf809d06e2) (w 0x1c0c41b409d803e 0x1f643f882af056a 0x157e4d78772859b 0x1dcc6918ce51801))) (q (q (w 0x2704403855f0ea6 0x1fc404e855f06e2 0xb34403801f1076 0x1a5c3658aa0813b) (w 0x20ac08f83590abf 0x19c6263877309d6 0x2a82381c5510b21 0x270634e89af91ee)) (q (w 0x18ac020855f06b9 0x47c0b480bb0182 0x1404212848c9803 0x19544a786d3096e) (w 0x175441b8c010cae 0xc4c31881cb0d5a 0x20bc40d892b062e 0xf9407787d90f2e))))) (q (q (q (q (w 0x368a246c807023e 0x18c414587330342 0x1e5c417881b1802 0x253c55046ad8502) (w 0x12341d686ad0cae 0x13d4415882d1382 0xdd41b984eb1632 0x201c3ec88310ce2)) (q (w 0x365a246c4c70ee6 0xb3404e848d1a46 0x1dcc00f883b0fe2 0xb366878d92813b) (w 0x201c3b982b30139 0x7c166883a813b 0x20ec679882c859b 0x353445d8d68891b))) (q (q (w 0x71e0e381708ce3 0x274338c18d0ce1 0x223c518848c8d5b 0xc5414083ad0d42) (w 0x4546bc448d8ea6 0x2bc0ef817504fe 0x20dc15a8cf517fa 0x1a743408691091a)) (q (w 0x1d4c18a8281075a 0x1a743828a5e891b 0x77c5fe86811803 0xc5441c8c9104fa) (w 0x15e41224c998ea6 0x7fc3808c6d13ba 0x4540ba8a23180e 0x2ff4341869306ba)))) (q (q (q (w 0x9f411381df13da 0x64c64c82b504f6 0x1d4c18a82cd106e 0x201c04e86ad091a) (w 0x1fc43ec801f1076 0xb340e38172859b 0x1ab43f8801f091a 0x71e3ec809d100e)) (q (w 0x1d4c0c4850d1059 0x1892166c1770ce2 0xb340e3448d88ae 0x2ff20e3c09d100e) (w 0x175c1d042cd8d6e 0x32442a888db106a 0xeb435188ed0a02 0x20c458c84c70502))) (q (q (w 0x1d4c27a882d0312 0x15844c546ad8ce2 0x1586280857f0dba 0x15442eb81fb0c11) (w 0x9f40ef85611922 0x18642b78579106a 0x2c6426389670b1e 0x13d441681891062)) (q (w 0x19c43a983150d5a 0x201c04e81c70fb2 0x2763f8801f1076 0x71e34e86911409) (w 0x1d4a0fdc29d0e65 0xc3418d83bb0362 0x1ade14d809c8d5b 0xe541dc82f10c49)))))) (q (q (q (q (q (w 0x27b61cc8a008e03 0x20ec04e86b70e02 0x1c0635b8a47003e 0x7c41d839513d9) (w 0x20aa4f6c09d0d6e 0x1b7432e888b09d6 0x131c6918c910a02 0x26cc3cc4a01905a)) (q (w 0xee45008339067e 0x20ec3f88da113da 0x1c0435b809d003e 0x77c2b049b3905a) (w 0x1fc4625883504fa 0x1b5c44785f50a86 0x65c49c8c910a02 0x1dcc1cd83bd02ee))) (q (q (w 0x20ec3ec882d1366 0x1adc41c809d003e 0x1c0427a8701098e 0x2741d8801f1076) (w 0x281200fc01f1076 0xe643cc409d8d26 0x20cc2ee82f68ac3 0x268a17bc5810b06)) (q (w 0x1c062f586b78b06 0x1dcc41d87bf05ee 0x17ac35b87be85ef 0x7c17b87f08d6f) (w 0x77426a86a885ef 0x1aac4c18487090a 0x49c6b246a98882 0x1d4c3998b4f197a)))) (q (q (q (w 0x1aa449cc1890316 0x206c2ee8837199e 0x160c419883b105e 0xddc41687bf0b02) (w 0x20e449587f11076 0x1adc00f880705ee 0x131c31d42f7803e 0x5dc287850d08ea)) (q (w 0x20e44958ccf0cda 0x17742eb883b100e 0x18ee3df85831066 0x163c4b3841707a5) (w 0xddc31d82f68d53 0x1fc441d801f100e 0x18ee02e873285ef 0x252417f49b3834e))) (q (q (w 0x265e44789969293 0x363a4f6c4871279 0x288e3df8a018b06 0x17c03080bb0c69) (w 0x1a543718685060a 0xad46c2835703ba 0x206c5118837199e 0x16043f887d90f2e)) (q (w 0x20e400f87bf0b06 0x1dcc00f87bf04e6 0x291e00f87bf04e2 0x17c2511c01f1445) (w 0x25d438285f313da 0x1b9437681dd17b2 0x16043cb882f0c72 0x20ec1bc837b0b06))))) (q (q (q (q (w 0xaac52c49ed999e 0x17438287330be2 0x27b40f082ff0d02 0x288c41b8ccf056a) (w 0x1dcc17b87d90fe2 0x20e400f87bf105a 0xaac31d4c99948e 0xdc464c830d076e)) (q (w 0xbdc3b98a471366 0x18ea4d9c01f0f7e 0x160c4d98955165e 0x1dcc17b801f0f7e) (w 0xc640f082fe8c77 0x26ce08b8d8c92ab 0x14242c484751585 0x1a6430984c70ad2))) (q (q (w 0x1a54348888f0e2a 0xf5c2574a4786ae 0x2adc287850d1a9e 0x1efc2c188330356) (w 0x2ec2144ac38d6e 0x143c5678a328853 0x33961508aea9933 0x7c17b8ac30c75)) (q (w 0xdec6a189ec8c77 0x7743728d770d32 0x1be438a895517b2 0x20bc34a86910d0a) (w 0x20dc15a883b0f2e 0x27b62c088350b06 0xce43408c911425 0x4b43cc8bfd1056)))) (q (q (q (w 0xeec15382a1061a 0xd741b8826f077a 0x5c408a89ed140a 0x64441b82b5105a) (w 0x288c41d8839199e 0x1fc400f87bf0fb2 0xeea4f6c2f70c76 0x175c68a4a138676)) (q (w 0x1efc38089ec9587 0x28cc2874701803e 0x1434679c4f313db 0x18c433381dc9a1f) (w 0xb544aa8bd91a87 0x1c543cc868912ea 0x1a6415382a10e3e 0x143411484c70d52))) (w 0x20bc2878a47156e 0x20dc15a87971062 0x160c2c08ccf1076 0x8a641c87d9033e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,963872587053916246),(49,19948973277228446670471174),(63,126456052441258),(67,14564114486),(68,990895282853142668),(76,1089988771796639923),(78,15385102504420222361626),(82,1425454),(83,58337349292467648046719120),(115,963870386419859607),(117,9003105586046356021395),(174,15503794352),(181,1139539913844588713),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,11843327642267988451354),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(238,194620672491619),(244,10847144907794660253702),(246,96768768680071),(253,963867638781100048),(254,1035923583082487942),(255,1035927981128999046),(265,1035925232752582790),(276,2810231495336555031340457151419943537399521327),(278,9150422825756194070571),(279,10994736874783114616842),(288,1139547606466412574),(289,1053937981860438154),(290,1053944578930204810),(326,247603725700719154157431570448),(345,963817603619627039),(348,139104597278901),(349,11289920813158069854226),(350,11289920815357093109778),(356,8929066404873044705419),(357,837769598330101906),(358,52178486817342868605389232924977979442),(359,1089971177462849682),(360,1089973376486105234),(361,1089973376620322962),(379,9298122889035471306838),(403,2028399433919380983149711151349784),(420,1116998273120780440),(422,1116994424628682904),(438,139103322202328),(464,126458199367766),(472,16980582593),(480,869298094524858513),(484,14794739153262386675778),(488,1139531116543705242),(532,117570471175457090184601610),(533,11745443889),(544,309521584070535900715876286496),(552,136355885244596),(557,14020088509751536410684),(566,14020088509751536091179),(569,100065759912082),(582,1139531666568159420),(591,11745411217),(592,12953444518),(594,1026944424662892697),(600,15100797082),(607,995413179554291858),(608,128657693180059),(609,120410684514454),(619,247617025508246573941046968386),(620,307039356319764441765379637314),(621,1026944424931451080),(622,13872496542762007986201),(625,1139544861982654637),(628,125359158419656),(630,1139544312227045589),(650,16644907175),(652,15705358563),(653,1859799),(658,124806650757288),(667,15839584483),(676,1621353597059530792),(683,1117020816129196200),(686,15101026463),(687,1418684466263973919),(688,76472454166387487000559702),(694,93696068076206599713513494),(698,139103993299117),(702,1135037413930541228),(706,224307486441518),(713,129757942751377),(718,1544798451580682290),(732,36272091640008663909163026),(733,2515308503280075497729613917339700),(742,1135043461982863572),(743,9150688575525389566132),(744,1117027414004367540),(745,963869288183488598),(765,1139516821147631786),(768,282280554205729115229634494482),(769,128653464035358),(771,120411087610010),(774,1540294300586934359),(782,136355885326525),(789,14351864145614343323654),(790,12953542815),(791,14647012050793696149510),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,9298122885736667791446),(798,3514655),(799,3547451),(800,4612172457770786373692),(801,837768498281513018),(804,3350805),(806,3449113),(807,3514649),(808,3547417),(810,3383583),(813,1544770410074472480),(814,3547423),(815,125359426699424),(816,2150183021712667094620374800023562),(817,14794739135668052885538),(818,8965964399367460831366),(819,3187043),(820,136355281420516),(821,3186983),(822,40213710944530646991690677667374759968),(824,117658415734870),(825,3350827),(826,12618009843415447429145),(827,3186995),(828,3252531),(830,11326598117525976858630),(831,139104597270716),(832,3383607),(834,3449143),(836,3547447),(837,554655474912267365300886044768),(839,3350841),(840,3383611),(841,3416379),(844,14020088512500852293692),(845,80273610948675),(850,3547457),(851,3219811),(852,1026942225639702704),(853,11419330894642318083404831811721506229119512674336),(854,557137702331060462073510567991),(855,14942313105852063088706),(856,711649014735487006),(857,15052993570294320398402),(858,70124486732194071539032209),(859,136903560380502),(860,120960977199251),(862,188572418924626),(863,235851150450710),(865,1035908187906162790),(866,2842945),(867,2842911),(869,3514715),(871,8412584596255030968459),(872,1089951383434608754),(876,1589839395187032124),(877,1116972981198831736),(879,1053922586415644778),(880,963880283702419595),(883,31738066224959517207355398),(887,106115490054289),(888,436896994691334169),(889,12618090910408166268950),(890,1860050425496748082),(891,3416435),(892,3449203),(895,10588976081698453446681),(896,9298167937126372917334),(897,16711753904),(900,1860049874130239575),(901,9298276034515499253960),(904,136905641263321),(905,824246703410593939),(907,15101296673),(908,1035908187906162735),(912,170979964411926),(915,1103488024195801248),(916,3394610770117956812826),(931,684627416971264024),(947,1026919683100868776),(948,1950155949793017888),(963,125359158403272),(965,819735405792378934),(967,837749804301860922),(969,864771402066083904),(970,14832738480),(972,963869287847886934),(974,981864992377716826),(976,1008886590141939808),(978,2454431560583041301546289728946210),(980,1053937981860438171),(982,4464634531228745654297),(984,1950089428668399638),(986,1135006073687965820),(988,57128644878783260614418486),(993,414381199336292374),(994,16980467913),(995,309514329630174497402702397472),(996,846779546028163211),(997,819742553758810166),(999,9150404751430072582169),(1000,1058448728716075162),(1020,37783396492986990254022712),(1075,76171477310752275358351477),(1077,8412557571359201657000),(1088,1035907085977903135),(1089,2629919),(1090,1445673074652561430),(1091,9150621011629736509529),(1092,11437373169657520209951),(1093,10551947470165694996502),(1094,1950094376537817120),(1095,3449209),(1096,3088705),(1097,36574286156377732283760672),(1098,8264979067335235330075),(1099,1026940026482163865),(1100,284755528881373903497283764246),(1101,36573843403009611417452576),(1102,8486484160886587252763),(1103,2892063),(1104,3088695),(1105,1896081971361808440),(1106,9335169520463760695496),(1107,36574286084320138245832736),(1108,1035914785378320431),(1109,91819959640199),(1110,129205167055014),(1111,128106058031264),(1112,10738720915),(1113,86441553801713007995387935),(1114,708131022280062442320593084447),(1115,87971601768595),(1116,846779546229530771),(1117,87971601784967),(1118,1008911880251637793),(1119,1094477525801844870),(1120,282280554095039643588122443794),(1121,11437526296992653131814),(1122,138554170474700),(1123,11806479192865622130736),(1124,12550791341),(1125,15772016813),(1126,10551929453568162258970),(1127,139104596893867),(1128,2629947),(1129,1445688469694595114),(1130,309514328670813196232205615135),(1131,614092012926716688527107997874),(1132,8154325639884241059904),(1133,16980467944),(1134,7121285487298574753916),(1135,123708548317337),(1136,309521584070576447957808676896),(1137,118208238706841),(1138,94018647244934),(1139,963850593868234838),(1140,13688047119174080364604),(1141,55314591967526261657600136),(1142,3514721),(1143,2892097),(1144,106115221495968),(1145,3121473),(1146,85221144477754),(1147,3383643),(1148,3579082731499056414752),(1149,2842939),(1150,2580767),(1151,1134987379708313724),(1152,837756952268292154),(1153,1139536065151107225),(1154,1139536065151606984),(1155,1139531664957218976),(1156,29319845722916825407553568),(1157,106113543651481),(1158,36574286156372784414244886),(1159,36574286084320138514333728),(1160,1950094376806252576),(1161,2629943),(1162,1445686270402805782),(1163,2810167),(1164,1292563883072208918),(1165,16980418780),(1166,3449175),(1167,2810143),(1168,157785824878614),(1169,3383639),(1170,3088727),(1171,2547999),(1172,869298093920985248),(1173,9150548936445525671993),(1174,1139536064883155144),(1175,9150593984536427307062),(1176,3579064714900986396694),(1177,3416445),(1178,9150593972441799458873),(1179,11548112178695171801122),(1180,7895922589220525842465),(1181,14315123807345938333762),(1182,1621353595046060072),(1183,16980418748),(1184,720663361889706131),(1185,869297544769192109),(1186,102815008735371),(1187,106115490054319),(1188,18136064262251954405982246),(1189,1094504467595583658),(1190,127005875372207),(1191,3416411),(1192,409875950441480218),(1193,12765664863547799822362),(1194,11437526291494759424041),(1195,106115489964192),(1196,139101174341792),(1197,127005875364010),(1198,103366643826847),(1199,8486484121853924925523),(1200,1053937980115337350),(1201,68915892985504014513070252),(1202,70729281732942006387622062),(1203,14564270256),(1204,106114617491601),(1205,128657893621807),(1206,128657894260832),(1207,11806208971939372072977),(1208,11745411121),(1209,3039547),(1210,3383667),(1211,3039553),(1212,12416581801),(1213,16913350888),(1214,118208171557017),(1215,1116998273120780461),(1216,1715907196183052320),(1217,37783211921949166198521888),(1218,3039543),(1219,87971601760403),(1220,1135037413930401964),(1221,7651246166),(1222,102816753819802),(1223,37783396497499936803749944),(1224,118210453299353),(1225,2028448957264014187361744988487686),(1226,2028404384168011861222355525255174),(1227,1896143544348737592),(1228,13872496542212319518776),(1229,13872496542762679066649),(1230,9298275992726473170974),(1231,11812593707),(1232,1135024761694109782),(1233,8053899350),(1234,16710942806),(1235,9150639008432972570679),(1236,8053997654),(1237,7651115062),(1238,14698422431),(1239,1860037229746282527),(1240,13651153631026661179442),(1241,117570471193471488694116358),(1242,4464580488031405129753),(1243,1053944579265749130),(1244,1053944579131490442),(1245,1035927981598785687),(1246,1116976274834137143),(1247,37781330205425513064038426),(1248,1445706064028196895),(1249,990912328639144095),(1250,118208171557011),(1251,10671570967),(1252,100615985512595),(1253,16242229475),(1254,3121467),(1255,74961665682618988334882871),(1256,11806461178466844147744),(1257,139103993348266),(1258,11744403495),(1259,129205167063215),(1260,34760196396652087829258272),(1261,849303339624973870246088081440),(1262,139104597401820),(1263,120410684514451),(1264,7084261359569871495198),(1265,819708464468508697),(1266,13651108582383788974135),(1267,2040035),(1268,1859767),(1269,1117027414004408500),(1270,1121521666641985696),(1271,309519768837001462063827255318),(1272,1008893187614048303),(1273,139100838338653),(1274,990912328639144083),(1275,139104060407989),(1276,15906234541),(1277,103915594293418),(1278,12685009069),(1279,11745444009),(1280,133605024776239),(1281,1053944579131490459),(1282,11585073225236054728730),(1283,123617277192009961460531234),(1284,3247018800930479292438),(1285,1103514963975757970),(1286,106115490046121),(1287,7121204408759574691976),(1288,15839584457),(1289,1121502422705283232),(1290,309517654212968340240143351840),(1291,8264857502583775559738),(1292,1693488158186602552),(1293,1139544860908855483),(1294,1396207697464320022),(1295,9150449786876590481433),(1296,8707854100274663620672),(1297,1094492369678942294),(1298,1026942225639637192),(1299,96768768565387),(1300,120407194779795),(1301,1117022465396867272),(1302,128658297241686),(1303,1026944424662982860),(1304,15101296799),(1305,1121521666642092236),(1306,129204361674891),(1307,1058448728715903115),(1308,106115020226720),(1309,74960522106096258303393944),(1310,106115221528736),(1311,139104060383445),(1312,1139544861244612796),(1313,819750800297426998),(1314,5866744739803985289270),(1316,120410617782426),(1317,10551929440923711389721),(1318,3394610769566388969494),(1319,986391685037965471),(1320,129757942915241),(1321,11275534473),(1322,16711999664),(1323,106115490054297),(1324,1441897),(1325,860209),(1326,1693419986250825777),(1327,113650833504966254321205273),(1328,1135035764528939229),(1329,134702725243050),(1330,29319698112917294823981078),(1331,10738720907),(1332,1558314197057232922),(1333,1562802403186245664),(1334,29319845736440270149648410),(1335,1562812850090295378),(1336,87421443293329),(1337,12550668447),(1338,9298280538114992275660),(1339,128657222680662),(1340,106115221422225),(1341,716157013416132753),(1342,1396214294534086678),(1343,1292563883072307222),(1344,16926990841650492131721238),(1345,3247018800379179819034),(1346,76473745632148873740386504),(1347,869295894494970001),(1348,869282149592932502),(1349,139101174431903),(1350,129207918821576),(1351,4464548965583463874585),(1352,194069708595222),(1353,3579082729849721454614),(1354,15100797063),(1355,106115422945433),(1356,139101174431897),(1357,7895922583171802341393),(1358,123615100291544634567647238),(1359,3514711),(1360,1558296054712459295),(1361,10671570977),(1362,11806479223652350337056),(1363,14020088496554242416693),(1364,114859759342597481028821024),(1365,544755279439118142566552436874),(1366,100616052662425),(1367,1697892797673570336),(1368,36573843362462369485094944),(1369,133605428519059),(1370,106114683740217),(1371,15101239456),(1372,106115422896282),(1373,106115422896287),(1374,15839133801),(1375,8117414153834812571793),(1376,1026944420837269649),(1377,136903559659567),(1378,1418702609883824188),(1379,106114483224721),(1380,6490985149463174725240367836741664),(1381,262474119589653374185372729350),(1382,15101296785),(1383,15101173905),(1384,118208238706823),(1385,8707408186728694349856),(1386,3039519),(1387,117269494144196338226946082),(1388,6899902026121131114550),(1389,1139540462862344379),(1390,1139539913643598028),(1391,299616249518986732073845473305),(1392,125359426871496),(1393,123709487833241),(1394,1139544861982597307),(1395,1292583676697788442),(1396,8634112174271495766216),(1397,15772025005),(1398,125359426830536),(1399,309521584070576447955929595929),(1400,963876435814318166),(1401,139104597278907),(1402,16711622825),(1403,13318999627365622546498),(1404,69521204585161303841251476),(1405,11806208973589042167833),(1406,12617969311018800898073),(1407,269902968788159846498022473772),(1408,269902968788159846498022473789),(1409,259998239548003133278107533346),(1410,227055057428562),(1411,100616052662407),(1412,7626953570371634206016490371997718),(1413,10551929440373620023313),(1414,10588976082247068418073),(1415,106115422855328),(1416,139103993299125),(1417,9335169527061367455956),(1418,3039579),(1419,12953518225),(1420,139103523545288),(1421,1139540463399272636),(1422,9335169527061367455961),(1423,122105197422654854925770786),(1424,1117015867454570701),(1425,11745443975),(1426,106115489857681),(1427,139101174235281),(1428,851283146058317978),(1429,102816485294234),(1430,1933513),(1431,15570837649),(1432,9335169523212271427798),(1433,1715924790516842528),(1434,37783211944482009621430304),(1435,29319845722916825407619104),(1436,106115489988767),(1437,14905428604010761609222),(1438,1139516821147566234),(1439,1117022465396867241),(1440,1089975025887764626),(1441,73146911988722182323912850),(1442,8929066404872709161106),(1443,139103993274569),(1444,103366643761291),(1445,10671562902),(1446,138554170466505),(1447,10671571089),(1448,1441253589946597408),(1449,1121524415622447308),(1450,1121521666105114777),(1451,1121502421899804825),(1452,15772483789),(1453,126456051884086),(1454,11806479192865622130720),(1455,819754099772031030),(1456,11806479192865622065184),(1457,1139544860908806325),(1458,1139547609687875765),(1459,8929070911221921120426),(1460,10671538209),(1461,139104060407981),(1462,65288783422205408773849233),(1463,128658296979510),(1464,869287647553724561),(1465,13651153631026661310546),(1466,79723989368865),(1467,139102919286954),(1468,960671696029296940649682370594),(1469,87971600752663),(1470,810744701695393960),(1471,1445708812606111776),(1472,10551785325735635533849),(1473,139104597016749),(1474,106115422945453),(1475,869298094323531929),(1476,69521204585168451740827801),(1477,12953493657),(1478,64383048328715367900954771),(1479,129757875806377),(1480,16913350857),(1481,12987052816778589241376),(1482,990912328840200339),(1483,8707921672960638042284),(1484,1855549574715605080),(1485,3039575),(1486,1139547061408727245),(1487,15637856423),(1488,16712040665),(1489,1715934686054383703),(1490,1049465718582927530),(1491,1049435481946013865),(1492,139104060407995),(1493,37783175050993312446734368),(1494,393702715667657787947958591520),(1495,11745443985),(1496,1058449279075868826),(1497,990894734506721427),(1498,981904030141407378),(1499,15503581354),(1500,1035927981598785670),(1501,8671005642625087791238),(1502,1139544860908757171),(1503,127008626122806),(1504,106115221594271),(1505,869298644146520118),(1506,12215189671),(1507,15906324651),(1508,1040428282691272873),(1509,103366643761299),(1510,15839240365),(1511,869296444452053046),(1512,127008895623380),(1513,11745443879),(1514,96218676338727),(1515,1121521666642125017),(1516,7505115548278825726657081645686839),(1517,130303940485293),(1518,15839125677),(1519,8264825944946160115767),(1520,19647073926779507122053142),(1521,67707778714526292569571424),(1522,98416425255046),(1523,623996741945458425264772317352),(1524,8633913996643820191879),(1525,12953444522),(1526,96217066455174),(1527,11812593803),(1528,87971601760395),(1529,8043465016613079097377),(1530,67707778719034290243453024),(1531,118208238706835),(1532,7932816107608877383704),(1533,111829918476942290041921591),(1534,11437499272096421175334),(1535,1139540460714762419),(1536,15200662100674456322073),(1537,19647258430258388293517350),(1538,824246153117778006),(1539,963870386017198219),(1540,128657693294730),(1541,128108541427846),(1542,126458401570950),(1543,16712040649),(1544,100067303571623),(1545,12617969311018801094687),(1546,106114214731921),(1547,129207784300717),(1548,129207784399021),(1549,15101264027),(1550,11031450212346624032774),(1551,8929251051358054056050),(1552,1026926829993599151),(1553,7896044219949998620695),(1554,8412526042313250930856),(1555,284755528881373903497283764250),(1556,824246703410593945),(1557,810742502202261534),(1558,9335169527061367193780),(1559,864790096045736000),(1560,102815008759955),(1561,36574286124867380446691360),(1562,102816082665626),(1563,102816753819818),(1564,101716571013289),(1565,76473487157030168680571050),(1566,73753441132047226266411154),(1567,65289410570967669760229511),(1568,16979976365),(1569,101716638163113),(1570,12416573609),(1571,123705729687702),(1572,9150566928848098377817),(1573,139103993397424),(1574,37782510941183411468107802),(1575,986391685037899935),(1576,118209782210714),(1577,9298248963432396005392),(1578,1139547611231781052),(1579,1139513522210095274),(1580,127005338452103),(1581,1876144),(1582,1058448728514551943),(1583,1121502421899878560),(1584,125359426732185),(1585,127005405601927),(1586,96768768532615),(1587,810745251451093022),(1588,810745250310135838),(1589,1139516821147680944),(1590,136905037242544),(1591,103915661418669),(1592,1139547610761617589),(1593,120960977617083),(1594,8043492053604476100638),(1595,139104597401788),(1596,128653464494110),(1597,139104060145757),(1598,9335174003719671251113),(1599,9187397382547881271432),(1600,517964540790104086),(1601,106114617548970),(1602,9150422813659485626426),(1603,9150548930945954291766),(1604,1008923974476701785),(1605,1117015863091470423),(1606,136902151200921),(1607,5829855740962542395422),(1608,1117015867252736089),(1609,8929233021562488823895),(1610,129204428857517),(1611,869298643206914078),(1612,1121521666641625233),(1613,1026944423790117017),(1614,869293696008568862),(1615,127004197142558),(1616,34760233285634986286137366),(1617,128104917229737),(1618,15637799081),(1619,8634112174271495225478),(1620,16711549097),(1621,6936818041062713122950),(1622,716156463526002742),(1623,7121262966551994310710),(1624,15101288608),(1625,1026944424528674976),(1626,7969822201690503454856),(1627,6936804533559882047509),(1628,9335156008563756302517),(1629,100616052662419),(1630,87421443252359),(1631,614088687900872197106937569428),(1632,96768634388625),(1633,824254949747777674),(1634,8670793969594042417311),(1635,8412526041763293757574),(1636,6789226075725204021383),(1637,1116991675178483832),(1638,846818694760842776950768074774),(1639,9298249001915302977622),(1640,129205569806511),(1641,106115221545021),(1642,136355079651503),(1643,68915893012529460567990440),(1644,846779546229465235),(1645,70729097265498520043225259),(1646,1139539913106530491),(1647,139102986404013),(1648,9335169527058145902765),(1649,1026944424931434711),(1650,15772164269),(1651,68915413320611904489603206),(1652,8412557571358597644442),(1653,100617126535303),(1654,103367622207080622914215958),(1655,100617126535337),(1656,1040437628540108969),(1657,1121521666642124960),(1658,11437499272096421175318),(1659,1139513522210095258),(1660,309521584070553915114385702944),(1661,6752224486891466080280),(1662,810742502202212376),(1663,1053941280395296874),(1664,846779546028318867),(1665,8412526040113959207050),(1666,15705358383),(1667,15705358510),(1668,1053941280395296815),(1669,126456320319546),(1670,8486322025807343845510),(1671,136904500322464),(1672,128657222590550),(1673,963853886832238615),(1674,126458199195695),(1675,126454038126616),(1676,126458467663919),(1677,133056342933551),(1678,136354877866031),(1679,1008905284121591904),(1680,86441553675610017862246425),(1681,963870386016215063),(1682,1008885483583037465),(1683,564555065922452710034360025104),(1684,569521333484595538356677460070),(1685,1035926881885814886),(1686,1139516820946329760),(1687,837756401773658159),(1688,1089957978893049873),(1689,1089957980906864687),(1690,1116979578671136815),(1691,11437373169657520111647),(1692,869298093987979409),(1693,129205167055017),(1694,1058448729051619463),(1695,11843201538727830872090),(1696,11806208974138932191257),(1697,262474119626695491017844785186),(1698,968367938397724810),(1699,5111721883152100232447106214953105),(1700,126458870366255),(1701,9150688575525322817748),(1702,87971601784979),(1704,8486213926217247629345),(1705,869298093786661009),(1706,123708548309145),(1707,11812552750),(1708,11409891374),(1709,117659421990998),(1710,963857191340261423),(1711,963865988373282902),(1712,122408351372412926619615298),(1713,129206978297942),(1715,15101296833),(1716,7895927126909040771158),(1717,824246703410462806),(1718,963873135332605982),(1719,123315045737123898500644930),(1720,846779546430816403),(1721,12550660241),(1722,7896048721899419648086),(1723,8670933553689733603414),(1725,9335016375533689962582),(1726,14352026281799475060742),(1728,64684025391519459930357846),(1729,8634116660276319305863),(1731,37782510941170765540966431),(1732,10671538203),(1733,10670530583),(1735,133605024907350),(1736,127005405601961),(1738,16308330582),(1740,963876434874671190),(1741,123709554942105),(1742,16644440239),(1743,15975673097578183352346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573242,get4 s2573242 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573242 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c142f984750a1d 0x1ab40cf8bfd0d02 0x291e41b8ccf06e2 0x17cc2f883ed1279) (w 0x7726a7c9750e0a 0x333c6a78bd90b02 0x78431c86e50dda 0xde43568583148e)) (q (w 0x20e4114837106f6 0x1f6441d8797105e 0x18ec3808a230d6e 0x7c3df87f105ee) (w 0x8a62c187be83c3 0x9a44a442f7803e 0x177441b82b51806 0x7c3df87d90fe2))) (q (q (w 0x1ab646983a68c77 0x20dc15a826b04de 0x1f643f8863b1b1e 0x24ac419801f0f7e) (w 0x20ca31dc2f7100e 0xbde17b863b0bae 0x13dc58c854d1a95 0x15bc31dc6270c46)) (q (w 0x288c4188581106a 0x7c3df85831066 0xbde17b837103c2 0xbda35bc5811069) (w 0xbde00f87bf1586 0x2e3c31d83950ac1 0x16042ee88350ade 0x78400f87bf1062)))) (q (q (q (w 0x1efc2c1883305ee 0xbdc0f083b1003e 0x18402f8634803f 0x7862df862480bf) (w 0x1dca17bc56f0b1d 0x6cc28645619a46 0x1c0622a86a88c77 0x30f23cbc4750a11)) (q (w 0x7a04bc5a9012e 0x14bc0ee49498bc2 0x184c2f886e30ab6 0x121c499888f1ac2) (w 0x1104355869f0d42 0x156e0c183a91306 0x1d4c64881890881 0x1dca355c839105a))) (q (q (w 0x20dc2ad8a238ce2 0x20bc3f8882d06ee 0x20dc66786ab1036 0x1fc441d83771292) (w 0xa046cf455b9072 0x47c34c8cf90e3e 0x1aae0c18377099a 0x20cc2bf84011069)) (q (w 0x1fc4355882b0bca 0x7c41688371072 0x361c1348cf88d57 0x358c0c18377099a) (w 0x1aac3df8581106a 0x20dc41c87f1105a 0xc943a989491446 0x156e41d88390ab6))))) (q (q (q (q (w 0x163c2c8857b16a5 0xaa415187988af7 0xd5c04186008d57 0x176c2ad460186b6) (w 0x33822adc807003e 0xcbc19b879913fa 0x20bc6488ad2905f 0x7c2f08839061a)) (q (w 0xdc45ff830a905f 0x131c5268729015e 0xa5c13a87991622 0x47c113856f003e) (w 0x20ac417858f0fe2 0x20d42b789d30802 0x27a44198c410afe 0x1ca63b9801f0bca))) (q (q (w 0x20be17882ed0c45 0xe8641a85e50741 0x174c588814902e9 0x7c11e8c05198a) (w 0x27a42b789d30b1e 0x17944198d11003e 0x156c403801f0e52 0x34543df801f0bb6)) (q (w 0x2c6a2adc01f0bca 0x24e43b947299422 0x201c416855b0306 0xc9463087528ab7) (w 0x20c42f083ff0cda 0x1fc41bb855b003e 0x20cc688883b100e 0x179400f466d9072)))) (q (q (q (w 0x1384566466d8cda 0x2adc354850e9273 0x7c2ed866c9293 0x288e2ed801e8cdb) (w 0x1794418856f0cd1 0x7c1d0801f0cda 0x19a62f28d148743 0x7ea1d0ca230741)) (q (w 0x2d6425241fb9536 0x17bc19285430ea6 0x1c6c352888f118e 0x20d466786150e3e) (w 0xddc41885811402 0x1fc441c84751076 0x1aa40fd87bf098e 0x5dc286850f156e))) (q (q (w 0x156c15987731062 0x14345eb88070742 0x5dc2ad88310a1e 0xcbc65a41fb8742) (w 0x20c44a487168cdb 0xe840fd828102ee 0x13d438b41fb8ab6 0xe842ad81fb0d53)) (q (w 0xe8618b83a883f7 0xeb22adc67d0579 0x23b434e850500ca 0x2122032c6870d02) (w 0x17ca33ec87f099a 0x252638283a90c1e 0x1b7a500c28713a1 0x292511c6c30afe)))))) (q (q (q (q (q (w 0x8e45a44a4780ba 0x2b0e30785009537 0xeb25a4c54f0b21 0x194c0924b5394b6) (w 0x103430b41258c5e 0x194e1878b1f0d5e 0x21da58fc25906d5 0xf0c2354b598afe)) (q (w 0x2f6613e80a497af 0x20e0dd80830ab5 0x2922adc5830149 0x29fc4664bff8b02) (w 0x16043f24a7f818a 0x30f626686149807 0x9ea630c58310e5 0x30d40524cc58522))) (q (q (w 0x34464918c1299f3 0x1d0a6a5c29703d9 0x251c0524d4f80ba 0x358e23e85009ac3) (w 0x204a6b2c05d0e81 0x133444c4d798b02 0x154c15485909aff 0x26f43e7874a9b0b)) (q (w 0x26f450f874e8f9f 0x226e266889a943f 0x117c69180b90e89 0x363613683ac9b0f) (w 0x1cfa681c00f1a05 0x15dc3134d8f80ba 0x1cf26c9cb1907a6 0x15bc4094d978ade)))) (q (q (q (w 0x15bc3bf4d9f8b02 0x90c5e54da18b02 0xd9a6d1c2cf001a 0x218c60f4cdb99b6) (w 0x14946818566983f 0x2c7e1c78b1e9b4b 0x1caa6d3c38f19bd 0xea41438741062e)) (q (w 0x15941214da98756 0x4dc3138b1f009a 0x2c7e5bb84eb0722 0x1cd22aac5550b21) (w 0x1e125bbc743099a 0x17439a4c7598ea 0xc14137835c9b57 0xd6c13483aa9b5b))) (q (q (w 0x195c32a86930d3a 0x11f418b8b369b5f 0x36ce64f877c9b63 0x26fa66fc39f19bd) (w 0x36d608f826d04e2 0x36de291851f0bdd 0x36e641580c50fb5 0x2c026ddc56f0c4d)) (q (w 0x2c063088615081a 0x36926dec9131a6d 0x36962b782f70546 0x1ba660c2a31981) (w 0x36f41d64dbf80a6 0x9cc6e0c1831b7b 0x8d611a836a9b87 0x349a6bac1331ae9))))) (q (q (q (q (w 0x512693c00b0022 0x1f4a6e2c0070012 0xe40374dc7823e 0x372e05581089b93) (w 0x3736055839d02bd 0x2db2116c22d10ed 0xaa45a44b6d866e 0x374615485549b9f)) (q (w 0x374e099812f0f41 0x98a6eac04f00dd 0x375e02882370ae6 0x1df26ecc0370211) (w 0x32c3584ddb8b06 0xc5c23e85f49bbb 0xe341c48c2a9bbf 0x378e1c487989bc3))) (q (q (w 0x37965af83171995 0x1ca59bc47d166d 0x4a453d4de7806e 0xad4213859e94f7) (w 0x21e426688449bd3 0x244648886fc9bd7 0x18d26f6c25f00d9 0x1eea090c1210246)) (q (w 0x1eee40881238b06 0xcaa6f7c5831021 0x9842c54937926e 0x37ce1298d029be3) (w 0x1cf26fac39919c1 0xe542924df780ba 0x37ee1538df98732 0x29e25c3c395170d)))) (q (q (q (w 0x1a146d64a79835a 0x36b632b86590d26 0x22a26a9c3831aa5 0xa841dc48a98b06) (w 0x60c0be874e9bfb 0x60c0c487449bff 0x380e02e87229c03 0x44007800b0f39)) (q (w 0x2e3e2b78b8e9c0b 0x381e424811f1001 0x34a2702c8411c09 0x12244004d29801e) (w 0x382e68185fa9c13 0x1cca706c93f10d6 0x1ed2707c753030e 0x16042668deb19ca))) (q (q (w 0x12cc32a86d30a02 0x1d8c244887e99cb 0x3826704874c9c23 0x317a672cce51115) (w 0x1d12709c2a5034e 0x1c8a70ac181030e 0x385670a872502fa 0x1d6a70bc33311e1)) (q (w 0x13343b14e1988fe 0x386e5bb81870eaa 0x307a14fc29f076d 0x10046824e1d8726) (w 0x1df2710c5e51c3f 0x38962c18e238bca 0x3812713c1a71479 0x2c92714c3970726))))))) (q (q (q (q (q (q (w 0x1745bb8e2b834e 0x38b671084cd1c52 0x353a377c39b0ddd 0x2a442808e2d162e) (w 0x353e23f80b702fa 0x38b44018ce51095 0x2a446a78501065a 0x2dc23f817d1c42)) (q (w 0x353e0eb8df499cb 0x272c6fac56f172d 0x222a716c5e51a9e 0x3412717c6f3123e) (w 0x38c613285e51c5a 0x33962ed85e119ca 0x210c4398bab10dd 0x38842c185e51c67))) (q (q (w 0x388623f817d0bc2 0x259458881490775 0xd9c1b48d03065a 0x24fc1d88d4f10d6) (w 0x339471085e1070e 0xec4718496584ca 0xee2672ce210bc2 0x259419982a7070a)) (q (w 0xf4404c496599ca 0x4dc2758c7306d2 0x200c08f884a8133 0x38860d38ac699cb) (w 0x17439a811f0e59 0xe5c3674e3182d2 0x14f629e85908d9f 0x19a64b285e70cd1)))) (q (q (q (w 0x25962f385db1071 0x339a1ccc3991bf9 0x3412673c00f0016 0xbac1684dfd8bca) (w 0x38de0d3815e9c6b 0x389271cc2a71691 0x2e2c69346698cd2 0xeda693c1810e72)) (q (w 0x1d72367c1a30d9e 0x83c1934e3b8b02 0xc9e01b8a0e841f 0x179471ec5831101) (w 0x38fc53c8d169c7f 0x29e671285e50cd2 0x33f43a28e211c05 0x29e419a8333065a))) (q (q (w 0x6b454346698cd2 0xe140d183b694f3 0xa7e1c1829e9c4b 0x1c6271fc5831c65) (w 0x2e5c294800f0016 0xeec1df8397054e 0x9940c88cbb1782 0x17842f286691396)) (q (w 0x1fc25cbc5e51a0a 0xef2720c74d08fe 0x19a26f8c2a11be2 0xe5c4ab4e438322) (w 0x160c42d8d2892af 0xcb43348cbb12ae 0x2e5c2f28e430666 0x130620884c08667))))) (q (q (q (q (w 0x33ea5cbc0d317f1 0xbec6c34bf981a2 0x34a60c68d4c99f7 0x299a6a7c3b11a9d) (w 0x24466c4d87831e 0x29e0eb80a699b3 0x33826ebc2a31bad 0x148457f4ce183ae)) (q (w 0x2b060d08ac095ff 0x2622bdc1d90af5 0x64405340998722 0x375e1c68dd6814f) (w 0x15ea380cc5b0e01 0x29cc334457b8546 0x340a199c3331c86 0x1d9c7054e4384b2))) (q (q (w 0x1cb40c3874c9c17 0x34b61968d2c9c8b 0x3522723c24b06ad 0x39262f28333033e) (w 0xccc725c5e51a91 0x37de2c08df69c9b 0x160c71185e51101 0x22067248e4d0366)) (q (w 0xd92711cd870f41 0x2adc2574365855e 0x32143f84ab78a1e 0xe0c1c08c1e9c93) (w 0x393e1c983b69c9b 0x2ada728c5e5109d 0x392c729c50f07e2 0x3812725c8810666)))) (q (q (q (w 0x131c27086151746 0x219c28784750a1a 0x2e2c5788c1f0f6a 0xefc12d8e5106e2) (w 0x160c72583350776 0x176c44083331c2e 0xcd67168d088667 0x385c4ac82651c1a)) (q (w 0xe1c19a47b59a5a 0x9944ac8e170f6a 0x176c44083331a5a 0x2f5c40d43338bc2) (w 0x1ed616381c2866b 0x1fc63f8847d0fe9 0x219e41984830eb5 0x163c62d8bdb1849))) (q (q (w 0x28344a3829b065a 0x21ca196c333014a 0x21ba440c8790afe 0x163a506c8750afe) (w 0x159413d4af197ce 0xe4c1cb89629747 0xccc05283b518b6 0x28e45be432d865a)) (q (w 0x385c052829b12c7 0xcb6199832d12ae 0xcce42b847d1075 0x1ff2494c3971251) (w 0x15fc4224bdb9a16 0x179c1964be79086 0x32561478c94865b 0x34261cb828f0771)))))) (q (q (q (q (q (w 0x347a685c22706ad 0x34b63cc8ccb08fa 0xefa706c7f11001 0xa941db4e17852a) (w 0x392e1188d029c5b 0x394613d825700e1 0x39566ff8e010edd 0x1d3272bc1870e5d)) (q (w 0x1c4a72cc7ed0312 0x2ccc61e4713831e 0x179c0fd4b33899a 0x70272ec47d1cb7) (w 0x397e1b58369058e 0x1d3a6eec0d11bb9 0x37743a34e619cae 0xc1c13f4ddd811e))) (q (q (w 0x8ec163836e860f 0x399627584c49cc7 0x399e40881830ef9 0x5ca734c3911cbd) (w 0x60c3584e6b811e 0x15fc4094e6d8f26 0x30a60c68c289cdf 0x20423e0c5830f81)) (q (w 0x6f42cf4e6f9cde 0xe4454d41bb8376 0x11f44ec84cd1102 0x17846838a0d145a) (w 0x10145f341bd880a 0x6f62f381bd1ce3 0x20cc23e8e691c65 0x6f405285e70b06)))) (q (q (q (w 0x39ce13a8af09c67 0x398c11d81c306dd 0x22045d58a0c8387 0x11f45164e63945a) (w 0x39a4731ce631ceb 0x179c71981bd0386 0x1f044214e338bc2 0x32c18547c19c66)) (q (w 0x1f040e18be69cd3 0x1d720dece33037a 0x1d6a3e0c77f1852 0x1f042bf877d1852) (w 0x1974382888b14be 0x1bcc36089230d4a 0x47c4a847c188fa 0x15fc719c77f1853))) (q (q (w 0x39e6614877c9cef 0x1f0405781751cee 0x2f6c7378a0d084e 0xcb42f381fb08fa) (w 0xf4a3e0c405037a 0x15fc3ae4e77914a 0x1f062f087c09cf7 0x33ba73ec5830ff5)) (q (w 0x11f471f4cef852e 0x274c12a8ce09c7f 0xddc5994e7f9bea 0x38fc72d4e818b5a) (w 0x6f405289cb1cfe 0x396e2f08d07065a 0x11f42bf89c91c65 0x109c3e08a2317b6))))) (q (q (q (q (w 0x38ce0de832d03f6 0x109c71989c91cf1 0x1f045ed8a0d1446 0x6f419681fb08fa) (w 0x1b4474088fe9c67 0x200a73cc7930f1e 0x3a0623e87ff1756 0x1b4c2808c2918e9)) (q (w 0x39e44e4860d1246 0x109c3e08e8108fa 0x30a60de832d03f6 0x1b4c4d7c9af0f01) (w 0x21f426685011392 0x11f473c8e811852 0xcb40de87c103f6 0x2c4467786429853))) (q (q (w 0x1ffc21388f9098e 0x246c67780109d07 0x27244d74e859622 0x140447c86d3084e) (w 0x7047418e85098e 0x38cc6148c4113a6 0x6f419681fb08fa 0x179c4e58e5b0f82)) (q (w 0x26be1bb89828f83 0x1e723e0c5e10f81 0x7ac13b49c99ce2 0x33bc3b34c29852e) (w 0x68401d4e338582 0xf34226810d021e 0xc2c04d81eb0872 0x1d5406580a11c66)))) (q (q (q (w 0xddc220830d064a 0x1fcc42088091096 0x10e60fd847d108e 0xb041ab83711859) (w 0xcbc73442c1855e 0x9d41d683250eaa 0x33bc008858f0502 0x1b74352863f0582)) (q (w 0x274c26382270a02 0x232c21c8e850ade 0x346405289c917ce 0xcb440481fb08fa) (w 0x6f43e087f31082 0x6f62f085e71396 0x30ba160c7c91cbd 0xcb4737443999de))) (q (q (w 0x1f2620381c28f83 0x20440de87c10246 0x7ac7394123865a 0xdbc18682310616) (w 0x283416380930882 0xdc409184c51446 0x28320f5c1bd0582 0x7ac2638b350b5a)) (q (w 0x100c44082c106e2 0xdaa0f5c1bd1a0e 0x162a3e0ce5f009a 0xc2c0fe82190426) (w 0x131c26280930aca 0x16b42208b35061a 0x1c6468d82c706de 0xdc42038c61014a)))))))) (q (q (q (q (q (q (q (w 0x7ac3e480a50f82 0x2202091c123037a 0x28b20f5ca0d11c2 0x7f6091847d0bce) (w 0x2942f3847d1a29 0x6f40fe87c90246 0x7f62008d068247 0x187c2c74213837a)) (q (w 0x131c4848281058f 0xa5c2aa47c186e2 0x288c219801107a6 0x1f042628b9d1236) (w 0xe2c3e484390806 0x48c1098c410582 0x1f2473a81bd065a 0x48e0de82130bce))) (q (q (w 0x43a109c4011cdd 0xf4c46283fb07ee 0xfee0498433011a 0x1d741fe84030dbe) (w 0x288a21cc57f10be 0x1d6c1fe840307f6 0xc94262843910b6 0x7ac22084c7061a)) (q (w 0x22045068bdb06ee 0x6f409182130802 0x48c1968e5d065a 0x84e1758bbc83d7) (w 0xfee4ee8b1108a1 0x7ea21cc42108c5 0x114621085e708c6 0x1f061f883f5021d)))) (q (q (q (w 0x1f2618683250eba 0xf4c3e489db08a1 0x288c0498433011a 0x131448d857f0806) (w 0x1f043ad44519cde 0x10e44ed830d064a 0x24c219808d07a6 0x39bc22884031446)) (q (w 0x13142f381fb08fa 0x13145ce83fb1236 0x6f40f58123065a 0x2360de81eb09d6) (w 0x232091c2870e75 0x398c5f3408d8bc2 0x39e43ce41bd8bce 0x4d40988a2283d7))) (q (q (w 0x6f604681bd026b 0x239c1fdc4271899 0x4bc3ce86d111fe 0x35d221cc04b022a) (w 0x2342f3843908fa 0x6f221cc08d026e 0x38fc0fd4451880a 0x20541fd88188f93)) (q (w 0xc8c12488c087f7 0x18fc1d4835906b6 0x148c2db86dd0d4a 0x1334599850111c2) (w 0x2542420c7c706ee 0x210443e88c5884e 0x1dc08a8e8107f6 0x2e8c2c743fb83f6))))) (q (q (q (q (w 0x9243d2484184ea 0x223c5b0835b0bde 0x1c7c38d86a50c7e 0x21042b385690c26) (w 0xc7c26a84d30616 0xddc4878b35061a 0x211c42587f30b5a 0x202440e879b1086)) (q (w 0xbec3e480a507f6 0x2540de89cb022a 0x10e422881eb011e 0x39742f3808d065a) (w 0x6f42008439065a 0x2340998a22837b 0x7ac47289d283d7 0x4bc0de89cb011a))) (q (q (w 0xc3418541eb811a 0xfee63c877c863f 0x7ec5f388c51419 0xcb40f58e5d022a) (w 0x1da436e4439811a 0x10e62f3843888a3 0x9d4702882f0615 0x33bc47b858f0972)) (q (w 0x11f426385010da6 0x7ec04a808f1d0a 0x12c5ee85e70382 0x10e42b789d31cfe) (w 0x272c0468115065a 0xf8a04ac1eb037a 0x4d404641eb8f82 0x4c40e04135812a)))) (q (q (q (w 0x25409a89d30096 0x178404689cb037a 0x62c0c48722811b 0x4d62c18e66812b) (w 0x23419680a51546 0x6246ee8172837b 0x4a40b381770f26 0x23421cc1771cd6)) (q (w 0x2920dec1bd065a 0x23419681bd026a 0x2e8c605858c826b 0xa7473781bd8bce) (w 0x4d455184fd117a 0xfea3b4c32d011a 0xa743b48183037a 0x2a8c09a84fd117a))) (q (q (w 0xf8a0dec32d011a 0x5dc03987698072 0x13f445e829d1caa 0xcb40de84390bce) (w 0x203a046c135011a 0x12ea09ac77b0306 0x3740ba41bd884e 0x1f261fe8a328873)) (q (w 0x9f413f821b1c95 0x9844f58a409083 0x246e26f8b1d03ae 0x39da4e4c13b1729) (w 0x25ea247c48f0926 0x123a385c70b0a4e 0x14a42c4448f892a 0x10d44fa45278a4e)))))) (q (q (q (q (q (w 0x26064c08612886b 0x28ba4b9c9731409 0x290628489eb87fe 0x33d22b0ccfb0ac1) (w 0x2440ba4b339142 0x9140e98bc4966b 0x6642854b959372 0x2ef611c8bb89747)) (q (w 0x2b2a5eec5d516cd 0x28e41a54acb878a 0x287e50f87d4985b 0x12da626c9b90149) (w 0x222c3638c79823e 0x1d5c692877699df 0x349c68f4cfb9c2a 0x37765d780a49a4b))) (q (q (w 0x38ce42881831025 0x1e4a71fc1831011 0x62c39e4e5b94ce 0x38fe71f87749cbb) (w 0x284a719ce330efd 0x2fcc4044a138726 0x204c0c4875c97e7 0x350405a88849cbf)) (q (w 0xf2c1e684fa9cc7 0x397672e885089f7 0x2543ab81850e6d 0x39a61538c5e812b) (w 0x20f24a6c29d1299 0x15cc6154e3f9c7e 0x39ae2c8858f0aa6 0x39c65e18e2b0e55)))) (q (q (q (w 0x347a739c2ab1471 0x39d673489571426 0xc0a73cc3e515c1 0x343a740c31903c6) (w 0xcfc70b4d0f8356 0x60c5358aa09c2f 0x397e72f885094d7 0x57248cc91902d1)) (q (w 0x334085415d853a 0x39844054e838142 0xc5c5694e61812a 0x3a1e3e783ac9d0b) (w 0x1d9a744cb2519f5 0x1992745c2c50462 0x3a2c1b446659536 0x2c6634e8b86d6))) (q (q (w 0x3a3624b850e998f 0x22fc09781c106cd 0xd2a332ca9b0cca 0xcfc7124e8f8346) (w 0x3a4611c81c09c4b 0xeb2749c19d0a1d 0x60c3c14e958856 0x60c3b54e9790aa)) (q (w 0xa045f04e998fba 0xd644e686989d37 0xeb45ea8302939b 0x1f325eac6a50d12) (w 0x3a7639f878100ba 0x158669185610ed5 0x2923e4c5270f91 0x247c2354d238536))))) (q (q (q (q (w 0x3a7e0d58956923f 0x3092750c4db0a11 0x2d9a751c3410676 0x3a9663583870676) (w 0x3a9419d893f1c95 0x31f6635838718fa 0x1b42131c23104c5 0x33a2725c3e10806)) (q (w 0x105c0b24ce9826e 0x12b41e980ff0836 0x110c0428992882f 0x112403d8992810b) (w 0x110e2bc8bcc8837 0x7cc2a783370d69 0x12b65bf896e83e7 0x2c407a807b02d1))) (q (q (w 0x5bc09386d080f7 0x1cfc53d8cbd0d6b 0x1e040c4875f0316 0x2c624c9c1770306) (w 0x361c3684a7b9b92 0x1cfc4c980c9019e 0x6240c587810ebe 0x5dc53349938306)) (q (w 0x33c06486d096ff 0x5445078c1e979b 0x2c94507c3970726 0x5dc36881710042) (w 0x61c39f8993102a 0x22dc5bf8bcd0ebe 0xa9460f48b782ee 0x3f4055806d1c4e)))) (q (q (q (w 0xaac40a40fb81f6 0xdc08086ce81fb 0x218c02780fd00da 0x3f639f875f102a) (w 0x512367c339183d 0x17325bfc4b3152e 0xb4c17c84570dde 0x44c5bf8847026e)) (q (w 0xa9460f833918fe 0x52c0298051141e 0x1b3e19f86ce96ff 0x1bc0288b7f076e) (w 0x1b4406a8021141e 0x1d7c40a808f01fa 0x1b3c1df40218e7e 0x1bbc6a340fd80a2))) (q (q (w 0x2a5c16946ef89fa 0x13ac2e682f90122 0x19a471b84550dde 0x2ac1c98c7f196a) (w 0xa9403487cd183e 0x14c36780fd0532 0xc9c60f40fd80a2 0x3ec0ad83970726)) (q (w 0x1d7c39f802101fa 0x22dc3c0817d0302 0x864c9881502ee 0x2ac07dca87183d) (w 0x387207ecac70d9e 0x3f4084815b006e 0x307a07ecac70d9e 0x2ac0ab82d39c5a))))))) (q (q (q (q (q (q (w 0x393c60f41578d9e 0x55c084803700d2 0x1cfc56386cf01fa 0x5dc0b787810302) (w 0x1a60108993102a 0x42401b8b8b183d 0x2ac16940fd8d9e 0x388436780fd029a)) (q (w 0x55e6ec8c1e81fb 0x5dc0c080fd0e7d 0x1a40108993102a 0x3f60b9878080d3) (w 0x1a6010817700d2 0x1a43af817d01f9 0x2b82010c1770042 0x1c04286406987e2))) (q (q (w 0x84286885285a7 0x214c431806902ee 0x214c0bb850f0042 0x4f451b40218042) (w 0xbe608f884680d3 0x307a193cbcd02e5 0x15bc5d44455865e 0x1bbe1eb89048cd3)) (q (w 0x2022380c203140d 0x23c1b748b78de6 0x283e0bc874e9327 0x1372183c239060d) (w 0x28de67685ad124a 0x8e461a89ff001d 0x2b1e2d684dc950f 0x2dfe06f80db0f25)))) (q (q (q (w 0x18925d4c57f109d 0x25cc5fd4d4785da 0x3726120878292e7 0x12ea6ecc2970149) (w 0x127c05246c78d8e 0x389e02684089c3b 0x2a32716c04d0489 0x30dc5b34e37981e)) (q (w 0x15dc2a88ae896cf 0xbdc2c78a550b22 0x154c57a86089c9f 0x3a9619e860895eb) (w 0x90a753c27f0149 0x27a446b4ea9809a 0x2e43ea48d78b52 0x92c1ad49e98e9e))) (q (q (w 0x1f3c50f425184a2 0x287e2788b9c8f9f 0x142a755c2b50609 0x2412285c4f50326) (w 0x3ab628486191422 0x15e427185c50af5 0x15ee13e8d0689c7 0x1892757c27b1a0d)) (q (w 0x2c643104eb1925a 0x149c2a885f70b0e 0x341a310c5d91c9e 0x10240038e4f9772) (w 0x16242bb8e270bb6 0x18862eb862111b6 0x4435c861915e9 0x171457a46198a4e))))) (q (q (q (q (w 0x149c1ec800b07a6 0xff420186191446 0x186631085d70ade 0x27261e9892d1391) (w 0x18244c682451c9d 0x74409d89c90aa2 0x18841fe85db0a4e 0x18642e3856f0bae)) (q (w 0xa4261845c9393 0xf4c4968eb105e6 0x18642e389c907b2 0x188420183fd0a4e) (w 0x11766078a8485e7 0x91430485871d5d 0x149c0058b6505da 0x171457a86250ade))) (q (q (w 0x24b420183e30af2 0x17641fe845d07a6 0xa5c68346198a4e 0x149c2018a230022) (w 0x24b62c885790ade 0x26e25e84c10135 0x39c04d840303a1 0xbbc176833d0c4a)) (q (w 0x24b42e3860905ca 0xbcc30c855107b2 0xff422e85790ade 0x175c2ed85d90c42) (w 0x15fc428409b8a4e 0x5ec5f040e7909e 0x5ec73142f3816a 0x12f611d8e9488bb)))) (q (q (q (w 0xd7230cc48315f9 0x8cc13f462193aa 0x27261198cc4925b 0x2924eac17b1495) (w 0xacc6b64a85897a 0xbc03942b382ee 0x239c6ba8d7095eb 0x33162ae877295fb)) (q (w 0x35b60fd832d003d 0x35b40bb83851649 0x393c15988069c9f 0xbc5ba42b39ada) (w 0x5dc6948d689c9f 0x383c39981810ee6 0x1dcc45d82b3105a 0x5dc4168e0f0302))) (q (q (w 0x22ea6b4c2b30e66 0x36646af4e0f82ee 0x383c3b9817f100e 0x7a6afc2b30e66) (w 0x5e43b9855d1ad6 0x5dc0038d5f0ea6 0x357e6b482b30e66 0x20c46f98d7506d5)) (q (w 0x86c196801f1abe 0x35ae0bb83bd0776 0x1dcc0b780a701d1 0xce43a981791aea) (w 0x1ccc0bb83bb1ad6 0xcb400f8d5f0566 0x1d4e196801f070a 0x331232fc8df0cbd)))))) (q (q (q (q (q (w 0x1d4c0fd880702fe 0x7ee15987331ad2 0xace01980d511d5 0x243c61c82291341) (w 0xc341a284751072 0x1d4e0fd81090216 0x24ac14085530449 0x1a741d483ab061a)) (q (w 0x2bc01381690caa 0x1e6401982b30ea6 0xe240a68361100e 0xdc41c2838d0722) (w 0x35d408a877303f6 0x8962668500829b 0x154e6b680291ae9 0x20b20f6c1ed0149))) (q (q (w 0x20c423a82250cbe 0x20b23a9c6d303f6 0x86c4bc48eb94d2 0x23dc28688ea9343) (w 0x424088814f0ea6 0x35d401981151342 0x35b409b882b0aa6 0x268619f8a9691d7)) (q (w 0xfc458c848d0955 0x30e66ae81ec891b 0x1b4246814b0215 0x5344188c391582) (w 0x35b46ba80330ce2 0x20ec2a983450436 0x17e4246406d91d6 0x189408888310a1a)))) (q (q (q (w 0x154c0368109029e 0x19c40a68d750066 0x1b66b688eb1076 0x2ac0a58ded0f31) (w 0x18141788346868b 0x20e449588a2868f 0x105c0b484a90cb2 0xd1c1a28109015e)) (q (w 0x7ec41885ab08ae 0x223220bc475022a 0x2d5436e82811256 0x54c27c850100ea) (w 0x20c420b8625098e 0x20b46ba802f03f6 0x12e220bc475100e 0x13343a9845791ee))) (q (q (w 0x1dcc20b848d9076 0x53409b882b022a 0x20b46b6806d0ce2 0x42a20bc8311582) (w 0x7ec0b480af068a 0xa0457a4553822a 0xc341a281128bf3 0x195434e85f9075a)) (q (w 0x1dcc0fd84170aa6 0x35d4017806d0ce2 0x1ba1a2c8071ada 0x105e6ba802f0296) (w 0xc3405788850759 0x7ec20b81130216 0x105e6ba802f022a 0x1a8c41d88ed0449))))) (q (q (q (q (w 0xc341a383ad0c46 0xd1e23a880703f6 0x1bc41d81530c4d 0x2bc0b486550ea6) (w 0x20ac08a877303f6 0xbc338814d026e 0x54e1a28d6d1aea 0x12322a9c8f714d1)) (q (w 0x54c084814f0c4e 0x4543b98417068e 0x19c40a681371056 0x35b46ba802f00da) (w 0x201c4188ac1105a 0x35b46ba85f9068a 0x38845c58798829b 0x2b02036c06d029a))) (q (q (w 0xe346f1414d9062 0x54e11d8a2c829f 0x7540d086ab00e5 0xa746324345806e) (w 0xe3614e858e868f 0x56c050823511cd 0x7c1a2814f00a2 0x1ca11ac1a100da)) (q (w 0x131c23a850108a2 0x56c0278afc882f 0x68403687990156 0x8d400f8345029e) (w 0x1444c68798846b 0x53c0d0806d02b6 0x105a228c01f068a 0x32d454b88071256)))) (q (q (q (w 0x1443cc8c7f08a2 0x7ec0af815b0832 0x7c1a2814f105a 0xbc0d0814d00da) (w 0x144037406d846a 0x1b40558799029b 0x8d401781a1068a 0x8d61188c8280db)) (q (w 0xd161c083830f31 0x240a19dc33b0771 0xb6431943838332 0xe2c531862285b3) (w 0x106629e827c882f 0x9ea228c20d1605 0x2a6c57e448d8b0e 0xa5c1f08587829e))) (q (q (w 0x9f22fcc01f0ba6 0x69432f46058a76 0x17e62fc84188cbf 0xa5c2e98b230b0d) (w 0x9ea2c3ca2d0476 0x17e400f858702a6 0xa042a188928b0f 0x24ac2fcc58f0b12)) (q (w 0x7ec3cc85c71072 0x15bc31185ab100e 0x1aae00f87990716 0x30ca29bc56f0a6d) (w 0x265c35047538636 0x239c2b28bca910b 0xa9c1a2840507c2 0x223600f85910b12))))))))) (q (q (q (q (q (q (q (q (w 0x11d42848d771059 0x223c30885f3098e 0xeb434f86a11266 0x7ec41c8ccf1256) (w 0x175c449c8071076 0x20cc41a88db111a 0x15a414085830b02 0x161c3df85890b22)) (q (w 0x333c6bd8622911b 0x228e0fd85f90b56 0x1efc475c56f0d6d 0x20b42ae85609207) (w 0x1ccc266830300da 0x20ac500861104d6 0x1a9434489331126 0x1c3c38388350802))) (q (q (w 0x20ec66785f10b02 0x24ac45185691206 0x1f640fd801f100e 0x153c2a185870f7e) (w 0x1b6446854b1072 0x160441a856516cd 0xee42c785870f7e 0x7c446854f068a)) (q (w 0x239c16188b88abb 0x1efc2028d5d07c2 0x153c1508799068a 0x2234036855d0556) (w 0x1efc35b801f0b0e 0x161c3df8d150b0e 0x26342b787a880db 0xee21a2c82f186e)))) (q (q (q (w 0x356c1c382a71886 0xee41108c4b106a 0x7c1c38799054e 0x15e4150858e8abb) (w 0x235c07584be8b0f 0x286c024856f0486 0x17042fd8cf715ca 0xe1c2c3855d058a)) (q (w 0x157600f806d0762 0xb1474584bf11ad 0x360225fc0eb03aa 0x1e642e9827b0472) (w 0x188c075856f097e 0xf4a075c8310c4a 0x20c42bb84bf8aaa 0x163c2e085d30b7e))) (q (q (w 0x3ac2e087990ba6 0x1b42ea801f00da 0x27742ee8a2c81d7 0xe2c2e982c700da) (w 0x22141d44555803e 0x186c41c892b0b16 0x174c2aa85ab0b7a 0x7c07583710716)) (q (w 0x1574403806d03f6 0x15560fd85f881d7 0x16f441c892b1206 0x1574403806d0b56) (w 0x23ac31145bd81d6 0x177459f461b8f7e 0x187e2f588310c3e 0x1efc30f89dd0d6d))))) (q (q (q (q (w 0x16544d4806d0c36 0x3ac3cc85bd00da 0x33dc3d483668b7b 0x754162838b0d56) (w 0x157400f806d0b7a 0x24ac2aa40eb81d6 0x2e0c62a85ab1072 0x1b4075838f0af2)) (q (w 0x3ae2ae8807003e 0x16542aac5831315 0x3654036455d80da 0x186e0a7801e8b7b) (w 0x8ec30d8297174d 0x157405285bd106a 0x177457845bd803e 0x294464827b0476))) (q (q (w 0x7c075806d0aba 0x20cc1148ca501d7 0x1b42ea80eb0a9e 0xd9c11d8a7681d7) (w 0x157405285d3058a 0x1b42ca85bd01d6 0x177403640eb803e 0x7c1c485d28453)) (q (w 0x153c0a983668a9f 0x1b42e982c50452 0x15743df401f803e 0x3ac2c8401f803e) (w 0xce44a3401f803e 0x33d42f68bfa80db 0x1b3434480c51826 0x109c36486f9123a)))) (q (q (q (w 0x11dc23d86b281d7 0x8a62eb87e882a7 0x22b43e8802717c9 0xeec10d8df28a9f) (w 0x15fc3f2455d877a 0x174e51785088b7b 0x37c06d82c90f15 0x17744dd461b8bbe)) (q (w 0x270a30fc2390592 0x175446b8ca70c3a 0x153c5b746ab8bba 0x1ade56c81750c3e) (w 0xeba399c15502e1 0x1b0413e86a50502 0x270c3ed86f30a82 0x175c64387cf0e66))) (q (q (w 0x24c35587e70d6e 0x1e2c5f283710faa 0x64400f854f195a 0x186c30f8cab02ee) (w 0x2b640ba8171015e 0x15060148174875f 0x278c3e38dbb0fd5 0x6343ee87d50e96)) (q (w 0x64c0a48191028e 0x5cc0bb85410fb6 0x1f4c13e82810052 0xac2a0812d115a) (w 0x1f941f08b5a8c37 0x2edc5dc461b8c36 0x1aac0268b948d57 0x1aaa1d7c61b075e)))))) (q (q (q (q (q (w 0x14e460546b78c36 0x1b4c11287eb11b6 0x291400f84691246 0x1f6c3c580af01b6) (w 0x49c0ba817102ee 0x186c11e878b0fba 0x1cce1d786b70802 0x1e2c39981931161)) (q (w 0x186c1d786b7047a 0x9341708994875f 0x1ec07a820b002e 0x24ea105c0f7075a) (w 0x1e1a170c41d083e 0x82c1d4461b87e2 0x1ade21386fe8417 0x1af237fc61b0a1d))) (q (q (w 0x1dd235ec60d084e 0x1cce30684691b72 0x1e6640083170fd9 0x202a30dc61b0a19) (w 0x8fc5a147a99bfe 0x17745d4406980d2 0x1874262423f90a2 0x17542d285a306d2)) (q (w 0x25b45d2858a8b47 0x96c4288ba90c3b 0x29212ac25504c2 0x214430e858113f2) (w 0xee474783bc8c3b 0x74c0eb83771016 0x166a3dfc5e50bae 0x1a4437c871508b6)))) (q (q (q (w 0xad43df83570d2a 0x16b44b682630fea 0x95c2e788cf10ae 0x1f7430e822704b2) (w 0x75c2eb85e510aa 0x954428823f10a6 0x25b211fc8511752 0xd5a11fc23f0526)) (q (w 0x956349893308da 0x2f22131c27b12d9 0x245c67a445b852e 0x2e42e7c46908db) (w 0x158c2fd461d8906 0x16842d3851915ca 0x2b7404d45638bba 0x17ee2b88e368b4f))) (q (q (w 0x21ea34ac5e3106d 0x1f6618b87bf8bae 0x143a415c0c50d29 0x274c506461b8c36) (w 0xa9c60f482d9396 0xbc460f48318542 0x20e61de83bb0436 0x20ee17b821f11b5)) (q (w 0x644545898d0ab9 0x2216095839106d6 0x159a446c19f1a65 0x237452b489393ce) (w 0x4341fc8a249147 0xa040b543f98212 0x233e1c8895c9173 0x1d9a018c03100dd))))) (q (q (q (q (w 0x167423348e78526 0x213c0be875a8b3b 0x5ec3d448eb8efa 0x39543ab87770f53) (w 0xeac4798c3c9207 0x22de45b880691e7 0x213248bcc750eed 0x316c66b492b826a)) (q (w 0x265e11d856692bb 0x1d6a4ddc197077d 0x133467749e3835a 0x39cc67d49f9884e) (w 0x26346814a0182ee 0xa641df4a25842a 0x29de05c8468948b 0x3a8c1dc4a9788fe))) (q (q (w 0x9ec66b8ad98462 0x2c0e2028cc295fb 0x33ba31dc6ff0c75 0x149c30d4b3f884e) (w 0x14341f889049687 0x30f25adc5270a1e 0xa5c6c84b958b2e 0x2e9e0eb8c3a974b)) (q (w 0xc2a1c7c38f183d 0x7c606a81f1066e 0x390a5e4ccd902e9 0x108468845298a52) (w 0xa9419f83b69827 0x1ea607787a8986f 0x2e7261bc1ad186d 0x49c38944e789ce)))) (q (q (q (w 0x7ce15481f28e27 0x228a5cec4f51461 0x176c5ee48a3870a 0x29862938a6097bb) (w 0x2c6a61cc5271455 0x20ec6d24b1b927e 0x6e60dc86609877 0xd12228c51f08a1)) (q (w 0xc6c30e434583ae 0x2161e180848c3b 0x1cca330c13d150d 0x34034473388be) (w 0x29ee0d08a7a80d3 0x194a295c52b1d59 0x17ac0464653874a 0xa461488e50811b))) (q (q (w 0x2a1e19f83390015 0x119a2d1c5a30b51 0x158c04b49db93b6 0x25e1c383691436) (w 0x1daa2b1c47d1865 0x2cdc3bb49e193c2 0x740414b378ede 0x16ac50d4c43807e)) (q (w 0x2e2c0d1855c98ab 0x331612c858e9907 0x333e1c3893f1c15 0xa161428aa90cc5) (w 0x1d9a66cce590fe9 0x266c3f54d118426 0x34ce42b887f0ec6 0x356e3a683251001))))))) (q (q (q (q (q (q (w 0x28ea6aec1a31251 0x12246194d5f870a 0x35ae1c886649ad3 0x20a6bac0b51231) (w 0x3a5c40b42d785ae 0x35ee4f087829aef 0x2d723ccc7990fa5 0x225c7414d81862e)) (q (w 0xae62e082b89b23 0x239a6cacc010ec5 0x63c58348e7852e 0x36965c58cfa9b33) (w 0x202250ac3771429 0xfcc5154de38802 0x236c2b783ff0b4e 0x159413c4ded901e))) (q (q (w 0xfcc2ab8a2b043e 0x1a9c374421f8a2a 0x4fc09d879284f3 0x4b427284c48277) (w 0x1e4c1f08e6e827f 0x130a09fc13f0866 0x4b42a044c38052 0xf4c1eb8e6e89cb)) (q (w 0x4ec200813f1492 0x1e4a09dc80f09ca 0x100c09d89df0986 0xa402587928277) (w 0x4fe0b981711162 0x21f2261c5270cbd 0xd6c1ae8377056a 0x1f8c062877c89cb)))) (q (q (q (w 0x77c0f28ea68d4f 0x1ba614b8ca883cb 0x185c554824f0c61 0x93e1d583a90412) (w 0xd5c02182490371 0xc0dc4a2b86b2 0xb7c29186011182 0x1d1419287828007)) (q (w 0x135e20784d685bf 0x3a82460cacf1965 0x2e7c13e4a498f92 0x2e7e21387ac959f) (w 0x2b826ffc5e3003d 0x176400f477b8ef6 0x383e19c83b69c17 0x204c3f289d110ed))) (q (q (w 0x38de18b85f893a3 0xbbe08882ef0215 0x3002573cae702d1 0x2ad45024e438906) (w 0x1a1432b869319ea 0xe6c51d4ab58cb2 0xc544044e51865a 0x371c3ed4e598eaa)) (q (w 0x398e65280a49b8f 0x369a739c29702d5 0x120c3a24e8389ea 0x6c446f4e8f8f06) (w 0x89c5e980a49d2b 0x351e1788d4697a7 0x3a5e42a818b0e81 0xda41b582c50ab9))))) (q (q (q (q (w 0x12742518a8c8abb 0x1a042b68466893b 0xf3c2fd44a39246 0x17ee38183d28adb) (w 0x1dda0f0c4f703c1 0x106a546c7dd14fe 0x9cc1814ea187d6 0x2b16562835a9d5b)) (q (w 0x5d2518cae11461 0x3244724eaf8096 0x29c40b88baf1176 0xbdc41d82ac91cb) (w 0x5bc0938792975f 0x1cbc32f8a0e9d63 0x1ce432f4a0f901e 0x283c0bd817f0e46))) (q (q (w 0x109c0758c788e73 0x3ace2d68bfa941f 0x127a75ac0cf02d9 0x160c70e4eb783ea) (w 0x1e4c1f0802b1022 0x2c1c4814eb9865a 0x12ea75dc32d02ee 0x3afe2138ebd823e)) (q (w 0x2926bcc32d1af1 0xcb43c98d7917d2 0x47c21c876e9af3 0x2882760c32d022a) (w 0x17946f64a2194d2 0x23dc36982251032 0x1d3c405847f1442 0x6340a381930292)))) (q (q (q (w 0x374583817502ee 0x3b040fa827f0aca 0x1e4c3f684011012 0xcbc6f94a21865a) (w 0xabc06a81f10616 0x18fc585835d0e9e 0x89c196880f0cba 0x109c2f0881483e3)) (q (w 0x1dbc0f886cd0976 0x10044048ec11442 0x9fc13e87ed0e5e 0x35e4196879303ea) (w 0x179419687ba83e3 0x1eea0f8c1f10f77 0x3ae40f887931a7a 0x39ba0f8c32d100e))) (q (q (w 0x7c60f8832d0bca 0x1eee3ae857f0eb5 0x201e42081371319 0x7d415f80290615) (w 0x203c14b8cc6901f 0x7d413e827f0462 0x217a403c1f5100e 0x34f42f2885b0afe)) (q (w 0x37f40524807900e 0x42a403c401100e 0x33ac052480f889a 0x217e23e84629083) (w 0x131c266866910e5 0x21c4427847d13b2 0x10e2334c84310de 0x10e605288a90256)))))) (q (q (q (q (q (w 0xcb40bb8b071179 0x341433488329443 0x10e2334c5e10b06 0xf6438544398bca) (w 0x2c2e21c8d3d0bca 0x2c2c29388a51c4d 0x7d413f83d90bca 0x176c21c8d3d100e)) (q (w 0x1d840bd87828873 0x18344918c00914b 0x324468c8d151a36 0x7c468b88071d76) (w 0x2ada306c0070012 0x2c2e21c83d90352 0x294585860d1a39 0x399c334460d8bc2))) (q (q (w 0x32f41968583109e 0x183405288070872 0x3adc2f2860d0986 0x222a21cc5db0872) (w 0x292a306cb5d1106 0x19a63b1878519ca 0x201e3be8db51085 0xb42585c32f1b95)) (q (w 0xf6425542d18bc2 0x2c1598b6d015a 0x2c1c4958b0b029a 0x5dc510802f0bce) (w 0xace06a85db065a 0xc2a255c453101d 0x1c5f442d185a2 0xace1598eba901f)))) (q (q (q (w 0x7fa510c0071779 0x85e0118217011a 0x2522585c5ab0ac5 0x252636089230d4a) (w 0x1a7423089751361 0x36c36d4b6d93de 0x49c36d4bbd81be 0x23bc5ae4be98252)) (q (w 0x198411c8b2891df 0x61c00946619956 0x2ca606d80df172e 0x1b6a5cbce19109d) (w 0xed466b4d158bb6 0x37c0c88172876b 0x34660c88bf699af 0x158269ec29b0b21))) (q (q (w 0x122444d4d798bc6 0x16b42b18dfe9137 0x372e266889b0ebe 0x32a41da8ad904f5) (w 0x30921dacc5b1b3a 0xefc51c8b0f0442 0x16441da8ad998b6 0x1d5c4da8854876b)) (q (w 0x331413d49b58fba 0xa6c4cf822c998b 0x244c182499f845a 0x77c0bb80af0756) (w 0x367613f817102ea 0x15fc3f4895b10e1 0x1e0c14088771b3a 0x89c4cf881704f6))))) (q (q (q (q (w 0xd4c1aa8115045a 0x16c4d9422d9002 0x2c4433e435382d2 0x6a44604355898e) (w 0x186e431861a9183 0xcb416781391669 0x2cd62c08874933f 0x267e4cf82e51781)) (q (w 0x354c3674bc19d3a 0xa7c0ab4d9d835a 0x3ea0abc1ad1b3a 0xd046af40fb853e) (w 0x3ec6a9832d183e 0x160c2eb886e81f7 0x69c07d429f8f9a 0xb0c0458bc102ae))) (q (q (w 0xaac39f40fb8122 0x267c3c083b900ba 0xb3c1728b410f9a 0x1b4207dc32d01f6) (w 0x29e4726415787c2 0x6b46a986cf0776 0x69e3e6805d0e7e 0x65c485813d064d)) (q (w 0x38aa0d3c1a70f02 0x6446984327870a 0xd063e683270e7e 0x155464980b91525) (w 0x214c3af832d0fce 0x2bca485c7cd034e 0x133443e83851072 0x211c429890b098e)))) (q (q (q (w 0x186a41cc341161e 0x2aec70a43418682 0xc9c1a088531072 0x2ae20d3c1a701f6) (w 0x3ec0d38341826e 0x1f34446861a81f7 0x69c0d9863a834f 0xc6c6e541a790c6)) (q (w 0x21f451c81ad0ebe 0x15bc2b98c1f10f6 0x163c6e78a550a86 0x21d443782ab165e) (w 0xcb43f385810b06 0x69c42987cd0042 0x14dc73f463b908e 0x18ec6c748398762))) (q (q (w 0x21ba31dc7cd0f02 0x16042c188751072 0x2a5a07dc0fb0f9a 0x13346b186d31246) (w 0x2e2c41883be9073 0x17d42a18df09063 0x65c418830d0d9e 0x1b5c44788390ebe)) (q (w 0x175c43d847d1ac6 0x21f4266858310de 0xcb43f387cd01f6 0x840d38853108e) (w 0x178c43740fb8c76 0x1f3407d88370b06 0x237c26d850c81f7 0x2cd420080fa834f)))))))) (q (q (q (q (q (q (q (w 0x2cd43e640fb8f9a 0x262c23e887a8c77 0x1f342008b349063 0x324c24489a89073) (w 0x242e27e875f111b 0x3dc07c8079013d 0x191c22883ef0b6a 0xa14192889b0be6)) (q (w 0x295443e887b1552 0x1eac140828305ee 0x14b442387cd10c2 0x24cc36e86510d4a) (w 0x140436b888f0daa 0xa1607d88150312 0xeb436ac3250f7d 0x140436e86a5050a))) (q (q (w 0xa1607d88150312 0x133443e8b111875 0x211c4318285098e 0x1f3468d87cd166a) (w 0x20e43af84fd111a 0x3ec36a8814850b 0x1b563e6858310de 0x17d42238af71279)) (q (w 0x14042eb887b0be6 0x1a84351888f11da 0x107c48586d512de 0x6244308825083a) (w 0x1cfc07d88150ebe 0x1f342c1886f050a 0xc9424484ac9073 0x20e4256c7bf0312)))) (q (q (q (w 0x1d7c3e6858310de 0xa1439f80fb102a 0x1acc324809e9073 0x3dc07c844900f2) (w 0x107420f890b0a02 0xb40e48861104a 0x1a8c47686a10c9a 0xc840c4873f12de)) (q (w 0x1f343af82851072 0x21bc25680fb102a 0x1f34142873f0b06 0xb63af80fb102a) (w 0x1d7c3e684830aa9 0x1bb473c893c80f3 0x1eac2638617140e 0x20543e6886310c2))) (q (q (w 0x29dc3f340f981f6 0x3e452088370bca 0x248c431858310de 0x15a434f89330d3a) (w 0x804569856f10fa 0x25bc350888f0bea 0x3ec40a875f030a 0x214c43d80790f9a)) (q (w 0x15cc2c882ad005a 0x1e42fa8ad30a86 0x1a84447829f10f6 0x1cfc0c287cd12de) (w 0x1b5407d88150ebe 0x6a442940798ebe 0x214c30d8079005a 0xb4c287402d805a))))) (q (q (q (q (w 0x1f340168b3480f3 0x143c46f8786805b 0x3e40cc8d3081f3 0xb43e68ac10e7e) (w 0xffc25241c990c6 0x160443a81c90a12 0x72601687cd10c6 0x1f32142c1590225)) (q (w 0x100442342ad84da 0x107e010822505a7 0x11260e4885308fa 0xc5c256c5e50fcd) (w 0x112436e86a5075a 0x20dc07d88150042 0x1ac08645558bc6 0x307c18680a3021e))) (q (q (w 0x2cc42b782a315a6 0x155443e82f71076 0x11f407d88150042 0x178c41b885310f6) (w 0x72420283e10da2 0xc5c6e1406b805a 0x21ec03580cb0fce 0x178c41b82ad053e)) (q (w 0x21bc20283e10da2 0x1f342c0858310ea 0x72407d881510a6 0x110c670406b805a) (w 0x1ac6c740a3975e 0x2f3435a406b8f9a 0xb465e81951b0e 0x29ca14fc06b0f02)))) (q (q (q (w 0x20541bb87ff031a 0x1ac3c0802d01f6 0x21ec2248694805b 0x23b42c1886f0bae) (w 0xb41d58b350d46 0x1f3407d88150042 0x1f3414f873f050e 0x1f9a016c0fb102a)) (q (w 0x262c2a1887b1bbe 0x21bc46d85d70bca 0x1a842c1888f166a 0x214c3e682ad0756) (w 0x72407d88150042 0x1b42035c02d10fa 0x28a0e4cd2914ce 0x18ec46d8c770bee))) (q (q (w 0x21f40358371053e 0x211a016c0fb005a 0x2ec420087ff1116 0xb406288cd022a) (w 0x63445d81c880d7 0x211c548822481f7 0x27d40aa8a4e8393 0xf6427440918122)) (q (w 0x218c04889c30da2 0x2444ef8e4a8123 0x21f45f288ce8123 0x283404881c907c2) (w 0x2bc010802d0a9e 0x324c09581710256 0x13f406f8091906e 0x36c04841c9979a)))))) (q (q (q (q (q (w 0x72436884fd179a 0x1c43186608123 0x246048802d027a 0x343e883071689) (w 0x726025802d0472 0x28344ad85e301d9 0x34003829f805a 0x2440e4802d0472)) (q (w 0xab61d588148123 0xc1e3688be51325 0x11260168a0d18b2 0xb41188389183d) (w 0xed614d83b48a9f 0x28345d2854f1955 0x1b44047802d0892 0x1f42224c0290122))) (q (q (w 0x31743688be5011e 0xb404884490a9f 0x7242a7802c8123 0x8e4006829f0393) (w 0x301a224c13d005a 0x256c0b885e30332 0x2444298a0d053e 0xb411c800d0392)) (q (w 0xa7e18380918892 0xc1e4128c4302d1 0x307c67b853912f5 0xa7c1188a0d174a) (w 0x2443688be5011e 0x24601481c9005a 0x307a0e4c31b0605 0xa4c60f429f974a)))) (q (q (q (w 0x2052224c02d174a 0xa6c156454f8536 0x120c53b42ad8502 0x18fc0018a2a8aab) (w 0x140448486dd0512 0x6840d2873f10a6 0xc8c18b85ed0ebe 0xb41328861064a)) (q (w 0x30415d400382ee 0xd4c46a81171366 0x1e04128824b0cee 0x63457f893b0e7e) (w 0x1d7c1f3840d0342 0x1eac54785010a06 0x1a4432a8861104a 0x2d7435188ed0d3a))) (q (q (w 0x3484169424b82ee 0x1ffc08f82d28bef 0xaec33c866e85a7 0x5a4020822f0102) (w 0xb4c1ad835904a2 0x64c3af87810bee 0x1a441258853034a 0xc5ae869d0caa)) (q (w 0xb413285b50b6e 0x156443e81770ffe 0x8bc0408c1c8007 0x92e1ad835904a2) (w 0x16d643d85db0fcd 0x21f430a86170006 0x185611d8a628007 0x2b0a1c7c38b071d))))) (q (q (q (q (w 0x6ac429899b0912 0x1b3c1de887b0ebe 0xcb44a387e71d46 0xd6c1b88377102a) (w 0x1954349888f0da6 0xb443186570cb2 0x19260d8850c8c77 0x2652330c1ab0c35)) (q (w 0xa2400d80590162 0x1d7c39f816915f6 0x64c0d281a90f02 0x6e43088250f56) (w 0x186a33cc7d90fcd 0x1a741d482090036 0xd6c34b86910c7a 0x198440a89bf06ee))) (q (q (w 0x198641581688037 0xd2a359c29b0059 0x34246ae825918da 0x1e0235ac32d03ae) (w 0x307c3308a390322 0x9ec0f786b50c76 0xcb43f3802d04fa 0x8cc50646b58d66)) (q (w 0x1d7a119c02d04f6 0x320c18687811aea 0xb443189471672 0x1d7a367c32d0fce) (w 0x6440d187811702 0xe4c60f8215077e 0x9f413d81df0d9e 0x1f9c01682330c76)))) (q (q (q (w 0x8ce35a86b3065a 0xb450681f70cf1 0x9f453488470802 0x1a44365869d0752) (w 0xddc140835b0d2e 0x214c1198815137e 0x283200dc02d0036 0x8ce2c8827d0a76)) (q (w 0xb229dc02d05ee 0xab401642338466 0x9ec5e3858e855b 0x1a4434e82ad0c77) (w 0x19e6016834f06b6 0x1f9a35ac0b9106d 0x171c2f2887b1c6e 0x2c443148a0d0b56))) (q (q (w 0x1b3c5968b188d9f 0x307c14d881510c6 0x1b3e01682970526 0x3ec4298a970ebd) (w 0x248c3308781173a 0x1f641d6869d0caa 0x17942f187e7106e 0x2054367856f141a)) (q (w 0xdc429d82810536 0x6c43e802d0cf2 0x14ee58c86288037 0xc0233cc32510f5) (w 0xcdc22a4307860e 0x115606284ac866f 0x370236acd3b183d 0x11f43df47cd862e))))))) (q (q (q (q (q (w 0x1f6614d89ba8f7f 0x20c2415c37710f9 0x1ffa418c52d0bae 0x8401684bd16ba) (w 0x385a437c3171073 0xc8c2da48758346 0x7dc04645b58626 0x2b3c2c8488d83ea)) (q (w 0x205435a8be09137 0xa6c0ef87e70bc6 0xb4506827f12b6 0x29a235ac2810042) (w 0x233e5b086c58d8a 0x21f4416853f13a5 0x211c2a78021119e 0x1ad4140802d0802))) (q (q (w 0x6c11380fb0ebe 0xe74367453f8042 0xa4c60f80210ade 0x2ec22a7c02d052e) (w 0xa4c60f83890256 0x55a367c02d052e 0x1b3c50681750272 0x301a367c091128a)) (q (w 0x5d42f180fb0bca 0x1b3c3ff853f022a 0x5d401486d1141a 0x1b3c3ff853f022a) (w 0x26dc35a875e919f 0x5d4467800d0192 0x1b3c3ff853f022a 0x233e2a7887c8d6b)))) (q (q (q (w 0x211c0c888150f8e 0xa04010840102e2 0x1b3c3ff853f022a 0x36c41b8c930d6a) (w 0x4540ba84fd0192 0x237e36787ff0a7e 0x77c51a80290da1 0x1f9c0c8881517c2)) (q (w 0x2bc07d875f1606 0x1ad446f817502e2 0x1b3c3ff853f022a 0x14fe010802d0502) (w 0x23b407b80670a09 0xc0c64986870c9e 0x36c5f08315106e 0x319458186d10fce))) (q (q (w 0x1d7c27e8021015e 0x9ec11e827d03be 0x6a033c02d0a7e 0x1ffc1138021022a) (w 0x8f6016827b0476 0x64439f80671029 0x8f40ba8171169e 0x7dc44d40678a7e)) (q (w 0xb413e8067141a 0xb2033c0fb0a7e 0xbe433040fb8832 0x6a0fbc0210802) (w 0x1ffc2008847023e 0xb413d89d7044e 0x8cc03387810042 0x1b4211ec54f0467))))) (q (q (q (q (w 0x2a6c09788ad0056 0x21f45b087ff1762 0x841568371047a 0xb414d88150502) (w 0x85c19442f98466 0x10a4456852d021e 0x1ffc2c280ab0d1a 0xddc50386630c62)) (q (w 0x218441287ab06fe 0x19c3c0802d04ca 0x2bc18682d50ab2 0x8c36843298ebe) (w 0x2ac54d8bcb021e 0x8ec456802d0712 0x17b42dc4419805a 0x184c17e8081088a))) (q (q (w 0x1ffc12583590c2e 0x20943d583290832 0xa6c40a855904ca 0x16c1498297183e) (w 0x1a44186847500b2 0x1d7c057869f1266 0x1a7432a816901e2 0xb414e873f05f2)) (q (w 0x19c3c080210466 0x20542da8233119e 0x92e119802d0536 0x14b41ac882d1055) (w 0x19cc31785850102 0x6c113822f0cde 0xb413288250f56 0x8432a81690d22)))) (q (q (w 0x43a117c0670f02 0xbec5dc80230156 0x19ec2c282bb0a5a 0xd6404080050c6e) (w 0x8bc113837504fe 0x1eac20c87ff0036 0xb542ac8265104a 0x16c1498297183e)) (q (w 0x11d414e873f00b2 0x19540b480af0d22 0x205412583ad0d3a 0x8cc140802d0536) (w 0x1603387810042 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,517271073310618701437485221676054429007926),(2,599234010195117345061965864986),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,8928737574471355072538),(15,14362787926),(16,16241279009),(22,16241770610),(24,905311495763624071),(47,14942159963120948469778),(49,19948973277228446670471174),(50,93997561539740223081283601),(51,133051578204257),(52,73148682898672905106964619),(53,5801368380654720256891333816614943),(54,869298094323654809),(60,15100936352),(61,708186330525489717430808944659),(63,126456052441258),(65,282270278373146871828672757766),(66,2028471242300489109506482273075206),(67,14564114486),(68,990895282853142668),(70,1035928528602734689),(72,133053457555570),(74,1008889889078911009),(75,9335151513209727836338),(76,1139543761330290875),(77,16980582616),(78,15385102504420222361626),(81,76473708765686170564018320),(82,1425454),(83,869294244556333200),(115,128658297323616),(117,859166961513258265664530341919),(124,1026944424930967705),(125,133056410550386),(126,1089959080821145630),(144,122407096840672632358789126),(145,8486150848332190588975),(146,222849156487367540645478612998),(154,1031429878388105249),(157,120409409445952),(159,105563854987328),(166,95118494408840),(167,963874236656844886),(169,123314123386405015691821122),(171,1089998113215692914),(174,127007083323537),(181,1139539913844588713),(211,1026944424796749977),(220,262473513392659557448776220682),(221,203417369329699),(222,1558308699096408090),(223,91819019944070),(224,94018043199622),(225,71031291808897980798419078),(226,124804368777350),(227,11843327642267988451354),(228,11437526291493953937430),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(238,194620672491619),(240,139104530112700),(242,93465401024551),(244,10847144907794660253702),(245,69521130663051179376935046),(246,96768365748270),(248,963870935370252352),(249,1040432130579177617),(251,708174851154334311140903280671),(253,14362001441),(254,15436832942),(255,1035927981128999046),(261,239478555724302879372056982676053456799775627191435274),(263,2129900615736198756450881027457048),(265,139102986346675),(267,1035919732711039073),(271,9150643534580911210671),(274,12987070831177367224352),(276,127005807804470),(278,74962034730069009176444955),(281,133052719054945),(282,106115422871725),(286,1139543762403213409),(287,128657894252640),(288,1139547606466412574),(289,1053937981860438154),(290,1053944578930204810),(293,73148682569863398366322714),(295,64475265903537215234865257122017591328),(296,1414190210337841178),(298,126035128903319903525101618),(305,1053965469919559776),(316,2957667),(322,66801121355898407064019080),(326,247603725700719154157431570448),(328,96218878574737),(335,8929264562157137526898),(342,11807006175598366654496),(345,123157584338977),(348,139104530170037),(350,11289920815357093109778),(352,6936818045462168944774),(355,139103053521072),(356,8929066404873044705419),(357,837769598330101906),(358,52178486817342868605389232924977979442),(359,1089971177462849682),(360,56221839838157080735432850),(361,8929282579850087096347),(363,282270278373169389826809610246),(364,2312442301262406305528384630046738),(367,9150296712868308394014),(368,117269494288329120636485649),(375,7969808679346279465096),(377,2398324453952576544793),(379,16980467888),(380,1441284937437036641),(387,3457004829011463351346731426534664964430618646),(399,824256599484973113),(403,12953542801),(406,1581239),(409,9298167937122211668057),(410,188030850195478),(411,8929057398223344443506),(413,1121502422705283248),(416,120409476784306),(418,1139513522478555310),(419,96217402056839),(420,1116998273120780440),(422,1116994424628682904),(425,7890565457472423925014783756255249),(426,74962071767705884943982685),(434,846779545692618803),(438,139103322202328),(449,1139536065151099033),(454,15839125649),(455,9335142476323256336498),(460,139101174431917),(464,11806461178467179749408),(471,100067303481398),(472,16980582593),(474,12953542831),(480,869298094524858513),(484,14794739153262386675778),(488,1139531116543705242),(508,564567458592767445992035500180),(509,128658296782878),(523,1139540460647653546),(525,16617236399593237087901235419493253126),(527,106394401408633682357133400),(532,117570471175457090184601610),(533,11745443889),(538,990912328974688403),(540,117660295028871),(544,309521584070535900715876286496),(545,16980091053),(548,1089998115497713778),(552,31738066224962816346259490),(554,8929264525867347075095),(555,227055325896730),(557,127005338452137),(558,2398346975798534291481),(566,12654984380961251581974),(569,100065759912082),(582,130307765690538),(583,9335088454570755170519),(590,1121525515134181593),(591,11745411217),(592,12953444518),(593,1022573837773095336522956595222),(594,1026944424662892697),(597,7859263322892843270280),(598,133056410042422),(600,15100797082),(606,96722736381154319414001696),(607,1026937276964667561),(608,15705284763),(609,1843353),(619,269901155251897012058617086018),(620,307039356319764441765379637314),(621,1026944424931451080),(622,13872496542762007986201),(625,1139547608345583761),(626,777502515926371432365142917146),(627,1139547061408719053),(628,125359158419656),(630,1139544312227045589),(637,1135030266232520905),(645,139103322177695),(650,16644907175),(652,15705358563),(653,1859799),(658,124806650757288),(659,229),(660,130304208887976),(661,1139545411403129048),(667,139103993389283),(669,9335151509363786055868),(670,15503589543),(672,10671571079),(676,1621353597059530792),(681,1860055372091056154),(682,1540297598853111833),(683,1117020816129196200),(685,1425511),(686,73450656126184428645122202),(687,1418684466263973919),(688,963870386419859479),(689,36574286124867380379582496),(694,136904970109133),(698,139103993299117),(701,128658296930470),(702,1135037413930541228),(707,16980123821),(713,129757942751377),(718,35063091916325800731099158),(721,73450582456313818746601626),(723,1139547610694844620),(733,2515308503280075497729613917339700),(734,128655075106870),(742,1135043461982863572),(743,34759864332723168586686486),(744,1117027414004367540),(745,1026944424864309452),(763,5801368380651989891052851568042009),(764,8707408202121857138720),(765,1121521665769570480),(768,52174511276858908223245567086349860904),(769,128653464035358),(770,128108608225455),(771,120411087610010),(774,309512515282083774287235506198),(778,1103511113872875695),(780,12618117929806504124441),(781,133056007766130),(782,4464630027627574779929),(783,6899902034917157167243),(784,11585343440663337033754),(789,14351864145614343323654),(790,12953542815),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,12483690671),(798,3514655),(799,3547451),(800,4612172457770786373692),(801,837768498281513018),(804,123709823656089),(806,3449113),(807,3514649),(808,3547417),(809,284361177655804617240852458975203837999482091549876258),(810,3383583),(813,1544770410074472480),(814,3547423),(815,15302664345),(818,1094478076094832774),(819,3187043),(820,5801393134317497642352485331558432),(821,3186983),(822,7969817698090876084360),(824,117658415734870),(826,12618009843415447429145),(827,3186995),(828,9150674994346286587929),(830,9298276025712023183453),(831,139104597270716),(832,3383607),(834,3449143),(836,3547447),(837,554655474912267365300886044768),(839,3350841),(840,3383611),(841,3416379),(842,133056410042454),(844,14020088512500852293692),(845,80273610948675),(850,3547457),(851,8486322015906839584791),(852,16980385825),(853,100067303571590),(854,19647258443769736931442730),(855,14942313105852063088706),(856,711649014735487006),(857,133053860421746),(859,86744892187379471762055193),(860,120960977199251),(862,517964540790112343),(863,235851150450710),(865,1035908187906162790),(866,1445724206372970522),(867,157786026164250),(869,3514715),(874,73148682898671806669226098),(876,1589839395187032124),(877,1116972981198831736),(879,1053922586415644778),(880,963880283702419595),(883,31738066224959517207355398),(884,16711540905),(887,1139537714620408029),(888,436896994691334169),(889,12618090910408166268950),(890,1860050425496748082),(891,3416435),(892,3449203),(895,125359426871456),(896,1012672734756945604285275889698),(897,16711753904),(900,1860049874130239575),(901,1135043461244567752),(904,136905641263321),(905,100615985455249),(907,15101296673),(908,1035908187906162735),(912,170979964411926),(915,1103488024195801248),(916,1139540463600828604),(921,103371201177208933120147543),(924,1013415478938574879),(931,684627416971264024),(937,299616551934913580619228512281),(947,1026919683100868776),(948,8486466128349022462086),(957,1013431425616298014),(963,125359158403272),(965,819735405792378934),(967,837749804301860922),(969,864771402066083904),(970,14832738480),(971,15101296729),(972,9150449853955188408377),(974,981864992377716826),(976,1008886590141939808),(978,2454431560583041301546289728946210),(980,1008911871862104089),(982,4464634531228745654297),(984,1950089428668399638),(986,842273747645841542),(988,57128644878783260614418486),(989,128658296733720),(991,8929264525868018638935),(992,905324690440110228),(993,414381199336292374),(994,16980467913),(995,309514329630174497402702397472),(996,136904298946777),(997,819742553758810166),(998,299610809168213914324107051039),(999,1116998272919207993),(1000,1058448728716075162),(1004,869295894897615001),(1016,8265105217604838694970),(1020,37783396492986990254022712),(1027,4665493998454194643506903682244640),(1031,1053944579668435079),(1047,139104060121269),(1048,1089998111067873369),(1052,96722994851716648959221816),(1053,16980467881),(1056,100617126207534),(1071,1540297599524462674),(1075,8486466127797655748697),(1077,8412557571359201657000),(1079,792354773825262792125524222007),(1082,106114617516185),(1088,138554170458236),(1089,2629919),(1090,1139536063003844767),(1091,9150621011629736509529),(1092,11437373169657520209951),(1093,10551947470165694996502),(1094,824254950284402785),(1095,3449209),(1096,3088705),(1097,136905037275306),(1098,8264979067335235330075),(1099,1026940026482163865),(1100,284755528881373903497283764246),(1101,12215255215),(1102,8486484160886587252763),(1103,2892063),(1104,3088695),(1105,869297543963680892),(1106,9150296712871999447073),(1107,36574286084320138245832736),(1108,126454441574447),(1109,91819959640199),(1110,129205167055014),(1111,128106058031264),(1112,10738720915),(1113,86441553801713007995387935),(1114,708131022280062442320593084447),(1115,846816881224440323224990384150),(1116,1139539913844531249),(1117,87971601784967),(1118,1008911880251637793),(1119,1094477525801844870),(1120,125359426822289),(1121,11437526296992653131814),(1122,517963990832963610),(1123,11806479192865622130736),(1124,12550791341),(1125,15772016813),(1126,10551929453568162258970),(1128,2629947),(1129,1445688469694595114),(1130,309514328670813196232205615135),(1131,74962403921718345767469234),(1132,8154325639884241059904),(1133,16980467944),(1134,7121285487298574753916),(1136,309521584070576447957808676896),(1137,118208238706841),(1138,788217906391621777),(1139,1026919683100909743),(1140,13688047119174080364604),(1141,8486511167094544711713),(1142,3514721),(1143,13023964301730452537376),(1144,106115221495968),(1145,309520072249192106574746091552),(1146,85221144477754),(1147,3383643),(1148,3579082731499056414752),(1149,2842939),(1150,2580767),(1151,1134987379708313724),(1152,837756952268292154),(1153,1008911880251703329),(1154,1139536065151606984),(1155,1139531664957218976),(1156,29319845722916825407553568),(1158,36574286156372784414244886),(1159,36574286084320138514333728),(1160,1670871199909281824),(1161,2629943),(1162,1445686270402805782),(1163,9298167939323516395550),(1164,16926990787607296603275286),(1165,76473708765680674818171053),(1166,3449175),(1167,157785757728790),(1168,157785824878614),(1169,3383639),(1170,3088727),(1171,2547999),(1172,106114617548960),(1173,1031447472856350753),(1174,129204361732262),(1175,9150593984536427307062),(1176,3579064714900986396694),(1177,3416445),(1178,9150593972441799458873),(1179,2434136759790973803798492227059736),(1180,15101288593),(1181,14315123807345938333762),(1182,1621353595046060072),(1183,16980418748),(1184,720663361889706131),(1185,869297544769192109),(1186,102815008735371),(1187,106115490054319),(1188,849264650346164774728439889952),(1189,1094504467595583658),(1190,127005875363985),(1191,3416411),(1192,409875950441480218),(1193,12765664863547799822362),(1194,11437526291494759424041),(1195,12953428128),(1196,139101174341792),(1197,127005875364010),(1198,7121294495597609738408),(1199,8486484121853924925523),(1200,1053937980115337350),(1201,7121235942205115662496),(1202,12281905238),(1203,14564270256),(1204,106114617491601),(1205,128657893621807),(1206,128657894260832),(1207,11806208971939372072977),(1208,11745411121),(1209,287236849089221411937397956634),(1210,3383667),(1211,3039553),(1212,12416581801),(1213,16913350888),(1214,118208171557017),(1215,1116998273120780461),(1216,37783211994006760236449824),(1217,37783211921949166198521888),(1218,3039543),(1219,87971601760403),(1220,1135037413930401964),(1221,7651246166),(1222,102816753819802),(1223,37783396497499936803749944),(1224,118210453299353),(1227,1062978719843836079),(1228,13872496542212319518776),(1229,13872496542762679066649),(1230,9298275992726473170974),(1232,106115422822553),(1233,8053899350),(1234,16710942806),(1235,9150639008432972570679),(1237,7651115062),(1238,14698422431),(1239,37783211921949166131413024),(1240,13651153631026661179442),(1241,117570471193471488694116358),(1242,614085966046746482738434072614),(1244,1053944579131490442),(1246,1116976274834137143),(1247,37781330205425513064038426),(1248,1445706064028196895),(1250,118208171557011),(1251,10671570967),(1252,129204361732241),(1253,16242229475),(1254,309521584070553912365539541018),(1255,74961665682618988334882871),(1256,792356587177400500631468638240),(1257,139103993348266),(1258,10551929459065653248025),(1259,129205167063215),(1260,34760196396652087829258272),(1261,42041297796418856933272514776873041942),(1262,139104597401820),(1264,7084369466306188484638),(1265,8486371557154893905944),(1266,13651108582383788974135),(1267,2040035),(1268,7084369463005371957271),(1269,1058471271858905303),(1270,1121521666641985696),(1271,309519768837001462063827255318),(1272,1008893187614048303),(1273,139100838338653),(1275,139104060407989),(1276,2535585955985303265378411156332566),(1277,103915594293418),(1278,12685009069),(1279,11745444009),(1280,8265010639266368389153),(1281,1053944579131490459),(1282,11585073225236054728730),(1283,123617277192009961460531234),(1284,3247018800930479292438),(1285,1103514963975757970),(1286,133056612319346),(1287,299616249518986732075724759071),(1288,15839584457),(1289,136902151151776),(1290,37782916774043986778521632),(1291,8264857502583775559738),(1292,1693488158186602552),(1293,1139544860908855483),(1294,1396207697464320022),(1295,1139547061408768205),(1296,1035930730847658123),(1297,1053968766440915078),(1298,68915671633577930871070874),(1299,96768768565387),(1300,120407194779795),(1301,52174349017582079009859655311515041832),(1302,128658297241686),(1303,1026944424662982860),(1304,125359426699423),(1305,1121521666642092236),(1307,309521584070549423609117614102),(1308,106115020226720),(1309,74960522106096258303393944),(1310,106115221528736),(1311,139104060383445),(1312,1058471271858929879),(1313,819750800297426998),(1314,869295894897623185),(1315,11677196305),(1316,1121521666642108616),(1317,10551929440923711389721),(1318,3394610769566388969494),(1319,986391685037965471),(1320,129757942915241),(1321,11275534473),(1322,16711999664),(1323,106115490054297),(1324,1441897),(1325,860209),(1326,1693419986250825777),(1327,113650833504966254321205273),(1328,138554170474717),(1329,134702725243050),(1330,29319698112917294823981078),(1331,10738720907),(1332,1558314197057232922),(1333,29319845736440269009018911),(1334,29319845736440270149648410),(1335,1562812850090295378),(1336,87421443293329),(1337,12550668447),(1338,9298280538114992275660),(1341,9335079443518377304204),(1342,1396214294534086678),(1343,26296202859679909463449626),(1344,16926990841650492131721238),(1345,3247018800379179819034),(1346,96722736381093845670412320),(1347,8412584594056007590023),(1348,869282149592932502),(1349,139101174431903),(1350,4543710409148386094868209466605594),(1351,4464548965583463874585),(1353,3579082729849721454614),(1354,15100797063),(1355,1540284404713578521),(1356,139101174431897),(1357,103366643802251),(1358,123615100291544634567647238),(1359,3514711),(1360,1558296054712459295),(1361,10671570977),(1362,11806479223652350337056),(1363,14020088496554242416693),(1365,544755279439118142566552436874),(1366,100616052662425),(1367,1697892797673570336),(1368,36573843362462369485094944),(1369,133605428519059),(1370,710635919714376543991970873366),(1371,9150598488137263218840),(1372,106115422896282),(1374,15839133801),(1375,8117414153834812571793),(1376,125359426314385),(1378,37783211921946417352228890),(1379,113643639274792352479641625),(1380,6490985149463174725240367836741664),(1381,32040297801453765893636102),(1382,15101296785),(1384,118208238706823),(1385,8707408186728694349856),(1386,3039519),(1387,117269494144196338226946082),(1388,8597052035892883349664),(1389,1139540462862344379),(1390,1139539913643598028),(1391,299616249518986732073845473305),(1392,125359426871496),(1393,123709487833241),(1394,1139544861982597307),(1395,27808651527870649867649046),(1396,8634112174271495766216),(1397,15772025005),(1398,125359426830536),(1399,309521584070576447955929595929),(1400,76171477274750966398550184),(1402,792721505616273543),(1404,69521204585161303841251476),(1406,75264044855605821913292968),(1407,32947139672586426409041964),(1408,63140865388218089759925032312006836290),(1409,1058446529491361943),(1410,227055057428562),(1411,100616052662407),(1412,7626953570371634206016490371997718),(1413,74051171000361621890990112),(1414,10588976082247068418073),(1415,106115422855328),(1416,139103993299125),(1417,9335169527061367455956),(1418,3039579),(1419,12953518225),(1420,139103523545288),(1421,139104060244156),(1422,9335169527061367455961),(1423,139102919286958),(1424,1117015867454570701),(1425,11745443975),(1426,106115489857681),(1427,139101174235281),(1428,64985629549024475609833505),(1429,102816485294234),(1430,1933513),(1431,15570837649),(1433,13909362977973501091862),(1435,37222278495847171376844260680000602142),(1436,106115489988767),(1437,14905428604010761609222),(1438,1139516821147566234),(1439,284754017687187866718277197846),(1440,1089975025887764626),(1441,1843360),(1442,8929066404872709161106),(1443,139103993274569),(1444,15503589545),(1445,10671562902),(1446,138554170466505),(1447,10671571089),(1448,1441253589946597408),(1449,1441209609481551904),(1450,1121521666105114777),(1451,1121502421899804825),(1452,136355146301543),(1453,16980385952),(1454,11806479192865622130720),(1455,819754099772031030),(1456,11806479192865622065184),(1457,1139544860908806325),(1458,1139547609687875765),(1459,8929070911222122463402),(1460,10671538209),(1461,139104060407981),(1462,3579439765654531617179110517549393493321203744),(1463,128658296979510),(1464,869287647553724561),(1465,13651153631026661310546),(1466,79723989368865),(1467,9298140877039728304144),(1468,960671696029296940649682370594),(1469,87971600752663),(1470,810744701695393960),(1471,7932964730244871307328),(1473,139104597016749),(1474,106115422945453),(1475,1139516820744831129),(1476,69521204585168451740827801),(1477,12953493657),(1478,64383048328715367900954771),(1479,1139539913844727977),(1480,16913350857),(1481,12987052816778589241376),(1482,940872213031940002235445379123),(1483,8486511163792654278743),(1484,1855549574715605080),(1485,3039575),(1486,16980385951),(1487,36574286205931623916429337),(1488,16712040665),(1489,1013430876934234265),(1490,15503581353),(1491,9335142475223409205418),(1492,126458870456416),(1493,37783175050993312446734368),(1494,393702715667657787947958591520),(1496,1058449279075868826),(1497,990894734506721427),(1498,981904030141407378),(1499,15503581354),(1500,1035927981598785670),(1501,8671005642625087791238),(1502,9150553421901131235448),(1503,127008626122806),(1505,869298644146520118),(1506,12215189671),(1508,846779544954421395),(1509,103366643761299),(1511,869296444452053046),(1512,127008895623380),(1513,3087360039),(1514,1072108970797933207916078432278),(1515,188022327369750),(1516,11812519982),(1517,128658297012282),(1518,1121499673859096746),(1519,8264825944946160115767),(1520,19647073926779507122053142),(1521,67707778714526292569571424),(1522,98416425255046),(1523,128658297274458),(1524,1116980129165262968),(1525,12953444522),(1526,96217066455174),(1527,11812593803),(1528,87971601760395),(1529,8043645190835213647905),(1530,67707778719034290243453024),(1531,118208238706835),(1532,824246153117777944),(1533,111829918476942290041921591),(1534,11437499272096421175334),(1535,1425515),(1536,15200662100674456322073),(1537,128655074705455),(1538,824246153117778006),(1539,963870386017198219),(1540,128657693294730),(1541,128108541427846),(1542,126458401570950),(1543,16712040649),(1544,100067303571623),(1545,15237960912789815353375),(1546,106114214731921),(1547,129207784300717),(1548,129207784399021),(1549,15101264027),(1551,1089970077414260850),(1552,1026926829993599151),(1553,7896044219949998620695),(1554,8412526042313250930856),(1555,284755528881373903497283764250),(1556,100617059385513),(1557,810742502202261534),(1558,614076596982460081380659560600),(1559,864790096045736000),(1560,102815008759955),(1561,36574286124867380446691360),(1562,102816082665626),(1563,869298093518168209),(1564,136355281420488),(1566,14020088509750865256508),(1567,65289410570967669760229511),(1568,16979976365),(1570,12416573609),(1571,123705729687702),(1572,9150566928848098377817),(1573,139103993397424),(1574,1053944578527281198),(1575,986391685037899935),(1576,118209782210714),(1577,9298248963432396005392),(1578,1139531664957333621),(1579,1139513522210095274),(1580,127005338452103),(1581,1876144),(1583,1121502421899878560),(1584,138553901154351),(1585,127005405601927),(1586,96768768532615),(1587,810745251451093022),(1588,810745250310135838),(1589,1139516821147680944),(1590,136905037242544),(1591,103915661418669),(1592,1139547610761617589),(1593,120960977617083),(1594,9298140884736309698590),(1595,139104597401788),(1596,12765561280206010277919),(1597,139104060145757),(1598,626472924439766858985140256943),(1599,9187397382547881271432),(1600,517964540790104086),(1601,1026926830530420889),(1602,9150422813659485626426),(1603,9150548930945954291766),(1604,1008923974476701785),(1605,1117015863091470423),(1606,136902151200921),(1607,5829855740962542395422),(1608,1117015867252736089),(1609,8929233021562488823895),(1610,129205569708205),(1611,869298643206914078),(1612,1121521666641625233),(1613,1026944423790117017),(1614,869293696008568862),(1615,127004197142558),(1616,34760233285634986286137366),(1617,128104917229737),(1618,15637799081),(1619,8634112174271495225478),(1620,16711549097),(1621,6936818041062713122950),(1622,716156463526002742),(1623,7121262966551994310710),(1624,15101288608),(1625,1026944424528674976),(1626,7969822201690503454856),(1627,6936804533559882047509),(1628,9335156008563756302517),(1629,100616052662419),(1630,87421443252359),(1631,614088687900872197106937569428),(1632,11611144337),(1633,824254949747777674),(1634,11812593837),(1635,1026919682832433320),(1636,6789226075725204021383),(1637,1116991675178483832),(1638,846818694760842776950768074774),(1639,9334921798841533825192),(1640,129205569806511),(1641,106115221545021),(1642,136355079651503),(1643,118210453299335),(1644,8265006138415116664865),(1645,8633923006042299809964),(1646,1139539913106530491),(1647,16980345005),(1648,1139547061408465069),(1649,1026944424931434711),(1650,9298140900131283918875),(1651,1026919682631073959),(1652,8412701688746569187496),(1653,100617126535303),(1654,103367622207080622914215958),(1655,27808651527885493341773846),(1656,1040437628540108969),(1657,1121521666642124960),(1658,11437499272096421175318),(1660,102815948292142),(1661,1008893188151312417),(1662,810742502202212376),(1663,1053941280395296874),(1664,846779546028318867),(1665,1026919682631098536),(1666,15705358383),(1667,15705358510),(1668,106115221545133),(1669,1414224295265525810),(1670,8486322025807343845510),(1671,136904500322497),(1672,9335079442970366541992),(1673,963853886832238615),(1674,824239005419749496),(1675,126454038126616),(1676,118210453299347),(1678,136354877866031),(1679,1008905284121591904),(1681,12953460782),(1682,4543737650481146651058823999266847),(1683,477896845173195353846318374943),(1684,10671562899),(1685,1035926881885814886),(1686,74961665921321318558793817),(1687,837756401773658159),(1689,931007081019835655304376189044),(1690,1116979578671136815),(1691,11437373169657520111647),(1692,869298093987979409),(1693,129205167055017),(1694,15570837679),(1695,11843201538727830872090),(1696,11806208974138932191257),(1697,262474119626695491017844785186),(1698,968367938397724810),(1699,139102986379445),(1700,126458870366255),(1701,11745435783),(1702,87971601784979),(1703,139104462839981),(1704,8486213926217247629345),(1706,123708548309145),(1707,11812552750),(1708,11409891374),(1709,9150422813657874776121),(1710,106114617548953),(1712,106115490054190),(1713,12987052816778924843040),(1714,1116971880478531615),(1715,15101296833),(1716,36574286124867378299011097),(1717,1139544308938301574),(1718,14362820694),(1719,123315045737123898500644930),(1720,846779546430816403),(1721,12550660241),(1723,9150593972440189042721),(1724,1040431580085157911),(1725,9150449851754554531870),(1726,14352026281799475060742),(1727,309519770017737215563647942678),(1728,96718677800160054364004384),(1729,8634116660276319305863),(1730,16711491729),(1731,10671497355),(1732,10671538203),(1733,10670530583),(1734,1441187618644942880),(1736,68916704736807853248110728),(1737,1139536064279019708),(1738,1020138760306157779442742075424),(1739,1139541007517171728),(1740,100615985438855),(1741,123709554942105),(1743,1139541010738053167),(1744,1139541008456212510),(1745,4908922536848503224489126426689708),(1746,8265010639266368323617),(1747,139102986395821),(1748,792356585258722879859044245536),(1749,981863889644150815),(1750,86742604520875811462660118),(1751,86742825904327641916506138),(1752,299610809352780439751368302624),(1753,86869069840414),(1754,37782289463144991374442527),(1755,206716307021912),(1756,8043744286519219970071),(1757,139103993299132),(1758,215421213946507966182341214239),(1759,112710680453256),(1760,240186664156269352916145717279),(1762,981886983952621703),(1763,8043618185727237677083),(1764,1139505274328907806),(1766,9335043392731595620505),(1767,15503532177),(1768,13490266257),(1769,1008909131271159904),(1770,87970662146184),(1771,129205167038609),(1772,11879653422),(1773,126454440779806),(1774,11409694766),(1775,113643491624268673533354039),(1776,851283145185804318),(1777,129205501902912),(1778,74960116241692341310070841),(1779,792726453888426129),(1780,111829881506892948957519927),(1781,9298212975316300472413),(1783,126456722620463),(1785,1026919682966642856),(1786,9335110971466762797228),(1787,128652524511263),(1788,1139535513248047272),(1789,1139535513248047281),(1790,15704973359),(1791,15503638614),(1792,711652310518341665),(1793,684626311351885848),(1794,981883686357368922),(1795,9150566947541339070491),(1796,9150422813660022513722),(1797,16711598166),(1798,9150593984536695742522),(1799,7121289988699447361689),(1800,9298275989428407902297),(1801,136902151053457),(1803,869290946692645017),(1805,76170370100764090078830625),(1806,11141259310),(1807,15436832815),(1808,12953428113),(1809,8264857497636711743584),(1810,869297544232247449),(1812,981890834323800154),(1813,12953550993),(1814,128655344107691),(1815,284753715345052498618726211606),(1816,708167595791243854139286085654),(1817,8634085138376321482785),(1818,1103514962096447634),(1819,8707408202121857130528),(1820,15503728809),(1821,128653061382168),(1822,126453501255711),(1823,8265123235304366096417),(1824,7896044216647773003834),(1825,15200662100124700508185),(1826,6862873421734660751393),(1827,11585046203638290464813),(1828,9150548933144977547322),(1830,8929093430319905046642),(1831,689130466977046561),(1832,9335169500119573987480),(1833,1117016417008615576),(1834,864778000075071521),(1835,7084198295981418356761),(1836,8043645190834743615543),(1837,7084270387665820500032),(1838,8634085111984552419361),(1839,8634085138375918829601),(1840,1008911879848984609),(1841,15637749806),(1842,139102919475354),(1843,8486367051903113371681),(1844,136902151053472),(1845,9187536993587647725598),(1846,58034269170230913495998497),(1847,128658297061440),(1848,869294794915364880),(1849,1139539913844580521),(1850,1121519465470885984),(1851,9335169520463760752840),(1853,128653061840920),(1854,126456319918127),(1855,76473708765686172845818030),(1856,11437526317883373985814),(1857,139103321940141),(1858,8707408186728694341664),(1859,96723215973969593341706272),(1860,67706967188396387150790689),(1861,73450656103665879947215002),(1862,123709487841433),(1863,9150296712869919252510),(1864,842269349062525062),(1865,123709554942097),(1866,123708548587673),(1867,9150593946049359388705),(1868,8264961087019841667105),(1869,53497365842395795596451862),(1871,15101075629),(1872,136128400686889749762659555718424179056646),(1873,75264044855604722401665196),(1874,9187577554574280925337),(1875,11409866798),(1876,128654538801323),(1877,11437499272096353927190),(1878,1396146674501804054),(1879,10671538315),(1880,58034343015760600828526656),(1881,916113412467674390415538610231),(1882,720663361889706119),(1886,1558295504352665631),(1887,12765664862997775343647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573242 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c64980b51355 0x19540b484fd000a 0x205412583ad0d3a 0x8cc140802d0536) (w 0x1603387810042 0x12243f3833110f5 0x2060338781016a 0xb8431b8d6f0a05)) (q (w 0x10a405d8487090a 0xcdc19e87e710f6 0x31dc43e80810ebe 0x5a400282ed05e2) (w 0x1a74351865511da 0x20943d5824b075a 0x2054140802110c2 0xa4c14b8c1f0536))) (q (q (w 0xa7439f805900b6 0x19c3c08233005a 0x1b7435282f8800b 0x8f443e405b883e) (w 0xb4a002c00500b6 0x1e04016825b1762 0x1408a823300ce 0xdbc17386d480b7)) (q (w 0x454016823b1762 0x1e04169805b000a 0x1122002c00500ce 0x8cc0028a0d0712) (w 0xda4161815680b7 0xb42f282c900b6 0x141198a0d0892 0x144188a0c80b7)))) (q (q (q (w 0x5a408a805a8103 0x178c41b84551242 0x19c3c080210102 0x141202dc005141a) (w 0x242447684d305c2 0x2065b083770d46 0x21f41ce83d117a1 0xd4c08a88470102)) (q (w 0x1eac49081691116 0x844318861104a 0x1cfc14d88150502 0x16c3ff802d053a) (w 0x8cc22484550f7e 0x1450680670f02 0x160028a0d0d2a 0x311c18080b90ebd))) (q (q (w 0x29fc34e87810d02 0xabc40a8317075a 0xd9c140829b022a 0x214c01089d71762) (w 0xb411d8091000a 0x51c46680fc80b7 0x19e0488021022a 0x2cac60f88e715d5)) (q (w 0x1a7432a80670fa2 0x393443e881510de 0x21ec3f3805b071e 0x8ec2eb85e508b6) (w 0x16e34a802d10c6 0x19e50f8add0a1d 0x214a040cbb70059 0x6c08a80050962))))) (q (q (q (q (w 0x6e3ff8021044e 0x195400d81f70f01 0x21ec18b83a90d3a 0x20541b887e70bae) (w 0x16c3ff80210102 0xe4c14f401b8bca 0x6c00288531d3e 0x175c033401b805a)) (q (w 0x2d8422b869c80cf 0x1403c88528103 0x243c65b83008123 0x120c340864d01ea) (w 0x21ec34e86a10172 0x2d843f383490f9e 0x307c2f285d706ee 0xa6c14b8293102a))) (q (q (w 0x19c43e80910502 0x1ffc34a8021005a 0x197c3af801b00b6 0x246002885310c6) (w 0x3a1c34e865500d5 0x842f285d70fce 0x218c32f801b0d2a 0x6ac40a81930f02)) (q (w 0x6e00288530122 0x1f9c1d488830bed 0x175c43d85e5064a 0xa0417b887d06ee) (w 0x6ac3c088150036 0x197c3af80910326 0x84431805b0ffe 0x3ea00dc00510a6)))) (q (q (q (w 0x186c429405b8d66 0x144298193000a 0x1954340830680d7 0xbcc18a83ad0d3a) (w 0x841a781a50ebe 0x2054140800510a6 0x112422a82d500b6 0x1ac3c0869501f6)) (q (w 0x9fc02689b88123 0x1d7a05dc2f303be 0x24405d80fd834a 0xa04016800510a6) (w 0x6c07d805b102a 0x1ae256806b0f02 0x175c2be8e8510f5 0x143c5ad850d08ea))) (q (q (w 0x214c010844903ae 0x205407d801b000a 0x17943f3806b00b6 0x16e0d88c9a8037) (w 0x226a035c1491761 0x159450640918536 0x17f457640bb8036 0x2ec2c48b2d043e)) (q (w 0x214c506802d10c6 0xb403f801b000a 0x30e205dc01b05f6 0x3ee2b787c50bb6) (w 0x2ec3f3801b141a 0x7de2bb8c3882af 0xffc506421f8796 0x218c519822f8036)))))) (q (q (q (q (q (w 0x3f2119c00510a6 0xcb440a80211802 0x143423a80bb0fce 0x8cc43d800510a6) (w 0x2dc0c9878081fb 0x8bc252875f08d2 0x248c5068a41106e 0x214c431850d01fa)) (q (w 0x3f623a801b000a 0x214c28388630dfd 0x1ffa07ec0fd000a 0xb41b8837700d6) (w 0x2ec3f3832d102a 0x1424506815710fa 0x214c07e801b0a1e 0x17ec33c406b800a))) (q (q (w 0x218c32f84ef0ebe 0x55c43e88151072 0x1ac1568795141a 0x8405d87e7065a) (w 0x214c07e801b0a12 0x265c0014021800a 0x1a7c49986170ad2 0x143c263806b0042)) (q (w 0x214c0168a0d0a12 0x205400d89cb000a 0x21f405d87e7065a 0x1732001c0fd02ae) (w 0x16284852b08b2 0x1eea00dc75913d5 0x1d2200dc01b07ba 0x1a9474340218b02)))) (q (q (q (w 0xa6c308874f0e3e 0x275c2d685690502 0x131c0bb8003132e 0x142428785df0a36) (w 0x1eec2f38583014a 0x1d8c3b0875b0036 0x1d3c3e789ae805b 0x143c26381770356)) (q (w 0x1d343b1801b0a12 0x177c001402d805a 0xb405dc5ad00d7 0x17642f387610ec6) (w 0x13d4284402d8bc6 0x6e016801b01fb 0x15bc5a38a3f095d 0x1a2431f82cc805b))) (q (q (w 0x49c5a74157856a 0x1d7420283e10e8e 0x1d242c185810eb6 0x23c1a38746845f) (w 0x8bc533817102e6 0x8ce2ee8002845f 0x8f609481270381 0x92e26484cb1275)) (q (w 0x2543ab822f1c01 0x2fdc3a3422f82ee 0xa12dcd8715a2 0x99c1ab429f8baa) (w 0x33f2133c2b517fa 0x5dc59242ad9c26 0x25e215dc22f0e9e 0xe5c67e82cd854a))))) (q (q (q (q (w 0x33f415283bf0726 0x5dc15d83970726 0x33ea15dc22f0e9e 0x8bc3a782bb135a) (w 0x86010875c8577 0x25a169cba50695 0x8541b18ccf0b82 0x9f41c3893f144a)) (q (w 0xe1c1dc823504f6 0x130450d42358536 0x17a4169898d05e2 0x2d9c11d860b11ba) (w 0xa6c1dc832d18fa 0x2e9a169c387046a 0xcb411a82d30462 0x6c427a8906846b))) (q (q (w 0xec41a68b8485a7 0x188a169c32d05a6 0x24fc44242f98b4a 0x29fc3c142fd870e) (w 0xc1e54685630fd2 0xca62f988a11111 0xc1e18384c71b4d 0x2b6c263856312d9)) (q (w 0xabc1b3823704b2 0x8d41c3801f060e 0x2c3c0bb82fd05a6 0x8de1968343061a) (w 0x2b6c263856313e1 0x8dc08a8b3d04b2 0x8d405282d3003e 0x2c3c0d6817705fa)))) (q (q (q (w 0x2e0a11bc32d061a 0x34d41c382370b56 0xbf411a80a50686 0xbe211bcb0f035a) (w 0x8dc4a18c6b04be 0xd2a11bcd4f070e 0xe640e981d70762 0x28ea11bc32d046e)) (q (w 0x25a12cc3bb068a 0x1f8a04bc5c1058a 0xd14667425f8b06 0xaac59783b90442) (w 0x25e41dc42d3870e 0x17a404b8ccf054e 0xbe611b8387065a 0xbe2183c4c718a9))) (q (q (w 0xbf452142f98762 0x8dc169832d046a 0xabc50442d3846a 0xee4186816b19b6) (w 0xa961c382a50663 0x333c15583450771 0x66c6488561054a 0x8d41c3801f0366)) (q (w 0xbe419683b1046e 0xc1c44c419b85a6 0x37243bb8775173e 0x365c57241b38e8a) (w 0x2e7c2c085ab00ba 0x6cc7018d651b56 0x8d400f80a5163e 0x5dc169832d046e))))))) (q (q (q (q (q (q (w 0xc1d88c910336 0xcc20cdc09705fa 0x7c0cd8ccf054e 0xcb411b8235070e) (w 0xec464882f905a6 0xa9c0b58e3a8337 0x45461387548367 0x131c1758369149e)) (q (w 0xc0108cdd18ee 0x1d240d98ccf012e 0x66c2b080b90eae 0x8d41c3801f1922) (w 0xbe419683b1046e 0x31da04bc17705a6 0xec41c3802d000a 0x1617c80970bba))) (q (q (w 0x109c3aa84831091 0x34420cdc46908d6 0xbe449f81d50dde 0x8dc0028cdb012e) (w 0x336c6d18387046a 0xe1c19685dd000a 0x96417c8237046a 0x8d41c3832d0762)) (q (w 0x1630582371146 0x158404bc0b50035 0x1f04012803a8367 0x15dc3144237821e) (w 0x15dc58d425989e2 0x137c26242a58796 0xbae55a816885a7 0x344a17cc3f30aad)))) (q (q (q (w 0x1bcc00f4097812e 0xa17ec475092a 0x2b642c843078b42 0xcde5ac88708663) (w 0xd160258b230db5 0x332a1a3c9fd1995 0x4bc5e58b2b13f6 0xd1c1b5434993fe)) (q (w 0xd121a3c9ff1656 0x3a321a2c3470692 0x1ba4052434782ee 0x2e411789e88693) (w 0xe3e117874e870f 0xe663c9818b0025 0x2d5a1e8cd271855 0x5fc40844198532))) (q (q (w 0x5ec391441f8e76 0x5fc3a244498e4a 0xd62224c449030a 0x28aa22ac11f06ee) (w 0x115e10482b5061e 0x1e0a22dc94b0005 0x178400144ad991e 0xb161628002895f)) (q (w 0xa260c5c30005 0x16a400144ef8b82 0x145e28b80028a0f 0xa28dc5950ba1) (w 0x1654167452b917e 0x14fe2df8002859f 0x10f2218c4310005 0x165421f443d8b2a))))) (q (q (q (q (w 0x10de21b8002887f 0x282a2a7c5950bd1 0x16544e5457d8b2a 0x13b627680028b0b) (w 0x2c722d0c5951625 0x2acc00145a58b2a 0xb262ca82c88b53 0x33822dac59518a5)) (q (w 0x165404c45b98b2a 0x16fe2ca8e7e8133 0x246a273c59509cd 0x199400145c18b2a) (w 0x173674580028b87 0x287a2e8c5951681 0x235c00145d58b2a 0x1a62ca80688bbb))) (q (q (w 0xa2efc5951689 0x35ac00145a38b46 0xae615c80028bc3 0x13922aec55d0005) (w 0x78400144e58b2a 0x28e2ca80a28007 0x19a0f0c5951c69 0x62472b40678b2a)) (q (w 0xcc614d83308b2b 0x4e41ef813d17d9 0x27141ef8bec8bd3 0x187c4a245ed8bd2) (w 0x17a62f485ed18a2 0x6a2f6c0071775 0x1a0467a45f795c6 0x18942bb8cb88c37)))) (q (q (q (w 0x21220edc1db0c4e 0x334a30fc83d08fa 0x740f4462f861a 0x8ba0f4c6310cd6) (w 0x2b44711464d8312 0x198e35b8a4a8cc3 0x1f3a278c4f11641 0x184a332c19f0332)) (q (w 0x135e2d6869909ae 0x18a2258c12d0961 0x2f0c69c466b8e22 0x6243b587d51c26) (w 0x13c656466f82fa 0x1f2a0b6c16d00de 0xa142884673997a 0x2e2c6574285894a))) (q (q (w 0x4246568e990faa 0x3a643ea467982ee 0x2ac0a58caf02da 0x14c02782850cf2) (w 0x5dc3f0806f00e6 0xa163398aa282db 0x5dc19c8caf00e9 0x19e65388e988ce7)) (q (w 0x59410d82ed16bd 0x3264279897f00ea 0x40c33c81770fc2 0x1d63ea816d020e) (w 0x1d425281731d31 0x5b408181770fc2 0x129433c40758faa 0x1f843ea807500a6)))))) (q (q (q (q (q (w 0x19ca03ac16d0206 0x5b403a8bcf00a2 0x52c75a878a80eb 0x5dc656810b0142) (w 0x3a6203ac04f00ea 0x2f3c3ea80751582 0x2dd40b687e100a2 0x1d63f08ac080a3)) (q (w 0x3a64081c7cb02e1 0xbc0bb8bc30faa 0xde03a8051006e 0x3a643ea81010775) (w 0xdc0bb8075050a 0x38845e7410180a2 0x3a643ea8087021a 0x5dc0808075050a))) (q (q (w 0x41465783b68203 0x1f5408081770156 0x1d401b82851d32 0x22ec081403780a2) (w 0x1f8407c871680a3 0x1443b5407582ee 0x1cac03a87dd0302 0x143a01bc177006e)) (q (w 0x1d6043805182ee 0x28ec1df82cd1785 0x1f543958caf0cde 0x1d43ee8189030e) (w 0x3e601b874b02ee 0x1cac3ee80871d25 0x5ec0c281890ed6 0x39c2080c0370e96)))) (q (q (q (w 0x1f5403a87dd030e 0x75401b874b0202 0xa74381403781f2 0x21c0d4850e80eb) (w 0x40601b8ac881f3 0x6ac6b384f31965 0x2a6c5d884088207 0x4163b5805d014a)) (q (w 0x4143e989c10201 0x143c0c981550ed6 0x13843f58c1b0fb6 0x1cac26384f509e6) (w 0x142207cc08701f2 0x6ac2874101810e 0x21c08080f9020b 0xa042b48a1481f3))) (q (q (w 0x1c0c60787d30203 0x1edc3f280f91762 0x5240aa85830afe 0x1fac28484c715c2) (w 0x6ac0d287d501fa 0x1f8c04380370fc2 0x3e2083c0870a1e 0x21c28781a50bae)) (q (w 0x197c07c4107820e 0xe142ae40f98fc2 0x15e42758b6a8297 0x5b61cf85b882cb) (w 0xf4a0d2ce97102d 0x188c29f81d9165a 0x189c27c816d0af2 0x164a142c4430af2))))) (q (q (q (q (w 0xb362bc84e30aa2 0x58409488bb039d 0x1542fd40898112 0x18a42e2808904ba) (w 0x22f40bb857903b2 0x26a02ac3b1059a 0x1540e7c4f916aa 0x7640c4838f00ab)) (q (w 0xbb614283b1073e 0x16541c781d9039d 0x73e14283b1059a 0x39bc044825d18d9) (w 0x16541c781cf0aea 0xb3445e857905da 0x5dc14283b1073e 0x202c02a80948113))) (q (q (w 0xec40ec82cd0112 0x5dc5ad8285073e 0x26c2bc866a80ab 0x303c58c4089873e) (w 0x2262bc81d90112 0x5b20e7cc411a0d 0x976119816d8112 0x73a166c2930149)) (q (w 0x38dc40841cf84ba 0x116c68e845b0b06 0xbdc1498df3014a 0x7640e981d7039e) (w 0x188c2d5808900aa 0x161c2bc839f02da 0x34dc5fe876c80ab 0x5b646480a48113)))) (q (q (q (w 0x73e18b8aaf0be1 0x185a0e9c29b05ed 0x37ec6fa41d98ad6 0x1b0a12ecc4b18ee) (w 0x399c176c8b114ce 0x116e0bb8b5b109e 0x399c0c488bb0eb5 0x5dc22d8b5b109e)) (q (w 0x17f42c8445b8746 0x2e44d144e38136 0x13cc67a829e89e7 0x1f8a279c7fb0bd6) (w 0x2d94279853f8bb6 0x1a044768501098e 0x11d41d6869d0d46 0x34ac140845b0136))) (q (q (w 0x20442718293052e 0x116e4368bff0762 0xec440883150a7d 0x28cc1ce825889e7) (w 0x216c279845b109e 0xa5c69585c70136 0x21b45ff84e30526 0x15dc1ce853a84b3)) (q (w 0x9643ad84a916aa 0xa5c1498d2b0b8e 0x2ffc42d809b09c6 0x369445e425990da) (w 0x342b784088527 0x4222dc4f909d6 0x303c1518cbf105e 0x116c508858f0b12)))))))) (q (q (q (q (q (q (q (w 0x24ac58c81771ba2 0x116e48180a1117a 0xfe419c833f0021 0x2840ad808f127e) (w 0xa145938cfb00ae 0x13e422d83b10736 0x3a1fcc00d02ee 0xefc22dc339067e)) (q (w 0x1e840c080128953 0x2c15383b689c7 0x56c05584e3150e 0x5dc0a28b2500ae) (w 0xe6c27c84eb07f2 0xec4142860b1146 0x51422d83ba828b 0xec4142839b02ee))) (q (q (w 0x5dc1cd8e88828b 0x1ca0a2c14509e7 0x22f4481803902ee 0x44c6cf882e8a77) (w 0x29461780ab07e2 0x60c29d829d0552 0x22f44818039029a 0x35c3d0411382ee)) (q (w 0x29ec0ac804f0216 0x44c0bb89030072 0x13e41fc83d3117a 0x3b2027c14509ee) (w 0x19b417780ed8052 0x5341fc82a91a3e 0x13c03981770072 0x44c481803902ee)))) (q (q (q (w 0x13dc27c83d3117a 0xa744b6404f828a 0x44c0278b4700e6 0x22f448183d30072) (w 0x13e427b8177028a 0x22f414e8bfe809f 0xf4c4b38b470efe 0x44e02784f709f2)) (q (w 0x29465a8da1105d 0x44c039829d18d2 0x5dc45e89030072 0x13dc27c804f07a6) (w 0x5165c58c9c8227 0x12a41db8a870d61 0xe6c2798285028a 0x5dc02781130762))) (q (q (w 0xe6c49f404f87f2 0x13e027884d026a 0x30aa089cbff0e79 0x13d402741359c2e) (w 0xf845f6414582ce 0xbc463b8020829b 0x86c4ac829b19fa 0xe3c1cd8a8b077a)) (q (w 0x1cf2010c1770e8a 0x31dc5ff896d030e 0x28ec592829b05e2 0x13c1d88a8b1672) (w 0x84196839b02ee 0x1fd2142c14509ea 0x175c40842a99c8a 0x1f3c0798ca10a6a))))) (q (q (q (q (w 0x33d418283151cb2 0x3332079c2b505f6 0x11aa177c8b70312 0x11fc41e83b7884e) (w 0x3cc3438a9f05de 0x3ce0fd82fb070e 0xe1e25b8115169d 0x3cc01b85db1921)) (q (w 0xa1427581450042 0x57405240f389ea 0x109c1c3809482bb 0x253c481883d1016) (w 0x109c1c343f98d76 0x253c1fc859517e6 0x8407982ef0d76 0x131c275814503f6))) (q (q (w 0x8627a82851206 0x336401080af02e5 0x13d4142890302ee 0x5dc142890314e6) (w 0x2b443c9402189ea 0x202c2ca8bf71b0e 0x13d40bb8903071e 0x2ca43d040f38042)) (q (w 0x5160bb8cd702e6 0x2fd2177c0db17c5 0x5dc53382ef130e 0x240c1c780f30312) (w 0x8627a8021050a 0xb3a079cca5198d 0xda40af82e90116 0xa162d687ac8117)))) (q (q (q (w 0xbbe5fe89851bd1 0x27621c3c8e91d65 0x4f416443f988fa 0xce01981088593) (w 0x2152254c4270ce9 0x4e45e444f38cfa 0x13e613a8c5a89ef 0x13e41b78be502e9)) (q (w 0x4e427b838b19ce 0x7bc0fc82c9037e 0xe445e441f98bca 0x9fc1f08e910272) (w 0xa120fcc0a503f2 0x20243a78819084e 0x66c36086a50742 0x120c25184dc8337))) (q (q (w 0x24cc44786990ec6 0xea434e869f0d42 0x66c09d86b9098e 0x1f3c1b88177015e) (w 0x30c45e488b102ea 0x175c0a683af0272 0x2920cdc5e50592 0x1a045fe42c9932e)) (q (w 0x13de407808c8947 0x1e8227cc3850779 0x100c21f45359cda 0x24942fa453b895e) (w 0x47c363453f88ce 0x341420286c28abb 0x17408945758b06 0x15762ae888a8227)))))) (q (q (q (q (q (w 0x341a2bcc50f1205 0x1c640524587901e 0x165621f84ae8b27 0xf8a089c1130149) (w 0x100c21d83cd0bca 0x11bc2e2c0930052 0x24c23785948b8f 0x256c20089608b2b)) (q (w 0x1e840e086db011a 0x3fc28645fd8bb6 0x149c1eb84db0a12 0x3fc2008a2281ff) (w 0x3942e385950bfa 0x396049846f0052 0x396072809301d9 0x52a076c33310fd))) (q (q (w 0x11c407240ff8a4e 0x52e27186b081cb 0xcce3b6817d0e99 0x11c63ba817d0ea9) (w 0x138e3ed855d0fa5 0x143c28684db1769 0x24c07481991aaa 0x39423780290a4e)) (q (w 0x171e21e84ae8b2b 0x3840498509089e 0x171a227c0e50b2a 0x384049844f089a) (w 0x3012227c0e50b2a 0x39407080930a76 0x16561928d148a77 0xa04009818f00e5)))) (q (q (q (w 0x1b0435283ad12de 0x10840578a5308ca 0x2fb405281cd01a2 0x16540c4853b08fe) (w 0x3745fc80e103e2 0x1712068c09301ca 0x34607280d101c2 0x10ec1e686e112d9)) (q (w 0x1e840708403080a 0x39406e809301a2 0xa407440d1889e 0x37623780d10126) (w 0x164a070c5750149 0x10ea227c5e317da 0x341221dc3cf07fa 0x2ee407044658bae))) (q (q (w 0x294119857481c3 0x1004202843f17da 0x37406980cf0126 0x134070446f81ca) (w 0x34406782330812 0x374069843b087e 0x346237809301ca 0x100c2378bed12c1)) (q (w 0x37404980cf01a2 0x634533409381ca 0xe14641836a81a3 0xa8422d40dd8a4e) (w 0x149c0d18a57077a 0x116c478800e81c3 0x68c5c580e1072e 0x149c196800701c6))))) (q (q (q (q (w 0x38e10e83be81c3 0x23c2072c5271181 0x3574612443f867e 0x16b4076445b8a4e) (w 0xf4a237c5f10bea 0x149c48243d38a4e 0x164e29388968a77 0x28ca2cac527145d)) (q (w 0x149c25245c58a4e 0x462938010894b 0x2a007c527001d 0x149c53a400b8a4e) (w 0x17f62938adc8b8f 0x2d52274c52709d1 0x149c58c46298a4e 0x19ae29387668cbf))) (q (q (w 0x1e1a336c52717a1 0x149c610466f8a4e 0x19d6293886a8ce7 0x33ca33cc5270e51) (w 0x149c681467b8a4e 0x1ace2938e768d2b 0x2902247c527091d 0x149c2e646b58a4e)) (q (w 0x136e29384da8b9b 0x2b8235bc52719c5 0x149c66346b98a4e 0x1b3e2938ea28d8f) (w 0x2b02368c52719d1 0x149c1c146d58a4e 0x1b862938df28707 0x12fa2d3c5270b4d)))) (q (q (q (w 0x149c57e44bf8a4e 0x1bfe2938c828dd3 0x2922388c527150d 0x149c2fd47198a4e) (w 0x1c962938d928bf7 0x239a24ec5270939 0x149c2b647298a4e 0x1cfe2938a308adb)) (q (w 0x19a0d3c527034d 0x149c4f640678a4e 0x1bbe29386ee8e93 0x40a02dc52700b5) (w 0x149c68741038a4e 0x174e29385d28eb3 0x3ca3afc5271b21 0xa6c4b640f38a4e))) (q (q (w 0x72605c81c88a4f 0x28e41df8c4516f9 0x25b451c868a8ecf 0x15fc52a884e8d17) (w 0xcb4428834d0f03 0x9ec5f78244869b 0x31143458197069a 0x98a1a6c52712da)) (q (w 0x29540ff42638a4e 0x213a345c32d1952 0xd5c2bf82b50466 0x273c18186830d26) (w 0x9f44e381df0d16 0x89c1228007144e 0xcb43ee885104c6 0xdc43fa896d077e))))))) (q (q (q (q (q (q (w 0x31bc293834d0772 0x149c4b6834d0772 0xd36014817284c7 0x5c4131834f142e) (w 0x24a468f42638322 0xa6c51c83bf188a 0xa6c3c088508a4f 0x38e41c98d1e8d17)) (q (w 0x1e0668480e7128e 0x246408f867f1079 0x1d5c05a827d03be 0x311468f806d05e2) (w 0x5dc13187770fea 0x1e041d9830d0536 0xcb43ee80550a4e 0xbc42f1823485e3))) (q (q (w 0x7c05d890c846b 0x77c3ab89b5016a 0x347c13e854300da 0x98c3bb87dd0b22) (w 0xc343458855065a 0x25e442b85270766 0x8fc3c0829b046a 0x2ee4bc8af080db)) (q (w 0x1b6428806d1751 0x102c07a8ea101ed 0x8fe2c18db2846b 0x2e2c09a4263814a) (w 0xcd209ac1a31aba 0xece40d82f1818a 0x149e1e183c516e5 0x1233fc26517fd)))) (q (q (q (w 0x29642f8468b8bc6 0x25744a38705061a 0x149c3de89750536 0x20a471c867f0b5a) (w 0x2ffa33fc2330d16 0x19fc413854b1a7a 0x1dc46cd806c8a97 0x118c062847508fa)) (q (w 0x1bec3a88a9f066a 0xad4413859f0c3a 0x178c119881b0bae 0x2ffc3f783c3078a) (w 0xbc22a5c5590a96 0x66c37d8771153e 0x209c40d860b0a4e 0x81c373419b8bae))) (q (q (w 0x1422000c3c70002 0x11d440f82f18dde 0x34dc00085f51bbe 0x1b0449186890e0a) (w 0x7e43b880c517ae 0xc5c0cd882900aa 0x178c2eb881b104e 0x8cc2a588050a5a)) (q (w 0x1d42000cbff04ca 0x31405c87711696 0x1bec54f8bd7015e 0xf0c1e282b50b3e) (w 0x1fbc0fcc2330337 0xd4444440018002 0xf1e18a8d4113aa 0x60c46683510751))))) (q (q (q (q (w 0x1d4444484c3103e 0x209a1a8c805078e 0x1a241a883170bae 0x2f5c36086a50cba) (w 0x178c40d4351818a 0x3632000c001078f 0x116a2a5c0a5062a 0x116e14d88751716)) (q (w 0x1e233fc9d70fdd 0xa0417b46e7853a 0x2792377c317075a 0x206a3c0c3c3078a) (w 0xd4640285e306a2 0x1bec54f85e30765 0xf0c1e282b50b3e 0x208c33f83b38466))) (q (q (w 0x2f54360467f8002 0x209c0628317066a 0x8ec2f185d71036 0x1cc40bf80011046) (w 0x19fc14d8805053a 0x5fc1a887ee82ff 0x3af20bfc67f0536 0x9c41ae43518786)) (q (w 0x4200882284e3 0x2ecc6e780108cff 0x1cc42028dd70d36 0x1e1e263817700ba) (w 0xeac3a88371157d 0x2ae405488050a96 0xffc157869b07a6 0x9b43988305080a)))) (q (q (q (w 0xf5c3c3805d04e6 0x253c25d811507c2 0x1aec26386a50d12 0x31419a87c30d82) (w 0x5fc3de83c308be 0x441183b30fde 0x2a61e3867f103a 0x16920bfc1f9078d)) (q (w 0x20a42b785fd09e2 0x118c35d86f70a4e 0x206c41383c308ea 0x1af404c881c83f3) (w 0x1fbc11985e31036 0x19a04cc4c702fe 0x11f43a8881f0332 0x1c1450c40678906))) (q (q (w 0x118c04c892313ba 0x14402831700ce 0x206c2eb88270786 0x2a43b882330bc6) (w 0x4411817f0fde 0x69c25a881c80cf 0x207c5d18199098e 0x2a7c365846308fa)) (q (w 0x149c14286fb0ea2 0x206c0fc80671052 0xf0c2eb85e3104e 0x1dc411980011046) (w 0xa434d40018152 0x5dc033c8b102e6 0xa6c1d688048133 0x17d42a185910502)))))) (q (q (q (q (q (w 0x1b0449186a50e0a 0x2a61e1847d08c6 0x5fe2aa89231c85 0x6640cf8751100a) (w 0x26403380a9103e 0xbec2f6829f104e 0x100440e40678002 0x1dc445687ef06a2)) (q (w 0x1a244a78d3703be 0x31419a86c10d76 0x1ac40d80670ee2 0x12ec6c4877080cf) (w 0x2bc200881d06a2 0x1bec34486cb19ea 0x19c1e187810dfa 0x67e5e288ac8133))) (q (q (w 0x265c2468591052e 0x8ec00080670b0a 0x19e17d80990fde 0x19c04cc5830f79) (w 0x2082033c0011042 0x67a0d3c0010b06 0x1ef44eb829705f6 0x66c40d419f834e)) (q (w 0x67c3f785d9053e 0x69e14d863a8337 0x201414d81a3077d 0xc340cd8827062e) (w 0x69c402419b80ce 0x19c0cd8751062a 0x44108099033e 0x19c2bf882280cf)))) (q (q (q (w 0x217a000c0011042 0xc943a840678786 0x425787d68133 0x42f387d68337) (w 0x1cc46c3869a833f 0x5dc0c582b31976 0x1f5c40f832d100a 0x2c1c34d41f98002)) (q (w 0x43eb8cbb14ce 0xcb452f8804866b 0x209a1a8c0010fae 0x1a9438283510bb6) (w 0x11fc23186c11246 0x7e419a818d0ea2 0x206c00087d70786 0x1f5a0fcc81f033e))) (q (q (w 0x209a19ac0010bca 0x179c2ed881b00ce 0x19e40f80010fae 0x209c446831f0151) (w 0xabc2f385db1036 0x19c35d86f70b3e 0x1dc40c183c3078a 0x207c196880503f2)) (q (w 0x20842c187bd0336 0x262033c0010fae 0x209c04680a901aa 0x60c2f385db1036) (w 0xcb440281f90ee2 0x1ef440f80010fae 0xcd403388210b06 0x1a944b883ac80cf))))) (q (q (q (q (w 0x407d87d68133 0x2a6410857f1046 0x118c24184c30ea1 0x20a429386fb153e) (w 0xf0c0cf881b0152 0xcd40cd882700ce 0x600087d70bb6 0x1142033c3891ae1)) (q (w 0x2a62fa85f30b62 0x36e06f80db11fd 0x34ec61a8b2b0d8d 0x10bc5c6419b8476) (w 0x34dc01f82d6833f 0x197434488cd060a 0x5e43b741f98002 0x5e6224874f0e5e))) (q (q (w 0x426584c90b75 0xc7e23f850485af 0x66a0d6c1ad0831 0x315a19ac8cd022a) (w 0x18021a8c00b0cea 0x18fc1d583a90412 0xd4c17042098d4a 0x227c6b142e18002)) (q (w 0xf0e37685488767 0xc5405a817b13dd 0xf1e1138bb8878b 0xb5a20cc3350149) (w 0x140411282db07d2 0x223c36985f30bea 0x299454086590caa 0x431a442f82d2)))) (q (q (q (w 0x118e000863688a3 0xf2226cc00109b1 0x435743c98002 0x149e000893a89e3) (w 0x2a722a5c0010c55 0x43d2459f8002 0x16c60008afe8b4b 0x17a2ddc0011add)) (q (w 0x4214405f8002 0x180600089b28853 0x492315c0010ca5 0x458041258002) (w 0x20e00080828c6b 0x106a090c0010241 0x4105441b8002 0x54e00081528417))) (q (q (w 0xd4a031c00100c5 0x412543538002 0x135e00084d68497 0x35b2000c0010469) (w 0x34070414f829e 0x8d627e864c81c3 0x14320d9c1670365 0x175c43b46378cf6)) (q (w 0x1ce445e464d88fa 0x19fe2f38d6c8ca7 0x233234dc3d507a5 0x1e0a357c0c5123e) (w 0x21da35ecd7b166e 0x1f9440987fd1b02 0x44c3bf46ed90f2 0x152c293473197fe))))))))) (q (q (q (q (q (q (q (q (w 0xade1808999056e 0x1b1a39cc3171611 0x86e13e82d10436 0x9fc1ec85651871) (w 0x9fe0fa85db0bca 0xd622b2c8d316c1 0xeaa021c3570086 0x178c6b641c7838e)) (q (w 0x1d4602081b886b3 0x185a3b8c0590851 0x49230bc37b04a2 0xfc07b807b002e) (w 0x5c265841a80f7 0x3d4280850507d6 0x1a1c32788ed01ee 0x5f41808a81007e))) (q (q (w 0x474000403f816a 0x5a42808505002e 0x193c31e88ed01ee 0x29b2000c0b502fa) (w 0xaf408e84cb0b2e 0x191c33b854b0792 0x1f4225809f0c8a 0x3dc07a83ef0032)) (q (w 0x20a00bc2db02fa 0x7426583e9056e 0x5a42808505023a 0x192c32886550dba) (w 0x17d418182db002e 0x438686871336 0x12240be80b5007e 0x1cec0c3875a8003)))) (q (q (q (w 0xfe5d28962802f 0x28e42c882210695 0x2fb203ec29b077e 0x22c4533809f9156) (w 0x1284730412582ee 0x3bc27e8125093e 0x7bc1488962824b 0x39ac03e41ef8532)) (q (w 0x25a40f783fb1472 0x240c67d832d0532 0x3bc27e8177024a 0x2804615407d82fa) (w 0xaac2c78dcf0ae6 0x240c67d877f11d6 0x2942c18bff01de 0x2d3c0a88070824b))) (q (q (w 0x5dc0a8c2ab1c56 0x13f40be807d024a 0xf84458879283df 0x7bc72f8811080a) (w 0x2ffc0c480ef02ee 0x1f409280a50b06 0x4a0f7c4fd02fa 0x61c0b8812707c2)) (q (w 0x7bc00b817714ce 0x1f40528583024a 0x1f627e80ef02fa 0x1d541b883870551) (w 0x13e43b08e1b0ec6 0x317c0b58401077a 0x7c0088233054e 0x1d6c68c80a712ae))))) (q (q (q (q (w 0xdc03e84fd0e8e 0x160c0bb8a67065a 0xdc41c386da814f 0x1bca092c3bd16ae) (w 0x332c6968eb31736 0x133409282a70bae 0x10046fa879d11fe 0x2a2406e80af0f1e)) (q (w 0x8cc5c5895709fa 0x1b0c0e285e30ce2 0x2942c18a671a52 0x175c7598cca81bb) (w 0x49436482a70df2 0x23fc21384cd096e 0x4b44808df50f3a 0x19c406e81150256))) (q (q (w 0x255c2f18b8b0466 0x29c69486c3038a 0x5dc533832d006e 0x1b7a053c0a50b06) (w 0x1f4053875d1a52 0xd345ff817714ce 0xa6c63240a782ee 0x29c458817317da)) (q (w 0xf42053c17714ce 0x5dc4ab8b8b087e 0x29c06ec4fd19f6 0x22ec4588bec814f) (w 0x2da2092c0a514ce 0x299c45d80130192 0x1f41c788bd02ee 0x3ac20bec4fd014e)))) (q (q (q (w 0x2da445e41879176 0x33c0648e5a83df 0x22f40be818b03de 0x13f40bb80a7071e) (w 0x32453840cf80fa 0x23fc3fc823282fb 0x332c6fa8d2d1bca 0x1e740e681c50bae)) (q (w 0x35cc0be879303a2 0x10041ee81fb1982 0x2ab420288e507c2 0x1f41c780cf02ee) (w 0x60c3b641c589fa 0x60c40c41cd8fda 0x22c40a641ef8f0a 0x13f46f388bc829b))) (q (q (w 0xa4614b81771caa 0xaa61ad88fb12a5 0xade2638627122d 0x2a0215ec5310b35) (w 0x230a16dc31b016a 0xad416d434b8c42 0x281446883a086b7 0xc340ef82fe871f)) (q (w 0xdc411383b904ee 0x1a1c34b8a0506ba 0x1d4c3a64277856a 0x200a17fc8011c12) (w 0xf4626384cd1622 0xfbe1ce865f03b5 0x106e404811f0fd9 0x2ca2225ca450149)))))) (q (q (q (q (q (w 0x12860bb817314ce 0x33ec15681771425 0x33ec71084fd00fa 0x13344e642ad89fa) (w 0x1d343b1811f056a 0x14c61b883850736 0x1d142988e2b19f5 0x1d84035832d006e)) (q (w 0x13f415d8755055a 0x96c25042ad80fa 0x96e0bb807d055a 0x198200dc01b0ead) (w 0x4a40a242ad97ee 0x96c0bb82ad17ee 0x14320a2c17702e2 0x5dc15dc50f0d6e))) (q (q (w 0x15220a2c1450943 0x14bc0ee83ed04f2 0x1c142cd85f10be6 0x33d434186810dee) (w 0x215c03585ad056a 0x384c42a8e510636 0x156400d81d50402 0x1b414c89d70fea)) (q (w 0x39d46168b1684f3 0xa6405a8279065a 0x5dc0818cfb0eee 0x96c00d832d006e) (w 0x178c427401b828a 0x29412d82798b06 0x33ea00dc0e50036 0x6e0a2801b0206)))) (q (q (q (w 0x38841558b7d0ab5 0x2e2c7108c151a56 0x166a081c01b0bc6 0x6a0a2c9551a86) (w 0xcc005425b9716 0x52a019c0d70e22 0x40c00d80cd01c2 0x349464b40cd8942)) (q (w 0x9e2070c397067e 0xcfc0714279819e 0x126406b8c3e81c7 0xfd4071803a8a63) (w 0xee081801b02ee 0xec08480e10779 0x1284081825b019a 0x347a070c1770036))) (q (q (w 0x38406ec2a101ba 0x33401d8109067e 0x40c12d801b02ee 0xa84019403b8942) (w 0x6c01d817704b6 0xec0198397077a 0xce00d817704b6 0x52a01dc2a701b9)) (q (w 0x28f2066c00b001e 0xcc05080cd02ee 0x6c250810304b6 0x385c13c80a481bb) (w 0x6c250810302ee 0x40c05340dd81ba 0x1ddc6ae8a46814f 0xcfc06680a70e6e))))) (q (q (q (q (w 0x1284081825b0142 0xce00d803301ba 0x29e25b8b151361 0x5dc00d88e30065) (w 0xce06f8b688037 0x37602983db07a5 0x5dc727850f1179 0x1ae206fc0330036)) (q (w 0x240c0bc85110062 0xcc00d817701be 0x6c0bb85788063 0x56429840df8066) (w 0x372070c5110d72 0x22f4017810b015a 0xc406f80d701c2 0xc6019801b02ee))) (q (q (w 0x1fd206bce67109d 0xbc6df40dd839a 0x5dc24b8593117a 0xc601880330036) (w 0xc448180e502f1 0x215a018c0330036 0x5dc156403383de 0x34c11a8b7e81bf)) (q (w 0x361c06f8b690036 0x1c410e803c81bf 0x261c3d0403d80de 0x39840698bf10062) (w 0xe62037c1770036 0x5dc5f8806f130e 0x6c73080d30062 0x6142fb406f81be)))) (q (q (q (w 0xc400d87930026 0x5dc533817717ee 0x105401e401380de 0xc40bb84930b2a) (w 0x1bc1a381770a1e 0x81449b40138026 0x5e474688bc807b 0x24d2037c01b02ee)) (q (w 0x32942ab40d38bce 0x160c052829d0b22 0x4c02880d700de 0x1d7c29a40df8036) (w 0x37c1e580391baa 0xc400d817700a2 0x35a018c01300de 0xc424b801b0ab6))) (q (q (w 0xa7403840398026 0xf4c02981770072 0xc403784990922 0x39448140318026) (w 0x4c00d806f0062 0x6e45288168027 0x292009c5d90025 0x178c0094031853a)) (q (w 0x361c568844e8027 0x1b7a01cc18f17ee 0x22ec5a78129024e 0x204c7198e5f1cba) (w 0x33fa028c17709fa 0x5dc1c9839716e2 0x5dc1e0405380a2 0x33fa037c05100a6))))))) (q (q (q (q (q (q (w 0x30dc03783391c42 0x1d72028c05100a6 0x146067805100fa 0x1f945c3805519fd) (w 0x14e0cb843f065a 0x65c45d84030dbd 0x2bc234883480df 0x1b4c49181731322)) (q (w 0x1440378845044a 0x14c43c8d29032e 0x178c326883480a7 0x27f467f406f9a0a) (w 0x1f6414d8339077a 0x65c21f806f014a 0xed4052405380a6 0x37e22d80a480e3))) (q (q (w 0x38e2f180e19a0a 0x1974466811501fd 0x1443c82250dba 0x20d442281a300a2) (w 0x1dfc19687e501c6 0x47c54140e580a6 0x20d402880e50ffa 0x1dfc19687e501c6)) (q (w 0x20d4326884500a6 0xa7c43b40e581c6 0x39407040ff88fa 0x396646887681c3) (w 0x146f5889908fa 0xcb43f280c500a2 0x211407080530efe 0x2a62081c0e3106a)))) (q (q (q (w 0x33bc53f8deb061a 0x40c3fe82b5023e 0x14442280e1084e 0x1f940718835018a) (w 0x386029877f065a 0xc141b8826f1ac1 0x1a4c3428a0506ba 0x29fc32b8659061a)) (q (w 0x20d40628051119a 0xad4029877f01c6 0x40e19687e50ffa 0x189405683b10a35) (w 0x68c1cd8dcd02be 0x3842758103022a 0x358c1bc803c8207 0x1b4c5028617060a))) (q (q (w 0x195434989330d0a 0x233453f86570cb2 0xf2201ec2b5018a 0x24dc346837b03b2) (w 0xb7455341098656 0x11dc23d81098212 0xc146b18501040a 0x24cc34286d319ea)) (q (w 0xad432b86590caa 0x16cc23b859c8217 0x9cc626414b8846 0x100c344830503be) (w 0x14423d85010dba 0x1f940718835018a 0x384029877f065a 0x74170806282b3))))) (q (q (q (q (w 0x23b4182850304e6 0x18e38f871d0d12 0x1cf40d685d703f9 0x23b4281818585c2) (w 0x42410283050d0e 0x18c0ac80e110ee 0xf408b811b0216 0x21e40a583a301de)) (q (w 0x3143fe82b50206 0x14c3bf80e3106a 0x2174028832d0fca 0x7422841098f4e) (w 0xdec34481cb060a 0xc6418886990dba 0x42c03181091ac6 0x3bc01e81170236))) (q (q (w 0x40c43c814b0746 0x20d406287fd056a 0x1f94029877f01c6 0x1e9c42e8051065a) (w 0x140c0c2887680c7 0x222434388ed1ac6 0x21743d3810b00c6 0x38407783a300a2)) (q (w 0xad408188790296 0xcb43f280c50ffa 0x38c41a80530efe 0x42627f85ce80c7) (w 0x18439e81ad0149 0x54c293859f06a6 0x14442e87a708f6 0x1f940718835018a)))) (q (q (q (w 0x42e029877f065a 0x21da0acc0c50b9d 0x18f40ac847d0216 0x1444448a7f0d0e) (w 0x3143fe82b50296 0x14c3bf832d0fca 0x18c26a80e3106a 0x23320c2c10310f2)) (q (w 0xcb43f280510216 0x11f443b80530efe 0x9da085c0e3106a 0x2942cf82d50ce6) (w 0x814139801d0656 0x196431e8685060a 0x11f40a9868f0216 0x3bc1d1885d0f4e))) (q (q (w 0x3143fe82b50296 0x14c3bf832d0fca 0x18c26a80e3106a 0x18e0c2810310f2) (w 0x1a1c182827301bd 0x20d406280630d7e 0xad4029877f01c6 0x18e19687e50ffa)) (q (w 0x37e26a815308d1 0x21dc04584c71ac5 0x68c6468385026e 0x38c41a832d00a2) (w 0x195436980e100c6 0x1f9441a8051119a 0x38c029877f065a 0x1a0400e830481df)))))) (q (q (q (q (q (w 0x16b42b1401d818a 0x144186834310ee 0x18c0028879106a 0x251c754410381c6) (w 0x23841b8836b170a 0x21e441a805108fa 0x4540718063000a 0x18c072810301de)) (q (w 0x68c1c2808a81cb 0x3bc08a80e5098e 0x3892031c32d00c6 0x11467f8243052a) (w 0xb141b5816104ae 0x68c1a08385026e 0x16ec2cf86ae808b 0x1b7c1e9801507ca))) (q (q (w 0x131421084030876 0x1e9c0af80ad0142 0x38c41a805110ba 0x14c3bf832d0fca) (w 0x131c02287fd0346 0x2332045c0e100c6 0x16ec23a859f1242 0x5401a83e50222)) (q (w 0x100c21d86df07a6 0x16a426284310126 0x314028885d0f4e 0x33fc19f84c7106a) (w 0x1f9404583970726 0x38c029877f065a 0x131c02287fd0346 0x2a0a00ac0e100c6)))) (q (q (q (w 0x45422d80a500de 0x38c41a8051002a 0x14c3bf832d0fca 0x100c1ec86de802b) (w 0x189c2d4841307a6 0x18c1cd800301c2 0x56263801510f2 0x31400a80511525)) (q (w 0x14c3bf832d0fca 0x18c07f80e3106a 0x24200ac0e3106a 0x29f42ee4035865a) (w 0x158c36e85ab0d12 0x331471640458a02 0x14cc6be405384f6 0xfac00c82110496))) (q (q (w 0x3dc0e48d630bea 0x194434486d30e0a 0x155449886c11246 0x29200cc31b0172) (w 0x24f2031c03508ca 0x111c10884f10dd6 0x266c2fa83eb0816 0x1c1407b85050a02)) (q (w 0x122418d864b0da6 0x1bc3408eac80df 0xd4052805110ba 0x1d7403188770636) (w 0x18e19687e5002a 0x5bc0948cd70dbd 0x20d43bf8d190322 0x18c05780b9016a))))) (q (q (q (q (w 0x543ae832d0fca 0x18e2f18d04802b 0x1be31283710741 0x1a743828a5d13a1) (w 0xbec67a86810117 0x38600a80510bd6 0x17ac00a80510115 0xa5c49e80a48117)) (q (w 0x14cc2a440e38402 0x2d8c3fe8bfd040e 0x1bac2c880e319fe 0x102c43c84f100aa) (w 0x16ac2d6854307d2 0x17cc2fa89990a0a 0x1a8c340888f11da 0x131c42e869d0d42))) (q (q (w 0x1a0404540e380a2 0x341466a80a48117 0x17ac0ed85910a9a 0x104c4c440e58502) (w 0x75c0728ad301df 0x204c1d08371098e 0x17ac17d80e313a2 0xd92072c01500a2)) (q (w 0x2b4c2c181450a52 0x232438280a512ea 0x16b41be81370be6 0x15443c8deb0dda) (w 0xdc442e87a719fe 0x38c4e883a1049a 0x204c028808b0bd6 0x22e07282fb002a)))) (q (q (q (w 0x16445a482190af5 0x17ac17d89d10502 0x38c045801500a2 0x38e11880a48117) (w 0x3964598ad51d65 0x212207fcba50149 0xddc22041038de6 0x138c3c680008217)) (q (w 0x198c29f811f0a3e 0x5643f94111884e 0x1bca088c1110fb6 0x1ec466414588da) (w 0x52e477822480f7 0x1e343fb80010ed9 0x47c37841538fa6 0x5663ed87d30ed6))) (q (q (w 0x223c6db41618636 0x222c08f8659085e 0x98c132801882df 0x5840a9816f0ef2) (w 0xb5a00cc01f02b2 0x36dc26e82e307d6 0x3d407b8501044a 0x248c32886d30e0a)) (q (w 0x2e454b89310d82 0x3de66880a481eb 0x29425e88830669 0x5660cd80a482a7) (w 0x1c3c3798ac71095 0x28dc3f941618d82 0x63e25e876c830b 0x119a0c2c1850cd1)))))))) (q (q (q (q (q (q (w 0x223c342891d0e72 0x1fcc6bf8802832f 0x292c08e820a8337 0x1a9432e8651062a) (w 0x1f4c3f6878d0fee 0x2dc3798e2f0d82 0x18f434e820a835b 0x1a1c340811b0c9e)) (q (w 0xc5415a8cf51502 0x20fc40487db0fe6 0x6b605b81ad0f36 0x20f20e6c19b0fe9) (w 0xe9422b41d7912a 0x76e70681cc83b3 0x40e48e81970205 0x19a0f7cb111855))) (q (q (w 0x3147554067825e 0x81e23e8baa840b 0x3b43c180c513f1 0x38ba105c92f08fa) (w 0x3142de4211818a 0x200a10cc3fb0d4e 0x87642587eb1166 0x8c61bb838f020d)) (q (w 0x63a11ac5ad12e5 0x44066418f9b02 0x11460986d2819b 0x31418b842e808b) (w 0x9361d988b28497 0xddc6d8894908d1 0xe7463b4257862e 0x1b646b1425b89de)))) (q (q (q (w 0xa5c0798c4a84ef 0x95e23e825681e7 0x332a13cc56f0cf1 0xe741cf83ab1172) (w 0x1492150c27906e2 0x2812156ccdf13ee 0x205c3f4887f06ee 0x5ec261875485af)) (q (w 0xddc1c742dd9012 0x3124192844085c3 0x38fa171c8490eaa 0x244216ec16705ba) (w 0xdc40b585990502 0x277431382ad0b56 0x1fd470689d9098e 0x109c289856f0fda))) (q (q (w 0xdc413c416b9ada 0x38342618c848657 0x1bbc06286a10206 0x35b43f688010fa6) (w 0xcd629d85088207 0x65c29f86a116a5 0x35b406288011c1a 0xd06261874c867f)) (q (w 0xcfc1788475035a 0x1e642f18d6d084e 0x6b62f287ed0fa6 0x109c3f480c50ab9) (w 0xad418b8a8c867f 0x59c4a8892f08fa 0x8421a1c427023e 0x1f54405834788fa))))) (q (q (q (q (w 0x21a19fc33f0686 0xcfc17884750422 0x17940d685e31ada 0x1d3426181da835b) (w 0x178c6b68b9f018a 0x20043e988030b5a 0xd620edc5e5035a 0xb5c34b863d1166)) (q (w 0x29fa19fc11f0fd2 0x8c43f582b5062e 0x2062118c11f0686 0x35b411887d501ca) (w 0x76c19f85e301cb 0x6b611981ad0bca 0x76e3fa8e0d0449 0x18ca118ce430e99))) (q (q (w 0xeb44448ddf041a 0x1a94344888f06fe 0x1b5c6d881190b6e 0x133454185630dba) (w 0x35b43fa8e0d03b6 0x836400878d0fee 0x1faa19fc9230aa9 0x21a407688570496)) (q (w 0x314306424b90fe 0xdae261876286cb 0x21fc10e86551c86 0x2d8444885ee843b) (w 0x163c2c482810a86 0x296c2f743798b5a 0x1c6c352888f16c2 0xde42b486130e3e)))) (q (q (q (w 0x2a21bcc5ad06ee 0x187c6ef8b9307d2 0x212418b879b107a 0x130c72187548153) (w 0xe841d683750152 0x1a04476869d0e0a 0x178c6b688890d0e 0x202442483170a5a)) (q (w 0x1fcc2f287db056a 0x16fa054c233035a 0x25b40d6c56f055a 0x5dc5ad8dcf009e) (w 0x60c0b38653129a 0xd0406e42ad8152 0x23dc26889528683 0x11bc4c787050b62))) (q (q (w 0x15cc151858d0a86 0xc341978011048e 0x11d42408479021a 0x254406585590b5a) (w 0x5dc20285350142 0x4c0fd842707c2 0x35dc019890303e6 0x2534019837712da)) (q (w 0x4342618e52821b 0x5ec1568341023e 0xb7400981770306 0x43605481670ca6) (w 0x2d6c405847d12a1 0x4c0fd842702ee 0x185c10741f3902e 0xac431f85f30bde)))))) (q (q (q (q (q (w 0x29c36687050e2a 0x133423e89530e12 0x7ec21387a91016 0x16b440687910026) (w 0x1d3c2638ade841f 0x206410784c30a1a 0x106c3f6881703e6 0x4c0fd8177021a)) (q (w 0x8cc05482fb05ba 0x3ae07581bc821b 0x2d6c06e8d7703ae 0xdc0b382dd02ee) (w 0x60c00981fb021a 0xddc11a41bd8152 0x3746bb803303ae 0x60c00981fb02ce))) (q (q (w 0x1d342638a0e8307 0x60c36a850d0036 0x7ec0bb817b037a 0x59c32982dd0026) (w 0x6e054810d006e 0x106c3f680eb102d 0x43401b82dd0036 0x6e054801303f6)) (q (w 0x8ca054c29d1135 0x2a45ff401b8036 0x4362f18e0c81d7 0xd4a0c1c47d06b1) (w 0x1a5c318863d0852 0xa2c14481d9061e 0x76623185ba837b 0x7ce42b80c513dd)))) (q (q (q (w 0x16820cbc0c5032d 0x100400d420f8ade 0x91e08a84c4846b 0x2c4466f8e731a3d) (w 0xa8e01784aa8517 0xab64008d630fe9 0xac642e87a703b1 0x4c473284330cd9)) (q (w 0xcbc62c86da865f 0xd062018165048a 0x742288b3b0409 0x71c34e811b0d02) (w 0x226a1ccc2b50756 0x45c1cc439f8502 0x1ebc189839f038e 0x27bc43f83770fd2))) (q (q (w 0x35b4062834110fe 0x1fa42c08bff0bc6 0x1794296880110ee 0x27ca1a0c01b046a) (w 0xe8415685f306e2 0x2f5435086d70e1e 0x178c6b680c5032e 0x4342018165048a)) (q (w 0x34dc38080de82cb 0xeb42f18d6d018a 0x1c3c4a486a50d12 0x16b422085f31866) (w 0x1e645ff81651006 0x1fd43fe810d0fa6 0x8d42f287f70f1a 0x1e2a06fc3410036))))) (q (q (w 0x16e4122832f18b2 0x1e2a0b2c40306e2 0x360c18b8403065e 0x100c18b87e517fe) (w 0x6c11a83410bca 0x11f406280e0855b 0x13621ccc8510fca 0x358c5c983e90816)) (w 0x16bc44788ed0bea 0xea448786a10d46 0x182c25987df02ca 0x5962f18d6d08fa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20106601917395090568547027024315932697),(1,139102516641906),(2,139102583791803),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1761313),(10,128655813328993),(11,8486186900221437157409),(12,19915346241570119168204007144909725310719321382934),(13,9150625511933514039327),(14,15237402448291596328967),(15,14362787926),(16,1139532211961094177),(22,9335169523211801641112),(24,11879456814),(25,9298167925029865488417),(26,1581231),(27,12214255649),(28,14429708433),(29,67706967152376935980597281),(30,93546610447365407402543579115395911905928722279251992),(31,8523265053550664056992),(33,1414163272303001611),(34,2164069300711384587147234845122281038833923572897755160598),(39,1139533865859399713),(40,128649974784033),(41,128655344140463),(42,16979959863),(45,123708749914265),(47,1823983689890258962),(49,15705235503),(50,93997561539740223081283601),(51,12550840467),(52,71031291804385585078034547),(53,1761394),(54,1053965471060451424),(55,792358098703735967643838373920),(56,12953542702),(58,136902687973521),(60,15100936352),(61,26127463994133959314335415796021730888257525456918),(62,6509830169),(63,126456052441258),(64,309512818472796393025531281434),(65,34456525915544701768908806),(66,2028471242300489109506482273075206),(67,14564114486),(68,767579045237236939775961128998),(69,4746383463504526401794694638403639),(70,1035928528602734689),(72,12953501871),(73,1728663),(74,1008889889078911009),(75,1013393482733314071),(76,15975668589031089176608),(77,16980582616),(78,15385102504420222361626),(79,6457112614907715666058),(81,76473708734137332464222323),(82,1425454),(83,309521584070553929409513275418),(84,12215246993),(93,76171477274750967002562732),(102,67706487500997274710966305),(103,9664471073),(104,10671562891),(105,9150593985086854266937),(107,8486511185786645037089),(109,9298127374490807648380),(110,8265006138415519318049),(111,41210753660606008497784561154052587551),(112,38882373333029080283479604536747155478),(113,102815948431406),(114,2810231490683587657248362094446460315086618655),(115,128658297323616),(117,12215001195),(118,9298276029016866521177),(119,138554371817644),(121,9335110946177257144489),(122,20106885871129542798877218848020627481),(123,129205569806382),(124,136354542829622),(125,139103993381047),(126,16980386008),(127,15503532078),(128,71635385522569407101362208),(129,2821381866772603869731895976295116576244629535),(130,15101264065),(131,15100985398),(132,2332717292898298866860227270467606),(133,309521584070535900715809177632),(134,9150625515231645474874),(136,19915034025682685633074108308614576469651168108566),(137,128654538571807),(144,14942272559708702466054),(145,8486150848332190588975),(146,87971601784878),(154,869290945954390046),(157,120409409445952),(159,105563854987328),(162,284753715345052498620337020950),(165,309514329630174497402702463008),(166,1040427731928735882),(167,117660429123670),(168,106113610801297),(169,4766829272729370187430001906024479),(171,1072109273214080734491128037431),(172,129205166882862),(174,127007083077678),(176,71783423479384008735369059903935291414),(178,1551071084365218733540736153739126671075299114944708395040),(181,23112760252603331160087403798939035498768769695776),(182,12550774830),(183,164715609056293214607369159134857245483030),(188,864778000075456545),(190,87421443268753),(191,4464503914743111876633),(193,1040433776624935001),(194,214033628839461160815526928732728957143702664187682838),(195,58034343015762250901307456),(199,435600479280990322611738818990461361061918),(203,1042382087327481035551121268767),(205,41875103893066900871162440650368221206),(207,64987621918987124745617555),(210,9150593972439249518625),(211,12953534639),(214,626472621950179134935559110771),(217,8301854571868054609943),(220,262473513392659557448776220682),(221,203417369329699),(222,86062899969516624201809365889015948418143135778086922),(223,91819019944070),(224,94018043199622),(225,71031291808897980798419078),(226,8671010151721199214625),(227,284745856294081232413839851546),(228,11437526309087280939033),(229,14905419600110310195234),(230,41875225666774144392830268248814780438),(231,36574286156377732552253472),(232,99515601338502),(233,139103993077935),(235,8265123232001669980187),(236,2535548817784198423378719775211526),(237,7140022266452615480466820164960288),(238,194620672491619),(240,1103484175300837491),(242,93465401024551),(244,252569993078376515249381892130),(245,69521130663051179376935046),(246,96768365748270),(247,76473229051226426086506526),(248,963870935370252352),(249,343041846572902764019542721746559559794719),(251,1139547060603297992),(252,71946777681972486200700469567958466566),(253,14362001441),(254,15436832942),(255,1035927981128999046),(258,93695994163116321102151711),(259,37783396492990288990232608),(260,71946777714161043026866710741162213408),(261,23021416385294900060815467984345680526790976036896),(262,22655773353403843832757769217119204794948512907295),(263,9335169523212002951283),(264,284753715345052498620269723679),(265,139102986346675),(267,1035919732711039073),(268,8634112154476527411223),(269,460569009612024922586586726546),(270,343045836488257262463661678915352418058271),(271,139104865796301),(274,12987070831177367224352),(276,127005807804470),(278,74962034730069009176444955),(279,1008889883777048600),(280,1020118813030120608569236078624),(281,1892466),(282,9150643533478849101855),(283,65288783417697960654438544),(286,94018915754118),(287,86869069389854),(288,1139547606466412574),(289,1053937981860438154),(290,1053944578930204810),(291,120960977616923),(293,23021416385294900060731287759221440807959687061530),(294,2454411750218125035474440857845791),(295,64475265903537215234865257122017591328),(296,1414190210337841178),(298,126035128903319903525101618),(299,2535600811265627016909930010771478),(300,1139547610627752038),(301,139103992979570),(302,626471413024413567351008903340),(303,126456051449903),(305,95668115750942),(307,6369444173129812637842476311650351),(312,1414162721943183386),(315,309521583812322030925807845408),(316,139103993389244),(319,129204898619527),(322,37783396492984790827851801),(325,76473229100794612779704416),(326,247603725700719154157431570448),(328,7084337947158594199585),(329,1008905832937685025),(335,2039922),(336,792358098851377534704755941408),(337,64383085141138172070207623),(338,16980222140),(340,284754017687187867269845041178),(342,42041865976266003546741971518520295455),(344,4746393364304425531284703336808454),(345,123157584338977),(347,71334888480496226650529822),(348,139102986346610),(349,15101255840),(350,111829918476949987696984103),(352,6936818045462168944774),(354,102816485367922),(355,139103053521072),(356,1062978719843835950),(357,837769598330101906),(358,11879686190),(359,819754100241612915),(360,56221839838157080735432850),(361,1139534415481421978),(363,6369300612286909530330409959120922),(364,2312442301262406305528384630046738),(365,36572035410388216220696601),(366,981890277923102751),(367,9150296712868308394014),(368,309521584070432314625576140826),(369,41210489810997543241977035699951992864),(373,3914940843157395123115444261830678),(374,1035915885896843366),(375,284755831075917288663650066470),(376,139103724904664),(377,2398324453952576544793),(379,16980467888),(380,136355080093864),(382,846826250805483333048840445974),(383,5030498141343689653481935330533408),(387,16443531378),(399,12986944724889504055321),(403,12953542801),(404,299616551602849651702133833759),(405,139103993389117),(406,1581239),(407,139103724855443),(408,106115422871712),(409,6862900447730471485473),(410,139103322177736),(411,136355147202680),(413,1121502422705283248),(415,1860053172396417049),(416,5030609568039066181618723618816031),(417,2765597333179099015824305935725870388460388383),(418,1116995523670524024),(419,2454456317570696583682623694700575),(420,16711491630),(421,6369444191265950461862153529212954),(422,10738720903),(424,76471457997162163891142791),(425,963203790936997240536834424849),(426,74962071767705884943982685),(428,15503671382),(429,299616248301339463385859964953),(434,2535526531840143661294372874616863),(437,138553565610008),(438,139103322202328),(444,37783396492985339442847776),(449,139103321710745),(451,2535600816705977789725482202652727),(454,15839125649),(455,299616248522722925113529073690),(460,38884462587106755805761649639718060063),(464,11806461178467179749408),(471,100067303481398),(472,16980582593),(475,1540294300586926102),(481,1837526379173314600),(482,37783174906860529969782809),(483,1035927981598490667),(488,71031254906359749077065786),(489,14228750536),(503,16980181173),(508,36574249231379233229168672),(509,128658296782878),(523,1139540460647653546),(524,708172733762614003680923615263),(525,8043645209524696244251),(527,8486367044206531452959),(532,14351814606019314769930),(533,11745443889),(536,120410819158130),(538,990912328974688403),(539,120410684416114),(540,117660295028871),(542,963886882650996851),(543,106114214789273),(544,309521584070535900715876286496),(545,16980091053),(548,711652313672458273),(549,869295893890867246),(552,1823976541990764550),(554,94905288935630121780789279),(557,12953444505),(558,2398346975798534291481),(566,12654984380961251581974),(568,8043492068447883051041),(569,100065759912082),(582,130307765690538),(583,1139537164663202007),(590,136904970084569),(591,11745411217),(593,15237528551280588808230),(594,123709622419609),(596,103367400765086945107173401),(598,9150296712870456139806),(599,1499250),(600,15101288607),(607,116561924194473),(608,134704470073458),(609,1843353),(619,63140865400600210235890985673886859324),(621,123709890977992),(622,13872496542762007986201),(626,777502511240898437642916806682),(627,1139547059865100403),(628,14832853192),(630,1139540463198052466),(632,1824012830304206920),(633,9298276029017134923869),(635,70730646787499860863950945),(636,106115422879904),(637,1135030266232520905),(643,1099002567986659442),(645,139103322177695),(650,16644907175),(651,129208120270962),(652,15705358563),(658,124806650757288),(661,842271545871089778),(666,67706930159792552986853409),(667,139103993389283),(669,139103322218696),(670,15503589543),(672,10671571079),(677,1751918947952836614),(679,1117019165787865203),(681,1860055372091056154),(682,1540297598853111833),(685,1425511),(686,3357676749022323531798),(687,1418684466263973919),(688,963870386419859479),(689,36574286124867380379582496),(690,309504657079788835163043348512),(694,16712032461),(698,126453636186159),(702,1103499570611110003),(706,15436898419),(707,1053968769125638279),(721,68312389427989571186147442),(722,299613227610234533879222730786),(723,139104932946124),(724,120960977100914),(728,4021867635813772754988),(730,9297807598024261525520),(735,76473708734156024967446643),(736,76473708689116182483411059),(737,846779546027999346),(738,136904298930380),(739,1135044011000234188),(742,6936818041063652671602),(743,34759864332723168586686486),(744,851280397144834163),(745,123709823836364),(746,1139547060267753587),(750,74962403881174953736159346),(751,6899902032168378056819),(752,1139513521807081586),(756,118210050777247),(758,1058472368484507787),(764,8707408202121857138720),(765,136903426408624),(766,139103993274572),(768,14351832620417824284678),(769,128653464035358),(770,128108608225455),(771,120411087610010),(774,309512515282083774287235506198),(778,1103511113872875695),(780,12618117929806504124441),(781,15237528551280588808214),(782,4464630027627574779929),(783,9150593986729276547159),(788,136903761952921),(789,34712057819312087065533747433459632737751801389090),(790,12953542815),(791,106114616631353),(792,14315123789751604543522),(794,7707625169460216035147098670899272),(795,16711950496),(796,15089887040847405711394),(797,12483690671),(799,3547451),(800,4612172457770786373692),(801,837768498281513018),(804,123709823656089),(808,3547417),(809,864777999537676319),(810,3383583),(813,1544770410074472480),(814,3547423),(815,16980353224),(817,299616249482075199291347124249),(818,9150598470542459920441),(819,3187043),(820,5801393134317497642352485331558432),(821,98968060395688),(823,14832836808),(826,842273747646120104),(829,136904298963104),(830,9298276025712023183453),(831,12483747926),(832,3383607),(836,3547447),(837,139103724642491),(840,3383611),(841,3416379),(842,98967590625448),(844,14020088512500852293692),(845,14430142668),(850,3547457),(852,16980385825),(853,100067303571590),(854,19647258443769736931442730),(855,3210102794233623863322),(856,711649014735487006),(857,1139547060603355336),(858,129207717560535),(860,15101305032),(862,41210611604507597074156980532410581022),(865,1035908187906162790),(866,1445724206372970522),(867,98967791960232),(869,3514715),(871,9187347845152077373612),(872,986391135013650600),(874,15100747921),(877,1116972981198831736),(880,98967926169768),(883,123706803486865),(884,9187347846251589001384),(887,96723400680084068257685536),(890,1860050425496748082),(891,3416435),(895,106115489947801),(897,16711753904),(900,1860049874130239575),(901,1135043461244567752),(905,100615985455249),(907,15101296673),(908,136904298946760),(912,170979964411926),(914,139102449631420),(915,1103488024195801248),(916,98968060436655),(920,128654538686608),(921,103371201177208933120147543),(927,15101132959),(932,136904298823840),(936,32040223802814887383883816),(940,16711950529),(947,869291496851210400),(948,8486466128349022462086),(952,14351814606019314769937),(957,1013431425616298014),(969,864771402066083904),(971,15101296729),(972,9150449853955188408377),(974,981864992377716826),(976,1008886590141939808),(982,4464634531228745654297),(984,1950089428668399638),(986,842273747645841542),(988,57128644878783260614418486),(989,128658296733720),(993,414381199336292374),(995,309514329630174497402702397472),(996,136904298946777),(998,299610809168213914324107051039),(999,1116998272919207993),(1016,8265105217604838694970),(1027,4665493998454194643506903682244640),(1031,1053944579668435079),(1047,139104060121269),(1053,16980467881),(1056,100617126207534),(1075,8486466127797655748697),(1088,138554170458236),(1091,9150621011629736509529),(1092,11437373169657520209951),(1094,824254950284402785),(1095,3449209),(1097,136905037275306),(1100,284755528881373903497283764246),(1101,12215255215),(1102,8486484160886587252763),(1107,36574286084320138245832736),(1108,126454441574447),(1111,128106058031264),(1112,10738720915),(1113,86441553801713007995387935),(1114,708131022280062442320593084447),(1117,87971601784967),(1118,1008911880251637793),(1121,11437526296992653131814),(1122,517963990832963610),(1123,11806479192865622130736),(1125,15772016813),(1126,10551929453568162258970),(1130,309514328670813196232205615135),(1132,8154325639884241059904),(1133,16980467944),(1136,309521584070576447957808676896),(1138,788217906391621777),(1141,8486511167094544711713),(1142,3514721),(1145,309520072249192106574746091552),(1146,85221144477754),(1147,3383643),(1148,3579082731499056414752),(1150,2580767),(1151,1134987379708313724),(1152,837756952268292154),(1153,1008911880251703329),(1161,2629943),(1162,1445686270402805782),(1163,9298167939323516395550),(1166,3449175),(1167,157785757728790),(1168,157785824878614),(1169,3383639),(1171,2547999),(1172,106114617548960),(1174,129204361732262),(1175,9150593984536427307062),(1177,3416445),(1178,9150593972441799458873),(1180,15101288593),(1184,720663361889706131),(1187,106115490054319),(1188,849264650346164774728439889952),(1191,3416411),(1193,12765664863547799822362),(1195,12953428128),(1196,139101174341792),(1198,7121294495597609738408),(1199,8486484121853924925523),(1202,12281905238),(1205,128657893621807),(1206,128657894260832),(1207,11806208971939372072977),(1210,3383667),(1211,3039553),(1213,16913350888),(1214,118208171557017),(1216,37783211994006760236449824),(1217,37783211921949166198521888),(1220,1135037413930401964),(1221,7651246166),(1222,102816753819802),(1229,13872496542762679066649),(1230,9298275992726473170974),(1232,106115422822553),(1233,8053899350),(1234,16710942806),(1235,9150639008432972570679),(1240,13651153631026661179442),(1244,1053944579131490442),(1246,1116976274834137143),(1247,37781330205425513064038426),(1250,118208171557011),(1252,129204361732241),(1254,309521584070553912365539541018),(1257,139103993348266),(1258,10551929459065653248025),(1260,34760196396652087829258272),(1261,42041297796418856933272514776873041942),(1262,139104597401820),(1264,7084369466306188484638),(1265,8486371557154893905944),(1267,2040035),(1268,7084369463005371957271),(1271,309519768837001462063827255318),(1276,2535585955985303265378411156332566),(1281,1053944579131490459),(1282,11585073225236054728730),(1283,123617277192009961460531234),(1288,15839584457),(1290,37782916774043986778521632),(1291,8264857502583775559738),(1294,1396207697464320022),(1296,1035930730847658123),(1297,1053968766440915078),(1300,120407194779795),(1301,52174349017582079009859655311515041832),(1302,128658297241686),(1307,309521584070549423609117614102),(1308,106115020226720),(1317,10551929440923711389721),(1318,3394610769566388969494),(1320,129757942915241),(1322,16711999664),(1327,113650833504966254321205273),(1328,138554170474717),(1329,134702725243050),(1331,10738720907),(1332,1558314197057232922),(1333,29319845736440269009018911),(1334,29319845736440270149648410),(1335,1562812850090295378),(1337,12550668447),(1345,3247018800379179819034),(1346,96722736381093845670412320),(1350,4543710409148386094868209466605594),(1351,4464548965583463874585),(1354,15100797063),(1359,3514711),(1360,1558296054712459295),(1361,10671570977),(1362,11806479223652350337056),(1365,544755279439118142566552436874),(1368,36573843362462369485094944),(1371,9150598488137263218840),(1374,15839133801),(1378,37783211921946417352228890),(1379,113643639274792352479641625),(1381,32040297801453765893636102),(1382,15101296785),(1385,8707408186728694349856),(1386,3039519),(1387,117269494144196338226946082),(1391,299616249518986732073845473305),(1395,27808651527870649867649046),(1396,8634112174271495766216),(1399,309521584070576447955929595929),(1400,76171477274750966398550184),(1402,792721505616273543),(1404,69521204585161303841251476),(1409,1058446529491361943),(1410,227055057428562),(1411,100616052662407),(1413,74051171000361621890990112),(1414,10588976082247068418073),(1416,139103993299125),(1426,106115489857681),(1429,102816485294234),(1430,1933513),(1431,15570837649),(1433,13909362977973501091862),(1439,284754017687187866718277197846),(1441,1843360),(1446,138554170466505),(1447,10671571089),(1448,1441253589946597408),(1453,16980385952),(1454,11806479192865622130720),(1455,819754099772031030),(1456,11806479192865622065184),(1460,10671538209),(1462,3579439765654531617179110517549393493321203744),(1463,128658296979510),(1467,9298140877039728304144),(1468,960671696029296940649682370594),(1469,87971600752663),(1470,810744701695393960),(1476,69521204585168451740827801),(1477,12953493657),(1479,1139539913844727977),(1480,16913350857),(1481,12987052816778589241376),(1482,940872213031940002235445379123),(1483,8486511163792654278743),(1484,1855549574715605080),(1486,16980385951),(1487,36574286205931623916429337),(1488,16712040665),(1493,37783175050993312446734368),(1494,393702715667657787947958591520),(1500,1035927981598785670),(1502,9150553421901131235448),(1503,127008626122806),(1506,12215189671),(1513,3087360039),(1514,1072108970797933207916078432278),(1516,11812519982),(1517,128658297012282),(1518,1121499673859096746),(1519,8264825944946160115767),(1520,19647073926779507122053142),(1523,128658297274458),(1524,1116980129165262968),(1525,12953444522),(1526,96217066455174),(1533,111829918476942290041921591),(1534,11437499272096421175334),(1535,1425515),(1536,15200662100674456322073),(1537,128655074705455),(1539,963870386017198219),(1540,128657693294730),(1541,128108541427846),(1542,126458401570950),(1543,16712040649),(1544,100067303571623),(1547,129207784300717),(1548,129207784399021),(1549,15101264027),(1553,7896044219949998620695),(1556,100617059385513),(1557,810742502202261534),(1559,864790096045736000),(1561,36574286124867380446691360),(1564,136355281420488),(1566,14020088509750865256508),(1568,16979976365),(1574,1053944578527281198),(1575,986391685037899935),(1580,127005338452103),(1584,138553901154351),(1585,127005405601927),(1586,96768768532615),(1587,810745251451093022),(1592,1139547610761617589),(1593,120960977617083),(1594,9298140884736309698590),(1595,139104597401788),(1596,12765561280206010277919),(1597,139104060145757),(1599,9187397382547881271432),(1600,517964540790104086),(1603,9150548930945954291766),(1604,1008923974476701785),(1605,1117015863091470423),(1608,1117015867252736089),(1610,129205569708205),(1611,869298643206914078),(1615,127004197142558),(1617,128104917229737),(1619,8634112174271495225478),(1620,16711549097),(1621,6936818041062713122950),(1624,15101288608),(1632,11611144337),(1633,824254949747777674),(1636,6789226075725204021383),(1637,1116991675178483832),(1644,8265006138415116664865),(1650,9298140900131283918875),(1653,100617126535303),(1654,103367622207080622914215958),(1655,27808651527885493341773846),(1656,1040437628540108969),(1658,11437499272096421175318),(1660,102815948292142),(1662,810742502202212376),(1664,846779546028318867),(1666,15705358383),(1669,1414224295265525810),(1670,8486322025807343845510),(1675,126454038126616),(1678,136354877866031),(1681,12953460782),(1684,10671562899),(1685,1035926881885814886),(1687,837756401773658159),(1689,931007081019835655304376189044),(1691,11437373169657520111647),(1694,15570837679),(1695,11843201538727830872090),(1698,968367938397724810),(1699,139102986379445),(1700,126458870366255),(1701,11745435783),(1702,87971601784979),(1704,8486213926217247629345),(1707,11812552750),(1708,11409891374),(1709,9150422813657874776121),(1712,106115490054190),(1713,12987052816778924843040),(1716,36574286124867378299011097),(1718,14362820694),(1723,9150593972440189042721),(1724,1040431580085157911),(1725,9150449851754554531870),(1728,96718677800160054364004384),(1729,8634116660276319305863),(1730,16711491729),(1733,10670530583),(1738,1020138760306157779442742075424),(1740,100615985438855),(1741,123709554942105),(1748,792356585258722879859044245536),(1750,86742604520875811462660118),(1751,86742825904327641916506138),(1752,299610809352780439751368302624),(1754,37782289463144991374442527),(1756,8043744286519219970071),(1757,139103993299132),(1758,215421213946507966182341214239),(1760,240186664156269352916145717279),(1762,981886983952621703),(1763,8043618185727237677083),(1764,1139505274328907806),(1767,15503532177),(1769,1008909131271159904),(1772,11879653422),(1773,126454440779806),(1774,11409694766),(1775,113643491624268673533354039),(1776,851283145185804318),(1777,129205501902912),(1778,74960116241692341310070841),(1780,111829881506892948957519927),(1783,126456722620463),(1786,9335110971466762797228),(1787,128652524511263),(1788,1139535513248047272),(1790,15704973359),(1791,15503638614),(1794,981883686357368922),(1795,9150566947541339070491),(1797,16711598166),(1798,9150593984536695742522),(1799,7121289988699447361689),(1800,9298275989428407902297),(1803,869290946692645017),(1806,11141259310),(1807,15436832815),(1812,981890834323800154),(1814,128655344107691),(1815,284753715345052498618726211606),(1816,708167595791243854139286085654),(1817,8634085138376321482785),(1820,15503728809),(1821,128653061382168),(1822,126453501255711),(1824,7896044216647773003834),(1825,15200662100124700508185),(1827,11585046203638290464813),(1828,9150548933144977547322),(1836,8043645190834743615543),(1840,1008911879848984609),(1841,15637749806),(1842,139102919475354),(1843,8486367051903113371681),(1844,136902151053472),(1845,9187536993587647725598),(1847,128658297061440),(1849,1139539913844580521),(1853,128653061840920),(1854,126456319918127),(1856,11437526317883373985814),(1857,139103321940141),(1859,96723215973969593341706272),(1863,9150296712869919252510),(1864,842269349062525062),(1866,123708548587673),(1869,53497365842395795596451862),(1874,9187577554574280925337),(1875,11409866798),(1879,10671538315),(1881,916113412467674390415538610231),(1887,12765664862997775343647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573242 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c6b181091725 0x5941cfc0c5032e 0x5962f18d6d08fa 0x399434e857d00dd) (w 0x45434084eb065e 0x1f7415a8a8d1112 0x2ffa037c5e302ce 0xab41cc806f02ca)) (q (w 0x179406f85e31ada 0x1be11a83410036 0xc5c3f5847d06f1 0x37c2f18d6d126a) (w 0x59603783410bca 0x11f4085839f0fd5 0xab40f987dc855b 0x178c6b6806f02ca))) (q (q (w 0x1be2f2834101be 0x37e45e85e501d5 0x1bc11a81671c66 0x1b4c00e860080df) (w 0xf615a8501007a 0x684397892106a5 0x18c401e84c702be 0x31423e837106f6)) (q (w 0xc6c18883190262 0xf63c8880d0142 0xad412a86bb08d1 0x3ae2d680c508fa) (w 0x1f5440b803d0f9d 0x20642d680eb0652 0x178c6b6847d065e 0xad45ff8d830f26)))) (q (q (q (w 0x6c20185e50faa 0x8d440988170fda 0x59c06f806f1016 0x8cc03782351026) (w 0x1be0358d6c807b 0x31423e80451ac5 0x37e2708716808b 0x1a845ea870f14bd)) (q (w 0x1ff43a6819717fe 0x1f3c04b85cf1002 0x17042528d6d048a 0xdb42e9808708ea) (w 0x6c26f840309ce 0x8cc2f2803d046a 0x1d34328807a81d7 0x314261870f0cb2))) (q (q (w 0x16b46b685f3032e 0x20043cc88030bc6 0x21c23a84b30f1a 0x8d45a684db0a12) (w 0x179401e801b01d6 0x1a046ca887e80f7 0x1f3c04b830113de 0x21c03d82b50986)) (q (w 0x2d3426d850908ea 0x3ac01e82350036 0x173a03dc2330bca 0x12946b687cf012e) (w 0x139c1b685d308ea 0x179403d87d50fda 0x3ae00d803d09be 0x14241fe860707a5))))) (q (q (q (q (w 0x1e4c2708131169a 0x3ac2c080a51b06 0x204c00d8403007a 0x1ee119807b046a) (w 0x1ec01e80df0035 0xf66a3830a8037 0x1b1c21383d111f1 0x179c6a58d6d1c1a)) (q (w 0x1fcc2df8c17011a 0x1fd440085850802 0x20bc055823680f7 0xa743a686c71a8a) (w 0x40c17b8001052e 0x1fd403d87d30f32 0x1fcc3fb878d1002 0x16fc2028c1713a6))) (q (q (w 0x10041ff856f0bfa 0xc2a03dc01b0b0a 0xabc140827516a2 0x18fc057835d0b1e) (w 0x109c366855d0d4a 0x3ae113811f1d7e 0x352c1ec83ef0d8d 0x3ac424883d011a)) (q (w 0x305c4e985e71ada 0x1614200856f0b7e 0x2c440798b5e81d7 0x197a079c585182e) (w 0x35b2079c0f307aa 0x1fa43ed80f30686 0x3ac2c284010b7e 0x83c1e68c3881d7)))) (q (q (q (w 0x1a5c3658aa1098e 0x274c113811f06ba 0x3ce15a85850ade 0x78c0f3860116f1) (w 0x230c1ae835705aa 0xa5c34086910d8e 0x210c37782f70d3a 0x3cc3cd883f1092)) (q (w 0x100403d80eb056a 0x16fc4e98c17044e 0x2f6a03dc01b0b0a 0xcda075c07b0036) (w 0x161c04641038036 0x1ec00d81030263 0x1ec00d80e716de 0xd740f1875082cb))) (q (q (w 0x65e34086911186 0x11c02580ad02c5 0x7dc32f840907a6 0xd6c3ae804787aa) (w 0x68608f838f06e2 0x6842bf80470eb5 0x47c1c7837106b6 0x2f9c1a38d6d17ce)) (q (w 0x59403d801b0206 0x1ec00d80e701d6 0x100c60889b8808f 0x310412284f703fa) (w 0x40c201801b03fa 0x1ec073807b008e 0x84c01e40478036 0x29b405784c70436)))))) (q (q (q (q (q (w 0x35b423e84271c5e 0x23444685e70012 0x1a441a5403d823e 0xaa433f407b8d02) (w 0x2d84140827b044e 0x2e5463c40eb86ee 0x1a4447b893308aa 0x5961bb869d0d3e)) (q (w 0x594075855f05ad 0x21fc424867d023e 0x160c05284011002 0x2eaa075c01b10e2) (w 0x17c20d0cd6d1c1a 0x140c36b888f157a 0x121430886350ad2 0x7ce2668c33090e))) (q (q (w 0x151c2d2841d0519 0x23b444785030be2 0xa040f9871d0e36 0x133461984850b06) (w 0x23b431a850283e7 0xeb434f86a31266 0xdfc242848703e6 0x1e644c18c3306fa)) (q (w 0x1fdc26681a10bce 0x7ce3fd85ad0f1a 0x7cc0fbc4010fe5 0x156400d880303e7) (w 0x2312107c04701d6 0x212c2f38d6d01da 0x80c3a8421399ca 0x1a2431f88c309ca)))) (q (q (q (w 0xe3c1ba8373056a 0x80c3668aa08407 0x65c34e42378ab2 0x34320cbc317075a) (w 0x13c40e5820107be 0x13242d285f5090e 0x80c11b870f0996 0xdcc1ba81970502)) (q (w 0x1fac15a8317071e 0x160c052821301ca 0x21cc67288690f66 0x3ac2ac801b1096) (w 0x2aaa072c20f008e 0xc2c24f80ab05ce 0x22341ff892d05a2 0x131c2c180d5014a))) (q (q (w 0x238442182e3061a 0x35b423e82070216 0x1c0048dc50bce 0x6e206ac377011a) (w 0x1041248aa50646 0x2b140b289830fbe 0x47c26688f305c2 0x128a020c3770b5a)) (q (w 0x36040e7869d0a66 0x16b442187db062e 0x36d4020419786ee 0x59c07280d5032e) (w 0x11c07585590036 0x202020c401041e 0x16b456282270856 0x3afa040c0a506ee))))) (q (q (q (q (w 0x3565b0869d11ee 0x1e8406580a103d5 0x101406a828119d6 0xc943ab80d31ada) (w 0x29417087dd061a 0x213c2c1883d03ae 0x1fd442a88570036 0x16c2065c0470082)) (q (w 0x184c2f882510a8a 0x1a843488933111e 0x32c5ae869d0d3e 0x75c04084d1099e) (w 0x21542d68559107a 0x1fd4023885706ee 0x6c020884f0b06 0x11c44080418802))) (q (q (w 0x10419b40478036 0x13dc05240cb8036 0x30412a82b081a7 0x1a7c08d811707da) (w 0x73c08589ef1306 0xad418b8d8105c2 0x32c2d6813116de 0x1045ed804706ee)) (q (w 0x6c02080e70036 0x17542fe80fc8083 0x6c0208337008f 0x130c3ad40cb90fe) (w 0x11e023804081cb 0x2cc058805908a1 0x72c318828d06a6 0x35b420086688163)))) (q (q (q (w 0x33d2059c4c30bce 0x2cc3f54097812e 0x59c32a8681012e 0x18ea04bc4c31006) (w 0x25c34e83ad0502 0x2942618763064a 0x6c02388730b06 0x392023c0410196)) (q (w 0x108416940979cf6 0x45408f846717ce 0x2c3452580b71246 0x13d428484751802) (w 0x12946b687bb0167 0x13d4284821f091e 0x32c020801b17b6 0x6c0238881008e))) (q (q (w 0x2de06a8964808f 0x28ac30985970975 0x32e349894f1266 0xa2406586570161) (w 0x163c0d485690e82 0x47c05b828100f2 0xc7419084011092 0xddc3d788650ab2)) (q (w 0x2c63b083c50fd2 0x212408f89d512c9 0x2d7434e86550802 0x1d841e287e90162) (w 0x160c0208801008e 0x104261801b10e2 0x131c35a8d6c8163 0x24cc447861109ba))))))) (q (q (q (q (q (q (w 0x61205bc69f0d42 0x1ad42008d6d1846 0x19744998611098e 0x150c2f8870f0e0e) (w 0x2dc1d682810b22 0x356c3a685f90ad2 0x19fa05bc5ad0c16 0x130c05b40cb884e)) (q (w 0x11c058804102ce 0x47c2638080816f 0x100423a87550a12 0xc943ad858306f2) (w 0x94408f84d68103 0x223c2f883ed0b62 0x148420786911266 0x1a7434f86a1088a))) (q (q (w 0x42c5ae89831302 0x16b42ac84fd0102 0x1e5c1bc408186ee 0x2dc261808081ab) (w 0x11c020801b0162 0xbe2058c1030103 0x1a945b082811946 0x131c53086990e3e)) (q (w 0xddc68280a501aa 0x6c04080b117b6 0x106023860b0082 0x1f5401e80fd1015) (w 0x10042fe880901e6 0x39bc1ff85bf1196 0x205c3f6801b0b0a 0x106a01ec0411032)))) (q (q (q (w 0x134c2d240478802 0x6c0238e6e8103 0xf1c1ae40b18082 0x184438f863f07be) (w 0xf9c31a40b7899a 0x1b4a075c5030a02 0xf9c2d840f38aa6 0x3cc2818501081a)) (q (w 0x29c1bd8425016e 0x179c3ea82b5139a 0x1fb426682071ada 0x160c052857f0b5a) (w 0xf40588de31022 0x6c0208e6f102e 0x32c53784ba814f 0x11c40b803d0b5a))) (q (q (w 0x2c6020801b1cde 0x11d428484c71541 0x19644a7888f0bde 0x17ba05bc5ad0cae) (w 0x223c3a785f101e2 0x32c25d86c90986 0x2c429780b702d2 0x205c01e85ad0fda)) (q (w 0x29c40580471022 0xf6020801b1cde 0xd6c058c4c30e9d 0x205c3f6803d0faa) (w 0x39bc053880b008e 0x39bc6f180410036 0x230a01ec01b0082 0x394427404183c6))))) (q (q (q (q (w 0x236c1f98c38808f 0x203c05240a78ade 0x32e2618230816f 0xc02072cb910e15) (w 0x18c2078ce8105b2 0x30421480830082 0x10608e811901e2 0x96c17b82970c85)) (q (w 0x2945ed803d1882 0x20e00d87fb0b06 0xea4552837f0081 0x1d32020c6a30d0e) (w 0x35b40ed84c30aaa 0x10454f88ed00d6 0x1f4c3c687f70fe6 0x100440087fb095e))) (q (q (w 0x1954065404197b6 0x1ac6b6820d119a 0x12bc3cc80410fa6 0xf404188031002) (w 0x6c5ed81f70036 0x96c41d8cca8083 0xcdc2c180a51196 0x358a041c87110fe)) (q (w 0x36bc369837118f6 0xf403540c18caa 0xbdc14b8e048197 0x3792078c11f04b6) (w 0x2b4a081c25b1076 0x34fc377411988fa 0x3c408181190fba 0xf402084af0ade)))) (q (q (q (w 0x3c60658d6d1882 0x86423e831702dd 0x3c40738be716de 0x12bc0b380cb1ada) (w 0x3c600d803d0082 0x262c45a811f0181 0x15bc3f18843109e 0x3c40528d050b06)) (q (w 0x6c01e8041095e 0x236c1fb86b28183 0x15bc078c4ed01fa 0x87c2478ae88207) (w 0x13d4081850907e2 0x20c01e801b0182 0x35b2060c01b007a 0x212c672806b0496))) (q (q (w 0x8740374103895e 0xf406084af0206 0x10842d585dc80df 0xae44ed85f30596) (w 0x2f54263870f0b52 0x35b410c847d008a 0x4c45b7806b062e 0x129404b404582ce)) (q (w 0xdb46b683fd0166 0x91402280e700d6 0x100c20081fd1882 0x1bc00d80410106) (w 0x10044404045807a 0x11600d806f008a 0x12bc3f480c51499 0x212427980cb1ada)))))) (q (q (q (q (q (w 0x104022860b007a 0x20e2c1880680df 0xc5c3ed84cd14d5 0x36e412b40b388fa) (w 0x11f4059814b0fb6 0x1f7449a83648167 0x1bc25780b3107a 0x35b40208045007a)) (q (w 0x130c3b0406f8196 0x1fa408f845d0167 0x1f3a060c3771092 0x130c2b041038986) (w 0x40e0b381030c1a 0x130c34e833f0ea9 0x35b408187db1b02 0xf425780c100d6))) (q (q (w 0x10040378041008a 0x114305801b01ca 0x35b423e8a828083 0xf425787d50196) (w 0x116020841b102e 0x15bc02280f11015 0x10400d803d1032 0x1ac1268d6c808b)) (q (w 0x1fb426684af0faa 0x11d4541406f9012 0x253c25c84c70a12 0x35b43ea88b30cae) (w 0x1bc405806b095e 0x202440b87ed008a 0x39bc01e80410836 0x39bc200801b0082)))) (q (q (q (w 0x1da201ec01b0082 0x29414e807315ea 0x35c48188bd0b06 0x4c0bb801b02ce) (w 0x1b546a84041807a 0x5e2022c167083e 0x194a037c1770dce 0x29403781670daa)) (q (w 0x59c02080450b06 0x14d2020c03d0036 0x85c40540458546 0xa7424f807900e6) (w 0x20442c18653014a 0xf40bb8041102e 0xbda00dc1670036 0xf64e98df504a6))) (q (q (w 0x54020c09117fd 0x1f72037c401065a 0x25b2048c32d01f2 0x24e4089406d80da) (w 0x77c39082048183 0x31420180c11372 0x1bc6b6806d0122 0x30423a81048183)) (q (w 0x8cc200806f00da 0x100c29e89b880db 0x10043fe8bff0536 0x322a036c5e300da) (w 0x16b4424406f88b6 0x2312060c59b1096 0xcb449787db1b8e 0x442065cd6d09fa))))) (q (q (q (q (w 0x11f422d87550636 0xa6c1758e07023e 0x1cca078c0c5065a 0xc1407cc687153e) (w 0xad4062816704e6 0x2e3c1aa85248207 0x82c67780550b7e 0x40c30f847d084e)) (q (w 0x3c40528bff002a 0x31427e8167065a 0x3c66b6806d0196 0x190c58880410ff9) (w 0x226402a84c71c72 0x3c43f9810d0336 0xcb46b680cb018a 0x266a020c4fd00da))) (q (q (w 0x32e2d6831b1666 0x10611985e30081 0x131c0d88adf0e95 0x178c284850f1ada) (w 0x1fa43ee87db1b8e 0x1cc2078c32d010e 0x47c16d8e3b0daa 0x1ff443b8845056a)) (q (w 0x59c5ff80a512da 0x4160d58b428207 0x183c42b4111907a 0x1bdc2848a0517f6) (w 0x11d432b84c70d26 0x109c10888b319de 0x4460628111023e 0xaac2cd8ad51c61)))) (q (q (q (w 0x37e431182f70b56 0x15bc5c785bf0a26 0x40c05280c50222 0x1b402080f1056a) (w 0x1b54697411186b2 0x109c40182850e9a 0x14ec58841138fe6 0x1542b786431422)) (q (w 0x178c71c8d6d0226 0x40c08888010fea 0x104036816701e2 0x582078c233014a) (w 0x120c18d8cf50d12 0x2d6c06284c30eaa 0x381c0eb811f0356 0x2441ac80c505d6))) (q (q (w 0x3c414d806d0082 0x1fd40d5807880db 0x3c4020829b00da 0x1faa020c5d70466) (w 0x1b63ee87db13f2 0xa6414782930199 0x2460bb83bf052a 0x385c066829916f9)) (q (w 0x3360bb89291716 0x3c65ff805112d9 0x9c2081c0410802 0x812088c6830d26) (w 0x11c2088c11104e6 0x75c7028e291c1e 0x44e0bb8167023e 0xad4009811103f5)))))))) (q (q (q (q (q (q (q (w 0x44c088c32d006e 0x373c155858f0ae6 0x40c02080f1014a 0x33c0eb81108227) (w 0x44c08180a50082 0x33c41cb8b7c8207 0x1a0c3498357044e 0x28e4186837119ea)) (q (w 0x40c14d8091077a 0x3140bb8167056a 0x4c0fd832d006e 0x175c70640918082) (w 0x1c242d68b988207 0x150c3f988011006 0x2cbc2008a5505ee 0x1cb4155810301e2))) (q (q (w 0x1fd41998181019a 0x4c0fd81670122 0x5dc5a140918082 0x1060488041019b) (w 0x8ca028c05110a1 0x5442840418082 0x2ffc14d8052802b 0x18bc6194053802a)) (q (w 0x100444e409191c2 0x34aa081c0a50b06 0x68c5c5843f12ae 0x29405a85830eb6) (w 0x5a2088c041034e 0xad408181111b5a 0x1040d380a500a6 0x36ea088c06b0207)))) (q (q (q (w 0x131c26688730736 0x210c14f8871049a 0x160c0888d6d0802 0x29402980410206) (w 0x69c052825f034e 0x39a029c041065a 0x10040eb41038082 0x1d5a081c0530206)) (q (w 0xa6c17580b508b6 0x40c029832d0fba 0x104029884f0ab6 0x1f740378a828223) (w 0xa7c0358d6d065a 0x156c088810300a6 0x14e0208053109e 0x1cc1f9802f07c5))) (q (q (w 0x23ac39d82ab165e 0x2942c1801302ee 0x1040b38181006a 0xd42ad405380a6) (w 0x104029884f006b 0x10401a87fa80a7 0x298201ac10500a6 0x2b2c6f4404187ee)) (q (w 0x8543634053818e 0x9f44e4844b1472 0x1d52037c2650532 0x27c50140738392) (w 0x1e8204fc1711162 0x40e45d8a671a52 0x5c403f8049013d 0x22c42f68bec8223))))) (q (q (q (q (w 0x9744578df88227 0x74c01e830718ee 0x4c65ff8014823b 0x59e2008161813e) (w 0x38e414d8c970779 0x5be00a83fb17fe 0x100c0b380350802 0x61614d87668303)) (q (w 0xfe20cbc3b10b7e 0x178c6fc8d6d056e 0x1ddc0cb8585171e 0xec43c1856f0eea) (w 0x614131419b806a 0x61601a80550336 0x1e0c70b8aef0e89 0xc343678c2b06e2))) (q (q (w 0xa6c1df8a39077a 0x1df42c180a5192a 0x178c1038d6c8337 0x1e0a0d3c0350eea) (w 0x66c0d381b18bae 0x29420cdc0350f0a 0xdc411082770ad2 0xef46b687831856)) (q (w 0x1ac14f83bf1472 0x66c1318c950536 0x6040c28785122e 0xd40b780350eee) (w 0xf8402486aa82df 0x1612024c171029a 0x4740a6c1970a6e 0x299c0b0411d80aa)))) (q (q (q (w 0x4760b7811d02c3 0x44c14d8c6502e5 0x34a43614185865a 0xd34176419b9176) (w 0x69e0c280a50b06 0xfe14d8929007d 0x6e653388b111fd 0x22c436d82070f39)) (q (w 0x6040dc8d6d14ce 0x1d5a0dcc16f0bc6 0x215421382850206 0x6e4081c83d10ae) (w 0x8cc2f18d6d0bae 0x5bc0c0811d034e 0x5bc0b0816f069a 0x1dac2018166823b))) (q (q (w 0x586196811d006a 0x1dac0b3c1850ab5 0x2dbc19687e3006a 0x5320b7c11d065a) (w 0x2efc4ec414d92b2 0x1f740a687eb099a 0x178c6b681610fb6 0x4c40b7832d023a)) (q (w 0x5bc119816f007e 0x47602a8196807f 0x37e4292872718ed 0x47602a8b8f023a) (w 0x302075c48501d5 0x221a060c2b51bd2 0x74c05241318bc6 0x1bd20a6c77d0b06)))))) (q (q (q (q (q (w 0xf42d586d30a26 0x74c63b84c70a02 0x35b41ca8b1108fa 0x2e3c2f182b51856) (w 0x1546e4814d193e 0x245a0a6c0350eda 0x267425680910802 0x39aa048c7850f06)) (q (w 0x24436789470726 0xa6c0a6803f0346 0x1df42c180a5192a 0x643ba4091806a) (w 0x68c3a285610802 0x35b423e8035065a 0x244035829f0f06 0x32a00cc035007e))) (q (q (w 0x327c3c287831af2 0xcb40d185d70e8a 0x640a6876d007e 0x14cc5fe4019806a) (w 0x21cc43f831b0bea 0x223c36e86890ec6 0x64400c40918dae 0x12a44254019807e)) (q (w 0xd41fd40cb8ec6 0x53601f81910032 0x32420b0cbeb0149 0x181469e41318262) (w 0x545ff829b029a 0xaf42f840198032 0x53615a85ad17fa 0xfc00c81910eed)))) (q (q (q (w 0x15b43a44019806a 0x14242a88a6082df 0x2920c0c7c90e32 0x7d405241858476) (w 0x69e1328242832f 0x2920dcc2390149 0x2fb405241cf9772 0x76e62080a483a7)) (q (w 0x2920f5cc670149 0x32ac05241f5982e 0x80e66180a483fb 0x292105ccc90149) (w 0x3404052420d92ba 0x84613285be841f 0x292109cc290149 0x99401e42158582))) (q (q (w 0x70e0e180a4807b 0x29210bc5c30149 0x318c05242198b9a 0x88636380a4843b) (w 0x292118c6cf0149 0x352c0524237875e 0x8ee62c80a48473 0x292121c6e90149)) (q (w 0x1ca405242499606 0x94630a80a4849b 0x292051c2650145 0x2394052407f80fe) (w 0x95651080a484a7 0x29212bc48d0149 0x55c052425d868a 0x98e44d80a482af))))) (q (q (q (q (w 0x292138c5e10149 0x1d405242759d22 0x9de2f680a480eb 0x29213dc5e90149) (w 0xcc4052427d9406 0x4d609a80a4851b 0x29204cc0990149 0x86c052418f831e)) (q (w 0x9fe13f80a48437 0x292147c2910149 0x99407842919ce6 0x6b613281ac81e3) (w 0x29204fc09f0149 0x44c05242659b06 0x44608880a48227 0x292037c06f0149))) (q (q (w 0x2a405240498092 0xa561c680a48153 0x29203dc07b0149 0x4c0fd40a58516) (w 0x160c03780ce83f7 0x1ddc00c877d02ee 0x1be01a83fb006a 0x1bc00c817702cd)) (q (w 0x213c0cd801682cf 0x5dc202815102ce 0x1ba00bc06f0032 0xcb400c81770222) (w 0x5c00a8581002e 0x1f409a8744802f 0x1be00c80350eee 0x5dc00b832d0091)))) (q (q (q (w 0x1c3c2f940498032 0x124037411182ae 0x2c946e78c968093 0x1ddc00c8177019e) (w 0x33a037c035002e 0x7ec081817702a2 0x5c00c8177023a 0x1bc00b82330802)) (q (w 0x12407880170bae 0x37a428b40178032 0x64401f40198a26 0xcb401a876b006e) (w 0x4a404f4017802e 0x41400b403582e2 0xdd409081ca802f 0xd7416a81e703c6))) (q (q (w 0x1a440f58bfd06ae 0x1bbc34e82f70d02 0x100414a8775117a 0x15bc3b787790eca) (w 0x8442b38227056a 0x1df43c1876d0b0a 0xbec00b801b1af6 0x7ac17b403f8ade)) (q (w 0x1df401f858304b6 0x7ea01fc0170036 0x1dd448b8983070e 0x1004024c78506ee) (w 0xfc3b7876d133a 0x6c3c182fb1af6 0x1ac3b9406f802e 0x27e3b783770d7a))))))) (q (q (q (q (q (q (w 0xc470e8af503fd 0x5dc45e8583051e 0x245c5478745013e 0x1df43c187770802) (w 0x1dbc3b6878506ee 0xfc03780170036 0x634092403f85f6 0x33d46c5807a80df)) (q (w 0x44c45d8094813f 0x35340e94103827e 0x5dc0c4822f1176 0x47600b8dee8227) (w 0x6343a787cf1ad1 0x48626682fb0b5a 0x14cc0e4806f0e9d 0x49600b85830bea))) (q (q (w 0x223c092806f0f9d 0x358c36e86d70d12 0x484035801f08fa 0x4fc09d8809099a) (w 0x204401f82fb0b06 0x5c05388191016 0x17d420e85a48243 0x38443a185af0a0a)) (q (w 0x1c1403780391a66 0x1ec1ba83730da6 0x36c0ba8115071e 0xad43d9831705f6) (w 0x4246b140399006 0x1d8c04880b9063e 0xe400f80ed00de 0x21cc401831705f6)))) (q (q (q (w 0x100407a884a8073 0x7c076806f0ec6 0xc5c053803900d6 0xbec01f82770242) (w 0x156400b81f28073 0x1d3407a87f280f7 0x7c3f8806f0802 0x48418b807b00d6)) (q (w 0x1ee01c82fb007e 0x5342008c3d1085 0x14cc03940918b5a 0x10040a5884300de) (w 0x1ac00f847d1bbe 0x25d4499888f0122 0x1a7434f86a10d02 0xe403d8d8106ee))) (q (q (w 0x48418b803f05f6 0x10040a588428073 0x160c048898b08fa 0x1a044ba8933111e) (w 0xddc34e869f0d42 0xe46308e7d1b02 0xe60908317014e 0x1ce0e485331561)) (q (w 0x7c03787571912 0x223c2c1814d00d6 0x1a74350868112ea 0x213c42b8d8106ee) (w 0x48418b80390fea 0xe6053803f05f6 0xfc00b8177027d 0x9dc089407b8072))))) (q (q (q (q (w 0x5f445d85748123 0x6241178177019e 0xfc01c807b0122 0x35343d0407b85f6) (w 0x8f206dc1771176 0xc40b88bd90056 0x9dc06d80951bba 0x160c405817705f6)) (q (w 0x5c01c807b109e 0x45416b4039807e 0x1a74348817500d6 0x205c43f83770752) (w 0x26f203dc277177a 0x7c03d809580de 0x29c40088550122 0xe440b82fb007e))) (q (q (w 0x1bc645407b802e 0x23b42008849044a 0xddc42a83a90d46 0x24403d809510fe) (w 0x200442a803f05f6 0x5c01c8817014e 0xe601c88710b06 0x130c3a28e8f00e5)) (q (w 0x223c0a6806b003e 0x1a74350868112ea 0x29c3c283771b02 0x1dbc3be876d0072) (w 0xbec00b801b1af6 0x130c0188448807f 0x5dc039c76f00f2 0x5c00d8039007e)))) (q (q (q (w 0x5c00d877d0b06 0xaec261802c807f 0x1e4a016c50b0326 0x1ee45d81870192) (w 0xaec26189e9003d 0x1ac00f40918326 0x3d60c98b428193 0xe201fc039007e)) (q (w 0x5c00d878301ea 0x14742cd4039807e 0x24045a7403f8a46 0x33640c588bb0e5a) (w 0x5dc00b87f50fda 0x5dc33d87168243 0x4a60c98636824b 0x26209ac3ff0b4d))) (q (q (w 0x176401c4099862a 0x52e5c483d2827f 0x3a9402b82f502c5 0x2ac2a8807509f6) (w 0xd24321833d0296 0x11d47208ae7022a 0x1fcc0e684cd084e 0x200c3fa81f50802)) (q (w 0xe41ff8585026a 0x3143fd8583080a 0x1db409f82fb003e 0x16c43488e4680eb) (w 0x339421386ae8157 0x20220a5c7851096 0x2be20a6c80b13f2 0xffc3aa80ad0c52)))))) (q (q (q (q (q (w 0x27bc18683c5079a 0x2b617d801f018a 0x54645988fd08a9 0xad4062814d015a) (w 0x1902056c2fb003e 0x12d20abc5670ad2 0x89c1ab86970d96 0xddc213816382ae)) (q (w 0x1dbc3bb8c750eea 0xad42c28135015a 0x532056c2fb003e 0x7620a6c76f018a) (w 0x75c00e879b107e 0x245c08d811f022e 0x2d8450a81c70d3a 0xa042b4814d06ee))) (q (q (w 0xf4c2fd83e5181e 0x5c200814b015a 0xffc03a82b5026a 0xbec09f801f0072) (w 0x18a42b08898803b 0x73203ac01f08ea 0x7c3a68e410172 0x100403787f505f6)) (q (w 0xe42ec8135003a 0xc5405c87b0815b 0x45e06587630d82 0x5c40c885700de) (w 0x1bc72c411b856a 0x46c00b8809175a 0xbec2ec801f015a 0xe409a801d0802)))) (q (q (q (w 0x27a423f8898823f 0x58a09fc06f0e9e 0x109c266813f06ee 0x2eb40378bde829b) (w 0x46c08f814d1016 0x176400f80ad056a 0x7420082fb002e 0x7601c8585026a)) (q (w 0x15a431f8d0b1125 0x257c25a86410d9a 0xddc42185eb1346 0x13343fd80171022) (w 0x213c4398843056a 0x742c18e1f0ff6 0xe414f8039026a 0x5dc08188bc803b))) (q (q (w 0x160c06b40ad8152 0x31fa08dc0170207 0x5f469586c3005e 0x204411783ff1982) (w 0x33c2c1807d1b0a 0x2b408d840502ee 0x7400b82fb0072 0xbec00e80ad1a92)) (q (w 0x1b04235401d802e 0x130c3a68bc50132 0x1db43f980c5084e 0x7c1a480170fda) (w 0x2cfa017c2fb0bb2 0x2663b78809018a 0x1ae460781010e05 0x7c01780990296))))) (q (q (q (q (w 0x5dc2d382fb0bb2 0x171428484c70e92 0xe400e840107fe 0x7401c8129002e) (w 0x2042017c039053e 0x39f463085830106 0x100401c8135002e 0x5dc0b7402f805e)) (q (w 0x20c094802e8107 0x94a00ec039003a 0xdc463b402f832a 0xc5405c89ee8073) (w 0x2660c6819a8107 0x3aba056c13b0edd 0x63403d4101980e 0x33b208dc0d100f7))) (q (q (w 0xa04356411f88da 0x4ee7538bd9044e 0x1263c1899d0091 0x15bc2f18119003d) (w 0x1e142b781188297 0x27846ff847d0216 0x1ddc3b782fb0f06 0x15402781ee829b)) (q (w 0x26741bb8110809f 0x11f4018804f0f0a 0x5340fd88bd051e 0xbec3c189e10eee) (w 0xa440f741118ede 0x2aa0a6c05509ea 0x1a74222848b081e 0xddc08589811306)))) (q (q (q (w 0x5343c2899d1b02 0x1e0c2ac84c30e8a 0x57455b40ab856a 0x130c00981770892) (w 0x1dbc08880ab029b 0xbec3c189e10eda 0x2ae00b801d046a 0x2402088c2fb0295)) (q (w 0x52e0c6897d1176 0xbfc0aec4cd03ed 0x158a0a5c7f50296 0x1fd40a5801f02ba) (w 0x5c17d87991002 0x1e6408888030b5a 0xbec3fa88010fda 0x31da0a5c017003a))) (q (q (w 0x2c441ce84c71616 0xa442f18c2f003e 0x27a20b1c2fb00aa 0x1a242038cf500f6) (w 0x17cc266870f1012 0x7c2d6847d0ac6 0xbec0b185e31032 0x1ec08d87ce80f7)) (q (w 0x74405881705f6 0x1ee055814b002e 0x44405283d70cbd 0x353447f40a5862e) (w 0x4460c680d11176 0x42c0888401022d 0x44618b82b508fa 0x215c6c08b6d0215))))))))) (q (q (q (q (q (q (q (q (w 0x2942f1801f0222 0x7418b82b505f6 0x29603d80ab0296 0xa4466583d707dd) (w 0x77c09d411180aa 0x2d7434e868117fa 0x45e43f8377056a 0x22ec5f489410db5)) (q (w 0x45c4de818d01a2 0x52c03d80a50222 0x202a03dc0ab003a 0x87411e40a5838a) (w 0x39840188ddd02e2 0x299c052811301b6 0x7400b807b02ee 0x2e7c3f9407b8156))) (q (q (w 0x1d34258801f0b5a 0xb426182bb1006 0x1ec05582fb0326 0x28dc40440db9002) (w 0x205c04888190e9e 0x2e408f40918f9e 0x27ba088c36b1096 0x64c08882e116f6)) (q (w 0x21fc04187608227 0x12c400f80910226 0xb426182bb0f9e 0x2362016c2fb0326) (w 0x30bc2418b11028a 0x182c17d874f13d2 0xb406d409180aa 0x33403d80ab002e)))) (q (q (q (w 0x2c1434e402d80f6 0x77413582ee80f7 0xeb41b98ad70cce 0x1564213807b0742) (w 0x231a03dc3170a5a 0x1a94344863f04ce 0x2c4461740ab86ee 0x276426380551076)) (q (w 0x60c00b84011012 0x81c6f140db803a 0x178c00f80db1032 0x7440b82fb1016) (w 0x1f3c04840db802e 0x205c17d83831076 0x2e7c058409189fa 0x20642d684011012))) (q (q (w 0x36c2f1801f0122 0xbec3f688170ede 0x24600b801d046a 0x178c200816b0fe5) (w 0x30ca058c017007a 0x2c440185ad02ba 0x20043cc87f5021a 0xe41ab40b1802e)) (q (w 0x230c2cd826f0b56 0x1a74340869112ea 0xa8201cc2b50dde 0x21246f486fd0d4a) (w 0xe42f18401003e 0x2c4048803d0a26 0x36e17d801d005a 0x3b403d84011095))))) (q (q (q (q (w 0xbec00f87b310d2 0x118437e89b080f7 0x1ec08589ef0156 0xbec18b85e3003e) (w 0x1ee01682b5003a 0x1bf4348804300a5 0x27bc055869d017e 0x14e1bb82b516ba)) (q (w 0x18e456b856b1429 0x1b8c372866709e2 0x2d843158502817f 0x25d435288ed0e2a) (w 0x77406086fd0df6 0x14c189830f017e 0x13cc4ec847708f6 0x178c00f84011092))) (q (q (w 0x1ebc432885510fe 0xbec05880db00f6 0x24400e852d0ab2 0x6740514053805a) (w 0x12946cd407b96b6 0xa142fc874d0ae2 0x109c03d88030b5a 0x178c200801f0fe6)) (q (w 0x7411a82fb0eda 0xc5c029802d002e 0x144c01c40b18122 0xc5c0884039807a) (w 0x3542638982817f 0x7c05f85ad06ee 0x2c401c85e30802 0xb400e82fb062e)))) (q (q (q (w 0x2ca01cc0530122 0x1ec00f887f0106 0xe440087830bc6 0x8d417d809100a6) (w 0xe60168017003a 0x5c06e81c50fe9 0x20e052876e80a7 0x13e45e8dcf009d)) (q (w 0xbbc135832b074d 0x1a9449a8401107a 0x100441e80190dfa 0x144c041804f038a) (w 0x14c0fd802d007a 0x7400b82350072 0x1004024401985f6 0x3acc200883c8093))) (q (q (w 0x71442b80ab0dfa 0x20c0fd83170092 0xe401680530032 0x6600b801d046a) (w 0x643c181c510a9 0xe400b801d046a 0xb638487048033 0x2d0c00c40498be6)) (q (w 0x74119803902ee 0x642eb801c8033 0x5c09080dc8033 0x5c00d899c803b) (w 0x13e03781008073 0x14e18a80b90289 0x57c22980a10879 0x9f2041c4eb1cca)))))) (q (q (q (q (q (w 0x5cc0b880af143a 0xd2048c1770032 0x9f40ba40a58326 0x7c4f481448157) (w 0x202408d87cf0bc6 0xbec7378183015a 0x6c3b788170fda 0x5c4058019002e)) (q (w 0x2ce1198e6e8163 0x2c600b80190162 0x39bc2f1861d003d 0x6417d83830e9e) (w 0x6c3b788170fda 0x6405980b1002e 0xfbc61740b1802e 0x77c74d8d568167))) (q (q (w 0x13c00c8c4d048a 0x178c00f80bf8172 0x745ed806f0e9a 0x64058805505f6) (w 0x30600b801b0eda 0x392400f833f1801 0xe0c2f181770e9a 0x1db40608bdb16b6)) (q (w 0x5c00d82fb1002 0x1ac2060c0190162 0x642018265065e 0x22206dc0170036) (w 0x35ec5ec81df01f2 0x1e0c2f1801f0306 0x641fd80db05f6 0x1cca044c0170036)))) (q (q (q (w 0xa041d6869d1246 0x2a445e80db0112 0xfec2f18183003e 0xbec3bb8d7b0f06) (w 0x6405880170036 0x342398eae8113 0x6417d8d57048a 0x1a0404f400d80aa)) (q (w 0x3204fc317056a 0x1a741d6828100de 0x2c419b8317013e 0x3604480c10032) (w 0xa046ab804f0489 0x178c04f869d075a 0xc5c00c805505f6 0x3404480c10162))) (q (q (w 0x1bc05f8760809f 0x3402785e3003e 0x224058805505f6 0x6fc06880e8801b) (w 0x5c4047827d004e 0x340bb801302e6 0x3600c82fb0112 0x1d142b0861b1801)) (q (w 0x11d45698577094a 0x2c41fd85e305e2 0x35ec00680c10032 0x5c00d878305f6) (w 0x292027c00d0d52 0x36027800d0032 0x6417d8e2d00fd 0x36006823300aa))))) (q (q (q (q (w 0x5c00d80190c05 0x4b4041404f801a 0x1d741b88845031a 0x7c05c8db113b2) (w 0xbec070808b0bc6 0x60c43b89a70466 0x16044b587fd10ee 0x2c400c80171a0a)) (q (w 0x64078804f001a 0x2e74027400d801a 0x34404c400d801a 0x7c24d875c809f) (w 0xbec67a8889016a 0x5c7378065056a 0x3414054873d17b6 0x15fc14f809b08ea))) (q (q (w 0xbec006801904b2 0x77c05780aa80cb 0x1fe00c8bfd19ea 0x1a741d6828104c5) (w 0x194120807f0d02 0x341400b8e6f00aa 0x3400c829f17b6 0x15dc5d0406585f6)) (q (w 0xc543ae862900ff 0x39c2bf809b00ca 0x6400b8e6f04b2 0x175c0064065801a) (w 0x1d72032c0650113 0x129c5f3801f00a6 0x3f423a87c9092a 0x39bc12c8bdb0afe)))) (q (q (q (w 0x3400c82fb002e 0x175c006829f00ca 0x15fc12c4053801a 0x14c006801900a2) (w 0x224029817716b6 0xfec18b8bac801b 0x34440801b066e 0x645ed80171cde)) (q (w 0x23545e98bfc80a7 0x2eb434e83fb0d02 0x344408d0516ba 0x2f6c15a80171cde) (w 0x81470540658032 0xbec5b0869d0d02 0x23e02c81bc8113 0x1a441ab822703c9))) (q (q (w 0x23c5b080890d3a 0x21743d3886d0e7a 0x22615a83771a0a 0xddc11582890ac9) (w 0xc144938352811f 0x23c31881e90ee2 0x15fc3d188590e76 0xc3c15a8d050112)) (q (w 0x1bc3ae40898626 0x19404483fb062a 0x2f6c02982fb0152 0x3444080171cde) (w 0x1d6a047c0191a0a 0xfec047857f009e 0x2a403283150112 0x39bc6828bdb00a6))))))) (q (q (q (q (q (q (w 0xbec00b888101ce 0x1d6a027c019001a 0x6240678e67005e 0x3c40738e6f0afe) (w 0x6400b804f00a2 0xbec0a88e0a809f 0x19405283fa80cb 0x2204029818117ce)) (q (w 0x341400b8e6f001a 0x13c00c8bdb056a 0x171a027c04f019a 0xbc0d2405387fa) (w 0x1960488317137a 0x392018c03100f1 0x13c14f8019001a 0x19600b8064809f))) (q (q (w 0x4fa03cca070785 0x178c404801f099a 0x1dbc4058581015a 0x6417d88131032) (w 0x5c00d804f001a 0x1d344a485548113 0x1bc2d68c33003e 0x1db42c0810d0bc6)) (q (w 0x200c40087990fea 0x13c00682fb0ffa 0x22400c80170036 0x1d8c05c8108811f) (w 0x1bc3698b931ac6 0x178c18b809f003e 0xbec42b887f0f0a 0x2662f1804e8123)))) (q (q (q (w 0x260420784810109 0x16b434c810b1362 0x10c01f81b7045a 0x24cc5fe8a0506ae) (w 0x31c340869112ea 0x2d744f7869d0d3e 0xad400b801b0032 0x2546bd403f86ee)) (q (w 0x24404c801f007e 0x6c027800d05f6 0xfe0478089002e 0x21dc4d381830215) (w 0xfc2c0896b10f2 0x6400b8089011e 0x1d3a01fc04f001a 0x202c03e80cf005e))) (q (q (w 0xd4019402f8ede 0x3c40bb800d002e 0x2a445e40438032 0x45404e407d81e2) (w 0x1f403281710d06 0x74017804306ee 0xbec01f817701e2 0x7600b801b0032)) (q (w 0xbe0558c071899 0x76027801d0465 0x5c00d80a50ed9 0x1e1201fc019003a) (w 0x6c0068019014a 0x352021c01d002e 0x2943c1876f0ef6 0x345a6803f0086))))) (q (q (q (q (w 0x64027801b003a 0x8cc027403f802e 0x1454017403f807e 0x2d0c2f1819912f6) (w 0x13c006801905f6 0x1cfc3bf402f803a 0x6c01f80438b02 0x13c00e8b4d002e)) (q (w 0x1dba01fc019001a 0x6c027802f029a 0x10c01f801d002e 0x5c00d801d169a) (w 0x175c027800d0032 0x351c10d400d809e 0x74c0f081970416 0x51c0a481270c4a))) (q (q (w 0x1dda00cc17502e6 0x343b5878301a6 0x8da00ec0170036 0x28a40e9402f801a) (w 0x5ca01fc4030406 0x5dc01a40438492 0x1dac2ec801a806b 0x93a027c00d002e)) (q (w 0x5942a588f70e2a 0x2f4061805918f2 0x1f6c0368427099a 0x1e240278d6d0802) (w 0xddc054872b0fbe 0x6c1ff85a70fd6 0x5c3ea87d30ed6 0x6c14f800d0fba)))) (q (q (q (w 0x41c00680170ed6 0x13e0068237001a 0xbe00d802f0ed5 0x13e027800d16dd) (w 0x3400b85d7005d 0xf641f7402f809e 0x1e0c046884103d6 0x2eac2008774809f)) (q (w 0x35b423e804f0f0a 0x6c3c1802f0bce 0x130c16f404f802e 0xddc06a84c71306) (w 0x1ddc07d87850072 0x1e0c3b7876d009e 0x176c01780170036 0x5c00d83fb005e))) (q (q (w 0x6201cc02f0bb6 0xe40178249080a 0xc24753401983b6 0x87c204804d1d5e) (w 0xbc00c80b7007e 0x68440140198072 0x74a01fc7f50fe6 0x9240ba804b024e)) (q (w 0x212a026c02f0072 0x89c64889bf118a 0x7c4753828100de 0x13400481971082) (w 0x100408a8d6d007e 0x9240ba804b0032 0xbc2f3802f0072 0x179c6068c1a807f)))))) (q (q (q (q (q (w 0x9240ba803f04fe 0x640728039005e 0xbc257802f0bb6 0x1dda00cc02f0bca) (w 0x1122017c2b3011a 0xc428783ff094a 0x10c3c1876f005e 0x1cc00e402f82ee)) (q (w 0xdc0bb802f006a 0x5c00d800d0032 0x3400c80370bca 0x3400c80370bb6) (w 0x5c00d8ddb0033 0x64006825e803b 0xd608e8018805f 0x366c4c183250eb5))) (q (q (w 0xde406a8475098e 0x1ec43983770b5a 0x21c4046884f095e 0x6400b85830ff6) (w 0x341401a801d005e 0x39f400c40358032 0x366409187c68073 0x1004053884310e6)) (q (w 0x160c438884f08fa 0x7c46b680190072 0x2a5400480070bce 0x341400e8035005e) (w 0x1c4c36d40078032 0x2627e808d034a 0x2c1c3d080d916d1 0x245a1802f82ee)))) (q (q (q (w 0x5c00e8405160e 0x34003803702ee 0x1434020866e806b 0x24017850f16b6) (w 0xd400e8b0714ce 0x5c0038177006e 0x17943b54007801a 0x5c00d8007001a)) (q (w 0x16644bb8da88013 0x144c2d58dcf06e2 0xf44ee81ad04f2 0x276421387eb098e) (w 0x35b420087db1756 0x5c3ea80190bc6 0x343f480070306 0x9a410486dc8037))) (q (q (w 0xddc3e382250506 0x100401e87db0fd6 0x1f5400c801b0a2e 0x60c3ef87d3002e) (w 0x1f7400687e9000e 0x1794003401b801a 0x6200dc01b003b 0x6c00687e50b02)) (q (w 0x321c085401b803a 0x1ec6cd86650fd6 0x2400c80870a1e 0x178c3e980170faa) (w 0x8cc00680070036 0x640068c03000e 0x743f44009803a 0xda004c00d0012))))) (q (q (q (q (w 0x1c00680090bca 0x642eb825e800f 0x1c2ed8007001a 0x2604687a0800f) (w 0x1a006c34f000d 0xafc003401782b2 0x6e16180068033 0x1a00ec2c5000d)) (q (w 0xe2c003402f8702 0xe61c48006806b 0x1a01ec185000d 0x50c003403f8a56) (w 0x10e09b80068083 0x1a025c141000d 0xd8c003404d827a 0x1660998006809f))) (q (q (w 0x1a032c12b000d 0xe14003406d8272 0x1ce097800680df 0x1a03dc367000d) (w 0xe44003408586d2 0x23e1b780068113 0x1a048c0e3000d 0xd7c00340958372)) (q (w 0x2761b080068133 0x1a04fc00d11e9 0x1ee400340a594c6 0x2b662780068157) (w 0x1a058c00d142d 0x31c400340b799f2 0x2f663980068173 0x1a05fc98d000d)))) (q (q (q (w 0x19d400340c183fa 0x31e10680068187 0x1a068c20f000d 0x378400340d39ba6) (w 0x36e10a800681ab 0x1a06ec1c3000d 0x86400340e1842e 0x3a6539800681c7)) (q (w 0x1a076c62d000d 0x105c00340f98da2 0x3f64d0800681f7 0x1a07bc0f7000d) (w 0x2a1400341018592 0x1a603480068213 0x1a085cbdd000d 0x90c003410d886a))) (q (q (w 0x44e2ef80068223 0x1a08bcc19000d 0x3a0c003411b8b46 0x47e1938006823b) (w 0x1a090c251000d 0x954003407180e2 0x49e21c80068247 0x1a002c005000d)) (q (w 0x974003412b9656 0x4be1388006825b 0x1a099c275000d 0x9ec003413782da) (w 0x4ee27c80068273 0x1a09ec28d000d 0x1ed4003413f8d16 0x19e03380068283)))))))) (q (q (q (q (q (w 0x1a0a1c00d03f1 0xd4400341458832 0x60068000828f 0x882003c153000d) (w 0x4ac05b800d9ab2 0x5262f381268257 0x348c0638e630b21 0x3764163414b810a)) (q (w 0xd42a78011021a 0x434516414d826e 0x11044c1847d098e 0xcdc44083170b5a) (w 0x52c0a68b6f1cde 0x2141b8803d0266 0x4341ef854e821b 0x436021803d01ce))) (q (q (w 0x52e1ec83fd07a5 0x46c21b84310382 0xf428c810d012a 0x10c42608506829b) (w 0x70411c814b0016 0x4dc086814d0082 0x2e01e8519012a 0x4cc00d824d04c5)) (q (w 0x13a4262410d8016 0x153c1fe83d3085a 0x2c027810d07b2 0x38c12681ec821b) (w 0x264086803f003a 0x2e04a800b009e 0x4aa027c24d1aad 0x22f2005c00b0086)))) (q (q (q (w 0xf404cc0f71bba 0x4f42bf80d681c7 0x2c0bb80e300a2 0x181c0a58c0c8017) (w 0x56a028c5d90136 0x214174810f036a 0x9c01180d78072 0x17fc5ec811103fe)) (q (w 0x4dc654858b0d2a 0x35a011c12b0152 0x18246058029004a 0x376437080bf0b92) (w 0x262402b80231a46 0x14402983cf0c0e 0x10042ec81370256 0x10c00580a90806))) (q (q (w 0xf410980f88017 0xcdc04680e68047 0x8c2ed80258292 0x2436d400b8016) (w 0x8e0158bd88013 0x32013c115002d 0xae01e856f01f6 0x18442f884d50101)) (q (w 0xdfc1be8933111e 0x4244c0869f0d42 0x212c40485ad062e 0x14e3ed879b1086) (w 0x23fa013c0270971 0x7c00b807307be 0x15e40c8317000e 0x184438a88f7004d))))) (q (q (q (q (w 0x1faa013c5ad099a 0x3dc029802700ae 0x48c2c285670ad2 0xf409681370056) (w 0x14e00380c8804f 0x1f6c07b8809062e 0x894125881880af 0x11f40a286550da6)) (q (w 0xac07b806b003e 0x15c0958115026e 0x2c01e812d004e 0x7c0798d628103) (w 0x2043f584cd00d6 0x9c095811500ae 0x4b400581370056 0x1b140c74027807a))) (q (q (w 0x45407b8d7b0ede 0x1dac3ba87850256 0xac01e812d004e 0x42a013c00b026e) (w 0x16ac052861306e2 0xc3472c86290c12 0x15a44258809000e 0x195c499803d1126)) (q (w 0x196448e83b7028a 0x3a92003c0c5028a 0x42c3a580578242 0x55c47c837108fe) (w 0x21c3f58427099a 0x176400f829f0fb6 0x1d12040c03d13ce 0xdc423f810b00ae)))) (q (q (q (w 0x109c03a815711f2 0x1c3ba8c750f0a 0x7c12b80f70102 0xa7c4f385d91126) (w 0xac01e83ff004e 0x1692003c00b026e 0x18442f884d1099e 0xdfc1be8933111e)) (q (w 0x4244c0869f0d42 0x15a407b89351016 0x213c2c285670b5a 0x4dc01588570f3e) (w 0x9e01e812d107a 0x3dc49a80531015 0x247a013c7dd004e 0x7c0628145084e))) (w 0x20f4013829f0bb2 0x2c00387dd0eee 0x3c03d0132 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2454419179369517882660587839938585),(1,139102516641906),(2,16980295873),(3,8671005665715301892142),(4,74961887327287846869483654),(5,1035951074295660590),(6,98967590617134),(7,98967590600843),(8,98967590600851),(9,1761313),(10,128657894416490),(11,15771844654),(12,12282405043),(13,12148170899),(14,12148170866),(15,14362787926),(16,1139532211961094177),(17,11812266030),(18,1117021365885206711),(22,1697920287544901719),(23,12953559221),(24,123705796730926),(25,9298167925029865488417),(26,16980091061),(27,12214255649),(28,1548469),(29,67706967152376935980597281),(30,15771983918),(31,98415552807026),(32,14698111123),(33,1794203),(34,2497973417874329439082499296837230035756728353),(35,126450683084824),(36,36574286205931623983800376),(37,14698143899),(38,10671579275),(39,98968060379182),(40,1139547610359226522),(42,16979959863),(44,1269899),(45,123708749914265),(47,1823983689890258962),(49,15705235503),(50,1302683),(51,1482899),(52,8670789457197181001843),(53,1761394),(54,10671579283),(55,1581245),(56,1581102),(57,1269907),(60,2535561198696006806133832484716578),(61,12617924778),(62,8634085138377932521505),(63,139104932798669),(65,626463856463079548295172006003),(66,12617924762),(67,14564114486),(68,2072765),(69,4746383463504526401794694638403639),(70,1035928528602734689),(71,11946770586),(72,11611234350),(73,1728663),(74,11476754478),(75,1053968771742629912),(77,16980582616),(78,12684976283),(79,10402971738),(81,76473708734137330450718767),(83,139104865837286),(84,12215001134),(85,6973688968326947758134),(86,120409141100703),(88,1008893738108371040),(89,9334953326787167584320),(91,11611095086),(92,139104932954293),(93,76171477274750967002562732),(94,14765744338),(95,12416622746),(96,846761402475528238),(97,100617327837352),(99,869298643743866926),(101,6937208072120736654353789046415415),(102,1843233),(103,9664471073),(104,103365704048686),(105,123155705282656),(106,103915124408350),(109,846777345595457582),(110,8670793958046955520046),(111,15101288481),(112,103363086532654),(114,138555110015206),(115,128658297323616),(116,1310879),(117,517287686287241817771462964808039732551712),(118,1581215),(119,138554371817644),(120,128657893220385),(122,1843359),(126,12953395353),(127,15503532078),(128,129758144512046),(129,8486511185786644586529),(130,1843393),(131,15100985398),(137,819748601005752435),(139,15772434605),(140,71331087906225955992436768),(141,8338914725095779025010),(142,16980385965),(143,1581201),(145,126456052146222),(146,16711950369),(147,14362796167),(148,16711950495),(149,11409768494),(150,136350851334190),(151,139097214435374),(152,1117015863091576921),(153,94018043166766),(154,16980582635),(155,1417262),(156,14429708334),(157,12953452704),(158,12953321518),(159,16980435137),(160,100617327558790),(161,8782565635006296249892509514383366),(163,9334876754598251790471),(164,1499271),(167,117660429123670),(176,12953403438),(188,864778000075456545),(191,4464503914743111876633),(192,1135044011000340699),(207,64987621918987124745617555),(211,1053936882281431087),(216,127004197191710),(217,8301854571868054609943),(221,203417369329699),(224,94018043199622),(228,11437526309087280939033),(231,1035927981262946350),(232,99515601338502),(233,80273610948654),(238,194620672491619),(253,704545),(259,37783396492990288990232608),(265,100616723832878),(272,98967590600750),(274,12987070831177367224352),(276,127005807804470),(280,9187347845152077348910),(281,1892466),(284,11342503982),(285,127005002620974),(287,86869069389854),(288,1139547606466412574),(291,120960977616923),(303,126456051449903),(316,139103993389244),(319,129204898291758),(322,37783396492984790827851801),(329,1008905832937685025),(335,2039922),(338,16980222140),(349,15101255840),(358,11879686190),(359,819754100241612915),(361,1139534415481421978),(366,981890277923102751),(367,9150296712868308394014),(377,2398324453952576544793),(380,136355080093864),(382,846826250805483333048840445974),(406,1581239),(410,139103322177736),(411,136355147202680),(413,1121502422705283248),(464,11806461178467179749408),(489,14228750536),(509,128658296782878),(545,16980091053),(590,136904970084569),(599,1499250),(607,116561924194473),(609,1843353),(621,123709890977992),(628,14832853192),(633,9298276029017134923869),(652,15705358563),(666,67706930159792552986853409),(672,10671571079),(679,1117019165787865203),(689,36574286124867380379582496),(706,15436898419),(730,9297807598024261525520),(738,136904298930380),(744,851280397144834163),(745,123709823836364),(746,1139547060267753587),(764,8707408202121857138720),(769,128653464035358),(780,12618117929806504124441),(795,16711950496),(804,123709823656089),(810,3383583),(813,1544770410074472480),(817,299616249482075199291347124249),(821,98968060395688),(832,3383607),(836,3547447),(842,98967590625448),(845,14430142668),(850,3547457),(855,3210102794233623863322),(865,1035908187906162790),(874,15100747921),(887,96723400680084068257685536),(891,3416435),(895,106115489947801),(914,139102449631420),(940,16711950529),(957,1013431425616298014),(982,4464634531228745654297),(993,414381199336292374),(998,299610809168213914324107051039),(999,1116998272919207993),(1053,16980467881),(1075,8486466127797655748697),(1088,138554170458236),(1091,9150621011629736509529),(1107,36574286084320138245832736),(1108,126454441574447),(1118,1008911880251637793),(1121,11437526296992653131814),(1126,10551929453568162258970),(1147,3383643),(1153,1008911880251703329),(1161,2629943),(1162,1445686270402805782),(1169,3383639),(1175,9150593984536427307062),(1177,3416445),(1191,3416411),(1193,12765664863547799822362),(1195,12953428128),(1199,8486484121853924925523),(1205,128657893621807),(1207,11806208971939372072977),(1230,9298275992726473170974),(1233,8053899350),(1234,16710942806),(1235,9150639008432972570679),(1246,1116976274834137143),(1250,118208171557011),(1257,139103993348266),(1260,34760196396652087829258272),(1265,8486371557154893905944),(1288,15839584457),(1297,1053968766440915078),(1302,128658297241686),(1332,1558314197057232922),(1345,3247018800379179819034),(1361,10671570977),(1379,113643639274792352479641625),(1382,15101296785),(1385,8707408186728694349856),(1400,76171477274750966398550184),(1426,106115489857681),(1430,1933513),(1431,15570837649),(1441,1843360),(1446,138554170466505),(1447,10671571089),(1463,128658296979510),(1467,9298140877039728304144),(1477,12953493657),(1483,8486511163792654278743),(1487,36574286205931623916429337),(1520,19647073926779507122053142),(1523,128658297274458),(1537,128655074705455),(1540,128657693294730),(1549,15101264027),(1561,36574286124867380446691360),(1595,139104597401788),(1600,517964540790104086),(1608,1117015867252736089),(1619,8634112174271495225478),(1620,16711549097),(1624,15101288608),(1637,1116991675178483832),(1662,810742502202212376),(1666,15705358383),(1675,126454038126616),(1678,136354877866031),(1681,12953460782),(1684,10671562899),(1685,1035926881885814886),(1691,11437373169657520111647),(1698,968367938397724810),(1707,11812552750),(1712,106115490054190),(1723,9150593972440189042721),(1725,9150449851754554531870),(1730,16711491729),(1752,299610809352780439751368302624),(1758,215421213946507966182341214239),(1760,240186664156269352916145717279),(1764,1139505274328907806),(1767,15503532177),(1772,11879653422),(1773,126454440779806),(1783,126456722620463),(1787,128652524511263),(1790,15704973359),(1822,126453501255711),(1825,15200662100124700508185),(1843,8486367051903113371681),(1844,136902151053472),(1847,128658297061440),(1859,96723215973969593341706272),(1863,9150296712869919252510),(1866,123708548587673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573242 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9e3ae857f0261 0x48c04482a50811 0x1c92015c0070016 0x224097800307b2) (w 0x88c050810e8007 0x164457880bb0266 0xf7c51140538046 0x14c6ec869500ce)) (q (w 0x15a42fc40539a8a 0xeb434f89330c22 0x9c0298d570502 0x30cc51684750912) (w 0x133473783170ac6 0x2f9c44080710b5a 0xac0918137066e 0x1c5b7800b000e))) (q (q (w 0x11f40358a2c804f 0xa0401180e080a7 0x1a941d083ad06e2 0xc5c5f382250dba) (w 0x22040388e6f00a6 0xac003800b066e 0x8e0038b6f004e 0x32a411880c71ac1)) (q (w 0x3bc2c740279a46 0xf7c0e74053826e 0x7c0628c8080af 0x2f9c2668b6f0bb2) (w 0x8c1fd8881053e 0x39c00580070056 0x4f445e4007800e 0x1e054800702ee)))) (q (q (q (w 0xf40a4808d0259 0x101406980dc8017 0x1c00580070292 0x52404683368047) (w 0x1c01180248057 0x16403981d08047 0x1c2ed8022804b 0x4422180d0800f)) (q (w 0x1c09c854e8047 0xfc11c822080e3 0x2dc049811b003a 0x5c28c840302ea) (w 0xfe00380710096 0x1c60038065002d 0x329c014806502e9 0xfc03881230272))) (q (q (w 0x2c015403f800e 0x2c400b80e68017 0xfc00381490016 0x5c40aa80c08017) (w 0x12c0ba8093098a 0x12c0ba8029000e 0xa4653402b800e 0x4e40918175002e)) (q (w 0x1c032802b000e 0x1c2ed800a800f 0x175427a85d2800f 0xb3c17283b88017) (w 0x2c07240298ba2 0xf4003854f0017 0xac02b854e8057 0x7401c807a8057))))) (q (q (q (q (w 0xac01e8137001a 0xac00180e4803b 0x130c0bc4003803a 0x9a00ec1770062) (w 0xae0b080030122 0xc20080510301 0x1712018c043000e 0x1c001809b00fe)) (q (w 0x1462ec8002807f 0x196a02bcc090a11 0x39bc04b82fd062a 0x129c00f80c517ce) (w 0xa0402b808707f6 0xfc018802b00a6 0x14400380030246 0x127460d80168057))) (q (q (w 0xa7c00380030056 0x9c00e402b8006 0xac0018007026e 0x9c0948006804f) (w 0x198c67e40038006 0xe404f80d5029e 0x742f384c3022a 0x37403d82610426)) (q (w 0x404202812d0282 0xcb425785850bb6 0xf4001800704fe 0x10cc6ec84be803b) (w 0x39416980350046 0x50404783fd0266 0xc0a4840301b6 0x2c0034023800e)))) (q (q (q (w 0x2546538003095e 0x23a005c0030292 0xbe42c882cd0186 0xc011800b0426) (w 0x9e2ed80028047 0x13a015c01d0046 0x52409940198032 0x2c001802b0082)) (q (w 0x744006400b803a 0x440078a22801b 0x4740a3807b006a 0x2c109801d01ca) (w 0x2c00c8003000e 0x74a003c0270006 0x2e036804d04fe 0x12c09c8149194d))) (q (q (w 0x5c011400f809a 0x44005800e8023 0xc2ed80070006 0x3fc03386948007) (w 0xc1f081330122 0x32005c12b000f 0x355a006c07300b2 0xb34006400f800e)) (q (w 0x1c005823b001e 0x19ac03d40038006 0x2e0448082800f 0x45c4e9883b0d29) (w 0x360018d050b0a 0x3e02e8d850e75 0x47c39d40119a56 0xc2c1800300ba)))))) (q (q (q (q (q (w 0x1e200bc0031bb6 0xe842f885f307da 0x6618b869d0e0a 0xf7c34d819f0d85) (w 0x7c057875b080a 0x34dc18182f3055e 0x9cc136801d9186 0xc5c10080190d02)) (q (w 0x21cc4088d2b0b5a 0xffc3d1885910e2 0x45c00680030b06 0xc6ed80170b0a) (w 0xc682800304be 0x5e2c18002801b 0x3408b80030022 0x34140018ddb0b0a))) (q (q (w 0x5ec023400d8006 0x153a008c8111cce 0x5c69580111cd2 0x4c0bb8585022e) (w 0x376c0018d05001a 0xaac454400d8006 0xbc042801b0052 0x320200dc00d0006)) (q (w 0x210c36a884f099a 0x31402e84010e76 0xc179875b134a 0x1df4001827310e6) (w 0xa011c01b1022 0x2e2011c02304da 0x8e00680230ade 0xc3be82730039)))) (q (q (q (w 0xc5c1d6869d0d02 0x2044011887107fe 0x160c001826d0036 0xbc19d401b8006) (w 0xc00d825e803b 0x76155801c8037 0x6e001801b1a09 0x8e01780bf0775)) (q (w 0xc008c5830021 0x5dc01180031bb6 0x213a006c00d0036 0x210c4a984cd0eb2) (w 0x153c32b894f0802 0x6e08a845f119a 0x24cc26680eb0449 0x8e32a86d30cae))) (q (q (w 0x156401181ab109d 0x8e421887310b2 0x17405a89e30e75 0x8e001802302d2) (w 0xce426688871865 0xaec1dd884f061a 0x16b402188430046 0x6c00f89a30bb2)) (q (w 0x3408a877d10e6 0x6e0018583005e 0x1cac597801d05f1 0xc00d876b00ba) (w 0x10c011401b83aa 0x21c41538115077a 0x1bc001877d001e 0x21cc00788710b5a))))) (q (q (q (q (w 0xc3f1877d1a56 0x161400d8117001a 0x1aba00dc0030b06 0xf7c012401d92be) (w 0x454200801d003e 0x16b400c401d801a 0x29a405a80468033 0x195447b884302d2)) (q (w 0x3c43880190802 0x204400e8d2b0402 0x6c3d1885910e6 0x4540018585022e) (w 0x376c0018583001a 0x3e001825f0006 0x104422c8b2d07a5 0x15bc04e86270c46))) (q (q (w 0x3c006858513a6 0x2142006c0031a0a 0x269c00f86d51b82 0xbcc2eb83dd0eba) (w 0x9cc1368df71026 0x4fc00680030b02 0x300c0018603001a 0x1b54747400f8006)) (q (w 0x4643bb80a315a6 0x1dbc00185e30ee6 0x37246bd856f027e 0x3c09f80550482) (w 0x4d40074019801a 0x762f1800c8037 0x1cbc6e78a110165 0xc02a856f00ba)))) (q (q (q (w 0x64006800f027e 0xc0c4898e868047 0x964de827304da 0xf4c01a85cb18ed) (w 0xffc6e78a111996 0x1bba013c56f0e82 0x9cc0138317122a 0x314011805500ba)) (q (w 0x6400d801d003e 0x66006800f0006 0x189a00dc5d70019 0x24bc4ec84c70156) (w 0x284419a801f0fba 0x178c20087db0ade 0x3c00c80870036 0x3a543bd400f801a))) (q (q (w 0x1f3443f40198c92 0x205a00dc81910ae 0x8e404880b040e 0x9e41e87cd1091) (w 0x1f0c27983171b79 0x6c0118027084e 0x6a4397401b818a 0x9c2618024804f)) (q (w 0x175c200801b1686 0x9b400e801f018a 0x3c001805d04e6 0x47c3a14029801a) (w 0xbe29c8b2e8057 0x1cd401582070e6d 0x16c391402b8e82 0x16d4213802b0f5a))))))) (q (q (q (q (q (q (w 0x100401787350e82 0x178c1ff801f00ba 0x3400180290bae 0x269c6e04029801e) (w 0x9cc136896b1026 0x175c2f1801f0b02 0x91c541402b8006 0xf4c2848475089a)) (q (w 0xac5a683fd09b6 0x6a015c5e3003e 0x6e00f827304da 0x9c01281af1bed) (w 0x174015801b1686 0x7c062800f0bae 0xc00680290bc6 0x4142c080148037))) (q (q (w 0x5600180290036 0x1e143bb82070361 0x743b9800d001e 0x6e00a84010eea) (w 0x1e0c5cf84c30e89 0x1dcc00d85d7133a 0x3c2008775003a 0x543018015001a)) (q (w 0x81c11440158006 0x1fac3ee84010fb6 0x300c08385e3003e 0xc006800f002a) (w 0x32007c5e5001b 0x179c00640158bb6 0x7601188188037 0x11c72189230c31)))) (q (q (q (w 0x20cc046840112be 0xcb400788711022 0x49c0018583002a 0xc6fe800d0036) (w 0x3c6ed400d801a 0x2a006c00d0006 0x37c006400b8086 0x3c0058902801f)) (q (w 0x2e006801302ee 0x47c09d82930075 0x24c022400f82ee 0x13a41e980bd0866) (w 0x240c45e840302ee 0x2c20083fd169a 0x22413c400b801a 0x77402f86e2802b))) (q (q (w 0x1aec37b81bb0b32 0x5401985ad08d6 0x3c4202853500ee 0xc01b80c50b02) (w 0x175c6bb83e10a5a 0x7ec00582dd084e 0xc00885e5001a 0x2e00680cd001a)) (q (w 0x5dc0058b43001d 0x100403e400b801a 0x2674024400f801a 0x3c3ba80f1002a) (w 0x175c3c1847d1af6 0x1ddc00681fb0006 0xc6ed85e50016 0xb7c563400f8016))))) (q (q (q (q (w 0x1e1401687830e8a 0x5e47478acd0042 0x32c431b84c30eea 0x7ec0bb876f001e) (w 0x2c92007c00b001a 0x5dc3bb80cf00de 0x3400581250023 0x64008401b801e)) (q (w 0x46006800b001e 0x16043ba84010efd 0x26740088745173e 0x1401b801b0f06) (w 0x7ec005800f065a 0x16001800d0026 0x2714005c1c10225 0x22006c00500d2))) (q (q (w 0x1a400540098bca 0x1014004400b800a 0x5d400285db01b2 0x340314009800a) (w 0x32c3f5400d8006 0x229c34e85ad1246 0x13cc5bb828712de 0x1d040e48722801f)) (q (w 0x3a1c4b7826b0e56 0x140436e86a50d12 0x34a464887cf001e 0x3e00f801d169e) (w 0x109c1428d290ead 0x1f7441e885510ae 0x142eb8015001e 0x153a007c01f0006)))) (q (q (q (w 0x34a45cb4011826a 0x4443984cd13b2 0x10040078843109e 0xc2c180050016) (w 0x69a005c00d003e 0x2b4201887900aa 0x158c1b888450b5a 0x11f40458db113b2)) (q (w 0x204c2eb89a710ee 0x2c682896b0fca 0x1604002800d003e 0x37f4004800b8006) (w 0x142a080030016 0x2a8a004c00500ca 0x14004800b80ca 0x2407680048013))) (q (q (w 0x1ac002c00501ea 0x3600282328013 0xa007c005053d 0x2f82008c00d1bde) (w 0x1d6c05a826d04e6 0x4400185830fc6 0x4e00284af001a 0x56002823f0005)) (q (w 0x33448140138026 0x341400140138026 0x3400780a68033 0x7668e80028037) (w 0x74004817f003d 0x12bc006800f0022 0x340018d17000a 0x12bc006800304be)))))) (q (q (q (q (w 0x2e009800b000a 0x213c421831b0001 0x1d6c42c87a310e2 0x3c00184010b06) (w 0x340018d05001a 0x7c36084688003 0x46196800500d6 0x4434482730391)) (q (w 0xc3ad887110ce 0x7c0d9800d001e 0xcb4002800100d6 0xc11f80170016) (w 0xc006825f000a 0x2c076800b065a 0x18413981428003 0x21cc23e82250dba))) (q (q (w 0x5c438884f1086 0x97c0028003018a 0xc0068009003e 0x54007801b0802) (w 0x38f2004c005095e 0x8cc00080030daa 0xc11f8009000a 0x340814005800a)) (q (w 0x426180050006 0xc00680188007 0x40c680e88007 0x3f400340038006) (w 0x68c4ab8b8b0dfe 0x1800100de 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h78 h95 h103 h104 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2573242 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4063,(R u1 Z11 1),(R u1 Z11 1)⟩,Z970,(R u103 (R u101 Z1892 101) 103),(R u123 Z3107 123)⟩,⟨(R u1 Z420 1),Z1182,Z2231,Z3572⟩,⟨Z599,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z786,Z1527,(R u63 (R u55 Z2821 55) 63),Z3978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u78 Z486 78),(R u120 Z1223 120),Z2265,Z3616⟩,⟨Z637,Z1411,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u78 Z814 78),Z1548,(R u123 Z2940 123),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4126,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1070,Z2117,Z3341⟩,⟨Z529,Z1264,(R u101 Z2311 101),Z3724⟩,⟨Z660,Z1438,(R u123 (R u99 Z2640 99) 123),Z3916⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1658 u128 128),Z2998,Z4024⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4147,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1120 82),Z2174,Z3489⟩,⟨Z557,(R u18 Z1305 18),(R u78 Z2359 78),Z3767⟩,⟨(R u78 Z721 78),Z1481,(R u101 Z2732 101),Z3938⟩,⟨Z922,(R u103 (R u99 Z1791 99) 103),(R u127 (R u123 Z3057 123) 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u101 (R Z1903 u97 97) 101),(R Z3123 u128 128)⟩,⟨(R u65 Z437 65),Z1196,Z2242,Z3579⟩,⟨Z612,(R u123 Z1387 123),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3860⟩,⟨Z796,(R u78 Z1532 78),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),Z3983⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4101,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1025,Z2086,(R Z3229 u128 128)⟩,⟨(R u78 Z492 78),(R u120 Z1227 120),Z2269,Z3632⟩,⟨(R u78 Z646 78),Z1418,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R u78 Z818 78),(R (R Z1629 u31 31) u64 64),(R Z2963 u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4131,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R u34 Z2135 34),Z3420⟩,⟨Z539,Z1280,Z2330,Z3737⟩,⟨(R u78 Z701 78),Z1443,(R Z2670 u56 56),Z3922⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z3007,Z4028⟩⟩,⟨⟨⟨Z391,Z4151,Z391,Z391⟩,(R u55 Z1133 55),(R (R (R Z2195 u35 35) u47 47) u59 59),Z3496⟩,⟨Z562,(R u82 Z1322 82),(R u78 Z2364 78),Z3794⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),Z2753,Z3963⟩,⟨Z940,(R u34 Z1811 34),(R u123 Z3068 123),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z986 18),(R u101 (R u98 Z1936 98) 101),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z446 65),Z1211,Z2253,Z3589⟩,⟨Z616,Z1398,(R (R Z2487 u104 104) u128 128),Z3866⟩,⟨(R u78 Z806 78),(R u78 Z1536 78),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),Z3987⟩⟩,⟨⟨⟨Z174,Z4117,Z174,Z174⟩,Z1051,Z2096,Z3323⟩,⟨Z513,Z1242,Z2274,Z3639⟩,⟨(R u78 Z651 78),Z1424,Z2598,Z3904⟩,⟨Z822,Z1643,Z2969,Z4014⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4136,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u18 Z1094 18),(R u98 Z2151 98),Z3439⟩,⟨Z544,Z1286,Z2337,Z3756⟩,⟨(R u78 Z705 78),Z1453,(R u120 Z2690 120),Z3926⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z3015,Z4033⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z4156,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,(R u55 (R u7 Z1145 7) 55),(R u123 Z2212 123),Z3524⟩,⟨Z575,(R u82 Z1329 82),Z2369,Z3823⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1500,(R u120 Z2782 120),Z3967⟩,⟨Z951,(R u99 (R u98 Z1827 98) 99),(R (R Z3093 u59 59) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1000 82),(R u98 Z1949 98),Z3220⟩,⟨(R u65 Z452 65),Z1216,Z2258,Z3596⟩,⟨Z631,Z1403,(R Z2537 u97 97),Z3875⟩,⟨Z810,Z1541,(R (R Z2933 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,Z1063,(R Z2111 u97 97),Z3328⟩,⟨Z522,Z1256,(R (R (R Z2300 u37 37) u47 47) u61 61),Z3716⟩,⟨Z656,Z1432,(R u123 (R u99 Z2628 99) 123),Z3911⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),Z2989,Z4018⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4141,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3463⟩,⟨Z550,(R u18 Z1293 18),(R Z2354 u14 14),Z3762⟩,⟨(R u78 Z715 78),(R (R Z1470 u31 31) u61 61),Z2700,Z3933⟩,⟨(R u82 Z912 82),(R u103 (R u99 Z1779 99) 103),(R u127 (R u123 Z3050 123) 127),Z4039⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1178 u71 71) u119 119),Z2226,Z3557⟩,⟨Z591,Z1337,(R u78 Z2375 78),Z3837⟩,⟨Z782,Z1507,(R u120 Z2794 120),Z3973⟩,⟨Z962,(R u98 Z1840 98),(R u123 Z3100 123),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z971 18),(R u103 (R u101 Z1893 101) 103),Z3111⟩,⟨(R u1 Z423 1),Z1184,Z2233,Z3574⟩,⟨Z601,(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z787,Z1528,(R u63 (R u55 Z2824 55) 63),Z3979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2067,(R (R Z3225 u125 125) u128 128)⟩,⟨Z488,(R u120 Z1224 120),Z2266,Z3618⟩,⟨Z638,Z1412,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u78 Z815 78),Z1606,(R u123 Z2941 123),Z4005⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1072,(R u34 Z2122 34),Z3385⟩,⟨Z530,Z1267,(R u101 Z2320 101),Z3730⟩,⟨Z663,Z1439,Z2647,Z3917⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z3001,Z4025⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4148,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1126,(R (R (R Z2191 u35 35) u47 47) u59 59),Z3491⟩,⟨Z559,(R u18 Z1308 18),Z2361,Z3773⟩,⟨(R u78 Z722 78),Z1490,Z2733,Z3939⟩,⟨Z926,(R u99 (R Z1796 u97 97) 99),(R u127 (R u123 Z3061 123) 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u34 Z1916 34),Z3177⟩,⟨(R u65 Z440 65),Z1199,Z2243,Z3582⟩,⟨Z613,(R Z1388 u95 95),(R (R Z2484 u111 111) u128 128),Z3861⟩,⟨Z797,Z1533,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3984⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4114,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1032,Z2088,Z3317⟩,⟨(R u78 Z497 78),(R u120 Z1228 120),Z2270,Z3633⟩,⟨(R u78 Z647 78),Z1420,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R u78 Z819 78),(R (R Z1630 u31 31) u64 64),Z2965,Z4011⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4132,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u18 Z1083 18),(R u34 Z2137 34),Z3432⟩,⟨Z541,Z1282,Z2331,Z3739⟩,⟨(R u78 Z702 78),Z1444,(R u120 Z2678 120),Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z3010,Z4029⟩⟩,⟨⟨⟨Z396,Z4152,Z396,Z396⟩,(R u55 Z1136 55),(R (R (R Z2196 u35 35) u47 47) u59 59),Z3498⟩,⟨Z563,(R u82 Z1323 82),(R u78 Z2365 78),Z3799⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z1497 u95 95) u125 125),Z2773,Z3964⟩,⟨Z948,(R u34 Z1812 34),Z3071,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4074,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),(R u101 (R u98 Z1937 98) 101),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z447 65),(R u120 Z1212 120),Z2254,Z3591⟩,⟨Z617,Z1399,Z2488,Z3868⟩,⟨(R u78 Z807 78),(R u78 Z1538 78),(R (R u120 (R Z2911 u104 104) 120) u128 128),Z3988⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,Z1053,Z2097,Z3324⟩,⟨Z517,Z1247,Z2276,Z3641⟩,⟨(R u78 Z652 78),Z1425,(R u55 Z2601 55),Z3907⟩,⟨Z823,Z1644,Z2971,Z4015⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4138,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3445⟩,⟨Z545,Z1287,Z2341,Z3758⟩,⟨(R u78 Z706 78),Z1455,(R u120 Z2691 120),Z3929⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3017,Z4034⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z4157,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R u55 (R u7 Z1148 7) 55),(R u123 (R u99 Z2216 99) 123),Z3525⟩,⟨Z584,(R u82 Z1331 82),(R u78 Z2370 78),Z3825⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1501,(R u120 Z2783 120),Z3970⟩,⟨Z952,(R u99 (R u98 Z1828 98) 99),(R (R Z3094 u59 59) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4081,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1007 82),(R u98 Z1950 98),Z3221⟩,⟨Z455,(R u120 Z1217 120),Z2259,Z3613⟩,⟨Z632,Z1404,(R Z2538 u97 97),Z3876⟩,⟨Z811,(R u78 Z1542 78),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4123,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R Z2112 u97 97),Z3333⟩,⟨Z524,Z1259,(R (R (R Z2302 u37 37) u47 47) u61 61),Z3718⟩,⟨Z657,Z1433,(R u123 Z2629 123),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1655 u95 95) u128 128),Z2990,Z4019⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4142,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1113 82),(R u98 Z2163 98),Z3465⟩,⟨Z551,(R u18 Z1297 18),Z2356,Z3763⟩,⟨(R u78 Z718 78),(R (R Z1471 u31 31) u61 61),(R u55 Z2701 55),Z3934⟩,⟨(R u82 Z914 82),(R u99 Z1781 99),(R u127 (R u123 Z3051 123) 127),Z4040⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4165,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2228,Z3559⟩,⟨Z593,Z1341,Z2376,Z3840⟩,⟨Z783,Z1509,(R u120 Z2795 120),Z3974⟩,⟨Z965,(R u98 Z1841 98),(R u123 Z3101 123),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u103 (R u101 Z1894 101) 103),Z3113⟩,⟨(R u1 Z424 1),Z1187,Z2235,Z3575⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3858⟩,⟨Z794,(R u78 Z1529 78),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3980⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4097,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1021,Z2070,(R (R Z3226 u125 125) u128 128)⟩,⟨Z489,Z1225,Z2267,Z3619⟩,⟨(R Z643 u14 14),Z1413,(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨(R u78 Z816 78),Z1617,(R u123 Z2942 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1074,(R u34 Z2128 34),Z3412⟩,⟨Z531,Z1268,(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z670,Z1440,Z2655,Z3919⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),Z3003,Z4026⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4149,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1129,(R (R Z2192 u35 35) u47 47),Z3493⟩,⟨Z560,(R u82 Z1316 82),(R u78 Z2362 78),Z3774⟩,⟨(R u78 Z723 78),(R Z1494 u95 95),(R u101 Z2736 101),Z3961⟩,⟨Z935,Z1799,(R u127 (R u123 Z3062 123) 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u34 Z1917 34),Z3195⟩,⟨(R u65 Z441 65),(R Z1205 u56 56),Z2247,Z3585⟩,⟨Z614,Z1394,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3863⟩,⟨(R u78 Z804 78),(R u78 Z1534 78),(R u120 (R (R Z2908 u104 104) u119 119) 120),Z3985⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,Z1038,Z2091,Z3318⟩,⟨(R u78 Z498 78),Z1229,Z2271,Z3635⟩,⟨(R u78 Z648 78),Z1421,Z2594,Z3902⟩,⟨Z820,(R (R Z1631 u31 31) u64 64),Z2966,Z4012⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4134,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,(R u18 Z1087 18),(R u98 Z2145 98),Z3434⟩,⟨Z542,Z1283,Z2332,Z3741⟩,⟨(R u78 Z703 78),Z1445,(R u120 Z2679 120),Z3924⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z3012,Z4031⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4153,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u55 (R u7 Z1139 7) 55),(R u123 (R u99 Z2204 99) 123),Z3505⟩,⟨Z564,(R u82 Z1325 82),Z2367,Z3800⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1498 u125 125),(R Z2776 u56 56),Z3965⟩,⟨Z949,(R u34 Z1813 34),Z3087,Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R u82 Z998 82),(R u101 (R u98 Z1938 98) 101),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z449 65),Z1213,Z2255,Z3593⟩,⟨Z618,Z1400,Z2511,Z3873⟩,⟨Z808,Z1539,Z2912,Z3991⟩⟩,⟨⟨⟨Z176,Z4119,Z176,Z176⟩,Z1057,Z2103,Z3325⟩,⟨Z518,Z1248,(R (R (R Z2297 u37 37) u47 47) u61 61),Z3697⟩,⟨(R u78 Z653 78),Z1426,(R u55 Z2607 55),Z3908⟩,⟨Z828,Z1646,Z2977,Z4016⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4139,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3460⟩,⟨Z546,Z1288,Z2343,Z3759⟩,⟨(R u78 Z713 78),Z1464,(R u120 Z2692 120),Z3930⟩,⟨(R u82 Z907 82),(R u103 (R u99 Z1777 99) 103),(R u127 (R u123 Z3045 123) 127),Z4035⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4159,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1156,Z2223,Z3546⟩,⟨Z588,(R u82 Z1332 82),(R u78 Z2371 78),Z3833⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1502,Z2788,Z3971⟩,⟨Z960,(R u99 (R u98 Z1829 98) 99),(R (R Z3096 u59 59) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1008 82),Z2026,Z3222⟩,⟨Z459,(R u120 Z1218 120),Z2261,Z3614⟩,⟨Z633,Z1406,(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨Z812,(R u78 Z1545 78),(R (R Z2935 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4124,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,(R Z2114 u97 97),Z3337⟩,⟨Z525,Z1260,(R u101 Z2307 101),Z3719⟩,⟨Z658,Z1436,(R u99 Z2630 99),Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1656 u95 95) u128 128),Z2992,Z4020⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4143,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1114 82),Z2166,Z3467⟩,⟨Z555,(R u18 Z1299 18),Z2357,Z3764⟩,⟨(R u78 Z719 78),(R (R Z1473 u31 31) u61 61),(R u55 Z2704 55),Z3935⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 (R u99 Z1789 99) 103),(R u127 (R u123 Z3055 123) 127),Z4041⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2229,Z3560⟩,⟨Z594,Z1344,Z2435,Z3841⟩,⟨Z784,Z1513,Z2804,Z3975⟩,⟨Z966,(R u103 (R u101 Z1880 101) 103),(R u123 Z3105 123),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R u101 Z1898 101),Z3117⟩,⟨(R u1 Z426 1),Z1190,Z2240,Z3578⟩,⟨Z607,Z1381,Z2474,Z3859⟩,⟨Z795,Z1530,(R u120 Z2898 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z2076,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u78 Z491 78),(R u120 Z1226 120),Z2268,Z3620⟩,⟨(R u78 Z645 78),Z1415,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u78 Z817 78),(R (R Z1628 u31 31) u64 64),(R u123 Z2953 123),Z4007⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4130,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1076,(R u34 Z2134 34),Z3417⟩,⟨Z532,Z1273,Z2329,Z3735⟩,⟨(R u78 Z700 78),Z1442,Z2656,Z3921⟩,⟨(R u18 Z890 18),(R u34 Z1714 34),Z3004,Z4027⟩⟩,⟨⟨⟨Z372,Z4150,Z372,Z372⟩,Z1130,(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨Z561,(R u82 Z1319 82),Z2363,Z3793⟩,⟨Z724,(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3962⟩,⟨Z937,(R u34 Z1810 34),(R u127 (R u123 Z3063 123) 127),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z3196⟩,⟨(R u65 Z443 65),Z1210,Z2250,Z3587⟩,⟨Z615,Z1395,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3864⟩,⟨(R u78 Z805 78),Z1535,(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),Z3986⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,Z1046,Z2094,Z3321⟩,⟨Z512,Z1235,Z2273,Z3637⟩,⟨(R u78 Z650 78),Z1423,(R u55 Z2595 55),Z3903⟩,⟨Z821,(R Z1632 u64 64),Z2968,Z4013⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4135,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u18 Z1089 18),(R u98 Z2148 98),Z3437⟩,⟨Z543,Z1285,Z2335,Z3745⟩,⟨(R u78 Z704 78),Z1447,(R u120 Z2680 120),Z3925⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z3013,Z4032⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4155,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,(R u55 Z1142 55),(R u99 Z2211 99),Z3521⟩,⟨Z565,(R u82 Z1328 82),(R u78 Z2368 78),Z3816⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R u120 Z2781 120),Z3966⟩,⟨Z950,(R u34 Z1815 34),(R (R Z3092 u59 59) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4077,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z999 82),(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z450 65),(R u120 Z1215 120),Z2256,Z3595⟩,⟨Z630,Z1401,Z2525,Z3874⟩,⟨Z809,(R u78 Z1540 78),Z2922,Z3995⟩⟩,⟨⟨⟨Z184,Z4121,Z184,Z184⟩,Z1058,Z2109,Z3327⟩,⟨Z519,Z1251,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R u78 Z654 78),Z1428,(R u99 Z2623 99),Z3909⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1653 u95 95),Z2978,Z4017⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4140,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3462⟩,⟨Z547,(R u18 Z1290 18),(R Z2351 u14 14),Z3760⟩,⟨(R u78 Z714 78),(R (R Z1469 u31 31) u61 61),Z2697,Z3931⟩,⟨(R u82 Z910 82),(R u103 (R u99 Z1778 99) 103),(R u127 (R u123 Z3049 123) 127),Z4036⟩⟩,⟨⟨⟨Z406,Z4160,Z406,Z406⟩,(R (R Z1177 u95 95) u119 119),Z2224,Z3553⟩,⟨Z590,(R u82 Z1334 82),(R u78 Z2374 78),Z3835⟩,⟨Z777,Z1504,(R u120 Z2793 120),Z3972⟩,⟨Z961,(R u98 Z1839 98),(R u123 Z3099 123),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z2029,Z3223⟩,⟨(R (R Z484 u2 2) u14 14),Z1222,Z2262,Z3615⟩,⟨Z634,Z1407,(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z813,(R u78 Z1546 78),(R (R Z2938 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4125,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1069,(R Z2116 u97 97),Z3339⟩,⟨Z528,Z1262,Z2309,Z3722⟩,⟨Z659,Z1437,(R u123 (R u99 Z2634 99) 123),Z3915⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1657 u95 95) u128 128),Z2997,Z4023⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4144,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1115 82),Z2170,Z3488⟩,⟨Z556,(R u18 Z1303 18),Z2358,Z3765⟩,⟨(R u78 Z720 78),Z1478,(R u55 Z2713 55),Z3937⟩,⟨Z917,(R u103 (R u99 Z1790 99) 103),(R u127 (R u123 Z3056 123) 127),Z4042⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2230,Z3561⟩,⟨Z598,(R (R Z1363 u31 31) u59 59),Z2446,Z3848⟩,⟨Z785,Z1515,(R u63 (R u55 Z2817 55) 63),Z3976⟩,⟨Z967,(R u103 (R u101 Z1881 101) 103),(R u123 Z3106 123),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
