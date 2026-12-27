import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (lf 548871) (lf 35737953443865) (lf 1908963) (lf 10469851164)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 942135) (lf 136351925076026)) (node (lf 85837127663781805736280084) (lf 123709085524113) (lf 3326247) (lf 85837127663781805736280084)) (node (lf 58827831894059) (lf 51133398278171) (lf 3375473) (lf 58827831894059))) (node (node (lf 13355901063) (lf 103916399648939) (lf 59930564976683) (lf 868382)) (node (lf 17044108140563) (lf 5973352521) (lf 1121530463204868280) (lf 1597546)) (node (lf 18144022470673) (lf 1744981) (lf 3440961) (lf 18144022470673)) (node (lf 1450033) (lf 53332555816989) (lf 3375485) (lf 1450033))) (node (node (lf 11476885643) (lf 12953559227) (lf 1657386792259289136) (lf 12885426222)) (node (lf 119307280490633) (lf 99739700883462732043010058) (lf 3187075) (lf 14630600794)) (node (lf 53328528744465) (lf 16443416725) (lf 3408207) (lf 53328528744465)) (node (lf 133603213631667) (lf 139103322218701) (lf 9664315408) (lf 133603213631667))) (node (node (lf 5301854219) (lf 106115557171361) (lf 133605831098546) (lf 119858981978166)) (node (lf 50031738740763) (lf 14027432077) (lf 3490077) (lf 16912449642)) (node (lf 352291) (lf 66526963769369) (lf 3514795) (lf 352291)) (node (lf 3691405335) (lf 1585320401054597152) (lf 119856968712216) (lf 3691405335)))) (node (node (node (lf 1597575) (lf 136902151184567) (lf 15637995687) (lf 138548935098396)) (node (lf 10403111059) (lf 1679561) (lf 8121131097) (lf 119859653066816)) (node (lf 121508719763613) (lf 63228026200147) (lf 3408175) (lf 121508719763613)) (node (lf 1450155) (lf 1558295504352788506) (lf 3506545) (lf 1450155))) (node (node (lf 110511187370119) (lf 103366643826842) (lf 1630361895557480490) (lf 16912449566)) (node (lf 10268893331) (lf 14564270279) (lf 1711436585663037500) (lf 16644595832)) (node (lf 35736342749209) (lf 6241853525) (lf 3547567) (lf 35736342749209)) (node (lf 62125695688721) (lf 68725987057693) (lf 3506557) (lf 62125695688721))) (node (node (lf 1207006482650996746) (lf 16980091067) (lf 7852679219) (lf 14630469678)) (node (lf 7969714099905612644488) (lf 112163810721930) (lf 3293443) (lf 15033213024)) (node (lf 106113677893785) (lf 14161600663) (lf 3293523) (lf 106113677893785)) (node (lf 133053390676114) (lf 139103053652125) (lf 9664593936) (lf 133053390676114))) (node (node (lf 9961593105863934033926) (lf 106115489988768) (lf 68727597867061) (lf 133053121708086)) (node (lf 120407060603027) (lf 5436465227) (lf 3440927) (lf 136355683172466)) (node (lf 434217) (lf 15101272265) (lf 3342691) (lf 434217)) (node (lf 100617327796375) (lf 1013430876934635680) (lf 133051108442136) (lf 100617327796375)))) (node (node (node (lf 106662426919046) (lf 136351858475160) (lf 1630375) (lf 12482723870)) (node (lf 14161240211) (lf 1630279) (lf 8120901689) (lf 136352327729216)) (node (lf 8117414157133615939732) (lf 16309199059) (lf 3359035) (lf 8117414157133615939732)) (node (lf 1450125) (lf 990912328639266970) (lf 3309941) (lf 1450125))) (node (node (lf 1138699) (lf 35738222026805) (lf 68726792478797) (lf 639011)) (node (lf 12282159239) (lf 15638077641) (lf 139104664527037) (lf 827470)) (node (lf 53330676293663) (lf 14832804051) (lf 3293509) (lf 53330676293663)) (node (lf 12886352016) (lf 123709890977949) (lf 85771570872336) (lf 12886352016))) (node (node (lf 112710479093899) (lf 139101174472861) (lf 13651113095330339110962) (lf 917550)) (node (lf 1269787) (lf 5436448781) (lf 3514795) (lf 136354475212896)) (node (lf 123708011454621) (lf 118761350283414) (lf 3473755) (lf 123708011454621)) (node (lf 4094107701) (lf 9298167940976811278492) (lf 85772107743256) (lf 4094107701))) (node (node (lf 936845489248239752) (lf 614467) (lf 139104664576213) (lf 13087752250)) (node (lf 120409073868947) (lf 53331750412361) (lf 3178789) (lf 120409073868947)) (node (lf 12282290311) (lf 14564270233) (lf 3342697) (lf 12282290311)) (node (lf 101167352037526) (lf 1013430876934635680) (lf 10469359644) (lf 101167352037526)))) (node (node (node (lf 10134560903) (lf 1414163272303001642) (lf 66528037642281) (lf 639006)) (node (lf 117108525703317) (lf 1630343) (lf 136905641238713) (lf 14631329882)) (node (lf 2214846491) (lf 14698569875) (lf 3522875) (lf 2214846491)) (node (lf 1941645) (lf 1810525) (lf 3424633) (lf 1941645))) (node (node (lf 614411) (lf 68723570860061) (lf 62129722695761) (lf 16643981347)) (node (lf 84628054252200188107210760) (lf 15638012041) (lf 139104597278908) (lf 16643981390)) (node (lf 35736342732817) (lf 16443449557) (lf 3162443) (lf 35736342732817)) (node (lf 32439284424723) (lf 121510733389981) (lf 102264245534736) (lf 32439284424723))) (node (node (lf 3154370577) (lf 1441187618913452080) (lf 133605898215603) (lf 102266795671606)) (node (lf 50029725442059) (lf 15906480331) (lf 3162383) (lf 16241279077)) (node (lf 123708011454609) (lf 66526963769429) (lf 3375457) (lf 123708011454609)) (node (lf 3825655859) (lf 53332555800657) (lf 102264782405656) (lf 3825655859))) (node (node (lf 1543675923) (lf 1663171) (lf 138554908754132) (lf 12483076154)) (node (lf 981886983818403986) (lf 62128917192781) (lf 3309861) (lf 981886983818403986)) (node (lf 3825606697) (lf 136904298930377) (lf 3506539) (lf 3825606697)) (node (lf 35737953558553) (lf 827491) (lf 13087506460) (lf 35737953558553))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524816023593) (lf 15638225095) (lf 10469900316)) (node (lf 5570453523) (lf 1646787) (lf 205616728391734) (lf 138550948364346)) (node (lf 85837127663781805736280076) (lf 123159329734856) (lf 3244331) (lf 85837127663781805736280076)) (node (lf 58827831861259) (lf 1558296054712647754) (lf 3408241) (lf 58827831861259))) (node (node (lf 13356032135) (lf 103916399648923) (lf 1630362445917470794) (lf 917534)) (node (lf 17044108140551) (lf 7047094345) (lf 136904768684216) (lf 1597552)) (node (lf 35736342749213) (lf 5973385299) (lf 3473729) (lf 35736342749213)) (node (lf 62125695688745) (lf 68725718605853) (lf 3391869) (lf 62125695688745))) (node (node (lf 13624369291) (lf 106115557187741) (lf 1990771) (lf 548910)) (node (lf 119309428007061) (lf 99740291233316286277107722) (lf 3195139) (lf 14630649946)) (node (lf 53330676293657) (lf 14564352199) (lf 3539279) (lf 53330676293657)) (node (lf 133602945163411) (lf 123709890863261) (lf 119856431841296) (lf 133602945163411))) (node (node (lf 3154370567) (lf 106115288670369) (lf 2007157) (lf 123157516910646)) (node (lf 50031738707987) (lf 15906611405) (lf 3522845) (lf 16241279088)) (node (lf 417827) (lf 15101272277) (lf 3539297) (lf 417827)) (node (lf 101717107957927) (lf 12986944727638820388896) (lf 123155503644696) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 1859783) (lf 286750)) (node (lf 12013723795) (lf 1745097) (lf 8121131065) (lf 123158187999296)) (node (lf 121506572181645) (lf 63228026183699) (lf 3522863) (lf 121506572181645)) (node (lf 1548459) (lf 121510733439179) (lf 3539313) (lf 1548459))) (node (node (lf 110511187435657) (lf 103366643761306) (lf 1941613) (lf 376867)) (node (lf 10268893319) (lf 15638012103) (lf 1711436585662906428) (lf 16913031292)) (node (lf 53328528793625) (lf 7852466261) (lf 3178821) (lf 53328528793625)) (node (lf 62126769446953) (lf 123709890978005) (lf 3539325) (lf 62126769446953))) (node (node (lf 86321394720907) (lf 139100906021021) (lf 64329148424243) (lf 15033172014)) (node (lf 7969822190145161576596) (lf 119860392116362) (lf 3326211) (lf 15033253984)) (node (lf 123705863938201) (lf 14497235142) (lf 3342675) (lf 123705863938201)) (node (lf 3825639475) (lf 9298167940976811344076) (lf 133050571571216) (lf 3825639475))) (node (node (lf 1187857) (lf 106115221553312) (lf 112434528969722038816768052) (lf 136351656640566)) (node (lf 102814874558603) (lf 1504246261309063238) (lf 3473695) (lf 138554706460786)) (node (lf 1315106070263562274) (lf 16711950553) (lf 3178857) (lf 1315106070263562274)) (node (lf 101167352135846) (lf 123709823844512) (lf 136349643374616) (lf 101167352135846)))) (node (node (node (lf 188423) (lf 136352328261784) (lf 127558517047462) (lf 12885426206)) (node (lf 14161436819) (lf 1468213065706651654) (lf 66528306077785) (lf 138551351017536)) (node (lf 8117414157133615939724) (lf 14295916691) (lf 3391803) (lf 8117414157133615939724)) (node (lf 1941681) (lf 120960977617050) (lf 3342709) (lf 1941681))) (node (node (lf 106507) (lf 35738222026781) (lf 13429788191944845590604) (lf 868387)) (node (lf 819738705199775878) (lf 14027399305) (lf 139104664395965) (lf 868430)) (node (lf 18143888220177) (lf 16443416787) (lf 3342661) (lf 18143888220177)) (node (lf 1466419) (lf 139103053766869) (lf 9663922192) (lf 1466419))) (node (node (lf 10537279629) (lf 16980091037) (lf 134706483716307) (lf 16241279022)) (node (lf 32437673631771) (lf 7315496973) (lf 3547567) (lf 138553498501216)) (node (lf 106113677861009) (lf 14497136790) (lf 3490139) (lf 106113677861009)) (node (lf 7852204085) (lf 9298154428528259072156) (lf 10200793112) (lf 7852204085))) (node (node (lf 936845490254913676) (lf 680003) (lf 139104933028053) (lf 12482887738)) (node (lf 120409073868939) (lf 62128917192783) (lf 3195173) (lf 120409073868939)) (node (lf 12215181446) (lf 16711884953) (lf 3359083) (lf 12215181446)) (node (lf 100617260679318) (lf 1859683) (lf 100066027552796) (lf 100617260679318)))) (node (node (node (lf 11208302727) (lf 1414163272303001626) (lf 13282196222757233557544) (lf 14630469662)) (node (lf 116558434312338) (lf 1646665) (lf 136905574121688) (lf 15033983072)) (node (lf 1288047087694594070) (lf 16309182611) (lf 3350935) (lf 1288047087694594070)) (node (lf 1062952877965000844) (lf 53332555817045) (lf 3449251) (lf 1062952877965000844))) (node (node (lf 2885902347) (lf 68723839311925) (lf 1657386792527921232) (lf 16912449571)) (node (lf 101715631349911) (lf 1663051) (lf 139104060407996) (lf 16912449614)) (node (lf 53328528777233) (lf 14564368533) (lf 3195211) (lf 53328528777233)) (node (lf 63225878437907) (lf 139103053766813) (lf 105562780467216) (lf 63225878437907))) (node (node (lf 5301854225) (lf 1441187618913452064) (lf 134156727894226) (lf 105565330604086)) (node (lf 50031738724379) (lf 13758980237) (lf 3277077) (lf 16912449637)) (node (lf 1008894837687255184) (lf 53332287332377) (lf 3408225) (lf 1008894837687255184)) (node (lf 3825655847) (lf 1585320401323098192) (lf 105563317338136) (lf 3825655847))) (node (node (lf 3422740499) (lf 1728707) (lf 138555110105300) (lf 12483117114)) (node (lf 981886983818403978) (lf 62128917192777) (lf 3326245) (lf 981886983818403978)) (node (lf 7046832169) (lf 123709622395033) (lf 3539307) (lf 7046832169)) (node (lf 66524816023607) (lf 860261) (lf 10469621788) (lf 66524816023607))))) (node (node (node (node (lf 1138823) (lf 66524816023577) (lf 1908935) (lf 133051376877596)) (node (lf 10403094675) (lf 1679555) (lf 2039929) (lf 13087801408)) (node (lf 103914654638235) (lf 114912656949392) (lf 3309867) (lf 103914654638235)) (node (lf 10994520702000933650442) (lf 1558296054712647706) (lf 3457393) (lf 10994520702000933650442))) (node (node (lf 84122371432583) (lf 102816351084699) (lf 1630362445917470762) (lf 16241279006)) (node (lf 30238650343447) (lf 7047159881) (lf 2072701) (lf 16241279043)) (node (lf 53328528793629) (lf 6241820755) (lf 3506497) (lf 53328528793629)) (node (lf 35737416622097) (lf 68725987057749) (lf 3416479) (lf 35737416622097))) (node (node (lf 13624500363) (lf 139101174472891) (lf 7852679267) (lf 1597486)) (node (lf 119309428072601) (lf 120410282221707) (lf 3227907) (lf 136354072559706)) (node (lf 53330676293649) (lf 14564352151) (lf 3162451) (lf 53330676293649)) (node (lf 133603213598867) (lf 139103322218653) (lf 123154966773776) (lf 133603213598867))) (node (node (lf 5301854215) (lf 106115490054320) (lf 68727597867123) (lf 12214681654)) (node (lf 50031738707979) (lf 14832738445) (lf 3359007) (lf 16643981424)) (node (lf 811043) (lf 16711885013) (lf 3195235) (lf 811043)) (node (lf 101717107957911) (lf 123709890961569) (lf 10201415704) (lf 101717107957911)))) (node (node (node (lf 1597579) (lf 136902151184537) (lf 1859751) (lf 376862)) (node (lf 14161207443) (lf 1745101) (lf 8121032793) (lf 12885770304)) (node (lf 6936696433977169445004) (lf 12470512450370236071954) (lf 3162419) (lf 6936696433977169445004)) (node (lf 1941675) (lf 121510733439131) (lf 3539315) (lf 1941675))) (node (node (lf 109960827576454) (lf 102816283967642) (lf 68727060930667) (lf 12482723875)) (node (lf 12282175639) (lf 13490512009) (lf 1711436585126035516) (lf 14630469710)) (node (lf 35736342749201) (lf 7852433429) (lf 3195205) (lf 35736342749201)) (node (lf 62126769446929) (lf 123709890977997) (lf 3383707) (lf 62126769446929))) (node (node (lf 9731940491) (lf 12953559197) (lf 7718330451) (lf 827438)) (node (lf 7969822186296669536392) (lf 1679437) (lf 3350935) (lf 15033303136)) (node (lf 106113677893777) (lf 118761350283414) (lf 3359067) (lf 106113677893777)) (node (lf 3557187605) (lf 8265136760400524181660) (lf 136349106503696) (lf 3557187605))) (node (node (lf 792721505079361672) (lf 1597507) (lf 139104933028083) (lf 138550679928886)) (node (lf 120407060603019) (lf 1712209) (lf 3490079) (lf 138555109113976)) (node (lf 1368103) (lf 15101272217) (lf 3211625) (lf 1368103)) (node (lf 101167352135830) (lf 123709823778976) (lf 138548666662936) (lf 101167352135830)))) (node (node (node (lf 319495) (lf 1531963) (lf 1908841) (lf 548894)) (node (lf 10182981059645553156114) (lf 1646791) (lf 13872496542763149099064) (lf 639043)) (node (lf 8117414155484147122316) (lf 133605361361107) (lf 3473723) (lf 8117414155484147122316)) (node (lf 1548429) (lf 120960977551514) (lf 3211639) (lf 1548429))) (node (node (lf 2885787659) (lf 68723839311931) (lf 16980484301) (lf 917539)) (node (lf 1253401) (lf 15638143177) (lf 139104597410012) (lf 917582)) (node (lf 35736342732825) (lf 14295916693) (lf 3211591) (lf 35736342732825)) (node (lf 32439284441139) (lf 121510733455517) (lf 9664053264) (lf 32439284441139))) (node (node (lf 112710479126669) (lf 1581121) (lf 134706483716275) (lf 16643981358)) (node (lf 50029859676187) (lf 14027432139) (lf 3383707) (lf 868453)) (node (lf 123705863905425) (lf 14094483606) (lf 3539291) (lf 123705863905425)) (node (lf 7852236853) (lf 9298167940976408625308) (lf 10200924184) (lf 7852236853))) (node (node (lf 936845490254913672) (lf 811075) (lf 138555110105330) (lf 119859250413626)) (node (lf 837755303000948874) (lf 53331750412305) (lf 3227941) (lf 837755303000948874)) (node (lf 3825541159) (lf 136904298930389) (lf 3391851) (lf 3825541159)) (node (lf 1515577) (lf 13060808269526108487714) (lf 102265050841116) (lf 1515577)))) (node (node (node (lf 13355786375) (lf 1414163272302936090) (lf 16712016073) (lf 15033171998)) (node (lf 116558702747794) (lf 5973286983) (lf 136905574121656) (lf 1597541)) (node (lf 1318945) (lf 133605361344659) (lf 3375425) (lf 1318945)) (node (lf 3288719403) (lf 53332555817037) (lf 3187075) (lf 3288719403))) (node (node (lf 10403029131) (lf 68723839311901) (lf 1657386792527921200) (lf 12214255662)) (node (lf 101715094462601) (lf 58829979639883) (lf 1139544861982818492) (lf 123159932829786)) (node (lf 53330676293661) (lf 16443482325) (lf 3244363) (lf 53330676293661)) (node (lf 92487031301390908245950482) (lf 139103322218709) (lf 9664225296) (lf 92487031301390908245950482))) (node (node (lf 5301985297) (lf 1441187618913386528) (lf 134156727894194) (lf 13087719478)) (node (lf 50029859659795) (lf 14832771277) (lf 3277079) (lf 917610)) (node (lf 1008911880453062808) (lf 66526963769417) (lf 3473761) (lf 1008911880453062808)) (node (lf 3825655831) (lf 1585320401323098144) (lf 13087473688) (lf 3825655831))) (node (node (lf 5570224147) (lf 1859779) (lf 991347) (lf 12483166266)) (node (lf 981886983751221386) (lf 62128917192721) (lf 3162407) (lf 981886983751221386)) (node (lf 7046897705) (lf 9150593986187708924056) (lf 3342701) (lf 7046897705)) (node (lf 35737953542169) (lf 893029) (lf 119857237147676) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 1908903) (lf 136349911810076)) (node (lf 12013707411) (lf 1745091) (lf 8121131113) (lf 12885540928)) (node (lf 121506840682651) (lf 1728595) (lf 3359023) (lf 121506840682651)) (node (lf 12550758539) (lf 1558296054712582170) (lf 3482023) (lf 12550758539))) (node (node (lf 110510650499207) (lf 103366643826858) (lf 1630362445917274154) (lf 16643981342)) (node (lf 10256632912558071889926) (lf 14027399367) (lf 1711436585663037532) (lf 16643981379)) (node (lf 18144022437905) (lf 7852433491) (lf 3522881) (lf 18144022437905)) (node (lf 62126769446959) (lf 68725987057741) (lf 3473789) (lf 62126769446959))) (node (node (lf 909820593553113227) (lf 12685107357) (lf 7852679251) (lf 639022)) (node (lf 119309428007049) (lf 119860459299010) (lf 3260675) (lf 138553095848026)) (node (lf 88521223381137) (lf 14564253847) (lf 3277139) (lf 88521223381137)) (node (lf 102266796662930) (lf 139103053717661) (lf 9664544784) (lf 102266796662930))) (node (node (lf 5301985311) (lf 106115490054304) (lf 68727329415221) (lf 12214730806)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 3408159) (lf 16912449648)) (node (lf 434211) (lf 14564368537) (lf 3309923) (lf 434211)) (node (lf 101717107859607) (lf 123709823844560) (lf 10201464856) (lf 101717107859607)))) (node (node (node (lf 1597587) (lf 105565532897432) (lf 15235342503) (lf 12214255646)) (node (lf 12013756563) (lf 116561924391106) (lf 8121032761) (lf 12885819456)) (node (lf 8117288054694580748428) (lf 14698586323) (lf 3309875) (lf 8117288054694580748428)) (node (lf 1548465) (lf 120960977617098) (lf 3277173) (lf 1548465))) (node (node (lf 109961364447366) (lf 1548349) (lf 62129722712141) (lf 12885426211)) (node (lf 12282159251) (lf 14564335817) (lf 139104664527069) (lf 15033172046)) (node (lf 53328528793617) (lf 14564368595) (lf 3227973) (lf 53328528793617)) (node (lf 12953460881) (lf 139103322218715) (lf 83572547584016) (lf 12953460881))) (node (node (lf 10537246859) (lf 16980123837) (lf 7718330419) (lf 868398)) (node (lf 7969822190145161576584) (lf 5436448843) (lf 3482023) (lf 133055940280416)) (node (lf 123705863938193) (lf 14497235094) (lf 3391835) (lf 123705863938193)) (node (lf 7852171315) (lf 9298167940976811344028) (lf 138548129792016) (lf 7852171315))) (node (node (lf 936836693155217544) (lf 581699) (lf 136905641320661) (lf 105565599039546)) (node (lf 120409073885339) (lf 53331750412365) (lf 3522847) (lf 120409073885339)) (node (lf 10846928731713944436742) (lf 16711885001) (lf 3309929) (lf 10846928731713944436742)) (node (lf 828762948696850582) (lf 123709555343520) (lf 10469228572) (lf 828762948696850582)))) (node (node (node (lf 581639) (lf 33539064422427) (lf 66528037642313) (lf 1597470)) (node (lf 86321931657363) (lf 13490512007) (lf 136905641238745) (lf 1597518)) (node (lf 8117414157133615890572) (lf 16309248211) (lf 3506491) (lf 8117414157133615890572)) (node (lf 1941693) (lf 120410617757850) (lf 3252619) (lf 1941693))) (node (node (lf 221195) (lf 68723570860085) (lf 16913375436) (lf 16241279011)) (node (lf 84628054144109948558278664) (lf 14564270217) (lf 139104597409980) (lf 16241279054)) (node (lf 53328528777241) (lf 14832836821) (lf 3342663) (lf 53328528777241)) (node (lf 63225878454323) (lf 139103053766861) (lf 100065222246416) (lf 63225878454323))) (node (node (lf 13758603405) (lf 35738221944865) (lf 134706483585203) (lf 16912449582)) (node (lf 50029725442067) (lf 14832738507) (lf 3244301) (lf 917605)) (node (lf 123708011454617) (lf 1777753) (lf 3318163) (lf 123708011454617)) (node (lf 1499191) (lf 1843297) (lf 100065759117336) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 1630403) (lf 136355885498580) (lf 123157785346106)) (node (lf 981870491076804746) (lf 62127843434513) (lf 3260709) (lf 981870491076804746)) (node (lf 7046766631) (lf 123709622493337) (lf 3457387) (lf 7046766631)) (node (lf 35737953558569) (lf 16242204866) (lf 105563585773596) (lf 35737953558569)))) (node (node (node (lf 11208417415) (lf 1414162721943142426) (lf 59930565173323) (lf 827422)) (node (lf 1237015) (lf 4899528713) (lf 136905573990584) (lf 868419)) (node (lf 18144022470681) (lf 8929206032956583854226) (lf 3408193) (lf 18144022470681)) (node (lf 1360113478899417126) (lf 68725987057755) (lf 3219847) (lf 1360113478899417126))) (node (node (lf 11476770955) (lf 68723570810909) (lf 1657386792527724592) (lf 12482723886)) (node (lf 119307817394325) (lf 58829174300683) (lf 3162371) (lf 14630559834)) (node (lf 35736342700049) (lf 14832803989) (lf 3359055) (lf 35736342700049)) (node (lf 102816619585683) (lf 123709890928797) (lf 13087408144) (lf 102816619585683))) (node (node (lf 3154370571) (lf 1441187618644951072) (lf 134156727763122) (lf 12214452278)) (node (lf 50029859659787) (lf 15906513101) (lf 3522841) (lf 16643981418)) (node (lf 319523) (lf 53332287234073) (lf 3490145) (lf 319523)) (node (lf 3691405351) (lf 1585320401323032608) (lf 10201186328) (lf 3691405351))) (node (node (lf 3422773267) (lf 696393) (lf 991287) (lf 133053390143546)) (node (lf 1286173) (lf 123709085556881) (lf 3309863) (lf 1286173)) (node (lf 1400875) (lf 1794139) (lf 3285391) (lf 1400875)) (node (lf 66524816023605) (lf 958565) (lf 123155772080156) (lf 66524816023605))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca377c3170695 0x6b432043fd87fa 0x69c2dd44338352 0xbaa219c4330b6a) (w 0xabc14746f185e6 0x13962d684e48de7 0x1bde08d86f58a3a 0x179a37cc5ad0a39)) (q (w 0x1bee37286cd06c2 0x149a37ec0e10235 0x1bfe12f852789a6 0x19da2ccc59b0b31) (w 0xabc1be459b81c2 0x1c0e1b8828e8e03 0xf82283c5ad0a0d 0x13942ac47058262))) (q (q (w 0x14462d685108e0f 0x1bca384c1f503d9 0x16b42c0470b85aa 0x13be26984ee8e1b) (w 0x97a387c17f0455 0xe843014711834e 0x4b42e247138d86 0x71400847158262)) (q (w 0x13c42ce850c8e2f 0x962286c16b037a 0x8dc2544719846a 0x106421e471b88d2) (w 0xabc1a9471d8346 0x10441a9471f854e 0x62c0c684b68e43 0x1c96288851c8e47)))) (q (q (q (w 0xfac1f6832f0e15 0x128a393c3950726 0x16942ad472986e6 0x13542d0472b8b46) (w 0x1cbe2b0855e8e5b 0x1cce1ef87318a4a 0x147a39ac70707bd 0x153239bc5a30b4a)) (q (w 0x1cee2ac87398b5a 0x144a39ec4d10a2d 0x1cf42a9473f8b4a 0x1d0639c85a08e7b) (w 0x42355c6ab0021 0x1a6c00847438d0a 0x1d1e0c7826a8e8b 0xef4147474984ce))) (q (q (w 0x64c134474b8782 0x1c0a3a6c24f0976 0x1cc412e470386ce 0x3ec00580f88e9f) (w 0x3400780f481f3 0x9e413d838e81f7 0x1d4e0d9821a8ea3 0x1d5635c847f0cbd)) (q (w 0x142a3abc65d0021 0xedc147450b89a6 0x168e2d285a28eb3 0x127a268c4d109d9) (w 0x7ec36844ed86e6 0xa023adc6630d16 0x11fc313475d8a56 0x13ea3b0c60f0ebf))))) (q (q (q (q (w 0x127a266c16b099a 0x62411344fb88da 0x89a3b1c24104ca 0xd523b2c2290082) (w 0x1a423b3c27704f6 0x1b423b4c65b08fe 0x11723b5c66308fe 0x1cb429f476d88da)) (q (w 0x1dbe2d6853e8e5b 0x16942a747718ab2 0x1dd6236849a8ee7 0x1dde11a82330c11) (w 0x1de62f8823d0cad 0x423bdc6450021 0xc4c1a7477d8d2e 0x16123bfc3670627))) (q (q (w 0xe8c35e4781899e 0x15ca3c1c5ff0da6 0x60410e45ad8b5a 0x1c342b947858472) (w 0x15ce37c85728f0f 0x12fa3c4c73704b5 0xc278878b8b3a 0x12fc001478d82d6)) (q (w 0x168c2c144bf8982 0x144c2d285088983 0x7e40fd85ea8a13 0x1e3e392821c8a27) (w 0x7ee31e81fb0c81 0x1682269c4d30a31 0xea425345198a22 0x14fe386853e8f23)))) (q (q (q (w 0x133e2c284cf0a45 0x1d622c2c43f04be 0xce423b470d8766 0x1e4e2c385768eb3) (w 0x60421345158a2a 0x109c28a821c8f2b 0x15d62d285748a2b 0xe5a3cbc33d0975)) (q (w 0x15123ccc27904f6 0x14e22a2c52b0b3a 0xa04160852b0b3a 0x19440d285c88a73) (w 0x10b425641a5834e 0x1e7618b83968f37 0xa3a3cfc42d087d 0x8e42fb47a1875a))) (q (q (w 0x1e9619b828e8f47 0x1e9e16e871f069e 0x1ea619c82b7051d 0x1eae1b18369051d) (w 0x126a3d6c379051d 0xeac3d047af88f2 0x1054231849a8f63 0x7d420a84a28f67)) (q (w 0x13542d084ac8f6b 0xc3c5852a89ab 0x6e43c6452b8502 0x12cc23d41b5836a) (w 0xd3c19883ea8373 0x84610882668f17 0xfaa3dbc1c103e5 0x8b23dcc3ef05ba)))))) (q (q (q (q (q (w 0xabc1f547bb8382 0x1d3c1ee47bd87da 0xf3c14683d08e9f 0xf4617e83e0879f) (w 0xd3a3dfc5610b11 0xcf422d47c1862e 0x1f1618a83930f87 0x1f1e1aa82a9069d)) (q (w 0x1f2616e82e500e1 0x1f2e08d870707b9 0x1f361c780d10732 0xe4a3e7c3170f3a) (w 0x3d23e8c39705ae 0x11823e9c08f0446 0x169427347d58382 0x56417f83ec8b4b))) (q (q (w 0x1f661b5834e8faf 0xb223edc1970969 0x1f761c9838f0086 0x11da3efc23d04b5) (w 0x53c18247e188ae 0xa3414583e707d6 0x135626a854c8fc7 0x10b421147e58706)) (q (w 0x74156802e8fcf 0x1fae0a482668fd3 0x1bf42a7c5a50a9d 0xa3a2d2c0e1070e) (w 0x1eb23f6c37b06ee 0x3541c347ad86ea 0x161c2a847ef857a 0x1c1c1f045778aee)))) (q (q (q (w 0x1fc6069811a8b0f 0x1fce2d781210ba1 0xf723fac39f070d 0x1fe61c287f78e76) (w 0x10f22afc7bf0abd 0x70422e47bf8356 0x106620c87be8ff7 0x1dc61f0877105d5)) (q (w 0x46a3dfc05b0b69 0xbcc21d45878b0e 0x1ffe17986508ffb 0x1752400c25104cd) (w 0x92c2f848038256 0x14ce29982808497 0xf7a402c0ad0ba9 0x5541f7480785da))) (q (q (w 0x16d402d860c9013 0x203629387de9017 0x861a58021069d 0xf6a407c2390435) (w 0x10ea408c43b0abe 0xbcc37888138a7e 0x205e179843e902b 0xf7a40cc36b07cd)) (q (w 0xb7c1f3481b8e76 0x175240ec28f05c6 0x1f6c25c481f82aa 0x14be29782808fb7) (w 0x208621d84c1094d 0xf6a411c48d0912 0x11b425a48258ab2 0x200e401860c904f))))) (q (q (q (q (w 0x20a632280110152 0x202a415c0e1043d 0x3841c3482d85fe 0xd54056837c905f) (w 0x14c414048318696 0x20ce1f9845a8a63 0x96a41ac47b08b5 0x18fa41bc205026a)) (q (w 0x92e07080d50496 0x154a2a2c5450501 0x3cc1cb45538ac2 0x96c37c854c9073) (w 0x7ec10288048a9b 0x12d432b41fb8c82 0x12d237cc399073e 0x5642da483b8e96))) (q (q (w 0x7e412f483d8c82 0x2106104849e907f 0xc7a043c0870139 0x9e4164431f84f6) (w 0xb1e13c82c68593 0x1c2a165c2790595 0xcf40dc470b84f2 0x9be13782928373)) (q (w 0xb02149c2710585 0xfec20d427184e2 0xb0e1ff846a8583 0xc320dec1630379) (w 0x5840c2430d84e6 0x57e0af816e830b 0x1dfa0b7c16507e9 0x58c28643f58152)))) (q (q (q (w 0x11ae3b387a68837 0xa286c3bf0fc5 0x132c00144c98992 0x130e26180028997) (w 0xa262c4c50005 0x13c40b54003898e 0x13c6279816a898f 0x5aa279c4f502d5)) (q (w 0x13e40b544f589ee 0xa06296828082d7 0x1382241c5950905 0x14a426f44e18ac2) (w 0x138e29484e289bf 0x13f226cc59d09b1 0x167c2b244f78b3a 0x13f62cf853a89f3))) (q (q (w 0x13c2261c59f0985 0x167c14044f18b3e 0x13162cb84c48503 0x14ba279c59709e5) (w 0x15fc00145298b2e 0x13d62bf84f48007 0x1322296c5570a91 0x155c29844c98aae)) (q (w 0x140628d85008a5f 0x5ba265c51b0995 0x1f820b7c3f904ea 0x9f400842758666) (w 0x9b6136801087f3 0x4228dc69d0021 0x1a8c00845318c2e 0x15262fc80108a77))))))) (q (q (q (q (q (q (w 0x422abc6a90021 0x16fc00845618d42 0x24c14c80108acb 0x165606d880e8aff) (w 0x97a2cbc1e5038d 0x62c114459d840a 0x2442dfc22d0b3f 0x85e10b84268bf3)) (q (w 0x1a7612e84cf087d 0x1f0a350c1591015 0xccc230477f8662 0x102c1a547a788ba) (w 0xcdc198877f0f87 0x1f8e1b187c28fc3 0x1832407c645051e 0x18f40e0863f0dfa))) (q (q (w 0xbac2a184ef08fe 0xd2c1a78291013e 0x191c3ee8649057a 0xf9c176846f0caa) (w 0x1f8419c83eb023a 0xa3c407845b0f4e 0x12e23f0c64f0c8a 0xc443f04197832e)) (q (w 0x9723f0c645051e 0xe1a407c4330ef2 0xe8c06d84ad0e82 0x93413448438472) (w 0x211e1d187ee908b 0xe2421183071065 0x16c11e883c9067 0x1fbc39c85a1095a)))) (q (q (q (w 0xe643dc842d0c1a 0x194441ec3c30be2 0x212e41683e69093 0xfcc21148499092) (w 0x13543f7484d8b5a 0x12942f887790746 0x81417b858489ab 0x53c2ea85b50866)) (q (w 0x161608e86410296 0x191c32788490fc1 0x213e0a787be9093 0xfcc23048518be2) (w 0x5bc265856890a7 0x19403080a110ab 0x13bc3c9811b0fce 0x1fbc08f85550aa2))) (q (q (w 0x215e15e83a301aa 0xf0c17f814f07d9 0x215c2f887bf10b3 0x18ac321836d0baa) (w 0x215e32786510886 0x183242dc4c10951 0x212642487e110ae 0x135630684d50c81)) (q (w 0x191a424c8490c8d 0x132c2a54857857a 0x217e183845e90bb 0x10d425d48618366) (w 0x191a432c3c110c7 0x1f8417f88679016 0x219e3eb886690d3 0x105c295486b8782))))) (q (q (q (q (w 0x18400980a1064a 0x46c1c38389092a 0x148427287390b32 0x8bc125825b0a3a) (w 0x191441d84bb08c6 0xb3431586430c9a 0x1f8442486570782 0x16b44194061840a)) (q (w 0x12c412d851d0e72 0x214a192c42b045e 0x2192258c1b3060e 0x16142f880d5064a) (w 0x215c32380610856 0x8141f6811d06ae 0x1954327886b0c82 0x21a41f3836d0baa))) (q (q (w 0x212432b87e10782 0x2062030c60d0ca2 0xf04030882705be 0x1863f088490cae) (w 0x1c22192c0e10c19 0x15d421147098366 0x212612284ba9067 0xb54429c317071d)) (q (w 0x21961d6886690af 0x16142bd880d0be1 0x190408e842d0fce 0x195c41a83f30ca2) (w 0xbaa2c2c6550c9e 0xd5421182910872 0x46c230809f07e6 0x1944068860d0fa6)))) (q (q (q (w 0x1dbc2d68599092a 0x96c28e852109ca 0x12ec231822f020a 0xb6432385851076) (w 0xe3c10282bb058a 0xdb418b85d50fa2 0x4741ab88650c82 0x193c32283ed07ce)) (q (w 0x18432483ad051a 0x41643486550fc2 0x1eea21cc2090e91 0x2062290c1c10b3e) (w 0x4142c2c3ad10ae 0x1863f080610c92 0xd52082c31b06a9 0xa44175459f8532))) (q (q (w 0x20363a083848fc3 0xaf4253872d05d5 0x1cdc255472d885a 0x215e23e86549077) (w 0x219e03088658ca6 0x1f92419c8330a81 0xd2a434c42d057a 0xcdc24d886b880a)) (q (w 0x1914147833d0662 0x153c1c2486d90ce 0x36c40684aa90df 0x112c1c2480d8472) (w 0x96a438c4ab0b2a 0xbaa37ac11b0dea 0x135229fc43b0a7e 0x1f841a544d582b2)))))) (q (q (q (q (q (w 0x21d604f835290e7 0x12d443bc42b0875 0x84044877a90f3 0x10c3bd487b869e) (w 0x841c783930112 0x21fe187887d869e 0x2032440c14f1015 0x10b421d480d8746)) (q (w 0xdd443683ea9107 0x2216322828f10ce 0xc14286842d09a9 0x21b41f386470ca2) (w 0x219c322828f06ea 0x11cc3ed44d5910a 0x21b426a8657110b 0x193c322828f10ce))) (q (q (w 0x3441ca44d58c92 0xdd443f48878576 0xa3c43684d510ce 0xaec1c743758c8a) (w 0x219e231849e89ab 0x21c2436c4631041 0x1102438c3a301b6 0xe12444c25f099e)) (q (w 0x1752445c0d50746 0x52c32084330b3a 0x52e0a7811d02a2 0x1be22cec1a104d1) (w 0x11c437cc399032e 0x2172446c645051e 0x60c040830d002e 0xbac31f8383070e)))) (q (q (q (w 0xfcc0e082bd0852 0xc4422d845f0c9e 0x1ce42d6847f0c7a 0x22341ed85590ede) (w 0x1914147832108e2 0x194c32a862b0c86 0x99a42ec65105e6 0x19042ea8251040e)) (q (w 0x1dc2446c1310256 0xd3c14880ad1006 0x44a447c2f30696 0x1dec068824b00a2) (w 0xd4c39c80b10712 0x1dc41f082910ab2 0xc1c18d860d111a 0x17c423f863d111e))) (q (q (w 0x194417983990742 0x223e32482bd0caa 0x152c137827f0619 0xdc04084cb0a6e) (w 0x1bc41c18387002e 0x15643b787391123 0x190c15e888f07b6 0x194417986530c56)) (q (w 0x191c327864910ba 0x12ec12985f090bb 0x12ea447c3990742 0x4f43a7489384a6) (w 0x15162a2830c912b 0x195a44bc2bd0705 0x5c137485d90ba 0xf6a44cc6f104df))))) (q (q (q (q (w 0x11f442e489b8e5e 0x14da42ec6550c96 0xdc44ec0170996 0xe1c37888990616) (w 0xf24147489f8706 0x228e25d88a1878e 0x4c42f8864104a2 0x17c2452c645024a)) (q (w 0x191406a824b1146 0xe0a125c3870c1a 0xa4439c8351060e 0x10ec29f80ad0b02) (w 0xaf423f848d0c7a 0xd842ea842b0c9e 0xaf412548a385e6 0x229430648a78c9e))) (q (q (w 0x22963b9855b07be 0x192417988a3114e 0x195c32a86470ca2 0x123440988989147) (w 0xd74215864f057a 0x14d41ec8651111e 0x190c326839d0502 0xbaa1acc35d06b2)) (q (w 0xd64451426f84de 0x191c32a864b10ba 0x132a1aec6570c92 0xec00b85370102) (w 0x22643788383070e 0x193c20b82bd084e 0x18ac321842b1022 0x1ce43b788a705e6)))) (q (q (q (w 0xbcc1ed85590b5a 0x1954328864b06ae 0x5bc41943d98cae 0x14bc29a85671132) (w 0x223430645378502 0x10ec2c4872f07c2 0x11fc31e8537082e 0x1934215864f057a)) (q (w 0xbcc32b86550c86 0x17c442b88930ca2 0xe641ce839b0742 0x195c323864b07b2) (w 0x1ce412543d986ae 0xf641ae48138ab2 0x10b4253435d8c92 0xa44183834a87b3))) (q (q (w 0xc7a419c6f10706 0x21761a9834b011a 0x474092888d0be1 0x162439783df0c1a) (w 0x11fc246863d0876 0x206a446c2f30856 0xf5c1ae88a7023a 0xd4a447c65706fe)) (q (w 0x2b44478899852a 0x195c446847f0c7a 0x19541b085d506ae 0x193a446c65105e6) (w 0x2234411888f885a 0x223632882f30caa 0x5bc186852d0acd 0x1fd41c184230102)))))))) (q (q (q (q (q (q (q (w 0x129c2d087390b5a 0x193c15e88908a5b 0xf6c2ac876f0e72 0x215c315864305e6) (w 0x20442a488d911a 0xe0c2118037002e 0xc9431f4855870e 0xc3413f826e864b)) (q (w 0xc26185470a6a 0xe0c01b80170102 0x1dbc39c82eb070e 0x1942040c3db0ab2) (w 0xaf432744c3911a 0xe7c1ac86568a6b 0x116a1acc4c30caa 0xd4a238c4710622))) (q (q (w 0x14dc327488d815a 0xa6c29a86430c9a 0x4741ae48918856 0x10ec2c4872f07c2) (w 0x193c15e8537082e 0x190c326842b1122 0xe7442b837f07ae 0xd64261839f0736)) (q (w 0x224c32882f30caa 0xe7c1d086570be2 0x1dea1acc4c30732 0xe3c1ca831901da) (w 0xbac01c829286bb 0x20a405588028073 0x105e058859e8527 0xb6c06280c700dd)))) (q (q (q (w 0x1c2c3ee837d03de 0xce4154840f0b6a 0x117c230835500b6 0x1dec04780af0c1a) (w 0xe4c021887b082e 0x18f43298317071e 0x1954322847f08fa 0xd64324839907ae)) (q (w 0x31e18c877a818b 0x15c216dc31710f9 0xa541a544c3899a 0x167e39883dc8a6f) (w 0x121c253480384b6 0x168c327842d0876 0xf6c2ae855b0f02 0x1954062865105e6))) (q (q (w 0xaec3f088309053 0x1f741c78289051a 0x18fc02287ba8fc3 0x46c3f887cf01a2) (w 0x1754306877b0256 0xd54381809f015e 0xeec14a85f10696 0x1dbc3f0870d076e)) (q (w 0xf6c2b1855909de 0x20a432b865105e6 0x18f43298317082e 0x1954322847f08fa) (w 0x3141ac864907ae 0x194c05687c0818b 0x175423f847d0c7a 0x1924062835706c2))))) (q (q (q (q (w 0x332062c65506b2 0x91411540cd810e 0x1eee119889486b3 0x46a3e7c29906a5) (w 0x22041e947358e6a 0x17e604985f88fc3 0x20da407c80f0c81 0x203a414c5f10ef2)) (q (w 0x16d42f886410272 0x203c414881e901f 0x223c21f480f8c82 0x18417683010866) (w 0x52e0a5880e903f 0x21723dfc3010f7d 0x2172407c28b054e 0x18f2414c28b052a))) (q (q (w 0x97c23f813f100a 0x16d421981fb0a4e 0x207c180871f0b16 0x21420fdc0610c82) (w 0xd2c183860d1116 0x52c28e8739052a 0x192432881fb07d2 0xda432b865505b6)) (q (w 0x314325886500c2 0x19440fd83ee8297 0x1841b486570caa 0x7ee062864b10ca) (w 0xda41f4c3170a6d 0x314325886500c2 0x18414582890fc2 0x192c0a581fb10ca)))) (q (q (q (w 0xc04405414b818a 0x1841b483ef03f7 0x1956062864b10ca 0x314325814b0d42) (w 0x1f860e081ea8297 0xf9a3dfc7bf00c1 0x192c432806103f6 0x192c0308369018a)) (q (w 0x46a402c865018a 0x27c30680d510de 0xa541a58353060e 0xe6408e886500c2) (w 0xf142f8865507ca 0x192c40283af0c92 0x164a062c14b018a 0xed4147414b899a))) (q (q (w 0xa5c1a946558772 0x202e1048264900b 0x8e41ef872b0959 0x19542f8481f8752) (w 0xb040c2829b103e 0x10942b88503057e 0x111426684f30fce 0x10fc253817b08ce)) (q (w 0x1934322842d0876 0x1e042ac85ad0c56 0xf7c2ad85a30aba 0xdbc1a942bf8732) (w 0xd941474467852a 0x2c43e7436586de 0x140e12687ea89e7 0x1eba2b8c20d04d5)))))) (q (q (q (q (q (w 0xb743794837867a 0x10743d746f3866e 0x17c41da865510a3 0x21ca42bc645024a) (w 0x128a432c2bb0716 0x31c1a5486f841a 0x20541478291058a 0x1ebc15d8415083a)) (q (w 0x31e322887f06ba 0x17c2439c23504b5 0x13cc1ef83a9018e 0x195c17984810c7a) (w 0x7c2063c653018a 0x128c43ec3530812 0x223e1058881815a 0x1eba448c12b0baa))) (q (q (w 0x1e0421d841510fe 0x18f444880c70aba 0x31432882f30902 0x3a41c940c78ca6) (w 0xb143bd8319112b 0x10b4063435d86ba 0x972063c6570ca2 0x13543b848a3846a)) (q (w 0x13561ab82910686 0x118c32082090939 0xea425684a70ef2 0x104c0b8835d0be2) (w 0x10ec1b2841509aa 0x12043c085a30c7a 0x19141f0855d0ab6 0xbcc1ab80c50cae)))) (q (q (q (w 0x4ac1b985d48ee3 0x10b43b888a7818a 0xfdc32980c70ca2 0x192432b864f0c8a) (w 0x5ca063c60d0c96 0xd4c209801f03ce 0xe4c162887a82e7 0x6ec3c641e7871e)) (q (w 0x86c0e580650377 0x1dc629384d304b6 0x19422881b70375 0x1b20dbc6f1083e) (w 0xd4c056815d005e 0x150c2c681b70522 0x18fc0d580d30ee2 0x65412486410866))) (q (q (w 0x12ec231822f049e 0x110421581a1096a 0x18ac321864d0876 0x6de2f8864b05e6) (w 0x1fc404f840506a5 0x3cc2c5863f09de 0xc41628395036e 0x79c18383190ef6)) (q (w 0x1074147835d0be2 0x13cc43f8645082a 0x6de062864b1122 0x12ec0f982490391) (w 0x79c21a83190692 0x5cc14a8411051e 0x21fc32881b70946 0x183432984810c7a))))) (q (q (q (q (w 0x31432283f70c9e 0xf820dbc649018e 0x6ee1798357114e 0x79e20a849710f1) (w 0x9740d581830ee1 0x190431f80d3043a 0x12ec117824f0492 0x5c41ae85f1086a)) (q (w 0x4ac26a81e70826 0x18f41b283730baa 0x149c26987810902 0xbcc0dd85630aba) (w 0x190c32686450ca2 0x31c0db80c50c56 0x183432586490ca6 0x31e327864507ee))) (q (q (w 0x215c0c1c2bf0ca1 0x194c06284850ffe 0x60a0dbc6570c9e 0x1ffc1b985d50256) (w 0x195c32780c5090a 0x128a0c1c653036e 0x6ee14a81b782e6 0x1c341db8365083a)) (q (w 0x19141fb80c70306 0x18343258649018a 0xa2c15887ae818f 0x60c41683748307) (w 0x79e06380c507ce 0xeac1d6885106e9 0x314063864903ce 0x79c1d7884a83cf)))) (q (q (q (w 0xdd215fc0c70c92 0xebc1f382bf03f6 0xdac063864903ce 0x7ca063c0c5018e) (w 0x10ea0f3c0af037e 0x15743c084a70f66 0xdd20fdc55b0b46 0xe1215fc28b051a)) (q (w 0x16b43f3435d8e7a 0x10ec4108581088a 0x105432882f3085a 0xe7c32782bd0ca6) (w 0x7ec1ef441f818e 0x19441798451885a 0x8242ea86410286 0x1204251863d0416))) (q (q (w 0xe7c3278653018a 0x192c32b841f018e 0x18340708184883f 0x3441158324896b) (w 0x109c226817f0712 0x160439c85ad0846 0x193c15e842b0876 0x12ec32882f30ca6)) (q (w 0xe641d085f104a6 0x1ce444f4325882a 0x20442c0829d0ede 0xbcc15e88150876) (w 0x10ac452824a8b1b 0x194417983250b1a 0x18ac3218415083a 0x31c32782bd0ca6))))))) (q (q (q (q (q (q (w 0xc96062841f0c96 0x94c4148863051d 0xe842f8849b08e6 0x1914063837f0732) (w 0xc94062841f0c96 0xbcc40983de8b1b 0x190421a81430ca2 0x82c104828f0baa)) (q (w 0x11cc240863d1052 0x194c1bf849b0946 0x31c32782bd0c8a 0xc94062841f0c96) (w 0xbb429f43258b1a 0x20f442e88190522 0xdd420a8651085a 0xaf41bf88510f5e))) (q (q (w 0xafc06280c70c9e 0x10ca20fc657064a 0x1dbc2c084410d42 0xbb417f829105d6) (w 0x1d2c40c83eb10ba 0x105420e865106ea 0x193c15e837f0c8a 0x107c19282bf018e)) (q (w 0x1bfc2a142bf818a 0xbfc32882eb0866 0x1ee440c811d05da 0xdd43a586410522) (w 0x18f4414820902e6 0xafc25181f50902 0x19141fb837f0ca6 0xc94063864f057a)))) (q (q (q (w 0x25215fc41f018a 0x46405c80b703a2 0xa7c04f860d01aa 0xd5425584db0eba) (w 0xc241858003097e 0x5c01b8307088e 0xbac3fa83830522 0x137c3b787390b46)) (q (w 0xf6c2b185590ab6 0xe7c31586430c9a 0x1d3a04ac3570ca6 0x14d404a40b7846a) (w 0xdcc16685d50ffe 0xafc063864506ca 0x141425a4095818a 0xc2c22684c90852))) (q (q (w 0xe1c1c18017006e 0x1dbc39c85ad05d6 0x18ac32183db0ab2 0x47403740b985e6) (w 0x17c41298862853f 0x19141b283990742 0xc2c05c86508617 0x195c063864f06ae)) (q (w 0xafc329864b012a 0x1cec1c34095818a 0x31c29a80948173 0x25606282bf06d6) (w 0x126a063c7890955 0x1ffc04042bf883a 0x2042040c62b0c86 0x202185c2f3085a))))) (q (q (q (q (w 0x1532192c0950886 0xaf4192441f846a 0x195c1cf83570c9e 0x1be404043258c96) (w 0xd5c32782bd0886 0xc9404a80c508da 0x46430640818c96 0xf7c2c08739070e)) (q (w 0xbcc21681fb0876 0x314328839f057a 0xf7a08cc4150c9e 0xc8c1c143258abe) (w 0xf6c2d0852d0e72 0xbcc21681fb094e 0x118c328839f057a 0x193c32b81190936))) (q (q (w 0x46606280950886 0x11363b787391065 0x1ce43c088770495 0x92e17985590aba) (w 0x17c4127813d0c81 0x21343bf44b584a6 0xb8c21d828f0b02 0x12d425c84b70856)) (q (w 0xbcc20e824b07be 0x126c20a82bd0c8a 0x1944062809508da 0x11b437c81190c9e) (w 0x31404a80810232 0x9fc16040818c96 0x13c42c7856d0586 0x12b40bd81d509ea)))) (q (q (q (w 0x1e042d1843f094e 0xc2c1ed855d0ab6 0x46622182f3085a 0xe3a125c0a50235) (w 0x194216cc2e305b2 0x1214315864d0232 0x25406283570c9e 0xc2e1db88268233)) (q (w 0xd9416c81190cae 0x2540628645062e 0x46604086490c96 0x13542c3809f06a9) (w 0x1ffc1c980d106ae 0xdcc2ea860d0256 0x192c0628095062e 0x4641cc80810c92))) (q (q (w 0xc5c16c83648233 0x65e0cb8826896b 0x10b443644d588da 0x1ffc201865108b6) (w 0xe6432b864f082a 0x49430644db8696 0x21943ce80ed0be2 0x129c14985a10ede)) (q (w 0x126c0fd846307be 0xc5c1a782db0732 0x194432b842d05e6 0x193c16d831709b6) (w 0x136e0e082288527 0xa4e06282930129 0x126c20e870d032d 0x192408c829308da)))))) (q (q (q (q (q (w 0x31404a86450102 0xbcc44140818c96 0xd9425a830a8233 0x20420e8060832f) (w 0x992149c0c5012a 0x16b442a430b8482 0x1cb425385a10e72 0x190c327842d057a)) (q (w 0x118c32b84430c56 0x1841bc82930936 0x19240628081012a 0x19043bc80c6896b) (w 0x1841bc83e889bf 0x20425a80c5012a 0x53c0ac84de87d3 0xbdc2da83ef023a))) (q (q (w 0x118c32b83e905da 0xa4c25181f50936 0x254040806106f2 0xfc2149c651018a) (w 0xde430687bf109e 0xe8c2f88399018a 0x192404a808100c2 0xe6416d82930cae)) (q (w 0x25403083790526 0x2ca149c0c50102 0x11b415f42db800a 0x20403083790526) (w 0x21c2040c0c5012a 0x221414740958472 0xa4e2af843e818b 0x10f21f4c28b0799)))) (q (q (q (w 0x127413284150342 0x137e0a68266896b 0xb0a278c20904cd 0xb0a296c52f0b22) (w 0xcac296414b8296 0x2bc1a741d583aa 0x75425345358636 0x20432341d5895a)) (q (w 0x14fe2af83e08103 0x2252138c2710845 0xcbc18f431d863a 0x16362af84408a9b) (w 0x8722c7c31b0695 0xde43a545918e7a 0x12da2dac3ef07da 0xce423c45f18326))) (q (q (w 0xf42315c49d0c1b 0x2da149c2fd0526 0xdb41a940b7873e 0x18fe102866a87a3) (w 0x42325c05d0c79 0x1ccc451464d8082 0x8f4336464f873e 0x194e033865e8ca3)) (q (w 0x195e1b082051005 0x8ec12d81d30955 0x37406f84c883a7 0xf0c1df828e81bf) (w 0x1bc61d087ba8d43 0xf0c1e086510be5 0xce4197845a8ca3 0x1be602d865e865f))))) (q (q (q (q (w 0x2e607080b907b5 0x211237fc3370f41 0x714114472d835e 0x1cf63f4806e838b) (w 0x2160898085022d 0x89a249c493094d 0x4423b8c22b011e 0x178a3bcc10f032a)) (q (w 0x1d6e0fc875b06e6 0x1e6a09dc13b0bdd 0x146611c87850a32 0x126a3c4c70d0725) (w 0xcdc1c9478d906e 0x1e3c12e47a1851e 0x1ebe04580108f1f 0x11823d9c1c708c1))) (q (q (w 0xc5c3d947bf862e 0x1e863e887a08fff 0x198a409c1430bc1 0x142410c475b8eb6) (w 0x205614a828e8a13 0xf8e3cf855f07c5 0x12e425b82e30799 0x20b61d485189043)) (q (w 0x1054231885b0879 0x20fa419c4a3093e 0xaac1a94837834e 0x135c02442b5856a) (w 0x12cc23c4049898a 0xd3c14a87a0898b 0x8a226bc76706aa 0x17c413247a18492)))) (q (q (q (w 0xa3c18a8788907b 0x211623687fa907f 0x212e02e80670b65 0x212c30c80590b81) (w 0x1872426c0711097 0x8f42ff484f80ce 0x184c09785ba90a3 0x34c2fd48558d16)) (q (w 0x180a42bc6730c32 0x216e33e862301a6 0x202432c3a907b9 0x69c343486d9096) (w 0x10ec21e82f310e3 0x1a1c033861290ef 0x614264850490f3 0xe34198831e830b))) (q (q (w 0x11743d3847a871b 0x1e5e3cb84768a0b 0x12ea014c0290191 0x1c8c19e87a7831a) (w 0x11d63cb847490f7 0xbd617a82fd0d69 0x1e5e1cf83a10c11 0x5ba192c3250881)) (q (w 0xbaa2b4c4cd0ad2 0x1f4416442eb857a 0xea436342c9872e 0xf4a3cbc7970bfa) (w 0x12da43fc3eb0f72 0x118c42f488588da 0xa2414583d290bf 0x1e0e3cb87829123))))))))) (q (q (q (q (q (q (q (q (w 0x2ca3cbc42d0c41 0xa3a44ac34f0042 0xc0a44fc2ff0602 0xe52452c2df0562) (w 0xbcc1ef48a781da 0x22ae01580c89153 0xd72456c24504c9 0x10c07a435d81b6)) (q (w 0x1894240860e915f 0x22ce15e861a9163 0xe4a45ac2bd070d 0x5a40de48b781de) (w 0x132427f850f02be 0x86410e801500fe 0x14742838511033e 0x87203fc18104b2))) (q (q (w 0x147401bc511006e 0x1fe0c0825900fe 0x109201bc181006d 0xe7c30d41698302) (w 0x22e618d846089ff 0x3f245dc41d051d 0x82418548bd8086 0x228412984bc917f)) (q (w 0x230610481ea897b 0x174a461c2090945 0x24c0e448c586c2 0x722464c457118f) (w 0x7c40f588cb8116 0x233e159802c919b 0x128a125c11f0495 0x57a155c34b0556)))) (q (q (q (w 0x15b427b82810002 0xfec0bb82c10ad6 0x15ae12182668003 0x8c156c2ad0059) (w 0x18722b6c353019e 0x51638a85b3028a 0x1c5633382f30cbd 0xfba393c3b10e4d)) (q (w 0x1be42db48d18f56 0x234e17983e08df3 0xfda37fc3690dfd 0xcf426243f784fa) (w 0xe36048838c898b 0x15fa0a2c14510a9 0xabc407457f84f6 0x95612a875a901f))) (q (q (w 0x1f72155c36f0555 0x9cc2a2475b8ea2 0x14b61ff852c8a8b 0x195a0b0c1610309) (w 0x49430441858286 0x1cbc1ee46578da6 0x210a46ac3a910ab 0x168c3cd48d7857a)) (q (w 0x5642d948d98ab6 0x130c16048db8c3a 0x171417b86ae8987 0x237615e838885ef) (w 0xd3a46fc2bd0851 0x1d0425548e18666 0xae401748e39116 0x239e044822891cb))))) (q (q (q (q (w 0x1412474c0ad03d9 0x15dc21448eb8382 0x23b61e187aa8aef 0x116a477c33308f1) (w 0xc5c01048f1862e 0x236646c88a891e7 0xe5247ac0a30995 0x13043cf48f781de)) (q (w 0x91c11548f98f36 0x23f60e0822691f7 0x7043f0801f03d9 0x11d623a84b6803f) (w 0x9d613a838d0971 0xd543b382a90f49 0xabc251438d869e 0x70423c42b18562))) (q (q (w 0x23fe0c984748f4b 0x7b2480c1a90b65 0x217c2554903815e 0x18ac461485f870a) (w 0x127430684a28c57 0x24160ab826a8c1b 0x241e02080450f39 0x1272484c0d30bf9)) (q (w 0x60428a490b88da 0x1abc15e86bc8a2b 0x24260708908921b 0x12da487c2bd0b49) (w 0x12043314911848a 0x1ba4240866a9227 0x11f423f86688dd3 0x11f42f446698dd2)))) (q (q (q (w 0x36c07085ee8bd3 0x245606a85f48dd3 0x245e093812b0b89 0x1812367c47d0d9d) (w 0x189a48cc60708fa 0xc5c26b491b80b2 0xa9c15786ee89af 0x247e03386ae923b)) (q (w 0x972490c84f0d5d 0x4a412d4923834e 0x5dc160492583f2 0x694219868e82ef) (w 0xb062168168834b 0x9f413d82871069 0x249e0c388fc8867 0xe8c47149298482))) (q (q (w 0x70422f48e3847a 0x24b60d782689257 0x1fa2c8c591070d 0x11f423f823103fe) (w 0x6640c9807283ff 0x24c61cc8112925f 0x24ce1d383a50a5d 0x2332284c509033d)) (q (w 0x11a42b449358886 0x1f14147446588ca 0x67c00a815e88d3 0x10ec15283e0802b) (w 0x124c1ed415f85f6 0xe9417985388927 0x1e7c0af839f074e 0x168c3c0872f0f36)))))) (q (q (q (q (q (w 0x97428f85230a4a 0x13dc00a4539885a 0xe7c1ef44f7898e 0x24de24484aa8f8b) (w 0x31c2d4849110a9 0x122440140c78956 0x10a2063c0c70916 0x14442d6821d110e)) (q (w 0xfac1df889e8913 0x21643f6848b87de 0xb0e2c982c29007 0x10862568421070d) (w 0x164e2d1877310bd 0xfba3e2c2fd0f89 0xa842954855913e 0xcc19680790026))) (q (q (w 0xf741ef84ab05a2 0x168408181010236 0x144427084d10e5e 0x34c1d4821b0a2e) (w 0xe7c39a40338472 0x34c10d407981c2 0xb4619d81168543 0xfac1f68377113d)) (q (w 0xdde23684b8865b 0x134612d81d90435 0x77e0cf81df0431 0x128a0b4c42b02d1) (w 0x14440ef44e1883a 0x76c28441df8a0e 0x77c28e871903b2 0xe7c25541df846a)))) (q (q (q (w 0xfbc1e187ac8a13 0x24c0e3452b87da 0x217e1fb84128e33 0x1d4c1cf80e10b25) (w 0x108410e488781c2 0x24e615e882e8843 0x10b401b8539084d 0x97428e85ad0302)) (q (w 0x86201bc235034e 0x51c08945398302 0x24f6247843c9277 0x164a49fc4870879) (w 0xaf43ca49418746 0x250e3d683ea8f2b 0xcb24a2c3010e95 0xd4024432d82aa))) (q (q (w 0x12b405080a305a6 0x168c3f88103043a 0x156c27784e309a6 0xd606982390ac6) (w 0x202024c24f1259 0x3ac47d40a380b2 0xb4e03386ba8207 0x4524a3c0670bf5)) (q (w 0x17ea01fc22b007e 0x19c0404949847a 0x253603385ee9297 0x17224a7c8790101) (w 0x1642e7495180b2 0x255615c802c92a7 0xbd42e082f30b91 0x1f2e06a87ca85eb))))) (q (q (q (q (w 0x1ae24abc06301bd 0xcf43d2495980ce 0x257602c85cc92b7 0x183a4afc0670ba5) (w 0x19c35a46538ca6 0x144c31f85d692c3 0x18fe03385de8a27 0x258e35d80670c51)) (q (w 0x3ac4b2c1870455 0x1d96124876492cf 0x188a3e5c3a10f95 0x19c313496980ce) (w 0x205e0d3881692d7 0x25b640b855f1151 0x22a24b7c1a710f1 0x1fd22c6c2f30b1a))) (q (q (w 0x69c2c64971857a 0x13fe27f862892e7 0x25d630180d50d85 0x22a44bbc7310e21) (w 0x25ee4a5876092f3 0x1d524bec0670ec1 0x11f4312497b92f6 0x2606033861092ff)) (q (w 0x260404049838ce6 0x1ab406d85fa9303 0x9740ce821c930b 0x181a4c3c5250a2e) (w 0x23a24c4c5f308fe 0x154037498b8366 0x25961248964931b 0x3da4c7c0530225)))) (q (q (q (w 0x1d924c8c005000e 0x3c43be47658382 0x8f4376499381e6 0x1c07e49958c0e) (w 0x11c0084997800a 0x266e02a810e9333 0x22f24c7c253131d 0x43a45ec2e7010a)) (q (w 0x2024cec3b50132 0x11f435b499f92b2 0x1cfc28e84d09343 0x44a268c4e709ca) (w 0x46431148bd917a 0x10b435a49a3882a 0x22a437249a58d66 0x26a61dd84ba934f))) (q (q (w 0x11724d5c13d0bf5 0x12724d6c45b0e32 0x4942fb445588aa 0x20ae0c0882a935f) (w 0x1fba4d8c1250f95 0x15dc41749b38742 0x19c31045778302 0x26de033861a936b)) (q (w 0x1aca4dcc0590b8d 0x26dc35649bb936a 0x26fe23f8660937b 0x4bc2d849c18d8a) (w 0x25a435a49c3824a 0x24064808622938b 0x1e124e3c15304d1 0x1bb4303862701a6))))))) (q (q (q (q (q (q (w 0x260433949c98d02 0x195e32b86289303 0x272e336847f0dd9 0x273631089a30c51) (w 0x33605680cd11d1 0x4ee4e1813b0b65 0x1fc24e1c1530e91 0x16c31449cf824a)) (q (w 0x11fc34049d18b9e 0x17fa4eac65913a7 0x34c2d849d78242 0x276642d81a90b72) (w 0x9aa4edc2411259 0x27c4e749dd835e 0x179c0a1868e939f 0x4c409585da93bf))) (q (q (w 0x4c40a185d293c3 0x199c23f86e493c7 0x279e02c85ae93cb 0x16ba4f4c14d1259) (w 0x27ae097812b035e 0x27b609581250ba1 0x27b42e981370bdd 0x177c1b086b893df)) (q (w 0x212a4f9c06713e3 0x53442549e993d2 0x26ee45a89ba93eb 0x260c2ac87390dd2) (w 0x27e61d4860693ef 0x27ee2fd83a90d75 0x1ae24fcc9f90dd9 0x53413549fd9342)))) (q (q (q (w 0x27c417986fa84d7 0x1bee1eb83dd07be 0x27c609781410ba5 0x27c42d9812b0b5d) (w 0x28064d286ba93ff 0x280e35d89a50959 0x26a502c0670d0d 0x281e0868113067e)) (q (w 0xbd2504c14d0e91 0x94426f4a0b835e 0x8240e0876284a3 0x64c4d4815a89bf) (w 0x1d8e1338265035e 0xe6408d87070df5 0x11824d4c38f01a2 0x283e4608a0d881a))) (q (q (w 0x1bba22ac40108a9 0xd52508c8c3080a 0x28560f88a138822 0x7a450bc3470825) (w 0x11544788a11092e 0x7aa478c317141e 0x26a41cb4a0d941a 0x53419b83d4872f)) (q (w 0x11a21eac3d71096 0xf5437782950816 0xe5c16280430eb6 0x10cc50687af0e92) (w 0x105c50a809f11e2 0x19c42b43d5862e 0x4ac1ea44698236 0xce437743d5816a))))) (q (q (q (q (w 0x141422f840b08f6 0xcbc1be48f1862e 0xd541a782950816 0xc5c478832f83ca) (w 0x2d41ea820907ae 0x260c37e89bc87ab 0x26a62b184ef11e3 0x93413281910229)) (q (w 0x1c40ca8264941f 0x283c0ad4a11835e 0x1d2450883cb141f 0xd4c1be87010512) (w 0x2c40f880230036 0x26a437d401b932e 0x45a011c3d70f06 0x27d4011499793ea))) (q (q (w 0x230a011c09f0e92 0x7b44608345080e 0x101c0f849a98412 0x2324420849d068a) (w 0x230a4d4c2091352 0x125c50b486b90d6 0x7a422a845b10d6 0x8244d48a15141a)) (q (w 0x26f407087f888ab 0xf5c3c189f31306 0x1412435c12b016a 0xb5c02349a9881a) (w 0x265c0c483cb020e 0x1d24126804f04ca 0xf5c04d801b0022 0xc4418d8433016a)))) (q (q (q (w 0xf5422a830710d6 0x212c0d787c88037 0x265c1e58289005e 0x7cc0588011009e) (w 0xf5c282840d049a 0x104a4dec09b0866 0xa3c2bf8a17856a 0x1ca02bc057009e)) (q (w 0xb7442581af029a 0x93402b89970796 0x26f422c81e303ca 0x2d41eb801b0136) (w 0x21ac188831b0866 0x6e1ea8455060e 0x115405a80231429 0x8e00d83d50256))) (q (q (w 0x102c23d83390695 0x8c197850508be 0x6c22a80b507ae 0x8e20783548037) (w 0x151202bc8c90939 0xf74041835b06be 0x1dcc2ac882b070a 0x139c27282cf0e7e)) (q (w 0x4ac37e85a500f2 0x1cb2167c0e1073e 0xadc1a9432f829a 0xfe215bc02f0fd2) (w 0x8a404483398162 0x137c28282411252 0x103447543d58382 0x7040f687b70412)))))) (q (q (q (q (q (w 0xce21eac3d508ab 0xf5400d4339815e 0x824203862a8037 0x17ea2bfc8c109bf) (w 0x34c28c45a58a32 0x6c2bf462b8752 0x1f4416287cc8aff 0x6c465857e8e5b)) (q (w 0x1f364e486de8aff 0x11f44fd82f30dc5 0x15643e686fb07c2 0x11a427384e50e7e) (w 0x172c23e85cc8f9b 0xcbc3e6486b80b2 0x21ac09580b513e6 0x15fe2bf809f0036))) (q (q (w 0x137e10484df03e1 0x28423e6c1991099 0xa541be828d0606 0x24c1aa834f0fd2) (w 0x1b8a049c1ed0392 0xbcc4fd46e388fa 0x27e23f4c3dd07c2 0x23061ee87e90dc6)) (q (w 0x1bb44fc80350c0d 0x4ac34086a70c72 0x1a9e03389a08c0f 0x1bac30283a90069) (w 0x11f4352867f0c6e 0x27e201ac12b0c0e 0xd437d88c106c2 0x15fc26f806b065e)))) (q (q (q (w 0x212c00d80b50256 0x1a0c0c086e0806b 0x15fe353895889bf 0x212c303c1af117d) (w 0xc2e0d7830a8d4f 0x6c01a86a70afd 0xd637186e48037 0x10040f8834508b5)) (q (w 0x11b448584fb080e 0xe4c02187ae8dc7 0x1d4418b8a0d072e 0x17ea375c0b1013e) (w 0x1c4c17986ad0f96 0xf841cc86eb0f5f 0x11a4272855907ba 0x1b8c04f884b04a2))) (q (q (w 0x1f2e18b8a148dd7 0x2854464824f1079 0x1bae37581ed107b 0x20fc3d4891d00e1) (w 0x117c0d7804d0086 0xce41cb872d0696 0x1efc18b827d0816 0x5a43594043813e)) (q (w 0x1c4c17984bb0ce6 0x15641ee83e10732 0x11a427384e50aea 0xe5e42583f3065e) (w 0xd2424a841502e5 0x12e42308463068a 0x13a42cc81f5072e 0x13942ac83dd0732))))) (q (q (q (q (w 0x10c127809f11e2 0x1bac10481e51096 0x102c238837c8087 0xd261a783550552) (w 0x1d3425d82630f99 0xcbc4254263849e 0x1c041448263079a 0x5c439082b706fa)) (q (w 0xd24188831703e6 0x285a131c3d70412 0x12dc171828f052a 0x1164464824f0972) (w 0xd24188826303c6 0x8244ac80430ece 0x4ac05a83d70dd6 0x93c3b140438036))) (q (q (w 0xd54154837c83c7 0x1b8c4f94263869e 0xade10489f28553 0x6c02180b50552) (w 0x230c20388cc8087 0x1e2439680f48553 0xaa41b7834506ca 0x3d6057809f0ea2)) (q (w 0x3d401a82f313f9 0xf741f083990f5e 0x94423484e50ab2 0x15fa01ac09f1096) (w 0x4ac01a80f58412 0x15a01ac0430036 0x7c40f68a15080e 0x283c3a44057806a)))) (q (q (q (w 0xcdc0e48093011e 0x7b41a782630676 0xf5c0f68057118e 0x3d401a8043016a) (w 0xd5c15440358086 0x24e05a89f300af 0x24a07ac29510e9 0x10c01a80b5056e)) (q (w 0x1d644708476806b 0x442fc82628087 0x19c3db869702e2 0x158c277811b013e) (w 0x2124442839907ba 0x3441eb818d10f6 0x23f40e082290082 0x13cc2ab4093848a))) (q (q (w 0x22141ab83610a6a 0x4ac05a818d0126 0x23f40e082290082 0x24e00d8035048a) (w 0x9d4021838d0971 0x634113835903ca 0x23fc23a88ad086a 0x2122021c2450d4e)) (q (w 0x6240c988fb020e 0x202c278860702b6 0x10c01a415b848a 0x145a00dc0930036) (w 0x9ac2f7403591aa 0x1e7c40f81a11202 0x8243108623085a 0x188c17986290c22)))))))) (q (q (q (q (q (q (q (w 0x15a2021c01b0c32 0x10b4160871b0e3a 0x10c313847d0c42 0x156c2d687810b46) (w 0xbcc1f085590aba 0x18a430f860b0c46 0x24e00d86190c22 0x16ca0e4c24d09e1)) (q (w 0x9ae4f789f1065e 0x24e00d80b50126 0x22a42ae87810085 0x24c1b086270c46) (w 0x722021c01b0c32 0x17bc42581c9829a 0x189c31480430752 0x10e00d809306c2))) (q (q (w 0x27bc4f881c90b65 0xd84313804304eb 0x10e00d80b50126 0x188c48082930b65) (w 0xaa623e86268127 0x78a15bc2090dc5 0x1ba41c342c18412 0xb0430d82bd0742)) (q (w 0x1ce442582510bde 0x186417983e10ab2 0x82431182750c22 0xf5c05a80430c42) (w 0x10c15b80570036 0x1ba410d40578412 0x186c1d089f684eb 0x9442f781e3056f)))) (q (q (q (w 0x2d41eb83e11096 0xbcc02b862706c2 0x6c02186230c32 0x47440089ee83c7) (w 0x78e02180b503c6 0x1341f981690335 0x2bc29887bf120e 0xc5c1a4841703ca)) (q (w 0xcbc0d785ef056e 0xf842ac85ad1096 0xd8430880b507ae 0xbcc31080570c4e) (w 0x6c12786230c32 0x2d4135804303c6 0x15c313897f0036 0x22432640438036))) (q (q (w 0x904114822703da 0x13630b81c1003e 0x1e6c231822f0969 0x156c3c085a3094e) (w 0x17bc1d483dd0aba 0x24c154842d0392 0x18a43128623085a 0x6c0218621009a)) (q (w 0x22dc187847880af 0x1e441cc84ff0bde 0x24e2318629094e 0x169c3c081190c31) (w 0x1054311842d0126 0xd8431388c3093e 0x18a4310805706ae 0x15e00d8043009a))))) (q (q (q (q (w 0x15c08e856b13dd 0x115202bc043016a 0x24e49488eb0672 0x824313847d0c4a) (w 0x15e00d80570086 0x914456815b11fd 0x2d40218057009a 0xd220adc01b07ae)) (q (w 0x186c3df83170672 0xf742ac8739116a 0x21241348399023a 0x8a40c6818901a2) (w 0xf5c0e0892911fa 0x25fc30c8621048a 0x82431383610c4e 0x6c021805702b6))) (q (q (w 0x28242e8401b816a 0x179c02c85af0c56 0x10e2ec85ed0bca 0x18ac2d840578036) (w 0x56e21682930b72 0x54c4a889b912a6 0x1fac40584f10342 0x180c01a878482d3)) (q (w 0x19f436e824d10b6 0x13bc4e740358dce 0xf740d9856303da 0x93430083a90066) (w 0x1b8434f86330daa 0x20b42d841c98cf6 0x56c0d489d90b72 0x63c2b8815312a6)))) (q (q (q (w 0x5a401a81c9049a 0x1d1c278415b80ae 0x56e0ad811d02d3 0x212a0f1c01b0c7d) (w 0x260a128c26702a6 0x134c47481b30a72 0x9343c183dd0ac6 0x9440e4822f07ae)) (q (w 0x27c3e541c983c6 0x1fa42b184ef08d2 0x9440e48035049a 0x4743a4403583c6) (w 0x6cc0194035806a 0x18dc36c867f0c0a 0x254c23e88e90d4a 0x6c021850312ba))) (q (q (w 0x6c021815b1386 0x49448c41c9806a 0x10c0ad85030392 0x15b201ac0350036) (w 0x63c278415b815a 0x21a0e4c1530ae2 0x23a41a780cb066a 0x7244254087815a)) (q (w 0x52401680cc8197 0xd4c188815b052a 0x2b4279834f03e2 0x21a016c35713ce) (w 0x15c043c1531412 0xd41ab801b005a 0x23a4463834e805b 0x15e1ab89e7015a)))))) (q (q (q (q (q (w 0xb402b80870085 0xb600d803506ae 0xb400d85030ba5 0x134c4c58538806b) (w 0x8e4311879b0b56 0x188401a85ef0752 0x1844314801b0ba6 0xdcc440402d805a)) (q (w 0x10e31282a9006b 0x81c2e9832f13cd 0xf7202bc01b005a 0x144439785a1126e) (w 0x8e41d487850a2e 0x27b42e880d30bca 0x17642f685eb00ae 0xb410382090ba6))) (q (q (w 0x18fc2e9402d8036 0x16c2e640578036 0x2b441e88e8810f 0x1bf42fe40cd840e) (w 0x33402b415b8fe2 0xc2c4ae402d805a 0x78c065802d040e 0x17a41ea802c80af)) (q (w 0x1f82065c01b00ae 0x21aa066c1c11352 0x121410380cd0616 0x15e01680570196) (w 0x212a065c1af00e5 0x15c01688ad035e 0x15c103863e80af 0x13402140578036)))) (q (q (q (w 0xb400d85d3040e 0x1e6c361401b80ae 0x10e216881e805b 0x13621b82df125d) (w 0x1b403982b3005d 0x33648d85cc80af 0x27820e4c08b11cd 0xfec26141e393d6)) (q (w 0x5960b2846484a3 0x7fa135c1471005 0x494019416782ce 0x58e0b181b48067) (w 0x5920c1c2af0305 0x10b4365416587fe 0x7fe06d8608836b 0xa4e1df82d107d5))) (q (q (w 0x174a157c1270b61 0x47c3f842b78fe6 0x227c3f683ee8583 0xb4619683ab075a) (w 0xabe15b811f055d 0x1872185c0db0a31 0x4ee09d85c513ae 0x17fa19ac1591095)) (q (w 0xa1c4184349823e 0x6c367436184ee 0x214a1c3c081066a 0x14541cc87830576) (w 0x8e4069842d0a32 0x17fc33b861d0d96 0xa8611c82a081a7 0x17bc30d83a30615))))) (q (q (q (q (w 0x34a185c6110c42 0x24c040801b066a 0x5644a84387870e 0x6c1c386230d9a) (w 0x5644a943878102 0x6c1c386d30c52 0xe363a483878102 0x1d9c44f87ab0f15)) (q (w 0x2c402b439785fe 0x9a40ca8073072e 0x212c02bc207035e 0x6c1c683870d9e) (w 0xc2c31142078102 0x1b4c06986cc8617 0x212c040801b00ae 0x81c04980810e92))) (q (q (w 0x14dc1474057870e 0x81e197886c81a7 0x267c313405780ae 0x1dfc41a405780ae) (w 0xe360d9882a870f 0xadc2f781330b65 0x1cec45a4133855e 0x36c1d088a9055f)) (q (w 0x1ba4484861a856f 0x10de06d88b487ab 0x1156040801b1241 0x1154232c15910d9) (w 0x1154024886c88ab 0x6fc481404980ae 0xa0c13d836088ab 0x27844f1861286c3)))) (q (q (q (w 0x1c4025815c88d3 0x25bc0cf447180ea 0x19bc0a185d888eb 0x1256025893a88f3) (w 0x110225ac5270e21 0x123c25a44b78a7e 0x69c1f084b70ac6 0x130e2a98986896b)) (q (w 0x1104274c4cf0e21 0x140e0d3848d0922 0x14de01588a1131d 0x98a29fc9af0c25) (w 0xc340538321016a 0x132c001854b09ba 0x13bc37e801300fa 0xf743fc8563060e))) (q (q (w 0x131a001c0e107ae 0x8c4009806909b2 0x1bf445481ad0356 0x13bc2ac825f04b6) (w 0xe142aa87390a4e 0x123c220406981c2 0xd8400840a784be 0x4f409885ee816b)) (q (w 0x4c430c42638a7e 0x4c429843218d0e 0x8cc0c243618e86 0x131e1a08114891f) (w 0x13661cf8235018d 0x1376047809108c1 0x14fe31088b50c31 0x152e39f8235110d))))))) (q (q (q (q (q (q (w 0x145c12d87090435 0x70c45c45178a4a 0x3c40df87a08387 0x15a6162838e8aaf) (w 0x15ae13d82770695 0xe520c1c1830609 0x872182c2c501e6 0xce4082456d89a6)) (q (w 0x1d6a082c3f707f2 0x69c21e43398ad2 0x17ec15086728ad3 0x1aa414742a18c32) (w 0x15aa2bac36b06d2 0x146433a457f86d6 0xc543ad45198d82 0xa5c1a64315851a))) (q (q (w 0xd3611e879a852f 0x1666377856b1029 0x1a0a2dcc20f093d 0x17d433d867d069a) (w 0x17ae351828e8bd3 0x1eca302c4cf04b1 0x181e13e827b001e 0x1b8435d88b50d8d)) (q (w 0x7fe0ff86c68c57 0x1b0231bc2d7058d 0x18ac1c2802d805a 0x13d233fc5a30ee6) (w 0x74c1ff854702f2 0x12ac193830d1146 0x10b446b430d84b6 0x1a34343869307ff)))) (q (q (q (w 0x13d634785f70d12 0x18842f783ff0c45 0xc321ffc61b0c32 0x48c2d840838106) (w 0x16c2e14547825a 0x1a9623f86de8d3f 0x153c353c0e10709 0x11fc2db46cf8dfa)) (q (w 0x1992066c05d019a 0x6040ef46a58d4a 0x178c48b861c83bf 0x1e435646d593fe) (w 0x1e436546d98d5e 0xc8435746e3921e 0x1bae09887688643 0x1c0636581310d19))) (q (q (w 0x106a384c1310d11 0x72c0ee841b80f6 0x96c37e821b02f2 0x149c27784d31146) (w 0x38411a8a030b56 0x186435886ad0d0e 0x20bc3a0879a8397 0x1b2c486861d046a)) (q (w 0x1c4e34586cd0d7a 0x154e04f85530a2d 0x1882384c7090c35 0x5042f247018e02) (w 0x1c6e39b88728283 0x1ce42d0879b13c9 0x13d635084f48e3b 0x1c8615e86e90b21))))) (q (q (q (q (w 0x17dc2ed811f0c25 0x174609485d08e5b 0x1d1e06d82390b21 0x1a223a6c0491395) (w 0x50c2f247599026 0xbcc1f147638d1a 0x52a05bc0b70d1e 0x5e431a86d7064e)) (q (w 0x74c439879b0a12 0x10b410b4327846a 0x2dc193868f0f36 0x149c45a82bd0706) (w 0x15642d687390ac6 0x2de1ee855b0b46 0xc9e34482350059 0xbcc3c2c89b0b51))) (q (q (w 0x72a3c4c6c3064e 0x184a0e5c6bb0642 0xaf405b882f09b2 0x13661ee85590e72) (w 0x1a9c11a807d0619 0x1884319868d0dfa 0x13bc39c85a309b2 0x158c2ac855b0a4e)) (q (w 0x1e143cd407d87ba 0x8d4098862305e6 0x184c17980b8861b 0x1c0415e830d0d1e) (w 0x1f61eb878900fa 0x9a40d08a0b07c5 0x156c2d18a03045e 0x1acc35a86bb07ba)))) (q (q (q (w 0xc3602487548173 0x1366117859d07c5 0x197a3c2c0490d49 0x10fc05281a11016) (w 0xdf42ef87810db2 0x5340a4855d05ea 0xe6405c83dd0212 0xf2c14483cf06ae)) (q (w 0x1aec4d2833707ae 0xcbc2e040b98d6a 0xf3c30c80b9025e 0x24e431140b987ae) (w 0x85c45a41098d86 0x4be2d68739057a 0x196210bc14d0d3d 0x1d04423469f88fe))) (q (q (w 0x1a0c33d85f50bd2 0x1e2e09486848db3 0x1c823abc47f0ead 0x1c8611a89b50302) (w 0xaf40c087471299 0x29437b47478f0a 0x16c2dd46f7924a 0x1d4e3a985928f23)) (q (w 0x14e421484b10705 0x1ce428882bd0302 0x130c35344298b5a 0x1c2435e44b181c2) (w 0x147c28887528987 0x1c9443947538a3a 0x154c45a47258436 0x384365876b121e)))))) (q (q (q (q (q (w 0x1e861f983868aa7 0x1ea634382351405 0x34a3d7c71d1169 0xf0c11a8869060e) (w 0x188c3098621077e 0x1ece1cc861907fe 0xc1c22f833d08f5 0x1ce410d86a70366)) (q (w 0x8d42d585a109a6 0x3841cc86870f52 0x1c8639080808f97 0x1ece3d9894b0f95) (w 0x24242fe85190101 0x8144394519842a 0xd4c05685e10252 0x186c28c86a1052a))) (q (q (w 0x1b142d585271382 0x1ecc3618689064e 0x110c0e545198732 0x1dbc14882ea8f67) (w 0x1e6c18385a10696 0x1a943e5c2f310d2 0x24e23e6c76b13ca 0x1fa63b086a50e3a)) (q (w 0x189c21682f31045 0x269a3f5c6210c46 0x152c09880c70ab6 0x1ecc389807d0fd6) (w 0x1fae1cc8443046a 0xbcc216882300f9 0x1a2c34786910d1a 0x110c1cc87eb0d0e)))) (q (q (q (w 0x1e0424681188fd7 0x1b1436087890b4e 0x1af435686c3064e 0x14661cc85190fd6) (w 0x8bc3c0859d0f3d 0xbb41c187e50aa2 0x54406983ef060e 0x210c4c483bf0786)) (q (w 0x27942168755057a 0x14641cc80490f0a 0x1e2600d80808b3b 0x9423f2c6af0eaa) (w 0xa940bd84930c72 0x16841ed843b0f3e 0x10b409785590b02 0x2794352823705e6))) (q (q (w 0x1f9402487cd0ed6 0x10ee28c83990b3a 0x10ec2cec0491381 0xc041f7443b8a32) (w 0x1bf40bc841a8a33 0x126a20dc8731146 0x18e61df83c31176 0x169635a85a50d65)) (q (w 0xa840ee81cd0835 0x134c0ad87df0202 0x16ac09184ef09c6 0x85435887a90bf6) (w 0x1c8411a86e907fe 0x1ba427a82350ea6 0x40622183991122 0x107414a8453036d))))) (q (q (w 0x6de31c86a101a6 0x4041df81cd8786 0xa9412842a18876 0x19fc041821a8837) (w 0x22a42b1855b09a6 0x1512041c8a90e56 0xe0c1ef82f185e2 0x147429287390e5e)) (w 0x9c7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,185589334750853227319267956753510406357725025021452298),(10,91284746309640615218200616),(13,106115153797167),(15,1094477526137757831),(16,14497235079),(17,124808663982230),(20,65289410570967669760229511),(22,14020507349463677485116),(25,2535548817783202240660741470543901),(26,136901547188377),(27,20771479611373918284407259527203119136),(28,827043686533867342118183862342),(31,66497856896835771717288075),(33,309519165923789306921090285597),(36,16644579511),(38,138554371211409),(43,138555109679287),(48,133605763907630),(52,84565774196361418540225061021830925669907941208350730),(60,309514329630138465305336471574),(62,4422040700354287895951776827433019),(63,155186539079191546771280519075977541050402),(64,46),(65,1961782881009946481512799560465741645011123552843177656346),(66,8117414157133615882380),(67,1116971880478793759),(73,9298276039460818215095),(74,940939013525403965817992208413),(81,253969),(83,911220587444230069240163860512),(90,9150593967491581558918),(91,2141041700183132687236203278271213577892749344),(92,623988580995123170176947306555),(98,9335174018564219273410),(99,37783396411922745173442592),(101,936854836103749772),(102,1116992772810334255),(105,972894081839104194),(111,122407096840658888262115334),(122,14497161239),(124,119859250954395),(125,107214867234971),(128,343045005720767334203326411375103403843643),(129,102815746990219),(130,1022425979346305158),(132,104580126681543549288833083),(140,111225787599529900205940815),(151,1022571117394871315027036971067),(153,85772108693537),(157,123155772473377),(160,684605423986417681),(162,123158188392481),(165,297140974715023048830643142690),(173,86446239585456102966550550),(175,111234162421339913628229664),(176,19949416053143155257720838),(177,247607957310063223078670909446),(178,563016481727340584),(179,299613830707999702000601530415),(180,1121502422436864160),(181,1819509228529057826),(183,23757471843),(185,1044959372861030585),(187,1621361843598065703),(193,9298280542511763652752),(194,4464548965583463874585),(203,9335174031209609765058),(210,105562780344367),(218,1008875043591921760),(219,5050921698178590417474018679996573),(220,136355885326525),(221,1121523865732448457),(222,11289920813158069854226),(225,133605830877331),(226,1094478076094660755),(228,103366643605651),(229,623989487689375247727099232315),(230,616567590109691213070558838941),(233,114859759342597481028821024),(234,517249969341432039186687935647780430217282),(239,37782879758955350617096239),(241,797220703438118943),(243,102816619479187),(253,874060931337305936670510252112),(255,9298140883638609731611),(259,1581213),(264,9150454358654328242328),(267,65893578337375599618285599),(293,10551785325185745502233),(296,4427691495237074878498),(298,8265118726203019632697),(305,105563586043937),(309,1013416579323601041),(310,80273610948675),(311,12323893258702270578760),(312,7343049349592778218679346689310730),(314,11585257889863274291250),(320,14499591248083033849922),(329,8301994203254759858316),(331,972892981723054215),(335,936828446482432033),(336,343045005720767334204138077141337088155707),(340,16643940382),(341,136903292166328),(342,109411071762566),(343,13023883251782714515482),(344,136903225057464),(346,15638012054),(347,279806791223248854758038175773),(351,136905573990601),(352,10551803339584254976022),(353,15053083660431359901748),(355,14631403723),(356,120410617364618),(357,14631395466),(359,170160127129874611701270693198220056797206),(360,8302021228151058931857),(361,138546786983967),(364,130306826453197),(365,819738705199775883),(373,12322906976431257542726),(376,2312442312143698056887411757645842),(378,9664471121),(379,1008885488952279121),(386,990912328303599755),(389,8043618171438351376414),(390,16644579406),(393,118761551216787),(394,133605428519125),(398,1094495670428213395),(399,1089990970819895442),(400,123158187851809),(402,34155991763780352531103776),(403,114855996508565763068215355),(406,1013430875457790097),(407,12953297041),(410,123708011454511),(412,120960977617035),(420,8264843959342521901081),(422,114852565058373786924490781),(428,1139516821147566234),(430,11621863147636018077725),(432,7084207325725359611937),(434,136903761952962),(442,123708749971502),(443,1139547611231649980),(451,9298276039463033086162),(454,94907281256061970101428255),(459,1013424825862111377),(487,1135030266232520860),(488,123708346933398),(490,119857236893723),(492,14020088509751939129436),(497,2535581007247682056356713288040480),(500,8265136760399987286172),(506,14295441555),(507,1982691),(508,124804368777350),(510,1639378441399517260),(511,981870489062826014),(523,14094360711),(524,13577348635934797078569),(525,4427691504582923714594),(527,12802603372845937917984),(528,63145348290970494991996903881989120026),(532,8377236837509392865375709563412527),(537,138555110088899),(539,104576031414278396255363101),(540,136902151168160),(541,5111781311830104479823838317617211),(550,1022603758613384357447966777418),(552,5050854819189338528897934677377056),(554,102816686727315),(562,15101075617),(563,16711753878),(564,105563317608481),(565,121510129442966),(568,554660008826812765283393036424),(570,11142698173774585741350),(572,7084387477404552478753),(577,215512333041718),(580,1022604971449958754996294475818),(581,8302007717352176853137),(583,36573585126059735993524249),(585,7708187196958688130282974519984208),(586,66497856761726133561598091),(600,1866207013408481267291075471736863),(602,299615645240530850851462701088),(603,34155991763778153507848224),(606,9335151509361906958493),(607,14351864145614343323654),(608,3121521),(609,1008926176184057889),(610,134706416558269),(611,74054823978158554413744268),(612,14942159955973048975366),(613,15089733908562725388294),(614,1842027226665910306),(615,3023169),(616,86742825904327642453377050),(617,3547451),(618,139104933011676),(619,133605360877718),(620,262724574358461199358865329435243954282528),(621,1094478076094898330),(622,133605830647955),(623,1135009369000632363),(624,136903694819512),(625,3579424789740798531007298095224795980231868434),(626,3383583),(628,13614206068893428342816),(630,136905573728409),(631,3547423),(632,1121502422705299616),(633,14497013895),(635,6125535304633078786466832821059618),(636,3219811),(637,1139547611231617208),(638,3219787),(639,1135026959375114270),(640,3350823),(641,36574175408367542557073440),(642,1135043461848514738),(643,3383599),(644,14020088509750865256508),(645,3547439),(646,123709555384477),(648,3383611),(649,1116992773347090489),(650,32644945066126123295170586),(651,1059731987518848873676346228762),(652,1013428676904353937),(653,80273610948709),(656,133603213631642),(659,3547457),(660,14647165200672710262850),(661,9187491972985744785565),(662,297140974714950986839901093940),(663,14942313105852063088706),(664,80273610948638),(665,15052993570294320398402),(666,133605159788691),(667,626456298684318982015147974793),(668,11585037196439035723823),(669,80273610948720),(671,1558296054712221722),(675,702640711069343775),(676,702641815480746012),(677,1032515439619671655611617468447),(678,1089990971155439762),(679,2842911),(681,337597328316792063823875062402944399048735),(683,1139531114798833811),(687,3023201),(688,80273610948714),(690,657604719695413264),(692,13577312604388730609711),(693,1769667),(694,1950091627960025114),(696,1121502421899804825),(697,2974017),(698,1013429227398725752),(699,264948790484262715057731133471),(703,16711950531),(706,1121529912979316941),(707,29319698112917294823981078),(710,34155991763780352463994912),(711,133605159911571),(712,27808651491857247890653210),(713,1032515441575152628765896966170),(714,11585118278274758623261),(715,837771247530205330),(716,1094495120471523532),(717,8264979067335235330075),(718,136354073157722),(719,1445708812874612768),(721,3416445),(722,47152719065363015832821786),(726,3383659),(730,9335174021313266729120),(732,9187577545776577298584),(735,12550815898),(744,5756068733877083168796),(756,114857250860158219983527994),(757,116561924391024),(760,139104597016753),(764,14161502355),(770,1661864000654606384),(771,133603750527158),(774,1135044011537268920),(789,12766281925968196763674),(795,14832845003),(796,75264635295550063076982941),(799,83566038081560),(805,100060860170257),(806,873792346357121158),(807,309514329630138468605683433504),(808,68010231737541454230691894),(809,12214255663),(810,995415927595483293),(811,1135030261869674529),(820,16644980918),(846,34156139261156903793066016),(847,102266796187706),(848,1013431425616593053),(850,16644489322),(851,12765561280206010277919),(853,1134987379708313724),(871,27808651527885493341773846),(874,123155504037921),(876,5111627780966336684048071331889183),(881,37220919410986574142850663091255107606),(884,85768014356507),(885,9150449851750460694559),(887,133605361385670),(888,29319808829428677921341469),(889,121510599205058),(890,19647258430245742634549270),(891,19647258425742143007178777),(892,100065222246431),(893,12987624804168506245152),(894,10551947470165694996502),(895,1013431426891849922),(896,123158188081185),(897,119310703411353),(898,12986944725439260139551),(899,2892063),(900,981890278393331745),(901,119311240405195),(902,1139532216458084546),(903,103366643630123),(904,11806425149669892284448),(905,67707889543595225523126331),(906,100062068351030),(907,8965991420966902775942),(908,116010960470195),(909,14056981969858187427872),(910,104883465256353499682930748),(911,14027399318),(913,16980541611),(914,309504657079788838461712367642),(915,8302021228151058964634),(916,136904768422041),(918,864776900563173409),(919,3514721),(920,2892097),(921,1445708812874547232),(922,29319845686869884500394006),(923,3121473),(924,3383643),(925,2892123),(926,7674741838960152158348),(927,3416379),(928,3121499),(929,864771402066083904),(930,1008886590141939808),(931,5030515473713497487295193381560367),(932,12953518240),(933,1139534415615557826),(934,138555109679228),(935,29319845722916825407553568),(936,14765744323),(937,794830952076856124832513220634),(938,16644489294),(939,819735405792379001),(940,8043645190835213647905),(941,120960977617100),(942,14315123807345938333762),(943,16643448862),(944,16644489246),(945,864774698453180449),(946,1139544308938367115),(947,1597590),(948,136352328237120),(949,136354475720800),(950,1139547611231699122),(951,3383631),(952,103366643761299),(953,3416411),(954,1139547611231748312),(955,1134992872366907451),(956,990879889489084564),(957,80273610948654),(958,80273610948686),(959,133605831188693),(960,3481969),(961,1135030266030686301),(962,16644579434),(963,3023211),(964,12953509985),(965,878307482668359705),(966,9298280542513307295960),(967,19647258443765338347929626),(968,864770298594459679),(969,3481963),(970,109411771653779054783848495),(971,68727060930590),(972,14698438810),(973,14020088508102268911676),(974,133605361270938),(975,13577366650333239574576),(976,9298276039462697451619),(977,7084252354570109820987),(978,9298262511619103187123),(979,139102986404011),(981,123709622419650),(982,1121520016837673154),(983,5030488229662794024129115953004570),(984,1013431426891710658),(985,623995230308496482571458822203),(986,136903694032953),(987,1094477526070509718),(988,123709555318944),(989,29319845722916825340444701),(990,123709823721632),(991,133605831172274),(992,133605361385622),(993,15235481810),(994,106390084321065885076029457),(995,14094508182),(996,995408229403074696),(997,4381309993554684600886126585700412),(999,14496743559),(1000,120410617782426),(1001,851278746333962378),(1002,1094498968359362743),(1003,1013430876196315281),(1004,136904298872982),(1005,16980541660),(1006,990912328639283394),(1007,11806479192865420607517),(1008,1094477526137757862),(1009,124809670992082),(1011,13356005721448725102666),(1012,614073270222441481603601891387),(1015,104576031414278396255133725),(1018,12765709902292852490266),(1019,1562802403186245664),(1020,29319845736440270149648410),(1021,1099011914909311159),(1022,13577312604388730871887),(1023,8966135553747634798738),(1026,118760745910407),(1027,1585381974309830688),(1028,1013428677374058641),(1030,4612208486017445355549),(1031,133055538405577),(1032,34156139369260889183813712),(1035,111225344855148633803726895),(1036,136904298954960),(1037,1562802403186180128),(1038,8744770119615970345154),(1040,76473561110659443088392348),(1042,1855536378965327952),(1043,1139547611231781084),(1044,133055538462921),(1045,94904624852840169098043423),(1047,12765561280205473407007),(1048,74961665912330613857763511),(1049,616559428347343398083389521968),(1050,9298276039463033012434),(1051,96718234826095207838384153),(1052,986403780672577675),(1053,1445724207648047164),(1056,1121530462130938039),(1057,4612172457219889520669),(1058,9335174031210079281335),(1059,104576695564619044209549341),(1061,1179695),(1062,936845488912662575),(1063,123151745409071),(1064,8264843975289668640829),(1065,133605428519114),(1066,8302007727250063229073),(1067,102265051004955),(1068,123708816728209),(1070,1089990971088339142),(1071,133056477839526),(1072,134156726722611),(1073,139102986543292),(1074,12987070831177165439005),(1075,136903694680181),(1076,309519165923766794971811274812),(1078,144),(1079,1121523865061171353),(1080,864753256096997423),(1081,11806479192865622130720),(1083,111228259463236327041671215),(1084,12885426223),(1086,1049457472782655638),(1087,76170628652458287555674268),(1089,13577366650333239771216),(1090,1139547611231781052),(1091,8458542304514273450104985848602655),(1092,34155991687204313848217632),(1093,12765709898993713274909),(1094,118760544854169),(1095,136903694672025),(1096,1135028616763613340),(1097,139104060407965),(1098,972892980448002194),(1099,12765628834750780817487),(1100,14497161366),(1102,12064490416065755627530),(1103,1013426478418247825),(1104,1139532215182966941),(1105,11806479192865622065184),(1106,130307766091985),(1107,990912328102027403),(1108,12987016787981905813536),(1109,65289410570967669760229521),(1110,1139516821147680944),(1111,914332989407846546),(1112,16241836062),(1113,981843547941068830),(1114,12765628834750780792858),(1118,39216688545572550453213186462837874828),(1122,684613670324084766),(1127,114908629901446),(1128,1013424279059447968),(1129,12987016787981637378080),(1132,309519165923789313519502458912),(1133,869283245211238416),(1134,12765628834200420999194),(1135,13355924648408021327914),(1137,37783211917454912755327005),(1138,128103306305670),(1140,101167352135833),(1142,1013431426757443741),(1143,138554908754131),(1144,86446239720557494717898774),(1145,133605361385607),(1146,1012654900665982928595003260938),(1147,990912328102273181),(1148,37783101309053563100954672),(1149,102815746990234),(1150,1094478076094898346),(1154,1013416031379914905),(1156,981870484633411611),(1157,1139547611231748280),(1158,1008926170479853643),(1159,264946977058585753522872246294),(1160,1139544861982597307),(1161,123157517066336),(1162,6862891406993494630427),(1166,133605361328329),(1167,123151745146911),(1168,15033172015),(1169,11806425149670160719904),(1171,1094478076094898315),(1173,1099011913835569335),(1174,106115489857681),(1176,6936696433977169379421),(1177,122408351372412926619615298),(1178,837770698042949747),(1182,13577348635934797013040),(1183,13577348638134156230704),(1184,1032515441575152628214060523546),(1185,9187491979583485919392),(1186,9335065932723253690513),(1187,85765061337116),(1188,702630266581557309),(1189,647199),(1190,85767208951836),(1191,1572928),(1194,128102769434758),(1195,122407096840666035289055259),(1197,9298262516566905512115),(1199,83568185696280),(1200,7516577823),(1201,16912449583),(1202,139100771532939),(1203,103366643654795),(1204,7516839983),(1205,136347495555119),(1206,279807093454708262015361998880),(1208,104576695564622343550132250),(1209,279805884528888647386187292704),(1210,981870488190181403),(1211,13023910258534722691104),(1212,279803768724178326555694850080),(1213,2031798),(1214,136351656304687),(1216,1523770),(1217,12482723887),(1218,981870485908709403),(1220,136351656935452),(1222,7674768860558251925640),(1224,119857237680263),(1225,986391133134307406),(1226,9298275991627162460221),(1228,61057911992935981476053126),(1229,66498483964537087903039633),(1230,66196547657538609962229900),(1231,16643981343),(1233,111229772150293016527626270),(1234,8389501006),(1237,702614873418768417),(1238,1099011914909302966),(1240,3579078226246335963158),(1241,104576031436796394391986205),(1242,7114186799),(1243,119852807872559),(1245,12765561280205808853018),(1247,119858982232154),(1248,136354073067610),(1250,917551),(1251,869298093987930257),(1253,138555109589116),(1254,13577938673455942197278),(1256,138548129792079),(1257,136351924568119),(1258,136351925583930),(1261,106115422748817),(1262,106115221422225),(1263,864774698855833633),(1264,864774697848676383),(1265,83569393803297),(1266,16644489328),(1268,106115489833007),(1271,85772108308513),(1274,106113677893679),(1277,1134992874514653262),(1278,16644980814),(1280,16912326734),(1281,1711506403040542780),(1282,105557411618847),(1283,56825417187140972361957516),(1284,106115221397649),(1289,14094229654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c0e981790295 0x2dc19584e310e6 0x12b42558431057a 0xc8c17782f08297) (w 0x1ce4397838307be 0x2dc0a585a10b52 0x5ec20d40b7857a 0x16043cf83db0232)) (q (w 0x10b409782f30ab2 0x1a1c347868d0d16 0x52e11a82370c5e 0x2dc269807b0435) (w 0x4c42aa84e70dfa 0x188c08480e10a96 0x1a3c22186350dae 0x1d4c04140b78f96))) (q (q (w 0x1a3431080e10262 0x2dc22186330dba 0xa840a587130396 0x10ec24284430732) (w 0x2de04585968107 0x22d20a5c20b11d1 0x5ca0bcc79b0e82 0x107414a82b108a6)) (q (w 0x71c200845c82e7 0x171a0bdc8410936 0x1d24197820d0282 0x1cbc36e86cb1152) (w 0x12ac2d085a90852 0x20403385a48283 0x72e1ff86e90732 0x18e4069817307dd)))) (q (q (q (w 0xefc1e181510d42 0x10ec04181cb02e7 0x6042b685aa8397 0x18643598a0301c2) (w 0xa8639f8886846f 0x126c0bd84050b1d 0x5ec231814082f7 0xf3c1cc89f5046e)) (q (w 0x116a0a0c2150102 0x2020bdc49b0806 0x294167423793ea 0x1acc2ef865f0563) (w 0xb3e35786b10c32 0x10b43ca87871345 0xbc6311861d0c42 0xfcc269838d08b9))) (q (q (w 0xaf445a85770aaa 0x294371432381c2 0x179433282f30256 0xbc419186dd0d96) (w 0x127c24d820d059e 0x32c42542cf8886 0xcf41e582dd05ca 0x8bc11b84f1059e)) (q (w 0xf3c1cc80810282 0x5063cb86228197 0x10ec04181cb0195 0x32e42089ac8107) (w 0x228c0e5c1a70101 0x5ec1a54237823a 0xbc6198833d059f 0xc9c2d58527046d))))) (q (q (q (q (w 0x1a24361839910fe 0x20c21d82f1039a 0x1cbc38488a8839b 0x73435e83270b52) (w 0x20c36186ad0732 0x204033830a839b 0x20c356821502e6 0x78a0b9c43b039a)) (q (w 0x9a4133861b041a 0x10b40fd88a9023a 0x7341cc824d0d82 0x1af417983cf0876) (w 0x20c36186ad02e6 0x1aec4a586288107 0x5644e840838106 0x147c2d1832682e7))) (q (q (w 0x17f410281350fbe 0x40436285e10d12 0x20c1b6836b0732 0x1742080c08311da) (w 0x1d1c04041cd8246 0xdac1cc830d0b3a 0x20c47681010106 0x4041cc87b28203)) (q (w 0x78c03e871283c7 0x4041ab84430732 0x6d4366407d8106 0x78e44b8620836b) (w 0x1e520fdc0490ed5 0x1e4c3658081036a 0xe6430e882f0aa2 0x1af435786cb057a)))) (q (q (q (w 0xc2e186807c846f 0x10b4179812f1049 0xc2c4f286a50fd2 0x40403e82370092) (w 0x27041cc808306ae 0x1e52097c07d0092 0xac4333430b885a 0x179c36e86230dae)) (q (w 0x16b418589b48563 0xac417983db0ab2 0x2e43c484430102 0xdcc11b83570732) (w 0xbcc10b84d88173 0x156c2d186c3005a 0x1b0430d812b07ba 0xdcc05c86ad0bc2))) (q (q (w 0xd5c1cc8237025e 0x1f40418101079e 0x1ab417986c280fb 0x40608486dc8173) (w 0x18aa084c2bd0fcd 0x4d412d851d0e72 0x18241cc8777040a 0x1d34349412f83fe)) (q (w 0x23b437685ed025e 0x1f4041836b06da 0x4c43fb882e825f 0x1aec37082bd0c52) (w 0xe6434986d30d8e 0x4bc03e808306ae 0x7fc03e874c83ff 0x20bc09587f683ff)))))) (q (q (q (q (q (w 0x1b8415e83990c52 0x17b41ab86bb0d8e 0x4bc36981ff06e6 0x20203ec08300fa) (w 0x1b3c30c4083819a 0x243c3b040cd8d5a 0x248a095c9c10d4a 0x184c31185270466)) (q (w 0xe1436785550bde 0x33404089b70dd2 0xa541838353013e 0x1464099412f81a6) (w 0x332097c12f023a 0xd4c04f80ad0256 0x4ae0698295060e 0x1702099c3011011))) (q (q (w 0x7fe3438619025a 0xfbc38f80ad0106 0x4bc099812b023a 0x1d2c1de83c10732) (w 0x1a92041c07d078a 0x1ce44e08989086e 0x1da409e89888257 0x1d8c365412f8ed6)) (q (w 0x1a9415b876a827b 0x164210bc9e51312 0x24340c080db0466 0x12d211bc6cb0bfe) (w 0xadc34742b18a06 0x1562185c68d0bee 0x1dac15e88a9089a 0x1a2186c9e50d4a)))) (q (q (q (w 0xc1c00184b10922 0x2b43be834f0062 0x11fc2ef84f30a6a 0x1ad411981850eaa) (w 0x1ae42fd86190642 0x1ac434a86310d0e 0x154a001c4430d5e 0x1a2c2ff861d0466)) (q (w 0x1b7c24785e480d3 0x156439c88b50c02 0x124412d41858df6 0x22a430186e50466) (w 0x155439c85270ab2 0xd3c18383850ff2 0x1a41858185015a 0x1872034c6e9042e))) (q (q (w 0x98c34585ff0246 0x6140348002830b 0x27c28b89c08007 0xbcc45487350e5e) (w 0x186c36182331212 0x1ab434485fd0d7a 0x20c1cc81850006 0x228407a890e8007)) (q (w 0xe6435786cb0c3a 0x33407a88a080d3 0x1a9c0f140f58732 0x2b444c85ea83c7) (w 0x1ce42ac86fb1152 0x1a407a830d03c6 0xf241e380d3060e 0x178a034c39900fa))))) (q (q (q (q (w 0x22840948295111a 0x3d63b5868b0c3a 0xd4c05686eb0ec1 0x3d423488a1052a) (w 0xc041807d00d2 0x1e040e580a68007 0x22a42b1855d0a4e 0x1af4361870905e6)) (q (w 0xc35686c50d12 0x322001c3990106 0xfa2034c0970152 0xbcc31140838512) (w 0x2c440240a78c32 0x1a2c11b808081eb 0x1d2a11bc6bd042f 0x98e236849b083a))) (q (q (w 0xb9410784f31331 0x188415b8622841f 0x1cd2185c6cf0bde 0xbd4185861b1212) (w 0x2f405d80cd00ee 0x1db42018353013e 0x1c8c107820b038e 0x208416e82e5031e)) (q (w 0xc1c18d8331079a 0x13ec11b8637059e 0x3e41cc846d0936 0x85403e800304c6) (w 0x1f40018263030a 0x1dc20e88a080ef 0x1f4001846d0936 0x1de0bd83508007)))) (q (q (q (w 0x159205dc181043d 0x1244bd40bd8242 0x14620e3c003019b 0x25f43aa420f82b2) (w 0x38c44e826e843f 0x14fc15e82eb01ca 0x78c139860b0c42 0xcc41a540e385e6)) (q (w 0xb8c20e8403051e 0x126c065824f110a 0x85400181c708da 0xda43a5400380fa) (w 0x3964d586868197 0x1d541ee812b0ab1 0xe6410b412b825e 0x4be03e80030196))) (q (q (w 0x8cc1ee872f0a2d 0x1a1c4c285fb01ca 0x1b740d386f0838f 0xf720f1c68d0c02) (w 0x78c0c286e9055e 0x4ac05681c70102 0xdf41ab8399025e 0x1f406583370106)) (q (w 0x72c3dd40838006 0x1a2435e85fd0d86 0x1f41cc80cb0106 0x202041c00306ae) (w 0xf14095c6af109e 0x202097c07d0106 0x50c10283dd12ee 0x1a1c35c86b50bbe))))))) (q (q (q (q (q (q (w 0x19c0718100838f 0xf742ac876f0e72 0x20443c839913c6 0xe641be829b038e) (w 0xc381833706ae 0x1f404183c9078a 0x25e404040e3825e 0x1c0c3ac85e1040a)) (q (w 0x1b1434486bd0d86 0xf141e480e30d5a 0xc03e83990106 0x6040404083819a) (w 0x243406d8591019b 0x38e1b586cb0bfe 0xf6c07282f313bd 0x21841c240e587ba))) (q (q (w 0x158c26986e904ea 0xd5c07285590e72 0x208411780e306e6 0x20c1b5846d066e) (w 0x93c1cc807d0006 0x1f423683371042 0x38e001808306d6 0x1a243a781cb0d85)) (q (w 0x208411783570732 0x4dc03e846d066e 0x1af41b985e10bfa 0xc041836b01c6) (w 0xdac19b8821049e 0x1f4041846d0006 0x20c1b7807d1142 0x8cc10d40038006)))) (q (q (q (w 0x99c27386850e7e 0x27c0f285dd0582 0x15ac3b3836d07ca 0xf4c1e685490966) (w 0x240068285050e 0x185c07081b3001e 0x15fc1e5407d8d32 0x20e14282870866)) (q (w 0x20c23683c51061 0x181c230845b00fa 0xa0c13d8277050e 0xe10a800304fa) (w 0x16b441a83f30211 0x17a443485a1060e 0x17d4337867d047a 0x1f6339867b0d06))) (q (q (w 0x1a944f2834d1311 0x96c28f85a31396 0x2652071c7690a26 0x38c3b4865108fe) (w 0x164c28f40e38732 0x188c4ba82050fbe 0x39637286030bce 0x280c25680670281)) (q (w 0x69c12e851f0b46 0x3540bc40e581ca 0x1a3c34685f70c26 0x3964b180e50d0e) (w 0x104008821308a9 0x8bc47e82291322 0xf4c07181c101ca 0xe64001807d00c2))))) (q (q (q (q (w 0x17ba071c3cf1122 0x1cb40e685d3026a 0x1aea071c0e301cb 0x8f44e541019292) (w 0x272c3d786a4825f 0x3544c441358eaa 0x262209ac761026a 0xe643b48135025e)) (q (w 0xd4c2078504825f 0x4bc0e080ad03e6 0x1f407183cf06da 0x1dfa03ec3990006) (w 0xf3c03e83310fc6 0x2244491806080fb 0xb42d58527079e 0x1a2436385fd047a))) (q (q (w 0x186a016c6c30732 0x1a242fe802d0246 0x15c34f402d80fa 0x1f601680030d02) (w 0x38e1a5840b070d 0xf3c097c33500c1 0xd8c07141359122 0x8bc10840e38662)) (q (w 0x1d543b087ef0e3a 0xdb44e587851312 0x24c09a80e310fe 0xb403e83cf0732) (w 0x1f402b89c080fb 0x354125402d805a 0x17ec445861880af 0x1804445862080fb)))) (q (q (q (w 0x1f61c1807d057a 0x19cc33786d90c21 0x40406a86f68127 0x17ec2ef86190cbe) (w 0x7e433340e38d0e 0x8f449187df0bce 0xc1c23182ce826b 0x1ce42d1807d0956)) (q (w 0x8f409a851d0a3e 0x258c0718879129a 0x1f240c788fc80fb 0x16fc01780f70082) (w 0x1f40e0853509e6 0x184049884b02aa 0x47444880030732 0xb41b582f107a6))) (q (q (w 0x1cdc491407d879e 0x8f41a680610127 0x17f434486c10d86 0x22441cc807d0d8e) (w 0xbc2030c11d079e 0x4bc030407d86d6 0xdac448807d10fe 0x1f3a016c3cf005a)) (q (w 0x2b410940618156 0x39c008407d8fc2 0x1eda097c0eb01c7 0x38a09ac1710162) (w 0x10647e84db0082 0x31a071c135048e 0x270409a8041045e 0x592063c6750d8a)))))) (q (q (q (q (q (w 0x168408484a70832 0x154439c87810f26 0x4de21682bd0706 0xefc1e188ed01a5) (w 0x1684249811881a7 0x15e42d6872f0b02 0x42208cc2f3085a 0x34c33b81190f42)) (q (w 0x19f43408137060e 0x19cc33d86830cde 0x39c1fc40d38732 0x34c071897a8233) (w 0x6da069c003005a 0x38e1df83c306d6 0x160445482570f3d 0xbcc2bc85ad0e5e))) (q (q (w 0x1acc4d28424826f 0x4dc47c41658d76 0x20408481a705e6 0x1a0c337867d0cee) (w 0x20da09bc6730cf6 0x197c2ef81430b3e 0x50e35786870d6a 0x95408485730e21)) (q (w 0x1b4c365868b0d9a 0x1b7441b85e4836f 0x16b446f868d0cca 0xf742b185590a4e) (w 0x281c0bf811d036e 0xfcc1fc80eb0456 0x39c0e241c786ae 0x3ac08c41c5838e)))) (q (q (q (w 0x2040e281428233 0xd5c07183990082 0x7161b282e506e6 0x71e083806f1095) (w 0x18a431081090c45 0xf742ac85ad00ce 0x71c503811d036e 0xd5400c80810286)) (q (w 0x7140038299026a 0xdcc1b286f305ca 0xfcc09b87c306ae 0xc01680d301c6) (w 0x46411441b78732 0x640e382288233 0xf720e2c0810f9e 0x1b4a09ec6cb027a))) (q (q (w 0x11a41ee41b5836a 0x4f415e8423036a 0x154439c87930ab2 0x50c11480d1070a) (w 0x2040e2835706e6 0xb741728119026a 0xc1c19884590796 0x38c1f98137036e)) (q (w 0xe64001802d01a6 0x149c19089228233 0x1ad43238a030b56 0x248c373413d8d0e) (w 0x91c08c41b78d26 0xc1cc83f3026e 0x46601680d301c6 0x160423c83730899))))) (q (q (q (q (w 0xbcc216879f12da 0x19dc04082bd034e 0x19ec341866f0cfa 0x39c3be41378ce6) (w 0x24c3cd41c581d6 0x73609a80408127 0x1c5a0f1c4570b71 0x4bc114822b030e)) (q (w 0xe640718137025f 0x71c0f182288423 0x843e780ab0032 0xb9416e80810422) (w 0x7341cc80e3026e 0x91c1cc80e3026e 0x661cc80e3026e 0x11a41ee873b1375))) (q (q (w 0xd5c0a180d1109e 0x104c03389cc8043 0x1c3c23a41c782da 0x142c3c08969038e) (w 0x213c1ee85630aba 0x50c0108a07023a 0x1c14c81350102 0xb940718399025e)) (q (w 0x1a32010c37306ae 0x6dc4b489230f36 0x158c2ad85270b46 0x204427846907ba) (w 0x8bc09e837306ae 0xf2c09b80190042 0x34c07181190efe 0x6601680030732)))) (q (q (q (w 0x2702010c0f5137d 0x1a8401082470082 0x31a010c6c511da 0xe6401086bd0e12) (w 0x8634486750d8e 0x1af4324870912d9 0x1b0c216802101c6 0x1ab436386890d82)) (q (w 0xb400183990032 0x20412189e88033 0xb400180191302 0x8619e85b88033) (w 0x32c32c826313a5 0xafa016c0030032 0xf2445080c786ca 0x38e00189d481a7))) (q (q (w 0x206a08cc0031301 0x17d430889b3024a 0xbcc33d86750732 0x34c00186730cfa) (w 0x19dc00c80e308da 0x16ca016c003005a 0x189a069c5ef0272 0x183a071c6d10262)) (q (w 0x15ea097c6630262 0x22cc310413789de 0x4f61b582628273 0x2082010c3370041) (w 0xb401081438492 0x644bd813d08da 0xb3c19881428043 0xb409e802106e6)))))))) (q (q (q (q (q (q (q (w 0x8600c897b08da 0x1d2c4c880b30569 0x1dc4c880b2827b 0x1dc409e88210662) (w 0x126c106818d06b2 0x2444171836509f6 0x11b40168021048a 0x31a010c01912f6)) (q (w 0x8445083c908da 0x1932010c01912f6 0x32c26d88fd01ea 0x70c3fd81b90e96) (w 0x103403e8352805b 0xb43a580cb052a 0xb608c80210032 0x6409a87650169))) (q (q (w 0xb60108119005a 0x2c0e1840b0209 0x124010802d000e 0x1d941fc402d8042) (w 0x24ac18d8845026a 0x84016811908da 0x1f543ab40198032 0x9ec004800d001e)) (q (w 0x116c23686a904fa 0x9f413d86710106 0x34a001c0030032 0x11f433540198a8e) (w 0xb603386168043 0x245203bc0fb0f31 0x1ada03ec11b0dfa 0xd7c29940839296)))) (q (q (q (w 0xdac1f540b586b6 0x32e4918080818f 0x572069c0af0625 0x942038c07100a6) (w 0xe643cd410582fa 0x4f605084ca8233 0x67a0a1c0ef11f5 0x20c312417582ea)) (q (w 0x1c603880748107 0x5f60c088a307f9 0x13da0dbc0eb12c9 0x304037417582ea) (w 0x2fc04d40c1822e 0x8f4491409b8676 0xe840d3874e817f 0x6fc044822c8373))) (q (q (w 0x3c404682c88387 0x11e0ca8046811b 0x92a08cc22f0231 0x1f433a41958a9e) (w 0x69c444407d82b6 0x71e124886282b7 0x91c12d81230bf5 0x9414f41cd845e)) (q (w 0x8461cf83dc83c7 0x67a04ec33f0139 0x149c285825f03b6 0x8560c488fa83b7) (w 0x4ca10bc39f1151 0x1ef4147413386f6 0x8a60ac87d7062a 0xe4a116c7b107d5))))) (q (q (q (q (w 0x1a2a11bc38f115e 0x69c0cf424393c2 0x92e2678816833f 0x2c07885f90591) (w 0x92e125892281e3 0xc0a0a3c1471155 0x39c08642558a1a 0x9e013806e81cf)) (q (w 0x14c43be80670ef5 0x57212dc1bf04af 0x8ac25d806f020e 0x1c40c481930322) (w 0x6bc45641078492 0x4a41214107820e 0x62623485e30c3a 0x64608e86d513ba))) (q (q (w 0x1e7a121c0b104b5 0x53c4a1425b834e 0x71a137c6a110b2 0x131c3d241c78782) (w 0x8f4049427392b6 0x9f6199831e84eb 0x3ac141c0ad01c9 0x474133824312ca)) (q (w 0x60c1f8428783ca 0x44c028804b06ca 0xa0c00680eb0d42 0x704143860d083a) (w 0x79408e82670486 0x144056819080a3 0x125c42f405183ca 0xa341db88210323)))) (q (q (q (w 0x99c0c884b884cf 0x6460068365068e 0x64c0cc82b91099 0x11cc0068435051e) (w 0x64425188a5093e 0x7a41218081036e 0x66625d81e50382 0x19c311858d0c39)) (q (w 0x2b4472810684cf 0x1abc00d81e50362 0xb740cd81a104ce 0x8ac079803d079a) (w 0x10542398051000a 0x127c25783990946 0x6dc0cc81e90322 0x70412181e50102))) (q (q (w 0x41c1128964820f 0xd1441c41078486 0x90c07582148323 0x66e0c3819a8333) (w 0xb8c0c883cf0332 0x127c1b282d705ca 0x794121800d12b6 0x26c24f4199820e)) (q (w 0x6fc13981150226 0x13ac3c088768137 0x1abc08d89a50036 0x45630c86b50d76) (w 0x66c0ae804d0349 0x45413381a104ca 0x344079803d0f06 0x105404f80ad0456)))))) (q (q (q (q (q (w 0x26a026c60d030e 0x66402680eb009e 0x2040f282430382 0x20ca026c10700a2) (w 0x1ad435d86870202 0x19c500404f80ce 0x21c435a404f809e 0xdac027806700a3)) (q (w 0x26e0c18818809f 0xa344ad8265035e 0x1341b5849f0f4a 0x20ca083c1e50382) (w 0x18a411e81a70282 0x13c31186130bde 0x794026836b0102 0x3ac01f4107820e))) (q (q (w 0x1e944ad81070682 0x90c0f2836b093e 0x41e3d3803f809a 0x9f41b582ab1039) (w 0x11cc083822b01e6 0x6fc0e084b90976 0x1340f28243001a 0xde42704107807e)) (q (w 0x13401f81070e96 0xfe0f28243001a 0x25940818191079d 0x127c1b2836b05ae) (w 0x23ba026c00d098a 0xe4c1b2849f12ca 0x11a083c00d060a 0x8840268107058e)))) (q (q (q (w 0x704121803f0446 0x79424f87a5051a 0xfc111824312ca 0x18744b98612808f) (w 0x1b0a08ac6230c32 0x60e36686031362 0x21e40d3874f123d 0x27c0c281150306)) (q (w 0x1e0c0238357045e 0x88c110804d020e 0x10541218081007e 0x9040f281c10c1a) (w 0x26c43564115807e 0x60e03385fb0d5e 0x184c2f781b90c35 0x6140c186230c3a))) (q (q (w 0x11c1ab8115048a 0x134083822f013e 0x20401f82230442 0x23ec0e081e50486) (w 0x11e01f82210446 0x88c026811d07d5 0x11c1b5803f0442 0x41e0f281c10486)) (q (w 0x186c49183a31075 0x188c30985ef0c52 0xdac24f8463009e 0xe4c117810711f6) (w 0x11c1b5849f11de 0x90c0408221009a 0xfc11181c103ca 0x10e40ac809a809f))))) (q (q (q (q (w 0x127c3d2828d009e 0x884111804d06d6 0x7040f28243007e 0xfc1118965008e) (w 0x13fc30e403f8486 0x136428868a808f 0x13e17a82f70d99 0x187204dc70710c9)) (q (w 0x1a5c14741078036 0xa8c08241158602 0x64623685f08307 0x1abc436815902d1) (w 0x12410480810036 0x5a622585088037 0x7220ccc03f03e1 0x1f520c5c1c30316))) (q (q (w 0x72400883f904f6 0x148420684dc8337 0x62e0e0818b03e6 0x6860e0840d03e5) (w 0x6960e0817103e5 0x1aec2fd88e30c31 0x3cc12486ad0d0e 0x694008892701d6)) (q (w 0x9ec290818b0036 0x117423187d5060e 0x7a075c1c10342 0x1ab40e6899303ea) (w 0x139c27289410a3a 0x1aec30c81230236 0x34411786870bf6 0x9240e082470b7e)))) (q (q (q (w 0x686075809f0036 0x68449380b10335 0x6640f540b181d6 0xa3c1b280f481d7) (w 0x1efc18b80228333 0x184c09085ba8047 0x15d200cc0190bee 0x11b422d41a186c6)) (q (w 0x45617f8114834b 0x2320cdc9270335 0xa2c12a408d8016 0x5441f541b1851a) (w 0x2040338106836f 0xe0c0688930820f 0x5cc36941b98712 0x119421c804882e7))) (q (q (w 0x117a00dc01b020e 0x11bc0bd4049816e 0x27bc1a485e2816f 0x3e401e8116820f) (w 0x38433940f981fa 0x23720bdc6190d5a 0x44c0c241bf81c2 0x38c34841c3823a)) (q (w 0x18840c088de81c7 0x72630c861b0c22 0x1aea0e6c70300d1 0x8f434141e5873e) (w 0x4420f4c7770bea 0x79435640f981f2 0x10f41798a008223 0x3d400841e58882))))))) (q (q (q (q (q (q (w 0x1a3c179868681eb 0x7c6179867c83d7 0x7ce2e982050c4d 0x1c9a102c1f511d2) (w 0xc04137420981de 0x24f412c42158a56 0x16ac2d385270f02 0x39e04b80e68443)) (q (w 0x23443d581b1113d 0xda42cc41b190b2 0xc3d883ad0756 0x82c43e42238c2e) (w 0x1e6c3104225815a 0x394065851f0b46 0x188c1b5878d044a 0x184c11e83990446))) (q (q (w 0x18a435085ef0036 0x1892120c6170e96 0x1ec412082a90006 0x88c45842418c2e) (w 0x2f42a442238482 0x24006800f0c2e 0x35437485f4817b 0x1a1a120c9090cea)) (q (w 0x1aca121c5fb0466 0x11dc3ed42558302 0x48c30142598516 0x181421f42658c46) (w 0x1f6c13e87d884cf 0x634113803f0ee2 0x3d2137c2490976 0x1d4407980c50f5a)))) (q (q (q (w 0x8ac3b881c704de 0x3d612484bb031a 0x25aa137c1a7087d 0xdd404189fd08fa) (w 0x3d60e380f504b2 0x9663a587ab1051 0x9ce1d781c70d2e 0x9cc12c802d0c89)) (q (w 0xb607a83af038e 0x12ec1e283af01ed 0x249c26d818b031a 0xb6124802d11fa) (w 0x58207ac79d0005 0x5c06c80d7033a 0xbac45a84270f3e 0x1dbc39c85ad0f02))) (q (q (w 0x10b445485590aba 0xea42de85c9009e 0x172415b82bd0b8a 0x5e07f813b0b8a) (w 0x11fc00180c70b99 0x5c00d85b706fe 0x6c2db84810b96 0x3540ca8846809f)) (q (w 0x13c0ab85b30b5e 0x5e00d85b7002e 0xe8c06d81790b91 0x5e00b85bb047a) (w 0x1ec2027c48d02ed 0x4b431140c78266 0x12da06bc68f0b92 0xe5c1f740d9834e))))) (q (q (q (q (w 0x3941b68019023a 0x39405680f7830a 0x48c2a440ff8036 0x4cc11641618e86) (w 0x1c4439888d282ef 0x65611a84d0831b 0x1bf40f081dd0e49 0x161a0e3c235032a)) (q (w 0x6b42e7422d814a 0x6b6439825f0dce 0x9b42b080370e85 0x966355853b0a36) (w 0xd2a024c0490941 0x2de1b2828f016e 0xa4a0d8c14f0361 0xf141f6889f00a6))) (q (q (w 0xfac3eb87ac84db 0x4f609e80b484e7 0x21e213dc3b107d5 0x6c32042838036) (w 0xe5408c822a850f 0x1f9c21282bb02fe 0x257c2ea4119885a 0x98c26a422b8bbe)) (q (w 0xa4e48e87b084c7 0x148c2548781127d 0xa110c25d0442 0xe743ae42938526) (w 0xd942cc42958736 0x20a14dc3b9076a 0xa84041429f8f7e 0xa8e052822a8543)))) (q (q (q (w 0x9ca0c8c1910105 0xaae0ac85b5128a 0xdb40bb80030659 0xb42157c08302ef) (w 0xad60728019023a 0xdb40bbc56b02ed 0x6140728019023a 0x16cc09485ae856f)) (q (w 0x4fc09685d28573 0x8d410d413f8572 0x120432f42b981c2 0xafe46286268577) (w 0x20a160c3170105 0x110c1fb42c788be 0xb46221831e859f 0x20a16bc3110105))) (q (q (w 0x70404142dd8636 0xb9623780828383 0x20a178c8350105 0x161404142f5904e) (w 0xc0e221885c85ef 0x20a182c4431051 0x65c041430b8dde 0xc36221880e832f)) (q (w 0x20a188c31d0105 0x110c3c643138ffe 0xc6e3b68082862f 0x20a18ec8f30105) (w 0x2214041401f803e 0xc8e2198082863f 0x20a193c90b0105 0xddc041432b89ae)))))) (q (q (q (q (q (w 0xcd622189fc8667 0x19a219bc4dd0105 0xc041433b8886 0x4d609a80828007) (w 0x20a18ac3150105 0x249c041433d90a6 0x1060208082867f 0x20a1a0c5990105)) (q (w 0x110c42f43458c0e 0x6960d28082868f 0x20a1a4c7750105 0x2c404142298452) (w 0x66e0cd80828163 0x20a1a6c4430a99 0x62c04140238046 0x9f6221827c8317))) (q (q (w 0x20a1a8c4d50105 0x2dc04140f581ea 0x1260248082816f 0x20a1acc7c10105) (w 0xa4c041426384c6 0xa6e14d80828527 0x20a15bc2b70105 0x31c196408382ee)) (q (w 0xd61058034818f 0x10820bbc2c10591 0x36e06d83a30472 0x44a11cc35d0b29) (w 0xa8a042c08501fa 0x60c21e40fd82ae 0x10d425e4157887e 0x180409286208307)))) (q (q (q (w 0xd761b5833a8593 0xcf416082d50eb5 0x198c092860e85ab 0x83401043638be6) (w 0x197415781af120a 0x175c09085b7023a 0x183c2f98363023e 0x196c091860e8043)) (q (w 0xb1a010c5f30042 0x194c31e408f811e 0x8432e826a8243 0xb1e197865a8247) (w 0x48e0108123025e 0x197c091864b0b6d 0x183c09482c68247 0x8609185d70042))) (q (q (w 0x842db81270c1d 0x122a010c1230bae 0x19740d84123829e 0xb1e19d8002825f) (w 0x4be307812f0df1 0xfaa1b1c3b10005 0xd8434d437586da 0x7321bbc009001a)) (q (w 0x27bc30e41cd801e 0xcdc045832a86f7 0x1a4a045c313053e 0x22a214fc1e90f46) (w 0x82c39443138732 0x3ec1d887508417 0x9ee0a7827a81f7 0x62219bc3610e89))))) (q (q (q (q (w 0x7a4337436187de 0x120401041e9853e 0x19bc0218692853f 0x17dc345868d0d1e) (w 0x1e7c2af87c486fb 0xb4400142fd85fa 0xe260a887b8870f 0x1a5432180670c29)) (q (w 0xe3e1d980c4871b 0xe5e1c680a111e9 0x1ca1d9c00306a1 0x271404043b5831e) (w 0x3940d8813e876f 0x49c30943bd8312 0x49e09f85db0b76 0x4fe30b878b0bb9))) (q (q (w 0x1eaa1dfc00f06ed 0x255c08d43c18fae 0x1ccc43943c3871a 0xe3426443c5873e) (w 0xf261c684ca878f 0x14ba1e5c38d0a51 0xe3429943cd871a 0xa061c68280879f)) (q (w 0x7521edc38d097d 0xe3429641d5871a 0x37e1c680de87cb 0x24ca03fc38d00fd) (w 0xe340b343e9871a 0xde1c6803682cf 0x58a019c38d0065 0xe3405a4163871a)))) (q (q (q (w 0xa561c68294816b 0xdea09ec38d0279 0x2fc2f74107820e 0xe4a05fc6130c52) (w 0x19c058437b8582 0x7b21c6c6290102 0x7e0e0801f0336 0xa1a0cdc3cd0add)) (q (w 0x19c14341ed90f2 0x86401d821a850f 0x1b3413585e68077 0x99406b81310252) (w 0x35e34786230d46 0x86633781310c21 0x99631481310d25 0x9ae0298253022d))) (q (q (w 0x1d9c2b5836d0165 0x3ee07d87988727 0x1de3a883bb00ed 0x234c0e882a50209) (w 0x14742ac825d04be 0x9760d386b4820b 0xfb634480e10cdd 0x38a1fbc01b053d)) (q (w 0xffe1b983fd88fa 0x82202c47f01c5 0x6842b5440b88fe 0x88c3eb41a1850a) (w 0xa1630b83690f56 0xa141f5820f0445 0x10361b4820e850b 0x2021e0c3c107d5))))))))) (q (q (q (q (q (q (q (q (w 0x474142811f128e 0x212c115832f020e 0xc341b141078102 0xec41f7811f8d42) (w 0xdb42b5836d07d6 0xfbc14983ea850b 0xa1405e83f706da 0x20a05ec11d020e)) (q (w 0x41c1b680bd0902 0x20e00d8021023a 0x41a05ec09704d5 0x9360d7824d138e) (w 0x1d7a135c11d1259 0x41c00d8021041a 0xa1408e89dc850b 0xa4e16486ca850b))) (q (q (w 0x20c0d7857103f5 0x1ff20d7c11d020e 0x17ec20a84a90982 0x834276886f08c6) (w 0x10b400d898906e6 0x41c12786570526 0x494301822f0106 0xa14135824d035e)) (q (w 0x41c103813a820f 0x2ac01440838106 0x744aa402986e2 0x23a00ec0cf06a6) (w 0xb84036408f85ba 0xfbc0a2407580ea 0x33e041811d03c6 0x49c1f880270d41)))) (q (q (q (w 0x20c08e80cf0312 0x4741b040278012 0x42c01440cf8106 0xa600483f10d42) (w 0x33c01480530289 0x9e041811d004e 0x47401383ef0309 0x86433b40278106)) (q (w 0x514012898c8053 0x4741b68703030a 0x9e01380090106 0x394067c1b1024d) (w 0x20c0138189020f 0x1a841f540278012 0x49c0a2801906da 0xacc0048083023a))) (q (q (w 0x6c4072410b804e 0x20c08580250312 0x20c08340258012 0xe1c14b410b8012) (w 0x2641f583b10d42 0x2ac0648009000e 0x9408e810b06da 0x49404e83ea824b)) (q (w 0x42c055836d0192 0x2760128007023a 0x27404180610311 0x4740c780748193) (w 0x3243818145004a 0x20c04e81890012 0x1d623e833c804b 0xd54168801f0815))))) (q (q (q (q (w 0x2ac00388f70532 0xd9c385837301c6 0x1bcc01281170186 0x2438182e1023a) (w 0x6240648185004e 0x212003c083013a 0xb84012800700ea 0xd9c38180e30e16)) (q (w 0x61406486f306e6 0x24013809d0312 0x16041811d000a 0x1e18c80e90721) (w 0x1400388a7066d 0x119a003c083030a 0x12040718021015a 0x195407680f508fa))) (q (q (w 0x6240028377066e 0x960038083030a 0x25c32a8703028d 0xee4012800f0152) (w 0x5140c28189000e 0x99436940078106 0x12c0c78112804b 0x9c1c5834a804f)) (q (w 0xac037806d054e 0xb144ce8703051e 0x6140c4811d0096 0x9e13c8083028a) (w 0xee432a802b0399 0x9c19b80970ef2 0x6140c48005023a 0x9e13c8083028a)))) (q (q (q (w 0x9c07680e9066d 0x140418185000e 0x8ac1b6827a800f 0x14c409681290aca) (w 0x9e00280830e86 0x1c1d8811d06e9 0x20c013800d019e 0x340634027800e)) (q (w 0x1b604180e50032 0x9c03681610a61 0x9e00380050106 0x1b600780830569) (w 0x6c41f5836d024d 0x9c007806d0762 0x1e041811d000e 0xfaa013c02f00dd))) (q (q (w 0x1d63d5806d823e 0x77a042c11d07dd 0x340d8409d834e 0xadc07f829e8157) (w 0x32604180ab018f 0x42067c083018d 0x1444f87ab01a6 0xdb42b540d385fe)) (q (w 0x34e04180d3027e 0x140d8800f0725 0x32606480cf01a6 0x1408e88cf00d1) (w 0x4b43a140d386da 0x1b2074c5310aca 0x341b68007023a 0x6400280d301d2)))))) (q (q (q (q (q (w 0x1b604180c9024e 0x1dcc0df80470705 0x32617582bd0a82 0xa417684a50e02) (w 0xa4419080070986 0x3b6183808300da 0x3d603480910a6d 0x15043b982530371)) (q (w 0x12c38082eb057a 0x3b401280f5066e 0xbb408e83070686 0x1c2618145030a) (w 0x1413b82910642 0x3b6041806d0312 0x23a40d980bb0101 0x70c07c80d10186))) (q (q (w 0x614003811d04a6 0x62438182e10052 0x121c25440bb8106 0x8d406b842d1106) (w 0x2ea061c0e3004a 0x168c2c080c3017a 0x150c2a0876f09a6 0x614176811d05d6)) (q (w 0xc8400384c30052 0x9dc0a2846b0522 0x2b4076834f06e6 0x1c04041806d0312) (w 0x101205dc08300da 0x2f6041818906e6 0x19413381ab02c5 0x18740da86cd03b2)))) (q (q (q (w 0x8d43fa821b0d92 0x1e6c31140c3857a 0xc406180e10702 0x168c1a780a9066e) (w 0x150418384d30ee6 0x1c0417580c90a86 0xbb40128235017a 0x1c26180290312)) (q (w 0xa44041806d0642 0xc605d8021000a 0x11fc240835101c5 0x8445080bd8106) (w 0x20c0c28277054e 0xc601880bb00da 0x38405dc5150101 0xaf42168869008e))) (q (q (w 0x9418384c30e02 0x9411a80d70106 0x6141aa88930106 0x62438182df0de6) (w 0x2b420540c38106 0xc8401480070186 0x6241b980e30062 0xd2a061c08300da)) (q (w 0x1882064c48105ae 0x252c311804710d2 0xe1c05e8025046a 0x8419080070986) (w 0xc1c0148189111a 0x1b41df80c30696 0x8406480310106 0xc41df80c3111a))))) (q (q (q (q (w 0x86041806d0312 0x30c01080a906a5 0x1b41df81890062 0x86041894f0106) (w 0x1540134025810a 0x41a013c3690f56 0x2444cd4031827e 0x25c1fa834f051e)) (q (w 0xed4086406d8152 0x8408e834f0122 0xc1ff80970152 0x20c350828f00aa) (w 0x2161fa800f000e 0x2ea048c371028d 0xb2c15e82e70856 0x130c068800b0e02))) (q (q (w 0xdb411780290642 0x154036810f022e 0x474048828f010a 0x3c01080070106) (w 0x2e04b83f50152 0xdb41e882ad00d1 0x20c08e800b028a 0x2a407b80a9000a)) (q (w 0x89414f400b8106 0xc1445083fd062e 0x6142b580070006 0x3e2014c083004a) (w 0x1c010811d076a 0x1400583370096 0x20c0128145030a 0x4741da40558052)))) (q (q (q (w 0x2c19b804b0042 0x940c28145000a 0x64c45e40698106 0x1bc039802b051e) (w 0xa402a809900d2 0x6140a283370096 0x20c08e856b004a 0x2c0108007000a)) (q (w 0x61408e80c08053 0xdb41ff402b828a 0x8401580030106 0x2c19b804b000e) (w 0xdb40a28185000a 0x12c1da80830052 0xdb40c28145066e 0x20c08e800b0052))) (q (q (w 0x92003c021000a 0x4fc0728127004e 0x47401080070312 0xcda003c0050106) (w 0x14c12380e712ce 0x6240038005023a 0x2e0418145030a 0x15ac08e83f510a9)) (q (w 0x48c0b0402186da 0x20c2b580210a62 0x86005836d000a 0x6407480d307dd) (w 0x20c08e836d0042 0x20c018800b000a 0x2c05580058016 0x7fa00cc083018e))))))) (q (q (q (q (q (q (w 0x20c00c86130f22 0x33c10480748033 0xef41b683ef0f72 0x2c0038083023a) (w 0x1600c8005001a 0xce2003c07511a1 0xa2c1a0400b8732 0x1aca00cc365016e)) (q (w 0x1c32010c6211296 0x3cc4b24025883a 0xd440128348804f 0xa612c8080804b) (w 0x9a2015c41501b1 0x1af2018c24f0322 0x25c433d404b8b36 0x252c19a40538cee))) (q (q (w 0x9040f486f480ab 0x1b6033833480d3 0x1ad2037c14f04d9 0xac404040739296) (w 0x1a0433b82f300eb 0x41422040838ce6 0xe6c1e6408585e6 0x124410183dd02d6)) (q (w 0xac438882f905f6 0x156406582310102 0x24631886b10a3a 0x1ec0de83c70a1d) (w 0x69c02f882b02ce 0x1bf400986b30102 0x1abc04884e50a22 0x20c4cf894b0c62)))) (q (q (q (w 0x252c3aa401383ae 0x1d2009c01300f7 0x4c36286bd0172 0x1702009c07300aa) (w 0x90c35d806f0146 0x1be34b822f046a 0x147428880cd0439 0x5ec359806f0196)) (q (w 0x4c039894b0ce6 0x1a1c14387688027 0xf7a009c0050026 0x212037c2ef074e) (w 0xfe417840738b02 0x1d618a83110672 0x1ad40c081a70f1d 0x19c35988570486))) (q (q (w 0xc4419c80108107 0x20c042c2c10776 0x20403b82c1082e 0x8d435d40918026) (w 0x156c2d180671406 0x19543e380ad0df6 0x105c04180750732 0x24419180810582)) (q (w 0x20e4c080550026 0x20c048c91f0101 0x20c098812a8107 0x25e23f81208107) (w 0xc8a041c08300f5 0x20c0f6409980ee 0x7ba041c0830ed2 0x1f4c05780230426))))) (q (q (q (q (w 0x21425d836d046e 0x105c19c82d907ce 0xb0416a837b0fba 0x15404183af0132) (w 0x1bfc1a040238026 0x23a042c3ab075a 0xdec03a823708f6 0xb0420b8085062a)) (q (w 0x15404180230132 0xf3a009c07b0026 0x5a43534023873a 0x144439c85a30572) (w 0x1d611a851d0a3e 0x24d2041c4810241 0x11cc24c83030812 0x90c0388193097a))) (q (q (w 0x5ec35981810f1e 0xbb417981a70ce6 0x13cc4728081083a 0x21b42408715111e) (w 0x2044b080130ad6 0x60c2fd40718256 0x19cc12e83650de2 0x107405c80670d2e)) (q (w 0x4c040849706ae 0x1c603880811242 0x4f41ed829507b9 0x139439786fd0142) (w 0x1474292805f00c6 0x1ac433986310bbe 0x23e17982fb0e22 0x223c05c808112c2)))) (q (q (q (w 0x128c0fa812b0026 0xc142b5828f059a 0x4c038849b08e6 0x244c240871480e3) (w 0xe6c3fc407180e2 0x7f426683cf0612 0x5ec2ef808f0402 0xbe417d86b10c62)) (q (w 0xd5c05c896105e6 0x1c41b980811242 0x133401140718026 0xd6c10081fd064a) (w 0x3640ad81a706be 0x1ac435a86310bbe 0x8e44780670d5a 0x1cbc478813d0e09))) (q (q (w 0x149402f806309ca 0x18c42ef87110a3a 0xa3c16680670d6a 0x128c24d81f508e6) (w 0xc1401183fb082a 0x204490888f0ad6 0x5d42be817c8047 0x17c31885df072e)) (q (w 0xfec0e8898300ce 0x364388892304de 0xd941668961034e 0x1e04478809f0ece) (w 0x1574293850b09de 0xdcc1ab87050ac6 0x75c01180811242 0x20403382ba8047)))))) (q (q (q (q (q (w 0x8e00980710046 0x44411a80750195 0x1c635a86730d76 0x1ab203ac1ab04bd) (w 0x8c048894b00e2 0x1c60f886728047 0x8d406582a10a3d 0x1c41db82f30d76)) (q (w 0x42433d408f8172 0x13e42ac816f0b5a 0x19f41cf848307be 0x4c24286830ce6) (w 0x72c327409983ae 0x2ae4a586ba8147 0x26604c83b70146 0xa7415288830071))) (q (q (w 0xe9424184fd0502 0x1cbc38283df00de 0x148c292876f0f02 0x1b0c11a80cb0a3a) (w 0x19d435f86ad0d8e 0x75c048808f0132 0x4c01183b3090a 0x77420f87f48073)) (q (w 0x1b9c0ca86fd05d2 0x280a037c0e105e6 0x65437e81dd0e36 0x44435d823501c2) (w 0x1c5405c807100de 0x1d60fb807480df 0x14c0e980df02d5 0x1ce42d1807500ca)))) (q (q (q (w 0x158c2ac855b0a4e 0x19f432c839f07be 0x19e431686830ce6 0xe7c0bc866480a7) (w 0x19b432f8667046a 0x77403c406581c2 0x14c03280ab078a 0x202029c3b300de)) (q (w 0x1afc3608065806e 0x14c36386750d86 0xe400980230766 0x1b4c0e3866280a7) (w 0x14c33b86bd0096 0x4c01183b30072 0xe61b781ba8047 0x1444244844f0a71))) (q (q (w 0x218c11780cb0a3a 0x1a5c35a870d018a 0xe2025c6b30302 0x2040258039883a) (w 0x19435d404b859e 0x1ad435886b30096 0x260401180131296 0x14e0cb80248097)) (q (w 0xdbc1a0406580ee 0xa2037c2890516 0x24006800f00ee 0xeec121874e8053) (w 0x2040d383510732 0x9c2012c02506ae 0x14f40e7816f0076 0xfa41e583e50ace))))) (q (q (q (q (w 0x12a40af83a7074a 0x168c3c0872f1406 0x148c29285110b5a 0x2694065851d0a3e) (w 0x1ad401286bb046a 0xa44a586b30d62 0x4c24289810096 0x8e095802306fe)) (q (w 0x1d9c2b583730165 0x197a012c009001e 0x2c1fc40299296 0x1f4406880890e6a) (w 0x100c02482e50682 0xb041ac830b013e 0xcc41e9400b863a 0xd3c1f587b9000e))) (q (q (w 0xee2b5809f01fa 0x1f40a88389000d 0xcea003c56b0076 0x5641e0403b8036) (w 0x1aa402d85cd0093 0x6c001847f0eaa 0xb1c024404b8076 0x6c025865d0df2)) (q (w 0xfac10787b08093 0x8a4043404b82b2 0x6c04b8755010a 0xee024803b01f6) (w 0x1be404a82ab0cd9 0xe8c22482388093 0xaac37c4075901a 0xd3c18380750cda)))) (q (q (q (w 0x17cc330865d06ba 0x1d600d8659025e 0x1cfc3b985a30091 0x1d404f807d09ce) (w 0x197433086590be6 0xec00d8481025e 0x9413180068093 0x5ca003c01b06d6)) (q (w 0x16c42e185c7002e 0x9413183d700b6 0xfac0ac81b70036 0xec024836b0006) (w 0x1acc06d85fa802f 0x98c00b86ad0d76 0xc0db801b004a 0x168c3b9873f06d6))) (q (q (w 0xec024800709ce 0x1a0c42385f4802f 0x5c33a86730cf6 0x98c0db84e70ee6) (w 0xdac0018025000e 0xa4024803b0036 0xbdc00c40078036 0xec07d80178582)) (q (w 0x962408019800e 0xd7432e804b0df1 0x6c0038019004a 0xf8410880b8800f) (w 0xf744d281d48033 0x139c27285a30ab2 0x1e41cf82f905f6 0x1abc35d86b50dfa)))))))) (q (q (q (q (q (q (w 0x1c4a586ad0d62 0x282400e4025890a 0x8342fd886f0292 0x1aec2ef803306e6) (w 0x252c35886af0c62 0x9404f80a503c2 0x760018351000e 0x9603884510cf9)) (q (w 0x158c27788f10101 0x8401283570422 0xd443418675073e 0xce00386770006) (w 0x842ec83730049 0x1a0c1cf8033014a 0xd4400386770cea 0x1ea003c01d0006))) (q (q (w 0x1e003801d8036 0x1204003801b0051 0x9600d8120800f 0xdcc1ac4007800e) (w 0xa604f80a50bbe 0x60408d813702c9 0xfcc3e8802101a2 0x22c032806f016e)) (q (w 0x20400d83450582 0x12044a580290ce6 0x140128007003a 0x9cc1bc87b0800f) (w 0xbe40ea40258096 0xce0a086288053 0x1d7a01dc1a905f9 0xc624080070062)))) (q (q (q (w 0x202024c0070ebd 0x16e2d9804b80ba 0x18a402185ef065e 0x184430c8623014e) (w 0x18740188021000e 0x1c3074031800e 0x692018c0310036 0xd9202ec31b0e32)) (q (w 0x9841a8831f05c6 0x17420083270692 0x124018801b068a 0x29c021405d8902) (w 0x12c30c40438c46 0x9fc16140658b66 0x17bc0a6806480df 0x1c30886290086))) (q (q (w 0x1874010803100ba 0x22d2010c005000e 0x8430740319036 0x21b2010c0070036) (w 0x10e02480210556 0x16a012c02500b5 0x4e442185ef042a 0x18a40a080250c36)) (q (w 0x9402588da804b 0xf5c00386110c32 0x68402480210086 0x183c0108049090a) (w 0x21e4003c01b000e 0x960a782148043 0x1c33780230c21 0x126145838e8087))))) (q (q (q (q (w 0xbd2025c42d02ad 0x1494215872f0626 0x25b202dc9230496 0xccc18f83990856) (w 0x1d7a02dc05b045e 0x8a02ec0070026 0x20443c8065800e 0x16c30c4071800e)) (q (w 0x16e309861d0c46 0x174240800700e2 0x1b4a03ac0050102 0x8b42ed4077813a) (w 0xdec1ab837301a2 0x75c045829b0016 0xc2005c0070d0a 0x2c34483ed073e))) (q (q (w 0x184c34381eb06fa 0x1a4c346805d0902 0x14003868b00ea 0x67c0cd804e8017) (w 0x10bc28382a50652 0x205c03988d31152 0x158c2c586bb03ca 0x18ec36d84df03b6)) (q (w 0x17424280750dc2 0xc6040800b034e 0xc40ef80650c41 0x2040058981034e) (w 0xc403286228063 0x1dc36540318016 0x260404080310d9a 0x2e002800b00ea)))) (q (q (q (w 0xc040832d1095 0x120424281a1002e 0x6b2018c00b00ba 0x1a4272814f0a3a) (w 0x98c00382a311e2 0x840fc800307d6 0x6844c0801706d6 0x20402e8481090a)) (q (w 0xc600580310456 0x188c310809d0c51 0xdac13180210062 0x120402e84850342) (w 0x14040800b1302 0xc614680488017 0x183a024c1d10095 0x2c003865b0046))) (q (q (w 0x12c00381ec8097 0x56c1008014809f 0xd7c05a80010a02 0x60d3800b06b6) (w 0x40c681f51269 0xac438680c5059a 0xaa00ac16d05e6 0xa4421784130002)) (q (w 0x5430d82eb0f2a 0x16b42e9847502da 0xd401c85070ede 0xdc313862900e6) (w 0x2040c082b1034e 0x188c30e862105e6 0x182c30f86170c32 0x12c021804f0046)))))) (q (q (q (q (q (w 0x189a000c007059e 0xdc158862900b6 0x188c30e862105e6 0x184430f86130c32) (w 0x1c000808100e2 0x5612a86728003 0x261400a82430f1d 0xcb2011c0070ce6)) (q (w 0xae30b81330446 0x253201bc0251095 0x8cc03f40438466 0xac0d881f30bde) (w 0x69c310884b0c16 0x188c308861308fa 0x4c000800b0c4e 0x1d6a015c081000e))) (q (q (w 0x206444f82ff061e 0x12e000802b0f62 0x69c3c781811369 0x8c4c183d50086) (w 0x69c16780390096 0xac04080250042 0x1ed422040238002 0x10e28e85810e22)) (q (w 0x8e04080231095 0x724033801502c9 0x69c17680430b5a 0x13e4010881902de) (w 0x5c24182630006 0xac242800b06d6 0xedc01180010102 0x1c00986168017)))) (q (q (q (w 0x4005857f0016 0x1e0778001800a 0x2005c2270001 0x91400040138382) (w 0x860c38000802b 0x2011c2490001 0x264c000402b8bf2 0x12e4ed80008087)) (q (w 0x2027c9650001 0x4d4000405d838a 0x1a619f800080cb 0x2020c0410001) (w 0x234000407183ce 0x1d60a1800080e7 0x203bc0f10001 0x2c400040798206))) (q (q (w 0x1f6075800080f7 0x201fc03f0001 0xb4000407f8aae 0x21608c8000805b) (w 0x2043c18b0001 0x7c0004089871a 0x60138000803f 0x236c20682230781)) (q (w 0x1a72013c06b0c3a 0x202035c1a7047a 0xcc425c4037806e 0x22e1a5830304fa) (w 0x1df40cc802310c5 0x1fc00080310e1a 0xe84403873c8063 0x17404585fb02ba))))) (q (q (q (w 0x1df4027803d0046 0x1ab4357801b09e6 0x11c40c78862807b 0xbb41cc877d005e) (w 0xd341f083dd082e 0x6c01e835706ca 0xe401886af006a 0x1c2017c083059e)) (q (w 0xae057802b1426 0x5ac1e380a10785 0x32c38881d10402 0xbc2b1852709de) (w 0x18c01886ad0056 0x18c42ef884b00be 0xd401c894b0d62 0x20404182cf0506))) (q (q (w 0x2044e2808100da 0x5c414c8346805f 0xe5402280788063 0x1114253839913f6) (w 0x1dc3be8043010a 0xe1201ac6b30d76 0xf641e4844701ba 0x1ab400c8111016a)) (q (w 0x82c2ef8031006a 0x794137841505f2 0x158c2bd858b0b56 0x2804031805f0aaa) (w 0x14435986b10d5e 0x18c435d801b0d0e 0x63 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980336779),(1,14832844914),(2,33),(3,14698127515),(5,12617924778),(9,12282388594),(10,16980123837),(11,1121520016971808882),(12,12987489681336278122528),(13,1581239),(14,16644579359),(15,103366442541170),(16,1400971),(17,2072765),(18,1121520015293784209),(19,873804440313528350),(20,4237311748845011277399166108503592065286414408),(21,1499283),(22,16980385975),(23,9335061414273909784607),(24,588049805772123533474173084946394618527775),(25,16912326686),(27,136904298741917),(29,309519165923789312967598931985),(31,136901480046743),(32,7158183477945102811250),(35,1135030266030170142),(36,7464236255425580095599545913049122),(37,12953321617),(38,8265006121920630620221),(40,105558351159343),(41,1139547609620824178),(42,16643940383),(43,10551947467966604615705),(45,626472923775679528590733738014),(46,86322065752142),(48,14496768135),(50,12282028146),(52,103366375071858),(53,309519165960606225627701575709),(54,136347159748639),(55,15053083660431359811636),(57,14698078355),(58,14698234013),(59,1794195),(61,12281856078),(62,136901547188390),(64,46),(65,1491059),(67,12282126450),(68,138550747037810),(73,309519165923766780676683456544),(77,10588994101594923728925),(83,6510223390),(91,9187424416792713904242),(95,792357794553531445545344958494),(101,1441214007528095776),(128,1134992873239355453),(136,1135026959375114318),(138,1013426478417846350),(156,119852069642270),(160,8389500958),(165,136901480038553),(175,111234162421339913628229664),(186,6125535305539846956169048141152290),(187,120406859137138),(196,123158188458017),(198,279803768576604373966018437152),(234,63140865398124028221031242144504447048),(258,9150409317152643817502),(267,106390084321065885076414496),(271,16644489263),(272,309521583996838996413585424416),(293,279807093454649707523289243680),(296,4427691495237074878498),(299,9799024774),(301,111225787599529898595065903),(305,9335174021313803599986),(311,13577312604387119996975),(314,309519165923766780675810918429),(318,1103501769634365555),(333,9187473964634549231730),(340,16643940382),(343,8301908619468207169650),(344,36574175444396339576037408),(351,1116976276981882910),(352,14698569842),(361,138546786983967),(363,14295916658),(365,819738705199775883),(366,14161174642),(395,9298280537015010918515),(405,120406859235442),(409,1139547609687883890),(445,120960977158258),(473,139104932806770),(475,112),(492,14020088509751939129436),(497,2535581007247682056356713288040480),(586,66497856761726133561598091),(614,1842027226665910306),(626,3383583),(628,13614206068893428342816),(639,1135026959375114270),(645,3547439),(659,3547457),(664,80273610948638),(692,13577312604388730609711),(721,3416445),(726,3383659),(799,83566038081560),(809,12214255663),(846,34156139261156903793066016),(904,11806425149669892284448),(919,3514721),(922,29319845686869884500394006),(938,16644489294),(944,16644489246),(958,80273610948686),(960,3481969),(961,1135030266030686301),(975,13577366650333239574576),(1032,34156139369260889183813712),(1035,111225344855148633803726895),(1036,136904298954960),(1051,96718234826095207838384153),(1061,1179695),(1075,136903694680181),(1078,144),(1098,972892980448002194),(1108,12987016787981905813536),(1129,12987016787981637378080),(1132,309519165923789313519502458912),(1167,123151745146911),(1189,647199),(1191,1572928),(1206,279807093454708262015361998880),(1240,3579078226246335963158),(1250,917551),(1277,1134992874514653262),(1280,16912326734),(1282,105557411618847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4441ab886707b1 0x1cbc2d180750032 0x5d42c4858302fe 0x8ec08081f50092) (w 0x149c28580cb0e22 0x1ac424281d70062 0x14434386bb0c62 0x1acc35780810036)) (q (w 0xbc040808300ce 0x2044e2808100da 0x105418b8818805f 0xdac12d856905da) (w 0x170401281008063 0x162c29380590196 0x1a1c3598a010062 0x6c016894b0d76))) (q (q (w 0x154041802f0102 0x12ea012c081138a 0x205c1cc842b0046 0x184c2b1858b1152) (w 0xfc1aa40238036 0x1274000800b04fa 0x101c20880110042 0x8bc0fa807d02e2)) (q (w 0x8c29380cb0e22 0x6c30980810056 0x5d2000c0830c46 0x142c03a871102fe) (w 0x11c11d85ef0a4e 0x25b4125806b0b16 0x4314842d04b6 0x187405382b10c4e)))) (q (q (q (w 0x186430f860b03ae 0x6c30981a70c42 0x20401286230106 0x149c01b80be8003) (w 0x18a421680310b16 0x6c3098621005a 0x20c04080250c46 0x601282a90002)) (q (w 0x2005ca050101 0xea413a4001800a 0x187415f818c8023 0x44a5807a8043) (w 0x9600080528047 0x252c3aa802b8766 0x1cc16d402f8002 0x62018c32b02ee))) (q (q (w 0xbe4018811103aa 0x46c3cf815f01a2 0x13942d187810e5e 0x147428f85230a4a) (w 0xedc0288a01106e 0x253c0c480010102 0x1acc35d86af0d62 0x197c23f85df014a)) (q (w 0x20200cc02f1296 0x205a017c00100b6 0x2040a083b709d2 0x1d840178629006b) (w 0x7e430e86190312 0x642e9894f0c1e 0xbfc16b80b68033 0x170440c81150602))))) (q (q (q (q (w 0x1d5400b80590006 0x6404080011296 0xedc274826e806f 0x18a41f382ed0282) (w 0xdac00b82630006 0x7e404080010ec2 0x184c002860f0ba6 0x8c00cc019006e)) (q (w 0x8140108622806f 0x1ec0098081005e 0x184c0c480010032 0x8bc00f4021806e) (w 0xedc01a824b03ea 0x403d80810282 0x184c00080890c3a 0x640c48021006e))) (q (q (w 0x8601b8612803f 0x1a4176822f0d39 0x19400185311032 0x10b40d38087002e) (w 0x8c310802d0112 0x2040028001076e 0x19402085ee802f 0x189c110822f047a)) (q (w 0xb4044842d002e 0x840d380230c42 0x40408005076e 0x1e7a00bc01f0032) (w 0x16b43c08427033a 0x6610b85590aba 0x419980250005 0x7c00d821e803f)))) (q (q (q (w 0x5600b80150102 0x12a00fc0271095 0x26a010c84b02b2 0x225408d85fb06ae) (w 0x1dc16080d1000e 0x5c00d80010062 0xa2013c0150d76 0x139c1af87350b46)) (q (w 0x17ec02b89b101aa 0xec2e0804b029a 0x404086ad0222 0x1aec35880a5090a) (w 0x29400b86af004e 0x1ad401080150d66 0x20400a894b1402 0x86040863f002e))) (q (q (w 0x944266806f07b1 0x156c11f81a30b46 0x234c40888d907c6 0x22542f783570752) (w 0x1dc01882c1000e 0x121404080170036 0x188430f860b0002 0x186417980150c52)) (q (w 0x186c09c8018804f 0x18a43108081004e 0x6630c82f3002a 0x188c00c801f0101) (w 0x5600b80150066 0x6c00a80210ca5 0x5a00ac0170102 0x6c3b08015003a)))))) (q (q (q (q (w 0x560028015002e 0x5416e80a9069d 0xa6c1bd40178002 0x1aea003c0070002) (w 0x1acc08089fb0126 0x6604083b71296 0x1c040891f004a 0x4015400b8016)) (q (w 0x1b3200cc0190037 0x1b4c02686cb0126 0x253c04087830032 0x125200cc00b0036) (w 0xec04985c1045e 0x17435686b30efa 0xc16980670222 0xdcc00b83b700c2))) (q (q (w 0x6c0408001002a 0x2044a78019123e 0x2e01780038016 0x1c30c84ff12d9) (w 0x18a40a080110bde 0x184c04086230016 0xe00186210c3a 0x20400180670ea9)) (q (w 0x8c001c0030ec2 0x4c0a58014800f 0x29c158400b8002 0x2c04086270c46) (w 0xc00386130c3a 0x5541574003800a 0x21b400180150002 0x40a9804a8003)))) (q (w 0x6040884b002a 0x3400040038012 0x95c0078000800b 0x50006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h79 h86 h90 h95 h107 h111 h115 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1411,(R u119 (R u115 Z2621 115) 119),(R Z3956 u117 117)⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3031 59) 63),Z4063⟩,⟨Z694,Z2055,Z3506,Z694⟩,⟨Z1038,Z2283,Z3826,Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1478,Z2710,(R (R Z3976 u79 79) u117 117)⟩,⟨Z513,(R u34 Z1810 34),(R Z3121 u123 123),(R Z4094 u117 117)⟩,⟨Z779,Z2117,Z3616,Z779⟩,⟨Z1182,Z2333,Z3873,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R u86 Z1528 86),(R (R Z2884 u55 55) u64 64),(R Z4019 u87 87)⟩,⟨Z606,Z1874,Z3318,(R Z4128 u117 117)⟩,⟨Z795,(R u98 Z2163 98),Z3682,Z795⟩,⟨Z1274,Z2369,(R Z3906 u103 103),Z1274⟩⟩,⟨⟨(R u7 Z315 7),Z1644,(R (R Z2964 u123 123) u125 125),Z4040⟩,⟨Z634,(R u98 Z1944 98),Z3456,(R Z4161 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2242,Z3763,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u59 Z1357 59),(R (R Z2460 u47 47) u64 64),Z3930,(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1427,(R u115 Z2630 115),Z3960⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),(R u59 Z3074 59),Z4069⟩,⟨Z713,Z2070,Z3538,Z713⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2302 u47 47) u61 61),Z3831,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z176,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z3980 u79 79)⟩,⟨(R u107 Z542 107),(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),Z4100⟩,⟨Z783,(R u34 Z2128 34),Z3620,Z783⟩,⟨Z1192,Z2345,Z3878,Z1192⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u86 Z1535 86),(R u59 Z2916 59),(R Z4024 u87 87)⟩,⟨Z613,(R (R Z1901 u103 103) u117 117),Z3325,Z4133⟩,⟨Z815,(R u107 Z2211 107),Z3704,Z815⟩,⟨(R (R Z1286 u81 81) u90 90),Z2375,(R Z3914 u120 120),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1656 u95 95) u128 128),Z2978,Z4047⟩,⟨Z651,(R u7 Z1962 7),Z3463,Z4165⟩,⟨(R u18 Z891 18),(R u107 Z2254 107),Z3774,(R u18 Z891 18)⟩,⟨Z1381,(R Z2483 u111 111),Z3937,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1444 u84 84) u90 90),(R u119 (R u115 Z2639 115) 119),(R Z3965 u79 79)⟩,⟨(R u65 Z450 65),Z1746,(R u59 Z3081 59),Z4077⟩,⟨Z720,(R u107 Z2093 107),Z3589,Z720⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2324 u111 111),Z3848,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z194,Z1501,Z2761,(R Z3993 u103 103)⟩,⟨(R u107 Z558 107),(R u98 Z1837 98),Z3221,(R Z4106 u103 103)⟩,⟨Z787,(R u98 Z2148 98),Z3639,Z787⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z2359,Z3896,(R (R (R Z1233 u84 84) u87 87) u120 120)⟩⟩,⟨⟨Z282,Z1542,(R Z2937 u61 61),(R (R Z4030 u87 87) u120 120)⟩,⟨Z618,(R u34 Z1918 34),Z3337,Z4139⟩,⟨Z819,(R (R u107 Z2220 107) u123 123),Z3738,Z819⟩,⟨(R u18 Z1299 18),Z2379,Z3918,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z402 u71 71),(R u34 (R u1 Z1666 1) 34),Z2997,Z4052⟩,⟨Z663,Z2016,Z3488,Z663⟩,⟨(R u115 Z963 115),(R u107 Z2258 107),Z3800,(R u115 Z963 115)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2487 u128 128),(R Z3943 u87 87),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1469 u31 31) u61 61),Z2665,(R (R Z3969 u79 79) u103 103)⟩,⟨Z498,(R u115 (R u107 Z1792 107) 115),Z3112,Z4084⟩,⟨(R u7 Z726 7),(R u107 Z2103 107),Z3596,(R u7 Z726 7)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2329,Z3860,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1510,Z2871,Z4013⟩,⟨Z590,(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),(R Z4112 u103 103)⟩,⟨Z791,(R u98 Z2157 98),Z3661,Z791⟩,⟨Z1247,Z2364,Z3902,Z1247⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1628 u31 31) u64 64),Z2958,Z4034⟩,⟨Z627,(R u98 Z1937 98),Z3382,Z4147⟩,⟨Z823,Z2235,Z3758,Z823⟩,⟨(R u59 Z1345 59),Z2446,Z3924,(R u59 Z1345 59)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 (R u65 Z1692 65) 98),(R (R Z3016 u90 90) u114 114),Z4057⟩,⟨(R Z667 u79 79),Z2025,Z3495,(R Z667 u79 79)⟩,⟨(R u18 Z981 18),Z2266,Z3808,(R u18 Z981 18)⟩,⟨Z1400,(R u34 (R u18 Z2551 18) 34),Z3948,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1412,(R u115 Z2623 115),(R Z3957 u120 120)⟩,⟨(R u1 Z426 1),(R u98 Z1730 98),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4064⟩,⟨Z695,(R (R Z2058 u103 103) u120 120),Z3521,Z695⟩,⟨Z1043,(R (R Z2297 u47 47) u61 61),Z3827,Z1043⟩⟩,⟨⟨(R u65 Z130 65),Z1479,(R (R Z2721 u55 55) u61 61),(R (R Z3977 u79 79) u120 120)⟩,⟨Z517,(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),(R Z4096 u120 120)⟩,⟨Z780,(R u34 Z2119 34),Z3617,Z780⟩,⟨Z1189,Z2339,Z3874,Z1189⟩⟩,⟨⟨(R u65 Z238 65),Z1529,Z2912,(R Z4020 u87 87)⟩,⟨Z607,Z1877,Z3319,(R Z4129 u120 120)⟩,⟨Z796,(R u107 Z2198 107),Z3688,Z796⟩,⟨Z1277,Z2370,Z3908,Z1277⟩⟩,⟨⟨(R u7 Z317 7),Z1649,Z2965,Z4041⟩,⟨Z637,(R u98 Z1948 98),Z3458,(R Z4162 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2250 107),Z3764,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1369,(R Z2461 u64 64),Z3931,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,(R u119 (R u115 Z2632 115) 119),(R Z3961 u79 79)⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R u59 Z3075 59),Z4070⟩,⟨Z715,Z2083,Z3543,Z715⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2307,Z3832,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z185,(R (R Z1497 u95 95) u125 125),Z2753,(R Z3981 u87 87)⟩,⟨(R u107 Z547 107),(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),Z4102⟩,⟨Z784,(R u34 Z2131 34),Z3632,Z784⟩,⟨Z1200,Z2356,Z3879,Z1200⟩⟩,⟨⟨Z275,Z1536,Z2922,(R Z4025 u87 87)⟩,⟨Z614,(R (R Z1904 u103 103) u117 117),Z3327,(R Z4136 u117 117)⟩,⟨Z816,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3706,Z816⟩,⟨(R u18 Z1290 18),Z2376,Z3915,(R u18 Z1290 18)⟩⟩,⟨⟨Z353,(R (R Z1657 u95 95) u128 128),Z2989,Z4048⟩,⟨Z652,(R (R Z1979 u47 47) u55 55),Z3464,Z4166⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u107 Z2255 107),Z3793,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2484 u111 111) u128 128),Z3938,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1446 u84 84) u90 90),(R (R u115 Z2644 115) u123 123),(R Z3966 u79 79)⟩,⟨(R u65 Z452 65),(R (R Z1770 u43 43) u51 51),Z3085,Z4078⟩,⟨Z721,(R u107 Z2094 107),Z3591,Z721⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2325 u111 111) u125 125),Z3849,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1503,(R Z2778 u22 22),(R Z4007 u117 117)⟩,⟨(R Z559 u79 79),(R u98 Z1838 98),Z3222,(R (R Z4109 u103 103) u117 117)⟩,⟨Z788,(R u98 Z2151 98),Z3641,Z788⟩,⟨Z1235,Z2361,(R Z3897 u79 79),Z1235⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1546 86),Z2946,(R Z4031 u87 87)⟩,⟨Z621,(R u34 Z1924 34),Z3339,Z4140⟩,⟨Z820,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3739,Z820⟩,⟨(R u18 Z1303 18),Z2380,(R Z3919 u79 79),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R u1 Z1668 1) 34),Z3003,(R Z4053 u103 103)⟩,⟨Z664,Z2019,Z3489,Z664⟩,⟨(R (R (R Z964 u81 81) u84 84) u87 87),(R u107 Z2259 107),Z3801,(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2488,Z3944,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1470 u31 31) u61 61),(R Z2671 u51 51),(R Z3971 u79 79)⟩,⟨(R (R Z509 u66 66) u90 90),Z1799,(R (R Z3118 u123 123) u128 128),Z4086⟩,⟨(R (R Z747 u31 31) u47 47),(R u107 Z2106 107),Z3613,(R (R Z747 u31 31) u47 47)⟩,⟨(R u86 Z1126 86),Z2330,Z3861,(R u86 Z1126 86)⟩⟩,⟨⟨(R u1 Z211 1),Z1513,(R (R Z2880 u55 55) u64 64),Z4015⟩,⟨Z597,Z1852,(R (R Z3227 u125 125) u128 128),(R Z4113 u103 103)⟩,⟨Z792,(R u98 Z2158 98),Z3663,Z792⟩,⟨Z1254,Z2365,Z3903,Z1254⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1629 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4035⟩,⟨Z628,(R u98 Z1938 98),Z3417,Z4151⟩,⟨(R Z825 u79 79),Z2236,Z3759,(R Z825 u79 79)⟩,⟨(R u59 Z1350 59),(R (R Z2456 u47 47) u64 64),Z3925,(R u59 Z1350 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1694 65) 98),(R (R Z3017 u90 90) u114 114),(R Z4060 u117 117)⟩,⟨(R Z668 u79 79),Z2028,Z3496,(R Z668 u79 79)⟩,⟨(R u18 Z983 18),Z2267,Z3809,(R u18 Z983 18)⟩,⟨Z1401,(R u34 (R u18 Z2557 18) 34),(R Z3949 u103 103),Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1413,(R u119 (R u115 Z2626 115) 119),Z3958⟩,⟨(R u65 Z437 65),(R u98 Z1731 98),Z3071,Z4066⟩,⟨Z700,(R (R Z2060 u103 103) u120 120),Z3524,Z700⟩,⟨(R Z1044 u22 22),(R (R Z2299 u47 47) u61 61),Z3829,(R Z1044 u22 22)⟩⟩,⟨⟨Z172,Z1490,(R (R Z2722 u55 55) u61 61),(R Z3978 u79 79)⟩,⟨Z518,(R u34 Z1813 34),Z3177,Z4097⟩,⟨Z781,(R u34 Z2122 34),Z3618,Z781⟩,⟨Z1190,Z2341,Z3875,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1530,(R u59 Z2914 59),(R Z4021 u87 87)⟩,⟨Z610,Z1887,Z3321,Z4131⟩,⟨Z797,(R u107 Z2200 107),Z3697,Z797⟩,⟨Z1280,Z2371,Z3909,Z1280⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1654 u95 95) u128 128),Z2966,(R Z4045 u117 117)⟩,⟨Z638,(R u98 Z1949 98),Z3460,(R Z4163 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2252 107),Z3767,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1370,Z2474,(R Z3935 u117 117),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1439,(R u119 (R u115 Z2633 115) 119),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),(R u59 Z3079 59),(R Z4074 u117 117)⟩,⟨Z718,(R Z2088 u43 43),Z3553,Z718⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2309,Z3841,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1499 u95 95) u125 125),Z2755,Z3985⟩,⟨(R u107 Z548 107),(R u98 Z1829 98),(R (R Z3201 u61 61) u64 64),(R Z4104 u103 103)⟩,⟨Z785,(R u34 Z2137 34),Z3633,Z785⟩,⟨Z1202,Z2357,Z3881,Z1202⟩⟩,⟨⟨(R u86 Z276 86),(R u86 Z1540 86),(R u59 Z2926 59),(R Z4026 u87 87)⟩,⟨Z615,Z1905,Z3328,(R Z4137 u120 120)⟩,⟨Z817,(R (R u107 Z2218 107) u111 111),Z3733,Z817⟩,⟨(R u18 Z1296 18),Z2377,Z3916,(R u18 Z1296 18)⟩⟩,⟨⟨(R Z400 u71 71),Z1659,Z2992,Z4049⟩,⟨Z653,Z2011,Z3465,Z4167⟩,⟨Z917,(R u107 Z2256 107),Z3794,Z917⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2485 u111 111) u128 128),Z3939,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1447,Z2647,(R Z3967 u79 79)⟩,⟨(R Z484 u2 2),(R u115 (R u107 Z1780 107) 115),(R Z3097 u64 64),(R Z4079 u103 103)⟩,⟨Z722,Z2096,Z3594,Z722⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2326 u111 111) u125 125),Z3852,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u1 Z200 1),Z1504,(R u86 Z2799 86),(R Z4009 u120 120)⟩,⟨Z565,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R (R Z4110 u103 103) u120 120)⟩,⟨Z789,(R u98 Z2152 98),Z3644,Z789⟩,⟨Z1236,Z2362,(R Z3900 u87 87),Z1236⟩⟩,⟨⟨Z288,Z1606,Z2947,(R Z4032 u87 87)⟩,⟨Z622,(R u98 Z1932 98),Z3341,(R Z4143 u117 117)⟩,⟨Z821,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3741,Z821⟩,⟨(R u18 Z1306 18),Z2381,(R Z3922 u87 87),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 (R u1 Z1669 1) 34),(R (R Z3013 u90 90) u114 114),Z4055⟩,⟨(R Z665 u79 79),Z2020,Z3491,(R Z665 u79 79)⟩,⟨(R u18 Z972 18),Z2261,Z3803,(R u18 Z972 18)⟩,⟨Z1394,(R Z2512 u51 51),Z3945,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1471 u31 31) u61 61),(R u115 Z2681 115),(R Z3972 u79 79)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),Z4089⟩,⟨Z777,Z2109,Z3614,Z777⟩,⟨(R u7 Z1132 7),Z2331,Z3866,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z225 65),Z1516,(R (R Z2881 u55 55) u64 64),(R Z4017 u87 87)⟩,⟨Z599,Z1866,(R Z3229 u128 128),Z4124⟩,⟨Z793,(R u98 Z2160 98),Z3665,Z793⟩,⟨Z1259,Z2367,Z3904,Z1259⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1630 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z631,(R u98 Z1942 98),Z3427,(R (R Z4158 u117 117) u120 120)⟩,⟨(R Z826 u79 79),Z2240,Z3761,(R Z826 u79 79)⟩,⟨(R u59 Z1351 59),(R (R Z2458 u47 47) u64 64),Z3927,(R u59 Z1351 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1695 65) 98),(R u63 (R u59 Z3019 59) 63),(R Z4061 u120 120)⟩,⟨(R Z670 u79 79),Z2031,Z3498,(R Z670 u79 79)⟩,⟨(R u18 Z985 18),Z2275,Z3817,(R u18 Z985 18)⟩,⟨Z1406,(R u34 (R u18 Z2560 18) 34),Z3951,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,(R u119 (R u115 Z2627 115) 119),Z3959⟩,⟨(R u65 Z440 65),(R u98 Z1732 98),(R u59 Z3073 59),(R Z4067 u103 103)⟩,⟨Z701,Z2064,Z3536,Z701⟩,⟨(R u86 Z1057 86),(R (R Z2300 u47 47) u61 61),Z3830,(R u86 Z1057 86)⟩⟩,⟨⟨Z174,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3979 u79 79)⟩,⟨(R Z536 u43 43),(R u98 Z1826 98),(R (R Z3198 u61 61) u64 64),Z4099⟩,⟨Z782,(R u34 Z2125 34),Z3619,Z782⟩,⟨Z1191,Z2343,Z3877,Z1191⟩⟩,⟨⟨(R Z244 u71 71),(R u86 Z1534 86),(R u59 Z2915 59),(R (R Z4022 u87 87) u103 103)⟩,⟨Z611,(R (R Z1899 u103 103) u117 117),Z3323,Z4132⟩,⟨Z814,(R u107 Z2205 107),Z3703,Z814⟩,⟨(R (R Z1282 u81 81) u90 90),Z2374,(R Z3913 u117 117),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1655 u95 95) u128 128),Z2972,(R Z4046 u120 120)⟩,⟨Z650,Z1955,Z3462,(R Z4164 u120 120)⟩,⟨(R u18 Z887 18),(R u107 Z2253 107),Z3773,(R u18 Z887 18)⟩,⟨Z1375,(R (R Z2482 u111 111) u128 128),(R Z3936 u120 120),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1441 u84 84) u90 90),(R u115 Z2636 115),(R Z3964 u79 79)⟩,⟨(R u65 Z449 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u59 Z3080 59),(R Z4075 u120 120)⟩,⟨Z719,(R u107 Z2091 107),Z3560,Z719⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2323 u111 111) u125 125),Z3847,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1500,Z2756,Z3987⟩,⟨(R u107 Z554 107),(R u98 Z1836 98),Z3220,(R Z4105 u103 103)⟩,⟨Z786,(R u98 Z2145 98),Z3635,Z786⟩,⟨(R u86 Z1222 86),Z2358,Z3895,(R u86 Z1222 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1541 86),(R u59 Z2927 59),(R (R Z4029 u87 87) u117 117)⟩,⟨Z616,(R u34 Z1906 34),Z3335,Z4138⟩,⟨Z818,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3735,Z818⟩,⟨(R u18 Z1297 18),Z2378,Z3917,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z401 u71 71),(R u34 (R u1 Z1663 1) 34),Z2994,Z4050⟩,⟨Z654,Z2013,Z3467,Z654⟩,⟨(R Z941 u51 51),(R u107 Z2257 107),Z3799,(R Z941 u51 51)⟩,⟨(R Z1391 u123 123),(R (R Z2486 u111 111) u128 128),(R Z3940 u79 79),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1455,Z2664,(R Z3968 u79 79)⟩,⟨Z486,(R u107 Z1781 107),Z3111,(R Z4080 u103 103)⟩,⟨Z723,(R u107 Z2102 107),Z3595,Z723⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2328 u111 111) u125 125),Z3854,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1507,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4011⟩,⟨Z587,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),(R Z4111 u103 103)⟩,⟨Z790,(R u98 Z2154 98),Z3651,Z790⟩,⟨Z1242,Z2363,Z3901,Z1242⟩⟩,⟨⟨(R u86 Z293 86),Z1620,Z2948,(R Z4033 u87 87)⟩,⟨Z625,(R u98 Z1936 98),Z3375,(R Z4145 u120 120)⟩,⟨Z822,Z2223,Z3756,Z822⟩,⟨Z1341,Z2435,Z3923,Z1341⟩⟩,⟨⟨Z405,(R u98 (R u65 Z1689 65) 98),(R (R Z3015 u90 90) u114 114),Z4056⟩,⟨(R Z666 u79 79),Z2021,Z3493,(R Z666 u79 79)⟩,⟨(R u18 Z974 18),Z2262,Z3806,(R u18 Z974 18)⟩,⟨Z1399,(R (R (R Z2539 u81 81) u114 114) u117 117),Z3946,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1473 u31 31) u61 61),Z2706,(R Z3973 u79 79)⟩,⟨Z512,(R u34 Z1803 34),(R (R Z3120 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨Z778,Z2115,Z3615,Z778⟩,⟨(R (R Z1151 u31 31) u55 55),Z2332,Z3868,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1519,(R (R Z2883 u55 55) u64 64),(R Z4018 u87 87)⟩,⟨Z604,Z1868,Z3317,Z4125⟩,⟨Z794,(R u98 Z2161 98),Z3680,Z794⟩,⟨Z1273,Z2368,Z3905,Z1273⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1631 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨Z633,(R u98 Z1943 98),Z3439,(R Z4160 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2241,Z3762,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u59 Z1356 59),(R (R Z2459 u47 47) u64 64),(R Z3928 u103 103),(R u59 Z1356 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1720 34),(R u63 (R u59 Z3025 59) 63),Z4062⟩,⟨Z671,Z2052,Z3505,Z671⟩,⟨Z1023,Z2276,Z3823,Z1023⟩,⟨Z1407,(R u34 (R u18 Z2561 18) 34),Z3952,Z1407⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
