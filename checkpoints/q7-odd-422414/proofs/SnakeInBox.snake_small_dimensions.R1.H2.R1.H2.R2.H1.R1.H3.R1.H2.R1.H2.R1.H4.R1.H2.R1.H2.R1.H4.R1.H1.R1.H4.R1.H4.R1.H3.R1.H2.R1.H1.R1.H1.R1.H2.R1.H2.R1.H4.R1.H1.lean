import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2577220 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443220149) (lf 1810637) (lf 3342691)) (node (lf 5570453523) (lf 16980091053) (lf 67627280850987) (lf 1335326)) (node (lf 1384611) (lf 14564270217) (lf 68727597867093) (lf 138550679928886)) (node (lf 15906218155) (lf 16309215443) (lf 139104664395965) (lf 16643981418))) (node (node (lf 11208351879) (lf 101167352135830) (lf 106993846205060452603936802) (lf 245776)) (node (lf 30238650343447) (lf 811075) (lf 139104396091565) (lf 11677319203)) (node (lf 56628003266567) (lf 6241787981) (lf 8121147495) (lf 1876163)) (node (lf 11745419407) (lf 14564368533) (lf 576527830432333886) (lf 11745419407))) (node (node (lf 2730307288387953983499) (lf 16711622837) (lf 65427989127207) (lf 245784)) (node (lf 252215324504653832) (lf 56630151028807) (lf 576522881959002192) (lf 16241279011)) (node (lf 7046897705) (lf 423382350740144142) (lf 4722911483303528431672) (lf 13825294414)) (node (lf 63225610018867) (lf 118211661586583) (lf 3326245) (lf 63225610018867))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 62129454243913) (lf 245788)) (node (lf 51131384569869) (lf 7896134315035445444742) (lf 4501537042520553046066) (lf 131953073193006)) (node (lf 58827831861259) (lf 14027448525) (lf 8255332411) (lf 1876074)) (node (lf 133603213598867) (lf 16711885001) (lf 3211591) (lf 133603213598867)))) (node (node (node (lf 1597575) (lf 65424767508519) (lf 16980353237) (lf 3342701)) (node (lf 12013723795) (lf 4228341791) (lf 549498535348551722) (lf 548894)) (node (lf 1482921) (lf 58829040082955) (lf 136905641320661) (lf 117660227125306)) (node (lf 8707709976289488486540) (lf 8929188018558074372242) (lf 139104597278908) (lf 138554572243056))) (node (node (lf 13356032135) (lf 31339772813337) (lf 1089996469384528034) (lf 12482723856)) (node (lf 118209782145171) (lf 1859779) (lf 1080994217999302828) (lf 12482723875)) (node (lf 100616656707719) (lf 14027432139) (lf 7986896983) (lf 1597546)) (node (lf 26941189333009) (lf 1761367) (lf 1729453183732744304) (lf 26941189333009))) (node (node (lf 13624270987) (lf 2287666513556575436826) (lf 531481387455791142) (lf 12482723864)) (node (lf 396347555212066824) (lf 56630151012359) (lf 576522881690370096) (lf 16912449571)) (node (lf 12416589993) (lf 14027448523) (lf 136905641238713) (lf 138552290541646)) (node (lf 63225878470707) (lf 118211594469526) (lf 3277107) (lf 63225878470707))) (node (node (lf 95667109314694) (lf 68723570860085) (lf 108807751488355205353373736) (lf 12482723868)) (node (lf 414364153013288972) (lf 5436416071) (lf 134706483585203) (lf 102266795671606)) (node (lf 96218878664843) (lf 16174948553) (lf 70926889492573) (lf 16242221170)) (node (lf 8929061900174174208146) (lf 14832722075) (lf 3195211) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 4353710855362368028694) (lf 6375989279) (lf 3252619)) (node (lf 14161436819) (lf 12685090993) (lf 68727060930667) (lf 827422)) (node (lf 1876149) (lf 13893214411) (lf 139104933028053) (lf 12483117114)) (node (lf 279249568330498062) (lf 5704933397) (lf 1056863) (lf 279249568330498062))) (node (node (lf 22541666230281) (lf 66524279021593) (lf 958565) (lf 1875984)) (node (lf 117659959222418) (lf 1679561) (lf 1974447) (lf 14362001443)) (node (lf 127005875298439) (lf 14832771277) (lf 7986667575) (lf 16241942642)) (node (lf 11879702701) (lf 4353854988144777773126) (lf 3293443) (lf 11879702701))) (node (node (lf 15944059559947) (lf 4501284809600976371738) (lf 15638257863) (lf 827416)) (node (lf 32437673631771) (lf 118211393167559) (lf 16175145137) (lf 11677491246)) (node (lf 8560118009301034123400) (lf 936862535504150670) (lf 136905574121656) (lf 14362165334)) (node (lf 92487031319405306755432466) (lf 66526426767385) (lf 3277117) (lf 92487031319405306755432466))) (node (node (lf 44531361882121) (lf 68723570745373) (lf 136905372803273) (lf 1875996)) (node (lf 352291) (lf 5973352521) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 783720904639398026) (lf 47834460741651) (lf 68726792364093) (lf 16913309820)) (node (lf 4094107701) (lf 14765670554) (lf 3211601) (lf 4094107701)))) (node (node (node (lf 4764803079) (lf 101717107859607) (lf 1777873) (lf 3309953)) (node (lf 14228299922) (lf 12617973936) (lf 68727060930637) (lf 16107044894)) (node (lf 56628003282983) (lf 1679437) (lf 9150688575524852891828) (lf 138550948364346)) (node (lf 11879702699) (lf 14832804051) (lf 1007679) (lf 11879702699))) (node (node (lf 13423149193) (lf 136901614297269) (lf 2007269) (lf 16241278992)) (node (lf 31337759285257) (lf 1876181) (lf 131956832059566) (lf 868387)) (node (lf 8486322024707295297670) (lf 8707854109071898132620) (lf 70926621024313) (lf 16913031292)) (node (lf 16174686377) (lf 4353854987594686316566) (lf 3195173) (lf 16174686377))) (node (node (lf 13691363466) (lf 102816351084699) (lf 15504007335) (lf 16107044888)) (node (lf 12550627475) (lf 127008023109831) (lf 1990771) (lf 11677769774)) (node (lf 58827831877675) (lf 62127843434513) (lf 8389615731) (lf 138552827412566)) (node (lf 133603213615283) (lf 14564384969) (lf 3227973) (lf 133603213615283))) (node (node (lf 360314359609671688) (lf 16980091067) (lf 9150666052579048063144) (lf 16241279004)) (node (lf 1400995) (lf 13490512009) (lf 66528306159701) (lf 12214681654)) (node (lf 4094042157) (lf 133605092925651) (lf 4722929499900524331068) (lf 136354877866086)) (node (lf 12148170901) (lf 68725718556701) (lf 3293533) (lf 12148170901))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 2072797) (lf 3309929)) (node (lf 3025491222364862709779) (lf 1135011022429913260) (lf 59930564976683) (lf 11677319198)) (node (lf 1417379) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 12482797626)) (node (lf 12685025453) (lf 14430134419) (lf 139104127525053) (lf 16912449642))) (node (node (lf 13355835527) (lf 101167352037526) (lf 106994141352965631956762658) (lf 1335312)) (node (lf 47830836387863) (lf 1630403) (lf 132507057627309) (lf 11678277678)) (node (lf 56628540137479) (lf 7315529805) (lf 8121147479) (lf 15435874371)) (node (lf 792729753094504590) (lf 16443482325) (lf 8658067577) (lf 792729753094504590))) (node (node (lf 10403029131) (lf 16711622825) (lf 531481937547378758) (lf 1335320)) (node (lf 396330512580509704) (lf 47833655336967) (lf 576522881959002160) (lf 16241680498)) (node (lf 11879653543) (lf 423382350740111374) (lf 4464643554372395663416) (lf 131955220676686)) (node (lf 32439150206995) (lf 118761685926086) (lf 3244331) (lf 32439150206995))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 62129454243881) (lf 1335324)) (node (lf 270231922305826828) (lf 8486430125394151096454) (lf 4501537042520552914994) (lf 133052584837166)) (node (lf 90067113590792198824411146) (lf 14027448521) (lf 8255266875) (lf 16107044965)) (node (lf 6863008549520194945170) (lf 1117012018962530504) (lf 3293511) (lf 6863008549520194945170)))) (node (node (node (lf 1204363) (lf 30239992635415) (lf 16980353229) (lf 3285391)) (node (lf 14161207443) (lf 4228309039) (lf 549498535348355114) (lf 1597470)) (node (lf 1876137) (lf 58829174300683) (lf 136905641320629) (lf 12483076154)) (node (lf 1433647) (lf 5973385299) (lf 139104060407996) (lf 136355683172466))) (node (node (lf 7305658333200028598407) (lf 31339772715033) (lf 827491) (lf 1597456)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 1135037413527748780) (lf 12483584058)) (node (lf 127005875314855) (lf 14832738507) (lf 7986896951) (lf 16107044931)) (node (lf 62125695688721) (lf 52232775721031) (lf 3162371) (lf 62125695688721))) (node (node (lf 11476885643) (lf 4501284810151336230954) (lf 15638257891) (lf 1597464)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 16175177937) (lf 16912769148)) (node (lf 15637815465) (lf 14027448519) (lf 136905641107641) (lf 14362124374)) (node (lf 63225610002451) (lf 1777753) (lf 3309875) (lf 63225610002451))) (node (node (lf 113259295359110) (lf 33539064438813) (lf 136905372803303) (lf 1597468)) (node (lf 414364153013239820) (lf 5973286983) (lf 134156727894226) (lf 12214362166)) (node (lf 102815948431499) (lf 1080978823360118984) (lf 70926889492541) (lf 16643981413)) (node (lf 1482805) (lf 14161633435) (lf 3244363) (lf 1482805)))) (node (node (node (lf 1597587) (lf 4353710854812276670486) (lf 14832836817) (lf 3187075)) (node (lf 15944596496403) (lf 1548473) (lf 62129722712109) (lf 1875998)) (node (lf 1026919682631073954) (lf 13758980235) (lf 139104933028021) (lf 131953878499386)) (node (lf 279249568330465294) (lf 7852466261) (lf 1056831) (lf 279249568330465294))) (node (node (lf 40133852274697) (lf 11511308765289750364200) (lf 1876195) (lf 15435874320)) (node (lf 117659959222406) (lf 1745097) (lf 1892559) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 2039929) (lf 16643981379)) (node (lf 11879702697) (lf 4353854988144777773078) (lf 3326211) (lf 11879702697))) (node (node (lf 24740957921293) (lf 103916399648939) (lf 15638257831) (lf 1875992)) (node (lf 32437539397643) (lf 127008023060679) (lf 132507057856721) (lf 13087653934)) (node (lf 1400875) (lf 1712209) (lf 136905573990584) (lf 131955757547606)) (node (lf 102816619602099) (lf 12691900403601495457864) (lf 3350935) (lf 102816619602099))) (node (node (lf 44533509398537) (lf 11658900734477227950124) (lf 136905372803241) (lf 15435874332)) (node (lf 417827) (lf 14027399367) (lf 133605831098546) (lf 12214640694)) (node (lf 837764100167843978) (lf 63227757748243) (lf 4722929499901061333084) (lf 15435907174)) (node (lf 7852236853) (lf 14765605018) (lf 3244369) (lf 7852236853)))) (node (node (node (lf 4765048839) (lf 100617327796375) (lf 14765719760) (lf 3342721)) (node (lf 1237015) (lf 581699) (lf 68727060930605) (lf 16241279006)) (node (lf 56628540153895) (lf 5436448843) (lf 9298262528114529304756) (lf 13826023502)) (node (lf 11879702695) (lf 16443416787) (lf 974943) (lf 11879702695))) (node (node (lf 1138699) (lf 12416639145) (lf 1892455) (lf 16643981328)) (node (lf 48929945329673) (lf 1026937276964864194) (lf 1974385) (lf 1335402)) (node (lf 1384489) (lf 1695823) (lf 70926620893241) (lf 117661569302606)) (node (lf 1080961229026328744) (lf 119311441748167) (lf 3227941) (lf 1080961229026328744))) (node (node (lf 1171471) (lf 846779546229620890) (lf 1044962122311188646) (lf 16241279000)) (node (lf 12550627467) (lf 118211393151111) (lf 65428794531891) (lf 15369355310)) (node (lf 32438747488267) (lf 62127843418129) (lf 8389615723) (lf 15435874405)) (node (lf 102816619585683) (lf 16711885015) (lf 3260741) (lf 102816619585683))) (node (node (lf 360314359609655304) (lf 139100906021045) (lf 8855486620552901755048) (lf 16643981340)) (node (lf 1466531) (lf 14564335817) (lf 66528306159669) (lf 131953610063926)) (node (lf 7315365933) (lf 118211795902611) (lf 4612235521360850026556) (lf 138553901154406)) (node (lf 16443154611) (lf 68725718491165) (lf 3318163) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 16980353237) (lf 3342697)) (node (lf 10403094675) (lf 4228341815) (lf 58830516477995) (lf 12214255646)) (node (lf 1482915) (lf 1663051) (lf 112434676557187076642734132) (lf 13087752250)) (node (lf 15906250925) (lf 133605092909203) (lf 139104597410012) (lf 133057014022256))) (node (node (lf 11208417415) (lf 100617260679318) (lf 106994141370980030466244642) (lf 11677319184)) (node (lf 47832447000599) (lf 1663171) (lf 139104127393965) (lf 12214255651)) (node (lf 100617059377319) (lf 5436448781) (lf 8121147447) (lf 15436636262)) (node (lf 1450033) (lf 14832803989) (lf 8658067569) (lf 1450033))) (node (node (lf 10403045515) (lf 1116994424628740264) (lf 531481937547378726) (lf 11677319192)) (node (lf 396347555212083220) (lf 56630687948871) (lf 508966138500743216) (lf 16643981347)) (node (lf 12416524455) (lf 423381800648753166) (lf 4722911483302723125304) (lf 133054732320846)) (node (lf 63225878454323) (lf 118761685926038) (lf 3326251) (lf 63225878454323))) (node (node (lf 43433863667727) (lf 1548349) (lf 66528037642281) (lf 11677319196)) (node (lf 414347110381682700) (lf 8486466154191170060422) (lf 4501537041969656250418) (lf 136351119769646)) (node (lf 90068884478223274941366282) (lf 16174948559) (lf 2072701) (lf 16108003440)) (node (lf 8929061901273753084066) (lf 14832787659) (lf 3342663) (lf 8929061901273753084066)))) (node (node (node (lf 1335435) (lf 4353710855362368127014) (lf 6376054863) (lf 3309941)) (node (lf 12013756563) (lf 4228309023) (lf 549497984988561450) (lf 13825064990)) (node (lf 1482925) (lf 12175202411205714526218) (lf 139104664576213) (lf 15369453626)) (node (lf 26941189349415) (lf 6241820755) (lf 1056891) (lf 138554706460786))) (node (node (lf 1122313) (lf 66524279136281) (lf 860261) (lf 13825064976)) (node (lf 100065692762246) (lf 1646787) (lf 1974503) (lf 1597603)) (node (lf 100617059360903) (lf 15906480331) (lf 7986798679) (lf 16107724912)) (node (lf 62125695672337) (lf 52232641470487) (lf 3187075) (lf 62125695672337))) (node (node (lf 13624369291) (lf 4501284810151336230938) (lf 128108608643271) (lf 13825064984)) (node (lf 17044376608787) (lf 98531217785703672605851654) (lf 16175177905) (lf 100067235512366)) (node (lf 12416524425) (lf 14027448463) (lf 136904835801273) (lf 15369683030)) (node (lf 63225878437907) (lf 48934106603545) (lf 3211577) (lf 63225878437907))) (node (node (lf 113261375774858) (lf 68723570860061) (lf 136904835915977) (lf 13825064988)) (node (lf 52228882915343) (lf 7047028807) (lf 134156727894194) (lf 13087719478)) (node (lf 102816082649227) (lf 1728595) (lf 70926889361469) (lf 16644874360)) (node (lf 3825639475) (lf 14765670602) (lf 3293515) (lf 3825639475)))) (node (node (node (lf 873787397950750854) (lf 101717107957927) (lf 1810649) (lf 3219847)) (node (lf 29139004497941) (lf 1548465) (lf 68726792478797) (lf 15435874334)) (node (lf 1368103) (lf 13893197963) (lf 139104664330421) (lf 133053390143546)) (node (lf 279249018239107086) (lf 4280059004650550607892) (lf 1007735) (lf 279249018239107086))) (node (node (lf 11275411590) (lf 11511308765289616048152) (lf 1908965) (lf 868368)) (node (lf 31337759301653) (lf 1876169) (lf 1892527) (lf 1876131)) (node (lf 8486322024707362447522) (lf 14027432077) (lf 66528440393833) (lf 16644595832)) (node (lf 16174686383) (lf 4353827965996922093590) (lf 3350935) (lf 16174686383))) (node (node (lf 42333143965709) (lf 103916399648923) (lf 128108608413863) (lf 15435874328)) (node (lf 32437673615379) (lf 118210990497927) (lf 132507057660081) (lf 113261375242286)) (node (lf 32438747504683) (lf 44535523155985) (lf 136904768684216) (lf 133055269191766)) (node (lf 133602945179827) (lf 14564384981) (lf 3178821) (lf 133602945179827))) (node (node (lf 216182128902242312) (lf 12685107381) (lf 132506789159081) (lf 868380)) (node (lf 811043) (lf 14564270279) (lf 2007157) (lf 15369420854)) (node (lf 837765199679471754) (lf 12470512450370236071954) (lf 4722929499901061333052) (lf 131956831289446)) (node (lf 12416622771) (lf 14094516378) (lf 3162451) (lf 12416622771)))) (node (node (node (lf 13355786375) (lf 828762948696850582) (lf 1859683) (lf 196624)) (node (lf 17044108140563) (lf 614467) (lf 110016824881924623227781164) (lf 16643981342)) (node (lf 30239724199943) (lf 6241755211) (lf 9298276040562678857908) (lf 14362001475)) (node (lf 11745452199) (lf 14832836821) (lf 974911) (lf 11745452199))) (node (node (lf 5033385995) (lf 16711622839) (lf 57731273482311) (lf 16912449552)) (node (lf 48932092846101) (lf 1630279) (lf 70926084186161) (lf 16107044899)) (node (lf 7046766631) (lf 44535523139655) (lf 4722911483303528562776) (lf 15369617486)) (node (lf 1466419) (lf 119311441748119) (lf 3260709) (lf 1466419))) (node (node (lf 43431850270727) (lf 103366643826858) (lf 1908841) (lf 16643981336)) (node (lf 102264984453258) (lf 127008023044231) (lf 63228563054643) (lf 126455514972206)) (node (lf 58827831894059) (lf 62127843385361) (lf 8389615675) (lf 15436914790)) (node (lf 133603213631667) (lf 136903762043081) (lf 3293509) (lf 133603213631667))) (node (node (lf 1204243) (lf 139100906021037) (lf 9150634525732254580904) (lf 16912449564)) (node (lf 1859747) (lf 15638077641) (lf 68727329415253) (lf 133053121708086)) (node (lf 11879686315) (lf 16309199059) (lf 139104664527069) (lf 16107044970)) (node (lf 12685090997) (lf 1567320846287667276) (lf 3162467) (lf 12685090997))))) (node (node (node (node (lf 1335431) (lf 31339772796967) (lf 16980353229) (lf 3309933)) (node (lf 10403111059) (lf 4228341807) (lf 549498535348551754) (lf 12482723870)) (node (lf 1417385) (lf 58829174317131) (lf 139104933028083) (lf 113262180548666)) (node (lf 15906349229) (lf 16309182611) (lf 139104597409980) (lf 136355548954736))) (node (node (lf 13355901063) (lf 1515577) (lf 1035953273856082082) (lf 12214255632)) (node (lf 47832447049751) (lf 1728707) (lf 1135039063399366860) (lf 12215148598)) (node (lf 96218610196615) (lf 7315628109) (lf 7986896999) (lf 868419)) (node (lf 26941189365777) (lf 9003002018649834406036) (lf 8658034801) (lf 26941189365777))) (node (node (lf 11476787339) (lf 1531963) (lf 531481937547149350) (lf 12214255640)) (node (lf 396347555212083208) (lf 47834057990151) (lf 576522881958805552) (lf 16644333688)) (node (lf 15637749927) (lf 114912858300615) (lf 136905641238745) (lf 136353267253326)) (node (lf 32439284424723) (lf 118761685827734) (lf 3162419) (lf 32439284424723))) (node (node (lf 113811198697611) (lf 33539064504349) (lf 108807751456828358694338600) (lf 12214255644)) (node (lf 414364153013288980) (lf 1646665) (lf 134706483716275) (lf 138550143057966)) (node (lf 102816082665643) (lf 16174948557) (lf 70926889558077) (lf 16241279077)) (node (lf 8929043885775664726162) (lf 14832787611) (lf 3162443) (lf 8929043885775664726162)))) (node (node (node (lf 1597579) (lf 4353710855362368126998) (lf 6376054815) (lf 3342709)) (node (lf 14161240211) (lf 4228243487) (lf 1941613) (lf 14362001438)) (node (lf 1876141) (lf 12175328511995280900106) (lf 139104664576181) (lf 126456320278586)) (node (lf 279249568330498086) (lf 7852433491) (lf 1056887) (lf 138555109113976))) (node (node (lf 13745036271623) (lf 66524279119897) (lf 893029) (lf 14362001424)) (node (lf 117657878806662) (lf 1745091) (lf 1974479) (lf 13825761358)) (node (lf 127005875364007) (lf 13758980237) (lf 7986798647) (lf 16241279043)) (node (lf 62125695639569) (lf 47834326425623) (lf 3227907) (lf 62125695639569))) (node (node (lf 13624500363) (lf 4501284810151336165402) (lf 128108608643239) (lf 14362001432)) (node (lf 17044376608779) (lf 98531217821732469624815622) (lf 16175145169) (lf 102266258800686)) (node (lf 15637881001) (lf 13893198023) (lf 136905574121688) (lf 126458199326806)) (node (lf 92487031301390908245950482) (lf 66526426882073) (lf 3326265) (lf 92487031301390908245950482))) (node (node (lf 113261375774854) (lf 68723570810909) (lf 136904835915945) (lf 14362001436)) (node (lf 319523) (lf 4899528713) (lf 134156727763122) (lf 113261912113206)) (node (lf 837765199746654370) (lf 63227757764691) (lf 68727329235005) (lf 16912449637)) (node (lf 4094074931) (lf 120960373571738) (lf 3178833) (lf 4094074931)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 1810641) (lf 3277185)) (node (lf 46731190542357) (lf 1515697) (lf 68726792478765) (lf 868382)) (node (lf 30239724216359) (lf 927853687049044106) (lf 9298276040563618513076) (lf 136351925076026)) (node (lf 97318524510375) (lf 14564368595) (lf 1007711) (lf 97318524510375))) (node (node (lf 13422895238) (lf 12416639157) (lf 1941733) (lf 16107044880)) (node (lf 31337759301641) (lf 1745101) (lf 1695919) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 70926621024345) (lf 16912449603)) (node (lf 16174686381) (lf 4353854988144777674774) (lf 3178789) (lf 16174686381))) (node (node (lf 11543879818) (lf 103916399583387) (lf 15504007367) (lf 868376)) (node (lf 32437673615371) (lf 127007083520135) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 58827026571307) (lf 44535523123217) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 102816485367955) (lf 136903762043093) (lf 3195205) (lf 102816485367955))) (node (node (lf 360314359609671692) (lf 12685107373) (lf 136904835670185) (lf 16107044892)) (node (lf 1368227) (lf 15638012103) (lf 68727597867123) (lf 126456051843126)) (node (lf 1417261) (lf 14430150867) (lf 4722929499901061201980) (lf 133056342933606)) (node (lf 12685058227) (lf 1810525) (lf 3277145) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 63229100089443) (lf 229392)) (node (lf 17044108140551) (lf 680003) (lf 139104396091597) (lf 16912449566)) (node (lf 56628540203047) (lf 7315497035) (lf 8121147507) (lf 14362894422)) (node (lf 11745452175) (lf 16443449557) (lf 778303) (lf 11745452175))) (node (node (lf 5033517067) (lf 136901614297257) (lf 57731273482279) (lf 229400)) (node (lf 48932092846089) (lf 47834058006599) (lf 70926083956785) (lf 16107462768)) (node (lf 3825606697) (lf 423382350740144198) (lf 4722911483303528562744) (lf 126457662455886)) (node (lf 32439284441139) (lf 119311441649815) (lf 3309861) (lf 32439284441139))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 66528037642343) (lf 16912449560)) (node (lf 51131384569877) (lf 8486466157489772093634) (lf 4501537042520553046098) (lf 11677810734)) (node (lf 58827026554891) (lf 12396716465226540220488) (lf 8255332459) (lf 868453)) (node (lf 133602945163411) (lf 16711885013) (lf 3342661) (lf 133602945163411))) (node (node (lf 3422724115) (lf 16980091061) (lf 9150666052578913616040) (lf 286750)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 68727329415221) (lf 136351656640566)) (node (lf 12684992683) (lf 14295916691) (lf 139104664527037) (lf 16241279082)) (node (lf 16443187381) (lf 1810645) (lf 3309923) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea3c8c3810785 0x1484221479385f6 0x1e5e02f81908f2b 0x14f23ccc11f0891) (w 0x8823cdc45f0a42 0x14842d0479d828a 0x87c08a84448f3f 0x1e8e08f818e8f43)) (q (w 0x1d3a3d2c1dd04b9 0x1d5a3d3c5210a46 0x1e9e3d387790a5a 0x1ea637285230dad) (w 0x1eae29185310dfd 0x1eac3ab85250de1 0x148429286f68f57 0x1bfc29787788f5b))) (q (q (w 0x4ac37d47ad8f5a 0x5740c847af8eea 0x1ece34186870f63 0x1ed607d81e10029) (w 0x73c2db86130b8d 0x7fc28e45c781fe 0xbcc17d83c68f6f 0x1eee22f85448f73)) (q (w 0x78a3dec5210b46 0x6042c347bf83ea 0x141c27747c182fe 0x1c7c35980148f87) (w 0x1f1e14286868f8b 0x1f2636587390029 0x1aae38286ab0029 0x170415585b50bbd)))) (q (q (q (w 0x10041b182ba8f97 0x102c20482ba8f9b 0x1f4618883f28f9f 0x89c10847d3880e) (w 0x1f5e1b082ba8fab 0x1f6634f840f0eb1 0x1f6e346840f0e75 0x1f76007801301b9)) (q (w 0x1f6c208840d0d1d 0x1ad635a80148fb7 0x1f7e15282a707d9 0x1f8621b84390b09) (w 0x1f8e3ac85230f1d 0x1bba3f2c1c90425 0x523f3c7470a4a 0x1c02353c6ed0d4e))) (q (q (w 0x4bc11247e98a62 0x1fb60a381128fd7 0x44a3f7c3ff0575 0x1dc436586e70362) (w 0x1fce2ac85768fe3 0x1fc63f881b30dcd 0x1ace3a686b30225 0x161a3fac5d50555)) (q (w 0x44a3fbc4370872 0x1c5a365c7710d96 0x1a723fcc7090a46 0x1ff634287fb8a4a) (w 0x16d607f85b50b81 0x154a2e0c31507e5 0x36c13047ff8a0e 0xa640be825c9003))))) (q (q (q (q (w 0x142c3f6480384ee 0x3dc2a985550872 0x201621c84ec8fdb 0x972403c27904bd) (w 0xf12404c25f0096 0x3ec112480b8706 0xa9c1e4480d81ee 0x6d414c480f8546)) (q (w 0x204e28384ec9023 0x1e2240ac5a30d3d 0x153a40bc6e7036a 0x11ac3a748198a0e) (w 0x169432c481b8ea6 0xd0c3a1481d8cbe 0x20861a186d4903f 0x208e341840f0dad))) (q (q (w 0x1d32172c2a305c9 0x1b5a412c693081e 0xa243674827876e 0xa1c34348298d06) (w 0x1a0a414c829051e 0xfb2415c6d50822 0x103c38f482d862a 0x15642d0482f8d16)) (q (w 0x1a7420887469063 0x1a7420787569067 0xedc1a1873a906b 0x1a8c3698014906f) (w 0x203c40680148d47 0x1c6c3578014901b 0x1a6c20f86968d5f 0x10cc21c84ea9073)))) (q (q (q (w 0x20f614781929077 0x1d5241fc0f7026d 0x19ca420c52d0a4e 0x210e387869501a2) (w 0x211613a81d304b9 0x211e21a84390aa1 0x842424c4f70a81 0x574127484b814a)) (q (w 0x434122484d84da 0xf3c2a0484f820e 0x214e0e4824c90a3 0x130242ac4910911) (w 0x2166248885788be 0x15ca42dc36d09bd 0xddc15d485d8922 0x21860de825c90bf))) (q (q (w 0x6940c8486382a6 0x219e0d584c690cb 0x2162434c4370955 0x9b412748598b22) (w 0x7d40fe825e90d7 0x21be0ae819490db 0x97c131817f02e1 0x21ce30985aa90e3)) (q (w 0x21d607f80010b6e 0x14fa43bc15702be 0x13dc34e487988ba 0x138c1d6820e90f7) (w 0x64a1d6c59f0b2e 0x9942ba487d834a 0x21ee43d869e90ff 0x16ae2d685ab0001)))))) (q (q (q (q (q (w 0x15e22d6c1bd0425 0x13d42ba48818922 0x221627b84e29107 0x1232443c22d0421) (w 0x3dc09a4889883e 0x222e1418298826b 0x41c084888d8372 0x1c5c0ae86e4911f)) (q (w 0x224e08f82109123 0x94244ac22d0a81 0x225e2cf85970392 0x15da44cc11f0329) (w 0x123c2ba489b84da 0x8360e4820c913b 0xfb244fc1ab0321 0xe7c28c48a18f9e))) (q (q (w 0x229608f81929147 0x8b4453c0a1041d 0x22ae0e4820e9153 0xfc2456c1b50d31) (w 0x57444b48af81b2 0x162c1008584912f 0x161410085189163 0xdb427248b38b16)) (q (w 0x22de1cd8388916b 0x12a245cc23b0531 0xe8c2c544d589aa 0xa9415383f49177) (w 0x17d630985f4917b 0x13d42a048bf8baa 0x179e30985e69183 0x1f32461c0a5041d)))) (q (q (q (w 0xd9420d47cd87fe 0x21c607c8870918b 0x9e42c448c784c6 0x232e0d284c69193) (w 0x1eea466c3cf0a89 0x122a467c59b0b22 0x54c13148d182a6 0x235627a853e91a7)) (q (w 0xf1416883d50575 0xb441e348d78792 0xe041fa48d987b2 0x237624884c691b7) (w 0xaea3cec79d107d 0xffc20d48df8802 0x117c29f48e187aa 0xf22472c22d11c7))) (q (q (w 0xaea473c0250052 0xa41a848e9873a 0xbd41e248eb8042 0x167c2cb886a91db) (w 0xf541ec82ba90d7 0x23c616d83c891df 0xf1c19482f30575 0x166c44348f38836)) (q (w 0xf8415d48878b3e 0x23de19583f091eb 0x153c2aa81ff0a35 0x21ae0ae886a91f3) (w 0x14fa47dc3ff11bd 0x5fc0d148fd89ee 0x240608f844491ff 0x153a481c3470785))))) (q (q (q (q (w 0x130c2b9845d09ea 0x130a482c5970b22 0x47c443490788be 0x154c0a7847a910f) (w 0x124426049098a9e 0x21ae43586da9217 0x8923ebc3630fad 0x190c00a490d8f3a)) (q (w 0xd2c1e146438c96 0x443985d48697 0xcc01785d58556 0x31406380970126) (w 0x243e25a842690e7 0x24460df81c710e9 0xaea080c1010029 0x10e447c491386d2))) (q (q (w 0x77411249158a9e 0x246622f84c8922f 0x18bc48dc1ab0325 0x247e0ee8262923b) (w 0x42411b8137043d 0x248613b8260826f 0x131a3e5c7cb01fd 0x24960d5892386b2)) (q (w 0x161248cc3591231 0x103436b4927873e 0x141c2c249298daa 0x109e21984269257) (w 0xf12496c2f505c1 0xe8c275492f8702 0x24ce1be83f11263 0x154a49ac4030b11)))) (q (q (q (w 0xf2249bc54f029e 0x17c31348ed91da 0x16541d949398d9a 0x23dc1fa493b8b2e) (w 0x24f612a80dc91ef 0x774279493f811a 0x250e28f85a09283 0x25160188231018d)) (q (w 0xf124a3c0d1049d 0x13418b494987b6 0x14624a5c3f107da 0x12aa4a6c1fb09d2) (w 0x13d429e44ab866e 0x156c2488486929f 0x23d61ef88f492a3 0x972489c3671225))) (q (q (w 0x1b724a9c1fb0402 0x774276479f8f3e 0x255e41485a092ab 0xeda4acc143107d) (w 0x177c155495b858a 0x25762ae85a08bbf 0x1b824afc28d0d99 0x117c3ca49618f36)) (q (w 0x229e14688a68f2b 0xf124b0c9610db9 0x16224b1c3c3004e 0x97436749658f9e) (w 0x19124b3c26504da 0xb8c1e14969879e 0x13d42b9496b92c6 0x25be29685a092db))))))) (q (q (q (q (q (q (w 0x24224b8c45d0981 0xf6c20d497387b6 0x884012883e92eb 0x28c1db4977843e) (w 0xa340ee86cc92f3 0xcb41f6497b9052 0xe6c484497d866e 0xcdc199841a92ff)) (q (w 0xaec47a897e9303 0x260e13c882892ff 0x8824c2c23b043d 0x176415549878116) (w 0x2626235854e8bb3 0x88a4c5c39b0a9d 0x1f3c495498d847a 0x1b4c36d85a50dce))) (q (q (w 0x26460a3847a931f 0x102c49549938aaa 0x17762ee82aa932b 0x13ac27981fb0a39) (w 0x14842d3853c932f 0x4f4234499988be 0x1b5a09ec4430892 0xf6c4b5499b92de)) (q (w 0x267e0308340933b 0xaaa4d0c0610685 0xfd245fc375117e 0xb1422149a381b6) (w 0x269e1e7853c934b 0x1a0a4bdc97b0d05 0x10242c2495f92be 0x26ae13282989353)))) (q (q (q (w 0x26b61f68305067d 0xf0a4d7c7cf0b09 0x258437242d985b2 0x884012821e9363) (w 0x263c2d386e49367 0x26d611e8552931f 0x7a2213c0fd084d 0x3dc09941e981f6)) (q (w 0x4e607b81388267 0x146a28cc4390a31 0x3f4214451b8872 0xb7e15182de8853) (w 0x79a170c2a305c1 0x3e40b741e781f6 0x5ce07c817282df 0xe220b8c0f902e1))) (q (q (w 0xa8c1714389854e 0x145e21c851685c7 0x78a0f2c0fb03c9 0x10e43db41e381f6) (w 0x147621c851c8f6f 0x12a20bac0f902e9 0xa9418b44a9886e 0x11e621a8478862f)) (q (w 0x11fa23dc43508f5 0x10dc253447f886a 0x11f621a847c894f 0x22da3dfc0fb0f7d) (w 0x10e445148b7854e 0x243e07e890e9147 0x2532496c2a31259 0x3c40b2494d8872))))) (q (q (q (q (w 0xb3e14d82ce82cb 0xc32187c29d061d 0x10b4233430d853a 0x11a6216846888cf) (w 0x140a282c4310a09 0x3cc0e845038862 0x73e07981ce83a3 0xdd224ec42f0939)) (q (w 0x3c40b14375853e 0xb3614d82cc82c7 0x108a165c29b0595 0x3d4210442381ea) (w 0x109607a84248843 0x171a26ac43709a9 0x14ac1d645c781e6 0x21362ae884c875b))) (q (q (w 0x1eca09bc105026d 0xa1410947b39052 0x235e40788d6936f 0x21da4dcc28d1151) (w 0xa34107487781e2 0x251e14489469377 0x16824dec4111341 0x20ac41049bf8a62)) (q (w 0x209e41188269043 0x241bc7db106d 0x16cc00045b18b62 0x62d780008b67) (w 0x3fa2d7c5b701fd 0x16ec07f45b78b72 0x16ee2de80fe8b73 0xaaa07fc5bf01fd)))) (q (q (q (w 0x176c15545bd8bae 0x16fe30b85a88557 0x16a22ebc6190b51 0x184c2fe45a98c36) (w 0x17a630a85e88bb7 0x16f22dbc6150b6d 0x184400045bd8c2a 0x16e630885b88003)) (q (w 0x16ea2ecc6110bb1 0x182c15545bb8c16 0x178e2fd85e28557 0x17e22f6c5fb0bd9) (w 0x17ec2d845f98bf6 0x17762fd85dc8b63 0x173a2e2c5d30b89 0x174c2d945cf8ba6))) (q (q (w 0x3de07b80148b67 0x52082c1050029 0x3e400a40fd81fa 0x3ee07d801481f3) (w 0x52081c1030029 0x1adc00a45d38d02 0x17f636180148bf7 0x52305c6bf0029)) (q (w 0x1b1c00a46118cc6 0x185635d80148c27 0x44a00ac6230029 0x340894007800e) (w 0x460088112801b 0x108a089c6ad0225 0xa8421044238542 0x109615084248843)))))) (q (q (q (q (q (w 0x1082211c42b0845 0x10ac21244218856 0x185e39086b4884b 0x10a230cc2a9084d) (w 0x10cc48744298866 0x188e1cd894c8c37 0x44a07ec2a901f9 0xccc26a41138e42)) (q (w 0x174e34585d289ab 0x17f22fdc7250bf5 0x1cb430545fd8e62 0x184633586108c17) (w 0x1852309c7350c25 0x18ac00a46158e52 0xa1e143884c802b 0x42315c5251371))) (q (q (w 0x25a44b046638a16 0x85c3df466b8b46 0x1ab61a4841a8d03 0x13ac1f6894b073e) (w 0x1b6c15d837d07fe 0x3ea35ac6d3084e 0x12e235bc00d000e 0x5c235dc36706c2)) (q (w 0x22c48646bf8096 0x5fc0b846c3800a 0x2c04788c68d8f 0x1aee35d841a8e43) (w 0x1b6c4cb893d0b15 0x25ba426c4f3011a 0x1b9c36b89290ab6 0xca4426850712ea)))) (q (q (q (w 0x25ec1898311065a 0x23dc27584f307da 0x1b7c36e86d3084e 0x1aea487c401056e) (w 0x9e449a46bb8802 0xecc0518682927b 0x208c4b0c52d129b 0x1b5c35d83cb0c8a)) (q (w 0x1b74487836d0702 0xc4c42646bb8d6a 0xf8c1c088f707da 0x1b841b3849f0836) (w 0x1b942d185a70dce 0x100415b86d3084e 0x1b82426c6bb0d6a 0x243e1998367131e))) (q (q (w 0x135c0db81b9000d 0xcb407d898f0dc2 0x23428585470626 0x23dc27584f307da) (w 0x25824b4c6db0da6 0x1b5c322896906da 0x243c20d89750796 0x1b7435d8591109a)) (q (w 0x1ad420086d3084e 0x97c18986c68d6b 0x191235dc3f304c6 0xe6449846c7919a) (w 0x13b41cd84f2909b 0x243e05389ba919b 0x252a498c4ad0dc1 0x1b6c15d83ff0676))))) (q (q (q (q (w 0x12cc36a49618da6 0x12a24b0c6b512c2 0x26a44b4c589030e 0xaec1be896092df) (w 0x25424b0c6d30db6 0x1ea42d049a9883a 0x267e1ac899e9373 0x270621185b30c01)) (q (w 0x3400880070d45 0x1b544cf89309387 0x113e227821e938b 0x26c32283cf0765) (w 0x36c3518131122e 0x257c2ce86e51052 0x1b5c1c3836d07e6 0x271e20083ed0702))) (q (q (w 0x36c10f81310d45 0x271c11e882903ba 0xca41f683f3070e 0xd024e4c40112be) (w 0xd644e389cb860a 0x12cc36a868300c2 0x1ad425686e10c4a 0x13b433180ae938f)) (q (w 0x87c22c81310256 0x8f44ba88030442 0x2724414897b138e 0x100435a86db12be) (w 0x271e13c858a8cc7 0x27262d0855b0dce 0x16824e6c2271355 0x1b7c4e486cf0ac6)))) (q (q (q (w 0x1ea44b086630802 0xca419983ed0702 0x27123d4c9610802 0xe041f683050622) (w 0x1ad4312868307c6 0x2716200841b056e 0x272605480ab0d45 0x1ea63d489c512c1)) (q (w 0x220a4e2c143043d 0x117414c855104ca 0x124426384c1034a 0x12b436a86e106b2) (w 0x14c4366823d0966 0x1b7c2ad86250b42 0x774438891e939f 0x273e4e786e690e3))) (q (q (w 0xe044e8c32907d9 0x324e9c40112ea 0xa4c2a880dd08de 0x16824eac27f04f2) (w 0x27524ebc0a31276 0x16241f683f3070e 0x2756283832d094a 0x274c36b89cf1256)) (q (w 0x1b6c20086630f52 0x24a2331c9610d6a 0xb741e447a98966 0xfb4188882a9253) (w 0x198c20087a90702 0x24c2331c6b512c2 0x258435a8337131e 0x169c49847a98cc6)))))))) (q (q (q (q (q (q (q (w 0x263c4ea86e6939f 0x273c37286db0b4a 0x198c4b087a90d6a 0x137a331c6b51262) (w 0xb241a146b5883e 0x217436f47a980ba 0x258620f89a49263 0x1b6c12082431385)) (q (w 0x1b4c36d87ee931f 0x273e24784c08fdf 0xf3c4eac0a30765 0x276e1cd858893b3) (w 0xa62232c4650f95 0xf3c4a649dd844e 0x1774301494d8c8a 0xfb41a783c293bf))) (q (q (w 0xfb24f0c377069f 0x12cc33549e38692 0x260c49a466b89ee 0x278c1cd866b0dce) (w 0x106c1b589e10dae 0x1b6c15d86630dc6 0x252a335c7ef0da6 0x13dc4cc49e18da6)) (q (w 0x279e25986dc93cb 0x1b9437189e113ca 0x24f437349e18dc2 0xe5c1cf882913c2) (w 0xaec331866b0796 0x1b943f786d30db6 0x27861bb896a8cd7 0xb144d6836d0761)))) (q (q (q (w 0x19144f086d7079e 0x231420d86d506a6 0x198c371851f0da6 0x121a4d6c4ad0dba) (w 0x12bc36a49e9883e 0x191434180a312b6 0x26b41e583d50dae 0xaec33584ad0dba)) (q (w 0x147c3f786d30db6 0x19ae33186e30dca 0x1b7c4d6c55f0b41 0x1a8a4f6c51f13d7) (w 0x1341e28963010e 0xddc4f7c3ed07e2 0x27ce1b5841a93e3 0x198c4f6c9ed0dc5))) (q (q (w 0x1b72335c66b0dca 0x147c41849f5895a 0x27c436b48318dc6 0x27e64f8882293ef) (w 0x208a4fdc4910ae9 0xaec33589f907aa 0x19ae3f786d30db6 0x126624d84990f95)) (q (w 0x252c24dc4cf1315 0x27e61ef841b06d6 0x12cc1a4897f07d9 0x1fbc20d89f9118a) (w 0x1b6c15d866b07be 0x25a42c2466b8da6 0x16124b4c5110fdf 0xc141f6497f8a22))))) (q (q (q (q (w 0x1b0a4fec36d13f3 0x80428c46c38122 0x28064cc86dc93ff 0xf22501c1bd04bd) (w 0x8c1e44a05857a 0x16144ff858a940f 0x270e36d89c293ff 0x249a304c5b50c11)) (q (w 0x13aa493c9ff073a 0x13b2504c50d06f2 0x28360ea8a0b8a1e 0x24a2507c32d062d) (w 0xc7424349298156 0xe044f7431d864e 0x27be2da8604864f 0x2662508c4f710b9))) (q (q (w 0x9f40b84a1389ea 0x9e41304a1584c6 0x1624274825e942f 0x286e100851c9433) (w 0x79a50ec2dd078d 0x98c1308a1f83ee 0x288e16a82ba9443 0x13b2512c2550b15)) (q (w 0xe22513c50f03b2 0x882514c3f3011e 0x27543224a2b811a 0xe241f649d58796) (w 0x1c860488720945b 0x156c36f4a2f8712 0x28ce37389b91463 0x106c1b483670cd5)))) (q (q (q (w 0x28de1b684e2946b 0x20c637288310dcd 0x109a51cc30507e5 0xe044cb83c305a6) (w 0x20c433182b307b2 0x20c636d86d31466 0x28ce19982b713fd 0x27fa4f6c9ed0dc9)) (q (w 0xc5c1f94a3b893e 0xe24005808f147b 0x157c36f4a3f9296 0x290e0ee821e9483) (w 0x26e2522c2270a89 0xc9c4dc4a4787b2 0x27b43318a4713da 0x291e1b6894c9373))) (q (q (w 0x1b9419d86d31296 0x16544f686630562 0xc9c36b4a499372 0x2752524c9ed1492) (w 0xac4369894b06da 0x1a0c33183d90dae 0xcec4dc85951492 0x20c6418840313da)) (q (w 0x16e62dc85c302c9 0xf1a4dcc5270b41 0x277c23349d585aa 0x27b611e829893bf) (w 0x89411181f503d1 0xf741eb82ba9493 0x28760558a1c87af 0x1e4a525c3a311f1)))))) (q (q (q (q (q (w 0x23e23c9c39d0662 0x23e2526c2b308e2 0x146c2a94a4f88da 0x28a651483ec94a3) (w 0x940a282190265 0x1542099c3c708b6 0x4f2529c5130472 0x155209ec5dd0c06)) (q (w 0x1622301c2d30266 0x79a52ac51304f6 0x295e12e8261011a 0x296615982fd11f1) (w 0x19ac15b897111f1 0x106c1a986db14b2 0x1b9c36f84911062 0x1b8a4b8ca350dc2))) (q (q (w 0x293c4dcc6dd1372 0x25c41ff84010cd6 0x270a4b8c6db1062 0x8f4140855508de) (w 0x149c29586dd0d9a 0x16142c585130b42 0x20c420d86e30666 0x1ad251ac9710806)) (q (w 0x13d409986dd0a4e 0xdb451f854f0aaa 0x252c15982fd05e6 0x1b7c2148a350cd6) (w 0x1b4c4b884030836 0x290441886e30676 0x14a44f549718dc6 0x20c44b883db0dae)))) (q (q (q (w 0x76c11249718dc6 0x28d6100851a93d7 0x11bc520c23f0aa9 0xacc15b866a949f) (w 0xca419589748cd7 0x11ec084851a94b7 0x191405286cc94bb 0x12942c54a5f847e)) (q (w 0x298e0ed86a294c3 0x882532c38709e5 0x61c2c44a67877a 0xe044be83d694d3) (w 0x25b64b6854e94d7 0x97a536c3310575 0x7642774a6f83ba 0x29ac4ca4a718a16))) (q (q (w 0x12842c3499587ae 0xbdc3c8899a94d7 0x198c1f0846d0dba 0xa62539c83112e2) (w 0x7744bb4a7584ee 0x1b9c5188a7294ef 0x29e611e86cc94e7 0x153c27a89310dcd)) (q (w 0x25c433183e114e6 0x24c63738a311062 0x123c518c29709ad 0x13d436f855b0ae6) (w 0x244c238854f0aaa 0x1b6c36989310dc2 0x25c433183e10cd6 0x29e2498c6e71062))))) (q (q (q (q (w 0x1b7c2ad85a10a62 0x106c36b82fd0aaa 0x1b9c49883f7064e 0x20c44b8866307c2) (w 0x24c600180ac864f 0xbf4539c4030835 0x198c1f085070a9e 0xc9e193883112e2)) (q (w 0x1542418c14b08f5 0xc44514497189ea 0x29ee20f844294f3 0x29f615985111211) (w 0x29fe239846b107d 0x279a540c5110575 0x2a0e19386d50a4e 0x29e24b4c9690575))) (q (q (w 0xbf42a74a85856e 0x1f3c4bf82ba950f 0x157c54185a092ff 0x97a541c6e30dbe) (w 0x13dc3f94a898402 0x17862de85e08fe7 0x2a2e140827f1385 0x9724e7c353139d)) (q (w 0x6942614a8d84f2 0x154414c845d151f 0x177430685029523 0x183619588e88a07) (w 0x15cc0f983930a05 0x7dc0f141f38af2 0x140e27a84ee8727 0x162a549c1e104c5)))) (q (q (q (w 0xadc51d4a95865a 0x2a5e211848c9477 0x26c627a85071361 0x93254cc2b70951) (w 0x32c12a86cf0ac6 0x61c0de84a90fa6 0x16142c484ed04ca 0x26c436f83270daa)) (q (w 0xf0a213c427095e 0x22524d8c2d1070a 0x100453c4a9b89ee 0x2a7e1b683b8953b) (w 0x1b7c2ad84b31371 0x26e637383270daa 0x12cc1f0879f0dc9 0xc9c36a86df0ab6))) (q (q (w 0x1e7e4dc86630dce 0x2a861c082d10785 0x26e4331879f1336 0x12cc36f86dd0ab6) (w 0x1e7e19386d50dce 0x109a4cdc1bd043d 0x106c1e58a830966 0x19ac3eb879f0806)) (q (w 0x1b6c36983270daa 0x109e2898552864f 0x2a023cfc5130b11 0x2a2c2c58589093e) (w 0x1b6c369847108e6 0x2a062bf82989373 0x263c4e185130aa1 0x1542541c1b70372))))))) (q (q (q (q (q (q (w 0x2a0c250898f1502 0x198c2838a869503 0x2a0c54084d6950f 0xe5c4a549b99372) (w 0x1ad2540c49f0576 0xb144fa4a8386da 0x191434180a3104e 0x1b8437283db0dae)) (q (w 0xf2c2c785a50b46 0x18944cf86e0904f 0x28a418289b90d06 0xf841ed83df0cc6) (w 0x1b5441386e70806 0x2a0449349b9864e 0x100c36d86d30cc6 0x252c52386d69503))) (q (q (w 0x1b8454082b107b2 0x1b4c4dc86e50b4e 0x209c37384030b1e 0x28a24dcc3270daa) (w 0x23d41ed83df0652 0x2a042d386e0948f 0xbec3318a470dca 0x209c37384031372)) (q (w 0xc9c36d86d30daa 0x26e625786e0904f 0x198c53c4a478b4a 0x23d41ed83df0806) (w 0x1b4c52386e707c2 0x29e641383270db6 0x26e2540c36111e9 0x209c53c86e50b4e)))) (q (q (q (w 0x259c2bd4827864e 0x26ec2478181037a 0xa5c36684d70142 0x13d4113823d131e) (w 0x1a0c322854f0aaa 0x168c37086e508e2 0x1b9c15d86650b4a 0xfdc20183ff0802)) (q (w 0x163436d86d30836 0x259e41383270b1e 0x27d436a82c51041 0x1a0c03089f10dae) (w 0x1b8448983ff0c4a 0x1b6c36986e70b4a 0xd4c36a8827064e 0x90c2aa498f92ce))) (q (q (w 0x27d623784b89373 0xdac4c0858b1516 0x4ca53cc40305fa 0x10a451f84b9057a) (w 0xa4c2c583331042 0x29e42a785550a22 0x259c1a986d3150e 0x189436a868300c2)) (q (w 0x2086413898f0806 0x7f44e18a5f0771 0x252c2ab82c506da 0x1b5c25084d30dba) (w 0x27c44bf8989126a 0x244c1b383690a22 0x1b4c4c784031042 0x209c193858f0db6))))) (q (q (q (q (w 0xfb2269c9670daa 0x163c4a6836d1396 0x100c341806106a6 0x189436a85a30dce) (w 0xc9c26986e512ce 0x1b84201891313ee 0x1b942d185a70dce 0x1b6c369896709a6)) (q (w 0x1b9a269c827064e 0x208620d8403148e 0x1b842d289690dcd 0x1f5c1b1836507fe) (w 0x1b6c369882106c2 0x1b8420188c49043 0x1b942d185a70dce 0xc9c41384d31042))) (q (q (w 0x134e0c28586864f 0x146a410c97b0dc5 0x25362a88827873e 0x6ea4b3c2010aa1) (w 0x22c07b497f8286 0x5b41304989804a 0x272e0a98190931f 0x1a9a440c55b1101)) (q (w 0x27c637a8011001a 0x27c24fbc4090b15 0xe5c27549f1800e 0x251c3334a47873e) (w 0x29e60fb858894bf 0xfb21cec39d11bd 0x97246fc3f3011e 0x1bd44f84a8783b2)))) (q (q (q (w 0x2a2e0f0825e93e3 0x2a8e0c181850b15 0x1bb435387b514c9 0x76428584ec954b) (w 0x984046825c954f 0x2aae13688809553 0xfc2556c15d0911 0x4540c94aaf8f9e)) (q (w 0x292e525854e9563 0x297647c8a5d1211 0x1222559c87b09bd 0x7ec0f34ab5891e) (w 0xf0c4c483c6956f 0x11140c684889573 0x165c2cd85910986 0x2af610d82629577))) (q (q (w 0x29b255fc08901f5 0x29b61fa83f30732 0x13cc27581fb03c5 0x2b0e17a82e29583) (w 0xe0c562c3c9078a 0x2b261c084f2958f 0xe0427581fb09e5 0x2b2c0f184f29597)) (q (w 0x5b45104acd8702 0x23c41cb83c6959f 0x167c1084ad185b6 0xb4c15d4ad38b36) (w 0x5140f4822095ab 0x2b5e524883f0212 0x486090811910e9 0x130a56cc1ab0c51)))))) (q (q (q (q (q (w 0x1db256dc55508ba 0x17841654add908e 0x296452e42cb8536 0xa8421588748bc3) (w 0x10ae0db8a748543 0x2b7e17f82f7078d 0x28d2570c2930aa5 0x5741254ae38b02)) (q (w 0xf140118ac295cb 0x845244ac38792 0x146c2a84ae795ae 0x285650a825e95d3) (w 0x268c1c4839907e5 0x2bb608a818e95d7 0x122a577c3f707e5 0xf3c4cc4af1860a))) (q (q (w 0x2bd60c284a895e7 0x2aba57bc0950191 0x22f4159840513b6 0x6fc134824a880b) (w 0x16c0c94269850a 0x16f42f8835e850b 0x2abe20f848893b7 0x1ad257cc26f10ed)) (q (w 0xb9257dc5970b36 0x14c43a42e585ea 0x107c270487580a2 0x2bfe2cb859b15fb) (w 0x1882580c3591379 0x18b2581c06300ca 0x2c16581868d00be 0x1f6a583c82b064d)))) (q (q (q (w 0xb141a14b0987b6 0x2c3620083f29617 0x1a12587c3590991 0xeca588c28f0516) (w 0xa62589c0a70a62 0x90c0034b1584aa 0x1a34068866c962f 0x34433b4b198e0e)) (q (w 0x130258dc7130d32 0xe042754b1d8b4a 0x1dd41628344963f 0xa3c4104b218e86) (w 0x3400385fc9043 0x6c40034b238ed2 0x6c45914b258366 0x6c435b4b278366))) (q (q (w 0x1c3554b298366 0x1a12355c70d001a 0x12dc4a547c78f8e 0xa3414486e89657) (w 0x1aae00886aa965b 0x1f1a597cb1112bd 0x342e947c7965a 0x2372596c693000e)) (q (w 0x445964b3186b2 0xe8c28c4b2d8d26 0x1112599c58b0b0e 0x21ec29f4b359072) (w 0x16742c981dd0d36 0x164c29f4b378d3a 0x13b434d4b398b3a 0x2cdc59c84f510f6))))) (q (q (q (q (w 0x238a59dc69d08be 0x2cc259ec59d0b26 0x23343db4b3f8b26 0x7f412e4b4189da) (w 0x2d1613e8a569687 0x60445dc8bb0a31 0x12c42544b478f82 0x16242c38171066e)) (q (w 0x12c40b84b498f82 0xe8c2c581810952 0x16125a5cb49056e 0x188c1f38a6994d2) (w 0x2d3e27b8b3c969b 0x68a5a1c1f51685 0x145a5a8c149028a 0x186c27645179176))) (q (q (w 0x2d4e56f847c9177 0xc5a5aac31910e5 0x242a5abc3f511ee 0x4b41124b5986b2) (w 0x2c5e1208b1696b7 0x97a1bdc37b0575 0x325aec86d03ce 0x15025afc23b046e)) (q (w 0x15025b0c59d0b26 0x12b430c4b638796 0x1bc414586d696cb 0x2da6283858696cf) (w 0xd0a5b5c41f0ded 0x1e25b6c59f06ae 0xcdc2544b6f8066 0x7fc5b8c5890b0e)))) (q (q (q (w 0x2dd60458b5696e7 0x2dde353828d0ba5 0x2de6596828d13e1 0x2dee37d828d0d31) (w 0x12442cc85930ae9 0x2dfe248869696fb 0x2e061e289630159 0x162a5c1c45f0889)) (q (w 0xbfc4c84b858f9e 0x264a5c3c5510aa6 0x2e1c28d839f0566 0x2e26271869a9327) (w 0x1a525c5c2790531 0x13406e4b8d895a 0x135c256847c971f 0x144c13d85869723))) (q (q (w 0x2e561218b8a9727 0x13825cbc9130835 0x127c4e34b999072 0x2e7658281909737) (w 0x2cba5cfc2430aa1 0x2e860e981f51022 0x110a5d1c0870449 0x16944854ba58a4e)) (q (w 0x53c17f847e974f 0xfdc2bb447f8a9a 0x2eae0d584c29753 0x2eb601980310f95) (w 0xc406481410985 0x37c2b886990b4a 0xd74019807a81bf 0x190406f85b50bbe))))))))) (q (q (q (q (q (q (q (q (w 0xfe4070827104de 0x1a44344867f07f6 0x27ea03dc3cb0d32 0x8f453a40df8b4a) (w 0x2ebe11e821e81c3 0x2ec625784b308f5 0x2ece38b83cf0c91 0x2ed637f83cf0c8d)) (q (w 0x184a5dbc2470f8d 0x15525dcc643079e 0x2440f44bbb847a 0x2efe0fd84e9177b) (w 0x106c5cb82fd1321 0xbf4258847a9783 0xacc15b836a9787 0x2f1e0fd821e978b))) (q (q (w 0x2f261e28bbf0441 0x1a5a406c80d0f89 0x1a6434f868d16b2 0x7a42588507096e) (w 0x2f2e110808d03f6 0x21c057800301b9 0x26d45dd845d1796 0x1a3c1e7869d047a)) (q (w 0xaea5e5c6410796 0xf9c20083c305ee 0x68a470c41b11c2 0x12d45e181250366) (w 0x174c025804511c2 0x2eec5e480ab0152 0x1a4c345823d136a 0x1a3448c86989787)))) (q (q (q (w 0x68c25b84b1034a 0x12d434a869d0c42 0x117c48586969793 0xfb41c08b349217) (w 0x117c485869f0806 0x12c4346869906b2 0x1a545e48115096e 0x12c0268045096a)) (q (w 0xf1259ac69d0c42 0x2cd406e80a9011e 0xf2c3108bcb1786 0xa242ce8593048e) (w 0x2a42e94b35976e 0x29225e1c3c512c6 0xe0c2e9812d0156 0x1a7a5e1cbc30702))) (q (q (w 0xbcc485841b0806 0x1a34171869906b2 0x4bc34a84b70962 0x20e45c186989217) (w 0x45409786950962 0x6c40d14bcb8702 0xcb4254804f0092 0x12c420188b307e6)) (q (w 0x16742cc88391566 0xdb4144869b0d26 0x2f3625a86949567 0xe041bb8bcb1566) (w 0xa245e1869d0b3a 0xc4c1f74ab3848e 0x1245e44bcb8802 0xf0c48583f5009e))))) (q (q (q (q (w 0x18845e180031566 0xf2c34e83cf0d1e 0x2cd45db8593048e 0x2672485c2890c82) (w 0x106c1f78347096a 0x2f2c17b82bb07fe 0xa62559cbbb0786 0x4bc5e08ae30336)) (q (w 0xe041bb8bbf043e 0x1a4c3458bc31566 0x2ace5dd89b5047a 0x2f06045812d015d) (w 0x2f0e5df8221043e 0xb145e4c4b70d19 0x4540978695088e 0xc5a5e5c2890b3a))) (q (q (w 0x23dc0018bcf896e 0x87c04480af07ea 0x1a3c5e18bcb0446 0x8f414482471566) (w 0x2ace5dd845d136a 0x2f0e1e182f712d5 0x2edc1e58ab31215 0x23fc141490b966a)) (q (w 0x44c59448ff852a 0x23fc14c81b30362 0x86c0fd81e90a0e 0x6c4140829891ff) (w 0x141c0f480111567 0x2240f44b3583f6 0x106a5e5c223043e 0x242c4144bd186a6)))) (q (q (q (w 0x6dc596490b848e 0xd945824bd38372 0x90c1208b2c97ab 0x2f662d188e297af) (w 0x15525edc28d0d2d 0x2afa5eec3c305ee 0x2f7e12f826102da 0x277a5f0c3f707e1)) (q (w 0x277e216829b057e 0x9325f1c0d1050d 0xe725f2c26d01a2 0xaa42144be787b2) (w 0x186e154861a8853 0x262226ac18509a9 0xe8c5714989854e 0x12ae21b84aa95c7))) (q (q (w 0x18324c8c4351321 0x169446e460d854a 0x1ade00886b691bb 0x1fca134c55d04d1) (w 0x169444047f38b46 0x2c4e2078b129103 0x29325adc0ab16b5 0x3d41504a4d856a)) (q (w 0xa862b18aac81eb 0x252a556c3dd17b9 0x20ec4cb4bdd8fbe 0x28462af8a10932f) (w 0x29b253ec2b914f9 0xae42024a6d917a 0x2e1e4238b86880b 0x250a4efc2c513bd)))))) (q (q (q (q (q (w 0x10444cf4be98b46 0x276620789d8933f 0x48224cc42f0931 0x103c4bc412181de) (w 0x2db61608b6c92f3 0x28fa5f5c40d12b5 0x203c4794a3f8fbe 0x275e20789d691e7)) (q (w 0x1ba56dc5a515b5 0x2ca036c06d0006 0x1ada037c0b1000a 0x169c50840b18226) (w 0x1ade0058ace8167 0x2fa2508c1f71741 0x148c4ec4acf8ab2 0x2fa62968bea9743))) (q (q (w 0x14725f5c1810951 0x29d25f6c27904ea 0x1c343554bef909e 0x233428e84ec8d57) (w 0x281e00f8a0697e3 0x3725f9c12d1491 0x1c3a5fac003000a 0x17725fbc7090a5a)) (q (w 0x213c14c4bf986e2 0x2ff625b86ee97f7 0x2ffe11b827f0531 0x26d2600c2370531) (w 0x12c44144c0391ea 0x8dc4e14c05848e 0x1441f4c078476 0xb143bd4c0983d2)))) (q (q (q (w 0x7c1114c0b8e92 0x303e0978b86981b 0x2e1a608c08f09e5 0x27ec34f4c138256) (w 0x164c27a8507182b 0x2ba60bc2890b32 0x306e2758c19877a 0x1a5c0f48c17136a)) (q (w 0x303404481f70d32 0x186c0d08223043e 0x2edc11e8289048e 0x686123882904ca) (w 0x5cc0f480031835 0x68c04481f702fe 0x27b44da8c0f043e 0x23fc10f4c17847a))) (q (q (w 0x2a4299823d15ba 0x2acc564899291ff 0x23fc092821b165a 0xa2425a853315ba) (w 0x20a430d8c170402 0x91c602823d0342 0x1a3a0d0cbb713da 0x167404d81a112b6)) (q (w 0x12d434a890b0b3e 0x91c41484b70d1a 0x2cd460a41a18512 0x884607812509ea) (w 0x1a6434b81a10446 0x27b456e82651052 0x91c2cc8593047a 0x2edc2998c050512))))) (q (q (q (q (w 0x23fe60782228343 0x256e2cf859d12b5 0xa24346890b0d1e 0x236c0f44b358136) (w 0x305610f829903ee 0x13c5af8bb7048e 0x2ac2e9804b02d2 0x2edc0d18b350152)) (q (w 0x12d434a8693096e 0x164c52241698512 0x1a744858b358b3a 0x12460a81a10512) (w 0x91c05485d3008a 0x68434e845f176e 0x12d434a8c050d32 0x2d7e0b4801f0512))) (q (q (w 0x2ba60ac3590c41 0x5a45af8089003e 0x29145db8223043e 0x117c485859d0b26) (w 0x301434c81a10d3a 0x5a614484b50d2a 0x2d7e3bd845f0f1d 0x1a7a60bc27f1659)) (q (w 0x2cb45598c1b96fe 0x494110829903ee 0x1a7422f890b166a 0x5a409786950342) (w 0x2edc1448c050d32 0x1a7422f85930982 0x5a409786950342 0x2edc6028699182a)))) (q (q (q (w 0x27ca485c2890d1a 0x27ce15982b70732 0x130460d8ab3182d 0x164c48582190532) (w 0x68434e845f024a 0x2edc0b4812f0d2a 0x1a346028699182a 0x20a20b4c4b70512)) (q (w 0x5a60b481a1848e 0x119a02ec05d00f1 0x11ac2a8446793de 0x27be58786d49217) (w 0xa2431083591791 0x7ec1104b358342 0x154434e4bc98aa2 0x682602c45d08be))) (q (q (w 0x66c10f4c17896a 0x1a5460281fb1837 0x6c45968237182e 0x2edc0b481a10366) (w 0x6942c984c90512 0x138259ac169166a 0x117c3c54bb790f6 0x443094c178eee)) (q (w 0x30763b68007001a 0x307e3aa84f70eb1 0x5a40d08b351159 0xe6c1e241698512) (w 0xa26092821e8343 0x982456c31714d9 0x85412e4a6d808a 0x30860db80e0966b))))))) (q (q (q (q (q (q (w 0x2eec2a8839f1469 0x6e45ca847313da 0x211c50881dd0162 0x20a45978c21047a) (w 0x1c8460c4c238962 0xe7c28d8b651282 0x8f45c58bbb0aa2 0x270a60cc9ed04ea)) (q (w 0x97a612cbd3051e 0x12b441f4c27810e 0x9453f8c190372 0x8f46118221043e) (w 0x30662588b2f1052 0x97a611c28f0ba5 0x43442286bf8d7e 0x308c3514c2984ea))) (q (q (w 0x28446148b2e9847 0x271a508c4b11052 0x6e445c4c2b8806 0x6dc0dc8c249173) (w 0x88a612ca110962 0xa3c5964c2d9392 0x12c45978c07185f 0x7745a04c319422)) (q (w 0x30d620c84d69867 0x1862617cc2f1385 0x290c61bcbf10256 0x266c2704c3983ba) (w 0x20e44cdc59d0b32 0x2cbc34d869510f6 0x30944148b8b1832 0x266c3714c3b8962)))) (q (q (q (w 0x1b8c36e84f7083e 0xa3c37286df0dce 0x2e2c60c8b2f1876 0x12b42588c251052) (w 0x16642c9889c9337 0x135c3358912913b 0x1b9c37184f7113a 0x30ee2c986d30dca)) (q (w 0xf3c07f822f0a81 0xddc5b6868f0bba 0x2f54320862117ba 0xfe43ef83671226) (w 0x15dc24b849507ee 0x16742cc85930aea 0x19fc344813b0216 0x306434e86970d22))) (q (q (w 0x227426b828f0d1a 0x198434d869510f6 0x12bc61d828f0d3e 0x2cbc4cd81470256) (w 0x9944148b8b1832 0x42c2588c250532 0x1a5414786dc892b 0x1a7c14786e6913b)) (q (w 0x2cbc61c84949337 0x20a45c58a111832 0x29d461784b1184a 0x309450884b11052) (w 0x128428b8a6a892b 0x1a6c41c8bb68a2f 0x60412e81bd03ba 0x135a508c59d0b32))))) (q (q (q (q (w 0x2cdc02c845d06ce 0x248412e818901b6 0x3094256889d1422 0x89c149823b1862) (w 0x20a45978c19092a 0xd9c4564a6b8962 0x96422e84d706d2 0x216c4a548ad966e)) (q (w 0x16742cc841706ce 0x2cdc43c84d6966f 0x97c06c8c230012 0x21ec535816b115a) (w 0x2844619869b1072 0x43c113859d0b26 0x227460c86190d3a 0x8ec61884af095a))) (q (q (w 0x2cbc61284950526 0x21e614784b11052 0x1284456c4030b15 0x8ec618829310f2) (w 0x21e62588b2f092a 0x266c61988fd0dc5 0x117417f841b0806 0x244c30c84d71722)) (q (w 0x16742c9866b095a 0x43c1138829184a 0x2cbc24a823b1862 0x12c443c86e50da6) (w 0x2bf444e48fd9832 0x6f441084f7095a 0x128412e86df1336 0x1a0c37288fd0302)))) (q (q (q (w 0xa4c11d8c3110f2 0x20a45978c19092a 0x12562ce85990962 0x16742c98b631301) (w 0x14fc1e8846490f3 0xf462ce85930a82 0x15d41fc83fb04de 0x166436f84910ae6)) (q (w 0x1a844cd84950dc2 0x5dc2c986d10db2 0x11963328b2f180e 0x54c20e88550dbd) (w 0x1b8c410825d1682 0x4a453182208ccb 0x1b52350cc2d1392 0x130c1ac845f13ce))) (q (q (w 0x164c36f849111ba 0x116c17c80368da3 0x10a459c845d02a2 0x227217cc12b1486) (w 0x1a8400182f917b2 0xa6453a82751386 0xf3c36b86d1034a 0x20a42ce862516c2)) (q (w 0x2cbc4cd84950dc2 0x27ba17cc64508ca 0x1174158847b0966 0x77428d85511806) (w 0x1b4c36d86e11006 0x41c08685930cd6 0x6943128465847a 0x52c5218ae88d43)))))) (q (q (q (q (q (w 0x6ec368c1090286 0x8f42c9866b0d42 0x9541c488f68d43 0x51c1ed821f03b6) (w 0x146c2a88c03136a 0x164c33586d30db6 0x1fb236cc275047a 0x1b64521866307c2)) (q (w 0x27b407082751386 0x2272350c23d0d42 0x454095841d1706 0x16740ee8a4317e2) (w 0x21563728b2f1052 0x1b7a47ec3cf12b5 0x266c370826516fa 0x1b9417c82270532))) (q (q (w 0x12544148b2f0d42 0x256e1ac88dc85f3 0x12cc36f89c98daa 0x69431284950dc2) (w 0x130c24886de93cf 0x227422f81a50b26 0x1b9417c89e70dc2 0x12544148b2f0d42)) (q (w 0x50c52142f99336 0x124426146a194ee 0x1b4423281ba913b 0x69431284f70dca) (w 0x11962c9866b052e 0x97412f804b1311 0x208452184ef0442 0xa5c14a84650dc6)))) (q (q (q (w 0x304c42a446589ea 0x1b8459788291486 0x1b6427b86e48da3 0x9d44e186d10dc6) (w 0x119427a829914ea 0x2cbc4cd868305f2 0x1992232c4951052 0x8f414986e509ee)) (q (w 0x266c34182f908ca 0x16644148b2f0dc2 0x186c61942f9892a 0x13dc3b84465847a) (w 0x2c8a332c76d0ed2 0x4430987c909ee 0x1b463328007001a 0xdb45618b0b0ead))) (q (q (w 0x6f420f835909ca 0x9743bc87810e8e 0x12d425b805b003e 0x16742cc812d0346) (w 0x59c13b81b10b3e 0x208602c81888db3 0x59c4904855894e 0x27be59a81a293cf)) (q (w 0x1b6431d4a11808a 0x125427b86d98f0e 0x2d643a24a63847a 0x1e1460b86390efe) (w 0x12d425b806b14c6 0x59c4f784950b26 0x8ec36881b104ee 0x279c5088237047a))))) (q (q (q (q (w 0x1b440d8827702ce 0x8dc11e823b08ca 0x6bc5874a6385f2 0x2db418c85dd01fe) (w 0x12d45af877b10aa 0x13e427d84b70e92 0x1b2439b878d0c7a 0x16c53187890f1e)) (q (w 0x59c4f38a1113de 0x1b440bb81b104ee 0x8dc24a85930862 0xbe4232823b047a) (w 0xcd45b1841a89f7 0x16742c988790312 0x6c424a86d90802 0x14fa19ac27702ce))) (q (q (w 0xcd43c2878b182e 0x164c03584b510aa 0x8f411384950b3a 0x28444f784fb08ca) (w 0xbe40d8816713ce 0xcd617c84b704ee 0x182a232c8e30eb9 0x4430985fb167a)) (q (w 0x3f236cc007001a 0x10cc003800d0022 0x1d94232876c90f3 0x13ec19a84b50db2) (w 0x89c11b823d0476 0xbe424a859d0b26 0xcd60e980b085f3 0x34232c01101ed)))) (q (q (q (w 0x67442284fb8226 0x279e0d88a748db3 0x1d12531c39b0a35 0x1392535c63906b2) (w 0x2cde3c68ae9883e 0x2d663c484f70f09 0x21145b0c1970531 0x2f6c37c4b6384ea)) (q (w 0x16742cc8afc9707 0x19841468666976f 0x2bc25ecc27117ab 0x166413083f302a6) (w 0xb141dc4bdb8f8e 0x12dc052868d180f 0xe0425a868f0d2a 0x1904597859f0b3a))) (q (q (w 0x6f45c4836d0d0a 0xdb42b7859d0b32 0x304e0e580f49713 0x1a7260cc199165d) (w 0x2dec1138b1707a2 0xfec1378bd9092a 0x1a24349856f07f2 0x2f5432086910cfe)) (q (w 0x19fc60c82988cff 0x2cbc5c4825d02ce 0x2f6c06d80d916ee 0x9941fb85711706) (w 0x166446846898f8e 0x1f5c18b46918ae2 0x7e420d83a70652 0x694594807b03f6)))))))) (q (q (q (q (q (q (q (w 0x62203dc69307ee 0x2cac33f832d065e 0x1a4412e807b0532 0x188434483ed060a) (w 0x2ddc3ef8495165e 0x2e0c5ed80db01b2 0x1f1c13283f70ae2 0x62458b407b97aa)) (q (w 0xadc196832f0f6e 0x7e61f5831709d6 0xe0437880a3180d 0x79c0fc83ed06da) (w 0x186c5a186f70dde 0x167414c84b5096e 0x1bd406c80db0b3e 0x1bda0fcc25d051a))) (q (q (w 0x138420f832f896a 0x7e459481d90dfa 0x16742cc825d037a 0x3643ef8b830aca) (w 0x7e614686f50c8e 0xc4433fc8f50835 0x2c5c1e886fe8d13 0x59c0cc8299044e)) (q (w 0x1bcc32386f503f2 0x1ec14686eb0d4a 0x2f6c06d80d916ee 0x99424a8b7b165e) (w 0xfec1fb826f17b2 0x2e0c2b8856f07f2 0x1bfa03dcbd50f8e 0x1a6a0fcc6fd09ee)))) (q (q (q (w 0x7e60fc828d10f6 0x7e21e8c4b7165d 0x6cc14c41f98aca 0x1a322b8c2430adf) (w 0x1bc2348c6ef051a 0x59c42a4b89976a 0x297242ac29717ae 0x21745c14bd98746)) (q (w 0x12545bd85990b26 0x189a5edc4f500f6 0x2dec60a8359051a 0x164c2b94c07892a) (w 0x2e0a60cc07b0b32 0x254c2a94c238922 0x2dec2c98a90984b 0x232c14c4a91892a))) (q (q (w 0x2dec61188cb8b26 0x30b66038265092a 0xc1c15f81f310e5 0x28c1a083430616) (w 0x189c32386f100c2 0x164c14686eb0d4a 0x2a7a0f9c59f0b32 0x186c34a84eb058a)) (q (w 0x1a1434780a5096a 0x79c26c81f30c82 0x10c427a825d1552 0x9045bc8c1902ce) (w 0x167c2ce8c2d044e 0x2dec611807b17aa 0x2e0c2b88533092a 0x1f1c6038b2f04ca))))) (q (q (q (q (w 0x59c470892080f7 0x11ec5bc82ad05fa 0x153c25a8241086a 0x1ec1ed8bdb0aa6) (w 0x15c424a87c70d22 0x295a03dcb2f04ca 0x2cbc3e38b7902ce 0x2cbc25b807a83e7)) (q (w 0x1a5414686f680f7 0x1a3c05288fc8863 0x238632086850d3a 0x12545bd859310ad) (w 0x1a7247ec28d0dfe 0x12d421888fd10ae 0x301c24a8b7b0b26 0x308c59784b70d22))) (q (q (w 0x1ee03d849516f6 0x2dea42bc4b70d21 0xd0247ec4951846 0x1bf254fc59f180e) (w 0x2e0c41c841f051a 0x2e0c03d888097b7 0x21d260cc49516f6 0x3a40738093012a)) (q (w 0x13a46028ba69847 0x24425a8a210862 0x98413183f10526 0x12545bd87c7165e) (w 0xf443488c071706 0x1302510cc1907ee 0x23f424a8b7b0b26 0x30161e88691180e)))) (q (q (q (w 0x1a3c05289df076d 0x117c231869d12ea 0x2dec2cf859d180a 0x1a141e88691092a) (w 0x19041fc83fb07ee 0xf2c5e68bd51832 0x30641fb8b2f0836 0x1554149885493bf)) (q (w 0x215634982bb05fa 0x215415888831211 0x164c25a843111c2 0x1ec59785650b32) (w 0x1f7c349869111fa 0x106451080db07ee 0x1f1c60c89df178a 0x258a42ac49507a2))) (q (q (w 0x8b459c48838702 0x2dec0fc869d08be 0x17840fcc685092a 0x2cbc2b284b50862) (w 0x21544418693092a 0x2ddc4ef8419178a 0x125451080d901b6 0x17863e3864107a2)) (q (w 0x215606780cd0b65 0x10f418581630911 0x131c2608a9f035a 0x2c440b485990b26) (w 0x1714603849516f6 0x2e0c47e82c10bbe 0x1a4431380610de6 0x10c41fc83fb07a2)))))) (q (q (q (q (q (w 0xa343758bd5096a 0x167c1a18b2f0bc2 0x1a443138061180e 0x22042f0828d07a2) (w 0x2e0c03d849516f6 0xfdc57883f282c7 0x54c47e85991832 0x1222160c1631706)) (q (w 0x2c5c5c443d197b6 0x664218829917d2 0x2ddc25b8691096a 0x2cbc0b3816d01b2) (w 0x58c16082570dea 0x1f1c32380a30752 0x2b241e843fb8d0a 0x2e0c0a988fd0b32))) (q (q (w 0x12d430c843104b2 0x58c16083fb0de2 0x177a160cb2f0f8e 0xd4c46543d1879a) (w 0xfcc1948bce87f7 0x2dec5eb83fb04ae 0x59c0b688fd092a 0xb041468b2f02c6)) (q (w 0x2c7a1fdc41b0f8e 0x2cf40fc85c589ea 0x1a3c25a84310c32 0xfec34e83cf045a) (w 0x2cbc24a8b7b0796 0x2a420fcc2c1051a 0x2cbc0b388fd17ae 0xfcc12b82c1051a)))) (q (q (q (w 0x10c21fdc1630f8e 0x8b42a284b508be 0x13d40fc83fb0d3a 0x22042ba830507ee) (w 0x16742cc85930916 0x23f403d849516f6 0x2cbc0b18b8302a6 0xa3432082c1051a)) (q (w 0x36c131407b8582 0x7e624a869882c7 0x77452180250441 0x4a419a82208583) (w 0x8e410f43fb804a 0x17863498b2d066a 0x80c61383a10131 0x5a43438b2d04ea))) (q (q (w 0x1a461ed80ae8743 0x3840be825b010e 0x1a1c11083a104ee 0x15440a389b502d2) (w 0x96e24a8b870262 0x96c19a8a8f01c1 0x1a1c2c98693028e 0x117424a869902d2)) (q (w 0x227434b425b8aa2 0x69422e85930743 0x161c34f84950d32 0x52c2f08183030a) (w 0x8f414c81690d0e 0x17860b4868704ee 0x12442cc88390911 0x4345b946eb8d2e))))) (q (q (q (q (w 0x232e0c08c2a913b 0x162247ec1690d0e 0x23a24efc62307ce 0xf141e4880f05ea) (w 0x2cb413b893491d3 0x28860b48687046e 0x2f142598bb70d29 0x14642be88a30836)) (q (w 0x2ccc0de8a2109ea 0x23f43d2825d0d36 0x9dc11e84950d2e 0x5a43438237165a) (w 0x12544c084a691fb 0xa5c02181889443 0x9dc5108a1d0ba6 0x1a3c1e581690d0e))) (q (q (w 0x2cec34a8541079e 0x89c2ce85930852 0x1a7424a86990c82 0x1a6c43d8aa91242) (w 0x5a434382770f4a 0x16642444043847a 0x288624a86990922 0x12cc3468c1511b9)) (q (w 0x30cc41c8a8f8d2a 0x18840d58a21083a 0x54c0b386830d2e 0x2cb447e869f0086) (w 0x125411e82370d32 0x10e11d81690d0e 0x10c59788e110ad 0x59c5eb8bcd0d07)))) (q (q (q (w 0x5a43438043165e 0x16241f384ea90af 0x238612285070c36 0x90c25a86830861) (w 0x97455481e711c2 0x2cbc42b8b4304c2 0x10c03d869f0526 0x281a218c1690d0e)) (q (w 0x1145bb86838702 0x97455481a303ce 0xa5c5978b4304c2 0x10545c048578526) (w 0x12a419688da91c3 0x10c45ae88e1138e 0x12c4149807b0d3e 0x5a43438043165e))) (q (q (w 0x2ccc54c851891c3 0x78447048fd96e2 0x213c5b882590c46 0x12c4149807b0d3e) (w 0x5a43438043165e 0x281e30d8ac891c3 0x10c442b88e1165e 0x215e02181690d0e)) (q (w 0x2dc442b81ff11f9 0xa4c59784b1109e 0x215e021807b0d3e 0x7cc283861b163d) (w 0x215c12188e18482 0x1ec34f8293165e 0x2cba42bc4310086 0x1ec34f829311c2))))))) (q (q (q (q (q (q (w 0x215c0a284310086 0x213c5b982448863 0x1a7c42b81450862 0x2cbc03d84b10526) (w 0x25f425440438086 0x1a7c0cc8b8a8863 0x5a4343804300f6 0x254c5b84857965e)) (q (w 0x2de413c84b110ae 0x1a7c5c581b31566 0x10c0b4868700f6 0x3c2e94857965e) (w 0x16645cc48e18012 0x28863d2869b0b3a 0x13d412e81bd10ae 0x5a434384030b12))) (q (q (w 0x846064a918d2a 0xbf417d85548043 0x2a7e47a85549533 0x10c34982bb08da) (w 0x9c1df82e095e3 0x293c095822308b6 0x129419a842908de 0x2a442598af10562)) (q (w 0x100c2c4858b0a22 0x1e9412e8aa911c2 0x1a1c42b80430d26 0x5a4343827902d2) (w 0x2f240ee88269523 0x15441ed80af0442 0x10c0b4868715e3 0x146a588ca9110ae)))) (q (q (q (w 0x87a59cc1dd03a6 0x209c59c810d07f6 0x2c441608551073e 0x10c0b486870d26) (w 0x2e1a588ca9110ae 0xfc259dc131092a 0x9541ef8389082a 0x1784596814b0532)) (q (w 0x74c11180ab0582 0x10c2a38b3b043e 0x2c440b4868710ae 0x10c34882228bc3) (w 0x96a59dc5e110ae 0x10c53f869916fe 0x151c548869f10ae 0x96e5888b3b0bc2))) (q (q (w 0x151c02184b1181d 0x2cec42b8b1104b6 0x2b8c1cd83f084b7 0x87c4f6851b04aa) (w 0x4240a3814b1486 0x2a4402181690d0e 0x96c42b8bbb136a 0x2c4606d85d28bc3)) (q (w 0x2ec43468b3f0d2d 0x69459c86210566 0x21145968a751006 0x26d45dd86990bc2) (w 0x5a4343825b092a 0x2a4434f88570086 0x264c0958b2c84b7 0x1a4c24a827704ea))))) (q (q (q (q (w 0x215c02181690d0e 0x2a4604382628bc3 0x96c0ed8b3b8442 0x215c02181690d0e) (w 0x76c0218b3a84b7 0x2cee0b4868710ae 0x2c4259ec1db04b9 0x215c10f8221004a)) (q (w 0x1a1c1318b3b0086 0x285c3434b7382d2 0x1a1c5b9825502d2 0x2edc34b4b7782d2) (w 0x21ec0de84b50d2a 0x2dcc0ee869b16ee 0x96c0b4868710ae 0x2de60d58b0e96ef))) (q (q (w 0x21ec34c89fb0d2d 0x2ddc4c184950d3e 0x164c5b981dd0d36 0x215c0b486870b32) (w 0x1a625bbc26504b6 0x13dc132849516fa 0x2df627b8b7c9707 0x2e2647e81851665)) (q (w 0x1a1c42b8b771441 0x28865b981bd02d2 0x269a5b9c1ab0c41 0x1a3c22d864108ba) (w 0x4c411180ab004e 0x1a74021859d0b26 0x215c510869504b6 0x10a459d82611622)))) (q (q (q (w 0x1a1c42b8b770f4a 0x2e245c549a782d2 0x21ec12e81d30086 0x96c3d2869b134e) (w 0x5a4343885716ee 0x174a0fcc1f90976 0x87c1108025010e 0x5a4343804b04b2)) (q (w 0x96e0fc88570086 0x1a6c2f08b830d39 0x2bc43f645e18d3e 0x9434b85e11872) (w 0x2cb40a389830442 0x97c0bf819d04ea 0x7e412d81690d0e 0x17860218857043e))) (q (q (w 0x17844c1c00b02e1 0x87c12f819d02fe 0x215c02181690d0e 0x25fa12dc25b03f2) (w 0x67424a829902fa 0x1bac54745e184a6 0x69434c81530d3e 0x94c0218299092a)) (q (w 0x96c0ee869703f2 0x23f40b4868710ae 0x125442b81d303ba 0x94c021829902fa) (w 0x7e40b4868704b6 0x5c400186908dd7 0x6ec0a586eb0aaa 0x125414c817d1652)))))) (q (q (q (q (q (w 0x76c470825303a6 0x7e412d85e10446 0x215c34981690d0e 0x2a411040438086) (w 0x96e097821e83f3 0x884111812b0669 0x1bae12982988bc3 0x2eea470c8dd0d2d)) (q (w 0x269e239897f929a 0x88a510c9e50d31 0x1a32547c1290156 0x209c2aa4af1858a) (w 0x90c2378b118aa2 0x169427b85749677 0x10542ab4b778922 0x212a5c1cae30aaf))) (q (q (w 0x90443c484b845a 0x5c25ccc551173e 0x97a5cfc181096a 0x2a244aa4bcd84f6) (w 0x2f3e02788da9513 0x12445d54bd58096 0x193c20786409757 0x1934208864097af)) (q (w 0x34008864297b7 0x190e32980070ca6 0x4400680070c29 0x59c5544c058ec2) (w 0x4400380f8980f 0x8ec43c8bf0981b 0x1c3574c19847a 0x30b639e8011001a)))) (q (q (q (w 0x30be39f811f0ddd 0x2402618c169049d 0xc9a480c41f0a5e 0x5a43d84c3b9052) (w 0x30fe0e48afc987b 0x162c620c4150aa9 0x310e14c84d1099a 0x12c44e18ae51809)) (q (w 0x31160e4856102d2 0x31124b8c45d12e1 0x2c8c13c86ab04ca 0x4443c80b11026) (w 0x9fc140853315ba 0x87c4f84c459886 0x4400380f7188a 0x14cc56e800d0162))) (q (q (w 0x310c13f82810226 0x311e02f883c988b 0x122a624c5070aa1 0x93a625c56302ba) (w 0x15844294c4d8ac6 0x15542bf8c3490a7 0x31140dc84730aa2 0x104c2c24c359886)) (q (w 0x144448944138a9e 0x104e26b84130872 0x10d42a48471135d 0xa0414881130826) (w 0xa4661a82430482 0x135a209c5490b0d 0x104c2c58297082e 0x2e5a148cc350522))))) (q (w 0x23d42a785110afa 0x12840898437093e 0x30d412082430522 0x11c414989648827) (w 0x128408984130a92 0x90c1208291086e 0x291986a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(16,101167351849095),(33,516126),(46,2951834862553510510599),(54,13825851535),(55,14362787991),(61,12214837311),(88,1026919683100868776),(89,4612231017211802509404),(111,4612235521361185693756),(112,1121499123834814637),(122,29922832695026112912244742),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(137,107214464712872),(144,2089335797133173826439968242941962),(153,574474002033400409435051335854),(154,1035927981531660455),(155,8486326532155951661190),(156,1035927981531652230),(158,163355144506873211455386449088440653365314),(177,102816283967627),(178,10994736874783114616842),(180,516155),(183,102266259734699),(184,95669055742090),(185,102266125508746),(186,102266259726474),(208,1103500670391722134),(231,11289920813158069854226),(232,11289920815357093109778),(241,837769598330101906),(242,1089973376620331187),(243,1089971177462849682),(244,1089973376486105234),(249,8929070908473007734847),(252,968375087236792467),(262,35667554709024130099240998),(301,1040432681274720431),(308,562982392705753130),(322,644048834796052518),(323,4612167936026263920666),(324,828762948696924329),(328,16980582641),(336,486447590205251631),(341,14794739153262386675778),(352,1094477526137757831),(357,247614002861602096447494873094),(358,12027736546106405347334),(359,12027736550504451858438),(364,1040450275608510671),(367,1035945575865450695),(368,963883583378350214),(369,1035941177416278150),(370,1035947225669755014),(380,9298001287997039304750),(390,1486230763086635018),(391,1486246156249423882),(395,113263389532298),(398,549497984988717133),(403,95663820357678),(407,100067303014454),(410,8412557571359201657000),(421,972895731106586831),(423,990910679707435215),(442,1522279351851835410),(445,68916704768357243050016915),(452,1089988771796639890),(457,851282596369686674),(462,1026942225639604418),(464,4722929494952453210142),(470,35063091947850996377903154),(488,1010189298486272970121208676377),(491,9187505488733838868674),(509,68915671629080378624761991),(514,139102516641946),(528,194620672491619),(529,194621209362531),(530,194621209395299),(531,1139547609419415733),(532,1982691),(533,132503702012077),(536,131957301854380),(551,8597223194669492920498),(562,564559297457987292910505246854),(563,2434149150677748454006948261855266),(564,13282196226605859799080),(572,1117024664621465768),(573,1080992019110232232),(574,1117020816129196200),(575,131957033476281),(586,1974335),(588,2535581007851665260734022372622370),(589,9187564034979104710865),(590,13429788193594314162220),(595,138554573168844),(596,131957301805228),(597,138554371711148),(617,1139544858761240749),(618,15906513073),(637,8412526040113757872262),(641,133604757094517),(642,13724936103172250435636),(651,76473708765689468830515373),(652,1117027414004367540),(653,1135041812513849524),(654,1135043461982617780),(683,1121530463204909240),(695,103366442475689),(696,136901815558313),(724,1837539574789636208),(725,14351864145614343323654),(726,6604465837232600956950),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,14499591230488700059682),(732,2150183021712667094620374800023562),(733,14794739135668052885538),(734,14499591248083033849922),(735,1801510777770672240),(736,120960171851915),(738,133605831139445),(739,282280554095039643588122443794),(743,3350841),(745,80273610948638),(746,2028448957264014187361744988487686),(747,1819525176280154224),(748,14647165200672710262850),(749,3187043),(750,14942313105852063088706),(751,15052993570294320398402),(752,69823878640316744065187990),(753,3318087),(755,3187019),(756,3219787),(758,3318091),(762,3187027),(764,3318109),(765,1035908187906162790),(766,1089951383434608754),(769,616564265785070719723181252782),(772,13466573562360965169186),(773,1080944184179867760),(774,1026942225639629000),(776,80273610948636),(777,1116972981198831736),(778,80273610948714),(779,125903880405126),(780,1884387),(781,1859759),(785,136355885244595),(789,544965794837291033),(801,98967590600728),(817,133604085973038),(818,1135043461781430389),(821,117109666349102),(831,9187505490382636548290),(832,837771247530205330),(833,133605092352135),(836,75264044977214558804992194),(840,1121515614361501830),(848,73450729886136926427553966),(849,783706608773414958),(851,819735405792378934),(853,837768498281513018),(854,120960776265931),(855,927821796849270862),(857,963869287847886934),(858,36876591452328371157786706),(859,8929066404873044705419),(861,8117490733172097663130),(863,6936818042713322913963),(865,1035943925054292115),(867,430841823762183551572670611502),(869,1135006073687965820),(872,76171477310752275358351477),(876,564557181948496944749679534214),(885,842274297401966763),(912,116011027513491),(968,133605160050886),(969,1026942225639678146),(970,544997684231815238),(971,2287612463763440263185),(972,4353895526037841174575),(973,4722911482203815600216),(974,69519986937908557633470598),(975,1139547609687883957),(976,55617340012309531570528354),(977,3800308532600855978026),(978,1094478076094898346),(979,136354878636151),(980,3800452661534907310087),(981,136353804632183),(982,136354878374007),(983,8855198355534348337206),(984,3947882487389555646478),(985,6862972480582209224718),(986,8965991420966902775942),(987,1135043461982617785),(988,118211527385238),(989,38690090871220856651710520),(990,4612231016111619637304),(991,837771247731761298),(992,139104596893867),(993,1139547611231568050),(994,963850593868234838),(995,12483739711),(996,1134987379708313724),(997,2028448957264014187371642338213922),(998,1026942225102790850),(999,1139536064882999490),(1000,120960172269722),(1001,139102114128026),(1002,6825826766117115576342),(1003,1026937277300465858),(1004,138552827412575),(1005,14362984543),(1006,13087752347),(1007,1802435),(1008,16980418780),(1009,1135043459901522039),(1010,35667554709024130031992854),(1011,1117005969500332110),(1012,1135007169977966679),(1013,1040432131183337622),(1014,9187573042176412975271),(1015,1139544862251253964),(1016,1135006074023149614),(1017,563016481593065532),(1018,14315123807345938333762),(1019,16980418748),(1020,1117010367815278650),(1021,136347428249630),(1022,136351656632350),(1023,1139547611231617208),(1024,103366643761291),(1025,102816686686381),(1026,133606032556210),(1027,139100771729562),(1028,103366643826827),(1029,118761685434515),(1030,6752183951195412414550),(1031,14430003350),(1032,132503769120943),(1033,1139547611231699122),(1034,138547123134494),(1035,1135004421198839854),(1036,1139547611231748312),(1037,9187528005075795230806),(1038,138554572283928),(1039,72543149739890959498919950),(1040,71334150475618693384847498),(1041,117659421892654),(1042,15369683039),(1043,1135041812513890484),(1044,12483674175),(1045,113261375381550),(1046,120960373612683),(1047,14362894431),(1048,1080992019110232241),(1049,136353267253343),(1050,136353804124255),(1051,529900600847680873207148232718),(1052,133047819984926),(1053,16309330130),(1054,216198623187427342),(1055,1035923583082487942),(1056,133055269232743),(1057,126456320278555),(1058,102816619602090),(1059,16711983288),(1060,38690238458686994794610744),(1061,36574359866791184122036249),(1062,133605831188693),(1063,136351858475181),(1064,38690090871222504845148185),(1065,4243030393119402549274),(1066,123615100178952994481725446),(1067,12214329374),(1068,37783396483988588099002448),(1069,7785075503138941591650),(1070,38690238463189494776291420),(1071,8412683687543608770754),(1072,103366643761203),(1073,103366642786347),(1074,797171222059499534),(1075,4722875449006535073809),(1076,138554371571884),(1077,567029130878025358091177140250),(1078,102816753819802),(1079,3947882487389488463886),(1080,8965959893570152513674),(1081,136127569817955574348880391086603411529738),(1082,16616688715103144019930474951534026758),(1083,2170465435547780508135207559380998),(1084,124806650757288),(1085,1135043453391888414),(1086,797171222059466766),(1087,6973445789342178902124),(1088,563012083009683516),(1089,133605160050823),(1090,37783433413511580656222258),(1091,36573806500493921026777110),(1092,4501523526773063106602),(1093,9297996783847455719596),(1094,76171218804135863852040361),(1095,1135039609732268201),(1096,9150422825756194070571),(1097,35667111987164711735386134),(1098,38690090871222504912248857),(1099,34760565345026766501437466),(1100,3800308532600788828174),(1101,38690238463189493366611997),(1102,1139542659738050741),(1103,4169243409676597600270),(1104,9335079437474352136386),(1105,1117027414004408500),(1106,3800308532600855977998),(1107,4353683833214512390169),(1108,36574359754197344811474969),(1109,35667554709024130099240982),(1110,16980476092),(1111,120960373448851),(1112,139104060407989),(1113,76473708765686722736128212),(1114,7785075503138874343474),(1115,1103514963975757970),(1116,132503769112745),(1117,1099011912761753775),(1118,1597594),(1119,282280555201983913344918634514),(1120,9039481123398356762680),(1121,35666521691354353029759001),(1122,132505916866767),(1123,842270998531358858),(1124,139104597278907),(1125,139100771688619),(1126,133605831123122),(1127,4464621029226829250616),(1128,770182613738283082),(1129,102816283836459),(1130,9039481123398356893752),(1131,8412683686994054316182),(1132,118211393167510),(1133,133605092835482),(1134,563012083009585200),(1135,14765605011),(1136,563012081197383710),(1137,38690090871222506590363704),(1138,316949224417054773988259455001),(1139,118211594215559),(1140,8412710711340798935190),(1141,936862535503896711),(1142,118211594494102),(1143,1026940026482163906),(1144,968389382498336903),(1145,68916889258322026401718422),(1146,1121521666105114818),(1147,14094540954),(1148,76171514204269013838266580),(1149,125359158264002),(1150,76473708765688919074701484),(1151,75264635363083714307678358),(1152,4243233079294842822703),(1153,7969961829225159319755),(1154,616559426170573551440482762800),(1155,4722911480554212614192),(1156,75264635363109006095352008),(1157,1121530463808970936),(1158,8486326530506415587462),(1159,4353823445353052389407),(1160,16616688732438838669006218255830958086),(1161,1085492868750647490),(1162,9298280542513307254996),(1163,1094477526070509718),(1164,38690090848697359345778705),(1165,4169243409676329164814),(1166,64681700700886975174197262),(1167,1094477526070542490),(1168,102815948423322),(1169,4722875449006467973137),(1170,4722875449006467964945),(1171,9335169527061367455961),(1172,1040449725516931207),(1173,1139547611231781084),(1174,977398780709625990),(1175,133605160050838),(1176,100065692762251),(1177,133605831123098),(1178,16980541628),(1179,136905573990569),(1180,819750793317179407),(1181,553991138517336086),(1182,16980541627),(1183,103915862581386),(1184,1094498968359362743),(1185,4722915988552356184126),(1186,4464508405146586365969),(1187,4501275802401184669725),(1188,136903627784342),(1189,990907380568522946),(1190,76171514204269013099806900),(1191,9039481123398356893784),(1192,563012083009732682),(1193,134702725243050),(1194,1099011914909311159),(1195,6862972492132048093278),(1196,1035925232752582790),(1197,4612194984014454849553),(1198,4722929497700561305659),(1199,100067235586094),(1200,35667554911710855496917071),(1201,118761685926023),(1202,9335151504963860447420),(1203,1121523863249158325),(1204,626472924366137526820678467778),(1205,69521204589670402503540930),(1206,616564265231226994714391445596),(1207,9335151511562272547020),(1208,136901546647657),(1209,75264635363109006095343816),(1210,136903963369680),(1211,8486331036855090659496),(1212,4353827965996116467737),(1213,1094473127419174958),(1214,15906521293),(1215,76171514204269010885206196),(1216,15906570445),(1217,95669055742099),(1218,100617260703910),(1219,950360688727310483),(1220,116009685147786),(1221,1121523865061335251),(1222,136901479940246),(1223,846779546028163211),(1224,1080992019110232231),(1225,5111783787408652626005323712725159),(1226,76473745663674070997852354),(1227,9298276039463033012434),(1228,544999334170386520),(1229,138550143057983),(1230,75264118741673954950840514),(1231,508950193568473105),(1232,3468348217262992515089),(1233,115462278439051),(1234,4353900032388126924879),(1235,623997044361412269568255492265),(1236,1022385842474016842),(1237,12349472829),(1238,4722897970854774947902),(1240,8966090515553747280019),(1241,101167352135815),(1242,136905573990583),(1243,4353697344013394558998),(1244,136904768684201),(1245,4353683833214512390166),(1246,360331405596811281),(1247,4722915973707069898807),(1248,282281160218219458583758716934),(1249,810743601982406702),(1250,828762948696940713),(1251,139104060407995),(1252,510083889070924893639913357329),(1253,770149624362426382),(1254,11811659833),(1255,1067468019242770536),(1256,120960373629133),(1257,136905506873549),(1258,972895730502123655),(1259,316948316615754797159429693465),(1260,4464643538428000198681),(1261,277328795044833386145847509058),(1262,12617908281),(1263,9335169510015715664027),(1264,69521204589672051770982594),(1265,120960373629135),(1266,4612231017211802476632),(1267,102816686661805),(1268,4501523527323087593546),(1269,842273746773524627),(1270,136901815623856),(1271,465521978879489530049099808910),(1272,819754099772031030),(1273,1080982672120635598),(1274,9187559540724856111273),(1275,139104060350652),(1276,14765670475),(1277,38690238463189494776291388),(1278,14764630091),(1279,9335169527061367455956),(1280,69519654639778162639831086),(1281,103366643630131),(1282,118211594076231),(1283,133605092638895),(1284,1139544311555875029),(1285,1139544311555596466),(1286,1139544311555612853),(1287,130305953980554),(1288,3813556050980778230162225634697355),(1289,1103448436743397464),(1290,9334894772295564476554),(1291,139100771664026),(1292,76473524199153047258488986),(1293,1135043461982617789),(1294,1040450275608289415),(1295,1089975025887764626),(1296,72540161407894961613635614),(1297,68916704772860842610278535),(1298,9335115471767922434203),(1299,1139544311555645621),(1300,1089992070465749194),(1301,828762947153215635),(1302,8929215041255417397394),(1303,8929188018558074314926),(1304,1085497268139327673),(1305,9335169527060293624013),(1306,1135041812513849533),(1307,7785075503138941591602),(1308,14765211723),(1309,9335169527061703000269),(1310,990905181410640010),(1311,8929215041255417430220),(1312,1121523865061089449),(1313,1094477526137757862),(1314,6825871834553210699864),(1315,133605831155925),(1316,8929061901822569136274),(1317,76171514204269013838307544),(1318,9298280542513911234761),(1319,1121523315305275561),(1320,76171514204260216671240372),(1321,1139547610493149365),(1322,1139547609687875765),(1323,8929070911221921120426),(1324,76171514204266814009647305),(1325,136903627743435),(1326,5111783787408652626005325860470984),(1327,55010626068268029439197215),(1328,1139531665762648237),(1329,1135041812513841332),(1330,133605830836371),(1331,8006855317920656318642),(1332,139104597278893),(1333,1089984367172657233),(1334,846779545692528779),(1335,1094478076094898330),(1336,1121529911972421813),(1337,16980312272),(1338,102816686669997),(1339,73450729886136926427529384),(1340,1139544860908757171),(1341,4353949574183454040134),(1342,9335174029561080512725),(1343,9187564044322335940742),(1344,9187505488733436240066),(1345,63775338521714209518870631),(1346,1089992070465708237),(1347,1094478076094881962),(1348,73450582312183786861117594),(1349,1094478076094660755),(1350,139100771729578),(1351,968375087236718727),(1352,842270998262898835),(1353,1094477525197996179),(1354,1139531665762771132),(1355,106994436554917855330123818),(1356,136903225057464),(1357,316950433453563861357451206681),(1358,1089988771796607181),(1359,9187523509178924023992),(1360,1094493471136932041),(1361,139102986313901),(1362,73450582312183234219262006),(1363,1121529913046163637),(1364,103366643761299),(1365,38690238422652148917952541),(1366,1121514518809747640),(1367,4501523527323087593514),(1368,752135225852944398),(1369,139100570378413),(1370,1067420189077553194),(1371,1103514961828012178),(1372,7969961822627082592394),(1373,279807093823697199881435996207),(1374,6899906535768877908119),(1375,873796744135131270),(1376,8966135548799832473746),(1377,8486470663288824971407),(1378,8486470663288824971398),(1379,8486470661086043594886),(1380,133605831139506),(1381,133605831139509),(1382,8966135551548611543186),(1383,563016481593081918),(1384,968391031765778567),(1385,427872754617073686),(1386,69823878766432928203858114),(1387,599232499111764944048062873734),(1388,837731656990597167),(1389,75263602093181567148851248),(1390,15369437304),(1391,128107534688406),(1392,136905573990589),(1393,134706416558269),(1394,36876185380734129878220847),(1395,599232499111764944048062873743),(1396,36876591447820373215297586),(1397,73147908202978552159813771),(1398,752135225852944426),(1399,13557252189),(1400,927798153926205470),(1401,4464634545523806363673),(1402,131957301805233),(1403,3246879187691018330120),(1404,170158963913317241869693041469126936248326),(1405,4280162597888548659282),(1406,36876591452328371157786674),(1407,4280162597888548659250),(1408,508950193300037649),(1409,5301985295),(1410,13824811023),(1411,113261375111214),(1412,136903761969247),(1413,3800452665383265624078),(1414,13758972058),(1415,4722875446807444717585),(1416,9298280542513306992820),(1417,396364601467789343),(1418,842274297401966747),(1419,1121521663957368967),(1420,113262180548635),(1421,131953878499355),(1422,563012083076890704),(1423,134156727894231),(1424,594280739692173386338611576846),(1425,8929034874177625145458),(1426,1026919682966675591),(1427,8929034876926873976946),(1428,68915929865480813361356946),(1429,990907380434223279),(1430,98967590600734),(1431,12215238719),(1432,38690238422652148045447185),(1433,9335169527061367193780),(1434,6936818046562217574567),(1435,5111766420580437015978834861375538),(1436,9298262511619103187123),(1437,9298280542513239851177),(1438,846779546565165203),(1439,37783101309046415134425105),(1440,9298276039463032791218),(1441,102816753819818),(1442,76473487157030168680571050),(1443,76473708765660331235451051),(1444,1139544858761191562),(1445,1139527816330961034),(1446,9335169510015111635099),(1447,37783396492999085888364600),(1448,833262149740863630),(1449,9150634525731381903510),(1450,279048158010132321621127127005903496290314),(1451,115462546604170),(1452,9298249016208954138736),(1453,968374537145409671),(1454,73146948904731627220058258),(1455,9298276032309361516649),(1456,846777896760860839),(1457,6899911046516270555303),(1458,1974499),(1459,963870387493060671),(1460,1139547611231781052),(1461,8486321992267675230262),(1462,3800385103691132313614),(1463,2951807840956283232270),(1464,1139544862250991788),(1465,62125695688734),(1466,927826195768303754),(1467,37783433413509931254767676),(1468,4722875446807444709393),(1469,131953610063935),(1470,37783396492999086156800060),(1471,68727060930590),(1472,972895731106365586),(1473,9187568547375361794232),(1474,9335115476166841483452),(1475,9187577558973266985127),(1476,76473708765688919074701489),(1477,139100771778736),(1478,16174071838),(1479,111612913737874),(1480,74962293209714411527602344),(1481,1139547610761617589),(1482,1139547607473193129),(1483,8892357585203820658882),(1484,1121530463204958380),(1485,1139543211641512123),(1486,927775611320393770),(1487,130307631440010),(1488,544983389170819097),(1489,824256599485014163),(1490,517971138665267270),(1491,563012083009781840),(1492,8154037410059590205500),(1493,38690238422652149723160593),(1494,16617053857904990317674203731435069449),(1495,136901480038566),(1496,128106997809320),(1497,1116994968142667834),(1498,1116992769119412278),(1499,4280162597888548397106),(1500,9150242661980829327447),(1501,136904768684215),(1502,1089987120784113843),(1503,134704335896755),(1504,7896156823686122627223),(1505,70428415467721786926940354),(1506,131955691233486),(1507,1103483076057931942),(1508,9187523484988258820246),(1509,8929061902373466046630),(1510,1139513522210095258),(1511,1094492918427893899),(1512,14765719633),(1513,132503232192542),(1514,133605092581515),(1515,14362075160),(1516,41875732793879927379801613684080050376),(1517,13825204248),(1518,120960373604556),(1519,58639839069350577686372486),(1520,14094123101),(1521,4612167936026263937053),(1522,37783433147766762685849629),(1523,1026942225639727298),(1524,463919145969901590),(1525,131957301805227),(1526,1117027411990913211),(1527,1116995524140335277),(1528,9298276039463032750258),(1529,73146875099735434166681735),(1530,12483518599),(1531,1035945574522609722),(1532,1002761658176755697778466242579),(1533,1116996073896149165),(1534,100067302817846),(1535,139100503318704),(1536,103366375415984),(1537,9187577552374452469943),(1538,98967590600810),(1539,846779546028318867),(1540,599232499111751435999570624679),(1541,9298194954321929101383),(1542,68915929865476964667949194),(1543,75264635363083714307678375),(1544,1094498966211616915),(1545,2332722233172369314840953806209030),(1546,62127843434526),(1547,9150675058121249792105),(1548,76171292586608009307111596),(1549,828762948696940719),(1550,1116991675178483832),(1551,9298249001915302977622),(1552,1121528810917257389),(1553,136128234229114510654125435729395507666950),(1554,9187451429043555442858),(1555,846779546229465235),(1556,842273747780386990),(1557,16980476091),(1558,927840490828922958),(1559,8486430115490425069607),(1560,549472143847800858),(1561,76171477315281164759933111),(1563,623996742166589643080634540199),(1564,623996742166607659678502912169),(1565,102266259095598),(1566,481917598943272974),(1567,302093037177474016524588507191),(1568,136904768725176),(1571,216198623187427345),(1572,1139547611231748280),(1573,486447588594638895),(1574,3947882487940049616922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577220,get4 s2577220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c297811f0419 0x104e13c8586841b 0x1d120bac1751041 0x157c388457d80c6) (w 0x14bc3bb48218ac2 0x29c050864e935f 0x47c2978446986b 0x724295820e9887)) (q (w 0x1ba40ae86f8988b 0x1a1c0518708989f 0x28c3784c518c92 0x1952629cc350c8e) (w 0x64262ac11f0142 0x3400a4c5782d2 0x4400385fa98b3 0x2c8a62dc75d001a))) (q (q (w 0x8343194b238022 0x83662b805f0c72 0x83610687a30d29 0x17c62ec11f1079) (w 0x317e314870f0d0e 0x57431a805f0d2d 0x318e02f87b098c3 0x1de262bc05f18ad)) (q (w 0x315a632c6ff023e 0x23a41f84c5782ba 0x1e42633c38111ee 0x1e42634c2f705fe) (w 0x2f0a635c2f305f6 0x113404480fb062a 0x2134441879109de 0x31a415d860d0746)))) (q (q (q (w 0x23dc45e8c6711b6 0xd12306c38107e2 0x29c1084c6d8822 0x9360b4824c98df) (w 0x31c603282c518d9 0x26e2639c3fb0445 0x19441e4c7588de 0x31e6147804298ef)) (q (w 0x31ee29585310ea9 0x31f621c84350a9d 0x1ec437c811f0ee5 0xabc4cb4c7f8326) (w 0x1e92640c2a9054e 0xf12641c27702d6 0x186c0b84c858112 0x1bc46298c44990f))) (q (q (w 0x17c3474c8982d2 0x138e50184e29917 0x13aa501c09b0181 0x17941674c8d8122) (w 0x47c256874e859f 0x35e06b85aa8bcb 0x16824aec16912b9 0x3443374c8f82d2)) (q (w 0x324e25887529923 0x257264ac4b70fb5 0x1bc425a874f0a5e 0x25742d28c9292bb) (w 0x2a724aecc950e12 0x4540d14a9d856e 0x325e259873a992b 0x326628582410aa5))))) (q (q (q (q (w 0x93264dc26d1101 0x5a45f24c9d84da 0x24d264fc55d17cb 0x1f5c20d4ca18a1e) (w 0xe3e1c785049947 0x214a282c5071175 0x158c3a8485382d2 0x329628385889177)) (q (w 0x329e4ae84030eb1 0x1d52654c22d0c9d 0x7fc2c44c899912 0x158c6474cab8532) (w 0x106c4e78584995b 0x151429f83cb09ea 0x12c43a985a708be 0x8b43d584b50e9e))) (q (q (w 0x1d5c4ae87590c9e 0x25743ac84030de2 0x1acc13f879e939f 0x32323cfc1b30362) (w 0x141c28281e30c36 0x1c2438f88530eaa 0x9fc13289cf0de2 0x19bc068895d0eb2)) (q (w 0x3222282c7090d1e 0x141414c8ca5044e 0x1d644e7879f0d1e 0x1aca282c70912ba) (w 0x329c282479f8502 0x112417684688a0b 0xffc4894469888a 0x273e629821092bb)))) (q (q (q (w 0x724125c1690495 0x35606a80d69913 0x35e13680d110a5 0x5a4127826d0cdd) (w 0x32363478c910aba 0x56c08e81171221 0x5743a84ca782aa 0x14143ac86d7191a)) (q (w 0xe3c2724c8d8e12 0x183c210838f89c2 0x32be2d785b50bb6 0xa823cfc27f0f3d) (w 0x12b421187530926 0x34c2d889110bfe 0x1ac43a5871d0cde 0x1d440e384d90e9e))) (q (q (w 0x1d2c38e8ca7049e 0x45c08e81690d62 0x124e2378b9881a7 0x18ba5cccc530d1d) (w 0x93a658c7530356 0x654647868f01da 0x1d52076c15d02d2 0x3b408f81c901a6)) (q (w 0x1cea069c6f10ea2 0x6543478065095e 0x1d442f2815d02d2 0x1bc406985a70ea6) (w 0x1f5c1e5841a81a7 0x24d427a850d0a82 0x1c7c3a687db0806 0x9940b487550b42)))))) (q (q (q (q (q (w 0x34e37881c901a6 0x1a3c3788169139d 0x169c3a985e50f56 0x1bc43d5875701a6) (w 0x1b5c37887091952 0x34e3ab8c8d0a0a 0x1bc40b48b99041d 0x1d5c37887091952)) (q (w 0x1d4a069c0d30f56 0x1e7c49a40ed8b4e 0x78a127c5070486 0x204c2f2c4eb070e) (w 0x9fc3cf846f0c32 0x312447a840b194a 0x1d34283824f0ffe 0x93e0698c8d0e3e))) (q (q (w 0x1a3c64888530de1 0x9ac3d88cae8f3f 0x18bc337805f0356 0x47c0b486b10e96) (w 0x22ac10981f10456 0x1a3c3cf864f18a6 0x1d4c299856502d2 0x1e7e37881c90522)) (q (w 0x214a455c42908b5 0x31ec3cf49cf84ca 0x1c24069824f0eaa 0x323428286d70de2) (w 0x93e02f889e81a7 0x34e38488bb01a5 0x264a282c9710ae9 0x161a3cfcb8703f6)))) (q (q (q (w 0x1d524b8c1ff03fa 0xbfc4184c8d8a3e 0x154a418c7ff1892 0x294c289847b05fe) (w 0x1826304849c94a7 0x87a654c51316e1 0x2992659c1f703fa 0x4945e54a6583be)) (q (w 0x64c08a8bca996b 0x32e653e8ca2996f 0x32ee29185290f15 0x32f614d829f0771) (w 0x32fe2ad85590efd 0x1dea3ccc2c50f31 0x243a660c789095a 0x11dc2aa490f8a62))) (q (q (w 0x24ee1b6893a9987 0x1ec42b828d0e01 0x29d40be892080f7 0x33162ad870090af) (w 0x1bda663cae30aa5 0x1902664c5310a5a 0x332e1d48c53014a 0x3032235c46b0aa9)) (q (w 0x2aa2606c113001a 0x33360f3800b02e2 0x333e3a0855f0e89 0x2c8a35fc6bf04b9) (w 0x26b434b4b238ed2 0x33460278a0e935b 0x87a669c3350d7d 0x1c0068cd581ee))))) (q (q (q (q (w 0x33662af876099af 0x93266dc5590ea9 0x4ac5e54cdd837a 0x3386558822299bf) (w 0x25da671c12b1485 0xcd45e64ce5866a 0x3643574ce7801a 0x4462c4ce981b6)) (q (w 0x15743894c59800e 0x14442a94ceb8f12 0x335e0588cd699db 0x1e0266ac0fb19a9) (w 0x82463b48919122 0x33be28f87448413 0xa6e14d829d18d9 0x97440489b301f1))) (q (q (w 0x202659c8552853b 0x40a4d9c55f0d35 0x32343ab4cf18262 0x156c3be4c8d9976) (w 0x14c43cc4cbb8f12 0x33ce0ec825e8f33 0x33d600780130bf5 0x33de3a084910e85)) (q (w 0x1bc23f4c7e90eb1 0x3326664874f0a5e 0x3400380110c21 0x1d3c29487768c23) (w 0x4430548419082 0x1f2a67cc00d000e 0x33ee35e87630e56 0x13ac27680910f7d)))) (q (q (q (w 0x33fe285855099fb 0x17522d6c5ad04b9 0x139c2a845d586de 0x163c2c684e49a03) (w 0x340e0d28c7689cb 0x1a12682c17d1819 0x1bda683c69b0a56 0x1bf2684c52b0a4e)) (q (w 0x1dfa4d7cd09135e 0x342e41087150ac6 0x1fdc47e81b90161 0x157c3a84d0d84f2) (w 0x2c140c94d0f8eaa 0x344e68585a09a23 0x1e0a68ac2810a2d 0x219414c4d178abe))) (q (q (w 0x1e02432cc3104ca 0x34663c1877d0522 0x346e140827f10f1 0x347638b85630f01) (w 0x347e34b85630d0d 0x3486140827f1839 0x348e086827f16e1 0x13b25b9cb730d31)) (q (w 0x2f8c34e4d258402 0x349e38b878f0cf6 0x1c62694c55d0e21 0x1d02695c5630ab6) (w 0x34be3838d2d8f62 0x34c637485630df1 0x34ce389815d0ef9 0x34d638085250f1d))))))) (q (q (q (q (q (q (w 0x34de34b855b0d3d 0x244469cc30b0081 0x4466b4d3b90ea 0x32342d04cd78226) (w 0x42408681ba9a7b 0x1a7c46e86989a7f 0x2b6656c87129a83 0x350e3a181ab0c59)) (q (w 0x1b2a6a2c305133d 0x1e326a3c6ab0aba 0x1c526a4c5610aba 0x35266a487190ab2) (w 0x352e37485250e2d 0x187a6a6c5230e8d 0x2c6c0d5862901a2 0x324664887089a9f))) (q (q (w 0x2dc2272c41f09c9 0x354e0868d518a1e 0x1e1a6aac1bd1519 0x19526abc6fb0a4a) (w 0x33e26acc6470a5e 0x2c641264cf98eca 0x26ce4d986969ab7 0x2a326aec239084d)) (q (w 0x1fdc19a8d5f981a 0x18c63188c589ac3 0x50c0a58a4312fd 0x1cea62cc23b0212) (w 0x32cc5e54d4d9a9a 0x351e6a385a09ac7 0x2c26b2cc790b41 0x34ac6944d6795ba)))) (q (q (q (w 0x35a605888129a53 0x3294534827f1a36 0xbfc5d84d6b8a0e 0x21025d8cc490ffe) (w 0x21c4384d6d8966 0xb0411080af0016 0x43468a4d6f83ba 0x32fc68b878c9a2b)) (q (w 0x34ac6948782997f 0x2b12694c5a11a2f 0x34ae11183c90052 0x34026b8c45909e5) (w 0xefc22d4d018896 0x35c66b8821e9ae7 0x1e426baca47132d 0x13bc22b87b7073e))) (q (q (w 0x2f726bbc3811682 0x35e63db82b70746 0x30626bdc1ab11b9 0x261260cc2370162) (w 0x186261bc109186e 0x245c11e8c3308b2 0x3f26bec1dd0442 0x1dda6bfc0a90156)) (q (w 0x1e026c0c51f0a42 0x149c3c54d279a4e 0x361618283ee9b07 0x361e31c851f0c75) (w 0x2f2611e8bc912fd 0x362638c815d0f05 0x339266fc10919bd 0x362e11e88471842))))) (q (q (q (q (w 0x36066c08d830ef1 0x2942614c1d31851 0x25fc23d82b305fe 0x294611e897703a6) (w 0x269a6c1cd810b41 0x1e1a4d3c23b0212 0x1d1a6c6c7850a3e 0x149c3ba4cef99de)) (q (w 0x1c226c8c7851b1f 0x1c48648bb9176 0xf9c4e34d938162 0x44c00384649b2b) (w 0x134c5b84465801a 0x365e2838b8689a7 0x87c4bb81430531 0x12941cd8bdc9b33))) (q (q (w 0x366e2c4858b0a32 0x68645181a10a31 0x6046ca4d9d8b12 0x68447485889b2b) (w 0x88c0a183349b3f 0x9e43fb8b8b0442 0x368e1138b8a9b43 0x36964bb81d51659)) (q (w 0x97a6d3cd1f0b41 0x7743d289411b2a 0x318c31b4d9584f2 0x36a663c87130efa) (w 0x36ae58d82870ced 0x3de00880f7175d 0x1ec602f81ab0f61 0xefe01383bf1259)))) (q (q (q (w 0x154427384b308b6 0x31d42378223175e 0x6140dd44e78256 0x250e4a1878c9b5b) (w 0x36be69f820113d9 0x41c0a5828313d9 0x211c4c98bca9b63 0x20fe014883e9b67)) (q (w 0x30264bb8c091795 0x1c3a6dac491120d 0x323c38b4db7991e 0x1df45ac8afc9b73) (w 0x345c6b24dbb8f0a 0x36fe45d85a09b7b 0x2fc26e0c4ad0cb1 0x7745218c2908b2))) (q (q (w 0x371665f8d649b87 0xa62308c6710c21 0x10ac6724dc784ea 0x1d42672c2790fee) (w 0x22326e4c7730a5a 0xc5466a488d820e 0x14b43a94dcb854a 0x62c25c4dcd8eea)) (q (w 0x25fc6d785509b9f 0x89422c8b409ba3 0x32040818c189683 0x306630b823b047a) (w 0x374e31d80630e8d 0x25ea2bec57d0c71 0x10d4306497b98f2 0x332e1028cca8c1b)))))) (q (q (q (q (q (w 0x922128c16904a1 0x5a4626424982d2 0x10362068b0a989b 0x345244ec1fd1139) (w 0x2246134b0b8522 0x31be2988c6e984f 0x2cea428c52310a1 0x74c5444b3b8212)) (q (w 0x241e2d389069513 0x269a572c56315c9 0x10244b749a78522 0xad615a8a5892df) (w 0x119a17ccc7905f1 0x43428b4467885a 0x27ce1cb89f28a2f 0x329a425c5251095))) (q (q (w 0xa2c4524a5981e6 0x34566a78b72994f 0x31fa304c42f0c11 0x3cc4884c7f82d2) (w 0x353e20885a09223 0x15126eac28b0425 0x8f44bf4dd78a42 0x264e423899292ff)) (q (w 0x1e7a61cc1091871 0x14846dd479f908e 0x83663c820c9b77 0x3112637c28d18dd) (w 0x5a45724c4582d2 0x25be286896e95cb 0x2d8a15ac2fb0569 0xa3c6a74b63846e)))) (q (q (q (w 0x2dde2ad8b769bb3 0x12e26ddccbb1b75 0x36ec3ba4ddb86a2 0xadc51e4dbb8f0e) (w 0xe665ab83890732 0x1e1c3a98b5910a1 0x6046064a3d8cb2 0x357e0588d5e9bbb)) (q (w 0x377e31c85290c5d 0x378613f8d3f1801 0x374c03185230c5d 0x148c31d4d4d9a9a) (w 0x6ac61e4dd38c5e 0x37963a887531bc7 0x148c3c38de30f01 0x1fe46a68dd31bca))) (q (q (w 0x35360be81708ff3 0x2ef61108bbd1a55 0x241a695c23b1715 0x32346e24de7891e) (w 0x197c60589789bd3 0x2bc434a4deb8d3e 0x1c3c162870695e3 0x197c2ad86569bdb)) (q (w 0x18f42ad86349bdf 0x1e940a981910356 0x32ec2598277160a 0x30dc5b2861910f2) (w 0x345c61481dd17e2 0x197a6f8cc790316 0x35926f9c78f079e 0x256a6f4cde91be2))))) (q (q (q (q (w 0x1e1c3a38df18356 0x148c3c084ad0966 0x1d4c6f8873a8a47 0x1f8c3a884ad0966) (w 0x1f8c6e985230f4e 0x26b2291cde90f4e 0x21423f1c69b18f2 0x5c427a8803044e)) (q (w 0x1e9412f804b1692 0x369c0c5827903ba 0x190434e868f18f2 0x34aa3f1c5230fc6) (w 0x97c6ee81811a1a 0x9e459987f7142e 0xfb41a48bdc935b 0x228c45b89810836))) (q (q (w 0x2ccc20180d9126a 0xd2661489ad04f2 0x31e468985230316 0x12c46581709693) (w 0x7743d28d0d84be 0x158c3244d2b84f2 0x77c5c74dd38cae 0x37a627983f107da)) (q (w 0x2e8a6fac3cf13ad 0x186422c80fd011a 0xfb46f48bf5009a 0x374c6fa836d07e2) (w 0x31e46b28d1d0806 0x31e40c58d2b1b7e 0x36fe1628b009747 0x148c3f18ba31691)))) (q (q (q (w 0x12b425987f88fc7 0x1f8c3d38c8d1a56 0x251a291c18b0a46 0x2dcc1d047e384da) (w 0x36bc6d943a18d3e 0x2bd44e347f99806 0x12e45a4c403153a 0x37141488b8b0316)) (q (w 0x35925d1c523047a 0x271a5d1cba31a16 0x100c51f88b712fa 0x14440c881531552) (w 0x12cc0d284d3160a 0x31e411e82791716 0x148c5d18db38522 0x2e8e63c8d131b8a))) (q (q (w 0x36f4689c23d1add 0x35be0c585231746 0x275a6d3cc791b4d 0x374c45d897d06da) (w 0x31e42548da71aca 0x369e15384ea93af 0x1614652818713ad 0x1ffc28383cb082a)) (q (w 0x2e8c6898d6f0522 0x275e291823d0316 0x2e8e34785290d35 0x18e43bf8bab0f09) (w 0x1d4a6b7c5290f1a 0x1d6431787511756 0x62c6e8845d1ade 0x210429184ad047a)))))))) (q (q (q (q (q (q (q (w 0x6ac41e4bab93ae 0x18e43c2805f1adf 0x1ec43844dbd8a52 0x36f431787510ea6) (w 0x37846d98bcb022a 0x21045d18bab0522 0x31e4291823d0316 0x141426147b193ae)) (q (w 0x12b434c8b730922 0x14b413686950d2e 0x1a3c34f86610d0e 0x62c6898595047a) (w 0x2e8e02f8de28a0b 0x1c225d5c6330e1e 0x2eac296862f1746 0x34ba5d1cdc91b9a))) (q (q (w 0x17c46e83590966 0x31e438887190c52 0x187a5d5c18b1a26 0x57461e805f0fc6) (w 0x45466e8bae8fc7 0x344136805f107a 0x1f8e3f186750c6a 0x1f8c31e8c570f05)) (q (w 0x62c6898da91756 0x34cc0d586348fc7 0x9946188bab82ba 0x69468a8ad913da) (w 0x2e8c0c58d130fc6 0x1f8e0c58d130b2a 0x27b41328ae517ed 0x6f40ea8d67036e)))) (q (q (q (w 0x14cc0c58dc912ee 0x1f8c44784ad047a 0x14140c58d13047a 0x141629187b113ae) (w 0x8447a832d1bb5 0x77c0578009004e 0x211c6cb8baf0446 0x1f8e11e87ff0522)) (q (w 0x1f8c273844b1ad1 0x10542c285890502 0x1ffc2838de10832 0x1ec428282911892) (w 0x62c291823d108e 0x1416248890689cf 0x1c4a291c8dd0e21 0x2ecc38447b1991e))) (q (q (w 0x275e64787188fc7 0x2e8e2a28acf16bd 0x2fde13b82751839 0x315e13b82751645) (w 0x359c003800d01ed 0x14cc13a8c590226 0x3de0c1823d108e 0x3166084814b12fd)) (q (w 0x103266ec95b0e0d 0x32f438e4d1386b2 0x2ecc3dd870e997b 0x1d441e786569b53) (w 0x36f620187e09b67 0x2edc013845b0db9 0x88c0ed81bd015e 0x1b9436f84f7043e))))) (q (q (q (q (w 0x52c37183271876 0x4240d987f10286 0x1b9a6e2c4290476 0xc9c37286df16fa) (w 0x2ba6e4c6e30dc2 0x94c04481a30042 0x3724092821f0446 0x99408381090506)) (q (w 0x8ec2738dc50532 0x1d3c2488aae9b8b 0x1d643aa87530ea2 0x2edc3ae4dd1997e) (w 0x6f419a86650ed2 0x2bca5dbc3350ec2 0x1b5c36e864509ee 0x1b8c37086e50dce))) (q (q (w 0x2edc0cc825c95e7 0xbe414c89e71bb7 0x34f2579c4e715e6 0x2e8c60b4d3d997e) (w 0xf3c32a45458a8a 0x13dc32f4ba38e9e 0x14fc60f83cf0cb6 0x28f42a28ba308be)) (q (w 0x37145798d3c8a8b 0x1c4c282870e947b 0x323c579c7110e32 0x2ecc4f24ba3997e) (w 0x1c6438a87130e1e 0x15140b48bb38e12 0x2e8c0d28299044e 0x32fc51e8db9191a)))) (q (q (q (w 0x12cc4e44545991a 0x69436f86e70c4a 0xc9c37082f90532 0x139c2a284b51876) (w 0x1b2c4fd8cf88a8b 0x9d413b8c050da2 0x2eca368ccbf04ca 0x32fc64686d1191e)) (q (w 0x1b445fb8db88da3 0x270a368cc8d197e 0x12d461d827504ee 0x139c6e285450da2) (w 0x1b462588c3a8a8b 0x139c24a84b1064d 0x37ac3ac45458a8a 0x25da51ec3cf1393))) (q (q (w 0x77417c8c391b86 0x2d8c5214ba3864e 0x186c6198bb397e2 0x306a5d1c1dd1746) (w 0x5a43558c1783aa 0x1e9c60b8d469837 0x6c40d982971836 0x139c2a28ba31876)) (q (w 0x15145d18c3b096a 0x36a43894c1789ce 0x1e9c0b487170e12 0xa6411385a11837) (w 0x305c2738ba31a2e 0x1c1a60bc5450f4e 0x14042ef4c39896e 0x13044cc835d06b6)))))) (q (q (q (q (q (w 0x1c0c38581770b6a 0x117c38884910d52 0x8845e084f0991b 0xa0c10081d51966) (w 0x18a41178231191a 0x1c3c32487e31836 0x5a438b87190e26 0x139c5d18c3b0c32)) (q (w 0x13c660b82930a8a 0x16821aec35d0bb9 0x139c5d18d1709e2 0x30ec25a85450f4e) (w 0x13c62a284e71746 0x30cc2588c3712ed 0x16825d1c61903ba 0x2e8c3684bc1892a))) (q (q (w 0x12b42a284f109ce 0x36046b244f189e2 0x36d436f4545997e 0x1b8437286e70dba) (w 0xb2a368c1a50a8a 0x372200dc4450036 0xc9c17c82cb9356 0xe824d5c6d10a8a)) (q (w 0x1a6434e869508be 0x1fce1fc87f28743 0x2fc224cc4991639 0x305e0ee86191852) (w 0x306e3ba81ab0c65 0x376a4d5cc171355 0x246431a4c8d8366 0x323248cc7730e82)))) (q (q (q (w 0x32364d589e7052a 0x2464577caef1101 0x68c010806b0092 0x9545db8253024a) (w 0x2df4591491984ca 0x87c5dbc125180a 0x1264117853e9a7b 0x2db43f98359035e)) (q (w 0x19d431a84f708be 0x1c9c3b986570e82 0x124577877f0d72 0x68c055805b00d6) (w 0x94c48c8bb70446 0x360425b8d3d04aa 0x22d44d1449984ca 0x2ac55f81a30092))) (q (q (w 0x87c11181bd04a6 0x1b2c29fc41f024a 0x1e3439c87830ef6 0x126665f8d810932) (w 0x49410f81bd1b75 0x1e0224cc49919f2 0x1cd43bc8bf70a7e 0xa6413a84990f16)) (q (w 0x32fc6c084f1191a 0x168417c89ab13ce 0x2eca24ccd81197e 0x186424c8c3303ba) (w 0x151416544999356 0x50c60442cb8da2 0x5a4579453f9796 0x151468b8d828a8b))))) (q (q (q (q (w 0x1d1a2a2c499034a 0x1e0431d895b096e 0x6942a2878f0f0e 0x2df438842cb8596) (w 0x15160b487150e26 0x86c0488a05088d 0x7dc5e581e9022a 0x9942a285a08d73)) (q (w 0x1e822a2cd811a2e 0x1dec5af841f0d72 0x36043c687890f06 0x118c23087ca8d73) (w 0x5646b18115088a 0x122427f84fd063a 0x124420f85750af2 0x1e1c3bc87170f02))) (q (q (w 0x1e2c36287330ed6 0xa6413286b90a8a 0x13c424c8d811a2e 0x2d3c38742cb8596) (w 0x5a438c87150e26 0x89c24c8d170b42 0x36046dc8d810596 0x15d2165c4991a2e)) (q (w 0xa64132831d8b8a 0x12440d2890688c3 0xb2c68b861908c2 0x5a438c87110922) (w 0x345c2d084f10932 0x126468b8db70932 0x15d4136867288c3 0xc72231c5210a6a)))) (q (q (q (w 0x118c26144ff84da 0x69424885210e1e 0xc72231c5210ee6 0x118c14c82650922) (w 0x1184290877b0ee6 0x126468b861909e2 0x14843d844618596 0x345c23084638eea)) (q (w 0xfe42b944618932 0xd6c1ae45018a02 0x9bc07f84c106b7 0x1aa4381870b0922) (w 0x140418e8505035e 0x124422f86290cd2 0x8ec11b86ab02ee 0xb2c68b861909e2))) (q (q (w 0x345c647849908c2 0x323c388431d8932 0x275c24c8d17063a 0x19ca18ec4991a2e) (w 0x1dcc248835d89fe 0x13c418e877b0e1e 0xb2c24c8d170c32 0x1c3c290835c863b)) (q (w 0x1dec3b984910a42 0x1864278831d0a42 0x118c16584991a2e 0x19ea18ec4991a2e) (w 0x1c5c68b84f109fe 0x1e3c3c387810922 0x126430c82cb063a 0xc760848cb48597))))))) (q (q (q (q (q (q (w 0x1dfa1aec95b0d19 0x147c6c38cef1be2 0x12cc65f8c790b42 0xa62231c2cb08c3) (w 0x124459f81a510fe 0x1b8c36a862509ee 0x32fc23186df064e 0x3592231c2cb0966)) (q (w 0x118c3c686e70a3e 0xbe41934463997e 0x1186230894285f3 0x32fc23182f918f2) (w 0x359437042f98596 0x12d465f82f91b1a 0x352423042f98596 0x118e28f8d4e88c3))) (q (q (w 0xb2c61d882908c1 0x8ec66f446185f2 0xb2c25a84608933 0x11846c687b088c3) (w 0x306217cc2f91a92 0x2a45f888791906 0x30dc6148dc30156 0x11860ee84b51afa)) (q (w 0x350227fc38107d9 0x2dcc310868d06b2 0x337431445018d2e 0x187a29ac71115b2) (w 0x6f45f286751bc6 0x140429a83811ae2 0x30ec68b84b3160a 0x13c416582f908c2)))) (q (q (q (w 0x1df458d82868a6b 0x30ec29a87130cee 0x13c416582f908c2 0x1a7c127863c8a6b) (w 0x20a429a87891b12 0xb2c17c84611876 0x115c1e4446189e2 0x35dc6bc821709d6)) (q (w 0xbe423084b30702 0xb2c25a84f10596 0x1186280869885f3 0x18ea278c2651861) (w 0x1e0425987471be2 0xb2c3c786e50f0e 0xb2e16584b505f2 0xb2c6c08cbf1781))) (q (q (w 0x1c545f1877e85f3 0x12b417c45358cf2 0x148465642f98596 0x42411d888c8a8b) (w 0xb2c24a8d288af3 0x19cc42182868d53 0x14843bd87730e1e 0x21344cb46a98d52)) (q (w 0x30ea35cc3811bd2 0xbe41658ba30d52 0xb2c5d18c3b1a4e 0x12c416584ad05f2) (w 0x8ec18e42cb8596 0x29d411386c685f3 0x9e461488fd1712 0x1b5c37286e108be))))) (q (q (q (q (w 0x139c36e82cb09ce 0x277c6cf46a99b02 0x12946ee8a8d042e 0x2ccc5c4810714ea) (w 0x1fdc61489ad11fa 0xb2c35486c784f2 0x18646ca81708d53 0x7743d2825f0096)) (q (w 0xb2c13c86a90da3 0x358411b8ce48d53 0x1b4413c88b90a2e 0x1aa616582790d52) (w 0x9e45c481991089 0x28fc4be858a8da3 0x21c45b8b490806 0x2f345b18515043a))) (q (q (w 0x6cc5c484d3066a 0x9e43fb82970362 0x366a36ec2cb0d52 0x358425b87338806) (w 0x1b745c58c010476 0x1b7635482cb04f2 0x27bc10b89df1585 0x2ccc4d68ddd151a)) (q (w 0x1b445c58c010476 0x1b7413c87f7096e 0x3582368c2cb0d52 0x282c0ce8167130a) (w 0x1b440ee87a50c32 0xb2c13c86a90962 0x1b463d986968d53 0x14641cd8409069d)))) (q (q (q (w 0x36044ab46dd9146 0x37a23d0c6a91a16 0x27144bb47b38806 0x1ece1c087b28f97) (w 0x1aa461d84e70c32 0x2dc23d0c2cb0f42 0x2dc23f9c19b178e 0xc74355827f129e)) (q (w 0x2914389845f1566 0x1c4c387845f0fc6 0x1aa416581690e2e 0x342c2d087a70f42) (w 0x162a18ec7a70d52 0xd644d0487f9bce 0x1c3c3838629058a 0x1e9c2d081690086))) (q (q (w 0x1cec0b48d4e911b 0x1e9c446868f0e12 0x28c49d8de8911b 0x22ec68f8dd30806) (w 0x22343d848b58596 0x12dc30c87a7116a 0xc7635487a1063a 0x1f8c68e85631b65)) (q (w 0x1f8c0b485a10ac7 0xc763d386a9063a 0x1aac13f87f317fd 0xbe43dd82271566) (w 0x36dc6858c8f0596 0x1aa43d08d0b1b02 0x1aa46c08d0b1b72 0xc7430c86a90f66)))))) (q (q (q (q (q (w 0xa046cd47a78596 0x13544c08bff0952 0x100c20d8bc51166 0x1e9c1e584b70e1a) (w 0x323c35482cb0f42 0x1ecc3548d0b1b02 0xb2c18e86190d52 0x1df42a28712863b)) (q (w 0x1aa418e87870eea 0xc7425887a0863b 0x15160318c3c863b 0xb2c69586c70691) (w 0x1aac14087328d53 0x363444f8d868e67 0x342c414815d0b42 0x1a5a3d0cc3b160a))) (q (q (w 0x1e043bf874108c6 0x126425987330f42 0xb2c6f0831d1a16 0xfb2231c6a91052) (w 0x35fc1e447338806 0xfc41f68457009a 0x1e861c084030f66 0x1aa461d84e708c6)) (q (w 0xc7425a82cb063a 0x2802165c31d095a 0x1b8437286e309ee 0x139e0de8be488c7) (w 0x2bc009808717bd 0x87c0cb825c8d53 0x1e9e0b38c0c8dcb 0x6cc3d8c3350dc9)))) (q (q (q (w 0x7e60ef81f88f77 0x202a3f1c45f1bad 0x1e7448b47f38152 0x244524480b83ba) (w 0x1e744f5488d844a 0x9f4673479d83b6 0x5ac67348b584c2 0x76c07c48b5916a)) (q (w 0x1da245dc26104be 0x364305491999b2 0xde4277494381b6 0x18645328d0a929f) (w 0x26163dc82e292af 0x26860ef86c309e5 0x26ae027800b15d5 0x9824c7c98f1175))) (q (q (w 0x22ee45e88bb1356 0x2b5a4c3c091130d 0x7ec53c49ab8d86 0x271666d8758935b) (w 0x275e32b855f0cb5 0x27ae3bb855f0ee5 0xaea4f7c08d1821 0xdcc2ea4a01872e)) (q (w 0x17561828c6c86e7 0x2872502c0a918cd 0x12cc3ed4a0b87b6 0x106a505ca0b148b) (w 0x1f5c4754a7986c6 0x13cc11288cd07d6 0x10e450586190012 0x2bbe505861909da))))) (q (q (q (q (w 0x7c01387d706a1 0x250457788cd07d6 0x1864412800903ba 0x9e5058bf50fb6) (w 0x1f6c41284031971 0x316458a821e87d7 0x8f46148a511326 0x9c54e88f507d6)) (q (w 0x20943ed84b7095e 0x9e505800917ea 0xaec52e89811709 0x145244aef972e) (w 0x2bcc12a822495e7 0xa416a8c7d15de 0x220c1e383e706ee 0x9c05583db078a))) (q (q (w 0x1d42013ca0b0012 0x23d2505c697081e 0x1a241f94aef8622 0x1c24143866e8d13) (w 0x1a62579c40f1922 0x2bcc33086871936 0x1a241fb84030fb2 0x209400489330fae)) (q (w 0x8f43fc46898fb6 0x2c5635683f28ff3 0x2a7447a83eb0ff1 0x18642578a0b0d12) (w 0x208c41280270012 0x1f6c25987db096e 0x2d2641287f88d13 0x292c15d847714a1)))) (q (q (q (w 0x23d41f58b1507fe 0x12dc2578871153a 0x1a2441287db0966 0xfae01380090006) (w 0xb5415d8a5b1619 0xf141e38c7d06ee 0x241f580ab07b6 0x16441d04027804e)) (q (w 0xfae2cf8aec8743 0xa4c14081511b49 0xc041f5887f052a 0x1f4c58a82bb05fe) (w 0x245b983a10806 0x1a640138835104a 0x5742078695095e 0x18644998a0b1046))) (q (q (w 0x1a1c5fa87db0966 0x17c6f24301881e 0xc04384862f0d1e 0xc063ed8823095e) (w 0x2c541f883970711 0x2dda1f5c7db0806 0x19841f587d904da 0x1a1c505800517ea)) (q (w 0x9c41a86990d36 0x2fd41f58dd08d13 0x103c384815d000a 0x282c41184af0d12) (w 0x1f6c25983010fb6 0x2e92180c7db096e 0x124455d43ab8756 0x282c41c83490fb2))))))))) (q (q (q (q (q (q (q (q (w 0x12cc34a845f1046 0x103c34c88350fb6 0x9c6958c1687d7 0xc043ed84b3096e) (w 0x117c20f8aba8d13 0x1d3c3aa87530922 0x1a241a483eb0fb2 0x20d425b84b31046)) (q (w 0xc042578a0b004e 0x2fd45ab43018fb6 0xc1c088f11282 0xd421a4c3010156) (w 0xaec1f5c31115ce 0xb6c56884b70fae 0x2ac004800511b2 0x1a2620187e10602))) (q (q (w 0xf1c20d82d506d5 0xfca16ac00911de 0x27fc196887197ea 0x1f8434482d5056e) (w 0xc0405580270806 0x266216ac6190692 0x1db43ae87650cca 0x21fe1e588ef0d13)) (q (w 0x1443f836107d5 0x18641a480270012 0xc0405582db078e 0x104439e43eb896e) (w 0xddc5114abb8d26 0x244778963078e 0x1a54208873e9447 0x1d246a1850495a3)))) (q (q (q (w 0x118420887410e86 0x20ac56880271066 0x1416a83eb17e6 0x18641a483010156) (w 0xfae25b86c685ab 0x12e45ad825513bd 0x25f419683f307d6 0x1f8451182b713fe)) (q (w 0xc0405580270806 0xfae16a86190692 0x1dea231c4630dcd 0x36ec46787771092) (w 0x1e2a282c59b0b22 0x14143bc878115d2 0x841128227037a 0xd84188835111d6))) (q (q (w 0x242cb859b10fe 0xfac30c8349004e 0xf1c1e588f106da 0x141618080ab05b6) (w 0x6f411388cf1b75 0x12e40968b5b0446 0x9c41980ab0796 0x10443a146e795a2)) (q (w 0xa5c0d148f18d32 0x12e447983f304b2 0xa401182250446 0xadc20086e7078e) (w 0xfac2828abb1446 0xd2418080ab05aa 0x21f426b40298c32 0x2c145fa83f3065a))))) (q (q (q (q (w 0x288c20083670b3e 0x45401484af1576 0x2924013812916a6 0x1405586190692) (w 0xa4257882b0602 0x2e442518d9285ab 0xd2615882970476 0x30a41a4842b18e5)) (q (w 0xd9c01382d50156 0x2aec18080ab1446 0xa42588029095e 0x12b423f8222804f) (w 0xb741c0842908b6 0x9c0988929143a 0x2ba013c3010156 0x12dc01380299342))) (q (q (w 0x217430a42d58c32 0x165c2c8860b0f92 0xd44172841a8603 0xfcc1be80450fae) (w 0xc54412882f105a 0x1a1c555866085cb 0x100c3ec8af30d32 0x243407d82e507ee)) (q (w 0x1644411880b1342 0x282c25b882f004e 0xb563ed82d50c32 0x1f74172caad0575) (w 0x100c20083ff132e 0x85c6e588db07da 0x13cc532883b004e 0x20b21a4c3811282)))) (q (q (q (w 0x203c46b80fb0802 0x299441d80270692 0x1aba1a4c38109e6 0x265a1f5c5d30822) (w 0x24cc47784030aaa 0x20ec30688f707e2 0xb9435c447f8702 0xfb43d9840107fe)) (q (w 0xfac007847f009a 0x25041a48ac5042e 0x20ec0138a6509e6 0x10443a442e58702) (w 0x186417243498d3e 0x14344a742d585aa 0x1416284897288ff 0x1abe0ef838509e5))) (q (q (w 0xe863ec8af30741 0x22ec131827702e1 0x1a54510869a8d73 0x1ece4f287548dcf) (w 0x21763e2840f0ba5 0x100c55f86b90741 0x2174043808b07e2 0x20bc01382d51416)) (q (w 0xe863ed84b71046 0x24a63a7840f0d29 0x24ce3a9840f0d31 0x2a741d086b91691) (w 0xb544178abf0fb6 0x21c04583f10806 0x1f6c25b802710ba 0x1b9c22f83aa8743)))))) (q (q (q (q (q (w 0x20d4347869b1072 0x100c3ec8b4915e6 0x1b0c3ce808d07e2 0x20bc0138823121a) (w 0x24a416a87db153a 0x266235cca0b1266 0x1a6c41c887b0756 0xeae41a840f08be)) (q (w 0x1ae63ed84b70d71 0x1b0e06c81db1429 0x1ae2373c41f12a1 0xe86013885d0742) (w 0x100c41688b70fdd 0x1ae600587db153a 0x1e7600580db15d5 0x9c25b80af15ad))) (q (q (w 0x1f6c18a879d0016 0x2b5a1d0c2d50742 0x3743e94839896e 0x2a3436e85850952) (w 0x3e408180fb020a 0x9c1f584030fbe 0x1b761e58bd0820b 0x4161d082d50209)) (q (w 0xf6c53e87d712e9 0xe8401383eb020a 0x41620187e10fbe 0x237c562831111ad) (w 0x1f8408280a90706 0x4161d080270806 0x2364009837b11ad 0xddc1de8ca286f7)))) (q (q (q (w 0x1b9a42ec7df07da 0x9c30b885d060a 0x13dc18083f7101a 0x185430587c90752) (w 0x240c1f64301804e 0x21ee3eb83770dcf 0x235e1ed87df12ea 0xab455c80fb175d)) (q (w 0xffc5258a5d05ee 0xc0430983db11ae 0x17f42fd861707d6 0x4141d082d5004e) (w 0xc44344837a855b 0x237c200887e8603 0x2b141e583db0602 0x4c05483830fe6))) (q (q (w 0xe8416a8027055a 0x36c41c4105820a 0x9c18a885d07e6 0xab620187e10016) (w 0xef4477897d124d 0x366a180c4030fc2 0x27fc254810d030e 0xdee201894b06ee)) (q (w 0x100c180841b1466 0x36c0f48bae8603 0x2644189851307e6 0x2eec17e896912e6) (w 0x3c1808b0912ea 0xab420187e10016 0x7a616a83a1020a 0x4940cd8bff0019))))) (q (q (q (q (w 0x36c01389ab111a 0x27fc18984a507e6 0x100c3f0800f06f6 0x9c0f48ac506ee) (w 0xe8416a8105055a 0x25d44c283c68603 0xab40f483011612 0xe8416a80270806)) (q (w 0x12dc43541e9820a 0x1d843b8870d0ce2 0x20e41f980cb10ba 0xb5401383f301b6) (w 0xc540f4800b0742 0xd418142ad820a 0x14fc14c403588f2 0x2cdc3bd43018506))) (q (q (w 0x14fe44085970b36 0x1dfc3c088850f05 0x36ea2fdc5970b36 0x9940de85fb0a7e) (w 0x8ec180826104c6 0x11c01a8109020e 0xd441b683e700ce 0xaec47782d10786)) (q (w 0x3c16a80270fae 0xd61d083f7020a 0x1d843b880b30ed9 0xd4023c7650ed2) (w 0x1fe201ac3f705aa 0x11dc1a8806714a2 0x1f5c15d88f905a2 0xb5401a83db18fa)))) (q (q (q (w 0x41418a81e9001e 0xe8415683ff0802 0x16443328572806b 0xab63b884910b2e) (w 0x23bc180c31307d9 0x1d1229fc00f077a 0x10443a045fb8822 0x17ec34d46138d2e)) (q (w 0x185e42c86128bf7 0x20cc15a89e114b9 0x2aec20d83530c2e 0x185e1a488f115a2) (w 0x41400783a10a7e 0xd416a81e91576 0x20cc27b8afa8ce3 0x2b141b6861707b6))) (q (q (w 0x3c1d080270ce2 0x17ec0f48349020a 0xd4568861305aa 0x165c2c885728743) (w 0x19c427a8c028ce3 0x41400784010922 0xfdc05988331576 0x184c16a85fb0742)) (q (w 0xd447881e90692 0x4162c884c2806b 0x7a62c886650f35 0xa8e15382a30785) (w 0x24d216ac597090d 0x249c08681871146 0x249c25483a18806 0x28a2344ca9d0806))))))) (q (q (q (q (q (q (w 0xdaa3cdc2b7065a 0x12bc01a436b856a 0x2b1a41cc7db0ff3 0x36c1f948598152) (w 0x23bc56b885d8626 0x3c55d841b0a7e 0x12c4013885907d6 0x1fe401a8b6505ca)) (q (w 0x2c64143453f9072 0x1a1a435c66d0e0e 0x21ac20886611136 0x12c441585970b22) (w 0x17ec1a484f70c26 0x20e401a8b6505ca 0x6f457f48818ff2 0xdb457d488584c6))) (q (q (w 0x221402783f5111b 0x20cc27b888101b6 0xd2447782bb149a 0xfdc201840107fe) (w 0x184c17285fb0a7e 0x2b4455d803516ca 0x20e442c83eb001e 0x2782172c0270ff2)) (q (w 0xfac007891311de 0x1fe40138abb10b2 0xb941b383691072 0xb962598035806a) (w 0xa94577453f8fb6 0x20e618888ee8ff3 0x2340fc87a11681 0x1341f580a901b2)))) (q (q (q (w 0x9c1c083f107da 0x7e6172853f006a 0x126446f800d07d5 0xe846f086c7065a) (w 0xd425a80271166 0x1f7c20d88ef07aa 0x7e41728abb0a7e 0x350c61e870683f3)) (q (w 0x184c47885010822 0xe0c4574501960a 0x1e8642e83eb0d8f 0x12d441581f90a01) (w 0x106c47787a1006a 0x14fc1728abb0fbe 0x2cc2fd41f9804e 0xa8c15d82d30f22))) (q (q (w 0x2aec29f8035082a 0x10041fb861311e2 0xb94201834907fe 0x3c00983ea8a03) (w 0x1c1c20886868f43 0xc061808bdc9103 0xb94419850103f1 0x11b43c88a4a83f3)) (q (w 0x10041ff82bb05a6 0x31f44ba82a30806 0x14fc01a81f907b6 0x1406256803483f3) (w 0x104431041f983f2 0x1244433853f8c5a 0x164425a882b0c26 0x23c40fc8353006a))))) (q (q (q (q (w 0x22ca316c3490a02 0x131c22e848f1776 0x6ac1a985910992 0xfac18083770a7e) (w 0x7e455d84190fe6 0x20ac28088f1004e 0xd43ed862d096a 0x23bc1998926806b)) (q (w 0x23bc3f9433387b6 0xfb4026832907d6 0x7e401a838107e2 0x9c3d08abb0fb6) (w 0x20cc0598612806b 0xaec63582b50bf6 0x100c20083ff0692 0x1e84478803507ee))) (q (q (w 0x7e401387db1576 0x103c31740278a02 0xd649981ab16e6 0x7e6384840f0d0d) (w 0x1bba013c2e5004d 0xad601386850822 0xb9627b889517b5 0x20ca1f5c0090f41)) (q (w 0xb961e583db05ca 0x28ec208c8490691 0xf2c2fd859b0b22 0x8b455d83eb11de) (w 0x25d4419841b17b6 0x1042264c2b50fb6 0x8b41e5859b0b22 0x104615a883317b6)))) (q (q (q (w 0x2a32280c8970569 0x5c4316c27913be 0x20ac280888110ba 0x25f41f980cb096a) (w 0x10441d089ff065a 0x23bc1ea85fb0c26 0x25d420d8abb07d6 0x233c47844118fb6)) (q (w 0x2f6c11683cb0992 0x1f6c4ba88330836 0x10462088ad1056a 0xdea264c9d11295) (w 0x378a1bdc9ff1302 0x2b42280c53f160a 0x140458384b515d2 0x165c2cd859f0392))) (q (q (w 0xdb430982b50bf6 0x13241bb891311e2 0x2aec20883eb0fb6 0x166c2c882e48a03) (w 0x20aa172c2b50fb6 0x14fc1a984b51af6 0x2aec1f5891311e2 0x17ec2b282e50c2e)) (q (w 0x13241bb89130c26 0xfac2088abb0fb6 0x14fe4c089c685cb 0xb4c17e81331531) (w 0x1f6c25a853f0576 0x14fa30bc3eb1576 0x2aec1f584110666 0x13d457d47a18fb6)))))) (q (q (q (q (q (w 0x1e8415d82fd0a9e 0xccc1bd861715a2 0x140444082e50692 0xdb421486130bf6) (w 0x1f6c26483771226 0xb961f584111576 0xdee15a822d17b5 0x1d92152c2a51071)) (q (w 0x21fa0f4c75d03d2 0x221a208c4b30622 0x1c5c32485018142 0x9c37486870e1e) (w 0x1e145ac86b48c2f 0x165c2cd87750efa 0x12440d589068f43 0x1fce37c86f70c4e))) (q (q (w 0x16443bb8a9b0ca9 0x21264f288398b36 0x212432d85010d35 0x9c3d087f31072) (w 0x246c31d47a18966 0x9c2cf878718ca 0x1dec280865e8fe7 0x1fcc3d0869f0e02)) (q (w 0xd4425b805b08c6 0x10441f6836d0776 0x12cc1e587df004e 0x104617284af12ea) (w 0x1b3a231c24701b9 0x5c4231862d0c2e 0xeec1a884b7008a 0xa9446f83ed07e6)))) (q (q (q (w 0x12cc20887e10742 0xeee20d82e512ea 0x9c342840f0de1 0x118e207869a8823) (w 0x12cc49483ab0f65 0x20d41e584af1266 0x209454e87df11ea 0x140617283bb0fb2)) (q (w 0x23d428084af0d11 0xeec4128a9d0fbe 0x7a21ddc41b05ca 0xf6c477876d0966) (w 0x107c16a41e98796 0x7a437342d58922 0xeec1b287df06c2 0x2bec3ae450185ca))) (q (q (w 0x1f5c3b486650ec2 0x12cc280836d06ee 0x140617283bb0fbe 0x7a42808c7d11ad) (w 0x1f7c1dd836506c2 0x2fec25441e985ca 0x140613c89c709aa 0x7a43f0833310f5)) (q (w 0x7a617283bb0fbe 0x1f6460f84f708c5 0x118e25982e48667 0x1d5416a89fd15f5) (w 0xeec1b289330756 0x20d419987d905ca 0x24a216ac1e91416 0xb560f482d508c6))))) (q (q (q (q (w 0xeae317840f0c41 0x185e17289e30775 0x185c1bf88b71211 0x1f5c1b2836308c6) (w 0xb943ef83bb1502 0xb5616a81e9104a 0xeb4231c22d0c81 0x37404283a709ea)) (q (w 0x7e4207869b0392 0x1f5c208802701a6 0xeec1b28689106a 0x7a441287df05aa) (w 0x2cb20fcc3f105ca 0x14040fc43a780be 0x7a435c8361004e 0xb941dd836505aa))) (q (q (w 0x1f5c1b087ef0736 0x1f7c16a83bb06ca 0x25a417281e9104a 0xd840f4882505aa) (w 0x1f7c1dd836506c6 0xe6c1a541e985ca 0x254425688f083f3 0x7a41c083ed060a)) (q (w 0xadc4cb841d0c32 0xe04309834917ba 0xa9420d42d583d2 0xe041f6883b05aa) (w 0xa9437342d583d2 0x20ec1f682d50992 0xb560f487df0702 0xb96208822d17ad)))) (q (q (q (w 0x24ca1d6c2d51489 0xeb449484af0f7a 0x1f6441a87db05ca 0x278a1d6c3cb05aa) (w 0x1f7c20d87d706fa 0x1f6c1d6882503d2 0xdec46042d585aa 0x25f420d85850796)) (q (w 0x16444198bdd0992 0xe0416a87df0b36 0xa941a743ad83d2 0x1f841c083ed075a) (w 0x1f6a1a7c2d503d2 0xeee1a783ad895e 0x164425987e31251 0x103e49982e50fb6))) (q (q (w 0x844280cccb1731 0xf2c1dd840e8c2f 0xeee1a788350836 0xd941b0896f0fad) (w 0x1f841a787db0776 0xb560f487df05aa 0xf6c4ba86e70991 0xed21a7c7df0702)) (q (w 0x64c02f868f1996 0xdb4208859b0b3e 0xd862088823023e 0xd8415e828506a1) (w 0x1f6c2cf83ab006a 0x24a42088823023e 0xfb425784b3096e 0x1f6c20d83cb0ff2)))))))) (q (q (q (q (q (q (q (w 0xb540f4834f104a 0x14242598908850b 0xd941b187d71502 0xd3c3ed8825050a) (w 0x7a60f487df05aa 0x19c2142c3051351 0x154c47884f50922 0xfdc1bd8833149a)) (q (w 0xb56113834903d2 0xfdc25680b311e1 0xd3e1a4861303d2 0x2b4c258811f1055) (w 0x2aec15a88e90136 0x223456881e90802 0x13dc1fb80b311e2 0x2b440f484030692))) (q (q (w 0x7a4201834f0c26 0x2d7462288808167 0x19c427a855315c2 0x12441c183e70136) (w 0x23c42368bc315be 0x2cc4198a4d11f2 0xad42fd83f7004e 0xaec30982d50692)) (q (w 0xfac55d88ef07fe 0x2ce0f484030802 0x2400980ad101d 0xd2637a82d591de) (w 0x2b2156c2ad0ec1 0xe0c1f28351003e 0xaec16888d90786 0x9c02382d4869f)))) (q (q (q (w 0x7a4200840307ee 0x11e05984af07b6 0xd3c3b28c7d0559 0xfdc01384af0546) (w 0x11c1ff84010806 0x2e02023c1e90166 0x23a40138ac90112 0xe0441d840111de)) (q (w 0xfac5b2802783d2 0x186c58340b3808e 0x2ab41138ad3023e 0x2cc47887951066) (w 0x26c2cf8027083a 0x2b4415e82b511d2 0xaec477879105a6 0x7a41ff840107d6))) (q (q (w 0x9e02383811076 0x20ec4778aa10575 0xf6c15140b38702 0x9c0598c81055b) (w 0xffc2008403008e 0x105c0f4402783d2 0x11e1d68027804e 0x24a2059c02705c9)) (q (w 0xccc2cd859111c6 0x9c49981e90806 0x1f6c02380b30966 0xd448240b3804e) (w 0x282c24884b71046 0x20d447a8a4d1266 0x100c3ec83f70166 0x100441282bb0fb6))))) (q (q (q (q (w 0x9c41781e907fe 0xad60138a448167 0xaf425b8c431045 0x24a422f87db0822) (w 0x2292169c0271266 0x12dc02d8823006a 0x265c1f282d306a2 0x167c15a89290c32)) (q (w 0x1f34201841107fe 0x1f6c41781e9104a 0x9c02388350166 0x165c2c8896c808f) (w 0x23d420187d907ee 0x7a44128401008e 0xd2023c027105e 0x1f6c25b8823095e))) (q (q (w 0xf941a84035804e 0x117401a81048167 0x12bc4998491008e 0x7a420187d91416) (w 0x2422013c0270fb6 0xdf45ee403597b2 0xfa41a84047856e 0x1e441518ad4820b)) (q (w 0x31c04a8bac83d3 0xa1c37442b5818a 0xf0a169c6f90cce 0x2b8465240b38166) (w 0xbcc1e142d58a0e 0xcce29286f885cb 0xd3e0138525191d 0x1e221b0c0270b41)))) (q (q (q (w 0xf1a1bdc5a70b46 0x2e02011c023003e 0x16943c343ab86da 0x18431e43ad8b46) (w 0xb2c1998780876b 0x14bc1b04333804e 0xf960138c8e8777 0x329a1f4c1bd114d)) (q (w 0x14bc37743eb8356 0x14bc37c440f8e7e 0x22434044118ee6 0x153c22684ea8993) (w 0x16465bf8698889b 0x165e3ba852f0df5 0x1c021bdc37b0f1d 0x224279459b8a5e))) (q (q (w 0x27522cfc3c51582 0x169c3a145a18156 0x169c3be45fb8e8e 0x169c34c46138f02) (w 0x6dc26b462d8d3a 0x1de42d387748ccb 0x14e429b88728ce3 0x169c1ac863a8a6f)) (q (w 0x1a061ec87ce8a73 0x1862344c4a10cc9 0xeb41bd46b98926 0x18cc08f862686f7) (w 0x1b9e6428b808d9f 0x3e23d0c00b118d 0x6945ce47b382da 0x1dd408f86fa8f7b)))))) (q (q (q (q (q (w 0x1f6637384f28f9b 0x9e45b884d317dd 0x1f8e0a488308fb7 0x1e923f9c8791ad1) (w 0x1e2a411ca6f0096 0x1bfa412c5250a56 0x209641286fd0a3e 0x8945ad80a901f1)) (q (w 0xec601383b09057 0xee21dbc027076d 0x9c1d943b9804e 0xd0601383408767) (w 0xcfa1a1c0270685 0x9c1a2433f804e 0x207e013881e868b 0x26fa417c027159d))) (q (q (w 0x9c3d44833804e 0xc9e01383268f53 0x30ea41ac0271641 0x9c65e4839804e) (w 0xb2e01382ca9093 0x2c8a013c0270639 0x24dc2a9858903fa 0x127c25082bb0a22)) (q (w 0x25e218ec7310ed2 0x293447d48678b1e 0x1da43aa83db12ea 0xc742c2487b8e62) (w 0x11cc4dc431d8a22 0x2843ea829890ff 0x362c37e8c57023e 0x1b8c3bb85930b1e)))) (q (q (q (w 0x90c4a6887e8fab 0x2206148810908e6 0x1ddc08f8d030fa9 0x22046c586fd0dc6) (w 0x12b425787450cb6 0x12c437185350962 0x1f5634d82910f1a 0xc7615983df0639)) (q (w 0xaec442c2a91b4d 0x1f844958507093e 0x22365b284ea910f 0x140662985010d09) (w 0x1d3432988c30de9 0x225e2c9858f1226 0x135a44dc4371461 0x3ec14b8b170946))) (q (q (w 0x225c44d88f510ba 0x6f4113854d0f7e 0x9dc0f147bf87b6 0x225e14c81f71ace) (w 0x225a44dc58f0761 0x1efc2a8847309a2 0xb143a047bf8a66 0x88c08a886f0ee6)) (q (w 0x226c1d9809b18a2 0x1d4244bc5930b1e 0x99444b870915ca 0x154426889ed160a) (w 0x198c3df8955047a 0x24425684af0962 0xdb45b284ed037a 0xf6c1e58885111a))))) (q (q (q (q (w 0x7546b347bf87c2 0x226e62f86e8911b 0xeca452c11f1ba9 0x25e434548c186da) (w 0x192c67a871b058a 0xf2c2c780090e3e 0xa440548c3895e 0xa601b81510272)) (q (w 0xa41608501076d 0xa642518283165a 0x163c4bc8bd309ae 0x128c33240378c32) (w 0x6e44be84d68273 0x4e421c84e90162 0x190457880368947 0x26c6be8c528ccb))) (q (q (w 0x163c14c82830766 0xda467c36d0272 0x190c6168c5b058a 0x13cc33288cf0372) (w 0x12c430c850b0946 0x30a01bc139095e 0xfe404985dd0066 0x69c2bd80ff10ee)) (q (w 0x84463b81950452 0x99428086f1023e 0xa6400b82c1091e 0x6e4447802909ae) (w 0x1cec347866f0276 0x1d3c32786b30c5e 0x1ac438e874b0ea2 0x2c144e48139006e)))) (q (q (q (w 0x13d42c9858f0b1a 0x198c25786190a16 0x244c47a83190962 0xf6c1e584ad1186) (w 0x151c21c83e1110e 0x2e5a014c7bf0a96 0xa60148c7d0fbe 0xde01483df0835)) (q (w 0x142401b84cf0a9d 0xa63ea802907be 0xc9a01bc509126d 0xb141dc44a38962) (w 0xe045b287d88c87 0x1a32331c4711776 0x199639d86ef121e 0x3fc08c81a918ed))) (q (q (w 0xf3418d826f0bba 0x219c4de857b18e2 0x1c0437986a5058a 0x26ec37886270cce) (w 0x4662c7858d0536 0x163c08c820f0d09 0x46658286650b26 0x1d3c34a890f0ded)) (q (w 0x190448786468d4b 0x4643dfc64f0de7 0x140427981bd0d4a 0x19cc136870e8233) (w 0xb144358740910f 0xee4605857b110e 0xdb4274825d01a6 0x377443481770232))))))) (q (q (q (w 0x12b428084d7091e 0xa5c19384af16ca 0x163c2c684b10526 0x21fc63e83f70b26) (w 0x2eec1b482e70562 0x89c2a7850b09ea 0x100c33184710aaa 0x1a2a08cc7d50052)) (q (w 0x362c5528227121e 0x1f7400780090856 0x1c7c08984f3037a 0x23ec45e82a70546) (w 0x12c464c887f18fa 0xa408c8b65095a 0xa601484150faa 0x1c6c394896119e9))) (q (w 0x117400482a30e3e 0x31f45258a4d11f6 0x12b4257858f082a 0x44e01484d90522) (w 0xadc267898b17b9 0x12bc63e8b970836 0x1198fbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(13,160630559239963965466895492805472524238919),(16,101167351849095),(17,118761685377159),(19,136354878382208),(20,136905371951218),(26,5111783787408652626005326196048072),(27,1121529912375287977),(33,516126),(35,133605428469966),(46,2951834862553510510599),(54,13825851535),(55,14362787991),(61,16912924735),(88,1026919683100868776),(89,66801121495536387415916686),(105,117660227911766),(106,117570471193471488694116358),(107,4612203964823819771933),(111,4612235521361185693756),(112,1121499123834814637),(118,1080981566971125846),(122,29922832695026112912244742),(123,9298280513373228949681),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,873793445264703622),(130,8154397743114857177230),(137,136905372704897),(140,136905372696792),(144,2089335797133173826439968242941962),(153,574474002033400409435051335854),(154,1035927981531660455),(155,8486326532155951661190),(156,1085495067505434797),(158,163355144506873211455386449088440653365314),(177,102816283967627),(178,10994736874783114616842),(180,516155),(183,102266259734699),(184,95669055742090),(185,102266125508746),(186,584369360696313373854480572554),(208,9150688575523980214422),(231,11289920813158069854226),(232,11289920815357093109778),(241,837769598330101906),(242,1089973376620331187),(243,1089971177462849682),(244,73450766964290252902662348),(249,8929070908473007734847),(252,9039877491848988205263),(260,35968457975834282608156703),(262,599232494425719926745372942378),(292,270248416591036442),(293,549472143847866410),(294,549472143847866394),(295,4169243409676597714961),(296,549471593488007194),(301,1040432681274720431),(308,562982392705753130),(322,1022428724232855659),(323,4612167936026263920666),(324,828762948696924329),(328,16980582641),(333,43435205845006),(334,58639839069355527435075730),(336,486447590205251631),(337,14497276099),(338,1026940026482188491),(341,14794739153262386675778),(342,16711868611),(346,1115157053278122909712430984547846095248736273),(352,1094477526137757831),(357,16644497536),(358,12027736546106405347334),(359,15053002578592818323462),(361,6863008519275235631130),(362,1139547611231650008),(364,1040450275608510671),(367,1035945575865450695),(368,963883583378350214),(369,1035941177416278150),(370,972895731106586825),(380,1089973376687399081),(384,120960373604491),(390,1486230763086635018),(391,1486246156249423882),(395,113263389532298),(398,76473745659177618397372530),(403,11677450286),(407,100067303014454),(409,136348032753770),(410,8412557571359201657000),(415,43985767317574),(416,43985767317518),(417,43985767284750),(418,43435675926542),(420,977399330331082806),(421,972895731106586831),(423,576527830633373751),(429,122407908650548009959440401),(430,62264291905137414871695377),(432,70376932425790),(437,76171514204273410609627340),(441,19109680895795185690677187267669344262),(442,1522279351851835410),(445,138555110064257),(452,1089988771796639890),(455,7545363418564829420328417107542066),(457,851282596369686674),(460,8929188015255713890442),(462,1026942225639604418),(464,1139547061408702637),(467,6641602578033477296143),(469,972895729227022419),(470,136355549028477),(472,531473140380483654),(473,531473140380483606),(474,1134975281120141327),(475,531473140380385302),(476,531472590289027094),(477,576527829425438775),(479,119310837670039),(488,1010189298486272970121208676377),(491,9187505488733838868674),(498,70376932425787),(500,6604465833934066016281),(501,4169428061659701846030),(509,68915671629080378624761991),(514,139102516641946),(518,463918595744325646),(519,1035941176207663182),(520,126456051982442),(521,139104597409979),(528,194620672491619),(529,194621209362531),(530,194621209395299),(531,1139547609419415733),(532,1982691),(533,132503702012077),(536,131957301854380),(550,75264635376620353927921863),(551,8597223194669492920498),(560,1135039061317509150),(561,66524279136286),(562,1026919682631073959),(563,297137347494716228791800496162),(564,891353100413998297987756130342),(565,1121528813870317752),(572,1117024664621465768),(573,1080992019110232232),(574,1117020816129196200),(575,1139544310817661106),(585,9187577554025263235241),(586,1974335),(588,1089998115900416169),(589,9187564034979104710865),(590,13429788193594314162220),(593,16173744174),(595,138554573168844),(596,131957301805228),(597,138554371711148),(612,102266997989527),(617,1139544862250991793),(618,15906513073),(625,465521977735516646012040929362),(626,4759777943804996894770),(627,6604497395415609761821),(632,851247403742085146),(637,8412526040113757872262),(639,133605428486346),(640,14362787863),(641,133604757094517),(642,616567590663134074275762970824),(651,9335169527061702738093),(652,1117027414004367540),(653,1135041812513849524),(654,1135043461982617780),(657,6862751807501150666800),(666,8929061869933241425951),(667,1438562779418960800669590602711336997122875402),(668,1116963633671839823),(671,1139531666500985019),(674,3947959048583220944913),(683,1121530463204909240),(689,1117010367815311449),(695,103366442475689),(696,136901815558313),(700,1135039609732260009),(702,1089984367172116495),(712,131949784834078),(715,1080990366620901488),(717,1135007169977966695),(719,73450582442805770187129014),(720,972895730502393991),(724,1837539574789636208),(725,14351864145614343323654),(726,465521978325794411181817249814),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,14499591230488700059682),(732,2150183021712667094620374800023562),(733,14794739135668052885538),(734,14499591248083033849922),(735,1801510777770672240),(736,120960171851915),(738,133605831139445),(739,282280554095039643588122443794),(743,3350841),(745,80273610948638),(746,914274159763382286),(747,1819525176280154224),(748,14647165200672710262850),(749,3187043),(750,14942313105852063088706),(751,15052993570294320398402),(752,69823878640316744065187990),(753,3318087),(754,73753441132027985081565363),(755,3187019),(756,3219787),(758,3318091),(762,3187027),(764,3318109),(765,1117024662808698958),(766,1089951383434608754),(769,616564265785070719723181252782),(772,307042983687456028022492430370),(773,1080944184179867760),(774,133606300901530),(776,98967590600732),(777,136355549028458),(778,80273610948714),(779,64684246495684335772295206),(780,1884387),(781,1859759),(785,136355885244595),(789,544965794837291033),(790,136355549028382),(792,98967590600720),(801,4353895519991332724758),(818,7896134305131719491634),(821,117109666349102),(824,1117024664419311718),(831,9187505490382636548290),(832,9335079443522672844994),(833,133605092352135),(836,1139543212446843053),(840,1121515614361501830),(848,73450729886136926427553966),(849,783706608773414958),(850,8486466144289054720050),(851,819735405792378934),(852,7896053243093716230278),(853,837768498281513018),(854,120960776265931),(855,1094498968694874259),(857,963869287847886934),(858,36876591452328371157786706),(859,8929066404873044705419),(860,1121530462868963497),(861,8117490733172097663130),(863,846779546229653676),(865,9334894775044343488650),(867,120960708993171),(869,1135006073687965820),(871,1035927973007777808),(872,837765191424000014),(876,564557181948496944749679534214),(878,14764679249),(882,56826413432934087280435375),(883,972895731106365619),(885,842274297401966763),(889,819702964695744536),(912,116011027513491),(921,16980263114),(968,133605160050886),(969,1026942225639678146),(970,544997684231815238),(971,2287612463763440263185),(972,3800470679781707800623),(973,1090001416717254861),(974,1089988771125354635),(975,623997044361407791257462661287),(976,842270998531358867),(977,3800308532600855978026),(978,1094478076094898346),(979,8412557569709665771688),(980,463914747386011655),(981,136353804632183),(982,136354878374007),(983,8855198355534348337206),(984,4624854911611423452702424729747624),(985,7158178969948368552070),(986,8965991420966902775942),(987,1135043461982617785),(988,118211527385238),(989,564557484327566339441213956268),(990,927838834178514986),(991,963870379573919768),(992,139104596893867),(993,1139547611231568050),(994,963850593868234838),(995,12483739711),(996,1134987379708313724),(997,8486331036855090684078),(998,8855473083357954695207),(999,1139536064882999490),(1000,120960172269722),(1001,139102114128026),(1003,1026937277300465858),(1004,8966135552100313743542),(1005,9335169528161147248822),(1006,13087752347),(1007,1802435),(1008,16980418780),(1009,76473745663680668939722921),(1010,35667554709024130031992854),(1011,1117005969500332110),(1012,1135024766056366199),(1013,1040432131183337622),(1014,9187573042176412975271),(1015,1139544862251253964),(1016,1135006074023149614),(1017,76473745663674068514472104),(1018,14315123807345938333762),(1019,16980418748),(1020,1121521666105139403),(1021,136347428249630),(1022,136351656632350),(1023,1139547611231617208),(1024,103366643761291),(1025,102816686686381),(1026,133606032556210),(1027,139100771729562),(1028,623997043402050974995499638963),(1029,73450729886136376067539078),(1030,6752183951195412414550),(1031,14430003350),(1032,132503769120943),(1033,1139547611231699122),(1034,138547123134494),(1035,1135004421198839854),(1036,1139547611231748312),(1037,9187528005075795230806),(1038,138554572283928),(1039,8855364958481843535886),(1040,12483256435),(1041,1094478076094898315),(1042,136355683680375),(1043,1135041812513890484),(1044,12483674175),(1045,532372856547274895651708911754),(1046,120960373612683),(1047,68727597850686),(1048,76473745663680668939780273),(1049,576527828351696951),(1050,72544035606954758604668942),(1051,529900600847680873207148232718),(1052,12483674158),(1053,16309330130),(1054,216198623187427342),(1055,1035937327380496551),(1056,133056343752823),(1057,126456320278555),(1058,102816619602090),(1059,16711983288),(1060,117655663566870),(1061,4464503913093844484121),(1062,133605831188693),(1063,136351858475181),(1064,4722911482202070384665),(1065,517946946456313882),(1066,123615100178952994481725446),(1067,102816686645402),(1068,8486470661088258187398),(1069,7785075503138941591650),(1070,120960037904523),(1071,8412683687543608770754),(1072,103366643761203),(1073,103366642786347),(1074,455598808982180190712047550478),(1075,4759656335617726603289),(1078,102816753819802),(1079,3947882487389488463886),(1080,120959836569735),(1081,136127569817955574348880391086603411529738),(1082,16616688715103144019930474951534026758),(1083,2170465435547780508135207559380998),(1084,124806650757288),(1085,76171514204273960297578582),(1086,797171222059466766),(1088,136905439977641),(1089,133605160050823),(1090,16376553667),(1091,1035930177266040893),(1092,4501523526773063106602),(1093,9297996783847455719596),(1094,73449032767664997121982584),(1096,1116994973847191595),(1097,35667111987164711735386134),(1098,38690090871222504912248857),(1099,2564877013768499859866442760914055223887388686),(1100,3800308532600788828174),(1101,8486340043496535490607),(1102,139104328556725),(1103,4169243409676597600270),(1104,9335079437474352136386),(1105,1117027414004408500),(1106,4353895502396998934550),(1107,4353683833214512390169),(1108,36574359754197344811474969),(1109,1089998668676251814),(1110,16980476092),(1111,120960373448851),(1112,139104060407989),(1113,76473708765686722736128212),(1114,76472970648196653763477643),(1115,1103514963975757970),(1116,132503769112745),(1117,73147908139928159322849414),(1118,1597594),(1119,282280555201983913344918634514),(1120,950324398467506198),(1122,132505916866767),(1123,842270998531358858),(1124,139104597278907),(1125,139100771688619),(1126,133605831123122),(1128,770182613738283082),(1129,102816283836459),(1130,9039481123398356893752),(1132,118211393167510),(1133,133605092835482),(1134,563012083009585200),(1135,14765605011),(1136,563012081197383710),(1138,316949224417054773988259455001),(1139,118211594215559),(1141,936862535503896711),(1142,118211594494102),(1143,1026940026482163906),(1145,68916889258322026401718422),(1146,1121521666105114818),(1147,14094540954),(1149,125359158264002),(1150,76473708765688919074701484),(1151,75264635363083714307678358),(1152,4243233079294842822703),(1155,544997684567400496),(1157,1121530463808970936),(1159,391843957598208031),(1160,2028404386284037923462673126735878),(1161,1085492868750647490),(1162,9298280542513307254996),(1163,1094477526070509718),(1164,16242221179),(1165,4169243409676329164814),(1166,64681700700886975174197262),(1167,1094477526070542490),(1168,102815948423322),(1169,4722875449006467973137),(1170,4722875449006467964945),(1173,1139547611231781084),(1174,977398780709625990),(1175,133605160050838),(1176,100065692762251),(1178,16980541628),(1179,136905573990569),(1180,819750793317179407),(1181,950327147246575638),(1182,16980541627),(1183,103915862581386),(1184,1094498968359362743),(1185,1080966725309087856),(1186,4464508405146586365969),(1187,4501275802401184669725),(1188,136903627784342),(1192,563012083009732682),(1193,134702725243050),(1194,1099011914909311159),(1195,1035930181158723707),(1196,1035925232752582790),(1197,4612194984014454849553),(1198,1085492869354627266),(1199,100067235586094),(1201,118761685926023),(1202,9335151504963860447420),(1203,1121523863249158325),(1204,626472924366137526820678467778),(1205,69521204589670402503540930),(1208,139104060121269),(1209,75264635363109006095343816),(1210,136903963369680),(1211,8486331036855090659496),(1212,4353827965996116467737),(1213,133602676686911),(1214,15906521293),(1215,9298280542513306984628),(1216,15906570445),(1217,95669055742099),(1219,116010826260627),(1220,116009685147786),(1222,136901479940246),(1223,58639839069354977142194310),(1224,1080992019110232231),(1225,623997044361407791257462669479),(1226,76473745663674070997852354),(1227,9298276039463033012434),(1228,544999334170386520),(1229,138550143057983),(1230,75264118741673954950840514),(1231,508950193568473105),(1232,8966153571994233585811),(1233,115462278439051),(1234,4353900032388126924879),(1235,1121529364296949929),(1238,139102986346675),(1239,133056343490679),(1240,8966090515553747280019),(1241,16241352734),(1242,136905573990583),(1243,4353697344013394558998),(1245,4353683833214512390166),(1246,360331405596811281),(1248,282281160218219458583758716934),(1249,810743601982406702),(1250,1135040161366630486),(1251,139104060407995),(1252,76170813101879122677645400),(1253,770149624362426382),(1254,11811659833),(1255,851243555451494426),(1257,136905506873549),(1259,16241352728),(1260,4464643538428000198681),(1261,277328795044833386145847509058),(1262,12617908281),(1263,9335169510015715664027),(1267,102816686661805),(1268,4501523527323087593546),(1269,133056343007334),(1270,136901815623856),(1271,133605830647955),(1272,819754099772031030),(1273,131955691249870),(1274,9187559540724856111273),(1275,139104060350652),(1276,14765670475),(1277,38690238463189494776291388),(1279,9335169527061367455956),(1280,8412692694742863511746),(1281,680074331736408072),(1282,8966144558747664728211),(1283,133605092638895),(1284,1139544311555875029),(1286,1139544311555612853),(1287,130305953980554),(1288,3813556050980778230162225634697355),(1289,1103448436743397464),(1290,9334894772295564476554),(1291,139100771664026),(1292,76473524199153047258488986),(1293,1135043461982617789),(1295,1089975025887764626),(1298,9335115471767922434203),(1299,1139544311555645621),(1300,1089992070465749194),(1301,828762947153215635),(1302,8929215041255417397394),(1303,8929188018558074314926),(1306,1135041812513849533),(1307,7785075503138941591602),(1308,14765211723),(1309,9335169527061703000269),(1310,5111736737223424188215072270245913),(1311,8929215041255417430220),(1312,1121523865061089449),(1313,1094477526137757862),(1315,133605831155925),(1318,9298280542513911234761),(1319,1121523315305275561),(1320,5111783787408652625982783657197736),(1321,626472924366146514227314466984),(1322,1139547609687875765),(1323,8929070911221921120426),(1324,247607957310063223079140941863),(1325,136903627743435),(1326,5111783787408652626005325860470984),(1327,55010626068268029439197215),(1328,1139531665762648237),(1329,1135041812513841332),(1330,133605830877331),(1331,8006855317920656318642),(1332,139104597278893),(1333,1089984367172657233),(1334,846779545692528779),(1335,1094478076094898330),(1336,1121529911972421813),(1337,16980312272),(1338,102816686669997),(1339,73450729886136926427529384),(1340,120960776265929),(1341,4353949574183454040134),(1342,9335174029561080512725),(1343,9187564044322335940742),(1344,9187505488733436240066),(1345,63775338521714209518870631),(1346,1089992070465708237),(1347,1094478076094881962),(1348,8966135536155247419546),(1349,1094478076094660755),(1350,139100771729578),(1351,968375087236718727),(1352,842270998262898835),(1353,1094477525197996179),(1354,1139531665762771132),(1355,106994436554917855330123818),(1356,136903225057464),(1359,9187523509178924023992),(1360,1094493471136932041),(1361,139102986313901),(1362,73450582312183234219262006),(1363,1121529913046163637),(1364,103366643761299),(1366,1121514518809747640),(1367,4501523527323087593514),(1368,752135225852944398),(1369,139100570378413),(1370,1067420189077553194),(1371,1103514961828012178),(1372,7969961822627082592394),(1374,6899906535768877908119),(1375,873796744135131270),(1376,8966135548799832473746),(1377,8486470663288824971407),(1380,133605831139506),(1381,133605831139509),(1382,8966135551548611543186),(1388,1080966169043017775),(1389,75263602093181567148851248),(1390,15369437304),(1391,128107534688406),(1392,136905573990589),(1393,134706416558269),(1397,73147908202978552159813771),(1400,1035941169831927838),(1402,131957301805233),(1403,3246879187691018330120),(1404,170158963913317241869693041469126936248326),(1406,36876591452328371157786674),(1408,508950193300037649),(1409,5301985295),(1410,13824811023),(1413,139104463233197),(1415,4722875446807444717585),(1416,9298280542513306992820),(1417,396364601467789343),(1419,1121521663957368967),(1420,113262180548635),(1421,131953878499355),(1422,563012083076890704),(1423,134156727894231),(1425,1089970077414260850),(1426,1026919682966675591),(1427,8929034876926873976946),(1428,68915929865480813361356946),(1429,990907380434223279),(1430,98967590600734),(1431,12215238719),(1432,38690238422652148045447185),(1433,9335169527061367193780),(1434,6936818046562217574567),(1436,9298262511619103187123),(1437,1135044011537260713),(1438,846779546565165203),(1439,37783101309046415134425105),(1441,102816753819818),(1442,76473487157030168680571050),(1443,76473708765660331235451051),(1445,1139527816330961034),(1446,9335169510015111635099),(1448,833262149740863630),(1450,279048158010132321621127127005903496290314),(1451,115462546604170),(1456,846777896760860839),(1457,842273747780362407),(1458,1974499),(1459,963870387493060671),(1460,1139547611231781052),(1461,8486321992267675230262),(1463,2951807840956283232270),(1464,1139544862250991788),(1465,131944684052510),(1466,927826195768303754),(1468,4722875446807444709393),(1469,131953610063935),(1470,37783396492999086156800060),(1472,972895731106365586),(1473,9187568547375361794232),(1474,9335115476166841483452),(1475,9187577558973266985127),(1476,76473708765688919074701489),(1477,139100771778736),(1478,16174071838),(1479,111612913737874),(1480,74962293209714411527602344),(1481,1139547610761617589),(1482,1139547607473193129),(1483,8892357585203820658882),(1485,1139543211641512123),(1487,130307631440010),(1488,544983389170819097),(1491,563012083009781840),(1492,8154037410059590205500),(1493,8855274857350157426731),(1495,136901480038566),(1496,9335174031208804188328),(1498,1116992769119412278),(1500,9150242661980829327447),(1501,136904768684215),(1502,4908912641489139218137072927146134),(1503,134704335896755),(1505,70428415467721786926940354),(1506,131955691233486),(1507,1103483076057931942),(1508,9298280542513306984598),(1509,8929061902373466046630),(1510,1139513522210095258),(1511,1094492918427893899),(1512,14765719633),(1514,133605092581515),(1518,120960373604556),(1520,14094123101),(1522,4612235490020875821085),(1523,1026942225639727298),(1524,463919145969901590),(1525,131957301805227),(1526,1117027411990913211),(1527,1116995524140335277),(1528,9298276039463032750258),(1530,12483518599),(1531,1116996623987441784),(1532,1002761658176755697778466242579),(1533,1116996073896149165),(1534,100067302817846),(1535,139100503318704),(1536,103366375415984),(1537,9187577552374452469943),(1538,98967590600810),(1539,846779546028318867),(1540,599232499111769452597506064552),(1541,9298194954321929101383),(1542,1026919682631098536),(1543,75264635363083714307678375),(1545,2332722233172369314840953806209030),(1546,62127843434526),(1549,1080990361251618863),(1550,1116991675178483832),(1552,1121528810917257389),(1553,136128234229114510654125435729395507666950),(1554,9187451429043555442858),(1555,103366643605651),(1556,102816619602094),(1557,16980476091),(1558,927840490828922958),(1559,8486430115490425069607),(1560,549472143847800858),(1562,117651435413527),(1564,102266326073402),(1566,481917598943272974),(1567,302093037177474016524588507191),(1568,136904768725176),(1570,517946396499173398),(1571,216198623187427345),(1572,1139547611231748280),(1573,486447588594638895),(1574,481918149437243418),(1575,837769589873303595),(1578,8485749997727039873047),(1579,1089975026223218802),(1580,9298280542510018601129),(1581,1035926881885814886),(1582,3800277003555106447374),(1584,32438747488271),(1585,32341053336695239856087057),(1586,9150620988537844391975),(1587,1094500068206264470),(1588,133606300901577),(1590,355825057190371342),(1591,391843957598109727),(1594,136904701575337),(1595,355810761995763743),(1596,516143),(1597,133055269232695),(1598,16711983320),(1599,8486321961477389803534),(1601,1094477526070567051),(1603,124806113878154),(1604,4501523500931586908202),(1605,963817602411536399),(1608,963872580610285595),(1609,117659489140822),(1610,792729753094307879),(1611,127007955009614),(1612,136905506881717),(1614,4612235490020875804698),(1615,562982392370028573),(1616,139104529907893),(1617,8412706208291061620930),(1618,1139547611231649980),(1619,463901001410535438),(1620,9335174029558261653676),(1621,1139531664621740208),(1623,11327998198126752551818059643479550248442963230754),(1624,1080981564084854831),(1625,103916131229862),(1627,4908803693395658425343438026563598),(1629,138554572234864),(1631,16913416315),(1632,138546787516518),(1633,1121515067961442473),(1634,1135007169910759478),(1635,9187568541327712297144),(1636,126458199982199),(1638,599219805427547978290001461420),(1639,133054732394574),(1640,130305953980587),(1641,68915708536079325060235432),(1642,7158165463545855164550),(1643,8412544060560386654376),(1648,55617339886177951920021518),(1649,8966158054153451397289),(1652,927844337978490958),(1653,1135039059975954544),(1654,1139547609419653304),(1656,69822624243699284918288522),(1657,1094478076094881946),(1659,1080977168656080974),(1660,1080962878159519856),(1661,594245071879327059109264850984),(1662,9003105606937009922230),(1663,1121529913448792245),(1664,9187573050425635963059),(1665,797180567908302879),(1666,1026919682966642856),(1667,133053121749022),(1668,126456051982451),(1669,16241868923),(1670,9334899280843262771371),(1671,133055269265494),(1672,927775611320393766),(1673,4169428079254035374094),(1674,1080966168439021595),(1675,16912957563),(1676,68177774903402),(1677,139103456174248),(1678,136351925100664),(1679,12483256350),(1680,1139547057851531384),(1681,139104597442741),(1682,1094498966950027442),(1686,62262557681484516899020814),(1687,62266542250263681467539470),(1688,102266796204086),(1689,1080966172666880043),(1690,1135043457754038391),(1691,16912441374),(1692,32341680449420455472889867),(1693,360630428254605757145961990680317421237181017301181628031546404487174),(1695,131953543487662),(1697,1080977165501472815),(1698,914292852065034257),(1700,138554706968699),(1701,1116994974384054330),(1702,97318457401482),(1703,4722915986900672561183),(1704,9335147007960497430700),(1705,1139544312495177909),(1706,139100771663923),(1707,1117024661198004336),(1708,126456051982360),(1709,62266542448430861970268210),(1710,1139547609419407541),(1711,9335079424828491792552),(1713,8929075414271926919334),(1715,6789212565475876470904),(1717,9335174031210213769384),(1718,133055269953655),(1719,4169175850733646520334),(1721,70126220951343373172916375),(1722,9298276039463033053394),(1725,4612194984014521950225),(1730,120960373178443),(1732,1135009369000632363),(1733,75264524637584925044097192),(1735,1080990362393010288),(1736,1090003066655006832),(1739,76473745663680668939780263),(1740,8486349051803691532462),(1742,626472622208433567911351058582),(1744,9334894775594703487126),(1745,139100771713081),(1749,72542411928684703689170991),(1750,1080994214576505000),(1751,9187582062569740214446),(1752,76171514163711325404299433),(1753,117655865213017),(1757,76171477310785264599040050),(1758,2072805),(1759,4169428079254035488785),(1760,15503065112),(1763,102816686710960),(1766,1080990368768385136),(1767,131956832059439),(1769,12483256344),(1770,4353679326865904680982),(1772,4722915986900672438303),(1774,1067478468093370536),(1775,133055269232656),(1776,1139542659402473646),(1782,8486430117690052501562),(1783,16912441368),(1784,4612194984014454841361),(1785,1135043453861437527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c6cc8c7f1135 0xa542a8882703f6 0x135c0b881a5052e 0xc9c58282910272) (w 0x362c44b457b8b26 0x164c1938501075e 0xb4c4298dec875f 0x33a41628c5a8cc7)) (q (w 0xac331880304ea 0x24fc4bb813500de 0xecc1b688f70196 0x1364440858f075e) (w 0xebe1328593064e 0x3022331c58f076d 0x1f566c5897703ee 0x1f5428083af0cc5))) (q (q (w 0x22ba1d7c4d91102 0xebc3e280d3145e 0x1f5409a806f0056 0x15ec2a684d10532) (w 0xe44e4806d160a 0x28fc196831306ce 0xf6c1f08a2905be 0x44c08c83cb07be)) (q (w 0x12b42588881064e 0x13642c9858f095e 0x22f2089c2910052 0xc141a041198fba) (w 0xd9e47d841a826b 0x309a1d7ccc70835 0xfec057801104ea 0x211c19a8221175e)))) (q (q (q (w 0x153611e8c21134e 0x1a3c3788c5d0e9d 0x198e645862e8af7 0x6423e2c8990d29) (w 0x169436547d58b26 0x90c12087dd99f2 0x9e41208a5690d3 0x184206486b9716)) (q (w 0x1d143bb8a6b10ff 0x1a6c31c87550f0a 0x21ac12087a69103 0x1cf4447cb8b172a) (w 0x59c35948978e92 0x2e2c5ca886b0482 0x1ccc34f48998eb2 0x344c19f8061060a))) (q (q (w 0x2f7219fc2c506b2 0xcfc31e84030a7e 0xedc1dc83cb06da 0x14fe2d2858f058a) (w 0x1d763bd875d111d 0x21ac12087f70f4d 0x1e9e5c58279172a 0x225c44c853f0eb9)) (q (w 0x140425b84b50b4a 0xd5c1e6813c8a7f 0xb1440f897906aa 0x1dd43a18061083e) (w 0x1df432c86370ea6 0x14fc34c872b0ec6 0x163c25b84b51102 0x243a09ec1130a66))))) (q (q (q (q (w 0xfd4040893f13ba 0xc141ba84f31346 0xee441a85f506da 0xd541ab83cd0fea) (w 0x184162881f12f2 0x18dc3a987750e86 0x1cac3b186fb0cb2 0x1364280858f0d32)) (q (w 0x141c19f863c86eb 0x163c1dc836d09d6 0x24f219fc2c50b4a 0xcfc3bd453f8a0e) (w 0x169429f87490eb2 0x44c30d84b506ea 0x4f609e84b70a02 0x6645538d6704b9))) (q (q (w 0xa5414b85330c36 0x1f2219fc1b30362 0x340088a8d0b4a 0x2c946b38c0d19f2) (w 0x9721bac1b30362 0x11ea2fac13d052a 0x1d762a883e1096a 0x4f414b81b30aa6)) (q (w 0x6642fa481f8226 0x211c1ba881f03f6 0x4f414b81130a66 0x8ac01880c0827b) (w 0x81425989ae86eb 0x131c241877e8beb 0x2de431c481f8322 0x81425a89ae90d7)))) (q (q (q (w 0x225e25a8326911f 0x226610284ad135d 0x223c37181ab103d 0x18e403083590682) (w 0x16742c788990f0a 0x81468385f50e8a 0x207e20189748beb 0xc72447c4ad1082)) (q (w 0x1da44478913082e 0x126c4ce431d8e62 0x1cc43b483651226 0x21041ed831d149a) (w 0x23ec4ba449b895a 0xc7424d887a911f 0xc7625687770a5a 0x52c4f6834d075d))) (q (q (w 0x126e5dd823d08f6 0xacc1b1881f0a35 0xf6c4da8daf0936 0xc742fa86fd096e) (w 0x7e44b9449b8966 0x1cc43b483630fae 0x7e625983db063a 0x1cc43b487cf0069)) (q (w 0x146c16880b28a37 0x12cc0fc83db12ea 0x225a059c31d0936 0x2ac437141f98356) (w 0x27b425a8c571ac6 0x17d437e823d0b3a 0x2ce0598d6c85a3 0x126e11c8bc70aa5)))))) (q (q (q (q (q (w 0x16740fc8d3f05a1 0x19431c81090f0a 0x1d1418e84b50dc6 0x3da168c69b0166) (w 0x1e6c2c540f784f2 0x1da447a897f082a 0x2c3c22e8bbb07b6 0xb4431c873103f2)) (q (w 0xc743c280b30e8a 0x17d437e858f0b3a 0x146c13c8d628a37 0x11744bf8c77022a) (w 0xb4431c81f9161e 0x163c11e84b50dc6 0x1e142fa86fd0b3a 0x2cc3a2869b063a))) (q (q (w 0x9e417c847a85a3 0x8f41d78a351532 0x126a28dc9b51776 0x146c4f68b270336) (w 0xe6c11e8987063a 0x1bf442083db136a 0x21ac371451b8bea 0x2eec22e8bc30a36)) (q (w 0x17d437e858f0e62 0x2cc3a2831d0f0a 0x2ce168884107b6 0x11bc527892d08b5) (w 0x1bf42c782ca85a3 0xd0a059c0b30bea 0x12dc3a2431d80ca 0x36c55e81a28a37)))) (q (q (q (w 0x2f1c485481f82da 0x2c057486b8472 0x12bc3c2487b8006 0x5060a084669133) (w 0x88a220c4410985 0xf1c2aa82f71322 0x226e059836088cf 0x842457c5a506c1)) (q (w 0x2eec16548c394b2 0x235e52c8192919f 0x93a2eac5d507d9 0x76c548424f98f2) (w 0x23a61e783b691c7 0x23c60ed82590731 0x58a47cc0d916e9 0xf8c4c0416383ba))) (q (q (w 0x1614265841a9207 0x882484c397120b 0x4ac168490d847e 0x41620b810485a3) (w 0xee2493c9950ffd 0x2d0c52b49298146 0xdb427a86b4925b 0x24ce2018a3e8d6b)) (q (w 0x186249ec40b1475 0x1841a0494b8896 0x4d60308134929b 0x2f724a7c2271559) (w 0x100c5cb4961893e 0x106c1a9834092db 0x26162af836092df 0x1d224c5c52d06c1))))) (q (q (q (q (w 0xf8423d49958b4a 0x26ae13e8a609353 0x15ba4dcc84106c1 0x1ec414c49bf8476) (w 0x1be23d8c9e7137e 0x259a4dfc7510a62 0x9f45b4496783fa 0x274624784910eb2)) (q (w 0x27443ac8b930d65 0x130c4e8c48f0922 0x206e22e846f1036 0x116a4eac24119fd) (w 0x121c1a2841d057a 0x12442ca8c77022a 0x31243f484ad0ea6 0x12cc39d80650486))) (q (q (w 0x1bc463d84b5064e 0x27762ce8cc90f56 0x140431788730cdd 0x1c74358874b0c9e) (w 0x277418583070796 0x31d4259873b0412 0x1eac37884b5064e 0x18ba104c59d1992)) (q (w 0xe746b587e912b6 0x1c7c256875307c2 0x12cc39d87ab0e9a 0x82466486f118f6) (w 0x131c1fb8bd0873b 0x12b43a989d10ae6 0x20642a787e909ea 0x16542c78209073a)))) (q (q (q (w 0x33243d586f118f6 0x163c40d868f01a6 0x31ec29787ab1992 0x8263a880d30de2) (w 0x167419384ad1961 0x332425a8cc90412 0x1d642ad84888413 0x12ec12e8b7102a6)) (q (w 0x10740ec850b021a 0x424553875113a2 0x156c1b0439d81a6 0x34c13a839c8ae7) (w 0xde5238036873b 0x1d6427a855b01bd 0x99412182790aa2 0x1d4413b86b308de))) (q (q (w 0x325a2cec39d01a6 0x6943a8862f12b6 0x90c62482990eb2 0x22ba38ec59d08de) (w 0x2d9c10487e98ab6 0x1bc4280820e9037 0x97411381bd0412 0x141c26987c10532)) (q (w 0x34c3a8881b0eb2 0x1c74359859d0976 0xe7625a8b67073a 0x169c2cec20906c1) (w 0x1d442ad839d0eae 0x2d9a38ec75900f6 0x6945f747c1896a 0x54c025819102e2))))))) (q (q (q (q (q (q (w 0x229c0de8a8d04be 0x824378864f045a 0x1b5c06982790eae 0x1204127481b8d1e) (w 0x12060d58361098e 0x12cc39d80651035 0xe7425a86d70d1e 0x1b5a1cec71d0f82)) (q (w 0x1bc408f891d0cc6 0xd8238ec6d716ce 0x27141b047c18ab2 0x8242d287c0923b) (w 0x1d3c1ce875516ce 0x272c52b495b8e3a 0x1d645c582791a7e 0x18bc33181ab12b6))) (q (q (w 0xe7436b8b670976 0x1c7638e874f01a6 0x24b24adc09103cd 0x15ec0c8839d02a6) (w 0x34c13c871d16ce 0x1b5c31781ab0cc6 0x27165a3892c8af7 0x47c3a7839d1239)) (q (w 0x1b5c5b382090de2 0x185c2bd87590b4a 0x89c5b382090de2 0x14443eb457b8e3a) (w 0x167230bc41b0b12 0x1d5a2cec7510abe 0x34c2bd85a7027a 0x1c76146868e8af7)))) (q (q (q (w 0x1c742ce491d8de2 0x23922bdc6f10af6 0x1f6c3ab84f50b4e 0x193c1ce874f0976) (w 0x1d5448e87e90eb2 0x1bc410487510af6 0x1fa43ac853f01a6 0x34c3aa87510412)) (q (w 0x104a069c57b123a 0x2ca40d1439d891e 0x15ee0868ca88a7f 0x9ee13d89530b0d) (w 0x11aa2cec0d31925 0x1d5a235c90b104e 0x206a378c5a30226 0x167436b8b670cc6))) (q (q (w 0x167606987530522 0x198e46483e709dd 0x1b5e12f83e709e5 0x12c43a88b670ae5) (w 0x16743ac86f10412 0x1afa069c0d30ea6 0x7640868b651a4a 0x167640a869c8413)) (q (w 0x64c0ca8bab15b1 0xc3618d830c8de3 0xc0a38ec5a306c1 0xc0e20b87cf082a) (w 0x1d0a3f4c56106c1 0x18440ac6e1096e 0x206e34c863700be 0x100c47d83e106f5))))) (q (q (q (q (w 0x29ca413c7650e5a 0xdec1a988e58796 0x272e1858612923b 0x6940398da3018d) (w 0x89437d49d18322 0x232404d80a10c46 0x182c06e89d111d6 0x100c1f988df07da)) (q (w 0x272c3a184b70dc2 0x1440208305123a 0x19dc1a9803b019e 0x1a6431b865906f6) (w 0x2bda475c5931036 0x69c5c580ff044e 0x272e0d280730352 0x32c4eec40307e5))) (q (q (w 0x272e4e5819093c3 0x24d41f686b50f09 0x1dd43be840309fe 0x1af44e586e1096a) (w 0x1ad613c83050ec6 0x136411b81a11269 0x99c0de81cf0442 0x1c4c618825104ca)) (q (w 0x2843a986fb0d6a 0x196433b809b0146 0x1a6418289e10c6e 0x9ac61841a18b96) (w 0x172e3dd86e0839f 0x1c4c13c89d11716 0x1bec07f8177039e 0x2514113822d045e)))) (q (q (q (w 0x1cac2d881a110e6 0x19dc3b287630d7a 0xc6c31b86590f0e 0x87a0d0c30513c2) (w 0x6cc0cd8cf9135a 0x9941fb8ab30532 0x38c07286fb0dc2 0x1c4113822d0322)) (q (w 0x27406180c500e6 0xd5c3a146b58126 0x1b8402984b719f6 0x1c4a3ddc19100ea) (w 0x13c65c5829909e2 0x8bc04b87bb034a 0x21cc4a280c3044e 0x1ad40d0809f005e))) (q (q (w 0x19dc3b186bd0e56 0xc6c31b86590f0e 0x239434c830513c2 0x164c40d837b06a6) (w 0x686475858d0b1e 0x69403a80550f75 0x89c117809709e2 0xbc4a280c70186)) (q (w 0x172c389409f813e 0xa540bb81cf0322 0x13c437d80ff034a 0x1af4113822d045e) (w 0x184a063c7650ec6 0x73e2c683230916 0x1cac4a280c710e5 0x1d2063c7630d7a)))))) (q (q (q (q (q (w 0x3fc43a80e302f2 0x8c411780b5016e 0x69c1ab8814816b 0x25404b80ff0fea) (w 0x1af439580730192 0x14c07140b78ec6 0x1fd424e817b012e 0x1d0c3be83570916)) (q (w 0x5ee3b1872b096e 0x1b840c881a9016d 0x73c06380b502f6 0x27c2d885ab0c0e) (w 0x100c20d83cb0d6a 0xd4c3b186bd0e56 0x1e1c1d6837b0cee 0x206c34c86370cb2))) (q (q (w 0x97a04fc58d0b26 0x9e446483f10c46 0x32c58d80b58806 0x23ac0d0809e816f) (w 0x1bea04fc37b016e 0x6f4451862b0f4a 0x31e3c38a8d12a6 0x5ee1f68b8f07e1)) (q (w 0x1294113856f19f1 0x1e1447785430a1e 0x31b420f8753087a 0x12d43a18775106a) (w 0x34cc24386e1096e 0x13d424780c70efa 0x1d9439685890b16 0x31e1e581530f0e)))) (q (q (q (w 0xb2448882890df5 0x1dd43be8c6d02b2 0x1cac25b84b50e86 0x5660de813b0ec6) (w 0x9340ac8d330dc1 0x9e4140871319f2 0x31c132829304fe 0x2dc1a984030836)) (q (w 0x111a0acc6990cb2 0x87c04d81150a6e 0x14da0d0c58f0442 0x68422186fb0142) (w 0x1dd43be833d090a 0x1b8425b84b50e86 0x1c4c12681bd1a66 0x1cac132829304f2))) (q (q (w 0x163c2c687630d7a 0x64c37041a18636 0x73e0d281150336 0x1cb459481fb09a5) (w 0x1a845c4422f8eca 0x37843708d330463 0x87c1118089045e 0x21ca117c29906f6)) (q (w 0x1cac11680a1123a 0xc6c33b87630d7a 0x19643c3809f02b2 0x206c1bd86990c6e) (w 0x21ca144c58d0b1e 0x1cac117822711ca 0xc6c1a987630d7a 0x206c05b81590342))))) (q (q (q (q (w 0x19643c3858d0b1e 0x1bec34c86370cee 0xeb61bd809f0512 0x45422284850c25) (w 0x1af43958537075a 0x56418d86770ec6 0x18dc32c8787013e 0x16342c7881b06f6)) (q (w 0xcf43a143ad8eea 0x12143708449096e 0x89408a877d1a66 0x54c54683ad0136) (w 0x163c40d809f02b2 0xa2437d837b0b1a 0x73c14c43ad8eea 0x188c49a4215842a))) (q (q (w 0x12dc0d18ac3087b 0x1e943e78d9c888f 0x1b8425c8d3311b2 0x54c3b2872d088e) (w 0x28c1e78872888f 0x89c10b84470ea6 0x8541178297046e 0x1cac14486fb075a)) (q (w 0x68418d87630d7a 0x206c05b809f02b2 0xdec2c6858f0b26 0x18dc33b86590f0e) (w 0x10f41f642158d32 0x1b846998a8d0806 0xc140d08215096a 0x1e1c05b867702b2)))) (q (q (q (w 0x16342c786370cb2 0x54c34c881b06f6 0x58430940b7813e 0x106c06382790e26) (w 0x27c05b803f0806 0x163c2c6835306f6 0x27e32c86991036 0x2de04b838d01c9)) (q (w 0x25e418c82e90bba 0xf2c47a80a30766 0x175c4ba841b0ea6 0x1d8c39585650806) (w 0x163c1a987650e5a 0x14404f85330cb2 0x1a6433b80cf0c6e 0xc409f8074818f))) (q (q (w 0x9c404b8cfb056a 0x1cac07480e504de 0x1b820acc7630d7a 0x1df441a815f096a) (w 0xecc1b683ed0ff2 0x106c3a983cb0146 0x1041a9876512ea 0x1bea0d0c0cf00a2)) (q (w 0x1d448781a513da 0x1df203ac0bb017a 0x1d0c25b86e102be 0x28c03a815906aa) (w 0x3ec1f389630ea6 0x9745548261037a 0x9b447d871305ce 0x105407480e504ca)))))))) (q (q (q (q (q (q (q (w 0x31c3c481a107ee 0x19642c787650e5a 0x1040a9803b013e 0x33c40d863700a2) (w 0xa62020c6990cee 0xba44bc40759a7e 0xc6433f40bb85e2 0x2f61a987650e5a)) (q (w 0x30c1d98071016d 0x2f42ee8097079a 0x25d43a980a30176 0x1cac3c485d70806) (w 0x18dc2c783530ec6 0x27c29986590cee 0x28c06140c78d32 0x25d420d87530796))) (q (q (w 0x28c1e680c28343 0x3241b6894e842b 0x89c50140c9872a 0x1e12117caad078a) (w 0x8bc1c083e709c6 0x8543a980c90716 0x1c4c0d0841511f6 0x1c4132826d0ace)) (q (w 0xfe404b80e501ce 0xd4c3b2872d0193 0x19dc31b858f0b1a 0x1dd2144c6990cb2) (w 0x24c23685b30592 0x89c47d80c30aaa 0x26c0ac887300e2 0x25d41ed83c707ee)))) (q (q (q (w 0x1cb435e875307a6 0x19dc31b83530eca 0x177c02085330cb2 0x31b415e82ab0bee) (w 0xa242de85f106be 0x1d8c395809f018e 0x6820acc81b0d32 0x89c2aa846d11f6)) (q (w 0x1cb406180c10796 0x38a0d0c0a30eca 0x68403880e50ada 0xb1c41a85ab0126) (w 0xd7c19d8c6d02b2 0x1cac2de87f50be2 0x18dc1a987630d7a 0x206c02086590cee))) (q (q (w 0x27c06382890d32 0x686447875282b3 0x1cb4144c2e70176 0x1dd2155c3530eca) (w 0x12cc3c2877d13d2 0x84c37d42f19542 0x9743c281bd0f4a 0x121c0908153083e)) (q (w 0x12dc3be86e10916 0x163c2c687630e56 0x28c25987750b26 0x23ec38982f10ea6) (w 0x24c132826d04e2 0x3940748743012a 0xc8c1aa80bd11ea 0x56418c8321064a))))) (q (q (q (q (w 0x1d9439680c70556 0x18dc34c858f0b1a 0x10404f86590cee 0x9d46618cf8818f) (w 0x3a613089210526 0x23d447d877d11a2 0x1cb418c8323017a 0x25c10a40bd8eca)) (q (w 0x17cc2d585d9005e 0x2be407541598bde 0xc403980710322 0x1b841fc8097042a) (w 0x12d42d485df0efa 0xd14163883510aa 0x2ec0ac835f0676 0x163c3b186bd0e56))) (q (q (w 0x10429986590c6e 0x32c05e8677019a 0x206c04f858d0b26 0x1060638b1b0d32) (w 0x137c039c41f0ef9 0xb2442a85df09fa 0x1e1448a846d0eea 0xaf41e1879106da)) (q (w 0x1d8c35e872b068a 0x1e12075c2e70f12 0x2a843be87751112 0x1d0a0acc58d0966) (w 0x3a40a9815901d6 0xf6c20188fb07fe 0x2f4020875312ea 0x1cb406380cb1636)))) (q (q (q (w 0x163c2c683530eca 0x27c33b86991036 0x1ce03984428083 0xc341af85e90be1) (w 0x1cc3ba40bd8636 0x1e1448a845d08da 0x24a43a940738b1e 0xcf40398381018f)) (q (w 0xffc1b682e7017a 0xfcc1fa841511f6 0x1cb406580cf13c2 0x19dc34c858f0eca) (w 0x104182809f0cb2 0x236c1b680c680e7 0xf3445f40bd87ea 0x163c05188670772))) (q (q (w 0x18645dd87d8818f 0x31c3a981e918d2 0xc3419e80bd07ce 0x163c3b287630e56) (w 0xc6c18286590d32 0x136417382b30562 0xcfc35086fa818f 0x155414c837508da)) (q (w 0x1d4c1e6822719f6 0x8bc06180c10e26 0x994136826f07ce 0x39c05e807100a6) (w 0x24c04e833d01ca 0x100c063830d0f12 0x196433b86370b1e 0xb9c34c831b060a)))))) (q (q (q (q (q (w 0xf841a9841b07ee 0x11b453d877480e3 0xc3c48a833d08ba 0xacc18d8403061a) (w 0x163c038878507c2 0xd4c20d80730082 0xd9a038c09f07c2 0x1d9439688670796)) (q (w 0x1d9439681a10d32 0x27c32c8353067a 0x10418680710082 0xd5c06485d880e3) (w 0x1d9439687630e56 0x19dc2c7858d06a6 0x274144835e813b 0x17b42f385d70bde))) (q (q (w 0xd4c3b2872d0bd6 0x14cc32c86370b1e 0x1cc020831b013e 0xb9c47d409d8d32) (w 0xfdc072809713b6 0x1cb43b1872b12ea 0xc6c04f86590eca 0x18dc33b805100e6)) (q (w 0x1041a9809d00e2 0x2dc1e683b2812f 0x1d4c05180bb13b6 0x163c3b1872b012e) (w 0x1cc020831b0cb2 0x27403880510d32 0x1df2039c6370cee 0x1c402080730616)))) (q (q (q (w 0x7f41104041813a 0x4943b2833519f2 0x1cb44c7407184ee 0xdea039c071025a) (w 0x2d8459e4097847a 0x8dc6038cf8813b 0x1ec205bc125013a 0x2dc305804b166a)) (q (w 0x1d94096807100e6 0xb2a039c22300e3 0x9e404b40b7847a 0x1df205dc073016e) (w 0x1e1425a8d91130a 0x285a05ec071122e 0x2f404b8b291422 0x1cb405d822503a6))) (q (q (w 0x5b400580710eca 0x164c05b409780e6 0x1cca039c073012e 0x604490831713be) (w 0x2ccc25b8cf9094a 0xdec5c582790476 0x2ca403989170596 0x1d9403881d303b6)) (q (w 0x1ce038898d0e5a 0x23f204bcb891b75 0x1cc11240bb913a 0x8ec67c407180e2) (w 0x9dc12e4073846e 0x1c410b807302ce 0x9c13c837a80e7 0x11429f4027896a))))) (q (q (q (q (w 0x98412e87650e5a 0x7c04b81a2817b 0x86c25a80bd157e 0x9743d281bd03a6) (w 0x1c439688e3004e 0x262430c8940804f 0x25e0b68a43025e 0x2afc12c80ab0731)) (q (w 0x12dc0ce821f03b6 0x1cb4013816d012e 0x182a013c07300e2 0x33e2054c0a90156) (w 0x494607809d0402 0x1cb455f860b043e 0x1cc01389e700e2 0x15c412981a2813b))) (q (q (w 0x87c0e983351652 0x2740028025003e 0x1c43b2872d13ce 0x2bf204ec02700e6) (w 0x1dd46c8877d0abe 0x13d410f81bd0f0a 0x21ea05ec0731486 0x154c2a882ff12e6)) (q (w 0x1c43b284b5017a 0x1c60398027013a 0x279c607895319f1 0x2740b68071024a) (w 0x26ba013c073004e 0x160c25540718702 0x8b431d4073830e 0xf6c1c4409d8c3a)))) (q (q (q (w 0xa9c60189b5056e 0x13440cc8d3e817b 0x300442283db122a 0x298c45b839b04ea) (w 0x2f611e8987017a 0xfaa061c5270165 0x29c1dc40c780be 0x1e14014878a8193)) (q (w 0x10a067c5a50b46 0x2e843c540e5851a 0x1d5432d896f07c2 0xdb41bf83830576) (w 0x184398876907e2 0x100c46f83050d36 0x4340558b4481d3 0x271c2548beb0f72))) (q (q (w 0x2b41e340eb97ea 0x169c3c58bbb02b3 0x17f406d8d0b06c2 0xbf417980b301d6) (w 0x2e5c3c282bb0836 0x100c398837711de 0x233c37e40eb8ed2 0xfca0cec59301ca)) (q (w 0x18e40ce80eb026a 0xaec20d835305fa 0x1d14398876911de 0x3ae1bb869b0806) (w 0x31d425c81470345 0x2c8c022804b0aaa 0x37414a82810526 0x22c44ff83f311be))))))) (q (q (q (q (q (q (w 0x260419489c70b16 0x1cc43b48b970836 0x21ca022c403056e 0x284116899f0616) (w 0x169c33c82cb0dfa 0x24f432d877f0f0a 0x1141e583db0f16 0x1cbc36083190c72)) (q (w 0x11634d87450ece 0x100c1f688df01d5 0x13418b4135808a 0x3aa09ac135008a) (w 0x18e409a83f101d2 0x1162018745008a 0x2c06c872116ad 0x4ac6b982d081d3))) (q (q (w 0xc2f08c750296 0x8f46a6817d1a0a 0x6dc0dc8b2281d7 0xfd41de8034826b) (w 0x25fc23b8aeb07e6 0x22400f8abf0092 0x68c12a81dd0e72 0xa0c0ee8b110296)) (q (w 0x2c409282230962 0x2f842bb419d908e 0x68613280270b4a 0x2bc036834d12e9) (w 0x6840ce4201803e 0x94c12a8cbf0402 0x2e2c14c803514c6 0x269c527814b08ee)))) (q (q (q (w 0x74c0ed81dd020e 0x13d45dd8217108e 0x29b40344035936a 0x29d44f3827702fa) (w 0x7c0e980350162 0x7c3488217108e 0x30c1b0401f83b6 0xacc17f8808806b)) (q (w 0x74c0ee8b1108f6 0x3ec15680ae80d3 0x269c6c5419d83b6 0x2cc29487528343) (w 0x154a100c3610986 0x8565318389072e 0x8be32f85590cb5 0x68a137c5290165))) (q (q (w 0x1b7a138cb290dd6 0x1a425986d51662 0x164c0ee899b18b2 0x31e431281a50dc2) (w 0xfb41968af48513 0xa2420182ab8b16 0x19ac1c4854d01ee 0x211c138859318f2)) (q (w 0x85c10d80090042 0x67405581dd03a6 0x23dc601428983b6 0x2e2c14c8b3904aa) (w 0x31e433583890512 0x9c405581dd0b26 0x6740048021108e 0x76c0e982170436))))) (q (q (q (q (w 0x11dc47d83f08513 0x359c4bf821504aa 0x14cc0708b8b0532 0x85c00488470156) (w 0x7740ce81db03a6 0x18f44cf8748855b 0x33dc10042d18f12 0xdca100c5a5133e)) (q (w 0xedc1d9815f057e 0x1cac3a1877d04de 0x3c43c287630ea6 0x8046ef836084df) (w 0x644168826f0b4a 0xd7434b4201997e 0x80434c869f0c42 0xca418c841b0796))) (q (q (w 0x23ec1f68bdd060a 0x1a4259846d160a 0x25fc10a8c5908ba 0x2ac2a680170136) (w 0x841388289064e 0x6740ed81d30012 0x211c0d281dd0436 0xaaa100c2ad042e)) (q (w 0x80449a8403116e 0x2ac0ee854d03b6 0x3de15680f7033a 0x6763eb8a8114f9) (w 0x2ba100c40b1355 0x11ac0d0421587ae 0x12c40ee81d30522 0x2b8c42e41a1842e)))) (q (q (q (w 0x52c2aa8551042a 0x7c40f81830162 0x76c0ee80db131e 0x3dc007800303a6) (w 0x2ce200fc217108e 0x60e19385930cd6 0x85c0c183db0aa5 0x3ac06d8a168307)) (q (w 0x211c0e981dd0852 0xc05781831716 0x85c00f81db01ee 0x7e0d0801f0972) (w 0x16242a388ab0971 0xc10a83bf080e 0x293c25c40eb801e 0x211c0e984a50162))) (q (q (w 0x85c0d0801f0316 0x60c5f588008307 0x211c00f818b01d6 0x76c10d80f70342) (w 0x60e2c5821703ba 0x1f3a137c80101ed 0x9bc12c88b508ee 0x77407585550306)) (q (w 0x3dc007821b03b6 0x7c0c58217108e 0xef44d140eb8342 0x7c0c589f48307) (w 0x74c10b8b110342 0x2002075c1dd01d6 0x3ac058826f82d6 0x85c42380f703a6)))))) (q (q (q (q (q (w 0xcac0c1879c81d7 0xc5718553042a 0x298a0c1c847001e 0x8545278553116a) (w 0xc42e83f10972 0x60c0e98847001e 0x7c0c580eb04aa 0x76c10b80f70342)) (q (w 0xf7c676401f83ba 0x60e348855281d7 0xebc531834b015d 0x7c00181830d22) (w 0x85c0ee81db01ee 0x12cc034421583a6 0x2c4410a82990296 0x85c00f81a103ba))) (q (q (w 0x100c30b421583a6 0x76c10a82790d22 0x7c07b800f0006 0x2c4207bc217108e) (w 0x1e7a10ac23f08e6 0x8fc10a82230bc2 0x3dc0e981dd0162 0x9c668b8360842b)) (q (w 0xa26387855d0ef5 0x14cc11e8add19ad 0x50c3f18bca8557 0xbc6582883c855b) (w 0x303211fc23f19c5 0x1bea186c14510da 0xbb4260430f895a 0x3941b042e985d2)))) (q (q (q (w 0x279c5b18c2c85db 0x10c14786d5024a 0xb2c1ed88ce8637 0x1a8c4e1887b028e) (w 0x94021828f0b26 0x97413b84b70643 0x86418d8087108a 0xc6e10d82630436)) (q (w 0x95c10d87a10641 0xc8613a831b04ee 0x315c6028b7d17ed 0x49404b89930d96) (w 0x9d41908027025e 0x1254132827904ee 0xa7204bc31b0432 0xa640cb86d3184e))) (q (q (w 0x86c10c831b012e 0xb2a04bc043051e 0xb2a0cbc593175e 0x65a10cc59301ee) (w 0x30e204bc219012e 0x25e04b882902d2 0xa3404b8bfd0d99 0x1b3204bc043051e)) (q (w 0x1bbc146828f096e 0xcd20cbc043051a 0x88c11089e7024a 0x12dc39e80b70433) (w 0xa762c98197012e 0xc6e0cb85930595 0x20fc4e380210209 0x12cc4908a5112b2))))) (q (q (q (q (w 0x41611e8a75020e 0x41c53a8dad1a0a 0x368410a4321847a 0x8844bd81d30642) (w 0x1b6c18d823d0446 0x1254147829d0daa 0x25e0218197012e 0x5a404b8c391051)) (q (w 0x1d2406f8740812f 0x345c13284b70e86 0x359c0d88ab30532 0x23fc09284f503f6) (w 0x8f429982230442 0x2f9434641978596 0x13d406f429d837a 0x1d0414e8baf181e))) (q (q (w 0x345c3a4866d04ca 0x8f40d88ab30532 0xa763a187070596 0x345c061809706c1) (w 0x1cfc61685130a16 0x8f40978125181e 0x1d7218dc29d0596 0x6cc594849b03f6)) (q (w 0x22438d823d108e 0x2302190c2cb175e 0x1cec1e584eb0a5a 0xa0c49387ff0a0e) (w 0x1cfc6598d630c32 0xc6c19084b50532 0x8f4423871b053a 0x65e0cb809b0596)))) (q (q (q (w 0xa763ac89fb0ea1 0x26e20cbc4b7032d 0xa0c3488d9712ae 0x41c0a388cf07b6) (w 0x12cc09b8d9912ee 0x86c01282cb047a 0xc6e28384d2826f 0x16440bd841515b5)) (q (w 0x318c33a43218d32 0xc861908be50c3e 0x17c1b084411079 0x1c4431486870922) (w 0xc8e19087130e1e 0x362431e87970d3d 0x10545fa87d0864b 0x2efc4da81831806))) (q (q (w 0x211c2598323054e 0x2240de82cb047a 0xc6c68b8323864a 0x27b40d28d3f1796) (w 0x4dc1658baf047a 0x2eac1284329864e 0x345c1918ad91a2a 0x1fe44384323837a)) (q (w 0x141c3ff8183082a 0xb2c11e88470646 0x8f41948d630112 0xc9c09b82cb175e) (w 0x63c63086f0826f 0x18a46238686831f 0x2eac68a82488647 0x6940c74249831e))))))))) (q (q (q (q (q (q (q (q (w 0xc9c124826513da 0x88c11081bd022a 0xca6165823d026e 0xca4191cad90645) (w 0x8f41118115064e 0x34b209bc1370596 0xca66a18707160a 0x25c0cb8327026e)) (q (w 0x65e178868c826f 0xbc667c85a71839 0x45419382490645 0x9941118221037a) (w 0x88c09281430532 0x65a124c23b012e 0x312c31a41979a86 0xc140c781ab097a))) (q (q (w 0x4c02b88f50672 0x1064348887b0646 0x15fc085810707b6 0xa645c38a410b02) (w 0x50c0958147064e 0x25c08a81250252 0x15e12481370476 0xaec3488bf50fa5)) (q (w 0x22140858619006e 0x1ffc17f846f0a0e 0x356c38340379892 0x52c14c8265006e) (w 0x2f2c0de80891892 0x16341248057175e 0x15e11d8109026e 0x2ebc5e58089006d)))) (q (q (q (w 0xde11d81090446 0x19dc38989470d31 0xc9c14c8d3304ca 0x1d0c01b81250286) (w 0x4dc2c6809700ae 0x50c44540378476 0x15e11d81070212 0xc942d283210e25)) (q (w 0xc9c2a88bbf0b1a 0x27b42b881a50296 0x42408380970506 0x88c5d78089037a) (w 0x8ec01b813700ae 0x4a64ca8742806f 0x63e1938891049d 0x169c31d869d096e))) (q (q (w 0x17c58d88648493 0x184c193815d0c5a 0x9243898637096e 0x25c11d80370bf6) (w 0x106a01bc1370b1a 0xb43eb83c10606 0x233427987530796 0x18644ec80c50182)) (q (w 0x12cc040807f08f2 0x1d8c10284d90b8e 0x1d9439686590f0e 0x19c2016c09b037a) (w 0x2a4259803b0242 0x122203fc72b0ec6 0x137415a848d063e 0x1d4c1e78ba106de))))) (q (q (q (q (w 0xb43c281cd00fe 0x6f408a82250136 0x9440ca822703de 0x6940d482991862) (w 0x163433b8b1b0322 0x1c4c35e86130b1e 0x34cc3c3872b0ec6 0xa041bd865900be)) (q (w 0xc9c67c863702ee 0x18ea016c37b1bc2 0x12dc01685a7031e 0x4dc04b85fb0c5a) (w 0x139c5d7402d806e 0x1c4c6d5878880ff 0xa0441889ec8153 0x2a46f08cf91812))) (q (q (w 0x12dc25983270efa 0x8f401b80970e86 0x2ec460440a9805a 0xca411e8de10966) (w 0xb401b8097064e 0x6a62898d228183 0x12dc11e8ab3185a 0xb601680370182)) (q (w 0x27545d782ff1321 0x64201bc1d51932 0x6ac34f805f1b12 0x4a431e84b7064e) (w 0x4dc05485a5005a 0x168c365402d812e 0x12bc01640a9983a 0x33e067878c8183)))) (q (q (q (w 0x22e42c584a11859 0x100c6188bff04ca 0x2c645828d2f034a 0x57414882cb0b1a) (w 0x25c193802d0e82 0x1d1a09bc0c10e0e 0x1d020eac2cb0b46 0x1d243368b19050e)) (q (w 0x1c1c04b8327026e 0xb601684b10182 0x36643508c5900d1 0x1b62034c23d13da) (w 0x3dc10f8125025a 0x8f442389e70432 0xb2c25b85fa8183 0x22b2096c02d0182))) (q (q (w 0x1ab41f641378302 0x285c4ef84030742 0x9e409b8a8d0f4a 0xdec6f0823b05e2) (w 0x8c45c541378596 0x9e46f084b3026e 0xb416585fb06f6 0x11544c84137825a)) (q (w 0x2ebc07b822283df 0x2f22118c23d0433 0x92611e879f08a6 0x6140be8105032d) (w 0x3dc1248da11716 0x8f404b812d064e 0xb409b8231022a 0x1afc13c8992820b)))))) (q (q (q (q (q (w 0x200c0cb84b31852 0x25c0968327020a 0x4dc1188115047a 0x21c4634105805a) (w 0x1fb41ed869110f6 0x77416088030442 0x4dc11e8231020a 0x1a42082c02d025a)) (q (w 0x12c45b284ad1342 0xa4410a822107f6 0x308411887ed108e 0x4b611e802d020a) (w 0x13ec13a88111851 0x30841fd812d134e 0xb411e88470462 0x12bc0ea412d820a))) (q (q (w 0x1d2209bc105025a 0x4de0828137095e 0x9e445c87f719a5 0x414016842b026e) (w 0x6d45c58136832f 0x4de082802d032e 0x41458584af1859 0x4de09b823b046e)) (q (w 0x4dc25781d50e91 0x2a3209bc12d020a 0x2fc45f681979a1a 0x2d9461484ed119a) (w 0x4b409b81dd0962 0x162a016c02d020a 0x77413e84a10dae 0x238c0bf8c26825b)))) (q (q (q (w 0x75643c8804826f 0x77448f817f061a 0x25020fec1fd028a 0x309c07c80fd054e) (w 0x321c4a042498f4a 0x2c471808b026e 0x8940fe8a6e850f 0x202a0fec1dd0442)) (q (w 0x7f44f7861b08b2 0x7740028287044a 0x290445a880c83bb 0xaec1eb8adf0b42) (w 0x2a541f941fd8752 0x3dc0fe4287880e 0x146449a41db83b6 0x32fc202825f03a6))) (q (q (w 0xcec01641fd94de 0x76c45d800311e2 0x22f4202828703fa 0x29bc12f8cbf1232) (w 0x29e449941db84c2 0x7f615d840311ea 0x842143ccbf1232 0x166441e81a51b46)) (q (w 0x101c54243038b2a 0x2f741cd8a3e861b 0x26b40f3431f9476 0xfcc390804f142a) (w 0x4345a2432187e2 0x1afc0fd8a568653 0x2e5a195c3290b12 0x36c2fe433991de))))) (q (q (q (q (w 0xcfe1488cbe867b 0x1f3c51d8a010ba9 0xac415989328697 0x246465f834b069b) (w 0xc9c4d980650e62 0xb1419f85990962 0x27ac2578ccf1a1e 0xd3465f434b895a)) (q (w 0xc7c482434d895e 0x24641a5834d0f9e 0xcfc2578cbf0e62 0x28ec42f8bdc8697) (w 0x100c19c434d8f9e 0xd3415882b30673 0x1cc41a584af067e 0x196a19fccbf1232))) (q (q (w 0x100c65f434b8142 0x8b446a87da869b 0x275c22e846d0f16 0x10a42ca858d08b6) (w 0x81419f8d0b197e 0x45408f89eb05ae 0x32fc685834b0606 0xb5c02f863885af)) (q (w 0x32fc25b804485af 0x166416b83270607 0x2fac19484a88697 0x8141a580d286af) (w 0xd7625b89328697 0xb5c19382b1197e 0xacc1a583a90b32 0xd2e25b832685af)))) (q (q (q (w 0x1cc42c682870595 0xb5c37e82b30562 0xa1c47785a0850f 0x1cc448c82d70dfa) (w 0x271a143c69b0562 0xa1c3e7833f06ae 0x342c3988cbf1232 0x26cc4cf863885af)) (q (w 0x2a145148ccf060a 0xcfc3c282d7056e 0x32fc48c82870f9e 0x271c65f435f8e62) (w 0x9e419543679a16 0xb5c1b384a502e2 0x246414387cf0006 0xb5e65f8d0b0e62))) (q (q (w 0xd7a195c1990f4d 0x1e6a16bc2d70606 0x4144e3833b008a 0x246414387cf067e) (w 0x342c16b8731197e 0x4144b482ca820b 0x246439882870f9e 0x163416b8cbf067e)) (q (w 0xa1e36185fc820b 0xc8216bc0d90679 0x285c0c582870806 0x342c08282d7197e) (w 0xa1c02789dc850f 0x41416b8cbf142e 0x188c3f742879a16 0x1245a88223003e))))))) (q (q (q (q (q (q (w 0x100c180885d07e6 0x22d41318125096e 0x246465f86b702da 0xc9c08282d7067e) (w 0x7e6858599050e 0x27ac16280c91365 0x343c1b68595096a 0x22c48686fd0d8e)) (q (w 0x97c13e8bcd1646 0x16641438327197e 0x333c2fe83f10122 0x342c08282d7003e) (w 0x2445e6837f0a32 0x32fc00f85fd07e2 0xa1e685810505ae 0x146414387d303f9))) (q (q (w 0x1b1c1bf87311232 0x17f41f88091179a 0x32fc08282d7003e 0x1e6c2c241fd9a16) (w 0xcfc65f81fd0fde 0x7c2fe8d0b0d8e 0x259200fc34d020a 0xc9a082c2b30a22)) (q (w 0x2c36141fd8336 0xb5e18f8908850f 0x342a181c3770671 0x33c218fccbf04f2) (w 0xa1c25c8c0501b6 0x15ec0cd814303b6 0x8c419d829113da 0x32fc2c6802d0596)))) (q (q (q (w 0x7c2af87291a16 0x256c1f841db863e 0x12c447e428784be 0xa1c06d81710ae2) (w 0x271c52b81811bba 0x18d44918cce850f 0x2e2c3be81a5096e 0x7ec0ff86bf1022)) (q (w 0x23242478287021a 0x246465f858d138e 0x7c2af81db063e 0x7e65f84031a16) (w 0x76e3a88db30765 0x2da143c41507e5 0x208c12440b78b1a 0x238c09b81708493))) (q (q (w 0x250430c80fd025e 0x303209bc01f1312 0x11642768a890872 0x5fc12b8a430256) (w 0x7c16082210492 0x2fb41438554863f 0x51c00f82c10492 0x186427688cd14ee)) (q (w 0x4dc0b6804f063e 0xb0412482571486 0x4dc0b1801f0442 0x7c1608a430442) (w 0x10dc6ee4137816e 0x7560ea8c0c82c7 0x1862124c46d0f9d 0x7c6248813089e))))) (q (q (q (q (w 0x2de05b81371a2e 0xb2a09bc27f1aa5 0x301205bc0b70b1a 0x62c3f881b30ab6) (w 0x18542ad87c8863f 0xcf624a8b7a8643 0xc9a19fc52b0be9 0x141c275434d92be)) (q (w 0x826258820886bf 0x1e8a1b3c00510b1 0xae408243758516 0xe2e1518ab8820b) (w 0x1e6a1cbc16910dd 0x20b41804337866e 0xcce2c783328603 0x23e21d0c2471755))) (q (q (w 0x14c406443ad8016 0xf06151896a877f 0x2e121e7c2a31785 0x2cfc04b43d38fee) (w 0xfae147819087bf 0x1412202c28f0329 0xa34108440b8566 0xa3e1478796851b)) (q (w 0x129a21ec0f10b71 0xa7c1b9435786ae 0x1fe2ae807e853f 0x23ea1b9cc7d14b9) (w 0x9f44e242a38546 0x1106434837a84fb 0x102a082c2af0209 0x8e452942af8572)))) (q (q (q (w 0x9f6086827c8473 0x13d42a0822d0cbd 0x37cc1d9836d09de 0x29c00f858d0f1e) (w 0x27e416842b98b2a 0x12cc2aa88f50802 0x13cc30c844b16ca 0x36c06c83210012)) (q (w 0x102e68b801f0ee2 0x1b2c3eb846f1815 0xf2c64c85550836 0xdf41f38b130772) (w 0x1654401840b06da 0x36419080a70012 0x7c3b88d1701b6 0x12b43c4440b8572))) (q (q (w 0x47c1278cc0888f 0x54c0b383270c7a 0x2c5c637827704ba 0xc842cc840b044e) (w 0x1dc468b80db01b2 0xf3411a42b98572 0x17fc30085dd0b9e 0x84c22281ed084a)) (q (w 0x12dc193811f18de 0x1dcc18c82c50e82 0x142409d846f0576 0x154c602845d08ee) (w 0xf2c1758c990aaa 0x13642cc8b130772 0x165405388490012 0x14cc3af87610752)))))) (q (q (q (q (q (w 0x351431a4235803e 0x32ec47a840107da 0x12cc2568c750e82 0x13cc538861910f2) (w 0x24401823506da 0x345c06d80d90642 0x7c15c855b0ec2 0x32ec1278634846b)) (q (w 0xc9c08f8773095a 0x9dc12e815302ce 0x8d41138b1718de 0x36c06c83210b32) (w 0x345c15c855b0ec2 0xbae2818850846b 0x16340ed865706da 0x1e041d4801f0b2a))) (q (q (w 0x8b432b41db814e 0x156c11a878103b6 0x331437c41db8572 0xae625a88c6846b) (w 0xc9c14781ab088d 0x18f40a98599096a 0x2dc11a81db04c6 0x17c31e440b9a2e)) (q (w 0x1664193811f080a 0x1dec68b826302a6 0x2dc11a81db0816 0xee425b8c0a884b) (w 0x1864279836d084a 0x7c05385950816 0x1dca205c0b7046a 0x93c08f8cbb095a)))) (q (q (q (w 0x156c31a805f080a 0x234c05b82350816 0x2dc11a81db1a2e 0x10962cc889703b7) (w 0x165425b86430e81 0x1dcc00f84f306da 0x156c05384250c32 0xc9c05b82350816)) (q (w 0xefa0edc59903b6 0x281c00f440b858a 0xe7c1ed851c884b 0x353419089531106) (w 0xe0427780db01b2 0x34c2128d17003e 0x231a223c0b703b6 0x7c46d8263009e))) (q (q (w 0xa62027c4251a2e 0xe7c1ed8bed0f6e 0x36422383211106 0x13bc68b804f01b6) (w 0x2dc0ed80d30702 0x163444a404f803e 0x13c69b41db8b2a 0x1e042ad878e809f)) (q (w 0x111e2378618884b 0x35ac30c8a690925 0x1f8400f88130a0e 0x47c4254449809e) (w 0x9e4331825e8897 0x12d442786be889f 0x186428380b71716 0x13c13c801f089e))))) (q (q (q (q (w 0x11540be8c8688ab 0x2a3413c825f0096 0x1bc015417d809e 0x2e2c158814d05be) (w 0x2c940cf81270952 0x2e7c35f84b1096e 0x271c07c818102c6 0x13cc36b89ef054e)) (q (w 0x12c3fb80b702fa 0x143c546827904be 0x7c02783a9089e 0x49e201804e8097) (w 0x8b400f858d05d5 0x49c2248d1d1ba6 0x24ec05b804b1a62 0x29c09384490ac6))) (q (q (w 0x2dc0258d311a3e 0x12cc5ee404b8752 0x5f62168444824f 0x1afc175c84f1005) (w 0x186423f8bed096a 0x34c1c084ef1592 0x13c00f80b70096 0x372224c533085b)) (q (w 0x160418083f1010e 0x13fc54a8126889f 0x113c20181278702 0x186422484570792) (w 0x13c1c08ac909de 0x7c05b804b01a6 0x1f0c2168d1c8893 0x12c069804f0702)))) (q (q (q (w 0x12e224801f016e 0x100c5ee82d71265 0xb419d8533127a 0x1f7c3f08bdd0606) (w 0x24f4016833b0806 0x1864096404f8a66 0x167205bc2790a2e 0x994096c58d128e)) (q (w 0x73406742d78596 0xec43d8121163e 0x107c276878c8243 0x4840ba848f0542) (w 0x164c1938401044a 0x1c643b787370f06 0x48608a81bd0806 0x4820baca3d0eb1))) (q (q (w 0x9440ca80a90a3a 0x1e5c06881a51802 0x2c0c31e826b04ce 0x362416b812d0b3a) (w 0x163401685790e32 0x1dec33e8593064e 0x168c1ff84ad0c32 0x486165840306f6)) (q (w 0x16216bc58d1569 0x166130818901b6 0x168c32f858f02e9 0x1684137810282eb) (w 0x22e4054841502ea 0xaec1bd802d0676 0x1ce420083ff0ee2 0x40e20182cb0b46)))))))) (q (q (q (q (q (w 0x6260dc847509ad 0x40c03982770d96 0x12b40908c2901d2 0x1dc439c82bb12ba) (w 0xffc016833b0b46 0xb2c201837b0802 0x2fdc03981888207 0x16844d2875680e7)) (q (w 0x16422e816b01f2 0xaec2c7802d09ae 0x1db44ae840107fe 0xdec0db84150e6a) (w 0xa7a02cc4030596 0x21fc05183b906aa 0xf1400b8757058a 0xf9c06d821701f6))) (q (q (w 0xb5c130825d02be 0x167431d80590302 0x2a420a842b0cba 0x1e2c20f80731172) (w 0x30a4074851d12aa 0xc9c2c7802d0676 0x1e043b586c50b26 0x18643bc82e712ba)) (q (w 0xffc3b682bb095a 0xdec08187350802 0x4b200bc2cb0806 0x5c38b889104da) (w 0x100c081878f0cf6 0x100c1bd84b10596 0x1b744bc40178596 0x1662c782c510fe)))) (q (q (q (w 0x33c0de836d09c9 0x30a4565897702f6 0x1d5c1b38c1d046e 0x18643c084b10676) (w 0x167431d877900b2 0x12b401680170cba 0x3352039c2cb06f6 0x8ec2bc885d151e)) (q (w 0x11f409c807281f3 0x106c47783d901f2 0x1d5c1b387350eda 0x167431d877900b2) (w 0xdec25680170cba 0x1ce016833b0596 0x1064081c3770781 0x1d5c039891306d2))) (q (q (w 0xcec256877900b2 0x1db41bd8017005a 0xb2c2ce865d0e6a 0x30f440b40738c76) (w 0x12b41bd4121834a 0x40c0ba412d8596 0xb419d8b970566 0x6262d187390ee2)) (q (w 0x13fc150841f019d 0xf645c8832d091e 0x5d420c857911de 0x1ce43b8802d0676) (w 0xdec09681890ef6 0x1cc2d18719002e 0xdec25d81210596 0xb2c03985a30e32))))) (q (q (w 0x48425888388243 0x168c1bd863d00c2 0x1e0c165802d00e6 0x1a7c16580730b46) (w 0x48616580730b46 0x11f461481390151 0x23bc1ec84b101f2 0x4840ba841906ce)) (w 0x1dc439c812d0312 0xcec1bd80730b46 0x1ce00b82cb005a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(11,16644808887),(13,160630559239963965466895492805472524238919),(15,1982587),(16,101167351849095),(17,118761685377159),(19,1080966727188471920),(20,136905371951218),(22,1499214),(26,1089941486755962942),(27,9187573055373639606453),(32,131950053294161),(33,516126),(34,1139543761061789810),(35,133605428469966),(37,1458299),(39,1139543762806431865),(43,1135009372961054887),(44,544732608943671028531037675537),(46,2951834862553510510599),(52,623997044287575755876807925934),(54,13825851535),(55,14362787991),(56,1035946125956661367),(57,16913465527),(58,1080967277011443886),(61,16912924735),(63,75262384527007905401266205),(75,639039),(78,136343267500048),(79,1117024657641177169),(84,9298276004824792498305),(88,1026919683100868776),(89,16241320050),(90,139104865443994),(91,76473708761179821822107821),(93,76473708765688919074742444),(94,76171514204266813673922743),(96,136901748514991),(97,16241320039),(99,4169428061659701960721),(100,4353823459647710224415),(103,138554706501746),(105,14362787926),(106,117570471193471488694116358),(107,4612203964823819771933),(111,4612235521361185693756),(112,1121499123834814637),(114,516151),(116,113262248444051),(117,139104932765880),(118,1080981566971125846),(122,29922832695026112912244742),(123,1121499123834839191),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,8486475169637701632200),(130,139104932765884),(137,16712081537),(140,1597626),(147,9335147003014842867900),(148,1135039061318180942),(153,574474002033400409435051335854),(154,1090003613055852658),(155,139104530333877),(158,9187442421844166434945),(160,297137347494716231541116469282),(172,7969961822626277113990),(177,130304208887976),(178,10994736874783114616842),(180,516155),(183,102266259734699),(184,95669055742090),(185,102266125508746),(189,120960373440658),(190,531481387657347110),(193,9187577528181639495814),(199,614074480956168128339365847057),(203,1139514072368562350),(206,626472924366146538418315321538),(208,9187564019034172579991),(212,139104932987061),(231,8855234384331366973454),(232,11289920815357093109778),(234,8965928365623847772328),(237,4538444041465041969177),(238,133603213631635),(241,837769598330101906),(242,1089973376620331187),(243,1089971177462849682),(244,73450766964290252902662348),(247,1080992017096958119),(249,8929070908473007734847),(252,1040393640490704913),(254,97317986746414),(256,139101979762861),(260,133606837543093),(262,599232494425719926745372942378),(266,76171514141193877023252652),(268,1121499123901980838),(279,138554706452504),(280,136901748514982),(282,138550679920694),(284,76473745650164369345388712),(287,9187573050422951600297),(292,76473745618639724729835714),(293,549472143847866410),(294,549472143847866394),(295,508932599234945041),(296,549471593488007194),(301,1040432681274720431),(308,562982392705753130),(312,1135009369269649470),(317,1139540460647653546),(318,76473708765659781815255213),(322,1022428724232855659),(323,14564278426),(324,1135033562417815654),(326,4353683833213707083798),(327,216198623455862801),(328,16980582641),(333,43435205845006),(334,623986462054097027013448220732),(336,486447590205251631),(337,1026942225572618440),(338,1026940026482188491),(341,1121496924610199720),(342,42041886280970012701146392644845707433),(343,9187573055373639868629),(346,1115157053278122909712430984547846095248736273),(348,1040434330206421130),(352,1094477526137757831),(357,16644497536),(358,12027736546106405347334),(359,15053002578592818323462),(360,9298239990318202699807),(361,6863008519275235631130),(362,1139547611231650008),(364,1040450275608510671),(367,1035945575865450695),(368,963883583378350214),(369,1035941177416278150),(370,972895731106586825),(372,576522881958748231),(373,1116995524140351661),(374,70376932425783),(376,9150666023438097121409),(380,1089973376687399081),(384,14765670539),(385,76473450448207750006145218),(390,1139543760994689229),(391,127005807738934),(395,113263389532298),(397,9335174031211018813617),(398,360331405596942367),(399,9297969758401065222267),(400,1134987379708313723),(401,1080966169043001382),(402,9297996750854186991663),(403,11677450286),(404,9335142475223409205418),(405,76473745659147929032974507),(407,100067303014454),(409,16643973226),(410,8412557571359201657000),(411,133056813514957),(412,76473450448207750073254082),(414,12214730815),(415,16241319991),(416,43985767317518),(417,43985767284750),(418,43435675926542),(420,977399330331082806),(421,13892042798),(422,12215238702),(423,576527830633373751),(427,8929305125891811532982),(429,122407908650548009959440401),(430,9335142490068829700271),(431,1139547611231699154),(432,70376932425790),(437,76171514204273410609627340),(441,623997044361407791259610415304),(442,463901001410535466),(445,138555110064257),(452,1089988771796639890),(453,972895730300936330),(455,7545363418564829420328417107542066),(457,851282596369686674),(459,481917598876090382),(460,8929188015255713890442),(462,139104597008493),(464,1080896349450657835),(467,6641602578033477296143),(469,972895729227022419),(470,113262248255635),(471,9187568538578396356792),(472,531473140380483654),(473,531473140380483606),(474,1134975281120141327),(475,531473140380385302),(476,531472590289027094),(477,576527829425438775),(479,391858252256043039),(480,8486475169637500305608),(487,8597218685024632193230),(488,1010189298486272970121208676377),(489,1139540461520175292),(491,9187505488733838868674),(495,4612194984013381107729),(498,70376932425787),(500,6604465833934066016281),(501,216198623455862798),(509,68915671629080378624761991),(514,211692274780987406),(517,3800421137437027655711),(518,463918595744325646),(519,1035941176207663182),(520,126456051982442),(521,139104597409979),(528,194620672491619),(529,194621209362531),(530,138555109105784),(531,1139547609419415733),(532,1982691),(533,132503702012077),(536,131957301854380),(542,262473513392659557448776220682),(544,1135039059909247105),(547,136904835883177),(549,36573806464468972835561497),(550,75264635376620353927921863),(560,1135039061317509150),(561,66524279136286),(562,1026919682631073959),(563,616566683599771424286001520790),(564,891353100413998297987756130342),(573,1080992019110232232),(576,2596440617272787531677230591893521),(586,1974335),(588,1089998115900416169),(589,1121515066753458342),(593,16173744174),(596,131957301805228),(612,102266997989527),(617,1139544862250991793),(618,15906513073),(639,133605428486346),(640,14362787863),(652,1117027414004367540),(653,133052651946062),(654,1135043461982617780),(657,6862751807501150666800),(666,8929061869933241425951),(668,1116963633671839823),(674,3947959048583220944913),(683,1121530463204909240),(696,136901815558313),(697,576529479699882046),(701,1139547611030061237),(702,1089984367172116495),(712,131949784834078),(715,1080990366620901488),(717,1135007169977966695),(718,138555109154846),(719,73450582442805770187129014),(726,465521978325794411181817249814),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,14499591230488700059682),(733,14794739135668052885538),(735,1801510777770672240),(736,120960171851915),(738,133605831139445),(745,80273610948638),(749,3187043),(750,14942313105852063088706),(753,3318087),(754,73753441132027985081565363),(764,3318109),(765,1117024662808698958),(769,616564265785070719723181252782),(772,307042983687456028022492430370),(773,1080944184179867760),(774,133606300901530),(776,98967590600732),(777,136355549028458),(780,1884387),(781,1859759),(785,136355885244595),(790,136355549028382),(792,98967590600720),(818,7896134305131719491634),(824,1117024664419311718),(832,9335079443522672844994),(833,133605092352135),(836,1139543212446843053),(840,1121515614361501830),(850,8486466144289054720050),(851,819735405792378934),(852,7896053243093716230278),(853,837768498281513018),(855,1094498968694874259),(857,963869287847886934),(860,1121530462868963497),(861,8117490733172097663130),(863,846779546229653676),(867,120960708993171),(869,1135006073687965820),(871,1035927973007777808),(872,837765191424000014),(875,8966135554847280685234),(882,56826413432934087280435375),(883,972895731106365619),(888,8855274858999290576910),(889,819702964695744536),(910,563017031751745598),(968,133605160050886),(969,1026942225639678146),(970,544997684231815238),(971,2287612463763440263185),(972,3800470679781707800623),(979,76473745659147929032982703),(980,463914747386011655),(981,136353804632183),(982,136354878374007),(983,8855198355534348337206),(985,7158178969948368552070),(986,8965991420966902775942),(988,118211527385238),(990,927838834178514986),(991,963870379573919768),(992,576529479699947582),(994,69515522271830138377453582),(995,12483739711),(997,8486331036855090684078),(998,8855473083357954695207),(999,1139536064882999490),(1002,580990743364321294),(1003,1026937277300465858),(1005,9335169528161147248822),(1006,9298239976027773534337),(1007,1802435),(1008,16980418780),(1010,35667554709024130031992854),(1011,1117005969500332110),(1012,576525631207489595),(1013,1040432131183337622),(1014,9187573042176412975271),(1015,1139544862251253964),(1017,76473745663674068514472104),(1019,16980418748),(1021,136347428249630),(1022,136351656632350),(1023,1139547611231617208),(1025,102816686686381),(1027,139100771729562),(1031,14430003350),(1033,1139547611231699122),(1036,1139547611231748312),(1037,16107044879),(1038,138554572283928),(1040,12483256435),(1042,136355683680375),(1043,1080985421167468656),(1044,12483674175),(1045,532372856547274895651708911754),(1047,68727597850686),(1048,76473745663680668939780273),(1049,576527828351696951),(1051,529900600847680873207148232718),(1052,12483674158),(1053,16309330130),(1054,216198623187427342),(1056,133056343752823),(1057,126456320278555),(1058,102816619602090),(1060,117655663566870),(1061,4464503913093844484121),(1062,133605831188693),(1063,136351858475181),(1065,517946946456313882),(1067,102816686645402),(1069,7785075503138941591650),(1070,120960037904523),(1072,103366643761203),(1073,103366642786347),(1077,9187564043223428407462),(1081,136127569817955574348880391086603411529738),(1082,16616688715103144019930474951534026758),(1083,2170465435547780508135207559380998),(1085,14362534027),(1086,797171222059466766),(1087,3800421136337515831313),(1088,8929305122044192079986),(1089,133605160050823),(1090,16376553667),(1091,1035930177266040893),(1094,73449032767664997121982584),(1095,9187505487633857446082),(1096,1116994973847191595),(1097,35667111987164711735386134),(1099,15502655534),(1100,133054799429744),(1101,1089941486756053054),(1103,4169243409676597600270),(1104,9335079437474352136386),(1105,1117027414004408500),(1106,4353895502396998934550),(1107,4353683833214512390169),(1108,36574359754197344811474969),(1109,1089998668676251814),(1110,16980476092),(1111,563017031550378046),(1113,76473708765686722736128212),(1115,1103514963975757970),(1116,132503769112745),(1121,160629893875422822442727869808710179446806),(1122,132505916866767),(1124,139104597278907),(1125,139100771688619),(1126,133605831123122),(1127,127557845835904),(1131,16616688739867687978143596720387612686),(1132,118211393167510),(1133,133605092835482),(1134,563012083009585200),(1135,14765605011),(1136,563012081197383710),(1139,118211594215559),(1140,4464643538427194843158),(1142,118211594494102),(1143,1026940026482163906),(1145,68916889258322026401718422),(1146,1121521666105114818),(1147,14094540954),(1149,125359158264002),(1150,76473708765688919074701484),(1152,4243233079294842822703),(1153,9150652531333597339848),(1155,544997684567400496),(1157,1121530463808970936),(1159,391843957598208031),(1160,2028404386284037923462673126735878),(1161,1085492868750647490),(1165,4169243409676329164814),(1168,102815948423322),(1170,4722875449006467964945),(1173,1139547611231781084),(1174,8929070911222122463402),(1175,133605160050838),(1176,100065692762251),(1177,9335142490068829716684),(1178,16980541628),(1179,136905573990569),(1180,819750793317179407),(1182,1139547061408899277),(1183,103915862581386),(1184,1094498968359362743),(1185,1080966725309087856),(1187,4501275802401184669725),(1188,136903627784342),(1189,1908963),(1190,360331405865246737),(1192,563012083009732682),(1193,134702725243050),(1197,1089987120515678387),(1200,9335137999114122969294),(1201,118761685926023),(1203,136904768463029),(1204,626472924366137526820678467778),(1206,9335137994166052225218),(1208,139104060121269),(1210,136903963369680),(1211,8486331036855090659496),(1212,4353827965996116467737),(1214,15906521293),(1215,9298280542513306984628),(1216,15906570445),(1217,95669055742099),(1219,116010826260627),(1220,116009685147786),(1221,576527829425643582),(1224,1080992019110232231),(1225,623997044361407791257462669479),(1227,9298276039463033012434),(1228,544999334170386520),(1229,138550143057983),(1230,75264118741673954950840514),(1231,508950193568473105),(1236,9187559540726467076264),(1238,139102986346675),(1240,8966090515553747280019),(1242,136905573990583),(1243,4353697344013394558998),(1244,8929260077246053302334),(1245,4353683833214512390166),(1246,360331405596811281),(1247,117659958960234),(1248,282281160218219458583758716934),(1251,139104060407995),(1252,76170813101879122677645400),(1254,11811659833),(1255,851243555451494426),(1257,136905506873549),(1258,136905507012789),(1270,136901815623856),(1271,133605830647955),(1272,819754099772031030),(1273,131955691249870),(1275,139104060350652),(1279,9335169527061367455956),(1282,8966144558747664728211),(1284,1139544311555875029),(1286,1139544311555612853),(1287,130305953980554),(1289,1103448436743397464),(1291,139100771664026),(1292,76473524199153047258488986),(1293,1135043461982617789),(1295,1089975025887764626),(1298,9335115471767922434203),(1299,1139544311555645621),(1300,1089992070465749194),(1301,828762947153215635),(1302,8929215041255417397394),(1306,1135041812513849533),(1307,7785075503138941591602),(1308,14765211723),(1309,9335169527061703000269),(1311,8929215041255417430220),(1312,1121523865061089449),(1315,133605831155925),(1318,9298280542513911234761),(1322,1139547609687875765),(1323,8929070911221921120426),(1324,247607957310063223079140941863),(1325,136903627743435),(1327,55010626068268029439197215),(1329,1135041812513841332),(1330,133605830877331),(1331,8006855317920656318642),(1332,139104597278893),(1343,9187564044322335940742),(1345,63775338521714209518870631),(1347,1094478076094881962),(1349,1094478076094660755),(1350,139100771729578),(1353,1094477525197996179),(1354,1139531665762771132),(1355,106994436554917855330123818),(1356,136903225057464),(1359,9187523509178924023992),(1361,139102986313901),(1362,73450582312183234219262006),(1363,1121529913046163637),(1364,103366643761299),(1366,1121514518809747640),(1367,4501523527323087593514),(1368,752135225852944398),(1369,139100570378413),(1371,1103514961828012178),(1376,8966135548799832473746),(1380,133605831139506),(1381,133605831139509),(1382,8966135551548611543186),(1388,1080966169043017775),(1390,15369437304),(1392,136905573990589),(1400,1035941169831927838),(1408,508950193300037649),(1409,5301985295),(1410,13824811023),(1413,139104463233197),(1415,4722875446807444717585),(1416,9298280542513306992820),(1417,396364601467789343),(1419,1121521663957368967),(1421,131953878499355),(1422,563012083076890704),(1423,134156727894231),(1425,1089970077414260850),(1428,68915929865480813361356946),(1429,990907380434223279),(1430,98967590600734),(1431,12215238719),(1437,1135044011537260713),(1441,102816753819818),(1445,1139527816330961034),(1446,9335169510015111635099),(1450,279048158010132321621127127005903496290314),(1451,115462546604170),(1457,842273747780362407),(1458,1974499),(1460,1139547611231781052),(1461,8486321992267675230262),(1463,2951807840956283232270),(1464,1139544862250991788),(1465,131944684052510),(1468,4722875446807444709393),(1472,972895731106365586),(1473,9187568547375361794232),(1475,9187577558973266985127),(1476,76473708765688919074701489),(1477,139100771778736),(1478,16174071838),(1482,1139547607473193129),(1483,8892357585203820658882),(1485,1139543211641512123),(1488,544983389170819097),(1491,563012083009781840),(1492,8154037410059590205500),(1495,136901480038566),(1498,1116992769119412278),(1500,9150242661980829327447),(1501,136904768684215),(1502,4908912641489139218137072927146134),(1503,134704335896755),(1506,131955691233486),(1509,8929061902373466046630),(1511,1094492918427893899),(1514,133605092581515),(1518,120960373604556),(1523,1026942225639727298),(1524,463919145969901590),(1528,9298276039463032750258),(1530,12483518599),(1532,1002761658176755697778466242579),(1533,1116996073896149165),(1534,100067302817846),(1535,139100503318704),(1538,98967590600810),(1540,599232499111769452597506064552),(1541,9298194954321929101383),(1542,1026919682631098536),(1543,75264635363083714307678375),(1545,2332722233172369314840953806209030),(1546,62127843434526),(1549,1080990361251618863),(1552,1121528810917257389),(1553,136128234229114510654125435729395507666950),(1554,9187451429043555442858),(1555,103366643605651),(1556,102816619602094),(1557,16980476091),(1559,8486430115490425069607),(1560,549472143847800858),(1562,117651435413527),(1564,102266326073402),(1566,481917598943272974),(1567,302093037177474016524588507191),(1568,136904768725176),(1570,517946396499173398),(1572,1139547611231748280),(1574,481918149437243418),(1575,837769589873303595),(1578,8485749997727039873047),(1582,3800277003555106447374),(1586,9150620988537844391975),(1587,1094500068206264470),(1588,133606300901577),(1591,391843957598109727),(1594,136904701575337),(1595,355810761995763743),(1596,516143),(1601,1094477526070567051),(1604,4501523500931586908202),(1608,963872580610285595),(1610,792729753094307879),(1612,136905506881717),(1614,4612235490020875804698),(1615,562982392370028573),(1616,139104529907893),(1617,8412706208291061620930),(1618,1139547611231649980),(1619,463901001410535438),(1621,1139531664621740208),(1623,11327998198126752551818059643479550248442963230754),(1627,4908803693395658425343438026563598),(1629,138554572234864),(1636,126458199982199),(1638,599219805427547978290001461420),(1640,130305953980587),(1648,55617339886177951920021518),(1653,1135039059975954544),(1657,1094478076094881946),(1660,1080962878159519856),(1661,594245071879327059109264850984),(1662,9003105606937009922230),(1664,9187573050425635963059),(1665,797180567908302879),(1668,126456051982451),(1672,927775611320393766),(1673,4169428079254035374094),(1674,1080966168439021595),(1675,16912957563),(1676,68177774903402),(1677,139103456174248),(1680,1139547057851531384),(1681,139104597442741),(1688,102266796204086),(1689,1080966172666880043),(1690,1135043457754038391),(1691,16912441374),(1692,32341680449420455472889867),(1693,360630428254605757145961990680317421237181017301181628031546404487174),(1695,131953543487662),(1700,138554706968699),(1701,1116994974384054330),(1703,4722915986900672561183),(1704,9335147007960497430700),(1706,139100771663923),(1707,1117024661198004336),(1708,126456051982360),(1710,1139547609419407541),(1711,9335079424828491792552),(1713,8929075414271926919334),(1715,6789212565475876470904),(1719,4169175850733646520334),(1722,9298276039463033053394),(1725,4612194984014521950225),(1730,120960373178443),(1732,1135009369000632363),(1735,1080990362393010288),(1739,76473745663680668939780263),(1744,9334894775594703487126),(1750,1080994214576505000),(1751,9187582062569740214446),(1752,76171514163711325404299433),(1758,2072805),(1759,4169428079254035488785),(1760,15503065112),(1763,102816686710960),(1766,1080990368768385136),(1767,131956832059439),(1769,12483256344),(1770,4353679326865904680982),(1772,4722915986900672438303),(1776,1139542659402473646),(1783,16912441368),(1784,4612194984014454841361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577220 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc546850f03a9 0x127c4b083350606 0xcec25680b71172 0x9e43ef87e1005a) (w 0x36400b89c71192 0x2f7205bc073016a 0x58c1008a8d0c46 0xb2c016833b05e2)) (q (w 0x1cc00b89c71192 0x20ac51640f9816e 0x1454422850f19a2 0xcec6f081d316c6) (w 0x271c46487df005a 0x2e2c1608b888243 0x48407c823b0202 0x2d406d80d9016e))) (q (q (w 0x5c03987df04f2 0x3d40be80fe816f 0x7140e682c90b62 0x3c40aa824d0686) (w 0x2b6468a829b080a 0xd4c01d8c7700ca 0x106c0808115064e 0x2ac1328d6305f2)) (q (w 0x19c42c48045077a 0x126428c8389177a 0xb2c2c9858f0b1a 0x8ec09d81090fbe) (w 0x5c05b817b13e6 0xee016833b00e6 0xc8c41e8d150499 0x1624193826500ca)))) (q (q (q (w 0x6f43118115024a 0x163401682210446 0x5ec11d82cb0b26 0x1160398017016e) (w 0x1614055c32d0fdd 0x2fd410f83f30c46 0xe0402280af004a 0x1cc00b817b0076)) (q (w 0x27a01dc23b016e 0x19441e8341097e 0x8ec4c34045864e 0x49402240af8076) (w 0x21c046821d022a 0x237c18280af07e2 0x164c016823b0076 0x27a01dc0170596))) (q (q (w 0x21c51540458a72 0x27fa04fc01707e2 0x27c1c3837f141e 0x237c005802d0676) (w 0xc5a04fc073002e 0xa4c008858b094a 0x2c46f809f046e 0x5c3f0802d0676)) (q (w 0x18da04fc03b00e6 0x1d5a057c63b0b4e 0x12d433882c501da 0x89408a86f11072) (w 0x188c28c838110f6 0x164c11b8293126a 0x27cc05b80730596 0xcda076c02d0676))))) (q (q (q (q (w 0x188c506898114ce 0x24d430c82f10952 0x63c69084b51566 0x1cc16585930b4e) (w 0x26b40e7821e81eb 0x146453440f997fe 0x1d4c1c080f905e2 0x164c32c87871742)) (q (w 0xdb403980170596 0x3d4690858a81f3 0xec07680f90b4e 0x26f419d817b13e6) (w 0xc141f980dd00c2 0xb402280af129a 0x2dc03980170596 0x299451d403b813e))) (q (q (w 0x1d5a04fc17b17ba 0x1de4181805980b2 0x13c49e865d0c76 0x27c3ef87e10596) (w 0x2dc01d84ad0c32 0xb419d801700e6 0x18ec02c877881db 0xb1432a40598cba)) (q (w 0x313207acba10762 0x1c2445c815d04ca 0x3d43a88c910d66 0xf8c17f868900b2) (w 0x2e5c48983270796 0x283402383810962 0x186404f836d01da 0xcec05b803b095a)))) (q (q (q (w 0xb2c2c9858f005a 0x5c03987df0fc2 0xf2c57883b08077 0xe041b68b970d1e) (w 0x1864027809f008e 0x2dc34e862d095a 0x1cc3f087df0076 0xcec165858f002e)) (q (w 0x168c31d4017805a 0x35bc193403b8c7a 0x13e6898708808f 0x16631880611659) (w 0x1ce38b85a30e31 0x27e13c87f71abd 0x2de33d85a70ced 0x3b638985a70e2d))) (q (q (w 0x64c60481150431 0xa6419381a51062 0x5c11e82811566 0x3d6083810d0b26) (w 0xb434f8dbf0c79 0x10ec07a80f98b4a 0x51c5ca8bca81eb 0x15543ff86310296)) (q (w 0x18744bc83cb1aba 0x8f40168359182a 0x6ea090c0170b1e 0x36841fd81430d52) (w 0x2b7410c8b8b04f2 0x4b600b823d0a66 0x42400b823d0559 0xb14090840c8273)))))) (q (q (q (q (q (w 0x66c0dd4121805a 0x8f410c8b8b0286 0x48407c4175802e 0x2ac419340f581ea) (w 0x8cc1e680c481f3 0x3fc04985cd0bba 0x14c02a88750b6e 0x8fc192832682fb)) (q (w 0x7ac3658b3b096a 0x1e403b803102fa 0x7e44de82c7057e 0x1a7c31e80a306b2) (w 0x1b243b7877b0cbe 0x14cc01682050e6e 0x3d42d28593002e 0x1ffc06e82868313))) (q (q (w 0x88c5e581df10f6 0xea400b823d175e 0x66e0928326831f 0x164c08a84650326) (w 0xd6451c8340838b 0x37420a846f0c66 0x77c43d87ff1892 0x2ebc1118bcb1ace)) (q (w 0x2b74016812d038a 0xea400b823d0a66 0x11bc6248498838b 0x4b45968695039b) (w 0x7320e7c017047a 0x66a0e6c017047a 0xc140e2818f0356 0xb40e68633133e)))) (q (q (q (w 0xea40e7812d0b26 0x7161558016831f 0x12d46f0418f831e 0x5c0c781090472) (w 0x4e60e68138831f 0x62607a818f0311 0x5c11e8ab10431 0x6945b48cb70b26)) (q (w 0x2acc14c83271b5a 0x41c08685930502 0x62600b823d0312 0x7b42d983d10189) (w 0x344133824d0386 0x3e204ac0950146 0x25438c8219096a 0xc402a805102fa))) (q (q (w 0xb1c15f807900ee 0x28c1ac81f9137a 0x1dec32f869f0c7a 0x62439b86c90ede) (w 0x14cc016820501ea 0x164c2c68017047a 0x30402340518b4a 0x8f410c81150b26)) (q (w 0x6144564047802e 0x4b41408b8b012b 0x28e00b823d0eb2 0x1a7a07ac2f703dd) (w 0x11c10d816b151a 0x3d41e3838b001a 0x26d42aa8daf028e 0x2b7405183db0182))))) (q (q (q (q (w 0x8f410c85a50a66 0x3dc2334047802e 0x5d42aa880308a6 0x864051863d07b6) (w 0x16940238017047a 0x2acc2298c08808f 0x1ffc0a58bcb038a 0x8f41ed85551aba)) (q (w 0x2da465b40a3802e 0x4345598185064e 0x6942c98017047a 0x16d421d82ce81eb) (w 0x4e435981eb0472 0xbbc018805301ea 0x2c0403c80770032 0x1a3c327862f06b2))) (q (q (w 0xa54051874b0d62 0x144023802d034a 0x68c25c4019802e 0x60c001802102e6) (w 0x88c5e580890a0e 0x8f4016833b175e 0xa045ff81c5039a 0x1a3a010c01713da)) (q (w 0x29041ed862f1ade 0x4540928147064e 0x2ffc14081c50042 0x11c2c9801913da) (w 0x28d200cc01700a2 0x64c0fe40f78f22 0x45407b8299034a 0xf0c4f98bbf043e)))) (q (q (q (w 0xd644da89bd057a 0x1d6434f863d07b6 0xb419d80470032 0x16942c98017047a) (w 0x2c0c193401980a2 0x5c11e802d1566 0x84582819a808f 0x14609c802d0676)) (q (w 0x26b207bc3b50d3d 0x109c11c825b082a 0x1445828059064e 0x5c11e802d0676) (w 0xb407b804700a3 0x30a202cc5a50b26 0x50c19a809f0dca 0x3dc5c58279008e))) (q (q (w 0x169400c80590432 0x8f42998add005a 0x16ea00cc593002e 0x1dc0f5803100a6) (w 0x3d40d281c500f2 0xc600b823d0532 0xc4140827f0389 0x1d4c1ed8a408063)) (q (w 0x84023c40d028e 0xc40e681390eea 0x16fc02086590c6e 0x1d8c00b8533005a) (w 0x6440d85650d7a 0x45443e83268063 0xc410c80271716 0x164c00b823d1036))))))) (q (q (q (q (q (q (w 0x1fb405e40318032 0xfcc1fa8857104e 0x2b740658b1b0432 0xc1400b823d0a66) (w 0x1a6431b80610682 0x640188041005a 0x33e402387ae80a7 0x69407089ed04ea)) (q (w 0x9c08a83270326 0x8f401682050432 0xfba013c593002e 0x10543488087130e) (w 0x1df2023c017047a 0x4bc3ba8445090a 0x10401683410b1e 0x114c4bb4059822a))) (q (q (w 0x11c2aa845d00b2 0x15c0de8221004a 0x9b403f8c9f1862 0xc1402980270e26) (w 0x1a6431b80610682 0xb401887890082 0x642c68017047a 0x19f42d286768033)) (q (w 0x144c6078de0804f 0x19ba018c017047a 0x19cc520812107b6 0x5c0e2812b028e) (w 0x1984016861f00c2 0x169400c867d0062 0xa6468183268063 0x19f401882811566)))) (q (q (q (w 0x5c11e802d0cc2 0x169408a80190b26 0x2da2018c0190cee 0x2acc5e582991b5a) (w 0x8f408681070502 0x8e2023c0170462 0x14e00b8109096a 0x26f433782c5031d)) (q (w 0xd6401086610146 0x11c33b861f00a2 0x8c400c8593005a 0x6401380170062) (w 0x1dec64f86948033 0x327c34740318ce6 0xc44c5866f0eb2 0x1d64136829c80a3))) (q (q (w 0x36144cf40578cde 0x1664c586330d2a 0x1645c384f500ad 0x21ec3488989010e) (w 0x6f4110821f004a 0x6411e8d1700a2 0x105400b83db005a 0x11ec01b8db080af)) (q (w 0xcec5e282fd06e6 0x5c11e8555005a 0x28e6d8801680b3 0xd8429685770ef5) (w 0x12e205ec2651a2e 0x71405e82990362 0xcec00c80370146 0x15544da84f5005a))))) (q (q (q (q (w 0x106c1fb8017047a 0x26e201bc05700b2 0xdc1d480191a92 0x25d44438ba8806f) (w 0x28e3a782890ef6 0x10f42e181c30001 0x934078803f02ca 0x12444f682651862)) (q (w 0x6940d781ad085e 0x26f41648b0f0982 0xd6400b899f0536 0x60168b7900c2) (w 0x32c648860d0069 0xaf43c88758807f 0x353c4de80010186 0x11740168359007e))) (q (q (w 0x600b823d0aaa 0xd844c88c690185 0x187c31e862f00fe 0x28c11e85550002) (w 0x26d427a8059006e 0x600b801900ae 0x305434f85911639 0x8f42aa845d0002)) (q (w 0x6016801700ae 0x4643ac8c69111d 0xdc0008d490aba 0x2b7402b855500b2) (w 0x600b823d0a66 0x223c6348d170069 0x2b741ed88cf00b2 0x6400b823d0a66)))) (q (q (q (w 0x1a1c030804f006b 0x438286290e1e 0x344c3874001805a 0xb40b4862900c2) (w 0x1c4201bc0010086 0x155422e8b1d0922 0xd6401b870907b6 0x40b487190c52)) (q (w 0x60168017047a 0x15741b080351b99 0x1c4c3c4877502d2 0x600c80010e5a) (w 0x4bc41c8d331861 0x2c6c136807f0aba 0x19dc38987890d32 0x238201ac001002e))) (q (q (w 0xd64000869f03f2 0x20e201bc02d006a 0x1fc08a812f1236 0xfe0168061002e) (w 0xfc33a8df1112d 0xc9444b403f805a 0x401b803f03f2 0xd642914037806a)) (q (w 0x401a81f90e32 0x20a201ac037005a 0x2c143784037896a 0x1fc08a812f1072) (w 0x187c314863d0c42 0xcec0008037006a 0x2c42000c017005a 0x5422981c51906)))))) (q (q (q (q (q (w 0xb419d80e91852 0x86409781310256 0x560008017047a 0x4bc1938b051561) (w 0x5c11e80010432 0x71201ac02d0676 0x5c07089ed04ea 0x1b841ef86de807f)) (q (w 0x69401a8c791336 0x4ac0978015007e 0x5c11e80010432 0x5c0608068802b) (w 0x1a4201ac0150002 0x51c520822103ba 0xfc1fd82151326 0xd414a827704ea))) (q (q (w 0x2b740008219002a 0x600b823d0a66 0x20a400c87e91101 0x210408a88390646) (w 0x51c5208d9707b6 0x27b414081c5024a 0x45c5802117fe 0xb419d8017047a)) (q (w 0x7145598c08802b 0x8f441881390472 0x2540e24019802e 0x9e45c381430a26) (w 0x8f400a80190432 0x155200ac0170002 0x36b42c5841508a6 0x86413c8143025e)))) (q (q (q (w 0x540008017047a 0xcec01b8d108033 0x6441c81a5002a 0x6ea010c115005a) (w 0x6409c8021008e 0x14c0e240218002 0x6409c80211566 0x660008017047a)) (q (w 0x2e2c14081cd0389 0x5400c89ed17fe 0x600b823d0002 0x5c11e84ad0f95) (w 0x6e444640158002 0x5c11e8533036e 0x12c400040198002 0x40da80148043))) (q (q (w 0x21046ec8686802b 0x126c6a483db00a2 0xb40d0821b10d6 0x71400b81130522) (w 0x6d419381b9036e 0x640de8001092a 0xc9c5828ce1002a 0xb419d81a5036a)) (q (w 0x424a8017047a 0x6624a8360802b 0xd634a852d0d1d 0xde3848c910499) (w 0xdc29680310e1d 0xa4468b8019006a 0x6f413280010226 0x6600b801513da))))) (q (q (q (q (w 0x14cc56e8c210429 0x5c0008291047a 0xf6c15189748063 0x2b7426b84710032) (w 0xa0c0c3823d0a66 0x27b414881f70062 0x6600b8001002a 0x6420c84cf0aa9)) (q (w 0x12b40008017047a 0x77414140198002 0x2eec4b3897f0d22 0x544f680010522) (w 0x64110821f004a 0x29fa00ac017047a 0x9400080150962 0x8f400c8221043e))) (q (q (w 0x844bb4015802e 0x642568015020e 0x600b823d0002 0x113200ac4c909dd) (w 0x232403d40178a12 0x2c200cc0010f8e 0x7842794021935a 0x2841464031870a)) (q (w 0x14005806a806b 0xfe2cd877a806f 0x1ea021c8a70cb1 0x43e340478002) (w 0x1ba4297870e809f 0x32940c3892a80a3 0x1ba42b086fc80a7 0x1662018d1680af)))) (q (q (q (w 0x1792034c00101a5 0x400f804b0c32 0x26b40588c4908de 0x1643f080530096) (w 0x90c00f8d170a0e 0x14c02589ad0162 0x345c02c87e1003e 0x6f430c8ac880a7)) (q (w 0xe041f880cb049a 0x13d430c84ea80b3 0xe0402c83f70aee 0xd8202cc58f0aba) (w 0x118c342407f803e 0x260425440958d3a 0x18b402f80ae8147 0x3062018aa2817b))) (q (q (w 0x140432088e90d1d 0x3863d583608187 0x3a662289cd10a5 0x110a07ac113004d) (w 0x764025401b8036 0x21c3f540f7803e 0x33f42a940f983be 0x4965b586f88243)) (q (w 0x2a1a095c27519e5 0x17c34c412d84ea 0x35d44b1412f8c6e 0xf0c1a38bdc8263) (w 0xfb41ed897514b6 0x50e04483928273 0xf6c1c086190b3d 0x34c25687ad048e)))))))) (q (q (q (q (q (q (q (w 0x14ac05982050a62 0x5600a8552828f 0x1620b2c2e50781 0x54283877b110e) (w 0x34c1c083db1292 0x91c29580b30a62 0x5629782050f5a 0xd7c27683850725)) (q (w 0x5c1e140598a0e 0x17200bc3d70576 0x8b41f4402f805e 0x47c02f840480bb) (w 0xad41c880c482eb 0x407286fc818b 0x60e00086fc82fb 0xa3a0c2c17d1135))) (q (q (w 0x16943c68a1702a6 0x1b8c0d5801f030a 0x61631c808d0d36 0x2c8c2398b8307e1) (w 0x89c3c5842b0532 0x2cc32d88a7045a 0x2340de80010dfa 0x75c09a869b0122)) (q (w 0x83a09ac1850f0a 0x616050817d0166 0x47c3bb890b0375 0x1b8c0be80b30426) (w 0x1bf20c3c0010dfa 0xa620c2c001030a 0x614116878b030e 0x1a6c0de86fd0142)))) (q (q (q (w 0x4340848ab7143e 0x409a81e703ea 0x2c2c35f41358cb6 0x2cc03f418584f2) (w 0x93c31c407f82fa 0x1e3454681530d36 0x1e1409a807f0b4a 0x61406741878dc6)) (q (w 0x4d609a818700fe 0x18e40d58c3d0efd 0x1e5a0c2c33b0afa 0x2e843aa418791ae) (w 0x2f743c5836d0606 0x1e340148403127a 0x6143c2853500fe 0x1da419d865b0d36))) (q (q (w 0x4d438a86e30e62 0x5741278898830b 0x4d438a86e30efe 0x18e434d81850e8a) (w 0xcac2bd8a56826b 0x12c43c285a70f16 0x403f80cf04f2 0x46c4884185826a)) (q (w 0x419441898616 0x12c409a418f82ce 0x68625a81348337 0xf4a0d6c22718dd) (w 0x2c8c46e878d04fe 0x6d40d981b10f0a 0x4d439881a509aa 0x2f720d7c3530efe))))) (q (q (q (q (w 0x1464254839b06ca 0x63c464898103fe 0x4d45c589c70f4e 0xfcc5fa8158831f) (w 0x56618282bd11be 0x1841a089bd0eaa 0x1a6c0d0877710fe 0x33c0c7851b036f)) (q (w 0x105c20c863900fe 0x6bc1a98205026a 0x1f3c457878c831f 0x2cc39887690836) (w 0x1e140c7801f02fa 0x33c03f40b38336 0x23d4186888082fb 0x1fc2d3878b07b6))) (q (q (w 0x684398876902fa 0x2ce059819b0f0a 0x100c20d83d906b9 0x33c15982b1026a) (w 0x105c0c281b6819f 0x1d1417d8353040a 0x2cc067863906c6 0x1f6a03fc18300fe)) (q (w 0xa9427f40b38002 0xf6432586530f9e 0x156c38e40cf8c9a 0x195c04b80cf0cbe) (w 0xf6c32e86550a42 0xba424788b2819f 0x197c00d87950f9e 0x117c4cc84f709f2)))) (q (q (q (w 0xf2c1d486510b4e 0x192c477831907b2 0x197429083d50ca6 0x12bc32c807f07b6) (w 0x1954067807f083e 0x193425986570c9a 0x33e00086468037 0x4d625a86450516)) (q (w 0x191c2d385250ae5 0x249430e417d8002 0x197c3e789c7091e 0x195c325865302fa) (w 0x197432c85a70c8a 0x6c09a84b5095a 0x191a09ac3db07b2 0xf6c32e8001069e))) (q (q (w 0x4d609a8dd30c92 0x197409a85a71b81 0x17144cc413587b6 0xf6c32e86190796) (w 0x5f632c81350caa 0xd84067c0e5019d 0x169c0c2c5210307 0x7c1ed865d0cb2)) (q (w 0x5f609a865502fa 0x191c582811f072d 0x192425886450002 0x195400d86570676) (w 0x2e6a00dc17d026a 0x5f447783d90f9e 0x6e00d86530c96 0x156c09a81850ca9)))))) (q (q (q (q (q (w 0x6c32f85a30cae 0x60a00dc3db0cba 0x156c32e85210b46 0x4d632f86550cae) (w 0x5920bec22f06c1 0x231420d8b9706f2 0x2e5c1bb81648307 0x6c325865312ea)) (q (w 0x27bc46d4165826a 0x418280ad16ca 0x220c3268061068a 0x6c4978791057a) (w 0xa8c52686410c3a 0x4d400d865302ca 0x60a09ac4ad095e 0x194c09a84ad0806))) (q (q (w 0x25b20b2c01b0c96 0x4d432586530036 0x231415981028307 0x6c09a81830812) (w 0x329c32a4103895a 0x60e46d807e826b 0x61616a82491031 0x24bc56484c90aa9)) (q (w 0x12020c7c2a318d2 0x197429285a7019e 0x196432b80010c8e 0x12cc09a419b8206) (w 0x6ac0cd83590c9a 0x1964000864700be 0x2d3417541358206 0x1b1c4c084a91702)))) (q (q (q (w 0x197c61580b50806 0x193422f8359174e 0xc9c25a84b70caa 0x40c32c801b026a) (w 0x197432b8001019e 0xd5a05ac61d0c82 0x44e382d51302 0x2d4081801b0806)) (q (w 0x191c19f817c826b 0x197c2d280cf0002 0x5f60818659026a 0x2e045568293184d) (w 0x194c47d8381125e 0x2d4000801b0c96 0x12cc157419b82fa 0x35646a741a18fae))) (q (q (w 0x274c0f441af8c9a 0x5f40d08bc5035e 0x66c20d8def0c82 0x2d409a865f0b4a) (w 0x196400d864b0ca6 0x2d600080cf0206 0x19044de82bd0f21 0xd4c326801b0c3a)) (q (w 0x26f40ac894c826b 0x193400d861d0c82 0x56605a800106a6 0x564198840306d5) (w 0xbb209ac103026a 0x100c19f865f0b4a 0x22c0568bf511b6 0xc1415e83c70786))))) (q (q (q (q (w 0xd640308341137a 0x4d420d861d0c82 0x40c32c801b0c9a 0x2d402980010c8e) (w 0x3274201865e8117 0x4323807f0392 0x1904068841b00a6 0x2d4324863f0036)) (q (w 0x141c30c8120826b 0xd82090c001030a 0x197c2d284b31ab2 0x192c32981350242) (w 0x33c08186590036 0x22c05a80530002 0x1fc0e48c9c826b 0x191c0ce82af0cbe))) (q (q (w 0x3443eb80530002 0x22c09a863f0c82 0x1924329864b0206 0xddc16c4159816a) (w 0x22c09a87d702b2 0x6e00d864b0ca6 0x2d40678dd306c1 0x149408186590b4e)) (q (w 0x4323801b0cba 0x22e564807e8037 0x33e25482b11205 0xb14061c0c30d39) (w 0x2ed45f4410381a6 0x1a943328103114e 0x9740de85010de6 0x332425b80d3033e)))) (q (q (q (w 0xac416f4103896a 0x4044e3802b0952 0x9e412c89ef0dae 0x25e2080ca27013e) (w 0x34c37988a7176a 0x18437741359992 0x409a41598c4e 0x1ed401582bd0186)) (q (w 0x1bc0808807037a 0x141c0008cc9044e 0x27c0a6814516e2 0x5b413c8299144e) (w 0x141c0a281030346 0xa641138b71013e 0x289c25884b704f2 0x30e00084b50c36))) (q (q (w 0x213c65283e706bd 0x186c06181671242 0x30e13c82990002 0x22143928a130e59) (w 0x1cd45dc84b50962 0xa9c007801306be 0x34c06182a90012 0x354404f40c38002)) (q (w 0x30c0da81b30362 0x9e45b840c384f2 0x33c6154101836a 0x4040cc8952819f) (w 0x2ea080c1b3013e 0x40414c87a70962 0x40606182790002 0x30c08081670651))))))) (q (q (q (q (q (q (w 0x232c19440c38002 0x36b45fd41018002 0x9e400089c7194a 0x30c2018103820e) (w 0x213c21541018202 0x40600081010522 0x40413c850716e1 0x52462041358522)) (q (w 0x40404f8b950296 0x2e2a0a6c513028b 0x51408481f51b5a 0xa440a684130186) (w 0xe9404280988213 0x2661208202810b 0x2e540a4814b0aad 0x97c0428099013e))) (q (q (w 0x40413c814d0212 0x30c08086be810b 0x260c55b409984f2 0x232452a8a570132) (w 0x9e40008135010a 0x26ea042c1010186 0x212a04cc3eb10c6 0x17c30e863b0d9e)) (q (w 0x47c11686548213 0x42441e809918ca 0x1a7422586948213 0x6b209ac6410d0a) (w 0x69460d8299023e 0x42600081350212 0x14f426184f50739 0x1bdc22f85a70356)))) (q (q (q (w 0x2ed437f86270df6 0xd3459785010212 0x1eac061827901a6 0x1bba084c001010a) (w 0x1bdc4bc82c5095e 0x1eac0698bb50c8e 0x4260008109010a 0x47c20281530b59)) (q (w 0x17c04e8210826b 0x1afa04ec11f026a 0x195411688a7037a 0x9e4084809d0ef2) (w 0xd3404287ab0202 0x428080c3165e 0x1a5404a8892813b 0x2cbc280809d0d0a))) (q (q (w 0x2143d580c3069a 0x89c48740958002 0x196405286fa813b 0x23f40fd8b708213) (w 0x12b404a41358d7e 0x4d428680ce812b 0x214080827916e2 0x9ea042c0c3012a)) (q (w 0x133404f86bf04b2 0xfc204ac2790372 0x26b40f1808d0122 0x1ba2061c04b0806) (w 0x34c29889bf02ba 0x2c4c29d8890819f 0x5ec03f836d194a 0x180403e842109c2))))) (q (q (q (q (w 0x3fc2da84f50b62 0x3c413281f1126a 0x19d2080c58d0ebe 0x34c080824d01a2) (w 0x1d7c0aa8911019e 0x56c0008c4f02ba 0x33e042858d1072 0x45c637813f0325)) (q (w 0x1c9c20180ce8203 0x4597832702ba 0x2444109890f023e 0x1c9c3af815b02aa) (w 0x4597832702ba 0x195a067c3a90b1e 0x33c08b8c6f0456 0x4597832702ba))) (q (q (w 0x4fe02f8634819f 0x51611688c31151 0x34c3ff86811949 0x362465780cf00fe) (w 0x14cc3b087290b1e 0x16341268265023e 0x55408b85af01aa 0x1d7c52c811d01e2)) (q (w 0x91c627815d0e4e 0x33e0008593064e 0x159c69984e10051 0x108412680cf0b4a) (w 0x16d42d7860101aa 0x554078858f0b1a 0x296408f811d022e 0x313c0ae87270ebe)))) (q (q (q (w 0x42c98327048e 0x356089877c819f 0x5120a4c8a90d2d 0x164c2c786970142) (w 0x1c9c3af80010df2 0x1c4406a88910cae 0x52432b40d58316 0x15945468d19037a)) (q (w 0x437c85930b1e 0x168c0898780828b 0x1df406a81450f06 0x100c16a40d582a6) (w 0x2142bd83db14ae 0x33a0a2c00104f2 0x20f445382270452 0x1a5c09f80a1030e))) (q (q (w 0x163c32b86350742 0x437c818b0b26 0x51438887270ebe 0x12ec30985a50f06) (w 0xd02067c15301aa 0x8a40a084c50906 0xc6403c88730066 0x2a7c052806306b2)) (q (w 0x1ce4380865f0c7a 0x42d2876f0e6e 0x14cc0af815701e2 0xfe41b8839481ab) (w 0x21dc05c803319f6 0x1d8c0ab802f00f2 0x1f72017c0630e56 0x169431b406384ee)))))) (q (q (q (q (q (w 0x70443b40b98c7a 0x83c08b811d0396 0x4fe2c9858f0422 0x438085a50df5) (w 0x1ce42d2872c8283 0x295c1c086e68293 0x90403a414d84ba 0x54c430890e80eb)) (q (w 0xedc01782cc82ab 0x47c01980bf00aa 0x20f403c8077023a 0x3fc0d284f50bc6) (w 0x89c11482990aa6 0x534069810102aa 0x10434c812f0142 0x163c2d287630cb2))) (q (q (w 0x55c07880010b26 0xbe0a9818b00ea 0xdc4073805507f9 0x334041827301c6) (w 0x21dc2fc85d10126 0x8a410380ff0b76 0x55c0ae80f102aa 0x1d6050811d022e)) (q (w 0x24c06683ab0105 0x8a4103887700fa 0x26408e81170142 0x17c41e807501a6) (w 0x1a7c32f81ab0142 0xbc3b787370f12 0x2e40a080010b1e 0x1d8c2d2876e805f)))) (q (q (q (w 0x21dc0198bf880ef 0x104114807901fe 0xce0ab80f10cb2 0xcc2d280750cbd) (w 0x23d441e8319023a 0x89c14c8add034a 0x40442483b302aa 0x14cc2c9858f00be)) (q (w 0xf2c03b81490282 0x1d600083db01a6 0x1e634f85a50d31 0xbc1ed850100e9) (w 0xbe03c80b90002 0x1d628080a10169 0x84c48081bd0115 0x163c2d287cd0eea))) (q (q (w 0x317203ec0010b26 0x2663c4877b0356 0x31d422e861900fa 0x50406783db0aaa) (w 0x1f605c807900be 0x328a04cc05f0131 0x98c27988cd07ce 0x1814234841f00fe)) (q (w 0x4a411481bd0b6a 0x1dd443f82110426 0x169432c80410f9a 0x163c63a86190132) (w 0x524299815701e2 0x164c09d810b00ee 0x1d403e80d30172 0x9dc3ee814100f2))))) (q (q (q (q (w 0x3d4017829304ea 0x40a98145019e 0xb0c1b78cfa816b 0x574040887703a2) (w 0x3c40ab85bb0b92 0x4740c680328103 0x31411480810426 0x3c42c9858f0cb2)) (q (w 0x354094403382ae 0x26421d846f0966 0xc6401985a50356 0xf2c47a83b71626) (w 0x1f40698849016a 0x1f74085813b00ea 0xbc13b829304ea 0x52403b807900be))) (q (q (w 0x5140a080f50172 0x54c06780010b1e 0x1bec2d386fe805f 0x40c21840338002) (w 0x13a43738415138e 0x2a34554895303ce 0xdec3ed8279010a 0x54c0c58001005e)) (q (w 0xd6c5b785dc805f 0x38c0738055071a 0x24c066808304e6 0x3fc2dd88770ba2) (w 0x3c42c788a70452 0x45c2d2815702ba 0x17c050883d023a 0xf2c5aa88f480ab)))) (q (q (q (w 0x81c09f807f0242 0x28402f883d00aa 0x18a456c86871b12 0x3b42d286490cd2) (w 0x1c1438687031a66 0x40178c4f0e16 0x33c0af815d01e2 0x156256870e805f)) (q (w 0x22441168211023e 0x164c2c781130c92 0xbc067815d0316 0x31942d1877a80fb) (w 0x47c5468113095a 0x163c4538211037a 0x1f401781530002 0x6f45f840818b26))) (q (q (w 0x12b430c8c650426 0x54c000858f025a 0x20e017807d0b26 0x31943bc841f08d1) (w 0x1fc25680010b1e 0xbc11684bb0106 0x55c11485b50c0a 0x3c4040822b019e)) (q (w 0x20c2b285be8107 0x16ec017822d0976 0x3c406781570452 0xbc08980810456) (w 0x1dbc6aa88a68103 0x20e2c785a3045a 0x20404181130ed5 0x20603e802f02a6))))))))) (q (q (q (q (q (q (q (q (w 0x1972041c113005d 0x2e2a049c65f0b46 0x89c04ac42b012a 0x2a3450b81bd1376) (w 0x163c04080830126 0x1f401781530316 0x135c24f833880fb 0x24b4040ca091226)) (q (w 0xa5c5a18245029e 0x21450b8b65012a 0x1bfc2d1870104f2 0x437686f50226) (w 0x25600086e90107 0xbc04a807500f9 0x62c0a980cf02ba 0x1f405086490002))) (q (q (w 0x33c0ae802f012a 0x20203ec18b02a6 0x24b4122814f16ca 0x44c00082971686) (w 0x82040c08504f2 0x10ac5c581b90806 0x1a2c2ce8a8d0102 0xbc08986870d26)) (q (w 0x1f40a980cf02ba 0xbe0d287d48043 0x164c0c884af1609 0x1bfa03ec021034a) (w 0x197a05ac7010b46 0x28400d40bf8b4a 0x3362c98796818b 0x8403c828f0171)))) (q (q (q (w 0x792067c07d034a 0x356000831b1a7e 0x18b42c98797015d 0x840c580d501c7) (w 0x356067807d034a 0x1b9a071c1a501c5 0x38c18d83db12b6 0x35404284d303f6)) (q (w 0x33c03e80210002 0x79413e8ccc80fb 0x252206ac1f50002 0x256c06a8085184e) (w 0x7d400081e503ce 0x58c0a2812081ab 0x32945b48885082a 0x10a071c2430a0e))) (q (q (w 0x2bc021c0cd0356 0x163c071862d0066 0x3363fb82270042 0x1f12073c1650f7d) (w 0x3c62c9858f114e 0x20412c8bcf02e1 0xa442787f7010a 0xa600080d509b2)) (q (w 0x1ba4040c0d104a1 0x1bb433386850052 0x12bc58280e701e2 0x7d406a80cd095a) (w 0x42c68299044e 0x1f40de80210316 0x24c45380b48053 0x336000858f0b3a))))) (q (q (q (q (w 0x50403c80430171 0x10e2c780cd0226 0x10a066c5930329 0x6f40108299044e) (w 0x1e22014c02900fa 0xfac0d58ad9193e 0x1e41bd80f50172 0x1dec2d2877480fb)) (q (w 0x54400e82e081ab 0x11bc1f0845b003b 0x11043ee8d0118ea 0x1f2073c4b306f6) (w 0x375408a80e704ee 0x42c780d3014e 0x1940a081f7037a 0x1f6259812900f2))) (q (q (w 0xf1c27484510a9d 0x50a073c3db1292 0x31d43ee80e704ee 0xdec0fb800107b6) (w 0x2cec031407d80fa 0x7dc000807d03ca 0x29c6ea406386f6 0x375203ec94901a6)) (q (w 0x504000858f00ea 0x24403e40a780f2 0x47c05383930112 0x50403c806301aa) (w 0x84000858f06f6 0x18a2031c029037a 0x101402f8939136e 0x1f60c580010b1e)))) (q (q (q (w 0x29e624844706bd 0xa4c053824b01d9 0x9940de80210b1a 0xe4c04881f703ca) (w 0x2c4000802904f2 0xe4c0f280911076 0x403182790502 0xa414a802903ee)) (q (w 0x1ca073c11300c7 0x163405482770496 0x7dc13281bd0042 0xa0a039c0e70052) (w 0x1012054c10703ee 0xec116805f18ca 0x402180930106 0x405a40838316))) (q (q (w 0x94c041859c8127 0xa40de80210152 0x39c0318073095a 0x1ce20183f080c7) (w 0x9e41c98091011a 0xa601480630002 0x1672031cc8900fd 0x44c049803b02ea)) (q (w 0x168c3bc403b8042 0xec08984ad0ef6 0x20e01080cc8077 0x30ba049c4f300fd) (w 0x1a345828405095a 0x2a625780210002 0xba05ac2790d7d 0x2b24069402f8042)))))) (q (q (q (q (q (w 0x91414c40e78816 0x40614880f18002 0x301431885450d55 0xec26688ac8207) (w 0x3c4650803a8227 0x44e01d82910226 0xea080c1010075 0x40401d84031956)) (q (w 0x23bc28a89328203 0x100c3ef89350836 0x69426a86bf0206 0x10dc250849f0202) (w 0xcec01d80290316 0xa62080c1130152 0x161c28c89710f7a 0xa44010859313ee))) (q (q (w 0x40401d80a90676 0x251c59641018226 0x9fc30886ab0b1a 0x40413282790502) (w 0x2e32080c03b0042 0x164c3428195023e 0x2a458180210002 0x30c425688428207)) (q (w 0x15608f80550b1a 0x33402a8a5f0129 0x9e40b78b030206 0x62c000858d04ca) (w 0x41c01d80a90042 0xf2c2a140558202 0x122437b841b087e 0x123c27a84ad0996)))) (q (q (q (w 0xa64113858b0b12 0x1bfc0dc858f0b1a 0x33420180010522 0x8400086f900ca) (w 0x154080803b0152 0x25620187de8077 0x83c0df81c71a75 0x1c3c3398843034e)) (q (w 0x31543b9875b0e46 0x4ec000858f0d9e 0x33408e811f01de 0xa6435f8191044e) (w 0x6e40c58029020e 0x19408080550076 0x12b401085930152 0x47c58281948077))) (q (q (w 0xec34284ad0d2a 0x42c980a90676 0xc24304403b8042 0x108c2d882a1091a) (w 0x3a40e3811f023a 0x28445381950bb6 0x1cac32c80ff0b5e 0x99c0d586bd0ec6)) (q (w 0x3444a3879702f2 0x3b405b862d015e 0x90c35f80330c26 0x163c2c681070276) (w 0xa4010818b0b26 0xa6411385650076 0x25a4179813280ab 0x328c4c084b91266))))) (q (q (q (q (w 0x152c2a484290836 0x7fc07880e3020a 0x100c49a81190b16 0xa40cb82990fee) (w 0xbc0c5803b00aa 0x1e0c2d2877c80ab 0x15a42b58c2280cb 0x1fc0e08c128153)) (q (w 0x107422d854909da 0x97c06580a90912 0xaf418589110e26 0x1e24020831d0682) (w 0x6ac094872b0cb2 0x47406a83eb0966 0x20c08a8117023e 0x5dc05c802701e6))) (q (q (w 0x89c22080790086 0x1dc032802f0532 0x163402a837b0282 0xbe01d80290042) (w 0x9c63a83cb10e5 0xdec13b827519f2 0x196439580b900ee 0x2702021c3070616)) (q (w 0x10c38981c9038e 0x47407782070416 0x1cac0a0811f01aa 0x42441b40438616) (w 0xf6c22d80d3057a 0x33e463a846f0796 0x92c389827704ea 0x122c244841d0086)))) (q (q (q (w 0x84000858f0b1a 0x454032837b04ca 0x4a40a0811f01aa 0x1aea020c03b0082) (w 0xf8447a80cb11f6 0x33e40138c750152 0xa40c5827704ea 0x3bc03b814906f6)) (q (w 0x47c06a811d022e 0x1cac3b280b90282 0x10e01d87890cb2 0x7242ed803d152d) (w 0x30c412585af1222 0x125c021871304d2 0x163439587890082 0x1dc01782650042))) (q (q (w 0x47408b80ef00ca 0x50408f80d50966 0x842c9889f0076 0x24a01ec03b0172) (w 0x1061b6841d09ba 0x408480a5017d 0xf40ca40438282 0x312201ec0210b26)) (q (w 0x22aa02ac8131296 0x64408a81a5003a 0xf6c1f08593032a 0x841218c7500aa) (w 0x76259803d0052 0x346c4f8881300c5 0x42c6801d0d56 0x9e413280290042))))))) (q (q (q (q (q (q (w 0xbc01e827f0502 0x1b3c0d587cc803b 0x42c981950322 0x74031c03b0042) (w 0x344a385d2803b 0x1aac3088011000e 0x7421a806308de 0x9e413280210b1a)) (q (w 0xbc01e827f0502 0x16344a3862c803b 0x3b405b803b0042 0x99401e8279003a) (w 0x2f200ec03b005e 0x12a2017c01d0076 0xf6c20a858b061a 0x52c58280550aaa))) (q (q (w 0xec0148299019e 0xf60178243003a 0x18e05c805f00f1 0x17c34a83750d09) (w 0x1f2041c0010356 0x189c31480a10392 0x20c31086cf0c3a 0x18c02a827900fe)) (q (w 0xf440d8b050966 0xa401080010486 0xf6017801d0076 0x18c0d483a70c61) (w 0xf4017801d0076 0x18743678034807b 0x42c7893900be 0x83434340358316)))) (q (q (q (w 0x65c01a868516e6 0x62c0008299044e 0x186440982810042 0x18c0148b050966) (w 0xec00e802f007a 0xec01e80630182 0x1634040401d803a 0x141c35c87f28043)) (q (w 0x43c3ee40299026 0x1c62017c1110216 0xf0201ac7130b4a 0x1604570403b87b6) (w 0x31a447d403d882a 0x17e06880e880ab 0xcb406984ff0a31 0x19c40ff887f056e))) (q (q (w 0x11431680af0952 0x12c45b8858b0bf6 0x442784b5096e 0x164c00e83270532) (w 0x164c00e84a2808b 0x116201804480c7 0xbc40cc895309a5 0x1140d881b50366)) (q (w 0x1f62c9801d064e 0x4dc27a8c3f00fd 0x12d433884d30c26 0xbc4019858f0b1a) (w 0x1f407681b10366 0x741938045036a 0x31461a40458b26 0xa443fb80e280fb))))) (q (q (q (q (w 0xd2a041c0450482 0x68a052c593003a 0xe0c0568023004a 0xaec51f8b2b0f72) (w 0x152c25281810836 0x100c49a81050b16 0x40d88083012a 0xc9c05287f7008a)) (q (w 0xfca011c593003a 0x2b41cc840311e6 0x1fcc288854b01ba 0x27c5b8800d0022) (w 0x40528023162e 0xa440d487f70ae2 0x164c00e8327008a 0x1cc0e48a368047))) (q (q (w 0x1fcc27a80dd00fe 0x1aac5b8800d0022 0x8c559809f13e2 0x163c2c687f70352) (w 0x11414885710002 0x462c9801d064e 0x1ac0d14023852a 0x3034232800d000e)) (q (w 0xc9c25b84030fc2 0xa040118593003a 0x42003c01104fe 0x3254109400d939e) (w 0x340658399006e 0x28a451f831302e6 0xa04000858f0a02 0x4401e84b704f2)))) (q (q (q (w 0x164c00e83270046 0x724003824301d6 0x28dc09c400d80fe 0xf42c7858d001a) (w 0x1fc0e484f50022 0xcdc3f7400d8a0e 0x4401e85850522 0x1c006893707b6)) (q (w 0xa40488392801b 0x42c121800d014e 0x9fc1408001000e 0x17ea003c01104f2) (w 0x12c4338862d0816 0x12dc2c9801d064e 0x41c2800d81a6 0xc9c1b684b5000e))) (q (q (w 0x32012c593003a 0xdb425a80070002 0x2b242c9801d064e 0x9e400080250726) (w 0xc9c25a86190022 0x13ca006c593003a 0x18b4068824d037a 0x44132858d016e)) (q (w 0x1c00684b50c32 0x12c42c9801d064e 0x362c9801d064e 0x2dc316807d00bd) (w 0x1c006807f0962 0x8c2c9801d064e 0x2674092885a800f 0x328c27a807f1532)))))) (q (q (q (q (q (w 0x24dc3ff83af18ea 0x34c1ed803d01d6 0x1bb4121858f0b1a 0x27c403180330dea) (w 0x4003827f0502 0x36fc5fe400d8022 0x1a1400684b50dee 0x1c03186fb0c4e)) (q (w 0x164c00e83270002 0x1c3c6df8c38800f 0xc9c34386290e26 0x1c1488593003a) (w 0x225a006c01104f2 0x34011c593003a 0x13d454183ce801b 0x24dc2aa8ca300fe))) (q (q (w 0xf6c01e80eb00b2 0x1634121800d01a6 0x1c3438880010b1e 0x9fc14086ab0e0a) (w 0x1c011870f0c32 0x3b2006c01104f2 0x9e4003800d0962 0x164c00e83270022)) (q (w 0x1c258837a800f 0x362c9801d064e 0x1fa008cbf100fd 0x1c03c402589da) (w 0x164c00e83270962 0x21d40b08d388053 0x6fc0e3829b1222 0x46c091803501a2)))) (q (q (q (w 0x3cc0de821104ba 0x19409480611376 0x11041498177096e 0x74193858f044e) (w 0xa403e80770b26 0x2e400680f50282 0xce003806301aa 0x6f4279836d01cd)) (q (w 0x344074824d00fe 0x3407a80010b1a 0xcc14c826501aa 0xc9c25b81290c36) (w 0x504014807d003a 0xde2c9800700c6 0xf3c53184e91591 0x371c1ed8ae10aaa))) (q (q (w 0x186c01b8035027a 0x18c0068001096e 0xc9c0198299000e 0xc9c25a8593003a) (w 0x1f92019c593003a 0x18c0a085930b1e 0x26a464c4037800e 0x6c43ee800d13aa)) (q (w 0xcc0d98063000e 0x8c2c9801d064e 0x35c25b89c8807b 0xf2c1ed813d006a) (w 0x50400680010b1e 0x164c00e8327004e 0x8c014800700c6 0x1e0a022c03d00fe))))) (q (q (q (q (w 0x16d4307838f083e 0x3bc08d885304d6 0x724068803701ae 0x34299858f0b1a) (w 0x9c3ee81eb00ee 0x6cc01e807f01aa 0xc9c01981b10046 0xa403e8593003a)) (q (w 0x8e00380630282 0x340118c250069 0x1c0d887dd0882 0xc9c01981b3008a) (w 0x8e0318593003a 0x326401a805f00fd 0x504050800d1b8e 0x183451a4027800e))) (q (q (w 0x12dc2a98555178a 0xa0c12b813d12ea 0x3d440e8079004e 0x11040068001052a) (w 0x74193802302fe 0xeba014c0070b26 0xa0c09e855500aa 0x105c40e8079004e)) (q (w 0xc9c000829501ea 0x5240068593003a 0x8c0bf8441005e 0x202013c029000e) (w 0x8c0a9858d0392 0x8c0cc82988053 0x164c00e8327004e 0x3543d48188804f)))) (q (q (q (w 0x12dc25a812905a2 0x2e403b841b06a6 0x89c146802102ee 0x313413687370b1e) (w 0x1e4068814100fa 0x3407a815300ca 0x9c2208167006a 0x164c00e83270046)) (q (w 0x63c0694021800e 0x2c0425a8c0b0c32 0x1fc05c80010252 0x9b401087890052) (w 0x54c0328141189a 0x3d40b3803501a2 0xbc03c80270882 0xc9c00680070046))) (q (q (w 0xc9c25b8593003a 0x860318593003a 0x4a41628043076d 0x12d425b84b101aa) (w 0xc9c000858f01a6 0xf2c0038593003a 0x8400683db0042 0xd82006c0e1000f)) (q (w 0x1ed400f401d800e 0x8600580050096 0x1d02011ca9300fd 0x1dca013c7490ab6) (w 0xb1460580298ab6 0x1c419402f804e 0xd60038dd88067 0x1fa01bc0070f81)))))))) (q (q (q (q (w 0x13ac03f403d8702 0x116277807e8087 0x10a202ac7b500fd 0xdf403f405989b2) (w 0x1861c3807e80bf 0x131a031c4e900fd 0x1c2ba4065800e 0x1de003857680d7)) (q (w 0x1fa03cc50900fd 0x1fb403f407d83c2 0x20e26c88a28103 0x1fa048c94100fd) (w 0x274c03f4095932e 0x29e504807e814b 0x1fa054c00707c9 0x1e4403f40af909a))) (q (q (w 0x2e650c807e816f 0x1fa05eca4700fd 0x2b3403f40bf9362 0x316565807e8183) (w 0x1fa065caa700fd 0x2a2c03f40cd954a 0x356409807e819f 0x1fa06bc88300fd)) (q (w 0x13640f940dd963e 0x38e560807e81c3 0x1fa073cbd500fd 0x329403f40e998ce) (w 0x3b626c8a5681d7 0x1fa077cd0100fd 0x281403f40f18d5e 0x3d64f7807e81e7)))) (q (q (q (w 0x1fa07fc4d91049 0x7a403f410189fe 0x41626c893c8207 0x1fa083c4d91259) (w 0x82403f410986be 0x45e093807e8227 0x9c200fc4d9003d 0x136402b411b800e)) (q (w 0xc6018807e80af 0x1fa08ec12b00fd 0x1c1dd4121825a 0x5e00b807e800f) (w 0x1fa091c92f00fd 0x4c403f40f981f2 0x1fe341807e824b 0x4d205dc4d90175))) (w 0x1ecc130412789b2 0x14ac00e40cf819e 0x253 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(3,67077122015287),(6,1117010367546867774),(8,9298276030114096889970),(10,126451823632439),(11,5050891988524120545103512388255858),(12,16376365119),(13,1761304),(14,8188248126),(15,1007731),(16,106665178456187),(17,842266599142613106),(18,134155586650226),(19,138552290533454),(20,126452226809958),(22,1499214),(23,9298194954321861992519),(24,1017931725836279922),(25,67076048273463),(26,549504031027224607),(27,68727396524094),(29,9187514494833246453960),(30,14430134386),(31,1135033562149388407),(32,97863179329587),(33,134155586912370),(34,134154512908402),(35,2064447),(37,1458299),(39,1523775),(40,1035930181091385402),(41,16711630971),(42,7158178972145177116786),(43,837769594504372278),(44,1859699),(46,6604479378817808588825),(47,14295916658),(48,14161174642),(49,134704335839346),(50,62129655382064),(52,1753174),(53,563017031416119356),(54,13825851535),(55,14362787991),(56,1035946125956661367),(57,16980263066),(58,842273189567651863),(59,563017031415988284),(60,136905641074802),(61,16912924735),(62,102816350888050),(63,118207097659506),(64,9187451427393482580082),(65,1117027412326383731),(66,16980295867),(69,124259243802738),(72,1017928977057505394),(73,124258908258418),(74,9298276030116244635762),(75,639039),(76,623994323835069286799552798737),(78,833213763510747167),(79,1139513522142937256),(81,131957301903532),(82,136903627743346),(83,1139534964968824946),(84,8188248123),(85,9335151511563413455051),(87,124259646742642),(88,1026919683100868776),(89,1139547061543108795),(90,1139513522008735916),(91,118761685827698),(92,76472675608380615521681522),(93,76473708756653132316246131),(94,124259378307186),(95,7969961827575354515570),(96,8338896697503398379634),(97,139100704653435),(98,124259243827314),(99,4169428061659701960721),(100,4353823459647710224415),(101,1121520564580032626),(102,68311208710241123220471862),(103,58639839069350577686233202),(105,14362787926),(106,1139547610090455154),(107,118761685311602),(110,134155586953330),(111,4612235521361185693756),(112,6936795525814294569023),(113,8338874179505261527154),(114,516151),(115,118208976740466),(116,1026938922876452978),(117,1139547609687883890),(118,6936818044912748806259),(119,9187519005028198539378),(120,1017931725567844466),(121,8412683672147090104434),(122,124255217016946),(123,12550840443),(124,8523220017003292156018),(125,873796743799586950),(126,124804368777350),(127,136351656632435),(128,120960709116018),(129,69823878770938177635582066),(130,1139547061341495411),(131,6936818046562150465651),(132,1139547610090717298),(137,132503701987442),(139,9335092953771664703602),(140,1597626),(141,138550948315198),(142,102816485163122),(144,102816485294194),(145,118761685434482),(146,76171477238713925323776114),(147,626472622134502461034334617715),(148,67077927321655),(163,132499137585207),(172,927841582420582415),(180,516155),(189,120960373440658),(193,118211057238130),(212,139104932987061),(237,4538444041465041969177),(241,837769598330101906),(256,139101979762861),(282,138550679920694),(295,508932599234945041),(322,1022428724232855659),(328,16980582641),(348,1040434330206421130),(361,6863008519275235631130),(369,1035941177416278150),(373,1116995524140351661),(384,14765670539),(391,127005807738934),(395,113263389532298),(399,9297969758401065222267),(400,1134987379708313723),(403,11677450286),(407,100067303014454),(409,16643973226),(414,12214730815),(416,43985767317518),(420,977399330331082806),(470,113262248255635),(473,531473140380483606),(475,531473140380385302),(476,531472590289027094),(479,391858252256043039),(491,9187505488733838868674),(519,1035941176207663182),(520,126456051982442),(530,138555109105784),(533,132503702012077),(560,1135039061317509150),(586,1974335),(640,14362787863),(654,1135043461982617780),(696,136901815558313),(715,1080990366620901488),(736,120960171851915),(769,616564265785070719723181252782),(773,1080944184179867760),(780,1884387),(781,1859759),(785,136355885244595),(832,9335079443522672844994),(851,819735405792378934),(869,1135006073687965820),(872,837765191424000014),(969,1026942225639678146),(972,3800470679781707800623),(981,136353804632183),(982,136354878374007),(985,7158178969948368552070),(999,1139536064882999490),(1003,1026937277300465858),(1011,1117005969500332110),(1015,1139544862251253964),(1021,136347428249630),(1022,136351656632350),(1031,14430003350),(1040,12483256435),(1047,68727597850686),(1070,120960037904523),(1104,9335079437474352136386),(1106,4353895502396998934550),(1107,4353683833214512390169),(1124,139104597278907),(1132,118211393167510),(1139,118211594215559),(1142,118211594494102),(1143,1026940026482163906),(1147,14094540954),(1149,125359158264002),(1155,544997684567400496),(1168,102815948423322),(1176,100065692762251),(1183,103915862581386),(1185,1080966725309087856),(1188,136903627784342),(1192,563012083009732682),(1193,134702725243050),(1210,136903963369680),(1212,4353827965996116467737),(1214,15906521293),(1228,544999334170386520),(1231,508950193568473105),(1238,139102986346675),(1245,4353683833214512390166),(1251,139104060407995),(1272,819754099772031030),(1291,139100771664026),(1293,1135043461982617789),(1298,9335115471767922434203),(1354,1139531665762771132),(1366,1121514518809747640),(1367,4501523527323087593514),(1369,139100570378413),(1410,13824811023),(1428,68915929865480813361356946),(1431,12215238719),(1445,1139527816330961034),(1451,115462546604170),(1464,1139544862250991788),(1465,131944684052510),(1472,972895731106365586),(1477,139100771778736),(1518,120960373604556),(1523,1026942225639727298),(1542,1026919682631098536),(1557,16980476091),(1560,549472143847800858),(1575,837769589873303595),(1586,9150620988537844391975),(1594,136904701575337),(1615,562982392370028573),(1619,463901001410535438),(1629,138554572234864),(1636,126458199982199),(1653,1135039059975954544),(1668,126456051982451),(1675,16912957563),(1681,139104597442741),(1688,102266796204086),(1689,1080966172666880043),(1690,1135043457754038391),(1691,16912441374),(1701,1116994974384054330),(1707,1117024661198004336),(1725,4612194984014521950225),(1735,1080990362393010288),(1758,2072805),(1766,1080990368768385136),(1767,131956832059439),(1769,12483256344),(1783,16912441368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577220 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2d5a095cd090039 0x20bc380412d807a 0x1bb437a8680825f 0x4c61ed86ff025e) (w 0x4ce0b480850dd1 0x38613c857101c1 0x4ce02383db0265 0xcba09ac08500f5)) (q (w 0x7fc5c581a5120e 0x644e38083091e 0x1054597807b067a 0x5a437481330dfe) (w 0x3dc557832e8033 0x123c4a981530df2 0x4bc46489c70106 0xf6c37f80190262))) (q (q (w 0x9e4082812680f7 0x1bd4477812f0402 0x1bfc00c807b0dda 0x3fc054407b87b6) (w 0x1ec1ed86e900ae 0x74042805680f7 0x1ec06985290032 0x15c01b870080af)) (q (w 0x6403d80d30a52 0xde09a804e8033 0x15e3d683db1991 0x3a203dc1471a95) (w 0x30404580f50112 0xf447b83488107 0x22c03e803d1702 0x2a637a86190106)))) (q (q (q (w 0x10044be8a2511ed 0xf41ed88ef012a 0x2a205ec0bd0116 0x1bb447b83d70206) (w 0x35a054c6f5007a 0x30606d80cd017a 0x33637a80830dda 0x2bc05484030129)) (q (w 0xfc2054c0cd007a 0x1bb404180a90182 0xc3a054c03d0dea 0x271c38040c192a2) (w 0x25f437c86190182 0x40418280a9083a 0x1bb437a88ef007a 0xf4002817b01ae))) (q (q (w 0xc4422b82e28183 0x11417a839f0576 0x21c04683c90246 0xfc402680c10d4e) (w 0xf437a86ed0202 0x1bd45f340c18152 0x1862060c0c10dda 0x2a406080b708ae)) (q (w 0x2de07286f48153 0x14ac29880dd0e99 0x437a84390866 0x1b2c2ad87608183) (w 0x43c08581111b7a 0x405b801c819b 0x1ba05bc0c1019a 0x34dc00e40c18002))))) (q (q (q (q (w 0x156c04c863c819b 0x31c3be4099846a 0x31e37c86350ee6 0x4aa07bc04b0039) (w 0x419d80970966 0x306060803d003e 0x19c1938b73194d 0x16e19d809700b6)) (q (w 0x332200ac01500a1 0x26b40f1405180e2 0xaea033c04b1a2e 0x2dc3e74071816e) (w 0x41605b87d6812f 0x1e4a085c0b707ad 0x2dc058410f816e 0x44605b88a08163))) (q (q (w 0x3a2093c0b71651 0x2dc60640e9816e 0x3ce05b80f28257 0x23ea081c0b70205) (w 0x2dc00b412f816e 0x20e05b8082802f 0x2f9a05ec0b70179 0x6f402540b7816e)) (q (w 0x345a098c525041e 0x3ec06d804d0222 0x23b41e4808d05ba 0x203c025803d01d2) (w 0x4ce0008b2e809b 0x2dc405d81ff01c1 0x1254000810702ce 0x30aa05dc04704f2)))) (q (q (q (w 0x6405d8ab30146 0x1254000804701ca 0xda023c04f0266 0x11c00080e50152) (w 0xca023c01d006f 0x14c0234033806e 0x28e0308092809f 0x123205dc037041d)) (q (w 0x107419383051a66 0x355c07880f90202 0x1df402580470a3e 0x23b409789490f0e) (w 0x364046808f0026 0x3da047c753006e 0x42cb808d811a 0xdc04640e1806e))) (q (q (w 0x234298808e811b 0x437d80e1010e 0x23600086fa810f 0x60c47b84b3062d) (w 0x14c4295875300c2 0x236043800b011a 0x37342cb8d8f01e5 0x2d5a046c08d010e)) (q (w 0xe8c03880b7017e 0x4c0748089008a 0x21c1f888f70016 0x23400e404580c2) (w 0x3200ec03700a6 0x100c675400d806e 0x18404383f1001a 0x1bec00e8045040a)))))) (q (q (q (q (q (w 0xae430c400d8002 0x4c00280550126 0x2c0438061001a 0x3600f8046800b) (w 0x84a002c005011a 0xdc193401d806e 0x18601b811a808b 0x332003c037000d)) (q (w 0xdc0944087806e 0xde01b81308113 0x32ec04b8279022d 0x182a046c0470e5a) (w 0x39c1314005800a 0x2b2002c0051286 0x16000800500fa 0x16002894301d1))) (q (q (w 0xf6c6ab808d0c31 0x439683d9017a 0x112002c00501ae 0x81400a407d896e) (w 0x1ee102807a802b 0xbaa046c0010a01 0x2364097408f8002 0xc541ff83f2817b)) (q (w 0x3361df8234817f 0x2f406980471a6e 0x1441b680c10806 0xaf425983f507e6) (w 0xc5405f810506a2 0x11a05fc00f0002 0x26402340d7846a 0x2666648045018e)))) (q (q (q (w 0x264342805b0d29 0x100c25b8001095e 0x16e05f85c10966 0x16c1fa80c10179) (w 0x16e18a800f0b82 0x11a04cc821008d 0x26407183e700ce 0x16c06d80010016)) (q (w 0x20c664400b8c32 0x186400580679a12 0x12cc000805b01b6 0x16e01880828017) (w 0x112041c5470085 0x332402340998962 0x2fe3fd8046817b 0x11a060c0c3008d))) (q (q (w 0x12d402240c78096 0x3f407d801081c3 0x39600a804681c7 0x39e40788ed00e1) (w 0x11a078c1a30089 0x89c05d40f38f5a 0xacc08140bb8532 0x22200bc10b002e)) (q (w 0x9c0234089803e 0x3e60b3804481ef 0x1e6400e81bd0081 0x8b401b4041823e) (w 0x37bc0428dd2806f 0x41601980d281fb 0x41e3d585250151 0xffc20080b70205))))) (q (q (q (q (w 0x40e07f800c816f 0x3ea060c0c100c1 0x180a049c0930602 0x11b4038411787ba) (w 0x13e295804e8237 0x345a081c0010205 0x406040c38186 0xc144cf863a823f)) (q (w 0x355c01e80b707da 0x1ec08387e70f56 0x40c08c8001023e 0x41c698804680f7) (w 0x4081807b0dfe 0x5a027c04f00f7 0xb4a00bc03d014a 0x296374866701a2))) (q (q (w 0x1bec081cc4f049d 0x29438082910c4e 0x11400b80690066 0x14c00084b50232) (w 0x13e027803380f6 0xd4c1a084830df1 0x1dc03583f712ea 0x327c13684db1862)) (q (w 0x112035c66701a2 0xa4425a86fb0206 0x1c0203bc0010c4e 0x14a4034807700d6) (w 0x1bbc3748159008e 0x1ec0298033009e 0x302019c4b30002 0xcc000861900ce)))) (q (q (q (w 0x392027c0bf0067 0x5408f405380a6 0xa4400a806080cf 0x2dcc58286d0802b) (w 0x5b40224061808a 0x1ae0d8804480d3 0x11203bc61b0089 0x15c4022407b824e)) (q (w 0x1b60c5806c814b 0x2d205fc31f0089 0x1ecc02240b58316 0x11606780448183) (w 0x182067c18b022d 0x12cc03340618316 0x4061804e80cf 0x19c0198060809f))) (q (q (w 0x14e027805301c2 0x13c02984ad0029 0x5600080330d0a 0x402003c0070d29) (w 0x11b40674033850a 0x14e684800c809f 0x6a413c80a5013d 0x15400a4061802a)) (q (w 0x19e06d801480ab 0x5204fc0d90029 0x95400a40c384b2 0x3461318014819f) (w 0x5206cc0f90029 0x9e400a406980d2 0x396129801481b7 0x5207cc16b0029))))))) (q (q (q (q (q (q (w 0x2e400a40918122 0x8e01180148173 0x52081c9c70029 0x285c00a40cb8196) (w 0x4664908014822f 0x5208fc42b0029 0x2cc00a412790ba 0x3b607680148167)) (q (w 0x52094c3ad0029 0x23c00a41138226 0xc60188014811f 0x5208ec11d0029) (w 0x30ac00a41218242 0x21604280148263 0x5203ac0750029 0x2d400a40218042))) (q (q (w 0x3060608014816b 0x52022c0450029 0x1540514005800a 0x49407140158182) (w 0x16e01e805b018a 0x15403f88e701e1 0xf408b807b00ce 0x25c54a81108147)) (q (w 0x3aa04bc8ed01ce 0xc02060c0cf07ce 0xf402d851d015e 0x18202dc0c501ba) (w 0x1a12030c11701b2 0x1eb40064007800e 0xffc02f83f0801b 0x1cc30c809480bf)))) (q (q (q (w 0x5204ac05f007a 0x2643f7401580d2 0x100c03981270c46 0x34dc01780cc80d3) (w 0x1ce3d6836d008e 0x1a403e809501a6 0x54068802301f6 0x286c021800d0c32)) (q (w 0x8c06880fb00d2 0x186402f8045002a 0x3940634015801a 0x10e5ab84030172) (w 0xc021807316ad 0x1f404a80d3002a 0xfca021c7ad001a 0x100c04c85850156))) (q (q (w 0xbc0648234808b 0x188c02280f31a6e 0x2d5c1b6804301a2 0x25406980150006) (w 0xe3d6800d00fa 0xc061804b01e5 0x22c051805a802b 0x27411a40438242)) (q (w 0x24fc07982991a6e 0x4840338011037a 0x54021808501a6 0x3430c8003013e) (w 0x1ac05f80468023 0x48402180850022 0x27c30c800d0f5a 0x2f72001c0150006))))) (q (q (q (q (w 0x37c01f400d92fa 0x13d402385970822 0x994072804b004a 0x47406c812b014a) (w 0x232008c0770132 0xea00ac09b01d2 0x3c2012c03d155a 0x2041fa8b570092)) (q (w 0xedc1dc83cb06da 0x2c41218047005e 0x3324068811d0232 0x1f400a802501a6) (w 0x47408c80b10486 0x8c068807b01a2 0x26408e80610022 0x422008c00300a6))) (q (q (w 0x48a00ac0d50182 0x8e04d850107b6 0x6f4067807b0175 0x32c023804b046a) (w 0x4403b801501ea 0xe00180530046 0x332402b80511701 0x4403b80f50006)) (q (w 0xe070800100a6 0x348a008c09b1375 0x5608680b503f6 0x14a011c0410771) (w 0x101c0384025895a 0x3e40c08b4b0206 0x5463a89f101da 0x3fc069804f01b6)))) (q (q (q (w 0x16400180470a52 0x14c0128019003e 0x35ec31340158112 0x13c097897506a6) (w 0x11c29480ff01a6 0x1bec02c80030ab2 0x14c25687010df2 0x5600080150112)) (q (w 0x2a200cc2c50045 0x12c02681bd0022 0x4b409489308023 0x103c07b401f81d2) (w 0x961ac80648047 0x154c2aa80790235 0x43c080402f802a 0xb6c03f831106a2))) (q (q (w 0x22c5c080550216 0xcec016803d0062 0x21a005c00b002a 0x100c006402d8ffa) (w 0x540428131007a 0x6600c8002801b 0x24a00bc015002d 0x100422880390056)) (q (w 0xbc2aa80630562 0x540778c750aa6 0xdb4041845a8057 0xf2c4bc83b3057a) (w 0x454077806d0056 0x6f4453801d044e 0x14c401a804b0042 0xc00b80d300de)))))) (q (q (q (q (q (w 0x8605080150002 0x8401380170209 0xd200bc00d0002 0x37bc00d80d30a62) (w 0x3400080170c9a 0x118400140178006 0x92010c4ad001a 0x1bec24886270356)) (q (w 0x5c37787010df2 0x3400084ad0042 0x6e405840178006 0x33c2a5811f0532) (w 0xf404580dd1702 0xc40898001003e 0x186400180151b9e 0x86014877a803f))) (q (q (w 0x34c6648019006a 0x40018075003e 0x40118017001a 0x2f200cc017001a) (w 0x400c8235003e 0x1a00cc017001a 0x5c00c8d370002 0x1f9c07b4007801a)) (q (w 0x10941168010802f 0x2dc01940118b2a 0xccc69a801500b6 0x6c0028011006a) (w 0x40018015095a 0x3f401b84248023 0xc00887ab006a 0x400b800100ea)))) (q (q (q (w 0xd2008c007001a 0x1bbc37f8235020e 0xc00680010022 0x40168015000e) (w 0x37ba008c007001a 0x11c212804b00ba 0xd200bc0010f5a 0xc0068017046a)) (q (w 0x400380110f5a 0x443d6800d01ee 0x1eb40438001000e 0x400680070022) (w 0x2a006c4b3000f 0x72008c0850c32 0x43d6800318ca 0x76c4cc8654802f))) (q (q (w 0x25c04d81bd002e 0x186405380db007a 0xf2c0258015010a 0xc4002803d1702) (w 0x13d400080850c32 0x12bc00680110166 0x3ca00bc007002a 0x1c00880170002)) (q (w 0x23c05a4017801a 0x266437f40198006 0x2e041e580170dee 0x2cc27a801900c6) (w 0x1430c80310022 0x400a8085095e 0x82002c00d000e 0x37bc05081bd114a))))) (q (q (q (w 0xc2ca8d370096 0x11c001c005001a 0x2e0058cc88023 0x1c30c80010022) (w 0x1400080d7001a 0x1c00086190016 0x340798007801a 0x1411a80030002)) (q (w 0x1c3d680470002 0xaa4001c001001a 0x1e0048002800b 0xa004c2a70005) (w 0x4c001400b801e 0x14a404886ec801b 0x1400480030a62 0x203c00080ac800b))) (q (w 0xc003800d0e3e 0xea404283208003 0x11c006800b000e 0x1000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h80 h95 h96 h109 h111 h112 h117 h123 h125 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2577220 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1332 82),(R u112 (R u109 Z2357 109) 112),Z3774⟩,⟨(R u1 Z426 1),(R u96 Z1541 96),Z2709,(R Z3962 u79 79)⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z2977,Z4049⟩,⟨(R u82 Z1109 82),(R u109 Z2102 109),Z3222,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),Z2511,(R (R Z3897 u72 72) u79 79)⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z2794,Z3981⟩,⟨Z936,(R u34 Z1916 34),(R u63 Z3023 63),Z4090⟩,⟨(R u119 Z1174 119),(R u98 Z2158 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u119 Z1174 119)⟩⟩,⟨⟨(R Z218 u133 133),(R u96 Z1433 96),Z2603,(R (R Z3919 u76 76) u79 79)⟩,⟨(R (R Z586 u16 16) u140 140),Z1752,(R (R Z2880 u55 55) u184 184),Z4011⟩,⟨(R u18 Z985 18),(R (R Z1982 u55 55) u167 167),(R Z3094 u188 188),(R Z4109 u117 117)⟩,⟨Z1239,Z2211,Z3496,Z1239⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),Z2653,(R (R Z3940 u78 78) u79 79)⟩,⟨Z691,Z1794,(R Z2934 u185 185),Z4030⟩,⟨Z1043,(R u112 Z2039 112),(R u63 Z3137 63),(R Z4144 u117 117)⟩,⟨Z1280,(R u112 Z2266 112),Z3644,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1350,(R u112 Z2367 112),Z3817⟩,⟨(R u65 Z446 65),(R u63 Z1569 63),(R (R Z2722 u55 55) u181 181),(R Z3967 u79 79)⟩,⟨(R u82 Z907 82),Z1862,Z2994,Z4054⟩,⟨Z1126,Z2114,(R (R Z3226 u125 125) u128 128),Z4164⟩⟩,⟨⟨(R u65 Z130 65),Z1397,(R Z2539 u117 117),(R Z3902 u72 72)⟩,⟨Z554,(R u98 (R u65 Z1695 65) 98),(R Z2802 u117 117),Z3985⟩,⟨Z951,(R u98 Z1932 98),(R u63 Z3030 63),(R Z4094 u117 117)⟩,⟨Z1188,Z2170,(R (R Z3290 u32 32) u48 48),Z1188⟩⟩,⟨⟨(R u65 Z233 65),(R Z1468 u157 157),(R (R Z2620 u55 55) u179 179),(R Z3924 u76 76)⟩,⟨(R (R Z591 u16 16) u140 140),Z1765,(R (R Z2884 u55 55) u184 184),Z4015⟩,⟨(R u82 Z1007 82),(R u119 Z1987 119),Z3112,Z4113⟩,⟨Z1248,(R (R Z2222 u111 111) u123 123),Z3559,Z1248⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1507,Z2673,(R Z3945 u78 78)⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 Z1800 34),Z2948,Z4034⟩,⟨Z1052,(R u112 Z2054 112),Z3191,Z4148⟩,⟨Z1286,(R u109 Z2311 109),Z3663,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1366 u155 155),(R u63 Z2402 63),Z3854⟩,⟨(R u65 Z452 65),(R u96 Z1643 96),Z2755,(R Z3973 u79 79)⟩,⟨(R u82 Z914 82),(R u109 Z1880 109),Z3003,(R Z4060 u117 117)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u34 Z2126 34),(R u63 Z3235 63),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z158,Z1414,(R u34 (R u18 Z2561 18) 34),(R Z3911 u72 72)⟩,⟨(R (R Z561 u76 76) u79 79),(R u98 Z1735 98),(R u127 (R u119 Z2841 119) 127),Z3995⟩,⟨Z963,(R u98 Z1942 98),(R u63 Z3037 63),Z4098⟩,⟨(R u96 Z1210 96),(R Z2191 u171 171),Z3325,(R u96 Z1210 96)⟩⟩,⟨⟨Z249,(R Z1473 u157 157),(R u119 Z2626 119),(R Z3932 u76 76)⟩,⟨Z621,Z1777,(R u119 Z2892 119),Z4020⟩,⟨Z1021,(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),(R Z4119 u117 117)⟩,⟨Z1260,Z2243,Z3602,Z1260⟩⟩,⟨⟨Z366,Z1520,Z2690,(R Z3954 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R Z2962 u123 123),Z4039⟩,⟨(R Z1072 u117 117),Z2068,Z3197,Z4152⟩,⟨(R u18 Z1299 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3690,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1375,(R u112 (R u80 Z2479 80) 112),Z3891⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2767,(R Z3977 u79 79)⟩,⟨Z924,Z1905,Z3015,Z4064⟩,⟨(R u119 Z1159 119),(R u98 Z2148 98),(R u63 Z3240 63),(R u119 Z1159 119)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1424,(R u98 (R u82 Z2587 82) 98),(R Z3915 u72 72)⟩,⟨Z579,(R u98 Z1742 98),(R u119 (R Z2855 u117 117) 119),(R Z4007 u117 117)⟩,⟨Z969,Z1955,Z3089,Z4102⟩,⟨(R u96 Z1226 96),(R Z2196 u171 171),Z3489,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1490,(R u119 Z2633 119),(R Z3936 u76 76)⟩,⟨(R u109 Z663 109),Z1789,Z2912,Z4026⟩,⟨Z1032,Z2021,(R u63 Z3125 63),Z4123⟩,⟨Z1268,(R u112 Z2254 112),Z3635,Z1268⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u96 Z1530 96),Z2695,(R Z3958 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z2968,(R Z4045 u117 117)⟩,⟨(R u18 Z1087 18),Z2093,(R Z3201 u190 190),Z4156⟩,⟨(R u82 Z1322 82),Z2348,Z3747,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,(R u112 (R u109 Z2358 109) 112),Z3799⟩,⟨(R Z429 u137 137),(R Z1551 u78 78),Z2710,(R Z3963 u79 79)⟩,⟨(R u82 Z902 82),Z1850,Z2989,Z4051⟩,⟨(R u82 Z1113 82),(R u109 Z2103 109),Z3223,(R Z4161 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),Z2512,(R Z3899 u72 72)⟩,⟨Z519,(R u98 (R u65 Z1689 65) 98),Z2795,Z3982⟩,⟨Z937,(R u34 Z1917 34),(R u63 Z3024 63),Z4091⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),(R u63 Z3265 63),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1438 96),(R (R Z2615 u55 55) u179 179),(R Z3921 u76 76)⟩,⟨(R (R Z587 u16 16) u140 140),Z1755,(R (R Z2881 u55 55) u184 184),Z4012⟩,⟨(R u82 Z997 82),(R (R Z1983 u55 55) u167 167),(R Z3095 u188 188),Z4110⟩,⟨Z1241,(R (R Z2217 u111 111) u123 123),Z3521,Z1241⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2654,(R Z3942 u78 78)⟩,⟨(R (R Z692 u16 16) u142 142),Z1795,(R Z2935 u185 185),Z4031⟩,⟨Z1044,(R u112 Z2042 112),(R u63 Z3139 63),Z4145⟩,⟨Z1282,(R Z2273 u76 76),Z3649,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1355,(R u112 Z2369 112),Z3823⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),(R (R Z2724 u55 55) u181 181),(R Z3968 u79 79)⟩,⟨(R u82 Z909 82),Z1868,Z2995,Z4057⟩,⟨Z1129,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),Z4165⟩⟩,⟨⟨Z139,Z1402,(R u34 (R u18 Z2551 18) 34),(R Z3905 u72 72)⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),(R Z2804 u117 117),Z3986⟩,⟨Z952,(R u98 Z1936 98),(R u63 Z3031 63),Z4095⟩,⟨Z1192,Z2175,Z3317,Z1192⟩⟩,⟨⟨(R u65 Z237 65),(R Z1469 u157 157),(R u119 Z2621 119),(R Z3927 u76 76)⟩,⟨Z618,Z1768,(R u119 Z2888 119),Z4016⟩,⟨(R u82 Z1009 82),(R u119 Z1990 119),Z3113,Z4116⟩,⟨Z1251,Z2223,Z3560,Z1251⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1508,Z2678,(R Z3948 u78 78)⟩,⟨(R (R Z697 u16 16) u142 142),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨Z1057,(R Z2060 u72 72),Z3192,Z4149⟩,⟨Z1288,(R u109 Z2320 109),Z3665,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1367 u155 155),(R u112 Z2472 112),Z3866⟩,⟨Z460,(R u96 (R u80 Z1644 80) 96),Z2757,(R Z3974 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),Z3004,Z4061⟩,⟨(R (R Z1154 u55 55) u151 151),(R u34 Z2131 34),(R u63 Z3236 63),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z159,(R Z1416 u32 32),(R u98 (R u82 Z2577 82) 98),(R Z3912 u72 72)⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1736 98),(R u127 (R u119 Z2849 119) 127),Z3996⟩,⟨Z964,(R u98 Z1943 98),Z3071,Z4099⟩,⟨(R u96 Z1213 96),(R Z2193 u171 171),Z3327,(R u96 Z1213 96)⟩⟩,⟨⟨Z261,Z1478,(R u119 Z2627 119),(R Z3933 u76 76)⟩,⟨Z626,Z1780,Z2897,Z4021⟩,⟨Z1023,Z2011,(R (R Z3120 u123 123) u128 128),Z4120⟩,⟨Z1262,(R Z2244 u48 48),Z3613,Z1262⟩⟩,⟨⟨Z372,(R Z1522 u32 32),Z2691,(R Z3955 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨(R Z1074 u117 117),Z2080,(R Z3198 u190 190),(R Z4153 u117 117)⟩,⟨(R u18 Z1306 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3691,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1381,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3892⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),Z2768,(R Z3978 u79 79)⟩,⟨Z926,(R u34 Z1906 34),Z3016,Z4080⟩,⟨(R u119 Z1162 119),(R u98 Z2151 98),(R u63 Z3242 63),(R u119 Z1162 119)⟩⟩,⟨⟨Z194,(R u96 Z1425 96),Z2594,(R Z3916 u72 72)⟩,⟨Z580,(R u98 (R Z1745 u66 66) 98),Z2859,(R Z4008 u117 117)⟩,⟨Z970,Z1958,Z3090,Z4103⟩,⟨(R Z1231 u72 72),Z2198,Z3491,(R Z1231 u72 72)⟩⟩,⟨⟨Z300,(R Z1494 u95 95),(R Z2644 u123 123),(R Z3937 u76 76)⟩,⟨(R u109 Z664 109),Z1790,Z2916,Z4027⟩,⟨Z1037,Z2027,(R u63 Z3126 63),Z4141⟩,⟨Z1273,(R u112 Z2255 112),Z3637,Z1273⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z1533,Z2696,(R Z3959 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2969,Z4046⟩,⟨(R u18 Z1094 18),Z2094,(R Z3202 u190 190),Z4157⟩,⟨(R u82 Z1323 82),Z2349,Z3756,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R u109 Z2361 109),Z3800⟩,⟨(R u65 Z437 65),(R u63 Z1566 63),Z2719,(R Z3964 u79 79)⟩,⟨(R u82 Z903 82),Z1852,Z2991,Z4052⟩,⟨(R u82 Z1115 82),Z2106,(R (R Z3224 u125 125) u128 128),Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z2513,(R Z3900 u72 72)⟩,⟨Z522,(R u98 (R u65 Z1692 65) 98),Z2799,Z3983⟩,⟨Z948,(R u34 Z1918 34),(R u63 Z3025 63),Z4092⟩,⟨Z1182,(R u98 Z2161 98),(R u63 Z3266 63),Z1182⟩⟩,⟨⟨(R u65 Z231 65),(R Z1444 u76 76),(R (R Z2616 u55 55) u179 179),(R Z3922 u76 76)⟩,⟨(R (R Z588 u16 16) u140 140),Z1763,(R (R Z2882 u55 55) u184 184),Z4013⟩,⟨(R u82 Z998 82),(R (R Z1984 u55 55) u167 167),(R Z3096 u188 188),Z4111⟩,⟨Z1242,(R (R Z2219 u111 111) u123 123),Z3525,Z1242⟩⟩,⟨⟨Z320,Z1500,Z2665,(R Z3943 u78 78)⟩,⟨(R (R Z693 u16 16) u142 142),Z1796,(R Z2938 u185 185),Z4032⟩,⟨Z1046,(R u112 Z2045 112),Z3177,Z4146⟩,⟨Z1283,(R u109 Z2307 109),Z3651,Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1363 u155 155),(R u63 Z2399 63),Z3848⟩,⟨(R u65 Z449 65),(R u63 Z1572 63),(R (R Z2726 u55 55) u181 181),(R Z3969 u79 79)⟩,⟨(R u82 Z910 82),(R Z1874 u45 45),Z2997,Z4058⟩,⟨Z1130,(R u34 Z2122 34),(R u63 Z3232 63),Z4166⟩⟩,⟨⟨Z141,Z1404,(R u34 (R u18 Z2557 18) 34),(R Z3906 u72 72)⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1730 98),(R u127 (R u119 Z2837 119) 127),Z3992⟩,⟨Z960,(R u98 Z1937 98),(R u63 Z3035 63),Z4096⟩,⟨Z1198,Z2183,Z3318,Z1198⟩⟩,⟨⟨(R u65 Z238 65),(R Z1470 u157 157),Z2623,(R Z3928 u76 76)⟩,⟨Z619,Z1769,(R u119 Z2889 119),Z4017⟩,⟨(R u82 Z1010 82),(R u119 Z1994 119),Z3117,Z4117⟩,⟨Z1254,Z2227,Z3582,Z1254⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1510,Z2681,(R Z3949 u78 78)⟩,⟨Z739,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z1063,Z2064,Z3193,Z4150⟩,⟨(R u18 Z1290 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3668,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1369,(R u112 (R u80 Z2474 80) 112),Z3868⟩,⟨Z471,(R u96 (R u80 Z1646 80) 96),Z2761,(R Z3975 u79 79)⟩,⟨Z917,(R u109 Z1893 109),Z3010,Z4062⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2140 u170 170),(R u63 Z3237 63),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1420 u32 32),(R u98 (R u82 Z2583 82) 98),(R (R Z3913 u72 72) u117 117)⟩,⟨Z568,(R u98 Z1737 98),(R u127 (R u119 Z2850 119) 127),Z4004⟩,⟨Z965,(R u98 Z1944 98),Z3073,Z4100⟩,⟨(R u96 Z1217 96),(R Z2194 u171 171),Z3328,(R u96 Z1217 96)⟩⟩,⟨⟨Z262,Z1479,Z2630,(R Z3934 u76 76)⟩,⟨Z630,Z1781,Z2901,Z4022⟩,⟨Z1025,Z2015,(R (R Z3122 u123 123) u128 128),Z4121⟩,⟨Z1265,(R u112 Z2250 112),Z3632,Z1265⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R u96 Z1527 96),Z2692,(R (R Z3956 u78 78) u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2965,Z4043⟩,⟨(R Z1075 u117 117),(R Z2089 u45 45),(R Z3199 u190 190),Z4154⟩,⟨(R u82 Z1316 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3697,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1388 u95 95),Z2488,(R (R Z3895 u72 72) u76 76)⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),Z2779,(R Z3979 u79 79)⟩,⟨Z934,(R u34 Z1910 34),Z3017,Z4081⟩,⟨(R u119 Z1168 119),(R u98 Z2154 98),(R u63 Z3243 63),(R u119 Z1168 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1427 96),Z2597,(R Z3917 u72 72)⟩,⟨Z581,Z1746,Z2874,Z4009⟩,⟨(R u18 Z974 18),Z1959,(R Z3092 u188 188),Z4107⟩,⟨Z1235,Z2200,Z3493,Z1235⟩⟩,⟨⟨Z307,(R (R Z1495 u95 95) u125 125),Z2647,(R Z3938 u76 76)⟩,⟨(R (R Z665 u78 78) u79 79),Z1792,Z2932,Z4028⟩,⟨Z1038,Z2030,(R u63 Z3128 63),Z4142⟩,⟨Z1274,Z2257,Z3639,Z1274⟩⟩,⟨⟨Z406,Z1535,Z2697,(R Z3960 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2971,Z4047⟩,⟨(R u82 Z1103 82),(R u109 Z2096 109),Z3220,(R Z4158 u117 117)⟩,⟨(R u82 Z1325 82),(R (R Z2350 u45 45) u48 48),Z3765,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1343,(R u109 Z2363 109),Z3816⟩,⟨(R u65 Z443 65),(R u63 Z1568 63),(R (R Z2721 u55 55) u181 181),(R Z3965 u79 79)⟩,⟨(R u82 Z906 82),Z1855,Z2992,Z4053⟩,⟨(R u82 Z1120 82),(R u109 Z2109 109),(R (R Z3225 u125 125) u128 128),Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R Z2537 u117 117),(R Z3901 u72 72)⟩,⟨Z531,(R u98 (R u65 Z1694 65) 98),(R Z2800 u117 117),Z3984⟩,⟨Z949,(R u34 Z1922 34),(R u63 Z3029 63),(R Z4093 u117 117)⟩,⟨Z1185,Z2166,(R u63 Z3269 63),Z1185⟩⟩,⟨⟨(R u65 Z232 65),Z1447,(R (R Z2619 u55 55) u179 179),(R Z3923 u76 76)⟩,⟨(R (R Z590 u16 16) u140 140),Z1764,(R (R Z2883 u55 55) u184 184),Z4014⟩,⟨(R u82 Z1000 82),Z1985,Z3111,Z4112⟩,⟨Z1247,(R (R Z2221 u111 111) u123 123),Z3553,Z1247⟩⟩,⟨⟨Z342,Z1506,Z2671,(R Z3944 u78 78)⟩,⟨(R (R Z694 u16 16) u142 142),Z1799,Z2947,Z4033⟩,⟨Z1051,(R u112 Z2051 112),Z3190,Z4147⟩,⟨Z1285,(R u109 Z2309 109),Z3661,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1364 u155 155),(R u63 Z2401 63),Z3849⟩,⟨(R u65 Z450 65),(R u63 Z1573 63),Z2753,(R Z3970 u79 79)⟩,⟨(R u82 Z912 82),(R Z1877 u45 45),Z2998,Z4059⟩,⟨(R (R Z1151 u55 55) u151 151),(R u34 Z2125 34),(R u63 Z3233 63),Z4167⟩⟩,⟨⟨Z146,Z1410,(R u34 (R u18 Z2560 18) 34),(R Z3907 u72 72)⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1732 98),(R u127 (R u119 Z2840 119) 127),Z3994⟩,⟨Z961,(R u98 Z1938 98),(R u63 Z3036 63),Z4097⟩,⟨Z1201,Z2185,Z3321,Z1201⟩⟩,⟨⟨(R u65 Z239 65),(R Z1471 u157 157),Z2624,(R Z3929 u76 76)⟩,⟨Z620,Z1770,(R u119 Z2891 119),Z4018⟩,⟨(R u82 Z1011 82),(R u119 Z1996 119),(R (R Z3118 u123 123) u128 128),Z4118⟩,⟨Z1259,Z2233,Z3587,Z1259⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1519,Z2682,(R Z3950 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R Z1071 u117 117),Z2067,Z3196,Z4151⟩,⟨(R u18 Z1293 18),(R (R u109 Z2324 109) u111 111),Z3689,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R u112 (R u80 Z2476 80) 112),Z3890⟩,⟨Z472,(R u96 (R u80 Z1649 80) 96),Z2762,(R (R Z3976 u79 79) u117 117)⟩,⟨Z922,(R Z1901 u117 117),Z3013,Z4063⟩,⟨Z1156,(R u98 Z2145 98),(R u63 Z3239 63),Z1156⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u96 Z1421 96),(R u98 (R u82 Z2586 82) 98),(R Z3914 u72 72)⟩,⟨Z573,(R u98 Z1739 98),(R u127 (R u119 Z2852 119) 127),Z4006⟩,⟨Z966,(R u98 Z1948 98),Z3088,Z4101⟩,⟨(R u96 Z1223 96),(R Z2195 u171 171),Z3488,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1481,(R u119 Z2632 119),(R (R Z3935 u76 76) u117 117)⟩,⟨Z632,Z1782,(R Z2911 u128 128),Z4023⟩,⟨Z1027,Z2018,(R Z3123 u128 128),Z4122⟩,⟨Z1267,Z2252,Z3633,Z1267⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u96 Z1528 96),Z2693,(R Z3957 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2966,Z4044⟩,⟨Z1076,(R u109 Z2091 109),(R Z3200 u190 190),Z4155⟩,⟨(R u82 Z1319 82),Z2329,Z3729,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2499,(R (R Z3896 u72 72) u78 78)⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),Z2793,(R Z3980 u79 79)⟩,⟨Z935,(R u34 Z1911 34),(R u63 Z3019 63),Z4082⟩,⟨(R u119 Z1171 119),(R u98 Z2157 98),(R u63 Z3246 63),(R u119 Z1171 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1429,Z2598,(R (R Z3918 u76 76) u78 78)⟩,⟨Z585,Z1751,Z2879,Z4010⟩,⟨(R u18 Z981 18),(R (R Z1979 u55 55) u167 167),(R Z3093 u188 188),Z4108⟩,⟨Z1236,Z2205,Z3495,Z1236⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),Z2652,(R Z3939 u76 76)⟩,⟨Z690,Z1793,(R Z2933 u185 185),(R Z4029 u117 117)⟩,⟨Z1039,(R Z2032 u48 48),(R u63 Z3135 63),(R Z4143 u117 117)⟩,⟨Z1277,(R u112 Z2261 112),Z3641,Z1277⟩⟩,⟨⟨(R u1 Z414 1),(R u96 Z1539 96),Z2699,(R Z3961 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2972,Z4048⟩,⟨(R u82 Z1107 82),(R u109 Z2097 109),Z3221,(R Z4159 u117 117)⟩,⟨(R u82 Z1329 82),(R u112 (R u109 Z2356 109) 112),Z3773,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
