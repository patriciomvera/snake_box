import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133053792796736) (lf 90119) (lf 90119)) (lf 12685025453) (lf 14698602707) (lf 16980549821)) (node (node (lf 10537345173) (lf 138554706460786) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 9150593986187843240136) (lf 3506491)) (node (lf 51129237069845) (lf 68723839311931) (lf 133056612303075) (lf 3252619)) (node (lf 123705863938193) (lf 126458200129735) (lf 201218144944230) (lf 138548935098396))) (node (node (node (lf 5033271307) (lf 126458199326806) (lf 5033271307) (lf 5033271307)) (lf 62126769446957) (lf 16443449557) (lf 3293443)) (node (lf 10671562903) (lf 35737953558569) (lf 120410617757850) (lf 3342663)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 128108608643271) (lf 83572547584016)) (node (lf 1482921) (lf 1663051) (lf 1666395090623021106) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 15369764960) (lf 17043571204103) (lf 17043571204103)) (lf 63225878454323) (lf 118761685926038) (lf 3391773)) (node (lf 119307280507017) (lf 106115288719513) (lf 123709890977997) (lf 3391835)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 136904835915977) (lf 138548129792016)) (node (lf 7046766631) (lf 7315496973) (lf 112434676557187076642734132) (lf 119858981978166))) (node (node (node (lf 792721505079378056) (lf 16644874360) (lf 792721505079378056) (lf 792721505079378056)) (lf 3825639475) (lf 66526963769369) (lf 3326247)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3342691)) (node (lf 53330676293657) (lf 630857) (lf 129758144315562) (lf 138548666662936)) (node (lf 15772000427) (lf 6510157841) (lf 13872496542763149099064) (lf 15369453626)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 1744981) (lf 1139544861982818492)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 51133398278171) (lf 3408193)) (node (lf 86322065875085) (lf 68723570860061) (lf 958565) (lf 3449251)) (node (lf 123708011454617) (lf 7047028807) (lf 925801) (lf 105563719991326))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (lf 11216124826914660876304) (lf 16443416725) (lf 3514795)) (node (lf 118209782161559) (lf 66524279136281) (lf 68725987057755) (lf 3211601)) (node (lf 1288047087694594070) (lf 139101174472861) (lf 127558852821190) (lf 102264245534736)) (node (lf 1876149) (lf 129207314784459) (lf 134156727894194) (lf 14362001443))) (node (node (node (lf 1187983) (lf 133055940280416) (lf 1187983) (lf 1187983)) (lf 102816619602099) (lf 53332287348821) (lf 3408159)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 121510733455517) (lf 3244381)) (node (lf 53328528793625) (lf 106115557105825) (lf 7315742795) (lf 102264782405656)) (node (lf 12416524455) (lf 15906611405) (lf 139104664576213) (lf 126456051843126))) (node (node (node (lf 1466517) (lf 15435956326) (lf 1466517) (lf 1466517)) (lf 7852204085) (lf 136903762043093) (lf 3162419)) (node (lf 102815008792731) (lf 103916399648923) (lf 6510288929) (lf 3309933)) (node (lf 106113677910173) (lf 1876169) (lf 68726792478765) (lf 102265050841116)) (node (lf 1417261) (lf 1728595) (lf 16712016089) (lf 133053390143546)))) (node (node (node (node (lf 4764917767) (lf 917571) (lf 4764917767) (lf 4764917767)) (lf 11879637135) (lf 7852466261) (lf 2040033)) (node (lf 30238650343447) (lf 828762948696850582) (lf 1558295504352788506) (lf 3547567)) (node (lf 121508719763613) (lf 106115557187765) (lf 2007269) (lf 3219847)) (node (lf 319523) (lf 7047159881) (lf 7584194609) (lf 123155906297886))) (node (node (node (lf 42333143965709) (lf 15369715802) (lf 42333143965709) (lf 42333143965709)) (lf 11879653521) (lf 1540279456911474758) (lf 3178773)) (node (lf 963870386419859607) (lf 66524816023593) (lf 51133398229021) (lf 3359063)) (node (lf 720663361889681550) (lf 9298023808194401697948) (lf 127008761233574) (lf 119856431841296)) (node (lf 10847144904496058220550) (lf 630859) (lf 68727597867123) (lf 917539))) (node (node (node (lf 79724190736521) (lf 15436914790) (lf 79724190736521) (lf 79724190736521)) (lf 133603213615283) (lf 53332287348761) (lf 3178789)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 139103322218709) (lf 3408225)) (node (lf 18143888220177) (lf 12953526449) (lf 7181459499) (lf 119856968712216)) (node (lf 11879653513) (lf 13624729743) (lf 9298262528114529304756) (lf 136351656640566))) (node (node (node (lf 1728663) (lf 15704391786) (lf 1728663) (lf 1728663)) (lf 16443154611) (lf 136903762043081) (lf 3424567)) (node (lf 120409073885339) (lf 103366643826858) (lf 15101272225) (lf 3359091)) (node (lf 123705863954585) (lf 125358554317000) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 7315234859) (lf 63228026216531) (lf 1121530463204868280) (lf 117660629778496)))) (node (node (node (node (lf 109962438246537) (lf 119861129461846) (lf 109962438246537) (lf 109962438246537)) (lf 11812520078) (lf 14564368595) (lf 3162371)) (node (lf 47830836371463) (lf 100617260679318) (lf 990912328639266970) (lf 3260741)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 6913024071) (lf 3441021)) (node (lf 368681) (lf 13490512009) (lf 63228563054643) (lf 128653464518686))) (node (node (node (lf 112161729937549) (lf 133055537627226) (lf 112161729937549) (lf 112161729937549)) (lf 864788446778294416) (lf 119311441748167) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 106115288719541) (lf 68725987057693) (lf 3539287)) (node (lf 87421510402190) (lf 1581121) (lf 66527500754985) (lf 128652524994576)) (node (lf 15503646887) (lf 761933) (lf 68727597867093) (lf 102266795671606))) (node (node (node (lf 6493974569610265067656) (lf 1876080) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16308953267) (lf 66526963769429) (lf 3326245)) (node (lf 50029859676187) (lf 9150449853405299277976) (lf 139103322218653) (lf 3539297)) (node (lf 53328528777233) (lf 581699) (lf 129207851638955) (lf 128653061865496)) (node (lf 15637749897) (lf 13557612686) (lf 1693419988130267224) (lf 117660227125306))) (node (node (node (lf 945853788618670228) (lf 16241279088) (lf 945853788618670228) (lf 945853788618670228)) (lf 12685058197) (lf 136903762026649) (lf 3277113)) (node (lf 14698373275) (lf 1548349) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 88521223381137) (lf 14430052551) (lf 1135037413527748780) (lf 128653330300956)) (node (lf 11879686315) (lf 133605361361107) (lf 1711436585662906428) (lf 15369502784))))) (node (node (node (node (node (lf 1161964990027087878) (lf 136352327729216) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 11879686285) (lf 16309215443) (lf 16980484285)) (node (node (lf 14295441557) (lf 138555109113976) (lf 14295441557) (lf 14295441557)) (lf 1396146674501828646) (lf 9150593986187843141784) (lf 3522875)) (node (lf 51131384569877) (lf 68723570860085) (lf 827491) (lf 3375481)) (node (lf 123708011454621) (lf 1646665) (lf 7584194665) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 35737416572945) (lf 14564368533) (lf 3326211)) (node (lf 12282175639) (lf 35737953558553) (lf 1810525) (lf 3162443)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 128108608643239) (lf 85771570872336)) (node (lf 1876137) (lf 12175328511995280900106) (lf 134706483716307) (lf 12214255651))) (node (node (node (lf 1215980696489771014) (lf 126458870415456) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 63225878470707) (lf 118761685827734) (lf 3490077)) (node (lf 101715094446217) (lf 136902151184567) (lf 139103322218715) (lf 3440987)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 136904835915945) (lf 85772107743256)) (node (lf 3825606697) (lf 14832738507) (lf 139104933028083) (lf 123157516910646))) (node (node (node (lf 792721505079361672) (lf 16912449637) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852171315) (lf 103971162662587912732344344) (lf 3244331)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3359079)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 129207784521898) (lf 86871887822876)) (node (lf 129205167038635) (lf 7584096273) (lf 16712114409) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 6241820755) (lf 2072825)) (node (lf 117108525703317) (lf 101717107957927) (lf 1558296054712647754) (lf 3440961)) (node (lf 103914386186389) (lf 68723839311925) (lf 1876195) (lf 3506553)) (node (lf 8264866511433774596240) (lf 729161) (lf 7584161841) (lf 10603749406))) (node (node (node (lf 5033385995) (lf 138552827412566) (lf 5033385995) (lf 5033385995)) (lf 12953460909) (lf 9003002018649834406036) (lf 3547567)) (node (lf 12282224791) (lf 35737953542169) (lf 53332555816989) (lf 3244369)) (node (lf 1288047087694594062) (lf 139100905971869) (lf 127558852821158) (lf 105562780467216)) (node (lf 125356406571176) (lf 15772377291) (lf 134156727763122) (lf 14630469667))) (node (node (node (lf 1302671) (lf 136354475212896) (lf 1302671) (lf 1302671)) (lf 12282405043) (lf 66526426882133) (lf 3440927)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 139103053766861) (lf 3277149)) (node (lf 35736342749201) (lf 12953559217) (lf 7315742763) (lf 105563317338136)) (node (lf 11342766217) (lf 14832738445) (lf 139104664576181) (lf 128655075131446))) (node (node (node (lf 1728661) (lf 133056342933606) (lf 1728661) (lf 1728661)) (lf 7852236853) (lf 119311441764505) (lf 3309875)) (node (lf 120407194837147) (lf 103916399583387) (lf 1585320401323098144) (lf 3342701)) (node (lf 123705863954589) (lf 1745101) (lf 68727060930637) (lf 105563585773596)) (node (lf 3288703019) (lf 50033618231379) (lf 16712016057) (lf 136351925076026)))) (node (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 11476983951) (lf 5973385237) (lf 2040001)) (node (lf 47830836387863) (lf 101167352135846) (lf 121510733439179) (lf 3178821)) (node (lf 103914386137229) (lf 106115557187757) (lf 1892455) (lf 3375485)) (node (lf 352291) (lf 7047028745) (lf 1990771) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 126458467762266) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 1540279456911474710) (lf 3277077)) (node (lf 1253401) (lf 66524816023577) (lf 68725718605853) (lf 3408215)) (node (lf 87971601793174) (lf 9298023808194401632412) (lf 1908841) (lf 123154966773776)) (node (lf 12282306727) (lf 6241755211) (lf 66528306159701) (lf 16241279011))) (node (node (node (lf 97316511015053) (lf 15704342629) (lf 97316511015053) (lf 97316511015053)) (lf 16308936883) (lf 66526426882121) (lf 3195173)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 123709890928797) (lf 3440993)) (node (lf 35736342732825) (lf 12953526433) (lf 7181262891) (lf 123155503644696)) (node (lf 15637815465) (lf 1654982) (lf 9298276040562678857908) (lf 138550679928886))) (node (node (node (lf 1466523) (lf 133056611369066) (lf 1466523) (lf 1466523)) (lf 12685090997) (lf 119311441666201) (lf 3506487)) (node (lf 12550660251) (lf 103366643826842) (lf 123709823844512) (lf 3391859)) (node (lf 106113677910161) (lf 1630279) (lf 139104127639757) (lf 123155772080156)) (node (lf 3288702989) (lf 12470512451469814947906) (lf 2072701) (lf 119859653066816)))) (node (node (node (node (lf 109962438312073) (lf 123159664394326) (lf 109962438312073) (lf 109962438312073)) (lf 11409866894) (lf 14832804051) (lf 3187075)) (node (lf 47832447049751) (lf 1515577) (lf 120960977617050) (lf 3293509)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 6913024039) (lf 3506557)) (node (lf 434221) (lf 15638143177) (lf 1666395641519816786) (lf 10604118046))) (node (node (node (lf 112161730035853) (lf 136354072559706) (lf 112161730035853) (lf 112161730035853)) (lf 1466419) (lf 118211661586583) (lf 3490073)) (node (lf 84122774184073) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3211609)) (node (lf 1318945) (lf 35738222010417) (lf 66528037642313) (lf 9664593936)) (node (lf 126456052383911) (lf 893005) (lf 68727597867061) (lf 105565330604086))) (node (node (node (lf 720655664502898824) (lf 16241279077) (lf 720655664502898824) (lf 720655664502898824)) (lf 16308986035) (lf 53332287332377) (lf 3162407)) (node (lf 50031738724379) (lf 1531963) (lf 139103053717661) (lf 3162467)) (node (lf 53330676293661) (lf 614467) (lf 129758144512202) (lf 10201464856)) (node (lf 1400875) (lf 7584096333) (lf 1693419988130267192) (lf 119859250413626))) (node (node (node (lf 1220629) (lf 16643981424) (lf 1220629) (lf 1220629)) (lf 16443220149) (lf 123709622395033) (lf 3359035)) (node (lf 981886983952629915) (lf 35738222026805) (lf 133606435250403) (lf 3277173)) (node (lf 106113677893785) (lf 15503794375) (lf 925803) (lf 10469900316)) (node (lf 12684992683) (lf 14698586323) (lf 1711436585126035516) (lf 126456722931776))))) (node (node (node (node (node (lf 1006706695) (lf 138551351017536) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 16309248211) (lf 16980353213)) (node (lf 12147990677) (lf 1396146674501828630) (lf 9150593986187708924056) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 860261) (lf 3408249)) (node (lf 106113677861009) (lf 598087) (lf 925805) (lf 100066161770526))) (node (node (node (lf 2885804043) (lf 14362214486) (lf 2885804043) (lf 2885804043)) (lf 62126769446953) (lf 16443482325) (lf 3350935)) (node (lf 14429659287) (lf 66524816023607) (lf 53332555817045) (lf 3260747)) (node (lf 1302559) (lf 106115557073053) (lf 128108608413863) (lf 86871082516496)) (node (lf 1482925) (lf 14698520779) (lf 134706483716275) (lf 12482723875))) (node (node (node (lf 10671497359) (lf 128657893703776) (lf 10671497359) (lf 10671497359)) (lf 11289920813158069854242) (lf 118211594469526) (lf 3522845)) (node (lf 119307280490633) (lf 101717107875993) (lf 123709890977949) (lf 3490139)) (node (lf 18144022437905) (lf 11806208974138999439392) (lf 1117020815994978472) (lf 86871619387416)) (node (lf 7046766601) (lf 15906480331) (lf 136905641320661) (lf 12214640694))) (node (node (node (lf 1237141) (lf 16913309820) (lf 1237141) (lf 1237141)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3326251)) (node (lf 10404369013426366930954) (lf 1414162721943142426) (lf 1843297) (lf 3309929)) (node (lf 88521357631641) (lf 1679561) (lf 1941613) (lf 10469269532)) (node (lf 15772115115) (lf 1513271053890715720) (lf 16712114393) (lf 128655343566906)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 11879669927) (lf 7852433491) (lf 2072801)) (node (lf 1237015) (lf 101717107957911) (lf 1558296054712647706) (lf 3506497)) (node (lf 103914386186381) (lf 68723839311917) (lf 1908965) (lf 3539321)) (node (lf 8265006124671624773776) (lf 860233) (lf 925745) (lf 117658348077086))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (lf 11879686289) (lf 1761367) (lf 3383707)) (node (lf 14429708439) (lf 66524816023605) (lf 68725718605909) (lf 3162451)) (node (lf 1288047087694561294) (lf 139100905906333) (lf 1044962122311188646) (lf 9664225296)) (node (lf 1368103) (lf 128657491853515) (lf 133605831098546) (lf 15435874339))) (node (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 53332287348809) (lf 3490079)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 121510733389981) (lf 3318163)) (node (lf 53328528793617) (lf 12953559201) (lf 59930564976683) (lf 10201096216)) (node (lf 15637749927) (lf 15906480269) (lf 134706483601589) (lf 12214730806))) (node (node (node (lf 1269911) (lf 136354877866086) (lf 1269911) (lf 1269911)) (lf 12416622771) (lf 123709622509769) (lf 3359031)) (node (lf 12550643867) (lf 102816351084699) (lf 15101305049) (lf 3244399)) (node (lf 88521357598865) (lf 1876173) (lf 68727060930605) (lf 10469531676)) (node (lf 4094009387) (lf 63227757764691) (lf 16711884985) (lf 138550948364346)))) (node (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 11812552870) (lf 6241820693) (lf 1843393)) (node (lf 47832447000599) (lf 101167352135830) (lf 121510733373595) (lf 3195205)) (node (lf 121506572181645) (lf 106115557187741) (lf 7047274567) (lf 3391869)) (node (lf 417827) (lf 14564270279) (lf 64329148555315) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 128657491050586) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 1540279456911376406) (lf 3293461)) (node (lf 48930482233367) (lf 66524279021593) (lf 68725987057749) (lf 3424599)) (node (lf 87971601793166) (lf 9298010295745849426076) (lf 66528037642343) (lf 15369109520)) (node (lf 15503532199) (lf 7315497035) (lf 68727329415253) (lf 16643981347))) (node (node (node (lf 97316511015049) (lf 15705350250) (lf 97316511015049) (lf 97316511015049)) (lf 12550856883) (lf 48934106505241) (lf 3227941)) (node (lf 1269787) (lf 9150449853405433594024) (lf 139103322218701) (lf 3490145)) (node (lf 53328528777241) (lf 12953460897) (lf 130307900334251) (lf 15369175064)) (node (lf 12416524425) (lf 1654926) (lf 2039929) (lf 105565599039546))) (node (node (node (lf 1728667) (lf 136355146301546) (lf 1728667) (lf 1728667)) (lf 12416622741) (lf 136903762043033) (lf 3522871)) (node (lf 14698143899) (lf 103366643761306) (lf 1859683) (lf 3424627)) (node (lf 123705863954577) (lf 56630687899719) (lf 139104127639725) (lf 15369207836)) (node (lf 7315267629) (lf 133605092925651) (lf 1711436585663037532) (lf 123158187999296)))) (node (node (node (node (lf 1006739467) (lf 14362124374) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 16443416787) (lf 3195139)) (node (lf 47832446984199) (lf 35737953558581) (lf 120960977551514) (lf 3342661)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 6912794663) (lf 3539325)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1666395641519816754) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 118761685926086) (lf 3522841)) (node (lf 101715094462613) (lf 136901614297269) (lf 105181121531399715324264476) (lf 3342681)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 66528037642281) (lf 133050571571216)) (node (lf 1384489) (lf 630797) (lf 112434528969722038816768052) (lf 12214362166))) (node (node (node (lf 792713258540826760) (lf 16242221170) (lf 792713258540826760) (lf 792713258540826760)) (lf 1089973376620331187) (lf 66526963769417) (lf 3211559)) (node (lf 32437673615371) (lf 33539064487963) (lf 139103053652125) (lf 3260771)) (node (lf 35736342700049) (lf 680003) (lf 129758144512170) (lf 133051108442136)) (node (lf 10994736873683535806474) (lf 6510190609) (lf 1693419988130136120) (lf 123157785346106))) (node (node (node (lf 1243039680132481045) (lf 16912449648) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 16443154581) (lf 136904298930329) (lf 3391803)) (node (lf 1286173) (lf 35738222026797) (lf 128658297356515) (lf 3309941)) (node (lf 123705863938201) (lf 127008023060679) (lf 925799) (lf 133051376877596)) (node (lf 11611234445) (lf 16309199059) (lf 16980549869) (lf 128655746220096))))) (node (node (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 1089990970954121427) (lf 139104664395965)) (node (lf 14295474325) (lf 1396146674501730326) (lf 1794139) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 893029) (lf 3424633)) (node (lf 123705863905425) (lf 5973286983) (lf 7584194609) (lf 102265185058846))) (node (node (node (lf 5033287691) (lf 133055269191766) (lf 5033287691) (lf 5033287691)) (lf 62126769446929) (lf 14832803989) (lf 3449251)) (node (lf 118208171548823) (lf 66524279136297) (lf 53332555817037) (lf 3342667)) (node (lf 18144022454295) (lf 139101174472877) (lf 127008828350631) (lf 100065222246416)) (node (lf 1876141) (lf 15772262603) (lf 134156727894226) (lf 12885426211))) (node (node (node (lf 10671497359) (lf 15033303136) (lf 10671497359) (lf 10671497359)) (lf 11289920815357093109794) (lf 1777753) (lf 3359007)) (node (lf 119309428007049) (lf 136901614297257) (lf 139103053766869) (lf 3539291)) (node (lf 35736342749209) (lf 12953559225) (lf 1925227) (lf 100065759117336)) (node (lf 11879653543) (lf 13758980237) (lf 136905641320629) (lf 15369420854))) (node (node (node (lf 1269909) (lf 128658296356966) (lf 1269909) (lf 1269909)) (lf 3825639445) (lf 123709622509781) (lf 3211569)) (node (lf 10671595675) (lf 103916399648939) (lf 6510321753) (lf 3244397)) (node (lf 88521357631633) (lf 1745097) (lf 68727060930667) (lf 100066027552796)) (node (lf 128655344107691) (lf 1513271052548505616) (lf 16712114361) (lf 12483166266)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 11879669903) (lf 6241853525) (lf 2072769)) (node (lf 17044108140551) (lf 101717107859607) (lf 1558296054712582170) (lf 3522881)) (node (lf 121506572230797) (lf 68723839311901) (lf 1941733) (lf 3187075)) (node (lf 8265006124671490523280) (lf 598025) (lf 62129722695729) (lf 119857371365406))) (node (node (node (lf 15944059559947) (lf 14630559834) (lf 15944059559947) (lf 15944059559947)) (lf 12953460905) (lf 48934106587159) (lf 3244303)) (node (lf 14429905047) (lf 35737953443865) (lf 68725718605901) (lf 3342675)) (node (lf 1288046537603203086) (lf 9298023808194401697964) (lf 127558852591782) (lf 117657408552976)) (node (lf 56628540153895) (lf 1679437) (lf 2007157) (lf 15704342563))) (node (node (node (lf 3288473609) (lf 15435874405) (lf 3288473609) (lf 3288473609)) (lf 12550840499) (lf 66526963769431) (lf 3522847)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 139103053766813) (lf 3375457)) (node (lf 53330676293663) (lf 106115288670369) (lf 7181459531) (lf 117657945423896)) (node (lf 12416589993) (lf 1062970472097464460) (lf 9298276040563618513108) (lf 133053121708086))) (node (node (node (lf 1466519) (lf 138553901154406) (lf 1466519) (lf 1466519)) (lf 12685058227) (lf 123709622509721) (lf 3408183)) (node (lf 14698127515) (lf 846779546229620890) (lf 15101304993) (lf 3285391)) (node (lf 106113677910169) (lf 1876181) (lf 68726792233005) (lf 117658213859356)) (node (lf 3020251149) (lf 63228026200147) (lf 136904835801273) (lf 12885450816)))) (node (node (node (node (lf 110511187435657) (lf 16912449603) (lf 110511187435657) (lf 110511187435657)) (lf 11812552846) (lf 7852433429) (lf 138555109933248)) (node (lf 30238650327047) (lf 101167352037526) (lf 120960977617098) (lf 3227973)) (node (lf 121508719730829) (lf 139101174472891) (lf 7047274535) (lf 3416479)) (node (lf 811043) (lf 15638012103) (lf 64329148424243) (lf 126454441230366))) (node (node (node (lf 112711552966797) (lf 14630649946) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 1540278906820018198) (lf 3326231)) (node (lf 84628054252200188107210772) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3490135)) (node (lf 87971601760398) (lf 9298023808193998979228) (lf 66527500755017) (lf 126453501706256)) (node (lf 127005875314855) (lf 5167996941) (lf 68727329415221) (lf 16912449571))) (node (node (node (lf 97316510998665) (lf 917605) (lf 97316510998665) (lf 97316510998665)) (lf 133603213631667) (lf 66526426882073) (lf 3309861)) (node (lf 32437673631771) (lf 9150418326558640242840) (lf 123709890863261) (lf 3514795)) (node (lf 35736342732817) (lf 869298094524989600) (lf 130307900137643) (lf 126454038577176)) (node (lf 15637881001) (lf 1622158) (lf 66528305946681) (lf 12482797626))) (node (node (node (lf 1728691) (lf 138554169589866) (lf 1728691) (lf 1728691)) (lf 16443187381) (lf 123709622493337) (lf 3211577)) (node (lf 120409073901723) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 123708011454623) (lf 12027736542807803314182) (lf 130307900154029) (lf 126454307012636)) (node (lf 7315365933) (lf 14430150867) (lf 1711436585663037500) (lf 12885729344)))) (node (node (node (node (lf 2885787659) (lf 15369683030) (lf 2885787659) (lf 2885787659)) (lf 35737416605713) (lf 14832836821) (lf 3227907)) (node (lf 10256777031044749778950) (lf 66524279136309) (lf 990912328639266970) (lf 3211591)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 13208337187768711561254) (lf 3383707)) (node (lf 1417385) (lf 15638012041) (lf 1666395641519685682) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 15033213024) (lf 17043571204107) (lf 17043571204107)) (lf 63225610018867) (lf 972895731106496662) (lf 3244315)) (node (lf 101715094462601) (lf 106115288719529) (lf 123709890978005) (lf 3359067)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 108807456308923179341512744) (lf 136349106503696)) (node (lf 3825541159) (lf 7315628109) (lf 112434676543674628493180980) (lf 117659958689846))) (node (node (node (lf 792721505079378060) (lf 16643981413) (lf 792721505079378060) (lf 792721505079378060)) (lf 1482805) (lf 53332287234073) (lf 3309863)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3309923)) (node (lf 53328528744465) (lf 811075) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 12550774955) (lf 7584096329) (lf 1693419987324829752) (lf 12483076154))) (node (node (node (lf 1243039680132513813) (lf 136355683172466) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 9002857885867424759956) (lf 136903761928345) (lf 3440955)) (node (lf 51129505521691) (lf 35738222026781) (lf 133056343867619) (lf 3342709)) (node (lf 106113677893777) (lf 15503909063) (lf 876647) (lf 136349911810076)) (node (lf 15906218155) (lf 133605361377491) (lf 16980549853) (lf 12885819456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cda442c3ff0879 0x22262be88878092 0xde4445c4030879 0x223e1d38371111b) (w 0x191a371c71f0dc5 0x224e34388918e3e 0x29422048958252 0xe9c2ad85a3112f)) (q (w 0x14442e4837906e2 0x212a44cc4470bfa 0x1d5a44dc8430a6a 0x1c7c343489d88c2) (w 0x211c230875a913f 0x38409448a190f6 0x229603682f29147 0x1a3a453c04907a9))) (q (q (w 0x2274421468f8c56 0x18a4346489d90da 0x2272454c64d0686 0x2264455c8a10afa) (w 0x2266306860b06fe 0x1a2c456c7090e0d 0x111c44c888a915f 0x22c607087dc9133)) (q (w 0x1e4417981470252 0xeac41680ad00da 0x13ec29448b3811a 0x182c299889b116b) (w 0x222a44dc60d108e 0x15f4421488b8736 0x18344238529116f 0x17241d383711116)))) (q (q (q (w 0x1112445c3d30a22 0x222c2d185a51166 0x1784381862d0c8e 0x16bc3a982b307a6) (w 0x183442588990c02 0x11122f0c89b0c16 0x11cc1b8488b814a 0x156c1d3888f1137)) (q (w 0x17f4288888b0b46 0x2244381488b8b92 0x1b4a447c5dd025a 0x22e638388b38e12) (w 0x1f8a29ac5350bb1 0x16b245dc83301c2 0x100c22288bd80de 0x230644886ce917f))) (q (q (w 0x21ec3e682a50bb9 0x191c31687030afa 0x1e6a461c14f025a 0x230e46188c58afa) (w 0x223a463c71f0e05 0x1d5c3cb81610566 0x2b405788c310da 0x11141eb808d007a)) (q (w 0x178445f84fb0b46 0x226430585af1116 0x222e01e83d48bc3 0x19ea447c71f0d9d) (w 0xf8c39b48bf8e3e 0x1c92464c8691187 0x23363cd88cb87c6 0x67434d86cd0cad))))) (q (q (q (q (w 0xbec468c363119f 0xcfc1f084a5043e 0x6f40b184eb0686 0x78445381ab0e76) (w 0x1c1c313868b0da6 0x1f343f382a50bba 0x204442b887b106e 0x16bc288857d0f62)) (q (w 0x2322469c3a7075e 0xdfc30588d3114e 0x17fc24b85fd0ac2 0x14441bc8371074e) (w 0x2356384868a91a7 0xe9c2b081e511a5 0x17f4288837906e2 0x235e0f081aa91a7))) (q (q (w 0x236614c82950392 0x17f42b088d3015e 0x14441bc8371074e 0x236e45b884691a7) (w 0x156c2d185a511a6 0xdfc1bc8371074e 0x183428888990bc2 0x17862e585c90bfa)) (q (w 0x14c429481cd11ad 0x234e288889986f6 0x234c46ec57d1041 0xdc42ae88250b96) (w 0x156c28885c9074e 0x19b2469c5fd0bc2 0xeac24b48c7918e 0x234c27d88dc91bf)))) (q (q (q (w 0xf4a2f0c5e1104a 0xa6c14a48d386e6 0x238e1bf83d291c3 0x219a472c1cd0a89) (w 0xffc24b48e78afa 0x23ae037844491d3 0x16b4475837f11cd 0x100c2f0882310e2)) (q (w 0xeb2473c5e11046 0x1b4242849b06ca 0xf4c222843d014a 0x239c27e85a306fe) (w 0x182c28885e11046 0x239e2e485ff0c1a 0x28c476c2590529 0xa943ac87cb11df))) (q (q (w 0x1ce2478c29b0566 0x23d61f188f38092 0x1834422887107aa 0xf1c040812291ef) (w 0xdec3ac817906e2 0x219c15987390ef2 0x14d42ee83e30956 0x1444367870309d6)) (q (w 0x23b43e548f98b5e 0xa62476c29b054a 0x9642d688fb8a4e 0x23fe2c6834291fb) (w 0x177438386270d16 0x10d404685af11da 0x17fc47c862d0d62 0x113c43885c90c02)))))) (q (q (q (q (q (w 0x1834422860b10ea 0x23b61b988f711ce 0xdec27e80730b59 0x23e624d83a506e2) (w 0x1de4480c0e70269 0x4ec0a7815b0f32 0xf4447c883511da 0x21142e485ff0a22)) (q (w 0xf5a476c8f70c1a 0x211443888ed11ea 0xd942a248ed8c1a 0xeb42948531036a) (w 0xdcc2be83d310ce 0x1c0c31686b10862 0x144420288f10bba 0x21d422788710b5e))) (q (q (w 0x239c30688450c16 0x23b647685a307d2 0x193a478c6290e15 0x384095864f8c56) (w 0x23e60f2821a91ef 0x212c481c3e30e7d 0x241e12b8294920b 0xeac24b85a30ab5)) (q (w 0x1dea2d1c5ff0bfa 0xdc2484c8370956 0x13ec2ad83a71132 0x17f42e585c90a22) (w 0x1e5c48087769217 0x222409d814f02b6 0x189c34588ff02c6 0x2362486c5dd0e0e)))) (q (q (q (w 0x1f24487c0a304b2 0x243415982a50eae 0x21a44368843089e 0x183430585af0a22) (w 0x1d6a485c90b0b96 0xa942be87cd121e 0x242c2e585110566 0x24462be887a921f)) (q (w 0x243e485860b121e 0x2442489c37307b1 0x26c45149158c16 0x1dea48cc14f122f) (w 0x39c171891b85fe 0x147421a491d81aa 0x247409c808d050e 0x247648c879b0096))) (q (q (w 0x1d6c3cd81611145 0x236404680a30156 0x1f9c48e87cd04b2 0xf5a46cc1db106e) (w 0x1b409a491d86e6 0x15f446c491f826e 0x19b433d86b103ca 0x1774381862d0c8e)) (q (w 0x14444878915089e 0x242c2d185cb0b5e 0x19ec2be88468cf7 0x1e1a33dc90b0c1a) (w 0x15f43f348d983ca 0x28414a490b8fc6 0xacc15287570f92 0x113c2be890d0536))))) (q (q (q (q (w 0x245601e891c921f 0x85c10d81c70375 0x21b2491c04b1243 0x16bc48789258afa) (w 0x249e3458342921f 0x247c10e86270276 0x177402582170e0e 0x248c05582950536)) (q (w 0x16bc487887b089e 0x243e306860b11b6 0x1f24491c0a30529 0xa6c15982a50eae) (w 0xa52494c5350bba 0x1f2414d892b811a 0x38448c890d0252 0x191c4198797029e))) (q (q (w 0x113c49487030c5a 0x249a486c9250afa 0x1c1c10b8627043a 0xf414a829b0bba) (w 0x4a409587cd011a 0x3840a7844f1232 0x1d6c49187cc8e0f 0x177414d82b3054a)) (q (w 0x1c1c323862d0e06 0x21ec41b879b089e 0x183430588db121a 0x1694178890f1216) (w 0x16bc33d855d09f6 0x168c2fe88e70c02 0x15f43fd45a391da 0x168c33dc7ff0b4b)))) (q (q (q (w 0x15742e588990c1e 0x17f42ad83a706e2 0x172430785a30ffa 0x13ec2d247078a22) (w 0x168c3fe87ff0e0e 0x15fc43445a38c1e 0x3d424d45a58af6 0x2266070812a8e0f)) (q (w 0x75c14948e7829e 0x53c0a5873291db 0x243e0ba8136921b 0x1944334c70f0cd1) (w 0xa0a122c19d048a 0xc0419e4923854a 0x24a613b85d2924f 0x24b62dd83030bed))) (q (q (w 0x24be0a480910259 0xb7c498c8bf0d0d 0x24ce0a78301067e 0x24d60bd817d0fe9) (w 0x24de3b883ab0ef1 0x16aa49cc1b90a55 0x224c09645c38b86 0x1c5c368493b8682)) (q (w 0xc84179493d8e2a 0x25060538136927f 0x1e424a1c04b0269 0x18b4389494582fa) (w 0x1b5636b86d4928f 0x189c33849498d1a 0x191e4a386468c4f 0x252e38a87170d11))))))) (q (q (q (q (q (q (w 0x1c7c35f494d8682 0x1a024a8c6cf129f 0x1c5c33e49538c52 0x1b124aac6490cfb) (w 0x253c389495392a6 0x1354268837092af 0x1356235889a89a3 0x177244dc71f0cd9)) (q (w 0x22bc2ee48f191e2 0x256e44d868692b3 0x8ec170495d850e 0x2586314867292bf) (w 0x1ad24b1c64d050e 0x259e32589658e12 0x1c7c3584969886a 0x192a4b5c7030d63))) (q (q (w 0x2584144496d8c4e 0x23c435b496f8c9a 0x1efc152882891e3 0x6e414c49718fe2) (w 0x132e265837092e7 0x1f0c3df844f0fa1 0x25de35886ce92eb 0x34a38ac7170e29)) (q (w 0x18a4326497985a2 0x1fd4152884a8c53 0x1c44329464d8f86 0x1f4a33bc19d0cee) (w 0x12c10b497b8c1a 0x25fe40f81aa92fb 0x6aa4c0c69306c5 0x189432c498390ca)))) (q (q (q (w 0x99c4674625833a 0x284099465986c6 0x16a24c2c0f3119f 0xc5c17949878a22) (w 0x262e4a483409313 0x4e24c6c1e50ac1 0x19f4337498f8096 0x264e14482e11323)) (q (w 0x4ca4cac4fb0ab9 0x1c5c360499781ea 0x12344cdc6b31333 0x267e27d85ac933b) (w 0x4b24d0c37f07ad 0x15ec3cc49a392d2 0x14ba4d3c79b134b 0x6e410d49a98372))) (q (q (w 0x21ac1f888329357 0xc0417f8780935b 0x1f8c17f8776935f 0x1df417f87e89363) (w 0x1de418788769367 0x26de454812c936b 0x26e63b980d91059 0x26ee28585110b4d)) (q (w 0xe9c0f085770abd 0x11ac1fb84408abf 0x15fc2be8870937b 0x1e5c06b8776937f) (w 0x95414a49c18fc6 0x20b24e2c0a31387 0x271e3b9884d0966 0x27260fd82090ac1))))) (q (q (q (q (w 0x272e0cf81a505ad 0x19fc37ac7090de9 0x1c7e38f86f08e13 0x59409949cd8d0e) (w 0x69416a49cf814e 0xf8c39849d1833e 0x17e44a5833e93a7 0x19ba4ebc30f13ab)) (q (w 0x276e37989d98e2e 0x4ca378c9470de1 0x9cc179494781ce 0x1c5438249dd84da) (w 0xcfc49882e08e0b 0x2786387861893bf 0x278e0ce80030ca2 0x17724f2c5b30bb9))) (q (q (w 0x16c43cf49e788c2 0x1bce38b86f293d3 0x1e824f5c39d0031 0x186400149e993d2) (w 0x16c42cf46198c36 0xa1c46385de8c37 0x27b60fc81e6918f 0x27be15182a50ebd)) (q (w 0xcfc4f8c93105c5 0x18ae315868293e7 0x13fa341c2a913cd 0x22fc38944ff8a16) (w 0x27d61d583d893cf 0x86a4fbc3ab07a9 0x85a4fcc1ad03b6 0x264414149fb83ca)))) (q (q (q (w 0x27fe1f1879a93fb 0x1682500c2a50f11 0xf8c3974a038486 0x131e26384ca940b) (w 0x29421f44cb892e 0x3e424d443f89aa 0x7ec1008216940f 0x282e0e382169413)) (q (w 0xf5a506c24305c1 0x235419f4a0f86f6 0xf8c43c46718ce2 0x1a4c38786ac91ab) (w 0x1a8e38786a28d5b 0x177a508c3ab0941 0x6b41434a138a66 0x285e2b385fa942b))) (q (q (w 0xdc250cc2a91005 0x1114220837908ce 0x28761bc84429437 0xffc2504a1f88da) (w 0x288e1bf83d89443 0x125a512c4c106e1 0xc243b54a278982 0x28ae20f83709453)) (q (w 0x1102516c04b07a9 0x3d409c4a2f872a 0x28ce0d282389463 0x28d6210839d06e1) (w 0x28de233846d06e1 0xb624ecc9d90d81 0x106c1b84a39833e 0x28f625f8a249477)))))) (q (q (q (q (q (w 0xbda51fc4570bb9 0x13bc09a4a418476 0x29162d785da9487 0x18b631687130bf5) (w 0xd8c00189e10d25 0x181c13d85d293c3 0x292612b82f6948f 0x292e40c80db0edd)) (q (w 0x13aa27ec50b09f9 0xffc220498b9316 0x293e21285a6949b 0xf4a528c3f90936) (w 0x28bc2224a538756 0x295646084ea945f 0xf0c24d4a578252 0x24c0944a598942))) (q (q (w 0x297612b85ac94b7 0xa5252fc52709fd 0x1c5c3244a618496 0x29964aa812a94c7) (w 0x90c24689d90509 0x25b409649d987e2 0xc3c19f4a67850a 0x25664ac833e94d3)) (q (w 0x1afa535c0f705e5 0xbda316c48b0c5a 0xe6400d4a6d8ab2 0x1b0653186c094df) (w 0x298e070848f1146 0x29c623d847706e1 0x29ce138827b05e1 0x247a53ac0d70251)))) (q (q (q (w 0x11444b44a7782ce 0x111253cca5b0126 0x12a42474a7b86fe 0x29fe2d185aa94fb) (w 0xcda505ca0b0435 0x13aa540c6150c1a 0x1a9a541c48d12a2 0xc1d186230d0a)) (q (w 0x2a1e2b9855a950b 0x5b409b4a89874e 0xe941ea4a8b808e 0x2a3e12b85a8951b) (w 0x11c0b380e90269 0x2a4e07581349523 0xa124b0c9610d6d 0x22cc2754a9592da))) (q (q (w 0x259c09646b58d6a 0x25a409448b38866 0xd8a54bc09b12d3 0x223c336469d8d3a) (w 0x223e4a585fa8cdb 0x19d235bc6d70d6d 0x61c27946758d22 0x2a6e18482e09533)) (q (w 0x4aa54ec5150869 0x26c0944a9f9182 0x1b6c38786929543 0x1b3437e469386c6) (w 0x2a8e1b185bf0d36 0x10ca552c1cf052d 0xa52553c6d312ca 0x6dc2954aa980e2))))) (q (q (q (q (w 0x171c12685a89557 0x2abe03b85a8955b 0x14c234bc69706c5 0x289a472c52911ca) (w 0x16bc2fc4a278752 0x2ace070848e9563 0x174a34dc69b06c5 0x2ad62d385ad04e2)) (q (w 0xd8a55bc3a90995 0x1b5c36246ad8d5a 0x1afe44f86be8d8b 0x10aa44fc09b0509) (w 0x22bc19f442b8116 0x2aee25f88de9573 0xf6255ec31505e5 0xdfc21e43d98ab2))) (q (q (w 0x2b064f385f8957f 0x6a561c3a706e1 0x14442e7401b8396 0x174628885d08b9f) (w 0x174a494c5111251 0x14342a245d38a22 0x15e628785788a8b 0x291a51ac5111469)) (q (w 0x64c0ee4a47884a 0x14fe282853e83bb 0xe8a2dfc5090b7d 0x14242e043a386b6) (w 0x16f628485bc8b83 0x15c2123c195048d 0xd741f945718a0e 0x6c60c881b087e7)))) (q (q (q (w 0x13da1bbc35906ed 0x65c27c44f7832e 0x26f605289bc89f3 0x2a12122c1950489) (w 0x5144514a8586b6 0x18863108002958b 0xa311c6230005 0x187c001461d8c3a)) (q (w 0x187e328819c8007 0x672328c6530339 0x195c0ce46538caa 0x195634a8362833b) (w 0x16021b1c69906c5 0x1c5c32045818dda 0x18ee36b863a8c83 0x18f2321c6d70c85))) (q (q (w 0x1a44322463d8d22 0x195e38786da8c8b 0x187232dc70f0cb5 0x1c44328461d8e22) (w 0x195638886548ca3 0x194a001c7010005 0x1c0434b46538e02 0x1a5637786dc8d23)) (q (w 0xd8a34bc6ef0d49 0x1b3431a43638dde 0x188636686208c6b 0x18da34cc6cd0d35) (w 0x1a1433046378d0a 0x199634286648cc3 0x13da311c6850c45 0xd7c27c44f786be)))))))) (q (q (q (q (q (q (q (w 0x13de28184f689f3 0x140227cc50309f1 0x144452345018a16 0x1a6e0a48a788d0b) (w 0x1a96229844b0d31 0x2a6a366c3fd06e1 0xbfc19f46d781b6 0x14dc29c88d08db7)) (q (w 0x1bb6360812a8dbb 0x10ca335c6210cd5 0x177a377c5dd12d6 0x3645504701915a) (w 0x1c4620d8a4e8e1f 0x10762d4841d0b59 0x189238bc6c10921 0xe841ea4a47861a))) (q (q (w 0x17ec4ab848e949f 0x29e618484b301b6 0x22be1a188af0bbd 0x14ba54dc3e90b55) (w 0x2b1e1b98533035a 0xa52564c0d50921 0x2382565c2590156 0x255c24648e18476)) (q (w 0x12344cd8432959b 0x2b3e1f884570126 0x1bba568c5830bb5 0x2b342fc46ef812a) (w 0xcfa566c30901b6 0x25342fc4ad39126 0x16c4259830f129b 0x15e256bc15715ab)))) (q (q (q (w 0x2b6e2b18ad983fe 0x2542194add8ab6 0x24ae11d892a95bf 0x22ca377c2a90ddd) (w 0x2b8622b8093028a 0x2b8e2b886990dd1 0x14642cd4ae583ee 0x2ba61d5849c95cf)) (q (w 0x2a12575c14514b5 0x12cc56643b5876a 0x15b42b588d0959b 0x234638a85f68ad7) (w 0x2b72576c6a106ed 0x3545504add8756 0x2bc61f4844095df 0x2bce06c84b30919))) (q (q (w 0x1a6257ac6f50d85 0x262a57bc6df095a 0x1ab41f94af982b6 0x14cc0d6852a8d5b) (w 0x2bf6053844095f7 0x136e26d84dd06e1 0x17d226ec161067d 0x1c421e4aff8e2a)) (q (w 0x15c2581c4431603 0x13dc2ce46e78dce 0x2c1e27d8ab4960b 0x16fa584c4fb0ab5) (w 0x169a585c5df04d2 0x1762586c5c907ea 0x172c2d44b0b9616 0x17e449e84ea961f))))) (q (q (q (q (w 0x2c4e4a484ea9623 0x197c0d84b15867e 0x14c41cb852a962f 0x16ac30382f29633) (w 0x2a9e55384ea9637 0x174a57cc2ff15f1 0x96c17b4b1d84f6 0x2c860408078963f)) (q (w 0xa52591c0750939 0xac44934b2580e6 0x163c2ed4b27844a 0x2cae12b82929653) (w 0x2cb6068806501a5 0xdc2597c29b067d 0x2b62598c4cd0992 0x2b662ad85630792))) (q (q (w 0x198e329866303b9 0x11a6238846906e1 0xdc2599c5410a51 0x125a23fc47f08f2) (w 0xc0419f4b359646 0x2ce6077849a966f 0x2a1a59dc3010681 0x19740d84a878752)) (q (w 0xbc403982f4967b 0x2d0612a8298967f 0xa5a2e8c27b0ba1 0xbc22f7c5ef0a46) (w 0x16b25a1c25703c6 0x2440944b45880a 0xf241e28496968f 0x2d2612b82f2892f)))) (q (q (q (w 0x2d2e2e382510b55 0x169a349c69309f1 0x195c30f4b4d955e 0xe9c1e94b4f89f2) (w 0x10c41d088d296a3 0x11c0b3813496a7 0x2d5e56c8b3496ab 0x237a5acc37f0a51)) (q (w 0xe944714b5b8832 0x2d7e1d28b3496bb 0x2a14350836106ed 0x1234008802b0c46) (w 0xd8621984310916 0x8a611486510ccd 0x2604333c6a30745 0x2d8e019811896c3))) (q (q (w 0x2c0a56fc45115bd 0xac5b04b6586fe 0x2d5e1d58b568057 0xdda5b3cb310939) (w 0x4621984310022 0x16c42ec85830be9 0xd861f8836096d3 0x2d6a581c3791605)) (q (w 0xdec1e94b5b883e 0x2db61d588e296d7 0x2c8e1d58b2311bd 0x17e249ec93d0bf1) (w 0xe6c4724b6f8b62 0x2dce45c84ea96e3 0x2dd611082250c49 0x1c142ec4b778686)))))) (q (q (q (q (q (w 0x16c42c285890bea 0x2dee04d812c96f3 0x16f25bec2610489 0x28aa5bfc6990dfa) (w 0x10445bf4b818786 0x2bc2204b8384d6 0x17142d34b858806 0x17ec5c185f4970f)) (q (w 0x101407c84a09707 0x2e2e20184409713 0x12025c6c3ad11c5 0xa525c7c36506d6) (w 0x1b040974b919252 0x28ea5c9c0e1091e 0x253c1b04a3b8786 0xd8627586cf0d62))) (q (q (w 0x1bf25cac5850bf5 0x8ec2d44b978d32 0x2e6e1e884989733 0x126a5cec4a31645) (w 0x101459c4b9f87f6 0x2e860388abe9673 0x2e8e03a806d14f5 0x1bda5b8cb710a51)) (q (w 0xdec5994ba58d6e 0x2e9e1f884329667 0x10c2098c0e70261 0x1a408e4ba987e2) (w 0x16c44ac4bab85e6 0x2ebe12d82f2975b 0xfc44594bb181da 0x2ac0994bb38126)))) (q (q (q (w 0x2ede1918118976b 0x2ee6245899b086d 0x23941e983a70a01 0x14ec57b4bbb86ca) (w 0x15ec2ec8b6909ee 0x1bcc38a87030b36 0xdcc5d486b30d62 0x16c42c983af1776)) (q (w 0xb8a57bc3f10a26 0xdec27f4b6992a6 0x2ef61bc88849777 0xa4a21ec3790879) (w 0x5145d94bbf8476 0x2f0e0488a669783 0x2c4625c81591621 0x15125e2c047026d))) (q (q (w 0xe25e3c39b03a6 0x36c2464bc9878e 0x2f3627d88e49797 0x17f42e981a50af1) (w 0x2f3e1f187c28bfb 0x1d1a5e8c57d0f91 0x53c0b087850142 0x2f561f1872697a7)) (q (w 0x7cc1de84130cb1 0x7ce08381050386 0x1d9c3c28bd3128d 0x104e09d815b029e) (w 0x110a32cc0e7119d 0x1a1c59d4bd388de 0x2f661f187cc97af 0x16bc5edc5ab0f9d))))) (q (q (q (q (w 0xc3c25c898a97bb 0x2f8615987d097bf 0xbda5eecbdd13a9 0x13ec2b14be383ca) (w 0x2f9e119821897cb 0x12ac259897b0f85 0x2fae18485fa97d3 0x18ac17181db042d)) (q (w 0xbfc10e80d517db 0x1eec0b387670f72 0x12c036813702e6 0x12e42fd4bef8e4e) (w 0x182c3e687d30b22 0x1ee417f890f0f86 0x5cc3dd81670ece 0x1c9c025806d026e))) (q (q (w 0x1f422c8cbef0e3a 0x1b64275859108c2 0x1f045f480f317de 0x243c3e1813b01ea) (w 0x59c3b3816d0e8e 0x1c9c025806d026e 0x114422087be8b23 0x1ee45f48af9088e)) (q (w 0x3d407980750f82 0x5cc3dd890f0f86 0x59c3b3816d0e8e 0x1c9c025806d026e) (w 0x14f42b545918b22 0x2f642c84bef8a76 0x223e4478b3a97b3 0x1d1c56b82b317b9)))) (q (q (q (w 0x247c039807502e2 0x39c3b38be9061e 0x1f4c30887d10096 0x16443e682270c1a) (w 0x2f643e186150f76 0x1f0a56bc0f50f82 0x2f763dd8bd98c2a 0x2f725f8c15d02be)) (q (w 0x39c3b3815702b2 0x2f6a2c8c59115ae 0x1f3256bc5af0b62 0x5cc5edc7c317aa) (w 0x12c2c881350c2a 0x1bc56b85dc97bb 0x4e43df845700e2 0xacc1a2868b115a))) (q (q (w 0x5c43a386110fa2 0x5d439387cd044e 0x18343e9830f0276 0x5ac3b38bdd0f76) (w 0x2b40258591026a 0xd1602585910272 0x1f025eec57b0f99 0x1d9c25184ab0e0e)) (q (w 0x1c9c367816709d6 0x1f3421a83e30d62 0x2b43a387bf08a2 0x4e404680a100e2) (w 0x1f0c2c881350276 0x12c1eb8373068a 0x11841598b14868b 0x2c5606e86228b23))))))) (q (q (q (q (q (q (w 0x2fce156830b067d 0xcfc5fac2690bf1 0x27c459d4bf78616 0x1c545ca4bf98602) (w 0x2ff6024821697f7 0xdc25ffc0df0c41 0x2be2600c4d709a6 0xaac19f4c038956)) (q (w 0xe9c4534c0585f6 0xbd413782f6980f 0x302e3e381aa9813 0x2f52606c5b10b35) (w 0xe543e683d70092 0x2f765ee87ca981f 0x1243e78bc10e4d 0x12c3e48785116a))) (q (q (w 0xeac3e087cd0afa 0xf5c5ee803d07a6 0x11ec23687470f7e 0xe6c1ca8c0f0f86) (w 0x12ac541447b888e 0x108420c85a69783 0x30465a88370981f 0x1d1a609c4fb181e)) (q (w 0x28dc53887bf1766 0x1f3c5e784470f8e 0x1f1c2be87c91826 0x1f041a2878508f6) (w 0xf5c01e8bdd14a6 0x29c43e14bb38f9a 0x2ecc5f8814d0e8e 0x2ece1a287850f8e)))) (q (q (q (w 0xf5c5d980490e4d 0x1f1c5ee8c1106d6 0x79417a4bb388f6 0x304627d8c0e97e3) (w 0x4e247bc8f70f71 0x86a609c0f50142 0x267260ac5630a4e 0x12f260bcba907e2)) (q (w 0x26436588a3029e 0xb41d18a850d2e 0x305c24882e30766 0xca43dc87bb01c2) (w 0xfc43d180fd0642 0x266435c862b0c9e 0xbe43e98ba90d66 0x1a5e2c98a5e897b))) (q (q (w 0x13ec24085e51699 0xe8456446cb9822 0x5e421183d5023a 0x1c9c24084830092) (w 0x1d9c1f1860b097a 0x12a45f484a50fa6 0x1e8c3de83610946 0xfc41a287850a8e)) (q (w 0x1f3c5d486b31332 0x111c23d84e50d96 0x15f43e4837f0f7e 0x108e5d983730f9a) (w 0x1f4c241c4a916f1 0x1eec309860f0fa2 0x1b2c3e784230826 0x1f342be87c906fe))))) (q (q (q (q (w 0x13945d9847b088e 0x229c11387268847 0x1d9c209830f1316 0x13343e687d30f76) (w 0x2cd430586130946 0xeac27284470902 0x108c3e08b5b06e2 0x2b6225ec7c708f6)) (q (w 0x10e427f88df156e 0xeac5d984bd06fe 0x108c3e08b5b06e2 0x125a25ec7c708f6) (w 0x15f43e48b09080a 0x2d6c1b884bd0f9a 0x1f1c21187c10756 0x23dc35c442388f6))) (q (q (w 0x2f8c3e0803d0296 0x10141ea87270862 0x229c1f4807700ea 0x30441b88b07074e) (w 0xdcc23d84470f8e 0x184430683450f0a 0xdfc3df86150f76 0x1f0c3e6857d0f92)) (q (w 0x177223dcbb30846 0x29c438187470566 0x1f1c5d48af70d62 0xdcc22387c50f7a) (w 0xdfc3df86150f76 0x2ecc3e6857d0f92 0x1f4c23d87cf0b62 0x1f0c30887d10c1a)))) (q (q (q (w 0x2c8c3e0447b8846 0x108c3e184ed08f6 0x11ee2a585f68847 0x86a24bc41f1449) (w 0x24f225ec21913da 0x24c4d144cd8b62 0x108e2118bdc8d97 0x2eb247bc1b50a55)) (q (w 0x12c1eb493d8602 0x13ac4a8848a9347 0x27b64cd843092a3 0x9441784a258922) (w 0x2b265cb8b0a956f 0x16c02f81d114dd 0xc941918c0a95ef 0x47c03381229617))) (q (q (w 0x2e5e0e681ba96b7 0x2b6e58484fb15b5 0x2ece12885c70b51 0xe25f4c1b50429) (w 0x305e08d811d040e 0x306616582cf1815 0x1d8a60dc37b06e1 0x131c24d4c1d82b2)) (q (w 0xdc420f849a983f 0x308e121859c9843 0x27fe39289ff0f21 0x14c429981ad118d) (w 0x2b45184c258a52 0x309e4f883409463 0x804614c26f066d 0x30b618089d49857)))))) (q (q (q (q (q (w 0x265a4aec95d0685 0xffc2d64997815a 0x308652c8c20985f 0x2572618c1b9052d) (w 0x14e44f1495d8546 0xbfc0ab83408a73 0x30d604080cc9867 0x4ca4fec9fd05c1)) (q (w 0xdfc2984c37815a 0x30ee1be83709873 0x167a61ec3ab0ac5 0x15942b04c3f8486) (w 0x90c1414c418742 0x14345ac88509887 0x10e41eb4c458a16 0x31261bf852e988f))) (q (q (w 0x312e343889b0505 0x17424f9c2a313e5 0x8ec30d4c4d8c0e 0x11041be8c20989f) (w 0xdf42214c21888a 0xfdc20f844086fb 0x3d4038813898a3 0x3156037829298a7)) (q (w 0x1c142fb4c57852e 0x316603885aa8e0b 0x316e11e830305bd 0xf9632a86a907c9) (w 0x1aa62ae83c50ac5 0x1caa62ec09b0865 0x317e3fa8789029a 0x1f9c3cd80d70ef5)))) (q (q (q (w 0x318e25c84ea98c3 0x210a632c09b14cd 0x8cc4004c679192 0x3dc17b4c698e7a) (w 0x233e07a88ce98d7 0x6ac636c1df167d 0x10942794c6f8f2a 0x31ce3ca81aa98e3)) (q (w 0x1fd2382c7050bb5 0x1fe40d54c7587c6 0x16a420e892898ef 0x1bc63788b6e98f3) (w 0x3cc09c4c7b8b3a 0x16c45664c7d8142 0x177263fc3f1159b 0xa2c16a4b7396e6))) (q (q (w 0x128216ac1c904da 0x1cc5da4c8180ee 0x31d43954c838532 0x321627d853098eb) (w 0xbc2643c4fb0a55 0x1d42d54c8984e6 0x73c0e482149917 0x323e18f8b3e991b)) (q (w 0x324610d81e10979 0x784649c5750ab9 0x77c50482f4992b 0x32261368c88992f) (w 0x1dec64cc3e30e45 0x12a425587809937 0x1ca41f187dc993b 0x5c409b4c9f8fce))))) (q (q (q (q (w 0x328e1f187289943 0x39c61b4ca58fce 0x32a630a87dc994f 0x21c261bc0f3186d) (w 0xfdc1b84cab87c6 0x1dc425c883c995b 0xf8c39e4c9d993a 0x240e481887a995f)) (q (w 0x32c63a085b10e79 0x2e9a659c06f05e5 0x185427146b58d6a 0x32de1f18720996b) (w 0xbba65cc01500c1 0x8bc0d58311049e 0xe2177c20f0456 0x32ee08c811d0796))) (q (q (w 0x2a6a65ec1e50ac5 0xd9c2704a9b8b5e 0x32744e34cbf86ca 0x322e6458bae938f) (w 0xcf2660c60f0fa5 0x5c0654c4b9896 0x3316078849a9987 0x1e3a663c39b0a89)) (q (w 0x29ec3cb4cc98952 0x22d2665c79b0afa 0x31ca666c39b072a 0x13ec2d385c7036a) (w 0x33462a188f6999f 0x2abc27d85c718e6 0xe9c3664aaf89f6 0x1e5455781ff1612)))) (q (q (q (w 0x1aa43664aaf86f6 0xdec27d8795155e 0x31cc2a1852a8d9b 0xe9c5848577199e) (w 0x169c2e285c706e2 0xdec27d87950d9a 0x112c229802a8d9b 0x253c218848b091a)) (q (w 0x12cc2fa87130d62 0x1d43c781210ec6 0x1e343c9878b080a 0x16bc2e9827b07d2) (w 0x1e8455a806b169a 0x15941e483cd0ae6 0xdac1d783a71612 0x1e7c27d85470f2a))) (q (q (w 0x82409087628057 0x15942bc8a790416 0x74c10c444b8f42 0x78463981b50a56) (w 0x1cc3c3844b132a 0x2b6c1d083d104b6 0x173421485c90f1e 0x10741fe85a711be)) (q (w 0x1b3401583710e22 0x13ec3ca837f06f6 0x115c377402b86e6 0x1b362f582968897) (w 0x172c2a2836515b5 0x1c462e38b4c8ddf 0x31cc38886ef1699 0x14c40e681ff0aae))))))))) (q (q (q (q (q (q (q (q (w 0x1bbe01588b509f6 0x12a43b189450239 0x124424580db0946 0x1e440c48788928b) (w 0x111c22782a5019a 0x1b0c45685d90bb6 0x1e342258745128a 0x101420180750f1e)) (q (w 0x1c414a878511b2 0x172c55a87a107d2 0x9c413d827704fa 0x2d343cf85af0b9a) (w 0x14cc27d87950e22 0x2c241d0802b116a 0x78463941898dde 0x13ec29881cd0312))) (q (q (w 0x2f320c4c02b116a 0xdc2138c3670b8a 0x15d41388ab50a82 0x1dc12985a718e6) (w 0x22d429881cd0f2a 0x624354855d0056 0x15d42e9427189f6 0x172c2bc457598e6)) (q (w 0xdc42a08575034a 0x1aa413885a9083a 0x14c40e681890aba 0x1e5427d802b116a) (w 0x1740bf803a8057 0x6261b2839900c2 0x9c619881a50665 0x1d4a198c3f11771)))) (q (q (q (w 0x212a199c44f08ae 0x1506199875f08a2 0x15d640d84610e9d 0x320a377c4610e89) (w 0x15d441449458156 0x11443ac45418a82 0x11444244575908a 0x13f42d64aaf8eba)) (q (w 0xc941918c72979b 0x333e015879c9907 0xfc45d38ba50b41 0x74c0e6821899a7) (w 0xd941d683d499ab 0x2d1e09e8b4699af 0x6aa655ccab0e71 0x336628584fd036a))) (q (q (w 0x336e251849b138d 0x6266ec6650d4d 0x337e22180d10732 0x243439281630f21) (w 0x2ad421c8480921b 0x13ec6668c1116e2 0x12060f28a728873 0x338611a82371815)) (q (w 0x9fa671c08901a5 0x17e403d823b0b5e 0x19f438a810505c2 0x125a672c3090c82) (w 0x1094626446d88da 0x30661608c18892f 0x2ad2626c90d18bd 0xd7435649bb9376))))) (q (q (q (q (w 0x2ad62848b7e8d5b 0x2f7a5b0c35b16c1 0x141c2b54b7f82b6 0x2f7e2828bee8ad7) (w 0x2c0a36ec5050db9 0x96c6454bef88e2 0x16460b0859098bf 0x10e001862f0085)) (q (w 0x1e02317c4950759 0x16a2645c84d0286 0x229a673c41d0ba6 0x16c44784ce98756) (w 0x39c65d48f19752 0x126a042c323010a 0x14945cb4ceb8946 0xafc15c81aa972f))) (q (q (w 0x33be0738bb499db 0x33c605582590531 0x268c66bccd70701 0x33d60aa876a99e7) (w 0x33de2958b190a89 0x17a67cc6150f21 0x2ed267dc21703fa 0x2dba67ec0ab164a)) (q (w 0x9c3104cff92ae 0x340e02483d69a03 0x243a465c17f1195 0xc245b7490f808a) (w 0x157435485789a0b 0x8ac11781aa8d53 0x342643081aa9a0f 0x2c92685c6110fe9)))) (q (q (q (w 0x2c96055898f0156 0x34364168ba71035 0x16c44154d0f9092 0x18544234d11904e) (w 0x2bcc4ab85f89a27 0xc4c18881aa92af 0x345e12b8c789a2b 0x28da68cc3f10b35)) (q (w 0x142c6764d1b89ae 0x347628581aa99db 0x21e2124c2490355 0x20e268fc87d0b62) (w 0x1f42690c77d0966 0x32041794d238b62 0x79459f4c8181f2 0x23e04786229a4b))) (q (q (w 0xbdc17a831d0491 0x34a603682f69a4f 0x110422283951455 0x34b622b8ba69a57) (w 0x8525d2cba50b3d 0x8142ae4d2f8402 0x183c4f44d318d52 0x34d605782949a67)) (q (w 0x33aa69bc1b90525 0x2a6c2fc4d3987d2 0x13342754a9b891a 0x34ee1178be8899b) (w 0x1e5a69ec9a711b2 0x1e6c69e8d3f8afa 0xc4c1888c7305b6 0x1e7401587989a7b)))))) (q (q (q (q (q (w 0x350e0f28d3a9a83 0xaa422b8095118d 0x35161218284918f 0x351e6448c8d1a39) (w 0x6aa6a4c31b05e5 0x21540d54d4b8eaa 0x353e68e8ce69a9b 0x1dc2161c2c3057e)) (q (w 0x8526a8c0e101ae 0x1d3a6a9c1ad03b6 0x1c826aac09b0122 0x1d8a6abc15902aa) (w 0x1da26acc0db01c2 0x24c3ec4d5b81b2 0x1efa6aec7490f0e 0x357e6aa87470126))) (q (q (w 0x35860a281490e65 0x6aa6b1c8410355 0x34ac24d4d6590a2 0x22126b3c3ff14b2) (w 0x16aa1cbc3970736 0xe5c1b8842500de 0xffc24d8a591ace 0x183430885ce872f)) (q (w 0x35ae04d82869ad3 0x25ba6b6c0d7168d 0x1bc2204d6f8136 0x35ce1288b0e9ae3) (w 0x2a3a649c1e31925 0x16aa547cd170bce 0x10844944d758bce 0x34be6978d469aef)))) (q (q (q (w 0x35e61518147067d 0x16bc312856d0bed 0x13d427c85a90dc2 0xb8401481dc89f3) (w 0x316414a4d7b85be 0x1bc62c4d7d84b2 0xf361e6857898b3 0x47408c803509bd)) (q (w 0x30fe1f88c3e9aff 0xb842cf84890bf1 0x360633e86f30e2a 0x8842fb89e71af5) (w 0x360e180857b0b0e 0x36163ab81470f2d 0xa2e178828b0429 0x255e18784b312ad))) (q (q (w 0x35c26c3c2570b55 0x69451c4d8980ee 0x2da65b4848e9473 0x2d3e2d885bb169d) (w 0x13726c5c4b50d31 0x15bc2fd44dd8566 0x156c1d588188adf 0x291a6c6c5650952)) (q (w 0x34943ec4a478616 0x247a6c7c2f90602 0x1e343978d91808a 0x364e09d814f02c6) (w 0x4ca6cac57d1049 0x16c43494d979966 0x177c2ed845908ba 0x1aa41048b3e88bb))))) (q (q (q (q (w 0x1a72349c1e50aba 0x176a6ccc4b7096a 0x160c2b686250562 0x360445685f70482) (w 0xc04344868b0e2a 0x6e462b42418b62 0x249c14d89711b03 0x2d5c40c82411b37)) (q (w 0x208427a87a9103a 0x1b8441185f30672 0x18444148d9509ee 0x2e62120c8250fb2) (w 0x15b42ed8d7b0b5e 0x22b434388bf0b06 0x76c3544b998d16 0x35ec16f81e91b3b))) (q (q (w 0x13e41588b989b3f 0x339c2d7825f0bee 0x1c546cf823b0b52 0x13d43438689117e) (w 0x30c227cc3010be6 0x366c4104b9998aa 0x366e3088d950672 0x207412084f9104d)) (q (w 0x1b8433288230f52 0x20a44128d9509ee 0x1a4c3ec8d9b0c22 0x90641185f309ea) (w 0x2d5c2fc84a91031 0x13e62f984f50b2a 0x14ac2af81b512fd 0x10742f185c706e2)))) (q (q (q (w 0x8ec27c88270b52 0x13d440f8d9f1666 0x199441185f31042 0x13e66ca84f70dc2) (w 0x17da2cac4b71b15 0x178e2d88b6f1b1a 0x22fc38a84f90c2d 0x17cc19c86870d12)) (q (w 0x2cea27cc3011036 0x90440d84f91b26 0x13d434942418fb2 0x90612088230be6) (w 0x1e322cac3df0b29 0x5840a7874f130a 0x16542fd4d8b8276 0xab4594892c8b2b))) (q (q (w 0x8841128b75169e 0x13e430888251052 0x13dc37087a9103a 0x1a2438a82411b2a) (w 0x1f6227cc68b115a 0x13d427c8b298d26 0x360a27cc8230be6 0x364c19f826904c2)) (q (w 0x184440d882516ea 0xc0433287a9103a 0x8ec47687be9b07 0x6d46cf8c5b0a56) (w 0x784386897f0c56 0x163c2ae85db03b6 0x17cc41084f50aca 0x13dc37086651046))))))) (q (q (q (q (q (q (w 0x23b612f88251b2a 0x24e46cf823d0f7d 0x1c1438e85330c56 0x2d3c15688ed125a) (w 0x2094593822116ea 0x208427a87a9103a 0xc0433288230be6 0x90427c8d831052)) (q (w 0x2ca46ca84f70dc2 0x90641185f309ea 0x904156c57b1049 0x2d605a84628483) (w 0xbca231c4a309e5 0x1c1607684f9849e 0x6e467b81d71731 0x208427a88ed9272))) (q (q (w 0x6c2496c60b1b2a 0x310c0078d7b0332 0x22fc44d8d450486 0x209c2f08b4c8333) (w 0x25c43df84f50332 0x20ac3058339125a 0x199433088230482 0x1a1c6ca84f70dc2)) (q (w 0xce449689710686 0x183440d8d930c16 0x16fa2f0c2411056 0x176c0d684591886) (w 0x6f429e8cf70bbe 0x178417e82fb0c4a 0x1a1c345889b115a 0x13d43d4881d0686)))) (q (q (q (w 0x364c41488251042 0x25c43df860d1036 0x20ac3058339125a 0x1a5437d86e10482) (w 0x6c22f0cd9509ee 0x226c4918285001e 0xbec11e833f0d0e 0x19842f0822516ea)) (q (w 0x1ea440e84f70dc2 0x364c41488251b2a 0x25c43df860d1036 0x20ac3058339125a) (w 0x1f64412857b0482 0x15743018b3e8bc3 0x20ac27a869583ca 0x15ec2f088230482))) (q (q (w 0xf6c22e4241904a 0x1cbc0a6878c88bb 0x33da2f0c0490096 0x184c37dc52b19aa) (w 0x9f40668d5e925b 0x16a46738c790f1a 0x23411d8439026e 0x310c1438283104e)) (q (w 0x24b40d681b90f7e 0x13d440f813b0bc2 0x206c3098d951042 0x183c2bd88231136) (w 0x9043f888250c2a 0x2cd444c881884fb 0x12c1e8878d15b2 0x183c298892d007a))))) (q (q (q (q (w 0x10e627a8d951042 0x1e34246809717fd 0x1d440c898f0952 0x8ec2d683e9080a) (w 0xa1c1418827011a 0x6b40dc87bf1886 0x1ea4403827d0872 0x253c44d88911036)) (q (w 0x15ec27b86df1046 0x209430a860f1056 0x365441082410fe2 0x9ec5a6427d89ea) (w 0x8341218357104e 0xc1c354897f1b3e 0xa9c14f862503d2 0x24b40da81b90f7e))) (q (q (w 0x1ea440e813b0bc2 0x184c41486151036 0x9043f8860f1056 0x199427a88211046) (w 0xa6c6ca84f70dc2 0xd5c0bd8a4a8bc3 0x2d342d6827b080a 0x8ec12182e3104e)) (q (w 0x25fc6cf81db041a 0x1d3c0f483070d52 0xa9c14f82a90c4a 0x10e40da81b90f7e) (w 0x199413e829b0bc2 0x15ec41184f70dc2 0x1ea440e8891117e 0x20946ca882109ea)))) (q (q (q (w 0x183c41586131052 0x11720f4c2410fe2 0x2074403857b0b12 0x20a441286151036) (w 0x1fc4307882b0c26 0x9f60f487030482 0x24b421cc0491409 0x206c6ca882109ea)) (q (w 0x165222ec8250c2a 0x18922cac3070ada 0x11722f0c2a7053e 0x1efc6ca88210372) (w 0x1b7c37085950bc2 0x1ea440e880709ee 0x20ac30a881b1b2a 0x184c41488250c1e))) (q (q (w 0x7a438982410fe2 0x7a6412857b04fa 0x183c27a86931045 0x7a43ec82410fe2) (w 0x17ac62a41e9855a 0x24e4120c1b90d9a 0x208a13ec57d1042 0x23b446e42ad8af6)) (q (w 0x2d5c40c427d84fa 0x20ac2c285fb0952 0x363c1a086890e2a 0x206c6c9860b1056) (w 0x344222ec2ad0c22 0x316a2cac5af169a 0x103c2b5855d03b6 0x177429d853d0aca)))))) (q (q (q (q (q (w 0x16542ed85f70bf2 0x1a2c45f8715115a 0x1f6419e86870d12 0x1ea440386931b1e) (w 0x17cc22e88290f7e 0x6644134595855a 0x1a745a686610cca 0xf6c1ef85af08b2)) (q (w 0x207440385db0bbe 0x209c11d841c8333 0x310c625845986e2 0x14ac29481ad06f6) (w 0x226c40f81990a66 0xe8455941999042 0x27dc1ea878d1032 0x139c397804914ee))) (q (q (w 0xa0a330c5df07c6 0x6b41bd8c4308b2 0x1984299852b0a52 0x207c0cc82ff0ede) (w 0x22b4343894f1136 0x208c6c983430d16 0x1f620ccc57d1042 0x206c54481990d2a)) (q (w 0x15ec41588230c1a 0x117441489710b2a 0x6663f8827d0f7e 0x4a213ec03d13ed) (w 0x2c8c40c4283811a 0x16142fd84a30952 0xc0459d86890e2a 0x1b45f144598fb2)))) (q (q (q (w 0x165612a8b4108bb 0x17da22ccd9308b1 0x198638a88ad15a2 0x1a5619e86890d16) (w 0x167411d82930536 0x206c30888291a22 0x7a4415830108b2 0x15f441081b90e3e)) (q (w 0xf5222cc7d9104e 0x1b3602489ab0ab2 0x183440d83e30e5e 0x13ec0dc859508b2) (w 0x1166411857d1042 0x17dc2ed840b17bd 0x12a446f8818925b 0x1a2438a85fb0946))) (q (q (w 0x206c6c985851676 0xfa468888290c22 0xc0412185a10b3a 0x29de415882703d2) (w 0x1cba21cc43911f1 0x297c1f183d70092 0x15f441084fb0872 0xbe434a4ab38332)) (q (w 0x34442ce823b05e2 0x206c308882912e2 0x29dc3ec81e51566 0x1c7c3f881e91056) (w 0x208427d88270f7e 0xb9234ac1990afa 0x37410d8a7783b6 0x188c0248461013e))))) (q (q (q (q (w 0x1a7439785df0c6e 0xf6c1ef83e30b12 0x16740d6800f0b66 0x201c1218d451886) (w 0x226c0f487a9103a 0x183440d871f117e 0x25fa007c60b1052 0x8ec178831f0636)) (q (w 0x10e40d681b51246 0x22b400787d903ca 0x25c46c983430d16 0x1834305881b1052) (w 0x208427d88270d2a 0x1efc411889b0afa 0x3e3f8819908b2 0x27e4138d111845))) (q (q (w 0x1c54456892d0bf1 0xbe419e86890d16 0x167411d823f05e2 0x201c4138d110b36) (w 0x8fe41581e90f52 0x3a21cc405140d 0x3604410400f8af6 0x184422cc9710afa)) (q (w 0x1a1c3f889270536 0x206a2d9c82b001e 0x1fc459d85b31b26 0x16ce415800f0d0e) (w 0xd0431bc2f9167d 0x165234ac1e51b16 0x2d414245958372 0x17d411d86bd081e)))) (q (q (q (w 0x14ec33a82f10c4a 0xc2c186853d0b06 0x176c2ee86f905f2 0x25c411f833d0686) (w 0x20a468885950f7e 0x79434a881b0c22 0x20742be882109f6 0x1a1c0cc87f10f52)) (q (w 0x20ac00787130e06 0x2d641185b30fb2 0x364c1a1829b08b1 0x206c00786870fe2) (w 0x15ec05a860b0c1a 0x2d629383d8801f 0x4d2007c58d001d 0x301c56e4199808a))) (q (q (w 0xc2e32d81b0847f 0x1dba186c0490431 0x12a425c88191672 0xbe41ab43d98946) (w 0x1d3c41181850bc6 0x310c341857b0536 0x1c7c33a87030e26 0x209c688809f0df2)) (q (w 0x20a430a881b03d2 0x3c307882b0c26 0x3845aa878c813f 0x20645b480d51496) (w 0x2b6c56e81db0742 0xf640248c07042e 0x185440d860f1056 0x23b43df809f001e)))))))) (q (q (q (q (q (q (q (w 0xc340d6800f0c26 0x1a45b1897e83d3 0xd5c63c826d00e6 0xbe4184876f02fe) (w 0x7a4307882b0c26 0x23b43df809f036a 0xc340d6800f0c26 0x1a4c156409f855a)) (q (w 0x3c307809f0fb2 0x208430a881b140a 0x281204fc00f0afa 0x206c04f81e98466) (w 0x85a04fc00f0c2a 0x27c0248be7016a 0x185440d8a05001e 0x206c0f482ad001e))) (q (q (w 0x3e46e800f0c2a 0xf5a04fc8d10d11 0xa6c5df40b58a4e 0x3c41241e98372) (w 0xab606e8618801f 0x1b9a1ecc4fb19a1 0xe9c2b044598ca6 0x16ce06a898e8a7b)) (q (w 0x4c22f1c04b13ed 0x153424741318142 0x266454d454d8bf6 0xf410c465b8e2a) (w 0x1af62608b5e8d2b 0x1b9e1718955025d 0x1cbe0d6808d1325 0x30023a7c0970c31)))) (q (q (q (w 0xe2c4f047a9802e 0xef400e84170012 0x4ac09484eb0bf2 0x1b543898107020a) (w 0x1a0445f86430c52 0xc2406b84b905c2 0xef61018118803b 0x1efe06689eb0191)) (q (w 0x1702468c4ab1795 0x22fc506440d881a 0x195c27b45c18d0e 0x167420685a0925b) (w 0x195c37f84f7081b 0x1e324b8c61f0c4a 0x38432d49eb9abe 0x31e414a4a058952))) (q (q (w 0x3844af8a049497 0x195435d846492bf 0x7e4102856088cb 0x281604688a28d77) (w 0x22fc451892b05c1 0x3841a086871122 0x2a6e0eb8aaa9257 0x176c2ef84110b7d)) (q (w 0x9bc13982928823 0x2aae12c8b448b7f 0x338a559c1b318ad 0x16c43c04ad18576) (w 0x26fc4334b298efa 0x1d9a5a7c5a5168b 0x19ac1234b99854a 0xbdc0fd83368cd7))))) (q (q (q (q (w 0x18fc0724bbf85e6 0xd7421b40038006 0x6b410c40e586b2 0x19aa31fc21d007a) (w 0x88c1a1466b832a 0xac69f4bdf8542 0x2a82015c9a70f36 0x17e254ac09b152a)) (q (w 0x15dc2b04be78952 0x308e0d688f88aef 0x20da625ca5516f5 0xf45bd4d118af6) (w 0x360e3278b7a9af7 0x295a6c5c39f0031 0x113c43d4a5781b2 0x14ba6c6c4eb07c6))) (q (q (w 0x12a435a4d8f8a86 0x365611682169b27 0x2f843a34d9b83be 0x28643a54be193de) (w 0x2543a24a1993de 0x8626cfc42d1abe 0x14f26d0c2310366 0x12ac52a453d8ae6)) (q (w 0xb4c067470f8e1e 0x2b0c2ad4da3802a 0xc7c18d8d629587 0x369e34f83769b4b) (w 0x6aa52bc4ab14ad 0xa943934da990ba 0x12a43984dab8e7e 0x33243d04dad8e82)))) (q (q (q (w 0x1dec187887c9993 0x1dec06c88369b5f 0x111c62584229b63 0x142428285d89897) (w 0x206404d87c08a0b 0x17e41dd8ae49033 0xcc08f4ae58bea 0x36ce00a8058823f)) (q (w 0x1ee26dac0c300c5 0xd408d4db781c2 0x47e196811e9b73 0x472196c4250239) (w 0x13f26ddc0890656 0x1bc0644dbd8a4e 0x56c0b187229b7f 0x370e12882f29b83))) (q (q (w 0x371618e831918e5 0x34225cccb990efd 0x16826e3cc0b054a 0x20d26e4c24307e2) (w 0x46a6e5c8770952 0xa1a6e6c32f040e 0x37460d68dcf811a 0x2b0a6e9c0e30c41)) (q (w 0xada561c3710ae6 0x50c3b546778cee 0x375e255876a9bab 0xfc45d381270919) (w 0x37660fc81aa824f 0x1c8a6edc1430ed1 0x1e826eec143029a 0x30743924c8b9916)))))) (q (q (q (q (q (w 0x50c53a4c1d9bba 0x377e0a687349bbb 0x1c3a6f0c13f0ee5 0x5843ff470f8286) (w 0x5243a54de38eb6 0x5843a24de5829e 0x232c3cd4de7829e 0x5240a187429197)) (q (w 0x1d140aa87629bd3 0x21640d54de99bd2 0x20ec07087ea9bd7 0x37be41881aa9bdb) (w 0x1c8a6f8c7350355 0x355e6ab874302be 0x37ce43e84b90ef5 0x37d63b084511055))) (q (q (w 0x1d126fbc2351bd5 0x1c826fcc14d02be 0x37ee6fc87250292 0x37f63ad81550ef5) (w 0xa0a6ffc0e905e9 0x35c67282950c92 0x5fc11a83568507 0x380e1918da89c03)) (q (w 0x37ba702c91d0869 0x228a6f7c3250646 0xd82703cba712ce 0x1eb4406886b0952) (w 0x21e2704c83310de 0x382e43e88371b26 0x3802706c0e11505 0x38441e4e01864a)))) (q (q (q (w 0x2dc42214e0f8fda 0xb0e15c82c29c23 0x384246ec8dd1049 0x2e82708c37f188a) (w 0x144c1bf8c4516e2 0x38462898e109743 0x14d2709c50d0a51 0x1cfc464873b1962)) (q (w 0x385e2be88509c2b 0x386618a817f06ad 0x121270dc37f0885 0x12162208445072a) (w 0x345a70ec17f0239 0x1cd25a1cb4309fa 0x1dea68bc1ab07c6 0x20443d88857003a))) (q (q (w 0x298270fc87d0fce 0x2a466f4a618146 0x213c00e877699bf 0x1f8c43787ad101a) (w 0x29d445187709c43 0x6dc0e9852a9c47 0x389611a805e836f 0x2092713c7750355)) (q (w 0x208a714c75b08a2 0x11443b745758aea 0x118465b4e2b8e86 0x1b5c4a98bca996f) (w 0x38be07a8bb49c5b 0xf32317c3c30c5d 0x14341cb420b8416 0xf3618c8704872f))))) (q (q (q (q (w 0x367a382c1650cb1 0x8dc6fb4d9f8502 0x38c60b281309bef 0x212719c06f1149) (w 0x141c5714085834a 0x1166283845895c7 0x2b2200ec1430039 0x13ec2d34ac98a0a)) (q (w 0x38de0b789409c6b 0x212549c1691525 0x50c52b408582d2 0x38e612a82f294af) (w 0x28fa70ac3e31c29 0x1d6c43d88251a3e 0x1cc425587229c77 0x38fe0ff81aa9c7b))) (q (q (w 0x2af25e0c0db1781 0x24c53a4e4181e2 0x391606d87809c87 0x391e3ed84b30ed1) (w 0x39263cd813d0ef5 0x392e18983111a11 0x393618983111b51 0x201a727c32306ad)) (q (w 0x82435440e581ca 0x208c22b87589ca3 0x1ddc06d88329ca7 0x1e446c987a09cab) (w 0x38547054e578f1e 0x192c45689651a1e 0x4b472b879c9c2b 0x6e467b4e159c2a)))) (q (q (q (w 0x38262be8e089caf 0x21f43bd8d050fcd 0x1b4438a8e0910f2 0x382a72cc9c709d6) (w 0x38243cd875b0126 0x150409d8e5902d2 0x113c3ee4e0b91ba 0x396446e47d98fb2)) (q (w 0x396422788dc9cb3 0x1f7463f877291bb 0x213440d8849105a 0x2d5c705481b91ba) (w 0x1aa246ec4ff0a8e 0x1dea63fc31303ca 0x382e3ad879b1c86 0x396643b857f10dd))) (q (q (w 0x236c6ab8b571035 0x1e4272dc54709fe 0x378660e87331bc2 0x37ac6b2c57d1ac9) (w 0x1e6a72fc2bf1cbb 0x21f43f3877b0506 0x1ddc72187968507 0x398641087e30eae)) (q (w 0x382e4128e0b0fcd 0x1fac3bf8e430f3d 0x20aa721c8290ebe 0x13aa415c84d089e) (w 0x399641b8e638952 0x1f8e3f2857f0fc5 0x1dca724ce490eb5 0x2e847084e67827a))))))) (q (q (q (q (q (q (w 0x384606b82e09743 0x111c5784e698612 0x34162598d0495e3 0x1e6a735c2bf1565) (w 0x113c6b14d3f9a7e 0x230a736c97f1a12 0x15f463348c38afa 0x4b413e883698cf)) (q (w 0x237a562c093158a 0x211a737c3e90946 0x39c643d8825089e 0x12f2739c7d90fd5) (w 0x35443c74e75835a 0x95469a4e779ab2 0x39ee11b83569cf3 0xd3473ecd25169d))) (q (q (w 0x79469883569cff 0x13fc73f8b4f18fe 0x77c0d54c7f8c1e 0x31fc1a38e7c9cff) (w 0xc441898d4e98ff 0x241c59581b3114a 0xb0a452c60f04ae 0x95c45283471686)) (q (w 0xa2a452cc7f0c1e 0xd441a38ced03be 0xa2e45288ed1b02 0x22960a48df90e41) (w 0x241e10686a9169d 0x13fc307822b052e 0x241c1494b4380de 0x13fc307822b1686)))) (q (q (q (w 0x93468b8dea920f 0x93611782330456 0x22944e38c670505 0x1b4032802b0232) (w 0x2ac1d58bc911de 0x8cc1aa861507aa 0x1aa468e8211052a 0x241c1268293041a)) (q (w 0x8ac3078b4f0516 0x5ec40d424d845e 0x21ea141c13b11ba 0x2d5c1418355924a) (w 0x183c30a8b4f0b4a 0x82c2ae428389fe 0x31440d5812103c2 0x4860c5848506de))) (q (q (w 0x62e710857d1c3d 0x92c665812102f6 0x1bc03b806900e6 0x183c1418b4f164a) (w 0x9341ab813b0c2a 0x8ec27f828b1cd6 0x5cc0c58d3e8243 0x4ec11d812102fe)) (q (w 0xa2c307824d06ae 0xd5c69a82828243 0x486090828b049a 0x2a742ec418b84b2) (w 0x2b1432588ad12ca 0x16bc3ad88690e76 0x35f4477802b18ce 0x113c5a7890b164a))))) (q (q (q (q (w 0xd5c09d828b0c2a 0xa540468121049a 0x34d4481800f0316 0x14d4705418b8316) (w 0x193c4568e611c86 0x336c27586d90da6 0x35f4038806d0b5e 0xa540c286150a82)) (q (w 0x62c0bf817304b2 0x9341ab813b0242 0x96469a860f0516 0xfc470641218242) (w 0x37bc43e88790952 0x2d5c69f8e091036 0x242c5a785a519fa 0x3c1a68615089e))) (q (q (w 0xd5427f8e6b0c1e 0xc941918df08317 0x33f469f8de1029a 0xa2c30a8e6b0316) (w 0x1dea0c5c121069a 0xdac214806d182e 0x1a142e982951622 0x35f412c85af04f6)) (q (w 0xbe4633887d0e76 0x62c007844f069a 0x240c30786150242 0x320c6ef81aa8317) (w 0x126c419424d8366 0x1dc03984a30952 0x21bc4358d3516f2 0xa0e0c5860f0afa)))) (q (q (q (w 0xa0c2238cdf196d 0x4840c58e6b069a 0xdbe19281aa8507 0x34d411d826f1c3e) (w 0x183c14188590f36 0x4841a6818b19fa 0xa0e481828b1cd6 0xa0c214c2591a69)) (q (w 0x93414b42838316 0x37ec19283230152 0x62c67e82831bc2 0x62e090834d0c2a) (w 0x28241eb81890701 0x62c090834b0092 0x1245048e5c8313 0x315c0d98d3504de))) (q (q (w 0x486090818b0312 0x1dea0c4c57b10e9 0x236a0c5c7770afa 0x4866c086150242) (w 0x319c70a80930eb5 0x33bc01e8dfb1a7e 0x2d5c0f08e5b042e 0x15040078353169e)) (q (w 0x397c27f82c10c2a 0x48414583510572 0x7845fe424d8c1e 0xae472f824d169e) (w 0x1c02126c12106a2 0x14d632582838a2a 0x1cec3ad8ac50d96 0x37ec0158c6710d2)))))) (q (q (q (q (q (w 0x85c652803d0096 0xb0c63c84fd03c2 0x15041a8860f04b2 0xa6c160800f0c2a) (w 0x85c024828b0242 0x31e416184fd03c2 0xd44307824d04b2 0xcc031424d8242)) (q (w 0x2b7436a8e648517 0x17742af815f0e16 0x347c39d8deb0eb6 0xb0e27f88c310fa) (w 0x12410b81e11cb9 0x183c5a788ab0586 0xb041a882b90536 0xb0e30a8121057e))) (q (q (w 0x2bc2d584210909 0x17662018b8504b2 0xb0430a824d0586 0x12467d424d8242) (w 0x34241a983511206 0x93409082bf0572 0x37a466d8b72849b 0x19462c81190b5e)) (q (w 0xa642a0807100da 0x183c12c85d9128a 0xb041a9829b0c2a 0x78428081fd068e) (w 0xd440dc821519da 0x48415f824d1cae 0xb0e0c4887a8583 0x85467681e10582)))) (q (q (q (w 0xd4412681b91cae 0x236c126c121057e 0x15ec42242c18c2a 0x6e410a81e106a7) (w 0x9344238d630582 0x48415c8351057e 0x379c3c441218c2a 0x57c395424d9bca)) (q (w 0x12466b83d68583 0x1ebc407856a8e03 0x206e03b82988ad7 0x229627281210c2d) (w 0x4e246ec4ab0d69 0x128c5534903808e 0x241e250849d07d2 0x128c26789b11315))) (q (q (w 0xb06160874a953b 0x2a9e04081790191 0x47c08e832b0355 0x20400a801709b6) (w 0x113c220800e823f 0x37543c44ac5888e 0x2d0e1f48ac49623 0x314607a80e71211)) (q (w 0x1a1c34e8c0516ed 0x2dde094889107be 0x46263fc3f50b55 0x95417b4ca582f2) (w 0x12945bb4cb783ca 0x20cc0708a63094e 0x1241ea83a10756 0x1d5c63387970566))))) (q (q (q (q (w 0x139404680a30156 0x213c40687ad169e 0x24745124b778afa 0x335e12c8a7e9997) (w 0x337e2d283e9135a 0x332e1ea83a11995 0x332c676c3e31111 0x15f441980e119be)) (q (w 0xf540248c6699fb 0x263c3cb8cfd0756 0x1fec272800f16ee 0x2d3c65b890b0afa) (w 0x16342c488ae96ef 0x362454484d4915f 0x10a414a875709fe 0x2bc457829b0566))) (q (q (w 0x21443fd8b4f16ee 0x2c0c5614b778afa 0x2b0e5c289bd09fe 0x111c22788ab001e) (w 0x2d3c2be885116ee 0x22ae45284e50242 0x2a0a5bbcdd70fe5 0x20cc410844f19be)) (q (w 0xa6c22388ae98cf 0x12ac6338e790882 0x15f43fd88330eee 0x35445280f901da) (w 0x22ac090807500da 0x26b42a38a7e98cf 0x23240248ccb0e02 0x2b1403980d51066)))) (q (q (q (w 0x2084455807500da 0x2222380c8a50afa 0x237c1ea8a9d044e 0x2b143808b4f0756) (w 0x1fec455807500da 0x319c09088a50afa 0x34d414d88ae8e03 0x2b142be87fb0e02)) (q (w 0x484039806d00ea 0x53c3b147019156 0x126a410cb1102b6 0x53c3cb48ab899e) (w 0xc8471c49ad8ff6 0x2c462be89ac953b 0x1fec0ad8cef0eed 0x484380813b0afa))) (q (q (w 0x337e076882098cf 0x1c040908c671621 0x2c46055898e8e03 0x87436c804b17d9) (w 0x1dec57c84eb05fe 0x39c6288ac50fce 0x1ffc036807501e6 0x1c040908b1101aa)) (q (w 0x1b7617e86dc95f3 0x2d3a628c01700b5 0x14d434d4c67996e 0x9c29c453594b6) (w 0x228c24785df0012 0x193c4a788ad11ce 0x1b3c36982fd05f6 0x38427585910db2)))))))))) (q (w 0x166428f45398566 0xe841b982e50922 0x85c1ea83d703b6 0x1b8c1a1821d0c7e) (w 0x1c0c347862b129e 0x147e01e85df0e1a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222849156487367541195838406662),(7,1753174),(8,103375185313602399407587400),(13,109962371203209),(14,2535548817783202240660741470543901),(21,16308748318),(33,2435123348914091147270),(66,869294244556415120),(71,123615100178952994213257226),(79,1445724207648178236),(90,127008828088462),(114,188030850195478),(143,626466574553785706363132977289),(144,16644579511),(147,7018560508610361091499881717309471),(152,720663362091032718),(196,136355146301553),(197,15436316700),(204,87971601793169),(206,14905419600110310195234),(216,1324114368224616454),(219,1040455771018895529),(238,1342130966025822218),(244,127005874397235),(249,25942769225122153478127861994331950864809295323162),(261,16913375373),(276,277328793864097631546246447120),(287,1135036313882026129),(288,136904835915959),(290,34458075451054643992690728),(291,1378164162030895155),(292,8412557571359201657000),(294,864778000075071521),(312,1135012671898730652),(318,15772377103),(321,15532703502249109282872),(325,6494033124652764766344),(342,117570471193471488694116358),(352,7084234350619175419937),(353,16644915320),(362,1116998273120755879),(375,8412584595155854770319),(389,1751956332824813574),(390,11812520081),(406,74054565611136138632970388),(408,34760011924705551143452694),(409,1008889887535603799),(418,12215115830),(425,128657893761120),(426,16644882552),(432,156547503123621811077211596800598703620128),(433,14794739153262386675778),(439,8412584596255567839389),(443,1468229558448218118),(446,1040450275608436886),(459,1094502817254269082),(465,1486246156249423882),(474,4021867630863151349766),(478,56826044448500371395133588),(486,12550840477),(492,1121529913650503849),(498,33853612730416107618893890),(505,1522279351986061395),(518,921139219441970303187357696050),(520,931043344219167655751412285492),(521,819708462857895969),(526,133605831123122),(529,14564114486),(532,133605092688055),(533,73752592536779443454320793),(540,133605428519099),(542,118761685926089),(543,8412683686993852940441),(549,4464634531228745654297),(556,277331515939561726010775109666),(558,129205167079575),(561,123709554950237),(562,2434136767347830231678982132613144),(564,1121521666105204940),(566,8412728729038447386839),(573,14020088509751536091179),(575,1121521666105114777),(576,134705946517685),(577,37783396492999085485940824),(578,74961665925842512922214550),(587,134706416558269),(606,128655344058510),(611,1139536064883155144),(613,9335079442422691348680),(614,309521584070576447957808676896),(616,1139536065151606984),(618,1026940026482163865),(621,1139536064882999453),(622,11806461196059701379097),(635,194620672491619),(636,103366643851418),(638,15705358563),(639,16242229475),(640,16242262243),(642,206716307021912),(655,1349351631681939590480872493931007457230012431),(666,20106662764622995899104731524757667865),(668,90552358967883720048954968876020908681155780154744857),(670,139103993176234),(671,13282160193960348811304),(672,1117015867252736089),(674,136355079848104),(678,7708172341677700124820318760296474),(687,129207784546477),(693,4746393366420488496021469271588904),(695,14020088496555383291949),(696,13429734148749316948012),(698,8634085150470546735193),(699,1058458625931321514),(700,138554371571884),(704,217710819360870),(714,129208119943351),(721,139104664576106),(722,1884267),(729,10671538203),(734,13724918087124272185396),(735,103916131229862),(736,11843327642267988451354),(737,1139547611231568050),(743,1135043461982863572),(744,1135041812513849533),(745,1135043461982617780),(748,9150679558429120848024),(752,123617129618052973334986786),(753,15772377247),(759,75264229494205337832972438),(766,1117027413668823244),(780,1751936541212622854),(781,13651153631026661179442),(782,1769950939722104838),(783,14315123789751604543522),(784,1823994135250550790),(785,1842008533760032774),(786,15089887040847405711394),(787,3449143),(788,3514655),(789,3547451),(790,37782916774058281973399612),(791,128657693171867),(794,3318037),(795,12550750269),(797,3514649),(798,3547417),(799,3288653839),(800,3416349),(801,3514653),(802,3547421),(803,3121439),(806,9150593972441799458873),(807,3547423),(808,14499591230488700059682),(809,14647165183078376472610),(810,14499591248083033849922),(811,3187043),(812,87971601817753),(813,1032515441575152628765896966170),(816,1042471548207216034318083653688),(817,262473513392650549699564290058),(818,3350827),(819,1751958534264283146),(820,3186995),(821,34456821090472030252384262),(822,2892087),(824,1400655222267117600),(826,3547447),(827,2434136759790973803798492227059736),(829,15436611648),(830,3416379),(833,13872496542762679066649),(834,136355885326525),(839,3547457),(840,14647165200672710262850),(841,138554237534395),(842,11812519951),(843,124807925784691),(844,14942313105852063088706),(845,3579060201952221806617),(846,15052993570294320398402),(849,3187019),(850,122408203798455938494070850),(852,1135036313881641130),(854,34458075595187426402336840),(856,3383639),(858,284755528881373903497283764246),(859,3514711),(861,129206173704365),(862,15101288653),(863,2842945),(864,2842911),(866,3514715),(869,26599578080260235488075790),(870,1058472921260286097),(874,3514721),(875,11585118278274758623261),(877,11806208973589243494429),(878,164714113796475079411853005680590753005602),(883,18136064199188363872485390),(886,1562766664964194318),(887,5829855740962542395422),(888,13688047119174080364604),(889,3416435),(890,3449203),(893,1117019716348854414),(896,9150620989087667855457),(898,10671595673),(899,120960977617055),(900,3039547),(903,29319808829440772280672285),(904,136905506963637),(906,3416445),(907,1292583126337929242),(911,3383667),(919,50478224155869445255217178),(935,117570471175457090184601610),(980,68917073748248871836983433),(991,55616786528941771532173456),(1004,8265105217604838694970),(1009,128658297012282),(1036,8043744286519219970071),(1037,116010759012502),(1040,864778000343506977),(1045,9298167937122211668057),(1090,1094495120471548102),(1091,126453434597392),(1092,126453434687504),(1093,1654799),(1094,133605160050889),(1095,309517654212968340240143351840),(1096,3383583),(1097,2629919),(1098,1445673074652561430),(1099,118761685926041),(1100,10551947470165694996494),(1101,3383607),(1102,9150621011629736509529),(1103,11437373169657520209951),(1104,1117015863091658841),(1105,10551947470165694996502),(1106,138555109597281),(1107,1654929),(1108,1292568830941724704),(1109,1139531116342124698),(1110,3449209),(1111,4464621020978478514208),(1112,8264979067335235330075),(1113,26599578134303431016497166),(1114,1094503917638443206),(1115,126458870505568),(1116,3088737),(1117,8486484160886587252763),(1118,133605831098519),(1119,3383611),(1120,2892063),(1121,126453501796449),(1122,10604044318),(1123,4464580488031405129753),(1124,126453501706337),(1125,7121168378863849054238),(1126,86871083065374),(1127,120407261962393),(1128,12765583798204147130397),(1129,1654855),(1130,133048558166033),(1131,1058471268838629544),(1132,1058439931279917086),(1133,15436873824),(1134,284755528844466903997535723542),(1135,129207382008018),(1136,100615380738099),(1137,15503909066),(1138,9150625517433353994438),(1139,86441775180659589822799886),(1140,1094495670428688586),(1141,118211594469555),(1142,136354945843383),(1143,133603012305049),(1144,309521584070549424160954171448),(1145,128652457885712),(1146,1053920935470252129),(1147,127558852821161),(1148,129205166981262),(1149,8523418188582915293334),(1150,8966158066798841749654),(1151,1441214007528063008),(1152,87971601817742),(1153,87421510402193),(1154,1117015862554853489),(1155,542278793642921171429886263318),(1156,981870488190722141),(1157,15436562490),(1158,1008893187613794337),(1159,123705729663121),(1160,16643981415),(1161,13557153863),(1162,581647),(1163,86441553801713007995387935),(1164,708131022280062442320593084447),(1165,702623118883528763),(1166,1163335),(1167,10738720910),(1168,126456052400270),(1169,11437526296992653131814),(1170,136354877866097),(1171,11806479192865622130736),(1172,1135043461982617785),(1173,3732416480631746550397719739105311),(1174,213862125977699),(1175,10551974489564368805902),(1176,2629947),(1177,309514328670813196232205615135),(1178,725165861937872960),(1179,914316493377454108),(1180,127558852821175),(1181,19647258394216945615552526),(1182,309521584070535900715809177632),(1183,1139513522008596634),(1184,968361891486441614),(1185,10738720922),(1186,100616455323807),(1187,87971601817750),(1188,2892097),(1189,3121473),(1190,37783211921949166198456352),(1191,3383643),(1192,29319845736440270149992480),(1193,2842939),(1194,2580767),(1195,37783211917454912755327005),(1196,36574286084320138514333728),(1197,2629943),(1198,19647073926779507122053142),(1199,8458542304514273450104985848602655),(1200,2810167),(1201,1292563883072208918),(1202,3449175),(1203,2810143),(1204,26599578080260235488083990),(1205,3088727),(1206,2547999),(1207,1292563332980850710),(1208,4125806661722910743014263376384913609589063714),(1209,127005875388566),(1210,9150593984536427307062),(1211,2892119),(1212,75263602133733207933354120),(1213,123707272953910),(1214,11812552863),(1215,963869287847886934),(1216,14315123807345938333762),(1217,1135006073687965820),(1218,102815075917977),(1219,133606032556210),(1220,1139516821147631770),(1221,29319845722916825407553568),(1222,129758144315579),(1223,10671571094),(1224,2580791),(1225,18136064257745605194104854),(1226,1094504467595583658),(1227,120410952958111),(1228,3416411),(1229,2842967),(1230,1544785255830536218),(1231,1094503917571162290),(1232,15503909006),(1233,1622175),(1234,128653464576030),(1235,15704768542),(1236,127558852591799),(1237,127005875323022),(1238,8486367051903113371681),(1239,1134992872366907451),(1240,8486340029205837258813),(1241,8929061886975671803965),(1242,9298212941231439749181),(1243,19647110820264355939139598),(1244,8265123215508995563547),(1245,9298276039463033012434),(1246,14430150809),(1247,1917031),(1248,8486340030308973068315),(1249,102816686727318),(1250,102816686727321),(1251,1135030266030686301),(1252,129206173802669),(1253,1116994424628682904),(1254,3039553),(1255,968361341596418201),(1256,1116998273120780461),(1257,981863891188064346),(1258,37783211921949166198521888),(1259,37783211921949165929889821),(1260,2332704912893443004169322554933270),(1261,3039543),(1262,102816753819802),(1263,19647258443769736931311642),(1264,247613398103517356855681695750),(1265,247607957051759260403119505414),(1266,13872496542212319518776),(1267,3121467),(1268,9298275992726473170974),(1269,7896026205551489368087),(1270,1562797455048327238),(1271,1116976274834137143),(1272,1445688469694529562),(1273,160950341171357176943631089689),(1274,129207314727054),(1275,15772377230),(1276,9529810983),(1277,129205167063182),(1278,18136064262251954405949466),(1279,123155906691102),(1280,7084261359569871495198),(1281,13651108582383788974135),(1282,10552217703737335218207),(1283,120960977617083),(1284,12684992654),(1285,11409891470),(1286,11585073225236054728730),(1287,15503794318),(1288,129207314825370),(1289,1693481561116835896),(1290,1396207697464320022),(1291,14020088508102268911676),(1292,1116998270905163831),(1293,8412728725739308417174),(1294,118761685852310),(1295,123709488177302),(1296,1094495120404332698),(1297,127008023068814),(1298,27506309415048039130251290),(1299,1058469622188753101),(1300,7084252354570109820987),(1301,1026942225639637192),(1302,1654943),(1303,118211594494102),(1304,120410952949902),(1305,864790646137094288),(1306,134704738697353),(1307,1026944424662982860),(1308,1116998273120706712),(1309,1026942225236975816),(1310,1026944424931451080),(1311,13872496542762007986201),(1312,102815746965555),(1313,1013431422864801934),(1314,1693488158186733624),(1315,123617277192009961460531234),(1316,1094477526070542490),(1317,76171477315281164491440278),(1318,1094495120471548054),(1319,1163339),(1320,1094498968963555482),(1321,15772377286),(1322,1292586425544015904),(1323,3579078226246335963158),(1324,120410617782426),(1325,10551929440923711389721),(1326,1094498968359362743),(1327,133056142303399),(1328,101167352160409),(1329,27808651491856696322809878),(1330,1418651476888338446),(1331,16926990841650492131688462),(1332,11806479192865420607517),(1333,986391685037965471),(1334,8670992143371883397274),(1335,109412682498185),(1336,1026944424662892697),(1337,134702725243050),(1338,10551803340134145040406),(1339,1414224295198343194),(1340,4612172457219889520669),(1341,127008023134358),(1342,12765709902292852490266),(1343,1139544310481829994),(1344,1013413832088191132),(1345,29319845736440270149648410),(1346,3911052058432072925190),(1347,1139539913509396685),(1348,139103993348301),(1349,87421443293329),(1350,14698520718),(1351,9298253512116429856951),(1352,102815008792721),(1353,986394431937814670),(1354,26296202859679909463449626),(1355,26599578080272879938953242),(1356,1013430876934185105),(1357,1040455771153162409),(1358,1139513522344140954),(1359,1589788262728417294),(1360,10551929453568162258970),(1361,2515308503280075497729613917339700),(1362,824256049930616982),(1363,6789108968389319205000),(1364,116010826260658),(1365,133605831172279),(1366,1121529913046130869),(1367,8929233021562488823895),(1368,1711502556964552764),(1369,12349530281),(1370,297140974714950986839901093940),(1371,1094478076094881962),(1372,1697892797673570336),(1373,1058469622188777682),(1374,869297544366366874),(1375,127008090284242),(1376,1418702609883824188),(1377,626468692756833991946090766489),(1378,945838393240854617),(1379,127000640020519),(1380,62476231120297846563851675032787419202),(1381,133603012305055),(1382,37783396492986989851140125),(1383,299616249518986732073845473305),(1384,65288746582760457151651976),(1385,1292568831210225696),(1386,309521584070549411513952895005),(1387,63475320946320323218677814),(1388,1135036313882042570),(1389,9298253517067185127626),(1390,1135036313882026188),(1391,12618009843415447429145),(1392,36573216146123571549315086),(1393,277331515939597768003812868140),(1394,63140865388219903370051416335550316610),(1395,13651113095330674655303),(1396,129207382007962),(1397,10551929440373620023313),(1398,1837524727892598790),(1399,10552235715936553009183),(1400,118207567044691),(1401,12765709898993713274909),(1402,3039579),(1403,7342524800849396482188),(1404,74961887142627066329702432),(1405,127008760471591),(1406,972895731106177177),(1407,1878069771875745884),(1408,118761685827735),(1409,14497276105),(1410,111838699131638170830815282),(1411,623996742166823858302160109778),(1412,1094504467595583690),(1413,7121294492848293650486),(1414,1139544311555875029),(1415,1139544311555596466),(1416,12282224794),(1417,1445708812874612768),(1418,123615100291544634567647238),(1419,1819510327235371014),(1420,127008761258150),(1421,76473524203656097062863002),(1422,1135043461982617789),(1423,133603213525146),(1424,7748434238013682426006),(1425,15772385499),(1426,12349530271),(1427,96718677800186443045756969),(1428,9298248970029465772060),(1429,1094477526137757862),(1430,972878685320454280),(1431,1441253589946695712),(1432,1026942225773822109),(1433,136904701657289),(1434,14765744330),(1435,11806479192865622130720),(1436,133605428519069),(1437,11806479192865622065184),(1438,1765467131706925062),(1439,12617998506),(1440,102816619479190),(1441,675606471069343827),(1442,15705358442),(1443,10551785325185745502233),(1444,1094478076094898330),(1445,1121529911972421813),(1446,16376553698),(1447,1917158),(1448,15772262598),(1449,1540279456911474763),(1450,87421711761553),(1451,138554237534427),(1452,127558852821207),(1453,990895282853224588),(1454,127008291610829),(1455,14765744333),(1456,32040223946946570214768650),(1457,56825896815999337094086801),(1458,15503917271),(1459,8412701696994047139994),(1460,27808651491857247890653210),(1461,15503802569),(1462,129208120205527),(1463,14020088512500852293692),(1464,9150625517433354133702),(1465,36574286124867380446691360),(1466,123616834470152191827386402),(1467,8043645193034236928064),(1468,4612231017211802386520),(1469,10551929453568162258958),(1470,34458075464566542386429992),(1471,4612122915974116933661),(1472,1026942225639629000),(1473,517249969341432039186687935647780430217282),(1474,133605160050871),(1475,1121529913046376658),(1476,133605361270971),(1477,133605160050838),(1478,1053969321029198028),(1479,1117015867454570701),(1480,76171477324280667164786838),(1481,27808651491856696255627278),(1482,1711436585461579836),(1483,128106460790951),(1484,9150404801458388541468),(1485,8117553796212673691791),(1486,15772377181),(1487,120960977641626),(1488,136354945843415),(1489,15503909019),(1490,1544798451580682290),(1491,12618090910408166268950),(1492,12618090910408166268998),(1493,8117414171977224265882),(1494,309521584070535900715876286496),(1495,133603280773274),(1496,133603280773277),(1497,1121529913046163637),(1498,100616052662426),(1499,58337349238422802915295372),(1500,27808651550416138681237526),(1501,133056142319815),(1502,1094495120471548105),(1503,76169411027718040785748122),(1504,29319808829438023770046493),(1505,16926990841650492131713038),(1506,87971601760401),(1507,136355079987377),(1508,111611974123661),(1509,12765561280206010277917),(1510,1094503367748239538),(1511,1008906379672862737),(1512,126456051933238),(1513,1013428126947156118),(1514,819734304602726454),(1515,15200680102428179562528),(1516,106115086680118),(1517,123157517303862),(1518,15704965174),(1519,11806208971389213605905),(1520,1116992773347090489),(1521,129205167079578),(1522,1094503917571096746),(1523,14020088509750865256508),(1524,127005405561001),(1525,14020088505352482938909),(1526,15975673079436241494042),(1527,16711868617),(1528,129205234262170),(1529,11806479223652350337056),(1530,14020088496554242416693),(1531,114859759342597481028821024),(1532,37781330205425513064038426),(1533,1878069771674288188),(1534,11812552849),(1535,122407096840658888262115334),(1536,1026944424931295389),(1537,29319808829428677921341469),(1538,11806208973589042167833),(1539,15772262545),(1540,102816485294234),(1541,819754099772031030),(1542,13651153631026661310546),(1543,133605831155925),(1544,1094503917571219669),(1545,120407194804366),(1546,8671010157221442306190),(1547,66498447071048940483936400),(1548,869296444452053046),(1549,1040456872476901575),(1550,711654512695975969),(1551,9335079442422691332250),(1552,69823878784448976383066262),(1553,129205166784551),(1554,571996609764109550677930729494),(1555,19647258443765338347929626),(1556,9298023808193931870364),(1557,9298023808193931911324),(1558,37783211921949166131413024),(1559,1094498968963571890),(1560,127005942538390),(1561,11806208973588706598929),(1562,7969822190145430036630),(1563,118210050654367),(1564,127008761372838),(1565,8523422700980582056135),(1566,129207784661162),(1567,111829918476942290041921591),(1568,129204025663563),(1569,11437499272096421175334),(1570,15369691238),(1571,119311441748110),(1572,127558852731046),(1573,537320986753730234229943689230),(1574,1008911880251637793),(1575,13651396827605965365330),(1576,7416311777693990502540),(1577,120410684514446),(1578,101167352037527),(1579,12349530278),(1580,16376553623),(1581,11585118260682304167978),(1582,12617969311018801094687),(1583,134156727582907),(1584,837756402579406875),(1585,12987070831177165439005),(1586,26296202859679909463449614),(1587,126456388051098),(1588,1089968424253653008),(1589,986391134678106271),(1590,12617998509),(1591,6936818043812431773726),(1592,1103505618261156000),(1593,810742502202261534),(1594,1008911879311859776),(1595,864790096045736000),(1596,9298276039463032791218),(1597,309521584107551004197323767858),(1598,102815008759950),(1599,1099011914171326642),(1600,120410080772283),(1601,7121294485151041167390),(1602,1094503917571063974),(1603,1094503917638443174),(1604,102816753819818),(1605,9298167906338033598497),(1606,12416532649),(1607,139100771688618),(1608,102266192576654),(1609,1139539913509134509),(1610,139103993348269),(1611,102815948292238),(1612,702640714291093532),(1613,85771571437596),(1614,1135026963334570077),(1615,123157785739322),(1616,1013397337601654926),(1617,837748703112208442),(1618,56825306493165181198278796),(1619,118208238706845),(1620,106115355115578),(1621,128652524994657),(1622,1026938926702100680),(1623,1089950282312196193),(1624,9298248963432396005392),(1625,103366643630231),(1626,9298154425229187227804),(1627,129205167120538),(1628,6494015110253986848910),(1629,56825859922511189674983568),(1630,129207784521915),(1631,1135028616763613340),(1632,106115086909494),(1633,65289410570967669760229521),(1634,990912328639144093),(1635,136355079987368),(1636,9298140884736309698590),(1637,5239285192883954139162),(1638,1094503917571219657),(1639,1058472916629209118),(1640,136904701657257),(1641,34760233285634986286137366),(1642,15637749902),(1643,1139544310481870954),(1644,1053967119455453351),(1645,9298167934925336166493),(1646,2711851),(1647,7084391984306607366177),(1648,7121262966551994310710),(1649,65288783476248604570755208),(1650,69289822828910869351608530264234631194),(1651,9298276039463032750258),(1652,15772377233),(1653,120410617364573),(1654,126453434687585),(1655,100616052662429),(1656,133602945056927),(1657,8634112174271495397518),(1658,7084252339176946802713),(1659,1117019716348870822),(1660,106113476067358),(1661,792728652911616142),(1663,12802603403636021887036),(1664,14942200505962955137030),(1665,1622161),(1666,114852565094406981922807837),(1667,125357279051953),(1668,1116991675178483832),(1669,136902083346496),(1670,846818694760842776950768074774),(1671,846824135148410040490903928854),(1672,14630608986),(1673,12952928352),(1674,1026926830597660840),(1676,13651113095330339184727),(1677,8412728729038313152669),(1678,124806650757288),(1679,1135040155125457008),(1680,8929206002164486258781),(1681,9150404784419448447030),(1682,15772123323),(1683,68915671624569631903293594),(1684,102816283967639),(1685,8412710711340798935190),(1686,103367622207080622914215958),(1687,8375673092610463187110),(1688,1135036313881682090),(1689,9150454342157291380766),(1691,127005942538418),(1692,120406858768467),(1693,127006546411689),(1694,869298644481982494),(1695,15436333086),(1696,1040418382992457758),(1697,1058472918978617513),(1698,11437499272096421175318),(1699,1022419932166848682),(1700,1139513522210095258),(1701,810742502202212376),(1702,1053941280395296874),(1704,981870484633411611),(1705,11811512359),(1706,963853886832238615),(1707,702645114417979425),(1708,711654509138894875),(1709,6862891406993494630427),(1710,7896044219949998620695),(1711,963870386016215063),(1712,1008885483583037465),(1713,1008905284121591904),(1714,1035926881885814897),(1715,8966144560948835467414),(1716,134706416591060),(1717,11437373169657520111647),(1718,10551803352778528759833),(1719,10588822941716789379103),(1720,118761685926067),(1721,1139544311555645621),(1722,1121529911972405426),(1723,1135043461982658745),(1724,11806208974138932191257),(1725,10552181672741024563231),(1726,134156727550135),(1727,41875225666782005104206695762565955729),(1728,15503655095),(1729,15975272211238770434062),(1730,8486213926217247629345),(1731,1099011913835569335),(1732,14497276083),(1733,128104380104841),(1734,106394622148047674540294161),(1735,1121523314097201318),(1736,10738720913),(1737,309519770017737215563647942678),(1738,95119165497486),(1739,846779545021571226),(1740,123315045737123898500644930),(1741,102815948218510),(1742,1135036313881641003),(1743,711652309847171095),(1744,100616656527502),(1745,75263602025642968384438417),(1746,9335061411529963667552),(1747,1765467133854670854),(1748,1089970077414260850),(1749,9150404794861318774800),(1750,9298140877039728304144),(1751,1134992875521056829),(1752,981870488190181403),(1753,53198971783200660266270860),(1754,55919313131750608111542412),(1755,6863008500583537827867),(1756,66498483964537087903039633),(1757,76472675473257231524511897),(1758,128658095792295),(1759,6789208051429613404296),(1760,702640713217089569),(1761,1094478076094881946),(1762,6973711525362110013470),(1763,74960116241692341310070841),(1764,111829881506892948957519927),(1765,9298212975316300472413),(1766,41875144472763757057525538908229812372),(1767,1396198901371297830),(1768,1396207703839670327),(1769,122407096840672632358789126),(1772,1026919682966642856),(1773,6862891410292029530143),(1774,10551974491763392094230),(1776,1008893188419747873),(1777,864774698855833633),(1778,864774697848676383),(1779,711652310518341665),(1780,711654513232846881),(1781,98967590600816),(1782,9150566947541339070491),(1783,8043649714780571410522),(1784,810742502202146832),(1785,1134992875521319005),(1786,9298122867041077305433),(1787,869293696008462448),(1789,711652313672720417),(1790,702645112270495777),(1791,846779545692659869),(1792,869295894763380881),(1793,73147133381172415805235314),(1794,1540309143792574486),(1795,284753715345052498618726211606),(1799,9298140900131283918875),(1800,11584825526706189361181),(1801,127008962789574),(1803,15436914801),(1804,7121285486749087408273),(1805,127008090284182),(1806,66498041368780108440174737),(1809,86446239585456102966550550),(1810,7121222423158084190348),(1811,810742502202245148),(1812,963853890657984601),(1813,7895909108658951888924),(1814,37782326473739374294351901),(1815,120408805474463),(1816,87421711753358),(1817,12617998487),(1818,1099011915513651410),(1819,968380033428299918),(1820,103366643867802),(1821,931007081019916737689854804024),(1822,8043483056850581823504),(1823,1067478468093370536),(1824,986394433817034909),(1826,9297861642867312123931),(1827,8043618171438351753274),(1828,711654513232969761),(1829,9150454359204419666040),(1830,8929093430319905046642),(1831,7121271974300937879709),(1832,9298226495469085237418),(1833,8634040080387332194393),(1834,8486484144393913065499),(1836,138554170458236),(1841,12987070831177367224352),(1843,8264843959342521901081),(1844,11585118260681968443421),(1846,74961665921321318558793817),(1847,129207313866835),(1848,1117015867252408409),(1849,9150593984536695742522),(1850,128655343861799),(1851,981871590654828571),(1852,118210050850999),(1853,7121289990348245041297),(1855,1026923531458666664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac311803f07cd 0x147c29b86910d3a 0x38447388a30012 0x14e425284a70566) (w 0x137460286dc87cf 0x224445686870bbe 0x129c25283e70c96 0x3c2ec88790a72)) (q (w 0x13943ad82b30a6a 0x20443d881210ffe 0x1f9c41b80e110ae 0xfc466b887887cf) (w 0x124226ec5a507d2 0x192c4cc896516a6 0x332c01e88990c92 0x147e070882509ba))) (q (q (w 0x26f426a8b0306e1 0x9642018a7e8a6b 0x147c29a8a8909fe 0x21a442c883707ce) (w 0x1c043f38af90f36 0xf9e4528b4f0b4a 0xf42758c61153d 0x12741ea84a3099e)) (q (w 0x319c5a783e70756 0x22943808af90f36 0x22845618e708a3f 0x13945a7851f088e) (w 0x147e3808859114a 0x14d622384411ce1 0x2cfc73c82f9165d 0x1b640f288250d1e)))) (q (q (q (w 0x2a0c2758b4f09ba 0x3b407c88371212 0x1d429a83e701aa 0x1ffc28f84e500da) (w 0xf9e38088a50242 0xf54275803d153d 0x2d3c1d588df0946 0x1b403a853507ce)) (q (w 0x1c0457c879b09ca 0x1e6a1f3c51f01aa 0x56c0a7877b19de 0x1c043ff83e70276) (w 0x298a1f3c3550242 0x15fc3cc44dd949e 0x1fec2bf87fc8a3f 0x6540cb85a08a6b))) (q (q (w 0x65e227800e832b 0x2aa229bc7171131 0x147c3cb453980ee 0x1cc03a85ac8a3f) (w 0x58c0b087208b23 0x17660a78c768b33 0x1caa24cc3a50931 0x1aae6e0876b02b2)) (q (w 0x1b763ca814f0ff1 0x359a371c57f10e9 0x23841704701815e 0x22963468681067e) (w 0x13ca470c16b026d 0x73c73f4a898276 0x126a54fc2190436 0x172463f44ef89de))))) (q (q (q (q (w 0x2aa623389288b93 0x2b0e50f8cad1435 0x2dc257cc3c51669 0x27342cd4b039c26) (w 0x1c263848a0c965f 0x249a5a9c0d51419 0xe9451b4b718d1e 0x31fe1d38a3698cf)) (q (w 0x2e324f5cd9f13d5 0x1dc25c6c8e30786 0x159c2b54cad9ab2 0x15ae0ab87208acf) (w 0x335e0a9815d0e45 0x1d0a5c5c0ad1715 0x5743ad456b8ad6 0x16c44ea4cef8e76))) (q (q (w 0x80c01d4cfd861e 0x221268bc05b00c2 0x21641b848859876 0x15ae66b856a9877) (w 0x20f250cca190f75 0x5043914d359c8a 0x3842464d4f8296 0x1b0645186c11b3f)) (q (w 0x37ec3a98d610f21 0x21140a787fc9ac3 0x1e3c0a787f29b83 0x37066e087989bab) (w 0x375e3c781410ee1 0x1dac3a5813d0f11 0x37e60a387429bbf 0x37ee3fe81610eb1)))) (q (q (q (w 0x382600a823700c5 0x2252612c2a91849 0x137a705cd790122 0x1cca26fc36506ce) (w 0x16662cc875302ba 0x1ffa6eacdd51059 0x31d43ff4e0d8602 0x384e113873698eb)) (q (w 0x19244afc67d12bd 0x37e60a08df89c2b 0x1e426fdcdfb1089 0x20843fa87730282) (w 0x22f645e84409043 0x32a4b1c9630251 0x1fd270fc081014a 0x1ffa160c5990582))) (q (q (w 0x54c3b1491b9236 0x377e6ef8df90e8a 0x38863c081411009 0xbd417982511cfd) (w 0x3a607489ce84a3 0xcfa4e7c1b51b1d 0x2f408c4d8f8c6e 0x1d8c0ab87249c87)) (q (w 0x1dec0ad88469c8b 0x212c0a7879e9caf 0x1f0c0a787849cb7 0x397e1908bb09cbb) (w 0x1b5a6a7cd4f1c89 0x2dba682cd0513ce 0xa624f3c2e113ce 0x8ec4ef4e45815e)))))) (q (q (q (q (q (w 0x6e461882990536 0x3986308884893bf 0x1e12732c64f0251 0x6aa4f5cd5f13d6) (w 0x2da26afcb4d0b8e 0x259c21b4e6b81b6 0x19244cc848c92cf 0x4a44518d5a9cf3)) (q (w 0x22644498b369ab7 0x39fe14d8d809cfb 0x224c0954e81867e 0x2122741c0d71866) (w 0x5e461a4e85995e 0x32be0248cae986b 0x4aa743c2270e79 0x12439e4e8981ae))) (q (q (w 0x3a360e78ab29d17 0x2782205c40b13c1 0x100453d4415882a 0x3a3e305887e93c3) (w 0x56c4a3c9470ef9 0x28409d814f0f3a 0x53c0b0879d0eba 0x1cf40368b549d23)) (q (w 0x3a4e050875d02be 0x1df40aa80a10eb9 0x8dc6d44e939d26 0x2f404480591c02) (w 0xb2c6d440598176 0x32e46d440bb859e 0xcc05d83570646 0xdc41ca83d69973)))) (q (q (q (w 0xc8c6718e1d083e 0x8dc02b8da90112 0xcc01a80bb1972 0x36ca20fc77d10ba) (w 0xc941918da9046e 0x1df420f80590232 0x2594469843480b3 0x2e4c09783a10c96)) (q (w 0x209c41c84a901c2 0x1c405284470936 0x18c089811701a6 0xca46d48881002a) (w 0x38641ab87e90646 0x107e05d803d011a 0x8dc6d48089176d 0x3802029c41f00a6))) (q (q (w 0x14c01983251c86 0x1cf43be806d00b2 0x5240a681430eba 0x200409d8e930f3a) (w 0x36d408c40539d22 0x8d401983251c02 0x2247048da880b3 0x54701441f80b2)) (q (w 0x2ec20f80c90232 0x39ec6d4441f80b2 0x2ec04481131727 0x15c7278da8976f) (w 0x107c5db80c9002a 0x1cf43be80590176 0x4cc3ce814d0286 0x14c74888010276))))) (q (q (q (q (w 0xd5c02b80c880b3 0xf52084c10d0212 0xd5c09180551702 0x5400b8da90646) (w 0x2ec42e80c9019a 0x42c0448b92883f 0x42605d8109083e 0xcc085c04900bd)) (q (w 0x1cf43be8109046a 0x200409d814d0286 0x42602c80531d22 0x1df40ac80470e79) (w 0x4243ce813701ce 0x166029813b00b2 0x5240aa89470f39 0x4ec02980590eba))) (q (q (w 0x16608b806280a7 0x14c084c6151091 0x251e0708838883f 0x1df25c9c60d1091) (w 0x52c0ab879d0e0a 0x107c4008bb78e7a 0x36ce09d8d909973 0x15f44354db59972)) (q (w 0x217460083d706f6 0x1df402480531092 0x20046da879d0282 0x32e643c8cb9083e) (w 0x21e42bd83a710e5 0xf3e1e7885d14e2 0x1e746dac0a11515 0x200401a877d0282)))) (q (q (q (w 0x212442e8a71083e 0x13cc53883cf00a6 0x212442e8cb90276 0x224c49343cf80a6) (w 0x1f3c04d82a5025e 0x1fa41978273052a 0x82406a80ed00e6 0x20040408b5b0236)) (q (w 0x1b408d4e039102 0x21fc01e80811c06 0x5043be83d50416 0x184420f88010f3a) (w 0xf14306846f104e 0x32e42798a71079e 0x14c424885d0276 0xd408543c59b6a))) (q (q (w 0x2a2c3ce81410efa 0x4ec2798a7100da 0x212442e8cb9043a 0x107c40083c500a6) (w 0x46c0628062879f 0x36d62798a71006a 0x6643ce81410efa 0x21741e2821d079e)) (q (w 0x200402988490276 0x20045db8cb9083e 0x36cc39e4053883e 0x1d740a3879d02ba) (w 0x14e20f880100a6 0x4b20ccc2bb1b51 0x5bc09943c58c9e 0x157452f83d6879f))))))) (q (q (q (q (q (q (w 0x107e0f280490436 0x113c5dbcb65104d 0x189c6b54e03888e 0xe545294e198c96) (w 0x114468588029c3b 0x2e9c3f94d0b88ae 0x81e10380629c87 0xf5a694c2551a51)) (q (w 0x25ac51f4e4f8426 0x24824b5cd2d0b62 0x26642454d2d83ca 0x6e42984e7b8d66) (w 0x3a4e4b084349d23 0x81a74ac3f10921 0x1c2461f42078402 0xb4c16681aa8e13))) (q (q (w 0x3a6610e897c9d2f 0x1eea74dc2430fcd 0xb8a74ec74b012a 0x28620f8c1f703e2) (w 0x90c4fe41f797c2 0x286657a848c93fb 0x123229bc0e10a6d 0xcc43ed4e9f87e2)) (q (w 0x25541714ea18fd2 0x388c6ad87da9d47 0x1d4c4dc8e0a9ab7 0x382a711c7f50f86) (w 0x7946c74e0b828e 0x3a9611383409b1f 0x3a9e22b80930865 0x33761d18cdd03b9)))) (q (q (q (w 0x12440f6802d0766 0x1b1417282e11b3e 0x168437c86f70c56 0x12cc32d4ea981c2) (w 0x36560f08d949d57 0x36e2756c14714b5 0x22a40954db989ae 0x3abe18a82f49153)) (q (w 0x2cfa758c0751695 0x4aa759c1df0626 0x6ec10a4eb59122 0x3ae64fb84fc9d6f) (w 0xf541eb83a51835 0x3aee1bd8a529837 0x12ac2474ebd86e2 0x17ec2a4848e9d7f))) (q (q (w 0xc7418c81aa9d83 0x35142eb8c3e9d87 0x1b1c33a809b18ba 0xfc436186f512ca) (w 0x3b160a687848d87 0x1a72763c12d0f09 0x2f8a764c449089a 0x36c75f4ecb80de)) (q (w 0xf741f089809d7f 0xf5c1ca8b809d9b 0x50436d439587aa 0x18341f388469d9f) (w 0xa52768c1b90c16 0x21641248deb04e6 0xf45044ed38366 0x29a434388910256))))) (q (q (q (q (w 0x1e6c0a082950536 0x21f406a82e901e6 0x1dec18987ff1da2 0x1cea76aced3063a) (w 0x395c0ab879b121e 0x2d3a76bc77b0282 0x3b5452484ff0aba 0x6e4769820903f6)) (q (w 0x1cc76ace391da7 0x3b6676981df05e2 0x317c43d8d1f13ad 0x9dc15e8e490ffe) (w 0x21f414d82bb0572 0x20dc25989c30ef6 0x6cc76c8deb01f2 0x3cc7698ed110fa))) (q (q (w 0xae676a80ed0ef6 0x85464682011bd5 0x184c09049c384e6 0xaec1628dea8243) (w 0xae615c8b409c93 0xbe45694ed18156 0x2a7c01e8e33025a 0x51c14d808d10b2)) (q (w 0x1ffc3ad8ed10f36 0x37ac15c828f057e 0x38cc15c42bf9c92 0xcfa15fc2bf04e6) (w 0x270c1784895912a 0xa3c14682bf03be 0x34a415c428d8572 0x1c427e8a5c857f)))) (q (q (q (w 0x270e0f28b2b0372 0xae4146821318a9 0x9240db8b4e95a7 0x77c42c82190526) (w 0xae414689c30a02 0x6de15f8ad303ca 0x7940db81b9169d 0x1ea403041b7857e)) (q (w 0xc045b4428d9b6a 0x24841e681db0fce 0x5c1bd883715a2 0x13cc2518c01098a) (w 0x37ac0448db914e2 0x21f41468231045a 0x12430683d70742 0x1cec3ad877b114e))) (q (q (w 0x4ec0a581470282 0x27743f3428d90b2 0x5c41b8ce301c2 0x29c42798c01098a) (w 0xa343bd80891b72 0x1e6c3ff8deb0282 0x15f4419428d9286 0x316465c83310573)) (q (w 0x338c007808d04ee 0x5c1bd83790196 0x13cc2518c01098a 0x6ac0448db914e2) (w 0xf5c1b988a70742 0xec02d42bf8092 0x1e23d4c3c3002e 0x9fa419c0cd04da)))))) (q (q (q (q (q (w 0x9c441980bf00de 0x26f41c08e35083e 0x9c602483d7075a 0x16a20fcdd70fe5) (w 0x6ac01d827184e2 0x28ec1b88425084e 0xe543d48579147a 0x124453860d0786)) (q (w 0x39ea419c28d057e 0x122a569cba907e2 0x94c03c83e913da 0x1de24f6cad300a6) (w 0x289407f8b2b8af6 0x1e4129805281ff 0x27b407f83e907e2 0x107c02d80c50182))) (q (q (w 0x2a341d383c70356 0x111c2378a71001e 0xa3415f883309e6 0xdcc45383a11286) (w 0x1ffa060c04907ae 0x322406640ff9dae 0xa3660381e514e2 0x269c3bc81410ff9)) (q (w 0x19c07f828d0af6 0x3fe07d806d0356 0x13ca15fc0a1026d 0x12541d2883394e2) (w 0x10d440c878e93db 0xa943ea4a259752 0x28346b58a8d8fd6 0x19d431589a70846)))) (q (q (q (w 0x16ac0298a250d72 0x298425e8075035a 0xbe4137827b0632 0xd402d8123018e) (w 0x11bc538800f074e 0xf5c1b9844709da 0x229c4f680d50092 0x30025b4c0890c22)) (q (w 0x13cc087c10f18a2 0x27b407f81ab16d2 0x12445380c1057e 0x1b4033828c8183) (w 0x18bc0d5810f01f6 0x3fe02488a709e6 0x108c087ca97134d 0x3c06381ab14c2))) (q (q (w 0x29c41d383c700b6 0x35407f844708de 0x1241eb8373114e 0x3643bc40ff8182) (w 0x269c6d8857b106a 0x29846dc8423021e 0x3c06380c50356 0x29c41d383c700b6)) (q (w 0xdcc453844708de 0x3fc060804907ae 0x10942138270821f 0x1ea4270803b1476) (w 0x1f32138c3c30092 0x15f443c428d97a2 0x226c6a284e190d6 0x1fca317c3430d0e))))) (q (q (q (q (w 0x2da640089ed8662 0x2da4568862f0519 0x9dc0468c591d42 0x32c007829b13ba) (w 0x5c1bd837919c6 0x15e41388c010112 0x13cc25183c30356 0xe8430680ff021e)) (q (w 0x1241eb8373114e 0x874118822d0182 0x1ea451e40c18466 0xe9453884f3098a) (w 0x3fc15f80c081ff 0x3064538049045a 0x3fe40181410efd 0x1f3c3ce805316f5))) (q (q (w 0x20dc07087e6821f 0xafe6f287f484e3 0x19f438a847b05bd 0x1c84154873e88f7) (w 0x17742cb84328c5f 0x2d1c32588ad12ca 0x1ea622b8091152a 0x35b4568c9551cd1)) (q (w 0x25846a24b478486 0x2cda5e8c43516d3 0x2682628cd4512b6 0xea45b34c558092) (w 0x26c4d088269973 0x35b62bd887299c7 0x43a661c1791985 0x71c47c4db58096)))) (q (q (q (w 0x37fa6f2c1e5042e 0x51c5e14dff8642 0xe745154e498546 0x4621cec0c9019a) (w 0x38cc09c4a2b81da 0x39ee10e82189cd3 0x18a750c4a316e5 0x259c5bd4ed1830a)) (q (w 0x2e942194ed38136 0x210c0a48756974b 0x51c15f4ed58f2e 0x9343a98791057f) (w 0xd044a58be6849b 0x3b5e1e3803a9297 0x390e4008e430fe1 0xd0276cce29108d))) (q (q (w 0x1e4276dc7ff1b5e 0x1b744204edd9992 0x3b7e1bf800e8dbb 0x20da770c1e50ab9) (w 0x27740d54ee38d6a 0x25421a4ee58392 0x247a774c4511dcf 0x5dc3cd4eeb8096)) (q (w 0x1dec42387e714ea 0x2b4453a4eed8276 0x3bbe0b98bc495a3 0x2f9e6cf859717cd) (w 0x19f44cc871505c2 0x12a444c80e10c92 0x100c05784449de3 0x3b9414c4ef386fe)))))))) (q (q (q (q (q (q (q (w 0x7ec12b8c591afa 0x361c03a8b491492 0x261e68e89869b0f 0x95c52481fb1dca) (w 0x2a3a77ac2730392 0x2a3e12b85a90c02 0x72413b8a091a39 0xa542858d870532)) (q (w 0x3aac3d04ef784ae 0x2244095878f0ec6 0x192277cc6870d12 0x1fcc402812b1d56) (w 0x3be419f87890ed6 0x108477b803d1512 0x3e407986171252 0x1804342831d01aa))) (q (q (w 0x179c14d82f91dea 0x142c6c382771a3a 0x95c14c82950392 0x361c13b8d1d18da) (w 0xa6414a81c90a16 0x16445a44a8984ae 0x95c14a8a89151e 0x29760388a5c9513)) (q (w 0x270e54489c31a51 0xcfc4018a3f0e95 0x192c44888ad0d0e 0x2a3c096802a951f) (w 0x12401e8c170276 0x1a142e9836b153e 0x270c14d828f0bce 0x16bc13d8601177e)))) (q (q (q (w 0x361c03680ab00ca 0x142c057800f0146 0x23471982f914ba 0xa3e12b81211512) (w 0xa5414c8ef51691 0x3a9439e425784ae 0x297622784ea9387 0x6aa544c50f1c7d)) (q (w 0x22ac4104987930e 0x1ae4327812e951f 0x8dc16783569693 0x1e2409f872a9a53) (w 0xafa09fcd4f0ed6 0x61469442bf8166 0x298615d8a60830b 0x2be2694c1811b71))) (q (q (w 0x61c06043c98792 0x64e0c986628183 0x33ca331c1411d05 0xd742054af98096) (w 0x28962168a248817 0x33ea679c5d507cd 0x18544224cfb845a 0xbcc342849a9b0f)) (q (w 0xf5c1b984369b73 0x3a0e30988749c7f 0x3bd66318ea5889e 0x34a77bc44f16e5) (w 0x28043c24ef9831a 0x3bee4a48a5c9403 0x1ac45bd89150869 0x245636c86cf0c9e))))) (q (q (q (q (w 0x35aa77ec60d1081 0x87434a4eff8c7e 0x11840aa84cc8d2b 0x36c3b94f018972) (w 0x3c1604987509e07 0x1e7c783c3f10c35 0x399c3a94f098f1e 0x1bb42464e679bd2)) (q (w 0x2cec4af86888ddb 0x38544734f0b8602 0x34c410b48e78602 0x4ec08e8dde9c2b) (w 0x37366e6811c9e1b 0x2fa277cc0191df1 0x3ada787c8f703a6 0x96c2d64f1183c2))) (q (q (w 0x71c5524f138806 0x2a9672d8802838f 0x1ee272dca010f3d 0xa9443d4a8d951a) (w 0x174a78ac7cd0ffe 0xa9459b44218842 0x3c661808e0a9e2f 0x1e243cd82270e49)) (q (w 0x3c760528aa69e37 0x24ba78fc4d51c3d 0xc3c3f64f21807a 0x223a791c9af0ed2) (w 0xe9c65e488f8602 0x156c54485629e4b 0x3ac264849a9513 0x3ba44bb8c6281d7)))) (q (q (q (w 0xdcc51887f108a2 0x1fe460f88051346 0x1daa4bbc04b0276 0x1d2c07a897701d6) (w 0x3ae1fd83670fea 0x13be07a84ef1285 0x29641b88a0f0a69 0x2c443dd84ef01d6)) (q (w 0x3d44a18c131422 0x314a075c04b0ff2 0xb92075c0eb0096 0xfc4121849112a6) (w 0xa244b0843689df 0xe841b98ad28a6b 0x21f24b0c3d507ae 0x15f443749778c1e))) (q (q (w 0x2202569c87d1463 0xb8c17283010486 0x314e69088809827 0x1dcc3fa81570e65) (w 0x11d422041578d56 0x1104036849a8d57 0x1cc2e14d2187fe 0x7d430f4f2780ea)) (q (w 0xcfc0e185fb17ee 0x7ac0c94f298682 0x3cae17082df0052 0x31ca0f9c38b03e5) (w 0x932796c22d0462 0x322797c60f0c1a 0x1bc03482e7191a 0x3cb402480609e63)))))) (q (q (q (q (q (w 0x3cbe09d8f2f002a 0x2692799cd3d0309 0xcdc79880ed17c6 0x26967998015033e) (w 0x1e6c4d28d25134d 0x37a24d2cf2f0276 0x3cbe3c8824d062a 0x147a798c04913f5)) (q (w 0xc647968f31036a 0xc64796830d1b8a 0x147e79786151bbe 0x3cbe4d380ed17e1) (w 0x37a467c451f8a3e 0x31ba28fc51f1bbe 0x31ca637c3570596 0x3ccc63783110626))) (q (q (w 0x1246cd4c6f8466 0x3b5c02f4cf998e6 0x69445380491e63 0x3cc267cc13b19f2) (w 0x3cc645380491b36 0x269628f81a11349 0x1e5441080c119f1 0x269409d851f18de)) (q (w 0x26946e28f2e8a3f 0x20451549a58a3e 0x100c7798bcc98df 0xac3ce4bcd84b2) (w 0x33e646984368057 0x34126e2c9531419 0x147c6a74d058486 0x384e2be8e128a3f)))) (q (q (q (w 0x1f92797c2cb06ad 0x296a799c7e70af6 0x9d40654a5b9126 0x5041a140d181a2) (w 0x3646ac87689e6b 0x13643ba84d09e6f 0x354479b87da89a3 0x354673c812889b3)) (q (w 0x39e63a882a30fe5 0x3cde3dd814b0e4d 0x3ce63f9814b0e61 0x1dda6dbcdb70f81) (w 0x5043bd4f3b8afa 0x111c7314f3d8f36 0x1d9c090876a9e7f 0x13aa7a0c2a90566))) (q (q (w 0x1b3c1a0833f03e6 0x192444886410d0e 0x266c5e54f4385fe 0x1d0a7a2c3f1174e) (w 0x13ec2c84f419e82 0xfd423584409e8f 0x10746078d709e93 0x56c3a543f587ea)) (q (w 0x1dca607c7430ea6 0x2a543c84d7182a6 0x308c3ea4f4b8f86 0x228c1438c23807a) (w 0x3d363278675125e 0x1c347a7c5890bbd 0x200c3dd81f71e9a 0x200c23087ff0e96))))) (q (q (q (q (w 0x1eec04884e5057e 0x35146114f4d8e96 0x193c33a892f050e 0x2e742754c238122) (w 0x3d343f98c230db2 0x7dc3dd880308c2 0x308e3a584e5057e 0xb8a7a6c38f0829)) (q (w 0x96c5f14ac19582 0x3d4e2628dde9ea3 0x2ada6e1c3111b85 0x7646c54ab78622) (w 0x1cec0a5879a9b17 0x3cdc3c24f558ffe 0xfc43618d9e9e6f 0x3d662d88c3e9eaf))) (q (q (w 0x3d6e29485e91605 0x30466088ccd06e1 0x10da666c0e10921 0x15fc42149139226) (w 0x346440e4f5d908a 0x1424281882f10b6 0x34662278430903b 0x1cc439f8f070e81)) (q (w 0x3ce679c878e9e0f 0x1e6c1388ead0eb5 0x2cdc44988a29ebf 0x3d8e0368a109ec3) (w 0x5043ba4f6580e2 0x2d3a7b3c7f90f2a 0xa6452f8ad9171a 0x110451d8bd300ee)))) (q (q (q (w 0x3d9c27980a9147a 0x4ec6ef846f0c1a 0x11bc5c281211042 0xde409088211bbe) (w 0x377c41080a917a6 0x12468b40a98242 0x377c09d8365002e 0x4fa51dc121027e)) (q (w 0x286252fc1211a06 0x8ec12a861b09b2 0x14c1f889731433 0x3884007841b11fa) (w 0x184407f84a30c1a 0x20842798a3d083e 0xe040908f670276 0x23f60548a3b14be))) (q (q (w 0xf540908049027d 0x13cc47e83710786 0x3d9c4108a3b0276 0x31c14a48fd8242) (w 0x23f453883cb00c6 0x304051813b04b2 0x3d9c6ef8821027e 0x271407d4a5f8242)) (q (w 0x3140638a1900f2 0x3fc20f806307e2 0x11f451e83cb080e 0x23f451d8a7108ee) (w 0x28c054800f0276 0x20843068e210182 0x48409f8ddf1ece 0x31652f80530946))))))) (q (q (q (q (q (q (w 0xa6c3798c4f0529 0xfc45d488f10d66 0x4840298b5f083e 0x23ec52540fb801e) (w 0xdcc1c080fb04b2 0x20846ef860d0146 0x11f407f8d030242 0x28ec062844714e2)) (q (w 0x28c3068e2111fa 0x20840548f671bbe 0x1dda054c121027e 0x15ec2be87791c6a) (w 0x1da2062c4250836 0x294a07dcf571e62 0x375c51e8b571776 0x3fc2bd877901f6))) (q (q (w 0x128c09d80530c22 0x1dd46a7860d0182 0x208405487671bf2 0x2cb207dc7630672) (w 0x5c031803b13a2 0x3042768a3d0982 0x29c21c0c6110eea 0x1dd41c084f316be)) (q (w 0x229c1e3810a8703 0x42e3ba80c114e2 0x3141b883c3114d 0xe0408584f3197e) (w 0x1dd46a7860d0276 0xce441080a91bf2 0x42c27940c58ec6 0x37e441080c501f6)))) (q (q (q (w 0x1d8c09d83391a9e 0x389c5308766818b 0x20c3b18da30136 0x38ac046877f1516) (w 0x25841988447089e 0xdec1bf83710ede 0x1dc44e383a106e6 0x36544fb83d507ae)) (q (w 0x1de43bb8049180e 0x1dcc3ba857b0afa 0x10a42f68b848107 0xbe46368f2281f7) (w 0x6e43bb410b867e 0x1dec14983318afa 0x1bc19882968527 0x2cd2149c77b0526))) (q (q (w 0x2e5424384a3126e 0x2cec34487150602 0x1e04309876b0af6 0x1df21c0c60b0ef6) (w 0x1dc426c8f0b141a 0x2cec34388bf0702 0xa4c3b386110ee6 0x182c3c0830105b6)) (q (w 0xe0609286130ed6 0xe061c0858d0ef5 0xf1e06a8dcf0271 0x1a1c44d88bf05c6) (w 0x5b43a182a3067e 0x85c0d681db123e 0x89c39180450432 0xa4c3b3877b043a))))) (q (q (q (q (w 0x1dac30587810602 0x106e1c087630c26 0x6b40ed83c717f1 0xa4c3b38219042e) (w 0x1e0459d86871136 0xf1e309876b0c16 0x1ddc3be84fb0e21 0x15ec2be80830ef2)) (q (w 0xf1c11682311c4e 0x247c0b687430546 0x182c3bd8611008a 0xa4c3b386130ed6) (w 0x1dec30887731932 0x5b61c087630836 0x20841c0cd9102ad 0x18440b683c78276))) (q (q (w 0x2614607416d8c26 0x2c4a20dc13b02c2 0x38ac038833f19b6 0x365c61b813305f2) (w 0x1dac20d80f30c16 0x11de30886130ee6 0x13665f18c2917e1 0x149c35447119656)) (q (w 0x24846cd83d711f2 0x1dcc3058c9b0092 0x1dec59581e50c22 0x5b60b687690526) (w 0x2a7c022818f08ed 0x1dd471382d30392 0x5b414d86130c22 0x11de0f28b2a8527)))) (q (q (q (w 0x1c8e0b6877b1912 0x272438a8a170ef1 0x42c636868905f2 0x1dac30587810ef6) (w 0x28b4410816d0536 0x2cfa478c6130c22 0x23c419b847788ee 0x1dec309860b0e46)) (q (w 0x23c65fd86888e47 0xa6c3c0877b067e 0x184c3b58f2302da 0x18441e3860b0e46) (w 0x2cd464e47238c26 0x128c30887730c16 0x20c3be47238e46 0x184403980750b56))) (q (q (w 0x5b42f3860b0ef6 0x20e30887731936 0x325c343803d1d69 0x182c3bd87110216) (w 0x20c14d86130ed6 0x3262041c76302da 0xa143b34711808e 0x1c4409c808d04aa)) (q (w 0x1dc407b8bbf0476 0x1a1c44d894f14fa 0x1e043bd86110ee6 0x5b414d86130c16) (w 0xa4a07bc7230742 0x1dac30580f70216 0x20c0b6829b0c26 0x3dc07989dc81ef)))))) (q (q (q (q (q (w 0x2082041c16d0106 0x1dac30887730836 0x1bc4c740f78c26 0x3544ee860b177e) (w 0x184c0b680f70106 0x182c12a8bbe8217 0x3dc04180d513ba 0x3a149c61302da)) (q (w 0x1a1c44d889f1b12 0x2efc11d85ed0536 0x20c06a89dd0c16 0x1d8c309816d01ee) (w 0x20e14987670216 0x20c19f82f908ed 0x184c3b5877b01ee 0x2e52041c16d0536))) (q (q (w 0x1c542bd89370952 0x18443b9833f0d12 0x5b414d87810ef6 0x184c3b58f230e46) (w 0x18441e380830c16 0x68451940838c26 0xdcc01e8ed281ef 0x126c2ff89ba8217)) (q (w 0x16442028a510b4e 0x1de42bd877a82db 0xa6c29c8b988527 0x31744cd8d9e878f) (w 0x1d0c3b483cf0ec6 0x1dcc2258dc3089e 0x18543b38ce7138e 0x16443bf81210c1e)))) (q (q (q (w 0xfa4041816d0ee2 0x16bc201876f00e2 0x20821e7c0770b52 0xf1a20dc13b0266) (w 0x4cc06243c78106 0x1d8a23bc76b0276 0x3344488171122e 0x256459b84470d0e)) (q (w 0x1da4791874308ee 0x1dec3b382f30896 0x1e0463c8a4b163a 0x1dc42c8877f0c1a) (w 0x1ac03883e902da 0x20c201876f07fa 0xf1c03b85a90b5e 0x1dea29cc3cf0ed6))) (q (q (w 0x106c22785ed915e 0x16443bf85390ee6 0x20c201876f00e2 0xf1e1e7876b078e) (w 0x169c3bd857b0b45 0x2e6454a43cf878e 0x1d9c041876b08ee 0x7840da8e2688ef)) (q (w 0x11dc68382170432 0x2b6c3b18d5907a2 0x15f43bb898f11ca 0x8ec2c887750526) (w 0x96c3b4825900de 0xdac1b3816d0ee2 0xf3c2e983f50ede 0x16b412985a70106))))) (q (q (q (q (w 0x33da1e3c77b078e 0x15121e7c52b03ae 0x6ea1cfc39f03b2 0x2dea23bc1cb19e6) (w 0x193c33a83431dfe 0x13ec59545398d1e 0x271a1e3cf3b078e 0x1dfa2ffc4a3166a)) (q (w 0x1dea388c083115e 0x2d943bb43c7878e 0x23963bd87238afa 0x1dfc22788fb801e) (w 0x198247ec4470106 0x2cfc344868b05f2 0x186a330c1e51b1e 0x3144343842f0e3e))) (q (q (w 0x19843b48b370486 0x1d9c5cc857b0ef2 0x1e043bd8b290ed6 0x23943b783c70efa) (w 0x23f43b986150c1a 0x24de041877f088e 0x277c508898f1959 0x1da4791881b00e6)) (q (w 0x1de43bb8b410532 0x28c2bd857d0662 0x1d0c3bd876b126e 0x1834472876f08ae) (w 0x111c47e87730c2a 0x312198c0830efe 0xcc409d877b1dd6 0x3a198c44711f6)))) (q (q (q (w 0x1dec3b9844f0e46 0x1dfc198876b0c2a 0x17da198c4470106 0x62a19ec33d0b1e) (w 0x2ac588807312e6 0x17b409d83808b1f 0x163c5cc83310efe 0x3c8a1c0c76b0106)) (q (w 0x247c09d8bad0cc2 0x1dec2bd87790096 0xe0430687811652 0xf1c3be858f1732) (w 0x1dac19880830efe 0x1dec19887108703 0x30c40c5458f8ed6 0xa6c7a08b990146))) (q (q (w 0x1dac041877f0b1e 0x17b676f83d68b1f 0x1dec0c580c50092 0x1dac1c0858f027e) (w 0x271c1d585fe8703 0x1dec2bd8b790ef2 0xcc4041877f0c2a 0xf1c3be860f0f02)) (q (w 0x2aec75e43318702 0x2d5c27a859b07d2 0x39442ae43818d7a 0x163e4a48b36878f) (w 0x1ff2330c5e51c69 0x268235ec739044e 0xc8c1b747118096 0x16ac29088ea86df))))))))) (q (q (q (q (q (q (q (q (w 0xacc4b545a78b4e 0x1d0e362848a8e47 0x13fa3b7c169194d 0x27ec6838e15156e) (w 0x6e443648e583ca 0xab2475c57f042a 0x23ee09681290082 0x60c0c08e871001)) (q (w 0x350c7268b3e91fb 0x24de34984ff03ca 0xf44b98ce30f9d 0x2244094812b011a) (w 0x252640083410d0e 0x34a027c04f0171 0x235439e4961822a 0x26ee0798bf092d7))) (q (q (w 0x26cc0b581671d09 0xbe44dd8eeb10f2 0x5cc0bb8e849377 0x21e477589bb1002) (w 0x206c56288ae9377 0x20046c080a30536 0x21fc02981210372 0x21e42be886b0c16)) (q (w 0x1fa44518838938b 0xfa406a8bf11422 0x285e04d8c5d1542 0x1f3c04989c50eb9) (w 0x193c3588a17086a 0x113c564870d0e06 0xdfc1b888270812 0x301c1eb837306f6)))) (q (q (q (w 0xf6c2c4873d0092 0x217440983e307be 0x21fc02985f305f2 0x21e42be886b0c16) (w 0x26ec3ce8b93138b 0x21cc2bd88789377 0x285c037845c942f 0x2866154828688bb)) (q (w 0x1a043148ce314e9 0x76c0dc82e30f9e 0xc2409d82170432 0x1fa444084e101ae) (w 0x2522519c79d0efa 0x1a1c45f82e10476 0x35c18483390682 0x27dc6294949843a))) (q (q (w 0x338c53a864919ca 0x1f3c43c857b10e6 0x484683834f0692 0x28cc27089491002) (w 0x35c440813b10ba 0x25263f4877d0f3a 0x2e542518b2318a5 0x28ce440857b10e6)) (q (w 0x7742b886650dd5 0x7bc00f80310a96 0x21e20eec1070bf6 0xc2432487151466) (w 0x22043be803d1d12 0x1fa44a4879d0276 0x190438a81dc8ccb 0x20e42c28a7883bb))))) (q (q (q (q (w 0x12c1ea83a113ee 0x22043be857b10e6 0x25264fb88388dd7 0xc466e4a3381b6) (w 0xb8c24781ef003e 0x190433e8999020e 0x22fc3898b94803f 0x1bac43c403185c6)) (q (w 0x3b9a0f7c6650fd2 0xb3413f466588ae 0x12c095879c8dd7 0x29c40fb4a3b807a) (w 0x128c740861109e6 0x1cf42fd886b180e 0x89c2c3857d10e6 0x200419f885d0af6))) (q (q (w 0xfc4f14a4b90f2 0x4a4602821f0012 0x1e743ae873d0256 0x7bc0b5817d0302) (w 0xb6c42d88130f66 0x1c4c19f81c31496 0x1a0445f86290d0e 0x20045fc830105c6)) (q (w 0x4a23d9c5f30c2a 0x31a24f1ca3b19c6 0x1ecc42488d591aa 0x2ec5374a4b8672) (w 0x85c1eb81fd03aa 0x12402f806106ae 0x1df41f1873d02fe 0x212401882f90612)))) (q (q (q (w 0x21ca018ca4b0f66 0x20e4077857b15d2 0x128c25c84a90efa 0x21e43d988490062) (w 0x2fe42c688788063 0x1baa018c0311002 0x26ec61340bb8112 0x35b440080311102)) (q (w 0x2204307821d10f2 0x3a2c4fb46eb8062 0xb2414a487387c6 0x66616281989497) (w 0x2f8c5f4826f1b51 0x6646184a5f83ca 0x24c04d875d0f9e 0x1ecc3f44199811a))) (q (q (w 0x25ca3d9c1db03ca 0x11847474a9f84da 0x2cdc3f44abb8eba 0x2ba615280531b1e) (w 0x2c4e1f18d030e79 0x33ca594c1b91681 0x2e5c1eb4b2b8372 0xc5c6924b2d8432)) (q (w 0xf46da4b8d926e 0x19c61528670972b 0x1a3c46a89b30681 0xeac41c8ebf0d8e) (w 0x8740298a2d0742 0x235650b80fd05b6 0x1afe59d86bf14f9 0x21e443f8be1115d)))))) (q (q (q (q (q (w 0x138455d89ab0c16 0x12c02986bf1102 0x8cc0428d069367 0xeac41c89b31002) (w 0x87442e8a2d0742 0x23543be8705142e 0x21602986eb03b6 0x1174375c0f3131d)) (q (w 0x1df45aa896a91ab 0x21406a804b1466 0x21650b88d50fd2 0x2abc339863b009d) (w 0x25741518827050e 0x23405587cf015a 0x6b43ae84e500a6 0x2004042804b0432))) (q (q (w 0x250c5aa81690e7a 0x3d3a4b5c0e7131e 0x21fc33f82a9115a 0x26ec30587cf05c6) (w 0x22040dc88791576 0x1df4519803109c2 0x14c0f287e912d6 0x8644be81db0eba)) (q (w 0x25ae50b80850096 0x26ec4008227184d 0x4dc0f7816f10f2 0x14c4be804b03b6) (w 0x1cf446a87e90e0a 0x25ac04280a11516 0x263a042c0d5142e 0x2144b588d58142)))) (q (q (q (w 0x25ae29c86b8810b 0x27ec3f480e11291 0x14c550810f007a 0x1f3c50b80850f3a) (w 0x185a4a4cbb7021f 0x79452f8eb3191e 0x26ce50b84e51a4a 0x3843be8cb91071)) (q (w 0x11d44d987e901ae 0x24bc3ae84d508e6 0x1e74029885d0256 0x209c3e78a17010a) (w 0x278a087c949021e 0x1fa402989f7128e 0x1e74087803d13f6 0x43e3e78a17010a))) (q (q (w 0xb8c4a3c9c51101 0x20e407089498062 0x27ec0ed87e913ee 0x1e74029803d042e) (w 0x192433e8a17010a 0x1b9c01889469367 0x14c10b8ce303b6 0x38465780850f3a)) (q (w 0xc643c80850f3a 0xbe402489c31001 0x1fa469289fb171a 0x21e443988390062) (w 0x1a1c3e78a1700a6 0xc608789b31122 0x66440d8a7b104d 0x1cf411389b7011a))))) (q (q (q (q (w 0xf40f088790092 0x200410c82150536 0xc409081b91b02 0x285c042879d00a6) (w 0x25243f4403189c2 0x12410b89fb03b6 0x19f443c83e30e7a 0x25cc3e789e30c92)) (q (w 0x354029806d00e6 0x2143ce84e10062 0x6644b44031942e 0xdfc39e8827045a) (w 0x14c58983e306e6 0x21ac01880850f3a 0x3992087c8790afa 0x209c38e822d0332))) (q (q (w 0x139c5b28b830e7a 0x16141ed83df07c6 0x1e74029885b1026 0x22042238031010a) (w 0x43c701887f0c16 0x43e43c857d10d6 0x20e41efc3ab0d75 0x8045f887e901c2)) (q (w 0x35401880850f3a 0x17a45e346e7821e 0x386c1bf82110a5e 0x21ac0cc88271342) (w 0xc4042879d0afa 0x66643c808d0dce 0x3794400803d1275 0xbe41378da9045e)))) (q (q (q (w 0x14c0f28bf105ee 0xc410e80850f3a 0x664373810f01aa 0x158c5b584fe8333) (w 0xeac4fb8b67041e 0x35c070877d1072 0x1e7442e81990fd2 0x43c06a8031010a)) (q (w 0x25947024031942e 0x12d476640858c96 0x28da087c3011316 0x21741bf8b6516a2) (w 0x35b441380311092 0xc45c9419990f2 0x12d60188e608423 0x2baa084c0310211))) (q (q (w 0x1e7434380e11122 0x5ac59d873d0eba 0x7bc47e818102fa 0x1fa4018884900a6) (w 0x3d9440d41ef9102 0x2e5406a81b90942 0x1a1c44889f71476 0x33a439e82271676)) (q (w 0x22043f481990756 0x21e402981091002 0x3844a1879c8a5f 0x28ec10d46e781aa) (w 0x6e474086871122 0x374409b473d80a6 0x245c51d879d0436 0xa9434388911136))))))) (q (q (q (q (q (q (w 0x1ecc39e87cf15d2 0x14bc41c81ef0dce 0x220408488010602 0x664018884900a6) (w 0x21e425a887f0fd2 0x14e01888490c1a 0x8e46b5890f0f39 0x23e46f28a09035a)) (q (w 0x224444d8b9513f6 0x21fc57482a50d0e 0xc442487cf0c22 0x2004440845d0332) (w 0xc60298211126e 0x30c2084c2011a8d 0x117401881b91a5e 0x14c108869303ca))) (q (q (w 0x138450b80531a4a 0x34dc08482f08063 0x14da029c1b9042a 0x3d9401887f307e2) (w 0xe843958995028a 0xf435d822d040a 0x3845a441098f12 0x28440ccc7f31c86)) (q (w 0x9dc40185ab08ae 0x1d2c0848c77057a 0x2bc05187890fe2 0xf403680ab00e2) (w 0x6e44d58215191a 0x34dc09085950faa 0x25ca084c973011a 0x342c3f841ef9eca)))) (q (q (q (w 0x267c0cc42058242 0x16543ea81ef040a 0x1c40dc8e45011a 0x28c3a580ab0f12) (w 0x81601e812112e6 0x193c2518f0d1145 0x390c07086b9159e 0x1d2c22b87890fe6)) (q (w 0x38d40f780310fe2 0xaf413b85bf1006 0x81410c81cf0356 0x1c403680a300ca) (w 0x4240f08e450156 0x16543ea81b90ff2 0x34dc4b9808d0242 0x127c7a982be8213))) (q (q (w 0xf41b987f30d96 0x156410c89a919a6 0x71c0eb8c8d09ea 0x1bc62b82d91536) (w 0x484125807300ee 0xc4084823b0372 0x1fc404981250166 0x263a0e3c5d50242)) (q (w 0x71c3c4806f00e6 0x6620e3c1210212 0x12c50887890126 0xb1c63b8c91007a) (w 0x92c039807718ae 0x1fc408487d50372 0x4840e388030b2a 0x66609087f11a16))))) (q (q (q (q (w 0x1fcc0e3c3f11d51 0x13d40258a110f12 0x376416483cf1356 0x92c039807718ae) (w 0x1f542a381b90ff2 0x3a3401881090476 0x1d2c3f881210b2a 0x235a0f7c1210332)) (q (w 0x360410a826d058a 0x1fe40cc874b03de 0x66609081090372 0x29ea0f7c2590211) (w 0x66403782059036 0x4260dc810903de 0x6663fe857b0ffd 0x1ff2084c1210212))) (q (q (w 0x42433d41ef8af6 0x1d642bd875a8423 0x1d5c2be875a857f 0xafc1d388e3058b) (w 0xa2216cc755146e 0x2d943ab445d9482 0xb6616c875b0afa 0xc224fc0e716a9)) (q (w 0x129c4c044b5990a 0x127c60744e1894a 0x16643a98de70672 0xf5c01a8af68a5f) (w 0x165661780308a6f 0x1d5c02483ab1445 0x1d6c2bd857d0eb2 0x16644cb8d608b33)))) (q (q (q (w 0x2b45e245998276 0x16fe3a9813b1bd2 0x212a373c95f0061 0x1cf63cf873f029a) (w 0x1d563ad80950f99 0xfc43a884571075 0x13aa3aec435086e 0x343a3bec3e31c7a)) (q (w 0x3b8a3cec753012a 0x1ece42387551212 0xb623e7c3f1001d 0x130c24d47e98122) (w 0x16b62d680308fe3 0x35522e1c5c30061 0x392c59f47e98fd2 0xb0a3fcc2c31a86))) (q (q (w 0x212a3fcc7f903ca 0x1dfc07f81430c2a 0x2fa418d81aa81ff 0xe8410e88831392) (w 0xfc474a834115e6 0x267c59f803105f2 0x1a1c40182c310c2 0x192444887f91332)) (q (w 0x25cc41487d11542 0x3fc488886d1746 0x3e43cf877f1076 0x1b403980f301da) (w 0x1e7a3fcc0d500ea 0x200606a812901e6 0xf4025812d0f3d 0x224440082f69027)))))) (q (q (q (q (q (w 0x34241a0826f0d0e 0xbe410b8a09043a 0x1172137ce4b1006 0x189c10e8215035a) (w 0x1e7c32587f91276 0x9bc01e804b1026 0x392c40182f90fa2 0x874475887484df)) (q (w 0x1e7c3fc893b196e 0x2f8a22ec03d0096 0x1a1c43a88911002 0x21b412483410afe) (w 0x85c4d58a09043a 0x392c401826f08ba 0x1fe417a886105f2 0xf431b893a8493))) (q (q (w 0xbbc401814b043a 0x1e7c43087f9042a 0x282c024873f0096 0x1dc53d882884df) (w 0x30c43e882f70136 0x3234137808d06aa 0x282c3fc804b0f3e 0x135479286e284df)) (q (w 0x244414875f019e 0xbbe03488610136 0x4ec0a280c90ebd 0xa2433986291026) (w 0x8ec037806905de 0x12c3cf8c8d05ee 0x72c0d680490e7e 0x2c7c0da84ff10da)))) (q (q (q (w 0x6cc3e88a0b0ff2 0x26c414426f84de 0x3adc07f8a7b0492 0x263c100831d0f3e) (w 0x1bc03b8d090fa2 0x2cfc17b8c0904aa 0x3422124c26f0ff2 0x9be60482f5063e)) (q (w 0xc2177c1e50491 0x1834441445d963e 0x2ebc3008b1c8c6f 0x96c2c885a9083a) (w 0x20061e885308ff3 0x13aa409c2ef0585 0x7f476b4827958a 0x229c060805f042e))) (q (q (w 0x4ec7b3813f0092 0x20820fec8211bbe 0x75c06948298c22 0x3b0241cc39f0a8a) (w 0x1d2a424c9990e2a 0x1764796485b8a5e 0x1fea2ecc22d0462 0x1e1a3fdc7370296)) (q (w 0x21763c487a1124e 0x1c82435cf5f0ffd 0x1d12390c725028e 0x576390815d0296) (w 0x1c86070830105c1 0x38d2392c3191a39 0x3caa439cb070b9a 0x21e60e18243053a))))) (q (q (q (q (w 0xb9243fc9950061 0x16bc75048819322 0x1bbe377879e91af 0xc21ffc3ff0061) (w 0x171c018425384a6 0x17362e680308b8f 0xc22e5c5cb0061 0x16ac01845a98b52)) (q (w 0x13ee27d80308b57 0xc22e7c5930b9d 0x164c280425b84b6 0x168e2d180308a03) (w 0xc21fcc3f90061 0x164c20343fd87fa 0x10162028030880f 0x972201c4030061))) (q (q (w 0x1714018425d8b26 0x96612c80308b8b 0x13fa475ca210061 0x294401844ff8b26) (w 0x244653f803091fb 0xc249bcb070061 0x22d40184947961a 0x25265658030916b)) (q (w 0xc220ec41d0061 0x2d34018495f9612 0x26565c280309323 0xc24cbcb890061) (w 0x223401849a99636 0x26ce5de8030911b 0xc24ddcb390061 0x2ecc01849c395b6)))) (q (q (q (w 0x17462c985d0938b 0xc224bc593092d 0x317c01849e3975e 0x288663c8030942f) (w 0xc2519c5931961 0x164c68f4a3b99ce 0x294658780309483 0xc252fc5931ad1)) (q (w 0x2d2c0184a7f9afa 0x293652680309537 0xc21cbc3970061 0x35cc0184aaf9ace) (w 0x2b2e62c80309577 0xc2556caad0061 0x2f94018465b8cb6 0x10e621c8030959f))) (q (q (w 0xc2477c8ef0061 0x164c71d43d987b2 0x2ba671a803095b7 0xc2555caab0061) (w 0x10a401845c98b92 0x1c0638080308853 0xc22c8c5910061 0x22f40184aeb9762)) (q (w 0x23a64748030917b 0xc2128c2510061 0x2e2c0184885910a 0x2926524803095e7) (w 0xc257bcd750061 0x3ac40184b079abe 0x267e4cf80309613 0xc2586cc870061)))))))) (q (q (q (q (q (q (q (w 0x3aac018428f851e 0x261e4c38030961f 0xc212bc2570061 0x2e1c0184b139de6) (w 0x2c7e79380309637 0xc259cce5f0061 0x164c6094b499a42 0x2d365e680309697)) (q (w 0xc25c2cf130061 0x370c01848e791ce 0x2ade55b8030970f 0xc25c4cf470061) (w 0x304401845a78b4e 0x20762c9881c9717 0xc25c6cf510061 0x3d2401843f587ea))) (q (q (w 0x3ee07d80309727 0xc20b6c16d0061 0x33c401846618cc2 0x164e2c9879c972b) (w 0xc23cec7f90061 0x36ac395403190e6 0x21ce0f583408ff3 0xdc25cbc91b0fcd)) (q (w 0x2a241d38c3b1c2e 0x2b43754baf969e 0x2ec61528cfc8dd7 0xb8a5d9c4470be1) (w 0x36c25983090a9a 0x2ede09d8ca68a9b 0x11bc5ddc0750881 0x2edc0ab8cd705b2)))) (q (q (q (w 0x2b40998137008a 0x2fb436c4bbd8276 0x262e4c584eb043a 0x2f16343889b1a89) (w 0x2f1e416844f1075 0x4ba5e6cd111069 0x584297496f92de 0x1e62297cc771ac6)) (q (w 0x1e125f2c7790286 0x18543dd4bed868a 0x2fee30787ba97f3 0x303e0bb817103ed) (w 0x862608c14917d9 0x304e0da8231008a 0xd143068e5d17f5 0x1f0c0a1878497f7))) (q (q (w 0x309e3b38615068a 0x309c3dd814117d9 0x25842794c278ece 0x34a4538496194e2) (w 0x4ec21180d29853 0x302a617cc270102 0x32a139c1cf04e6 0x4ec0508c0b8102)) (q (w 0x13ca61bcc270846 0x33fc2464115822a 0x1ee41f8830101c2 0x2947198acb001e) (w 0x128c08b84c50f82 0x2fec3e9892909e6 0x1f440198c190f76 0x4ec61381150196))))) (q (q (q (q (w 0x30ec26984f29877 0x30dc3c28e5d0c22 0x4ec0198c190f76 0x134e2118c2f184e) (w 0xb3c585806d0231 0x30de05e8c270276 0x32944e8827300c5 0x28472e806d0c22)) (q (w 0x1eec05e8c270276 0x302c61784d3186e 0x2f661384230276 0x309c09d80810231) (w 0x2c2c20987ba84e7 0x9ce3e18c2704e6 0x49c2d584250ba5 0x177438186b1129e))) (q (q (w 0x110456b800f12ea 0xa6c06382cb0946 0x2c2c1ab81230f82 0x1b403a80ef00e6) (w 0x1e1472e87bb0102 0x4ec3e8827301ce 0x546138bfb0fa6 0x14605e805100aa)) (q (w 0x184c3dd86591cb9 0x146613813b00a2 0x300402ac42309e5 0x309c09d87c700a2) (w 0x152028c0bd002e 0x2f400b8c010276 0x20ca02ac7c7184e 0x49e00b8c01006a)))) (q (q (q (w 0x2c2c3dd89011cb9 0x2f400a8c270276 0x4c2139c05500a2 0x4c60288c270276) (w 0x2fc209c23306ad 0x1540988e5d0f76 0x2fe05e82730276 0x108c0668e251831)) (q (w 0x4c472e87bb00a2 0x14609d80bf00aa 0xd40198c190739 0x309c09d87c700a2) (w 0x1540988e5d0f76 0x33841ab4051817e 0x309c09d80890186 0x15c60c8356817f))) (q (q (w 0x2fc02881230066 0x9cc0988e5d0f76 0x309c09d80bd00aa 0xd1476287c280a3) (w 0x15602887270c2a 0x14402a83451e6d 0xd40e7896080a3 0x15600a805b00c2)) (q (w 0xd453881150195 0x1e140a38bf880af 0x2f60288747068a 0x1d1c05e8c110f85) (w 0x7dc59b405180a2 0x27aa05ec0510f76 0x340205fc08d1c36 0x3844518e950012)))))) (q (q (q (q (q (w 0x1a4c36f87b91132 0xfc42cd84f509ee 0x2d941c0800f0f82 0x183430887d31a46) (w 0x1e8c448894f0e3e 0x1e1402887c70f7a 0xa342898423068a 0x30e3e6857b17ba)) (q (w 0x2cec08ac5870bed 0x1bc06641318602 0x7dc5f1808102fa 0x1ee46c780ed0536) (w 0x1f4c3dd8d230262 0x14430686150c22 0x1a1c3e68bdd0846 0x2f2061c0c30e26))) (q (q (w 0x2f6028874714b6 0x2fcc59382210489 0x19f434387211676 0x1443e286491122) (w 0x33416a8a208263 0x228c01e808d0df6 0x5f404081311132 0x5b43e080e1017a)) (q (w 0x1f2427d8b65001e 0x1eec211857d17ba 0x1f3430686150fa6 0x30c1a2878500a2) (w 0x2f630887d10f72 0x1f22098c3a11385 0x2f742be869309f6 0x13ec34942738f9a)))) (q (q (q (w 0x2f4306827285ab 0x134430440bd8186 0x1f64387878684e7 0x3c3b487db0fba) (w 0x13462e086da8703 0x20ea269cf031059 0x2ae42ed474781b6 0x1d1c3bf47d9854a)) (q (w 0xe8c2a7840c8e8f 0x18c431a86a30dfa 0xfbc15282a300fa 0x1b6c1db802104ce) (w 0x41c0828bcb091e 0x190c36286f50d0e 0xb84340867f117e 0x8612180db05fe))) (q (q (w 0x195432883070add 0xe2400983770d3e 0xb3c0d5407d8382 0x274a082c39d0596) (w 0x70635b8d0d174e 0x1fd20b0c1611ae1 0x58642d816119ea 0x2e9a133cde90f21)) (q (w 0x20b21dbc3f1133a 0x2082206c7710286 0x2a3a31ac60d0c1e 0x1bc55746558fe2) (w 0x1f1c2c8c5950b22 0x1b42118a4c8d3f 0x3b1a351c3ff0936 0x1254557808d015a))))) (q (q (q (q (w 0x1f0c27586d90c9e 0x111c02887c708da 0x125601e86a30946 0x35409580f50f09) (w 0xe5401e849511d6 0x1f0c27586d90c9e 0x111c02887c708da 0x13f224ac6a30946)) (q (w 0x1a7c1ff8abf1ec6 0x6aa24ac495149a 0x1064203469f99aa 0x10662d8844a880f) (w 0x7066a281c10ce5 0x1a8e62189db1b91 0x1dea378c6f11eb1 0x2342419c7e71782))) (q (q (w 0x1f345cb89019b8a 0x164a4b0c7e70ef6 0x164e35b86d509d6 0x18401d83650035) (w 0x6e10c8cfb00be 0x32da4cec3f115bd 0x182c476850101e6 0x296e02586fa93a3)) (q (w 0x296c280804b11f1 0x56c4574a8f8c16 0x39b463b8dc71bd6 0x302413783311b4a) (w 0x182c3068dff167e 0x3422137c0f30c1e 0x4ec63b8deb115e 0x4d42a081f70636)))) (q (q (q (w 0x9bc1098c7d1cd2 0x183c305860d01e6 0x9be4e88a8f036a 0x3cc59f82131cd1) (w 0x2a3e152833e93a3 0x1d2c40283f10831 0x1ae43478a8f0fe6 0x10664d183730eba)) (q (w 0x10d42ba857b1db1 0x2ae61a086870d62 0x2ae44da857b1b5d 0x3ac4e389ec936b) (w 0x2d5451683a1136a 0x4ec10e823902ea 0x31f47758139011a 0x14c40e9837301e6))) (q (q (w 0x140402582190a56 0xcfc17c8a6a936b 0x226c35b86870eba 0x4ec0fb82870ce6) (w 0x4d41278c7d011a 0x200c0798d090272 0x63a09ac04b0fa2 0x44401d820d00ba)) (q (w 0x29646358a6b1486 0x31f45378eeb0e0e 0x3cc09c8071036a 0x2374422403b8096) (w 0x111c3d98bcd0af6 0x20c4ee827b0be2 0x37aa02ec611177e 0xc647618735044e))))))) (q (q (w 0x184455c805d02ce 0x6d44e8813b05f2 0x1bc01d819901e6 0x31f47758139011a) (w 0x14941b9804b01e6 0x6d40d68373026a 0x302201dc9a3136a 0x37946988d1d01e6)) (w 0x12c01d81e513f6 0x77 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222849156487367541195838406662),(7,1753174),(8,103375185313602399407587400),(13,6493974575658250150030),(14,2535548817783202240660741470543901),(15,69288159443515199456957103638206169105),(16,2515303544870494221356987178024989),(21,10604134430),(24,623996741871657937073822146674),(29,343043011655595341297452215003660321448023),(33,2435123348914091147270),(39,693273020434100506016427982865),(40,12214255649),(41,8523418181985845526698),(42,564568666227206887421217218702),(43,4624946511013085029141205778276488),(44,66800125195689629997736072),(62,34712057826119396263493039813858120101784226947106),(66,1292611164287197206),(71,123615100178952994213257226),(79,1445724207648178236),(84,824245603696648223),(90,127008828088462),(93,75264635128894884081279129),(94,123707273224246),(95,8523368639639487447063),(96,1026944421978120337),(97,1013409982253522998),(98,47758325767883440792018972),(104,7969808679346279465096),(114,188030850195478),(116,968376734893449369),(117,120409409445952),(123,105565264421008),(125,136903627563122),(127,1116978477548183583),(130,4624936620792283013007125609889940),(132,15503646784),(133,60149335686491133622616095),(135,528139004677211781937263213393462801203217),(138,14020088509751938744369),(143,626466574553785706363132977289),(144,1581239),(147,564568665895151981096003018889),(152,9298217486069330231371),(159,864778000343892001),(171,1008911880117420065),(174,711652313672458273),(176,1008911880117485601),(182,136354610241650),(194,869298093518168209),(196,136355146301553),(197,15436316700),(201,32040223802813787805122570),(202,203417369329699),(203,117655865139289),(204,15705047104),(206,14905419600110310195234),(216,1324114368224616454),(219,12550856816),(224,2497980224019154689181930386972563338032504854),(227,284758249185828964745806757919),(238,69288544858815572641493215695201320977),(244,127005874397235),(247,128655746277440),(248,1414190210337841178),(249,3166841946426044110890936057734487742502641690),(251,1116998272919207993),(254,105563720744993),(258,1040449723704852630),(259,851275448067432584),(261,16913375373),(264,12886401088),(276,277328793864097631546246447120),(287,1135036313882026129),(288,136904835915959),(290,34458075451054643992690728),(291,1378164162030895155),(292,136351992594552),(294,1008911880251703329),(296,8412562077157113938034),(297,12148170866),(299,842273745968218226),(300,12282388594),(301,12550824050),(302,837769598330101875),(307,8264852999535111446558),(311,76473081450260485251522675),(312,981886980864598043),(313,76473561164706486102229020),(318,15772377103),(321,15532703502249109282872),(325,6494033124652764766344),(326,15436529718),(327,12550856818),(329,15704752156),(342,117570471193471488694116358),(348,126458467852378),(351,15704719384),(352,1008911879848984609),(353,16644915320),(354,15436283928),(362,1135036314217308274),(364,123709487775768),(375,136355213959288),(389,1751956332824813574),(390,11812520081),(406,74054565611136138632970388),(408,1277980),(409,1008889887535603799),(414,7708107968795989421022639869624376),(418,12215115830),(425,128657893761120),(426,16644882552),(432,156547503123621811077211596800598703620128),(433,14794739153262386675778),(439,1026926830597505181),(443,1468229558448218118),(446,1040450275608436886),(448,4543799557759496850596632258363447),(458,125359158403214),(459,1049459124130234482),(462,564567458592767445992035500180),(463,16644907145),(465,1486246156249423882),(474,4021867630863151349766),(475,34760011924706101771321366),(478,56826044448500371395133588),(482,1950076232918024206),(483,1135036313881780394),(484,15906595021),(486,12550840477),(487,1117019716349010086),(492,1121525515335049330),(495,129207314555053),(498,33853612730416107618893890),(499,136354878382177),(505,1522279351986061395),(506,124259244089458),(508,120410819158130),(510,14295916658),(511,120410953375858),(513,14430134386),(514,14698569842),(515,981904030141407347),(517,247616118444883924500302872582),(518,8265123215508592926751),(520,931043344219167655751412285492),(521,869298094524858513),(522,2028471240184721324206693374050310),(524,23021416377124467411214261992167154343180929073174),(525,8265006121922577219617),(526,124259109585010),(527,8043645194137707954209),(528,1135043461982658740),(529,14564114486),(532,118209849516146),(533,73752592536779443454320793),(540,120960977428594),(542,118761685926089),(543,8412683686993852940441),(549,4464634531228745654297),(556,277331515939561726010775109666),(558,102815746965618),(561,123709554950237),(562,2434136767347830231678982132613144),(564,1121521666105204940),(566,8412728729038447386839),(571,1035919732711039073),(573,126035128903319903525101618),(575,1121521666105114777),(576,134705946517685),(577,37783396492999085485940824),(578,74961665925842512922214550),(586,986406528108871734),(587,134705007009907),(588,990912328639291546),(591,10671595665),(602,1058472919313989746),(606,128655344058510),(611,1139536064883155144),(613,9335079442422691348680),(614,309521584070576447957808676896),(616,2332638054761113460441623981957146),(617,8265123215508995792923),(618,1026940026482163865),(620,76170997470230225832083610),(621,1139536064882999453),(622,42920261207088902091038742),(623,1135030266232520905),(624,117269494288334069109948482),(631,284753715308100463677694885914),(635,194620672491619),(636,103366643851418),(637,129208120270962),(638,15705358563),(639,15436898419),(640,15705333875),(642,206716307021912),(655,6899793938074766155806),(663,67706930258886040453578785),(666,26297162157928486757777430),(667,7563885732483159957646),(668,130869429999517199419834399),(670,139103993176234),(671,13282160193960348811304),(672,1117015867252736089),(674,136355079848104),(678,940939013525403961419945697309),(687,129207784546477),(691,579393721486876025016562384936),(693,702645114417717281),(695,14020088496555383291949),(696,13429734148749316948012),(698,8634085150470546735193),(699,1058458625931321514),(700,138554371571884),(704,217710819360870),(711,13023964301730452537376),(712,1026944974553014386),(713,583961764442307558823894739001171610361888),(714,1017933926738837618),(716,8265127751547974066200),(721,139104663519338),(722,1884267),(723,9003060573691461648498),(724,134155586650226),(725,134154512908402),(726,124258908258418),(729,10671538203),(734,13724918087124272185396),(735,67707778701016043375304728),(736,11843327642267988451354),(737,1139547609016713330),(738,136905641074802),(739,136905640812658),(740,1139528917520367730),(741,139104664068210),(742,134704470073458),(743,1135043461982617715),(744,1135041810500395123),(745,1135043461982617780),(748,58035080966592741019230241),(752,123617129618052973334986786),(753,15772377247),(758,15503310934),(759,75264229494205337832972438),(766,1117027413668823244),(767,1135030264956944477),(780,1751936541212622854),(781,13651153631026661179442),(782,1769950939722104838),(783,14315123789751604543522),(784,1823994135250550790),(785,1842008533760032774),(786,15089887040847405711394),(787,3449143),(788,3514655),(789,3547451),(790,37782916774058281973399612),(791,9150269686871960772624),(794,139098825392161),(795,136354542354552),(797,3514649),(798,3547417),(799,3288653839),(800,3416349),(801,3514653),(802,3547421),(803,3121439),(806,9150593972441799458873),(807,3547423),(808,14499591230488700059682),(809,14647165183078376472610),(810,76472638710391065552306209),(811,3187043),(812,87971601817753),(813,1032495794575179479632694444058),(816,9187537021627946123378),(817,19647221500728248306376718),(818,12618117929805699014681),(819,1751958534264283146),(820,3186995),(821,34456821090472030252384262),(822,2892087),(824,11474419785140407820320),(826,3547447),(827,2434136759790973803798492227059736),(829,15436611648),(830,3416379),(833,13872496542762679066649),(834,136355885326525),(839,3547457),(840,14647165200672710262850),(841,138554237534395),(842,11140472847),(843,124807925784691),(844,14942313105852063088706),(845,3579060201952221806617),(846,15052993570294320398402),(847,1049464069583896718),(849,284755831075917288663650066470),(850,122408203798455938494070850),(852,1135036313881641130),(853,1121514518809354390),(854,34458075595187426402336840),(856,3383639),(858,284755528881373903497283764246),(859,3514711),(861,129206173704365),(862,8633940996796946661425),(863,2535541388329872973888874172645402),(864,27808651527885493341773846),(865,859166961513258265664530341919),(866,3514715),(869,26599578080260235488075790),(870,1058472921260286097),(874,3514721),(875,11585118278274758623261),(877,11806208973589243494429),(878,1031447472856350753),(881,136355146301543),(883,1032479775902164654429017956383),(885,14429937823),(886,27808651527870649867649038),(887,9150296712870456139806),(888,2535600816705977789725482202652727),(889,3416435),(890,3449203),(893,1117019716348854414),(896,8412701704139731845234),(898,10671595673),(900,287236849089221411937397956634),(903,29319808829440772280672285),(904,15503909023),(906,3416445),(907,1292583126337929242),(911,3383667),(912,94905288935630121780789279),(913,309521584070549423609721593878),(914,8375673092609590755485),(919,50478224155869445255217178),(926,9150593953747551846433),(929,1932094823784398922),(931,9150566931048664883227),(935,117570471175457090184601610),(938,819738702582046743),(951,118210453299357),(958,871575679870109442291643645984),(974,136354609979506),(980,20106906128769766346185588702034739225),(985,37222805897928568520630582733133504544),(991,55616786528941771532173456),(999,117655462436947),(1004,36574286156377732552253472),(1009,128658297012282),(1012,1013393482733314071),(1016,1139534415481421978),(1020,9150449851753615007760),(1021,8486367044206531452959),(1024,1040455772360982671),(1033,16644530296),(1036,8043744286519219970071),(1037,116010759012502),(1038,1666451723256750181),(1040,1008911880251736097),(1043,106393220434204796455190560),(1044,1121501870935998497),(1045,9298167937122211668057),(1049,460560846853634004508767567904),(1052,74961997971732838896312468),(1060,126035128862779262621941786),(1069,1008911879848075288),(1070,792357794553666578273781809182),(1077,708167596012793995239099334743),(1081,11806208974138261200928),(1084,52174531574135881825911143057186021425),(1087,1062978720179241074),(1088,1400651923061030938),(1090,571997215002210520882378014834),(1091,126453434597392),(1092,126453434687504),(1093,1654799),(1094,118761685852274),(1095,37782916774043986778521632),(1096,3383583),(1097,2629919),(1098,19647258430245742634549270),(1099,118761685926041),(1100,10551947470165694996494),(1101,3383607),(1102,9150621011629736509529),(1103,11437373169657520209951),(1104,1117015863091658841),(1105,10551947470165694996502),(1106,1059731987518848873676346228762),(1107,1654929),(1108,19647110820264355939172366),(1109,1139531116342124698),(1110,3449209),(1111,4464621020978478514208),(1112,8264979067335235330075),(1113,26599578134303431016497166),(1114,1058473471284658290),(1115,126458870505568),(1116,3088737),(1117,8486484160886587252763),(1118,1017932277471658098),(1119,3383611),(1120,2892063),(1121,126453501796449),(1122,10604044318),(1123,4464580488031405129753),(1124,126453501706337),(1125,7121168378863849054238),(1126,86871083065374),(1127,120407261962393),(1128,12765583798204147130397),(1129,1654855),(1130,10671571097),(1131,74054860457265503704383520),(1132,1058439931279917086),(1133,15436873824),(1135,129207382008018),(1136,1013397337870090382),(1137,15503909066),(1138,76170997641389553070071950),(1139,309519467786282299260091490318),(1140,990912328974811250),(1141,986406529451376754),(1142,136354945843383),(1143,101167351930994),(1144,1445724207446720572),(1145,128652457885712),(1146,1053920935470252129),(1147,127558852821161),(1148,129205166981262),(1149,7890565457472423925014783756255249),(1150,1017933926604423282),(1151,1441214007528063008),(1152,2332717292293651395036583345496090),(1153,87421510402193),(1154,1117015862554853489),(1155,542278793642921171429886263318),(1156,981870488190722141),(1157,15436562490),(1158,1008893187613794337),(1159,123705729663121),(1160,1139526166391963754),(1161,12618482751613226860566),(1162,106690950599791403847639062),(1163,86441553801713007995387935),(1164,708131022280062442320593084447),(1165,864776897878794299),(1166,1163335),(1167,10738720910),(1168,126456052400270),(1169,11437526296992653131814),(1170,136354877866097),(1171,11806479192865622130736),(1172,1135043461982617785),(1173,3732416480631746550397719739105311),(1174,213862125977699),(1175,10551974489564368805902),(1176,2629947),(1177,309514328670813196232205615135),(1178,725165861937872960),(1179,623996741871657937073956601970),(1180,127558852821175),(1181,19647258394216945615552526),(1182,309521584070535900715809177632),(1183,1139513522008596634),(1184,968361891486441614),(1185,10738720922),(1186,100616455323807),(1187,1139534964968824946),(1188,101167351980146),(1189,309520072249192106574746091552),(1190,37783211921949166198456352),(1191,3383643),(1192,29319845736440270149992480),(1193,2842939),(1194,2580767),(1195,37783211917454912755327005),(1196,36574286084320138514333728),(1197,2629943),(1198,19647073926779507122053142),(1199,1062978720179503218),(1200,31905244877681586810489207680446119962),(1201,16926990787607296603275286),(1202,3449175),(1203,1292580927314640918),(1204,26599578080260235488083990),(1205,103668599058188042988945439),(1206,2547999),(1207,16624574865262352122691598),(1208,4125806661722910743014263376384913609589063714),(1209,127005875388566),(1210,9150593984536427307062),(1211,12953026672),(1212,75263602133733207933354120),(1213,123707272953910),(1214,11812552863),(1215,963869287847886934),(1216,14315123807345938333762),(1217,1135006073687965820),(1218,102815075917977),(1219,810745801005662322),(1220,1139516821147631770),(1221,2880342351894699334834249099640858),(1222,129758144315579),(1223,10671571094),(1224,16376414322),(1225,18136064257745605194104854),(1226,118761685704818),(1227,120410080764018),(1228,3416411),(1229,2842967),(1230,103367400765086945107173401),(1231,1058472920119394418),(1232,15503909006),(1233,1622175),(1234,842260001467932702),(1235,15704768542),(1236,76472712497364612953620594),(1237,127005875323022),(1238,8486367051903113371681),(1239,1134992872366907451),(1240,8486340029205837258813),(1241,986407080079990898),(1243,19647110820264355939139598),(1244,8265123215508995563547),(1245,120960977182834),(1246,14430150809),(1247,1917031),(1248,8486340030308973068315),(1249,9298217486069330952306),(1250,1121520564580032626),(1251,1135030266030686301),(1252,129206173802669),(1253,1116994424628682904),(1254,3039553),(1255,136904701427881),(1257,981863891188064346),(1258,37783211921949166198521888),(1259,37783211921949165929889821),(1260,2332704912893443004169322554933270),(1261,3039543),(1262,102816753819802),(1263,571983612040409045366091284506),(1264,127008291610774),(1265,103366643630194),(1266,13872496542212319518776),(1267,309521584070553912365539541018),(1268,9298275992726473170974),(1269,963870386419859479),(1271,1116976274834137143),(1272,1445688469694529562),(1273,160950341171357176943631089689),(1274,129207314727054),(1275,15772377230),(1276,9529810983),(1277,129205167063182),(1278,34758831188952601950732314),(1279,123155906691102),(1280,7084369466306188484638),(1281,13651108582383788974135),(1282,10552217703737335218207),(1283,120960977617083),(1284,12684992654),(1285,11409891470),(1286,11585073225236054728730),(1287,15503794318),(1288,129207314825370),(1289,1693481561116835896),(1290,1396207697464320022),(1291,134153036587122),(1292,11437526291493953937430),(1293,8412728725739308417174),(1294,118761685852310),(1295,123709488177302),(1296,9298276030114432434290),(1297,127008023068814),(1298,846816880043695580120248672326),(1299,1058469622188753101),(1300,7084252354570109820987),(1301,6936818032816577216652),(1302,1654943),(1303,118211594494102),(1304,138553901154417),(1305,9297807598024261525520),(1306,134704738697353),(1307,1026944424662982860),(1308,1116998273120706712),(1309,9298276030114096889970),(1310,1026944424931451080),(1311,13872496542762007986201),(1312,1134973634403524720),(1314,1693488158186733624),(1315,123617277192009961460531234),(1316,842273747041992818),(1317,1121496924475826326),(1318,986407080079573106),(1319,1163339),(1320,1139534962686836850),(1321,15772377286),(1322,1292586425544015904),(1323,3579078226246335963158),(1324,120410617782426),(1325,1117019716348854431),(1326,12987052816778924843040),(1327,134705275633779),(1328,12282405017),(1329,27808651491856696322809878),(1330,1418651476888338446),(1331,16926990841650492131688462),(1332,11806479192865420607517),(1334,8670992143371883397274),(1336,1026944424662892697),(1337,134702725243050),(1338,10551803340134145040406),(1339,1414224295198343194),(1340,4612172457219889520669),(1341,127008023134358),(1342,12765709902292852490266),(1343,134152768118898),(1344,1013413832088191132),(1345,29319845736440270149648410),(1346,3911052058432072925190),(1347,1139539913509396685),(1348,1058470170803470504),(1349,87421443293329),(1350,9150449853955188408377),(1351,11806461178467179749408),(1352,102815008792721),(1353,986394431937814670),(1354,26296202859679909463449626),(1355,26599578080272879938953242),(1356,1013430876934185105),(1357,1121511768487010418),(1358,1139513522344140954),(1359,1040433231030558870),(1360,10551929453568162258970),(1361,2515308503280075497729613917339700),(1362,9150593972440189042721),(1363,6789108968389319205000),(1364,76171477324287816272371897),(1365,124259512279154),(1366,1121520564311597170),(1367,8412701704137785655410),(1368,1711502556964552764),(1369,12349530281),(1370,297140974714950986839901093940),(1371,869297544567799922),(1373,1139534963089514610),(1374,869297544366366874),(1376,37783211921946417352228890),(1377,1026944424528674966),(1378,945838393240854617),(1379,127000640020519),(1380,62476231120297846563851675032787419202),(1381,16375799922),(1382,37783396492986989851140125),(1383,1058472919582457970),(1384,37781108803955435071840278),(1385,16913318012),(1386,309521584070549411513952895005),(1388,1135036313882042570),(1389,931007081019790602812944941112),(1390,1135036313882026188),(1392,36573216146123571549315086),(1393,277331515939597768003812868140),(1394,63140865388219903370051416335550316610),(1395,13651113095330674655303),(1396,1099007517198532722),(1397,103366643654770),(1398,1837524727892598790),(1399,10552235715936553009183),(1400,118207567044691),(1401,118761685508210),(1402,3039579),(1403,1121511768352768114),(1404,1053968771273375903),(1405,127008760471591),(1406,972895731106177177),(1407,1878069771875745884),(1408,118761685827735),(1409,1117019716349272262),(1410,111838699131638170830815282),(1411,9187505493678755217522),(1412,1121499123700424818),(1414,1058473471284396146),(1415,1032495794575179479080858001434),(1416,12282224794),(1417,127008022913138),(1418,123615100291544634567647238),(1419,1819510327235371014),(1420,127008761258150),(1421,1121520566325100658),(1422,1135043461982617789),(1423,139104932290674),(1424,7748434238013682426006),(1425,15772385499),(1426,12349530271),(1427,96718677800186443045756969),(1428,127006143864982),(1429,100616522113121),(1430,128105319891086),(1431,1445719259778662482),(1432,1026942225773822109),(1433,136904701657289),(1434,14765744330),(1435,11806479192865622130720),(1436,139100771557490),(1437,11806479192865622065184),(1438,1765467131706925062),(1439,12617998506),(1440,102816619479190),(1441,675606471069343827),(1442,15705358442),(1443,37783174879836731571675161),(1444,990912329042026610),(1445,777502511240898437642916806682),(1446,128657290354802),(1447,1917158),(1448,15772262598),(1449,11585253399457786454071),(1450,87421711761553),(1451,138554237534427),(1452,127558852821207),(1453,990895282853224588),(1454,127008291610829),(1455,14765744333),(1456,32040223946946570214768650),(1457,56825896815999337094086801),(1458,15503917271),(1459,8412701696994047139994),(1460,12654984380961251581974),(1461,15503802569),(1462,129208120205527),(1463,14020088512500852293692),(1464,15975443353523980795952),(1465,36574286124867380446691360),(1466,123616834470152191827386402),(1467,8043645193034236928064),(1468,4612231017211802386520),(1469,10551929453568162258958),(1470,34458075464566542386429992),(1471,4612122915974116933661),(1472,1026942225639629000),(1473,517249969341432039186687935647780430217282),(1474,124259243876466),(1475,869297544567668850),(1476,129208119681138),(1477,8671010171516301705330),(1478,129205166882930),(1479,1117015867454570701),(1480,76171477324280667164786838),(1481,968391028141899890),(1482,100616455315570),(1483,864793393506418749),(1484,9150404801458388541468),(1485,8117553796212673691791),(1486,15772377181),(1487,120960977641626),(1488,136354945843415),(1489,15503909019),(1490,35063091916325800731099158),(1491,12618090910408166268950),(1492,12618090910408166268998),(1493,8117414171977224265882),(1494,309521584070535900715876286496),(1495,8486520203983835267240),(1496,309521584070553915114050027549),(1497,1121530463204606041),(1498,100616052662426),(1499,118208171581473),(1500,27808651550416138681237526),(1501,118761685475478),(1502,968379483671765025),(1503,76169411027718040785748122),(1504,29319808829438023770046493),(1505,16926990841650492131713038),(1506,11843327641718031310870),(1507,9150593986729276547159),(1508,111611974123661),(1510,15705260122),(1511,1008906379672862737),(1512,284752808613717738307371589654),(1513,1013428126947156118),(1514,819734304602726454),(1515,15200680102428179562528),(1516,106115086680118),(1517,123157517303862),(1518,15704965174),(1519,11806208971389213605905),(1520,1116992773347090489),(1521,129205167079578),(1522,8633787881006215995425),(1523,517286689366230118061172669833153459150879),(1524,127005405561001),(1525,14020088505352482938909),(1526,12214255646),(1527,16711868617),(1528,129205234262170),(1529,11806479223652350337056),(1530,14020088496554242416693),(1531,114859759342597481028821024),(1534,11812552849),(1535,122407096840658888262115334),(1536,1026944424931295389),(1537,29319808829428677921341469),(1538,11806208973589042167833),(1539,15772262545),(1540,102816485294234),(1542,13651153631026661310546),(1543,9150598470542459920441),(1545,127004935708817),(1546,8671010157221442306190),(1547,66498447071048940483936400),(1549,1040456872946729102),(1550,711654512695975969),(1551,9335079442422691332250),(1552,69823878784448976383066262),(1553,5030619471559233034823523358998559),(1554,571996609764109550677863374870),(1556,564568667998080806049184645265),(1557,9298023808193931911324),(1558,37783211921949166131413024),(1560,127005942538390),(1561,11806208973588706598929),(1562,7969822188495894134929),(1564,127008761372838),(1566,129207784661162),(1567,111829918476942290041921591),(1568,129204025663563),(1569,11437499272096421175334),(1570,15369691238),(1571,119311441748110),(1572,127558852731046),(1573,537320986753730234229943689230),(1574,1008911880251637793),(1576,309519768837001462063827255318),(1578,15503909009),(1579,12349530278),(1581,11585118260682304167978),(1582,12617969311018801094687),(1584,837756402579406875),(1585,12987070831177165439005),(1586,26296202859679909463449614),(1587,8412728727938801524939),(1590,12617998509),(1591,6936818032816577257612),(1592,1103505618261156000),(1593,810742502202261534),(1594,123158188392512),(1595,864790096045736000),(1597,309521584107551004197323767858),(1598,102815008759950),(1599,8670996659068152242379),(1600,120410080772283),(1601,7121294485151041167390),(1604,102816753819818),(1605,9298167906338033598497),(1606,12416532649),(1607,139100771688618),(1608,102266192576654),(1609,1139539913509134509),(1610,139103993348269),(1611,102815948292238),(1614,1135026963334570077),(1615,123157785739322),(1616,1013397337601654926),(1617,837748703112208442),(1618,56825306493165181198278796),(1619,118208238706845),(1620,106115355115578),(1621,128652524994657),(1625,103366643630231),(1626,9298154425229187227804),(1627,129205167120538),(1629,56825859922511189674983568),(1630,129207784521915),(1632,106115086909494),(1633,65289410557456870878118033),(1634,990912328639144093),(1635,136355079987368),(1636,9298140884736309698590),(1637,5239285192883954139162),(1638,12765556771658043711519),(1639,1058472916629209118),(1640,136904701657257),(1641,34760233285634986286137366),(1644,1053967119455453351),(1645,9298167934925336166493),(1647,7084391984306607366177),(1652,15772377233),(1653,120410617364573),(1654,126453434687585),(1655,684626315714240545),(1657,126456119107681),(1659,1117019716348870822),(1660,1540342129074257942),(1661,95118494408846),(1665,1622161),(1666,37783396492986988307603485),(1667,125357279051953),(1670,846818694760842776950768074774),(1673,12952928352),(1674,1026926830597660840),(1676,12618117935304398225478),(1677,8412728729038313152669),(1682,15772123323),(1683,68915671624569631903293594),(1684,8301958157414907936913),(1685,8412710711340798935190),(1686,1058472368820109454),(1689,9150454342157291380766),(1690,9298140883638609731611),(1691,127005942538418),(1692,120406858768467),(1693,127006546411689),(1694,869298644481982494),(1695,15436333086),(1696,1040418382992457758),(1697,1058472918978617513),(1698,11437499272096421175318),(1699,1022419932166848682),(1700,1139513522210095258),(1701,810742502202212376),(1702,1053941280395296874),(1704,27808651527870649867649046),(1705,11811512359),(1707,702645114417979425),(1709,86446239720617418101612566),(1710,7896044219949998620695),(1712,1008893188151312417),(1713,1008905284121591904),(1714,1035926881885814897),(1717,11437373169657520111647),(1719,10588822941716789379103),(1723,1135043461982658745),(1724,11806208974138932191257),(1725,10552181672741024563231),(1727,41875225666782005104206695762565955729),(1728,15503655095),(1729,15975272211238770434062),(1730,8486213926217247629345),(1731,128655813328992),(1732,14497276083),(1733,15637545097),(1734,106394622148047674540294161),(1735,11806974655895244832800),(1736,10738720913),(1737,309519770017737215563647942678),(1738,129204227285134),(1740,123315045737123898500644930),(1741,102815948218510),(1742,1135036313881641003),(1744,100616656527502),(1745,75263602025642968384438417),(1747,1765467133854670854),(1750,9298140877039728304144),(1751,1134992875521056829),(1752,981870488190181403),(1753,10671497249),(1755,8043618185727237677083),(1756,74962440707106906177945754),(1757,76472675473257231524511897),(1758,128658095792295),(1759,6789208051429613404296),(1760,8634085138376321482785),(1762,12802558334100885135386),(1763,74960116241692341310070841),(1764,111829881506892948957519927),(1765,9298212975316300472413),(1766,5111711971772808855189187672096916),(1769,122407096840672632358789126),(1770,8265123235304366096417),(1772,1026919682966642856),(1773,6862891410292029530143),(1774,10551974491763392094230),(1775,864778000343957537),(1776,1008893188419747873),(1777,864774698855833633),(1778,129205167005838),(1780,711654513232846881),(1781,98967590600816),(1782,9150566947541339070491),(1783,8043649714780571410522),(1784,810742502202146832),(1785,1134992875521319005),(1786,9298122867041077305433),(1787,869293696008462448),(1789,8634085138375918829601),(1790,702645112270495777),(1792,869295894763380881),(1795,284753715345052498618726211606),(1796,7121204408760111603852),(1797,2398346975798534291481),(1798,864759855448563771),(1799,9298140900131283918875),(1800,11584825526706189361181),(1801,1035907086716248113),(1802,1135036313881624718),(1804,10588822942266880737311),(1806,129207314882761),(1807,7969961801733878521992),(1809,37222805922695227471906260298668179487),(1811,810742502202245148),(1812,963853890657984601),(1813,7895909108658951888924),(1814,37782326473739374294351901),(1815,120408805474463),(1816,87421711753358),(1817,12617998487),(1819,968380033428299918),(1820,103366643867802),(1823,1540309143725424662),(1824,986394433817034909),(1827,8043618171438351753274),(1828,2398324455051618361358),(1831,13288956071),(1833,8634040080387332194393),(1834,8486484144393913065499),(1835,1008892085954682913),(1836,138554170458236),(1837,9150449851754554531870),(1841,12987070831177367224352),(1843,8264852999535111446559),(1844,846779544954421390),(1845,27808651491857247890653213),(1846,74961665921321318558793817),(1847,129207313866835),(1848,1117015867252408409),(1849,9150593984536695742522),(1850,128655343861799),(1851,981871590654828571),(1852,8043645190834743615543),(1853,11141234737),(1854,309512515282083774287235506190),(1855,15503646777),(1856,11806956639297712128032),(1857,128655813443690),(1860,10551803340134145040398),(1862,12282372265),(1864,127008761233591),(1865,1400667868462891030),(1866,12765664862997775466522),(1867,1121521663957368985),(1868,11409809457),(1869,837732760126152755),(1870,7084369463005371957271),(1871,12765664863547799822362),(1873,1292566082363932698),(1874,8633945479504779223127),(1875,12618117929806504124441),(1876,284758249185828961997027688479),(1878,10551929459065653248025),(1879,869297543829495962),(1881,12953542829),(1883,1035927981665894568),(1884,126459072700558),(1885,129208120205513),(1887,12765583798203610259485),(1889,1026924631440031901),(1892,123314123386405015691821122),(1893,129205166882967),(1894,14315123814493300736017),(1895,11806208973589243486237),(1896,7121235930108675588232),(1897,26297162157928485549760526),(1898,8486511167094544711713),(1900,1008923974476628057),(1901,96723363592960381469196320),(1902,9298167939323516395550),(1904,129758144512187),(1906,8412557572458243481754),(1908,12618009843414642122777),(1909,1310879),(1910,708160040004947883829362425878),(1911,106113543618705),(1912,2535585955985303143781221217329166),(1914,7139987594759056507057262964244509),(1915,36574286124867380379582496),(1916,304928893974004401313958241800725153874064),(1917,11843354684208932642848),(1918,16980418656),(1920,37783396492990286909382681),(1922,8043465012764586795031),(1923,7505115550092362133623752429551632),(1924,7505105637502890508614596360028190),(1927,127008761004201),(1928,8671005642625155178664),(1930,1116998272918880313),(1931,96718677800160054364004384),(1932,37781330205429360616488985),(1933,864777999537807390),(1934,7932928700348474990728),(1935,68916704736807853516595336),(1936,10552181678238582693913),(1937,1135009371148263485),(1940,64475265903537215234865257122017591328),(1943,7121289988699447361689),(1945,15704997946),(1946,11806208971939439173661),(1948,8043645194136902647841),(1950,711654510548230177),(1951,12987485177736650776608),(1953,390660774542806199975480254115423709274138),(1954,284754017687192385712879280150),(1957,4543710409148386094868209466605594),(1958,2028471240184499819155473219788806),(1962,864777999538323489),(1963,299616249518986732075724759071),(1964,916113412467674390415538610231),(1965,127008761389254),(1966,128658297323616),(1968,309512515282083774287235506198),(1970,15772377239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296a02ec0ab1651 0x2a3c07540838a02 0xbe444d84190d0e 0x6b41a28e69050e) (w 0x175463e81f70106 0x3b2c0468eeb0276 0xec02580f30272 0x39a201dc05d001e)) (q (w 0xec77580f3069a 0x176137803b8096 0x8cc02280e70035 0x3c8c51488048037) (w 0x4462598e9e8107 0x2a3a09ac4e51df9 0x9cc432420d9df6 0xda417c830105fe))) (q (q (w 0x2642137c50f0a22 0x2142139c5110a16 0x1434285857d1272 0x15f442c434d90b2) (w 0x264c121899086d3 0x3b843f0826f01c2 0x20c428785110a16 0x6a40d3897f0136)) (q (w 0x15ec42c44198346 0x2d6420c88550a23 0x69c0d481a318ee 0x14ac0d6834d0f8e) (w 0x371a20cc50b0a1a 0x69c0d181a90c22 0xda420c88508e0f 0x1cd61b48c448833)))) (q (q (q (w 0x142c1b4852b10a1 0x11bc57e475d8a1a 0x6a45de8c7690cb 0x10643ca81a3034e) (w 0x35413789fc91bb 0x9cc02e89430fc2 0x31dc383813b11ba 0x1e543e381a70352)) (q (w 0x21443ae81ad0832 0x23760d1834d06d2 0x1f8413786711885 0x1c1c3e3827300ba) (w 0x21840d381a918ee 0x6b420c87950c22 0xd341b488510eba 0xda462288dd0346))) (q (q (w 0xda62628cc484df 0x21642bd8add10a9 0x4d420cc36d0a16 0x113c457413584de) (w 0x1cd440f426f854a 0x9bc30588608ce3 0x69c0d481a318ee 0x1c1e42c81351082)) (q (w 0x1dd46f880451c61 0x56c0b186dd0a5e 0x31dc1a687c70e0e 0x21040d381a90346) (w 0x21620b1c671026a 0x69c0d481a31aca 0x14be073898e869b 0x23404d87750f2a))))) (q (q (q (q (w 0x25fc1f885351c5a 0x106441884a9188a 0xdcc49c87c70486 0x142c2958529035a) (w 0x1f8409a88410a1a 0x69c0d181631306 0x4d61a685130352 0x9ca0b1c57b10a9)) (q (w 0x3b840b14135826a 0x216409a850f0a16 0x4d20b1c60f026b 0x39b45bc434d8c26) (w 0x2b7441884a90e6a 0x260c272836d0a16 0x68c0d481a710b2 0xd34430851110aa))) (q (q (w 0x21020b1c27302c6 0x4d609a81630c2a 0xc040b1c60b10f9 0x228c07087168347) (w 0x6a60a787fe834f 0x220a139c57b0e71 0x3c8c3ea434d9056 0xae441b40838106)) (q (w 0x1e3c0a487508573 0x1066038843c86db 0xdc221ecb1d0b55 0x4d426a4371826a) (w 0x142e09a8a1a89ab 0x10fa263c135098d 0x4d451b443f826a 0x143e09a8a708a1b)))) (q (q (q (w 0x6aa288c135126d 0x4d423441ab826a 0x14d609a8b3088d3 0x136a23fc13508fd) (w 0x4d426544db826a 0x19c609a8c1e8997 0x2e0236ec1351841 0x4d46834707826a)) (q (w 0x1cd609a8d268e2f 0x34aa3aec1351a29 0x4d45574775826a 0x1f1e09a8b668f2b) (w 0x1c023f0c1351585 0x4d46334701826a 0x20c609a8c7e903f 0x2212128c13504a1))) (q (q (w 0x4d451e4841826a 0x215609a8d1a90a3 0x3a5a42cc1351801 0x4d45834861826a) (w 0x237609a8ec2910b 0x3021cac1350729 0x4d46ec40c1826a 0xe7609a839c926f)) (q (w 0x306a4bfc1351dc9 0x4d45c54983826a 0xdbe09a836e9327 0xc2472c13511c9) (w 0x4d408f4031826a 0x26d609a8c28823f 0x152093c135024d 0x4d402b4055826a)))))) (q (q (q (q (q (w 0x274609a8f1e80af 0x1642082c1350209 0x4d42364591826a 0x4d609a869e88db) (w 0x286234fc26d1441 0x15ec42349ed812a 0x16aa50cc84513fb 0x3d3405c4a1b8b5e)) (q (w 0x176a514c3b9016e 0x1e2419ec703067a 0x2fc4757871f05f2 0x1a4c27a80ed0b36) (w 0x269c2d885f303ca 0x28de38c868b0f36 0x1e2442e83010229 0x1e1c38c868b0be6))) (q (q (w 0xfc451b8615022b 0x57238cc79b0b62 0x363c5b289a508de 0x1e3430a8789022a) (w 0x12cc76e87630e32 0x269c2d885f3090e 0x1a2c3cd857d0f2e 0x454591878e822b)) (q (w 0xe208ac9a70946 0xd5c08e83cb0466 0x35417c80810232 0x76c0f082e505be) (w 0x22465d43cb82f6 0x8cc1158c731906 0x320a243c17b045e 0x1efa38cc35717d2)))) (q (q (q (w 0x121c639808900da 0x8bc119822b090f 0x167238cc17b0e32 0x184c367871f1a66) (w 0x1e1c121856309ea 0xeac56781210f0a 0x21746f08a5c90bb 0x1240078b350946)) (q (w 0x18543c886130f3e 0x12c1d58f6513c2 0x28de75d853490bb 0x21761d58b3510ba) (w 0x21746a1875d1901 0x30544fa485d8756 0xd0242ec3ab10ba 0x24324fac7891e36))) (q (q (w 0x26c072490d934a 0xd7c6064a3d900e 0x11a45b24a4386ba 0x29be34285aa94d7) (w 0x35e475682dd113d 0xd7c50142dd8546 0xd6c6664a0386ba 0x27dc4044a7186ba)) (q (w 0x12442d9878a955f 0x35453b4ab994e2 0xd6c55c4a778ac6 0x14cc5224ab986ba) (w 0xd741ac8d18948b 0x132c70e89b2957f 0x1a4a265c3ff0756 0x15f440649b38c16))))) (q (q (q (q (w 0x3c3c0d54ac39022 0xb540f28abb1926 0x101450842d589f6 0x1bc4cf4abb9712) (w 0x28f256bc98f00e2 0x202453d8ab91336 0x1e2c4cf8a1100de 0x15ec4078b8915ae)) (q (w 0x2ae24cfcac31022 0x28f440486b31332 0x267c0388403080a 0x2b0c5c48ad70f16) (w 0x280c408857b101e 0x266c74a499f8dee 0x1e2c4048807147a 0xd6c07980f91746))) (q (q (w 0x168411d8be301aa 0xd7c37b8ac305aa 0x20442bd880f06ba 0x203a4cdc99f0fae) (w 0x1244404499f8af6 0x2344c780d501ea 0xd6c51e80e50f16 0x266c36286b706ba)) (q (w 0x280e56189a11337 0xf8c4058b510a19 0x204450180490e5a 0x2b0c4cd8b6506fe) (w 0x2042396c811133e 0xa3c3de499b8afa 0x13ec476499f8e5a 0x15ec406880f1407)))) (q (q (q (w 0x204439687bd0afa 0xf446484a3d8baa 0x3a445568a890356 0x203c27d83d90372) (w 0x1ef42be857b101a 0x20544cf88110e5a 0x2ac4b9499f947a 0x266c406872d0f7a)) (q (w 0x1d341648c309337 0x2afc0468451102a 0xd6440380e50862 0xd6639687bd06ba) (w 0x124455744318e22 0x2ac025898f01aa 0x10c4406857f101e 0x168437b86b70d8a))) (q (q (w 0xd7c1ad899b0476 0x267c39687bd06ba 0xbfc708435b9016 0x4a406a8a108863) (w 0x30c23a6c08d00e2 0x14cc05785df0536 0x6e45b28c49088e 0x17be05785ee8a67)) (q (w 0x2d946248533102a 0x1adc38183591872 0x8ec2d086f70e3e 0x202c4cf835d06be) (w 0x1cb43de8ac30372 0xd0c34a812c86bf 0xd6234ac68f0c9e 0xa6c34a86b9015e))))))) (q (q (q (q (q (q (w 0xd7c4b98d37011a 0x1fbc1ad878b029e 0x1ef40dc880b0242 0x238a1accac30e5a) (w 0x5ac4a2435b9062 0x29c4566878b0eda 0xd6439687bd06ba 0x267c52186f70d8a)) (q (w 0x1cc3eb8a111012 0x2344b98b2900ee 0x203429981b901ca 0x15f435b8703101e) (w 0x290c37b871f0af6 0x18344088815102e 0x267c39687bd0c22 0x393c2ae40e586b2))) (q (q (w 0xd941b389910bfa 0x22d40e686110a8a 0x38520e6c4fb096a 0x13ec0e68acf07a2) (w 0xe9c1b843598c1a 0xd764af81cd06f6 0x7840d5813511ed 0xd7420e83d104a6)) (q (w 0xd640e684fb12be 0x18341b589c2826b 0x7361ac81350aae 0x4d42ab821307a9) (w 0x150c2e9435d86b2 0x221467b435f8342 0xd744c8852b06be 0x183409a81ff039a)))) (q (q (q (w 0x23a09ac4fb06b2 0xc6427c408f81ca 0x7fe4608e62839b 0x1f9a1acc72504a1) (w 0x30240d5435d836e 0xd7e0f28de5192e 0x3c521b3c60b1e29 0x251c1b844f98c1e)) (q (w 0x28ba2a2c5730aaa 0x1a1427945558806 0xeac47545578842 0x1c964b68b7a8bfb) (w 0x4a2396c19f1e21 0x5143c4476d9d46 0x5760ae874b0e56 0x65a3c5c0e10ed9))) (q (q (w 0x14045a78b791742 0x129c2528aa28f7b 0xe6c5ac47d781ca 0x2bc4f0439b96ca) (w 0x2d24513850c8fdf 0x54c36d480787fe 0x202e52285a89013 0xdf61b8899306f9)) (q (w 0x257a406c4030881 0x251c1be8573074e 0xfd4288437d89f6 0x1f9a1fac4fb0806) (w 0x1ffc3e6887b1e2e 0x100c330457390fa 0xdf61be83f5101a 0xdfc1facb5109a9))))) (q (q (q (q (w 0x51c548879a8cc3 0x2b92407c75b19de 0x398c1c584490b7a 0x192444887150d9e) (w 0x2baa2dec0e50952 0x172c574481185f2 0x743bb40318062 0x21bc42787ad0f2e)) (q (w 0xd7a40ac0e51086 0x2dec550803d01aa 0xa144b68128902f 0x130c52e88469063) (w 0x36c470549458946 0xbe418b83210ffe 0x1b3c7318162862f 0xdfc58149479122))) (q (q (w 0x2d9423a8ba092bf 0x387c0ea80cc92db 0x2646040846f02fa 0x78e18e81e3167d) (w 0x36bc09586470bf5 0x191e43e879b1e7a 0x41c5fb83c108b1 0x19046d787b10c8e)) (q (w 0x29a40e186490e2a 0x1a1c76d877b10fa 0xce43cd812b1122 0x1a1c76d864703ea) (w 0x1e6c19c812b1122 0x1906306884688b3 0x191e3bd879b0286 0x382a4cdc9e1169d)))) (q (q (q (w 0x25da4cfc7ff172e 0x1dec3cd899f168e 0x74689499f8fce 0x215c3d8860f10fa) (w 0x1f9c121877b0f36 0x39407a80f901de 0x20943558f149387 0x18a43438aa11d9e)) (q (w 0x3cf42188681117e 0x267c3ad89c30ffe 0x1e6c03a806d01aa 0x90c077877b01ea) (w 0x1aae3e680f90fce 0x85a4e1caa11049 0x2244744803d07be 0x6ac76781e10d0e))) (q (q (w 0xa6414d82770392 0x16ac09087ff052a 0x1cc0368aab09fa 0x3e43f3879b00ea) (w 0x4843ff8f3d0ef6 0x4aa1efc0ef01ea 0x211c01e8a279e86 0x237c251860d07aa)) (q (w 0x13fc5a78b570756 0x4843ff8f3d07be 0x1d406a88570f62 0x3e43f380f50f36) (w 0xf7e07280ef0ef6 0xf54172803d14c9 0xeac323856303b6 0x3bc06a8b4f16ae)))))) (q (q (q (q (q (w 0x1f9c12180f50f36 0x13fc1ef87cd01f2 0x1cc75c85948c8f 0x50c68981fc947b) (w 0x1922521c77b0f36 0x26c550876d03ba 0x1cec2aa8309104a 0x130c674885110fa)) (q (w 0x1f9c3cd806d01aa 0xf7c3e6877b01f2 0x2d3c03a88df0946 0x3d407786471486) (w 0x184c5268e7083bb 0x1b3c3ff84eb088e 0x215c3d888911e86 0x20922aac0e5108e))) (q (q (w 0x3a24550803d147a 0x237c25181dd0aaa 0x1f343238a43169e 0x1d403680d507be) (w 0x3e43f380f50f36 0x2a3a0eec0ef0ef6 0x183c43d87ff172e 0x1f3407780f9163e)) (q (w 0x1cc03681dd12e6 0x17dc2a582e287bf 0x1a1c1ef887d0612 0x1924448867d0e2a) (w 0x20942d787cd1542 0x21c44cd85ab12e6 0x1cc03680d51712 0x1f9c07a879b00ea)))) (q (q (q (w 0x774077877b01f2 0x1b44b986aa87bf 0x7761ef81dd00e6 0x7721efc4751499) (w 0x77607a80ef1486 0x211c154814916e5 0x111c238846d10f6 0x22845b944718946)) (q (w 0x211a2aac87b108e 0x290c0a48647898a 0x11c444646ab8f36 0x16ac2d7842506e2) (w 0x294037879b0eb6 0x126c52c8795015a 0x17e2238c40503ba 0x170c43e86131c1a))) (q (q (w 0x184c3ff488d80de 0x193c34782dd11bf 0x223216ec6d90cea 0x1e6c4c7806f1436) (w 0x13ac368871505ba 0x126c251875b1c52 0x20943f3840503ba 0x235416ec7cd08e2)) (q (w 0x3b32446c1dd108e 0x2d3a50dc0e511f6 0x14d450883d706f6 0x2a845bd8c61007a) (w 0x3d0c46f4a458f36 0x215c3d8877b18c2 0x39442387e70946 0xb4459b87fe949b))))) (q (q (q (q (w 0x21f400b80d30536 0x22ac29a808102f2 0x126c4488687149a 0x77452c847f0fce) (w 0x11c44128a45080a 0x299620281dd0936 0x1ffc62d8bdf0339 0x184c34c854b0ad2)) (q (w 0x13ac43e84491706 0x1c5434386cf1156 0x19244488a4d0cfa 0x21c41f08a4507ba) (w 0x2234532873b1422 0x215c3d8884705ba 0x10140ee849b0946 0x1f3423888250fce))) (q (q (w 0x16aa16ec0e50baa 0x8ec38a888d9562 0x26c53a8ad10c92 0x184416e4a458612) (w 0x184c46a8de285bb 0xb74308884703ba 0x1ffc00b8978949b 0x2040a6814f0e76)) (q (w 0x13143ad884708fe 0x1e6c52186ab0a6a 0x296416e813b149a 0xb7620281dd0936) (w 0x34c03789290b55 0x5c040817f1986 0x37dc1458dea92f3 0xa2e0bf82cb059e)))) (q (q (q (w 0x104a526c4210b55 0x1bc5268a658646 0x5c4bc828b073a 0x1f20bfc17f0102) (w 0x27b421a85df0a3a 0x19d43588715115a 0x1b4436985b90b76 0x297477b86d90d9e)) (q (w 0x215c3d886ab0552 0x3943cd809b0946 0x10458a8aec80fb 0x26fc5508b7b086a) (w 0x1b3c508864f0d62 0x1cec0a68d8d0db2 0xe0c03e875b02fe 0x22ac264853510fa))) (q (q (w 0x126c2518a590f62 0x21ec3f3840503ba 0x211c412879b0136 0x5fe07284711ce2) (w 0x29d4145c8c114b9 0x211c0bf877b1486 0x10140ee849b0946 0x1e6c04d887b0fce)) (q (w 0x21f20bfc471104a 0x1fc43bd8a43148a 0x1e6c3f384a3098a 0xc04455887c8b73) (w 0x1ffc0a7820d172e 0x1e6c2dc884702fe 0x10140ee849b0946 0x21ec23888250fce)))))))) (q (q (q (q (q (q (q (w 0x8344558b9682ff 0x1a3c3e687ff0ae6 0x15ce43d8a5d0db2 0x10942dccacb131d) (w 0x77424d8a5909c6 0x12c54945bb880a 0x128c2b9860f0b76 0x209420281dd0936)) (q (w 0x1f34238884702fe 0x3bac0bf447185ba 0x395c23845bb8276 0x77424d88ab0986) (w 0x233c3ad46ab880a 0x54e09d877b02a6 0x131442388cf1bc5 0x101424d813b02a6))) (q (q (w 0x16aa0a9c7ff03ba 0x27542d7898f00de 0x1aac43e830102a6 0x126c25187ff1e2a) (w 0xa043f3840503ba 0x5dc775415382fe 0x5fc0a985bb08e2 0x28445a741538502)) (q (w 0x77412c8d3702ff 0xb740a94471880a 0xa6c61641538f9a 0x1ffc3f3887d08e2) (w 0x9642d585af0242 0xa6c69b42dd880a 0x21ec42383e71dee 0x128c16e85c30986)))) (q (q (q (w 0x77438088250936 0x54c12c85ab0b5e 0x53c32342dd880a 0x4ec717879b03fa) (w 0x54c09087ff05ba 0x54e20281dd0936 0x54c12d8a6d0b59 0xb760ee84050942)) (q (w 0x11744e781df130d 0x10941b8837b1536 0x13f452c849b0b56 0x96c20285ad05ba) (w 0x2baa16ec1dd02a6 0x16ac24d82dd0d0a 0x10140a9825b03ba 0xb744d484e285bb))) (q (q (w 0x96c2d5842514b2 0x10140ee849b02a6 0x16ac3098db885bb 0x21f478a89d688e3) (w 0xda43f886110ef6 0x16bc0db84a305ba 0x11c43ff849b0b56 0x774202815304b6)) (q (w 0x53c4c2879a85bb 0x2c7430888471bc6 0xb7409d82f30c0e 0x16ac21284710ffe) (w 0x77424d815304b6 0x290c5684153880a 0x184c43d42dd8ef6 0x29643ba849a88e3))))) (q (q (q (q (w 0x138e03b81dd00de 0x16ee0ee807702fd 0x24e40dc85eb079d 0x183c5cb46079862) (w 0x5ec1ce46479156 0x39c443d807d0eb6 0x14d42628b33108e 0xb743cd407d904a)) (q (w 0x1ffc0a7857285bb 0x131403e8b33108e 0x29643f382dd0a6a 0x1e6c04d849b0946) (w 0x1f641286070f9a 0x31843ff8f151129 0x182c30786470caa 0x26c03e887d1156))) (q (q (w 0x974136898f0f36 0x8ec2dd86070f9a 0x2844280806f00d2 0x20940a9807703ba) (w 0x14d45cd407d89c6 0x200410c425d897a 0xb765a7822f036a 0x37aa1cecbe9169d)) (q (w 0x93c2508eb305ba 0x774508850100fa 0x1b6216ec15300ee 0x3c5441289450a72) (w 0x19543058a2f10f6 0x1e6c3ff87cd0ce2 0x10fe1bc843e89c7 0x211c2aa8b731ce2)))) (q (q (q (w 0x2ec43bd83690a6a 0x128c0ee8a5902a6 0x155615285d5140e 0x290c0a78369108d) (w 0x29042aa45738f36 0x2d3a2aac87d02a6 0x138c2aa887b19a2 0x93c3e68a071bd6)) (q (w 0x54c12a8a110a02 0x1bc0ee898f0ae6 0x1dc03e82dd0ffe 0x642f580ce89c7) (w 0x2ccc3ad85290e0e 0xf4475b887b1c92 0x8042aa803d0092 0x31b40ef8c8f192e))) (q (q (w 0x1e6c2b984e3033e 0x1bc034823b131e 0x9543e684a1140e 0x774508850100fa) (w 0xb743ff815300ee 0x53c72087fe85bb 0x21c2271c79b1486 0x21a427f8b570afe)) (q (w 0xfa467c455582a6 0x26c35b81dd0942 0x84c58c45bb8f36 0x10dc1b8837307ae) (w 0x209404d83e907f6 0x35ec1eb45eb874a 0x1e6c1b48a430c8f 0x211c271864686d3)))))) (q (q (q (q (q (w 0x138e3cd862906d2 0x2c2fc85970511 0x1a24021889b0e2a 0x8e41a0804d0d0e) (w 0x8c3ff8b2d043a 0x2a845bd86130be2 0x21f45218cd110c2 0x21443838e711db2)) (q (w 0x10dc21a86710a6a 0x138c1b9837b07a2 0x16ec2f58a070946 0xbe402e879b0136) (w 0xbdc179850103be 0x54c0ee87b117c6 0x1adc31487cd104a 0x1094323c0e505ba))) (q (q (w 0x195650383a506e2 0x2ccc1bd83691ce1 0x1adc31484350caa 0x20943e6879b0136) (w 0xda60a983ab0a02 0xda41b982dd09c5 0x191a1b4c7cd104a 0xdc45998e7114be)) (q (w 0xda41f483fb18ba 0x54c1d283ab0a02 0x20943e6879b0d6e 0xda63e688250b76) (w 0x32ca271c071131d 0x54c323898f092e 0x7741b484e3140e 0x5fe0ee817e86d3)))) (q (q (q (w 0x3a440dc83d10979 0x140425081b702fe 0x5fe0a981dd1422 0x14640d6852d10d1) (w 0x16841448d8b09ea 0x111c3798627019e 0x22cc324864b06e6 0x33e04d8b7b1da6)) (q (w 0x125e7aa814d1a25 0x1ac1f48153019e 0x263c3cd8401104a 0x1ae39d807103ba) (w 0x22cc43d86111db1 0x20943ad814515c2 0xa6c24b8c64819f 0xfa439d80cf00d6))) (q (q (w 0x7744c7879b0136 0x1ae200882500e2 0x1244fb8983169d 0x1ae1fd806b019f) (w 0xdc2249c49307a9 0x124c24e83a5141e 0x1ac01e89f7169e 0x2d3a035c1dd07f6)) (q (w 0x283c43444978c0e 0xe9424ec3710afe 0xf44fb887107f6 0x127228cc03d07aa) (w 0x21c424983fb16be 0x289c423449393ee 0x133c261877b18c2 0x2c8c1d58ad90946))))) (q (q (q (q (w 0x3d5427f85a510e2 0x25cc0db835d0ffe 0x54c42b87b10242 0x7744c7879b00ee) (w 0x124c024851900e2 0x2f8c5a7449d81ca 0x90c03544c383ba 0x12743e681530fce)) (q (w 0x3d547208a4280d7 0x25942f583d28a5b 0x2dec769864b06e6 0x130c17b85010a5a) (w 0x12743e6806b17c6 0x1e6c28c84930092 0xfa40a981dd131e 0x1004412807700e2))) (q (q (w 0x27dc0858a5280d7 0x1c5c1a7827e8217 0x16bc1a087ff0692 0x154410b859d043a) (w 0xd2609d82df03b6 0x2e5c776891d1dd1 0x21f21a7c825011a 0xd3c45581691c1a)) (q (w 0x19f437986870692 0x19bc44d86290d6e 0x1d6c0d682890ce6 0x194050806f097a) (w 0x263c025808d015a 0x1ac50888711286 0x54c3f3824303ba 0x2ccc12e85308693)))) (q (q (q (w 0x35145a781ad1e2a 0x19fc313825d8512 0x7740358a110a02 0x54c3f382430502) (w 0x19bc12e434f811a 0x7740358a110a02 0x54c3f382430502 0x33ac2fd425d811a)) (q (w 0x21f43ff83010a96 0x1f9c50888711156 0xd3c16f825d0e2a 0x1ffc18081530486) (w 0x77403588ab10fa 0x51c628425d8fce 0x1d6c1a7c2a30122 0x1ffc12e80790102))) (q (q (w 0xd243cd87e702a6 0x1ac455887d00fa 0x3b6405b425d83ba 0x1cec56d81450c22) (w 0x266c067863b0e06 0x54c6a286731136 0x1ec45587e71422 0x2043ad8091010e)) (q (w 0x774035807d00f2 0x11c203dc3490f36 0x1d6c03d80878552 0x1ac0ee80790102) (w 0x1d6a03dc25d00fa 0xe7203ec25d010e 0xdbc192834b03ce 0x80c1198bc8810f))))))) (q (q (q (q (q (q (w 0x1284043811906ae 0x284414d807d02f6 0x19412e81dd00d6 0x29042ee406580f6) (w 0x1854309887b1ce2 0x1ac4558153014a 0x1264234407d83ba 0xe6c5b28ba10a6a)) (q (w 0x2d3c381807d0162 0x2340328d451136 0x2844280825d00f6 0x1f9c0a981dd00d6) (w 0x267a032c3490502 0x2b444bb407b98c2 0x2d3c4b688250136 0x1f9c1218a110a02))) (q (q (w 0x18a44e1407d8ef6 0x10c45a7868112da 0x1ec3ad807d0ffe 0x1943bd8a4318c2) (w 0x140412183490f36 0x54c0ee806b1422 0x5fc3e640658fce 0x3902032c06b00ca)) (q (w 0x15cc3ff807b85ba 0x1ac09d8eeb1486 0x1ec032407d80ca 0x1ec52c8cb480f7) (w 0xb744c4806b140e 0x11c2043c06503ba 0x21ea058c75b1e02 0xda4668871b16de)))) (q (q (q (w 0x1404438857f10d2 0x128c50881b702a6 0x21f417c806b140e 0xbcc1888deb1312) (w 0x19475981dd05ba 0x33c05280b0819f 0x12fc213884700f2 0x262417c887d010e)) (q (w 0x1ec3bd82dd05e6 0x7740358a0702a6 0x11a45d0407b80ca 0x2d3c346836916ca) (w 0x6dc0a98501067e 0x7740328a591422 0x1ec3ff807d00d6 0x2c60528774810f))) (q (q (w 0x7d4114804d1df1 0x1c6c2138edb0bf6 0xda429a83710d1a 0x15545998cd10076) (w 0x181423f887d0162 0xa74151875b0c22 0x21c14d8f150542 0xbcc17b82f903f6)) (q (w 0x54c28088570f62 0x1f3450384a314b2 0x7740358a11036e 0x1ec3ff807d00ca) (w 0x49c02b403b85ba 0x15e306887c809b 0x10c2032c61110f5 0x37aa035cddd12aa))))) (q (q (q (q (w 0xf9a03dc2cf0596 0x1b6a03ec9731496 0x1b544524087978a 0x24240ad8ac509d6) (w 0x2e5c3ff877b0fce 0x3baa058c87b0242 0x2c442380cf82e2 0x3cc07380731496)) (q (w 0xec46a80d500ea 0x190443e40b18142 0xec41b84b31212 0x51646a80e70ef6) (w 0x1cea0a9c3f11c59 0x395c0ac87ff1dde 0x38da0bfc8470ef6 0x341423241dd8096))) (q (q (w 0xfbc1f083dd0042 0x215c2238af312c2 0x1dec01d87e7106e 0x3943ff88250f9a) (w 0x79e025898a8043 0x79c0108a8b0e75 0x2cc0ee87ff172e 0x51407987e701aa)) (q (w 0x39c067817f108e 0x2c441288d50142 0x7761f889608043 0x1afc0f3c1db1d31) (w 0x21f451683a11cd6 0x83443d81dd163e 0x35441b87ff172e 0x1dec01d80f30fce)))) (q (q (q (w 0x39c0bf80210f9a 0x51406788470142 0x3baa010c8d50162 0x2e52010c02102de) (w 0x39d44f640b18372 0x182c073887b15ae 0x13ac43e89091672 0x1ac433a86cf1cc6)) (q (w 0x20947148ee90d72 0x268c09d837306fe 0xec41b8eeb0096 0x2c43e680210eb6) (w 0x1ac422a8434819f 0x29a41f5868707ca 0x1d5425982a31772 0x20943bd87ff075e))) (q (q (w 0x5ac0bb83a1075a 0x28b41b9837f0276 0x4d443e89a31dd6 0x1f3406788470c1a) (w 0xec41b88570162 0x2c607280210eb6 0x1b6c43e8b0f0d11 0x9643068b9701b6)) (q (w 0xec41b81b706ba 0x1b6a067c7ff0ef6 0x1f9c5cb80db13e2 0x33c4908d2d03b6) (w 0x1dec3ff887b0566 0x20dc0b581770c22 0x12c010875b0076 0x2c4775813b169e)))))) (q (q (q (q (q (w 0x1ffc5cb89f2828b 0x293c75f417f8fce 0x228427586cf129e 0x1f9c06d817f0c26) (w 0x1f344908d2d03b6 0x4ec5a7804b0eb6 0x16aa0bfc77b108e 0x2c441f385e700ea)) (q (w 0x5fa0eec94904b2 0x5fe42388371212 0x1bc1ea85590b59 0x5fc073898f00e2) (w 0x51442381dd1242 0x2c45a78eeb0096 0x13aa058c0210076 0x1cea0a2c9091bfa))) (q (q (w 0x5fe3ad815f16aa 0x1a3c31e804f0685 0x2e9c3ff86b90546 0x250c04687cd02d2) (w 0xec41b898f1622 0x1cec07380210eb6 0x39c0bf88251c52 0x39c5aa80210162)) (q (w 0x21ec520844a809f 0x20940bfc6110c1a 0x5ac5da87cd0eb6 0xfc4027884701ce) (w 0x2c4412803b106e 0x5fc3e6404f8042 0x7760ba8d9082ff 0x20cc04680f31205)))) (q (q (q (w 0x3b644848dfd0d6a 0xfc401081dd108e 0xec41b80b1104a 0x63c5da41dd809e) (w 0x20cc3d980f30242 0x20941f888471db2 0x1cec0a8803b106e 0x7d63bd80210eb6)) (q (w 0x5fa101c3f102fd 0xfc4010875b1622 0x7d401d8837104a 0x5fe058804f03ba) (w 0xb8a101c2810405 0x1a3c315834103ce 0x1b1c088805683cf 0x4843ff8b9703ce))) (q (q (w 0x3cc3f382030f9a 0x5440fa817f01aa 0x13c3bd81dd0e76 0x1d6c01d8837104a) (w 0x2d3a027c0b10042 0x5fe1ea89a1074e 0x77605687e10096 0x11040c78c0708d1)) (q (w 0x1d40738b4f07ce 0x12c09b81391342 0x2b401081dd108e 0x134209cc04f0242) (w 0x1dec5cb82a301b6 0x4ec0bb816b0ffe 0x14bc3bd41778fce 0xa8c02780ad1012))))) (q (q (q (q (w 0x843ad81390f9a 0x39c5cb8a0c83bb 0x1a1c45f898f01aa 0x13c05687ff03ba) (w 0x4e43e680b105b6 0x1b5479f844083bb 0x38b436b83e90d02 0x1dec484860f10fa)) (q (w 0x5dc42381dd0ede 0xec41b82db0486 0x2b405880210eb6 0x4ec09c87cd009e) (w 0x13e375804e8043 0x13c3f380211dd5 0x3ec4888d768043 0x9645a685ab0a8e))) (q (q (w 0x13e2018af31292 0x20da09cc65b0d11 0x11bc22041778406 0x77641280a50806) (w 0x79e547889316f5 0x3d54407804900a9 0xf471f40558ffe 0x15429c81e70d72)) (q (w 0x6ac2ab85ab07d2 0xf344f1831d05f2 0x1ffc30680ed04b6 0x21ec14086151e2a) (w 0x843cd809b0c22 0x184093805e80ab 0x7d602481278182 0x225412ec75b1eaa)))) (q (q (q (w 0x1f9c13883011c16 0x843cd809b00aa 0x185478a87ff0076 0x183443e82810c22) (w 0x278c2ab85aa80ab 0x1f9c11d80ed079a 0xec41b8e7d14ce 0x3c543ff80210f36)) (q (w 0x21f414086110c2a 0xc043c542db8c1a 0x34b449087e703b6 0xb6c01e89a1169e) (w 0x100c3ad87e9028e 0x21f402a882503ba 0x20dc30a860d0ffe 0xec14080210f36))) (q (q (w 0x37ac13b85aa80ab 0x20940e48a390806 0x23404982950532 0x96409080210f36) (w 0x2aa42d542998eb6 0x96420189950852 0xd7216dc60d0c22 0x4843ff89590602)) (q (w 0x1ae4327886a85bb 0xfa403a8ea704ae 0xb742d78acb0b56 0xacc16d882508ae) (w 0x1844306887b10fa 0x1e6c01d875b028e 0x4843ff82590042 0x4e216ec0550f9a))))))))) (q (q (q (q (q (q (q (q (w 0x37341808b370946 0x1d412b87e704e2 0xec41b85ab14c2 0x1ffc12c80210f36) (w 0x21f405180810242 0x4e616e80550f9a 0x34a44da8cc306e1 0x3d542d5807507fa)) (q (w 0x4e212bc0810042 0x96409082570c1a 0x1f34477829b0146 0x31c209cc2dd00aa) (w 0x4e415d89290842 0x1543e688ef0c1a 0xb7447782c905ba 0x3c6202ac0550f9a))) (q (q (w 0x209209cc7e704e2 0xc0444a809305b6 0xacc02b80210f36 0x9c43f3875b10f6) (w 0x184401d80210f36 0x60c3ff817d0276 0x6c212bc28f00aa 0x197c14382db937e)) (q (w 0x226c096804117fe 0x37ac34381bd1122 0xbe418e8e0b1af2 0x3b44f181cd171a) (w 0x4ec01d88370f62 0x60c3ff875b0546 0x1f343f481810e76 0x1e6c02a817d04ae)))) (q (q (q (w 0x15a0c0c0e50042 0x95c3e681810272 0x5f40c1875b0ffe 0x843cd803b00aa) (w 0xf40bf87e080ab 0x1e6c01d88371132 0x2bc45286290042 0x1e6c13881210ffe)) (q (w 0x6063f3803b0042 0xdd443d84531751 0x186403989811496 0x12b425780271b9a) (w 0x2040be8a610946 0x226474f8e950132 0x1adc36288a310d6 0x215c3d888a50c52))) (q (q (w 0x9c44ef88690be6 0x15441b80210f36 0x1ffc3f383010076 0x60441280e50242) (w 0x4843ff87e70602 0x1a1c439819284af 0xb42a982af0556 0x22540d3875b1122)) (q (w 0x23405181290f16 0x60441283f104ae 0x9c4180805510ae 0x1ffc3f380210f36) (w 0x60601d88370242 0x1d6c308872310f5 0x1ffc41b808d0146 0x95e02a803b0242))))) (q (q (q (q (w 0x2d0414a831d12fd 0xaae12a80ed1c72 0xaaa12bc18104ae 0x60412b8825015e) (w 0x95e0768a9c8303 0x81a0c0c18100ad 0xcbc14a8a99018e 0x46c5ad807301da)) (q (w 0x28c026860d0102 0x51c3ad8a610276 0x6047aa87ff0f36 0x330a103c0210242) (w 0x3d54103885909da 0x51c3ad80a30102 0x1ffc010879b0302 0x1bcc61f41818242))) (q (q (w 0x1acc52087e7040f 0x26d462e887b01da 0x843cd844708fa 0x183404081810f9a) (w 0xec41b805507e2 0x73c02c84f28557 0xc746f5801501a6 0x134515405982fa)) (q (w 0x1640be80811c66 0x13604080ed039a 0xc04121846313cd 0xec02687e704e2) (w 0x6043e680210f36 0x5f4308887b10fa 0x18543ff80550c1a 0x11bc1558824809b)))) (q (q (q (w 0x153c542404d809a 0x4bc74a8041007e 0x1ec43f382711b92 0x177202cc09b106e) (w 0x47452083151e2a 0x1c0c02c80ed0c1a 0x1ac432789990de6 0xfc462e86b90d66)) (q (w 0x209443d83af09ae 0x111c237847d0a1e 0x843cd803b106e 0x20402a81810f9a) (w 0x166026873b02fa 0x28aa0e6c4d709e5 0x275417c8c6d0072 0x1ffc78a8f551482))) (q (q (w 0x84308861510f6 0x183443e818100aa 0x1640e68c170946 0x5f4076804d0102) (w 0x3d54628887c8073 0x184430687ff1e2a 0x26c01c87e70c2a 0x1f3402a80210f36)) (q (w 0x2f4a01cc04d0302 0x387c4c880190732 0xe441280a5039b 0xe60be804d00b2) (w 0x36245f18b65169d 0x2eb417c8baa809b 0x209202cc44710aa 0xec0bb42038406)))))) (q (q (q (q (q (w 0x1d6c0c087cd00aa 0x16402641778072 0x51c43e813901da 0x1ffc78a860d10f6) (w 0x5dc41286150c22 0x1f3401d80210f36 0xe43ad80550302 0x4e4076804c80b3)) (q (w 0xec30684f110fa 0xe40c187ff0eb6 0x1e6c02c81810f9a 0x90c418404d8042) (w 0x80a02cc7e704e2 0x1f3401c875b009a 0xec41b80550302 0x13652080648073))) (q (q (w 0x21ec79e8a4113ad 0x185430887ff1e2a 0x20dc306887d0966 0xa0401d80390ef6) (w 0x140424b40558042 0xe9c445845880cb 0x36c43f080650a8e 0x4843ff8f3d0f36)) (q (w 0x20dc43e84b30042 0x1f34057877b0076 0x255a032c03900aa 0x19441283f1009a) (w 0x1e6c3bd883710fa 0x1f3409087ff0076 0x136010803900aa 0x132032c95f169d)))) (q (q (q (w 0x2124324404d8c1a 0x60604d889482ef 0x382c44a82990f99 0x1e6c6d880b30566) (w 0x8402681fd0076 0x18346d7861110f6 0x60e30a87ff0072 0x602101c0a312e5)) (q (w 0x6063ff87cd1e2a 0x604477829b019d 0x36bc0c1875b03ba 0x184430687ff03fa) (w 0xe46d8804d0c2a 0xe6010879b0076 0x33e05182591495 0xe4423825900f9))) (q (q (w 0x24c52b407d8146 0x1d6c42388251db2 0x102407d84848307 0x9c04786af07e6) (w 0x193c4a7812b091e 0x295c54186d90d9e 0x2bc4ca8447028a 0x24240c1842d0806)) (q (w 0xec41b87b10ef6 0x1e6c09087ff029e 0x1d6c01c88470042 0x25cc1f3408f80fa) (w 0x211c12c80af01f6 0xe243eb40fb8072 0xacc51f869b0bbe 0x192c456885710f6))))) (q (q (q (q (w 0x22443678e6309d6 0x182c0a788251d5a 0x21f412b87e7180a 0x224434386cf1cc6) (w 0x3ec4128ed91d5a 0x53c03e875b011e 0xec41b81210ffe 0xe442380210f36)) (q (w 0x20dc254816280fb 0x15c40cd85bc811f 0x1a642a486e90dfa 0x21f453e83b11706) (w 0x13ac22684490c16 0x266438a86cf011e 0x215c55086491122 0x17544128847106e))) (q (q (w 0x53c46f408f81ca 0xe4423803b011e 0x843cd807d0f9a 0x1c40378a4c81f7) (w 0x541948aa701a6 0x6840bd8081030a 0x1b3c73189768307 0x1cec0a68aa11122)) (q (w 0x3345c78a348337 0x17346bf806d154e 0x37ac129827f0b96 0x2040cd818306de) (w 0x39c4387877b02f6 0x20dc01c884701f6 0x209403e87cd0076 0xef20cdc0210f36)))) (q (q (q (w 0xc943df835700da 0x2040cd819f1c02 0x39c4387877b02f6 0x20dc01c884701f6) (w 0x209403e87cd0076 0x1f5a0cdc0210f36 0x17742758e6304c6 0x22441c288ad0d9e)) (q (w 0x2a8454b8a950c96 0x109426d85d283bb 0x18c2d5801704af 0x48c08c807300ea) (w 0x53439d82350066 0xb2c03d836f03ba 0x5ec0cd829b059e 0x1dec040887b10ae))) (q (q (w 0x211c07d8e710e1e 0x1f3401d88370072 0x843cd882500fa 0x3c540a781dc8337) (w 0x21ec3e688570ffe 0x52415481dc8533 0x39c414c819b0eb6 0x215c41280fb10f6)) (q (w 0x843cd803b106e 0x1f43e68039108e 0x98c1c687d681f7 0x17742ef84eb1cc6) (w 0x192c44888ad0d9e 0x1f9a0cdc1291062 0x8ec12d826b05c2 0x16bc1c685ab0fae))))))) (q (q (q (q (q (q (w 0x19f445685dd0bbe 0x100c42b86490c96 0x211c254887b01f6 0xaae01d88370072) (w 0xaac095803d02fd 0x100c046844109aa 0x21ec0cd80910eb6 0xec41b8039108e)) (q (w 0x1f34010879b10ae 0xe8a155c0fb00fa 0x13542d286a7075e 0x110453d875b0c46) (w 0x2340488097004e 0x253c094812b091e 0x13ac36c86cf0c9e 0x843cd88370f62))) (q (q (w 0x39401d8039108e 0xaac27c887c804f 0xec41b80270952 0x100c3e68039108e) (w 0x229a013c07d01f6 0xd45178b5b0e0e 0x110426a814d0e76 0x1d6c07d8403014a)) (q (w 0x1e6c0a1877b0292 0x4ec01c88470042 0x1ec0c142ab804e 0x1dec155832506de) (w 0x50c3ff875b0e76 0x9c0a78149029a 0xe442380210f36 0x111c44b88a0804f)))) (q (q (q (w 0x3ec2018039004e 0x26641d8848e804f 0x4a46a886490d5a 0x52422d845f0952) (w 0x2942e1875b10fa 0x111c220808d00de 0x843cd883710ae 0x100c2168039108e)) (q (w 0x1ee013803b01f6 0x52404889470251 0x1d6c23a88968307 0x100c013807b0306) (w 0x20dc03e87cd01f6 0x211c010879b0076 0x39435240278072 0x3ee072862080f7))) (q (q (w 0x1a420c1c0e50c45 0x3941b142ab81ca 0xb760728698855f 0x1a72197c0e51301) (w 0x39430c434981ca 0xd8e072861c86bb 0xd821b4c0e51569 0x39458a436181ca)) (q (w 0xe260728ac886eb 0x36621cdc0e515c5 0x39400e439d81ca 0xe8e072874e803b) (w 0xa156c0e50559 0x394335400381ca 0xef60728dd2875b 0x3b221e9c0e50829))))) (q (q (q (q (w 0x39402143dd81ca 0x7ce07281f28087 0x23ea1f0c0e51e85 0x39408743e581ca) (w 0x102607284e0821f 0x1d6a072c0e51451 0x269c23a83d71e42 0x1f343758b6506fe)) (q (w 0x3ca220ac1b705aa 0x37c408800d06ba 0x2a845bd877b086a 0x1ec442b870f0136) (w 0x1b64327868f0952 0x1b4438a86cf0d62 0x1e6a212c8251cc6 0x1ffc21284298042))) (q (q (w 0x10540db87cd0c26 0x58c73186d90c9e 0x2e3406a802682c7 0x36c20b1c163169e) (w 0xec01381b7957a 0x843cd825b00da 0x109607c8794882b 0x96c01380d5036d)) (q (w 0x6de2148415084a 0x16ac33a823b0509 0x1e6a20ac5af0db2 0x395c6f1814f01d2) (w 0x29ea074c8470ffe 0x2ce46d844258806 0x1bac3cd8617004e 0x20dc406844702c6)))) (q (q (q (w 0xe407488470076 0x2e3427e40e9836e 0x58e074806d170a 0x185a218c5e51595) (w 0x1d6c01c8e33062e 0x10c4052879b0f9a 0xa3c0b18b650dd6 0x3a6074803b036e)) (q (w 0x399a0b1c1210421 0x84613381b7824a 0xd7a054c1250151 0x6dc711426781e6) (w 0x4f609e87a8836f 0x164a18bc6eb00b9 0x3a3411c442d885a 0x259c55044318242))) (q (q (w 0x26c5ee44558136 0x15ec2ba4459934e 0x118e307887688b7 0x392232c3ff0935) (w 0xd7419744698552 0x2164279447193ca 0x12160638bba88fb 0xa12249c9bd06e1)) (q (w 0x125e15285dd0b2e 0x70e0e181eb16f9 0xb8224cc08d1275 0xd02014c2df0052) (w 0x24402c449d8b82 0x2a542f640598546 0x130e13887e70486 0x1f9a268c0250325)))))) (q (q (q (q (q (w 0xce41408f150346 0x11041fb83708347 0x23423a8bef180e 0x18a45508129001e) (w 0x1f9c0d18a0d0d02 0x3c5402c875b04e2 0x21a44df83390502 0x14044b68b4e8347)) (q (w 0x2a5400780590eb6 0x1663f3824304e2 0x87c39d89a10345 0xcfc550800f007a) (w 0x18a409588bf0d0e 0x1f9c24e8a0d0d02 0xfc1d141a384e2 0x68c30f82290747))) (q (q (w 0x4a419f82a1053a 0x22fc31486870256 0x215c506849d0d02 0x68e13887e70f62) (w 0x21f419c828106cd 0x8a63f381a30602 0xd9e18381f10bf5 0x1b542198d3909d5)) (q (w 0xfde343868d0d62 0x8c05c80050005 0x1425383d28007 0x2e405b84eb071e) (w 0x8c339863b0daa 0x5245e182851062 0x37c07243d38122 0x4a449784eb000a)))) (q (q (q (w 0x18ec31486d50172 0x2a0a002c0910292 0x91c06f84a70b2e 0x18cc334835d055e) (w 0x1c20b807f0c62 0x52405c80b70726 0x11c41d6407f84c6 0x37c00584a7071a)) (q (w 0x1b64094892f09d6 0x1fc31c863d1122 0x1a0c2ef828704c6 0xf4c002870b0ce6) (w 0x1fe23081490122 0x1772072c4fb1441 0x310c44d870309d2 0x9b407285b1048f))) (q (q (w 0x1d2419183570536 0x27ec10881ad0376 0x1443a9891f0432 0x183c3b081a10242) (w 0x98e3af885b0276 0x98c02580491ac1 0x454073811c84c7 0xcc45bc88ad0946)) (q (w 0xe3623085b10d06 0x1e843a0801b16a9 0x127c3cf401b8f02 0x6c198838d0e7e) (w 0x4840d081bb01ca 0x9d4165829b0c1e 0x3baa00dc34704da 0x8cc18641bb8276))))) (q (q (q (q (w 0x269c00d879a84eb 0x6ac64183570c26 0x8cc02481b519f6 0x6c4628ed48037) (w 0x844090805104ea 0x4ec0dd824d1ac2 0x57c0aa80b309ca 0x5343cd401b8292)) (q (w 0xcb42e741498e76 0x1bc018827f00da 0x22416587bf00e2 0x57e6b0813b0646) (w 0x462123ca33048d 0x91c5c4887f0416 0x85414d81ad0102 0x3acc0f083570e52))) (q (q (w 0x48402883250456 0x1cdc307857b0e72 0x534309873d0afa 0x6ec09d8d610292) (w 0xb3c6f8411989ca 0x57c6f8420b8596 0x28ec1cf8dbe82bf 0x36b2123cb0d09f6)) (q (w 0x16742fc84f516ae 0x19fc45f86f50e26 0x91c519824305be 0x76c39482f90102) (w 0x6d45f48d4306ae 0x82c0af81a1045e 0x183c39e87410232 0x53439c87370c26)))) (q (q (q (w 0x358409080510276 0x5242bd857d09ca 0x2d5c76e41198376 0x1c4c2ce85f909ea) (w 0xf2c33f88bf0dea 0xd5c46c82f90486 0x269c1178be9059e 0x1e84309802b13d2)) (q (w 0x7e4243415f8c1e 0x7e6641871906ae 0x111c2278b650f19 0x78442e8cc916f2) (w 0x57c0fc82cb18e6 0x184c307879f0f42 0x4644d3802b0f2e 0x6ec6b081490afa))) (q (q (w 0x48402884e50276 0x4640dd8c1c8233 0x313409d86588233 0x46400d885b02ae) (w 0x6a43cd414989ca 0x1f540a7878682bf 0x1e840a788048353 0xb4c23f80d283f3)) (q (w 0x91e11d865a8417 0x94c0398b630355 0xb8c4a98e9e84eb 0xb4e046828884ff) (w 0xcc409e8b790f41 0xec07a80ef0bfe 0x4f606a82a90756 0x27a2186c0ef0661)))))))) (q (q (q (q (q (w 0x12c2258d611166 0x27dc1f4803d0092 0x2cc30a813d1422 0x4f630780950baa) (w 0x1c0c4f68afb0bbd 0x10d435c86b10cea 0x4f42808c2506e6 0x309209ec2a9012a)) (q (w 0x140409e800f06fe 0xcb404689e0865b 0x1f32196c13d001e 0x244418438d9d36) (w 0x2a7c61843938552 0x248c4fc82e4875b 0xe4e12183928797 0xf4e5068931151d))) (q (q (w 0x1a044918d5305c9 0x220462144178ce6 0x3843ea444b83b6 0x8ac62644618fe6) (w 0x22c1b84471845a 0x11fe6ed87868117 0x121e20080ef1421 0x127e12985c70b55)) (q (w 0x135e09089cb1c01 0x8642be81b50ead 0x138611b80490eb6 0x4ec2708a651a95) (w 0x37a46b0861309ae 0x16aa270c01b09ca 0xf5a274c27704da 0x9b413185a91b7a)))) (q (q (q (w 0x8640e482d704ee 0x6c09082330092 0x138430984e51ac2 0x90c25489e684db) (w 0xca43a4876101c2 0xb1213bc2f9062a 0x7240eb801b1892 0x37a430984d71a96)) (q (w 0xd5c00d84e51ac2 0x135c09d8d4b046e 0x1d7c13682771ac2 0x1d446f487450c26) (w 0x14400d84e50b32 0x98c3ac41d78242 0x184c6b082330af6 0x1d6c00d84e503ae))) (q (q (w 0x16fc6ab41d78036 0x6c0eb8ca709ca 0xb643a941d78276 0x1ccc0568eee846f) (w 0x8dc5db877302a2 0x341419840ad83ae 0x2b630a80ac846f 0x288c5d08559042d)) (q (w 0x210c024853714d6 0x286411988470afa 0x4ec30a8d610422 0x12d2056c0ad03ae) (w 0xb3c78e41d78876 0x18a131c0ad002a 0x6ac0198ca5090a 0xd5c16580a50102))))) (q (q (q (w 0xdbc131813b015a 0x358a031c23304c6 0x98e7138c730286 0x2114136c0491b29) (w 0x50c13bc8470af6 0x2b4031818504c6 0x18c19842c58c2a 0x9b44d342c5858a)) (q (w 0x2b40c28263058a 0x31ea162c61500c6 0x1e6216bc79f13d2 0xb5c2bd84f50aba) (w 0xac12186130f36 0x824645847f0972 0x144193831303f6 0x1e4416282f90242))) (q (w 0x7ee03187630c2a 0x18c69e860f0669 0x210a0fdc1fb058a 0x15ec422857d1a86) (w 0xcd41988143108e 0xb140fd82630c1e 0x131c61500c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,3122226844069063249712495222002964139801231375),(2,71281879755114352782148243267682295833),(7,1753174),(8,103375185313602399407587400),(13,6509830169),(14,309515236545769524621889232925),(15,69288159443515199456957103638206169105),(16,1302640),(19,7651328026),(20,1414163272303001611),(21,10604134430),(24,9150643533480057020530),(28,1843312),(29,1794160),(33,153131184430333958),(38,15100436592),(39,118209782210674),(40,12214255649),(41,8523418181985845526698),(42,123702776561719),(43,15100510320),(44,38884340902550840710427597141962915871),(46,8523359635189951357043),(49,968380033294016545),(50,1117021365616713943),(53,29318849468124207614500886),(61,14942407690241203429452),(62,100612965269530),(63,164713282907300581937537245383196120678425),(65,1135012671697158205),(66,1292611164287197206),(67,284745856257174233466464870422),(69,918844285683703957),(71,41376765168363263384443223655139500058),(79,1445724207648178236),(84,100615783194655),(86,118210453241889),(88,10671243376),(90,127008828088462),(93,75264635128894884081279129),(94,123707273224246),(95,8523368639639487447063),(96,123706937647249),(97,1013409982253522998),(98,47758325767883440792018972),(103,136901479833714),(104,7969808679346279465096),(114,76171477279255116385763442),(116,118210050277488),(117,120409409445952),(123,105565264421008),(125,222653386407942),(127,1116978477548183583),(130,547231159702156347152316678292),(132,15503646784),(133,71032471968122000046817311),(135,64470093344386203849759068954793607185),(136,104576695600647841765367834),(138,1039917390181825225978125156382),(140,106112536551457),(143,76470461755878696518033545),(144,1581239),(147,8301755495431609131150),(152,9298217486069330231371),(154,129208120254578),(156,539798076791228337436114542617),(158,4685778894515878290926257752694809),(159,864778000343892001),(162,106393515609148617009143896),(164,9664471073),(169,309519769833269774274917711901),(171,1008911880117420065),(174,864778000075456545),(175,864777997390716961),(176,1008911880117485601),(177,1499200),(182,136354610241650),(187,86745039725303814443991066),(191,14430085262),(192,5030513005690957106148773049131034),(193,224852409663494),(194,869298093518168209),(196,136355146301553),(197,15436316700),(201,32040223802813787805122570),(202,203417369329699),(203,117655865139289),(204,15705047104),(205,1349350269887736214376938461898709597021224982),(206,14905419600110310195234),(209,4422025842051427991242827786092575),(211,27506087995559712257204246),(212,7084387480703087362081),(213,12081004712),(216,1324114368224616454),(219,4543799551110257259754182165364767),(221,1302561),(224,2497980224019154689181930386972563338032504854),(225,34458075464566542386470955),(227,284758249185828964745806757919),(230,557138307605500927637458174096),(235,71032915266511447329529970),(238,1349350269887736214376939605601358411091664922),(241,129205167038621),(243,299607786041985620508739362830),(244,127005874397235),(247,128655746277440),(248,1414190210337841178),(249,386577386038335460941741772061737450971162),(250,1013397887625928849),(251,1116998272919207993),(252,9298023791147810037793),(253,64986884058233574103719966),(254,105563720744993),(255,10588994101595125514272),(257,127005875388569),(258,1040449723704852630),(259,126034796857414182844719159),(261,75263159303789047847223432),(262,299610809352780439751368302624),(264,1008893188419813409),(276,4422025842051427991241178518650911),(283,47152719195987748139262007),(287,1135036313882026129),(288,136904835915959),(290,34458075451054643992690728),(291,1032479775902142136430881038362),(292,136351992594552),(294,1008911880251703329),(296,846779545558401138),(297,12148170866),(299,9150688563978101489821),(300,12282388594),(301,12550824050),(302,557131052021432384552352096280),(305,64986884058241271558447137),(307,129205166923918),(310,15772000401),(311,36574175444400187866800160),(312,981886980864598043),(313,128652525051920),(314,465519560400557409046023512178),(315,123156913332320),(318,15772377103),(319,284754017687187867269845041178),(321,15532703502249109282872),(325,10588976087196683132960),(326,15436529718),(327,12550856818),(329,15704752156),(332,337592013149150625783680413238704514261018),(341,1787984033285242952),(342,14351832620417824284678),(343,1805998431794724936),(348,15436824666),(351,15704719384),(352,1008911879848984609),(353,16644915320),(361,1396198901304148006),(362,129208119943282),(363,41875712296033391199970725645223608350),(364,123709487775768),(365,1324186935992049670),(366,1824012830304206920),(375,136355213959288),(389,1751956332824813574),(390,14698111004),(395,1040434329803808883),(406,4746655841748450337002842134863897),(407,1747451636638908488),(408,1277980),(409,1008889887535603799),(414,68462949890891963628448042178331508792),(418,12215115830),(420,1837523629186318408),(422,9298276029016866521177),(423,37783174906860529969782809),(425,128657893761120),(426,16644882552),(428,68613440120125278458691698),(429,1058472921126346967),(430,213857293385734),(431,129205166882958),(432,19109802627395240610011181250072821792),(433,216056316641286),(435,114859537981668596111482906),(436,36272091640008665385730100),(438,8043492068447883051041),(440,14228750536),(442,15089702383366206349318),(443,1468229558448218118),(446,1058472920454709362),(448,4543799557759496850596632258363447),(452,7626493056676983223126425174900808),(454,837769593967476787),(457,299616248301339463385859964953),(458,14832836750),(459,1049459124130234482),(461,33853944816845430664527916),(462,15053106169082507141192),(463,16644907145),(465,117570065252510226595323919),(470,127005875413142),(474,4021867630863151349766),(475,34760011924706101771321366),(478,14942272559708702466054),(482,1950076232918024206),(483,1135036313881780394),(484,15906595021),(485,6369444181292312450041462837887002),(486,12550840477),(487,1117019716349010086),(489,299616248522722925113529073690),(492,1121525515335049330),(494,15052993577442018517068),(495,9187464955233519714418),(496,47688082829932397421023843468236267546),(498,963203790936997240536834424849),(499,136354878382177),(505,1522279351986061395),(506,1058465223873708185),(507,794823699591872109683300106262),(508,120410819158130),(510,14295916658),(511,120410953375858),(513,14430134386),(514,14698569842),(515,981904030141407347),(516,14315123814493904920648),(517,247616118444883924500302872582),(518,8265123215508592926751),(520,931043344219167655751412285492),(521,869298094524858513),(522,106695451740485815003176982),(523,1059729870828753391250112397338),(524,118761685852311),(525,8265006121922577219617),(526,124259109585010),(527,8043645194137707954209),(528,1135043461982658740),(529,14564114486),(530,127008022642802),(532,917534),(533,73752592536779443454320793),(534,71284395073505132211378290059744043040),(536,100617193619600),(540,120960977428594),(542,76171477175660780352585842),(543,968389382297428121),(549,423410252229882007121058643994),(554,26297162157928485549760538),(556,1053942378966736919),(557,8634085150470546792537),(558,102815746965618),(560,8043645209524696244251),(561,128655813476458),(562,990912328974418034),(564,3122269041077113403329975746897138413620772870),(566,1013431426891849943),(568,1008903634921177121),(571,1035919732711039073),(573,126035128903319903525101618),(574,1013428676837245085),(576,134705946517685),(577,37783396492999085485940824),(579,129207314866333),(585,118211191832729),(586,986406528108871734),(587,7626953570371634206016490975977494),(588,45639348037424201655902222),(590,284745856294081232413839851546),(591,136903292002418),(606,128655344058510),(609,38385880404139657618263201866030776351),(611,139103053766856),(613,1139539913039601778),(614,309521584070576447957808676896),(616,32040223802813787805122575),(617,8265123215508995792923),(618,119311441690777),(620,76170997470230225832083610),(621,139103053611165),(622,42920261207088902091038742),(623,1135030266232520905),(625,14161272986),(628,115461137539186),(631,284753715308100463677694885914),(635,194620672491619),(637,129208120270962),(638,15705358563),(639,15436898419),(640,15705333875),(642,206716307021912),(645,1013428127752880278),(646,123709622509772),(648,76171477279255118197964914),(655,6899793938074766155806),(663,10671595670),(665,1693480467914219641),(666,121510733349021),(667,7563885732483159957646),(668,130869429999517199419834399),(670,139103993176234),(671,13282160193960348811304),(672,1117015867252736089),(674,76473302905780356982857842),(678,940939013525403961419945697309),(687,129207784546477),(691,579393721486876025016562384936),(693,702645114417717281),(695,14020088496555383291949),(698,8634085150470546735193),(699,1058458625931321514),(700,138554371571884),(704,217710819360870),(711,13023964301730452537376),(712,124259512541298),(714,1017933926738837618),(721,139104663519338),(722,1884267),(723,9003060573691461648498),(724,134155586650226),(725,134154512908402),(726,124258908258418),(729,10671538203),(732,134151090159730),(738,136905641074802),(739,136905640812658),(740,1139528917520367730),(744,1135041810500395123),(748,58035080966592741019230241),(752,123617129618052973334986786),(753,15772377247),(758,15503310934),(759,75264229494205337833234615),(766,1058466323384975474),(781,13651153631026661179442),(783,14315123789751604543522),(786,15089887040847405711394),(787,3449143),(788,3514655),(789,3547451),(790,37782916774058281973399612),(791,9150269686871960772624),(794,139098825392161),(795,136354542354552),(797,3514649),(798,3547417),(799,3288653839),(801,3514653),(802,3547421),(806,9150593972441799458873),(807,3547423),(808,14499591230488700059682),(809,14647165183078376472610),(811,3187043),(812,87971601817753),(813,1032495794575179479632694444058),(816,1058472920589459609),(817,19647221500728248306376718),(818,12618117929805699014681),(819,1751958534264283146),(822,2892087),(824,1139531116342476954),(826,3547447),(827,2434136759790973803798492227059736),(829,15436611648),(830,3416379),(839,3547457),(841,138554237534395),(842,130872344585080843985477654),(843,124807925784691),(845,3579060201952221806617),(847,9298276030114432458866),(849,284755831075917288663650066470),(852,1135036313881641130),(856,3383639),(858,284755528881373903497283764246),(859,3514711),(861,129206173704365),(862,8633940996796946661425),(864,27808651527885493341773846),(865,859166961513258265664530341919),(866,3514715),(869,26599578080260235488075790),(870,1058472921260286097),(874,3514721),(875,11585118278274758623261),(878,8523382168583801094294),(881,136355146301543),(883,1032479775902164654429017956383),(885,14429937823),(886,27808651527870649867649038),(887,9150296712870456139806),(888,2535600816705977789725482202652727),(889,3416435),(890,3449203),(893,1117019716348854414),(898,10671595673),(899,121510599155912),(900,287236849089221411937397956634),(903,29319808829440772280672285),(904,15503909023),(906,3416445),(911,3383667),(912,94905288935630121780789279),(914,11474266657253639839758),(918,1058472368484516013),(919,50478224155869445255217178),(922,6899906535768945041562),(926,9150593953747551846433),(929,1932094823784398922),(931,9150566931048664883227),(934,10552596076480952533023),(942,106115557187752),(950,18136064199188913963876374),(958,871575679870109442291643645984),(965,27505276271257128777539606),(974,136354609979506),(990,614088986258227089368488353884),(991,55616786528941771532173456),(995,986399382491603098),(999,117655462436947),(1004,36574286156377732552253472),(1009,128658297012282),(1012,1013393482733314071),(1015,127008291610807),(1020,9150449851753615007760),(1021,8486367044206531452959),(1027,8670983145520625279090),(1029,113647624244424871515144248),(1033,16644530296),(1034,623991301299312499258460430386),(1035,86446866914381592246091807),(1036,8043744286519219970071),(1037,116010759012502),(1038,1666451723256750181),(1039,1013430327245988043),(1040,1008911880251736097),(1043,106393220434204796455190560),(1044,1121501870935998497),(1045,9298167937122211668057),(1048,16926990841650492131721238),(1049,460560846853634004508767567904),(1052,74961997971732838896312468),(1056,69823546729544850863652978),(1060,126035128862779262621941786),(1064,123709890977992),(1068,123709890822301),(1074,1013428127752511641),(1084,52174531574135881825911143057186021425),(1090,1121520563573293170),(1091,126453434597392),(1092,126453434687504),(1094,114855701297610190408613948),(1095,37782916774043986778521632),(1096,3383583),(1097,2629919),(1098,19647258430245742634549270),(1100,10551947470165694996494),(1101,3383607),(1102,9150621011629736509529),(1103,11437373169657520209951),(1104,1117015863091658841),(1105,10551947470165694996502),(1106,1059731987518848873676346228762),(1107,1654929),(1108,19647110820264355939172366),(1110,3449209),(1111,4464621020978478514208),(1112,8264979067335235330075),(1113,26599578134303431016497166),(1114,1058473471284658290),(1115,126458870505568),(1116,3088737),(1117,8486484160886587252763),(1118,1017932277471658098),(1119,3383611),(1120,2892063),(1121,126453501796449),(1123,4464580488031405129753),(1124,126453501706337),(1125,7121168378863849054238),(1126,86871083065374),(1128,12765583798204147130397),(1129,1654855),(1131,74054860457265503704383520),(1133,15436873824),(1134,103916399558813),(1136,1013397337870090382),(1137,15503909066),(1138,9298217485518836818062),(1139,309519467786282299260091490318),(1140,990912328974811250),(1141,986406529451376754),(1142,136354945843383),(1144,1445724207446720572),(1145,128652457885712),(1146,1053920935470252129),(1147,127558852821161),(1148,129205166981262),(1150,1017933926604423282),(1151,1441214007528063008),(1152,2332717292293651395036583345496090),(1154,1117015862554853489),(1155,542278793642921171429886263318),(1157,15436562490),(1158,8264983605017978347550),(1159,123705729663121),(1160,1139526166391963754),(1161,12618482751613226860566),(1162,106690950599791403847639062),(1163,86441553801713007995387935),(1164,708131022280062442320593084447),(1165,864776897878794299),(1168,126456052400270),(1169,11437526296992653131814),(1170,136354877866097),(1171,11806479192865622130736),(1173,3732416480631746550397719739105311),(1174,213862125977699),(1175,10551974489564368805902),(1177,309514328670813196232205615135),(1178,725165861937872960),(1179,98967926169768),(1181,19647258394216945615552526),(1182,309521584070535900715809177632),(1183,1139513522008596634),(1184,968361891486441614),(1185,10738720922),(1189,309520072249192106574746091552),(1190,37783211921949166198456352),(1191,3383643),(1192,29319845736440270149992480),(1193,2842939),(1194,2580767),(1197,2629943),(1198,19647073926779507122053142),(1201,16926990787607296603275286),(1202,3449175),(1204,26599578080260235488083990),(1205,103668599058188042988945439),(1206,127008761372825),(1207,16624574865262352122691598),(1208,4125806661722910743014263376384913609589063714),(1209,127005875388566),(1210,9150593984536427307062),(1213,123707272953910),(1214,11812552863),(1217,127008291586190),(1221,2880342351894699334834249099640858),(1222,129758144315579),(1223,10671571094),(1225,1058472920589369458),(1227,120410080764018),(1228,3416411),(1230,103367400765086945107173401),(1232,15503909006),(1233,1622175),(1234,842260001467932702),(1235,15704768542),(1237,127005875323022),(1238,8486367051903113371681),(1239,1134992872366907451),(1240,8486340029205837258813),(1241,136904970092731),(1243,19647110820264355939139598),(1244,8265123215508995563547),(1245,120960977182834),(1246,14430150809),(1248,8486340030308973068315),(1250,1121520564580032626),(1251,1135030266030686301),(1252,129206173802669),(1254,3039553),(1255,136904701427881),(1256,7933018773990558343304),(1257,981863891188064346),(1258,37783211921949166198521888),(1259,37783211921949165929889821),(1260,2332704912893443004169322554933270),(1261,3039543),(1262,102816753819802),(1263,571983612040409045366091284506),(1264,127008291610774),(1265,103366643630194),(1267,309521584070553912365539541018),(1268,9298275992726473170974),(1269,963870386419859479),(1270,11437526309087280939033),(1271,1116976274834137143),(1274,96721149830542548432846878),(1275,15772377230),(1277,129205167063182),(1278,15033262176),(1279,123155906691102),(1280,7084369466306188484638),(1281,1117021915707793522),(1282,10552217703737335218207),(1284,12684992654),(1285,11409891470),(1286,11585073225236054728730),(1288,129207314825370),(1289,1693481561116835896),(1290,1396207697464320022),(1291,134153036587122),(1292,15705309280),(1293,47521929330456864863798118352574136337),(1294,118761685852310),(1295,123709488177302),(1298,846816880043695580120248672326),(1302,1654943),(1304,138553901154417),(1307,1058472920857927837),(1308,1116998273120706712),(1309,9298276030114096889970),(1310,8486488680432690905202),(1312,1134973634403524720),(1315,123617277192009961460531234),(1316,842273747041992818),(1320,1139534962686836850),(1321,15772377286),(1322,1292586425544015904),(1323,3579078226246335963158),(1325,1117019716348854431),(1326,12987052816778924843040),(1328,12282405017),(1329,27808651491856696322809878),(1331,16926990841650492131688462),(1333,136904701567180),(1335,9150580471538992431218),(1337,134702725243050),(1339,94909347827387610566189106),(1340,4612172457219889520669),(1341,127008023134358),(1342,12765709902292852490266),(1343,134152768118898),(1344,1013413832088191132),(1345,29319845736440270149648410),(1346,3911052058432072925190),(1347,1139539913509396685),(1350,9150449853955188408377),(1351,11806461178467179749408),(1354,26296202859679909463449626),(1355,26599578080272879938953242),(1360,10551929453568162258970),(1362,9150593972440189042721),(1365,124259512279154),(1369,12349530281),(1371,869297544567799922),(1373,129208120205426),(1374,869297544366366874),(1376,37783211921946417352228890),(1378,945838393240854617),(1379,127000640020519),(1381,16375799922),(1382,37783396492986989851140125),(1384,37781108803955435071840278),(1385,16913318012),(1386,309521584070549411513952895005),(1387,1058472916696645746),(1395,13651113095330674655303),(1397,103366643654770),(1399,10552235715936553009183),(1400,118207567044691),(1401,118761685508210),(1402,3039579),(1403,1121511768352768114),(1404,1053968771273375903),(1407,1878069771875745884),(1408,118761685827735),(1410,111838699131638170830815282),(1412,1121499123700424818),(1414,1058473471284396146),(1415,1032495794575179479080858001434),(1417,127008022913138),(1419,1819510327235371014),(1420,127008761258150),(1421,1121520566325100658),(1424,7748434238013682426006),(1425,15772385499),(1426,12349530271),(1427,96718677800186443045756969),(1428,127006143864982),(1429,100616522113121),(1431,1445719259778662482),(1433,136904701657289),(1434,14765744330),(1435,11806479192865622130720),(1436,139100771557490),(1437,11806479192865622065184),(1438,1765467131706925062),(1439,12617998506),(1441,675606471069343827),(1442,15705358442),(1445,777502511240898437642916806682),(1447,1917158),(1449,11585253399457786454071),(1451,138554237534427),(1453,990895282853224588),(1454,127008291610829),(1456,32040223946946570214768650),(1458,15503917271),(1460,12654984380961251581974),(1461,15503802569),(1462,129208120205527),(1463,14020088512500852293692),(1464,15975443353523980795952),(1466,123616834470152191827386402),(1467,8043645193034236928064),(1468,4612231017211802386520),(1469,10551929453568162258958),(1471,4612122915974116933661),(1475,869297544567668850),(1476,129208119681138),(1478,129205166882930),(1479,1117015867454570701),(1480,76171477324280667164786838),(1481,968391028141899890),(1482,100616455315570),(1483,864793393506418749),(1484,9150404801458388541468),(1486,15772377181),(1487,120960977641626),(1488,136354945843415),(1489,15503909019),(1490,35063091916325800731099158),(1491,12618090910408166268950),(1492,12618090910408166268998),(1493,8117414171977224265882),(1495,8486520203983835267240),(1496,309521584070553915114050027549),(1497,1121530463204606041),(1499,118208171581473),(1503,76169411027718040785748122),(1504,29319808829438023770046493),(1507,9150593986729276547159),(1510,15705260122),(1511,1008906379672862737),(1512,284752808613717738307371589654),(1514,819734304602726454),(1515,15200680102428179562528),(1516,106115086680118),(1517,123157517303862),(1518,15704965174),(1520,1116992773347090489),(1521,129205167079578),(1522,8633787881006215995425),(1523,517286689366230118061172669833153459150879),(1524,127005405561001),(1525,14020088505352482938909),(1526,12214255646),(1528,129205234262170),(1529,11806479223652350337056),(1530,14020088496554242416693),(1534,11812552849),(1537,29319808829428677921341469),(1539,15772262545),(1540,102816485294234),(1543,9150598470542459920441),(1545,127004935708817),(1550,711654512695975969),(1553,5030619471559233034823523358998559),(1554,571996609764109550677863374870),(1557,9298023808193931911324),(1560,127005942538390),(1561,11806208973588706598929),(1562,7969822188495894134929),(1564,127008761372838),(1566,129207784661162),(1567,111829918476942290041921591),(1568,129204025663563),(1569,11437499272096421175334),(1571,119311441748110),(1572,127558852731046),(1573,537320986753730234229943689230),(1574,1008911880251637793),(1576,309519768837001462063827255318),(1578,15503909009),(1579,12349530278),(1582,12617969311018801094687),(1585,12987070831177165439005),(1586,26296202859679909463449614),(1590,12617998509),(1591,6936818032816577257612),(1594,123158188392512),(1598,102815008759950),(1604,102816753819818),(1605,9298167906338033598497),(1606,12416532649),(1607,139100771688618),(1610,139103993348269),(1611,102815948292238),(1614,1135026963334570077),(1615,123157785739322),(1616,1013397337601654926),(1617,837748703112208442),(1618,56825306493165181198278796),(1620,106115355115578),(1621,128652524994657),(1625,103366643630231),(1627,129205167120538),(1630,129207784521915),(1632,106115086909494),(1633,65289410557456870878118033),(1635,136355079987368),(1636,9298140884736309698590),(1637,5239285192883954139162),(1639,1058472916629209118),(1640,136904701657257),(1641,34760233285634986286137366),(1644,1053967119455453351),(1645,9298167934925336166493),(1647,7084391984306607366177),(1652,15772377233),(1654,126453434687585),(1657,126456119107681),(1665,1622161),(1670,846818694760842776950768074774),(1682,15772123323),(1686,1058472368820109454),(1690,9298140883638609731611),(1691,127005942538418),(1693,127006546411689),(1694,869298644481982494),(1695,15436333086),(1696,1040418382992457758),(1698,11437499272096421175318),(1699,1022419932166848682),(1700,1139513522210095258),(1702,1053941280395296874),(1704,27808651527870649867649046),(1709,86446239720617418101612566),(1710,7896044219949998620695),(1712,1008893188151312417),(1717,11437373169657520111647),(1719,10588822941716789379103),(1728,15503655095),(1729,15975272211238770434062),(1730,8486213926217247629345),(1731,128655813328992),(1735,11806974655895244832800),(1737,309519770017737215563647942678),(1738,129204227285134),(1741,102815948218510),(1742,1135036313881641003),(1744,100616656527502),(1745,75263602025642968384438417),(1747,1765467133854670854),(1753,10671497249),(1755,8043618185727237677083),(1757,76472675473257231524511897),(1760,8634085138376321482785),(1762,12802558334100885135386),(1764,111829881506892948957519927),(1765,9298212975316300472413),(1770,8265123235304366096417),(1775,864778000343957537),(1776,1008893188419747873),(1777,864774698855833633),(1782,9150566947541339070491),(1783,8043649714780571410522),(1785,1134992875521319005),(1786,9298122867041077305433),(1789,8634085138375918829601),(1795,284753715345052498618726211606),(1796,7121204408760111603852),(1799,9298140900131283918875),(1801,1035907086716248113),(1804,10588822942266880737311),(1813,7895909108658951888924),(1814,37782326473739374294351901),(1827,8043618171438351753274),(1828,2398324455051618361358),(1833,8634040080387332194393),(1834,8486484144393913065499),(1835,1008892085954682913),(1836,138554170458236),(1837,9150449851754554531870),(1841,12987070831177367224352),(1847,129207313866835),(1848,1117015867252408409),(1849,9150593984536695742522),(1851,981871590654828571),(1852,8043645190834743615543),(1853,11141234737),(1854,309512515282083774287235506190),(1855,15503646777),(1856,11806956639297712128032),(1857,128655813443690),(1860,10551803340134145040398),(1865,1400667868462891030),(1866,12765664862997775466522),(1870,7084369463005371957271),(1871,12765664863547799822362),(1874,8633945479504779223127),(1876,284758249185828961997027688479),(1881,12953542829),(1887,12765583798203610259485),(1896,7121235930108675588232),(1897,26297162157928485549760526),(1900,1008923974476628057),(1902,9298167939323516395550),(1904,129758144512187),(1908,12618009843414642122777),(1909,1310879),(1911,106113543618705),(1912,2535585955985303143781221217329166),(1914,7139987594759056507057262964244509),(1915,36574286124867380379582496),(1922,8043465012764586795031),(1923,7505115550092362133623752429551632),(1924,7505105637502890508614596360028190),(1927,127008761004201),(1930,1116998272918880313),(1931,96718677800160054364004384),(1933,864777999537807390),(1937,1135009371148263485),(1940,64475265903537215234865257122017591328),(1943,7121289988699447361689),(1945,15704997946),(1946,11806208971939439173661),(1948,8043645194136902647841),(1954,284754017687192385712879280150),(1957,4543710409148386094868209466605594),(1962,864777999538323489),(1963,299616249518986732075724759071),(1964,916113412467674390415538610231),(1965,127008761389254),(1966,128658297323616),(1968,309512515282083774287235506198),(1970,15772377239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec03181430661 0x7ee30a826304ee 0x211c3cd81430ef5 0x1e3c27a823e84c7) (w 0x1e7c121823705ae 0xc2425c857b0f32 0x1443c887870056 0x184c19882630242)) (q (w 0x18c30a860f1916 0x2941be88b6847f 0x50c13180ad1432 0x18c30a8331047e) (w 0x20b45ce884484ef 0x90c11b857b13ce 0x212c06b830904ee 0x322c11f81430fba))) (q (q (w 0x14419886130c1e 0x185403182630242 0x18c188841280c7 0x2b409d81fb0596) (w 0x7ee3308b6480c7 0xb2c0d080a50f7d 0x378409d80ad0112 0x2b2044c61500c6)) (q (w 0x46446d423f814a 0x3240e581d91892 0x18c056813b0f7e 0x11020ecc23f0c2a) (w 0x6ac03a803709aa 0xb3c1a3811d0246 0x2b409d823f03b2 0x22430a80631bc2)))) (q (q (q (w 0x32c1cc8442806f 0x4ec29a8473047e 0x18540318de1015a 0x183c26f411d806e) (w 0x6416781d88247 0x185403180ad0246 0x2d3a08ec11d006e 0x48447181ab0e5a)) (q (w 0x32c2398707059e 0x8fc08e80c9006e 0xd4409d80ad0112 0x4ec11f811d0192) (w 0x5343d04037815a 0xda044c84d0e82 0x18c6f080ad0102 0x12c4a040378c2a))) (q (q (w 0xde056813b006e 0x18e2468af50c35 0x1daa056c0750265 0x4762b5872b02a2) (w 0x1f72091c9ad1085 0x73c49b41338352 0x21320a8c2190436 0x5c4e841a983f2)) (q (w 0xdc0238156802f 0x584053813b026e 0x111c5b24047806e 0x11e5db804682c3) (w 0x47601b811d05b1 0x47405380ad10c9 0x36cc0238bb70276 0x35040a58738808f))))) (q (q (q (q (w 0x4760df8676815b 0x21640e7c419143d 0x4fc23781d989e6 0xdc09d815d189a) (w 0x73c42c81fc83f3 0x11c01b813b09e6 0x37046038492847f 0x8fc09181f90afe)) (q (w 0x5a131c037008e 0x8fc410826306ca 0x11c0fc80370276 0x6ac1958616802f) (w 0xe5400a847116b6 0x4ec024805b00be 0x11cc2358371006a 0x5c237882103f2))) (q (q (w 0x14da00bc047006e 0x14340ec405b8092 0x5c1268ddf00b6 0x11c01b813b03f2) (w 0xb3427f8bae802f 0x110466180cd0806 0x29404089bd1b46 0x9344108c4d08ea)) (q (w 0xdc09d80170c22 0xf0c4714017808e 0x17e00b89bd06e2 0x46a0ecc4731985) (w 0xdc402f80351746 0x26f4052813b03b2 0x73200bc081002e 0x4ec00b8c4d08de)))) (q (q (q (w 0x7f40528047006e 0x143200bc047006e 0x377c0ae823f00b6 0x4ec0238017049a) (w 0xde41b84017806e 0x1fe40a58e5a806f 0x110c6238444808f 0x56c32c877880b7)) (q (w 0x13943fe8dc11bf6 0x38246a6405f8276 0x4ec02f83250646 0x20d46e586f08237) (w 0x1bc038849b0b56 0x32410588750842 0x44c086803501a6 0xb3c00a811b022e))) (q (q (w 0xc943f288771a9a 0xbe418a83290646 0x1f2c00b800f0276 0x104a00ac05f0242) (w 0x4ec0198d4d0596 0xce02f8015030a 0x95a01ac0c71da1 0x8d401a85ab1986)) (q (w 0xb4416589d91a9a 0x61409087cb0536 0x329406a80750946 0x1e6441a809b0826) (w 0x39c077807300da 0x31bc5ad8ca50fca 0x4ec00a80330102 0x4843e58017001e)))))) (q (q (q (q (q (w 0x6c3ac401580be 0x3bba00accab002a 0x5543ac801b8142 0x2f9402f81590e72) (w 0x32aa00ac0150ef2 0x3a94411401b8036 0x21c447a89a08067 0x24547314035968a)) (q (w 0x20d400a860f10ee 0x1f2c01a88230136 0x17e00d87990242 0x2bfa050c60f1b95) (w 0x31e48b86490b0a 0xd44118ea500bd 0x2974181811c80bf 0x1b3c50683670512))) (q (q (w 0x224433e87150c4e 0x2a8454a86490c96 0xaba086c2430136 0x19dc33c83070ade) (w 0x9945fa4113856e 0x6fc224844d0226 0x35141448a5d09d6 0x224438a86270d9e)) (q (w 0x44e12186490c96 0xfb42da84491749 0x2c50d8042822f 0x46e38e86750512) (w 0x674144800b01f5 0x2dbc36c83070cea 0x3a0c52e82a7053e 0x3740898b7b0236)))) (q (q (q (w 0x45c19c80b3021a 0x1f94121860f10ee 0x1e6401a88230136 0x5409087cb0036) (w 0x3a0a059c7af10a6 0x227c33986d514ba 0x1f9412180150166 0x6c3cc81210f96)) (q (w 0x2f42059c0351046 0x43627383d706e6 0x45e1c2800d0815 0x8c04d8bd118ba) (w 0x19cc35b8a9518ca 0x1ebc7528243113e 0x1f2c3f2801510a6 0x208c00d87990242))) (q (q (w 0x21dc05984b7006a 0xd4019411b8c1e 0x47601e80848067 0x2c1b1865d05b5) (w 0x5563398289037e 0x1adc62e81170869 0x47455080dd02aa 0x208c04d80150066)) (q (w 0x1ebc00d8799006a 0x1f2c3f2824310a6 0x21dc05984b70242 0x10d208bc11b0c1e) (w 0x12dc1ce83dd070a 0x4c752843482ab 0x1f2c01a88230136 0x56600d87990242))))) (q (q (q (q (w 0x283418383030c49 0x6fc0aa815906ea 0x19f431389650512 0x45c5bd86490c96) (w 0x183c43b80b30236 0x214c3d787e50486 0xd4411809b002a 0x6c3cc81210f96)) (q (w 0x2eac2518a5c8167 0x184c18a80f110ea 0xd4411801502f6 0x1de2078c05f0166) (w 0x224436780f11dea 0x1f2c41180151542 0x21dc00d87990242 0xa22078c0350c1e))) (q (q (w 0x224444d8b7b0016 0x1ef443841178136 0x3a0c30788770baa 0x5ec18a8baa8237) (w 0x46c25184b90ef2 0x183c43b80f101aa 0x128c4dd40b38166 0x2cc078c4b90ef2)) (q (w 0x13aa02fc46300be 0x26c02f8015122a 0x6c3cc81210f96 0x208c75280351046) (w 0x24bc3cc401b806a 0x119446b8aca806b 0x219c1968ba313c2 0xcc00a88710afa)))) (q (q (q (w 0x1d6430988750552 0x17e09087cb0036 0x3c427584151ded 0x183c09e8877080a) (w 0x21d41548033002a 0x17c41180950c26 0x4843e5801b0eb2 0x145c185405f968a)) (q (w 0xe3c00381c50812 0x2e44f68a5d0bbe 0x18f433a86cf0e06 0x25433286b90d62) (w 0x3840ee40b38552 0x1403f86731a8a 0xdcc4d187990e1e 0x1ebc74182a90166))) (q (q (w 0x17c41a801510a6 0x6c3ac8823012a 0x282002c1210f96 0x12c01a405f80be) (w 0x1d6409087cb007a 0xdfc5a7401b8036 0x1b64327801b07ae 0x1400a805f09d6)) (q (w 0x19d414240058066 0x4040818a0c8037 0x19bc31d867d016e 0x21c2019cd450ce6) (w 0x143fe8015115e 0x17e1218288806b 0x1fcc41e8b7f1059 0xb7436f40a18ee2))))))) (q (q (q (q (q (q (w 0x1fd4611878881e3 0x46e5b48ba68207 0x22d209ec58f1cc5 0x192c1b988ad1426) (w 0x24c07088a312d2 0x1e1c07e807e8127 0x1ee43d287df0702 0x162428a853e80ff)) (q (w 0x129c16e83890dca 0x10cc2758e6307d6 0x22b44b286cf070a 0x38432588910d36) (w 0x1f043dc87851146 0x55615482b50f8a 0x192c34d82830f91 0x1e1445180e10126))) (q (q (w 0x5660aa87c10f72 0x192c0cd88ad0a09 0x231a0adc8a301c2 0x1e5c05985150a3a) (w 0x1fc0ad8793199e 0x1fe007815902aa 0xa1c275800708d1 0x18f433a86cf0172)) (q (w 0x2a5c35c86b101ba 0xa6401540079dd2 0xc08084ea8167 0x1ac431e86cf016e) (w 0x2a5c36580070d72 0x942001c2a91dd2 0x2ea2003c359063a 0xfc42d8836115ce)))) (q (q (q (w 0x1b3c38f86b10952 0x125c21940b79cc6 0x2e6456862712ca 0x4061f884a90d81) (w 0x556090822b0e59 0x21e20acc8b11059 0x363a0c2cd450676 0x3646a8419d9126)) (q (w 0x39c42278188838b 0x217c2048d50839b 0x113404d83f101c2 0x3c4ba8bc7089e) (w 0x776137883683b3 0x2cea0cec19d102d 0x1a3c33a862b030a 0x17e04d805e830b))) (q (q (w 0x7e622789251ce1 0x1e7c72d88af0f35 0xf8c021420b8f12 0x8ae04d8e068087) (w 0x1f2a11ac6e310d9 0x24643f2423f8afe 0x95e41a87cb0ffa 0x1d9a131c3631b4d)) (q (w 0xc0456683d3017a 0x9de42f8b6084cb 0xa0e3dc83810fd5 0xfac227802d04ed) (w 0x298c3b6838b0762 0x9de2558d5114ae 0x245a142c1511861 0x15ec43b428b8516))))) (q (q (q (q (w 0x8b439642af90fa 0xade0c687be856b 0x2c82162c3e30ff1 0x101412c80a301de) (w 0xb3670c8b7a8597 0xa12167c50510bd 0xf4a142c1b9075a 0xc0450642d185fe)) (q (w 0xb5e40187d11106 0x2b1216cc08d13bd 0x1c8216dc08d1036 0x192433e8f6103d2) (w 0xc041e941e99146 0xc0416c81e88617 0x391c5d841e981c2 0xdf40eb88bc8623))) (q (q (w 0x258c223882b035a 0x218c42684fb0336 0x26c1be800e8337 0x3d840cd41d7811a) (w 0x66e15280e103ae 0x2d92189c0710199 0x584007432386b6 0xc96347834082c3)) (q (w 0xa947a543278df2 0xca64ba844f0486 0x17b2195c44f0455 0x226448b832d807a) (w 0x1f4416b86810c52 0x94c52842d781c2 0x220c0cd87d2866b 0x2be05782848337)))) (q (q (q (w 0x20f219dc8931d01 0x2d9473943518c1a 0x39fc4574359888e 0xd6e3f587e706b2) (w 0x12428085591355 0x1f3a1b1c8a711da 0x1c7c456859b0a66 0x39fc1a186870d16)) (q (w 0x1ca43f682270b62 0x23b41b1860d09ea 0x1f6c3f587e706b6 0xd9602480ae86b7) (w 0xf44488a050509 0x3841a188a90d0e 0x39ec024873e86cf 0x315c14d8367044e))) (q (q (w 0x1e2a1b7c87b0372 0x194c0ed82fb05b2 0x87410f8223042a 0x160462b829b06ce) (w 0x6e447685010a8e 0x215c3d880e10a26 0x214451421f8e76 0x2bc046800f1ce2)) (q (w 0x2be10f8049050a 0x113c10fcb65001d 0xe0645782d9888e 0x39fc1b382270e66) (w 0x381c05183328717 0xd94142800f011a 0xdbc057838b0092 0xb6c45740a386b6)))))) (q (q (q (q (q (w 0xf462b829b136e 0x8640f08430815f 0x1cc411380af1356 0x23b436681b9106e) (w 0x28c41d882d179a 0x15e0f480568147 0x1d041138e7f06cd 0x15c0f483630c1a)) (q (w 0x176a02bc0a306b6 0x8ec2c18d370536 0x1c54456859d0bee 0x1a1c344868b0e3e) (w 0x89c18085b11676 0x183427a8731107a 0x20ec41b88ed06c6 0x15e1ad80a300ae))) (q (q (w 0x22a42c082230ca5 0x12401e85470e76 0x130c02c82fd05f6 0x9c443d8f1507a6) (w 0x1f343f387b110ae 0x22ba02cc0570a26 0x28e1ac87eb151a 0x193c44c83a31145)) (q (w 0x90c30f89710df2 0x2a5419688a8815f 0xbf417d80af0542 0x3842898227093a) (w 0x24b40ec40af8486 0x3c1f8822b1d52 0x7663e882431096 0x2bc39f80491342)))) (q (q (q (w 0x1ed43e882d70be6 0x28c2bd851310be 0x1932111c05700b2 0x58445742c5858a) (w 0x1c9c399826f02c3 0x3c04d8bce85b7 0xf444888a31342 0x89c1a188a90d0e)) (q (w 0x28c07082c505b6 0x25d41f88cca858b 0x38415289a1001e 0x3c19488ae85b7) (w 0xb1402482db1342 0x16405180e10446 0x582111c057024a 0x20b43e0826f054a))) (q (q (w 0x15c111883b106e 0x88e3f4883082c3 0xb163f5860d05ad 0x10dc009845304c5) (w 0x26c6b58c5d01be 0xc8c00783f11542 0x1a1c448889b0d62 0x144c11383431e66)) (q (w 0x25ac21b42638f4a 0xdcc00783f10136 0x1ca402483d71342 0xb143dc8a8d04c6) (w 0x98e02b816100b2 0x7c74a84b11509 0xfc3438689129e 0x198c61982d78082))))) (q (q (q (q (w 0xc8c3b3800f05fe 0x1e8c5ee80c3044e 0x38416282a50ff2 0x90c11142db8af6) (w 0x88e5b2842308de 0xbfc33182d71e69 0x30c3938767044e 0x2a52061c0e10f46)) (q (w 0x88c00780c30486 0x30e070857b05b6 0xfc422a826512f5 0x26841eb800f06e6) (w 0x98c07080c30092 0x58402b8059058a 0x226c40c8d4480b3 0xd0c5e686870646))) (q (q (w 0x30e3e08837044e 0x268440c8c5106a1 0xa9406187310092 0x1643ed883b0f82) (w 0x54202bc05702c2 0x6e40248d810576 0x1660928c4d049a 0xe8435b80491225)) (q (w 0x1b0c6a284910ce6 0x164028864d0136 0x3754626815907e2 0x3c0928133154a) (w 0x16602b8017029e 0x80a061c3630e51 0x13d40ae8ea90476 0x30c2bd88ed06c6)))) (q (q (q (w 0x1640a581250072 0x15c00b800f07e2 0x1ca40fa87488187 0x35144ed8f0682c3) (w 0x5c00780470c1a 0x11f2023c0510486 0x332c1eb844706f6 0x58407080470092)) (q (w 0x14404d8055018a 0x4ec09283f10186 0x51c0a0814b001e 0x11e02c8057002e) (w 0x107c79c81f50ea1 0x4ec0a38059008e 0x3a023c12500ae 0x15ec3fe832b03f6))) (q (q (w 0x58c3dd83930e96 0x1f5423087f30fea 0x19242eb820680af 0x3c1158917152a) (w 0x15ec3fe832300b3 0x15c0b187bb0486 0x15e3ea84610fe6 0x3132061c04702c5)) (q (w 0x17843704161914e 0x3aa433a84f7113e 0x1c242bd86f9060e 0x183440285b11eb2) (w 0x1b0c74a83a102c2 0xfc406180510486 0x1ffc02b8017001e 0x1fcc23087d51006)))))))) (q (q (q (q (q (q (q (w 0x49402387a70fee 0x9c401340478a26 0x30e14d8a7e80af 0x21142d181cd115e) (w 0x2c4c2bd82af001e 0x280c79981e90312 0x3cca02bc04700ae 0x5860238057026a)) (q (w 0x5840f4860d055d 0x15e0238057026a 0x15c0238a031799 0x28e05187e680af) (w 0x586023813500ae 0x7a60708047004d 0x2941be41fb82c2 0x81e31283dc8407))) (q (q (w 0x2040bc811f01a5 0xc0417f819b1732 0x66e5f0829b1712 0x2040bc83130b59) (w 0x9dc1708b990476 0x241460389930336 0xa6c5f08203001e 0x4d442580e10a8e)) (q (w 0x75c45186490cfa 0x7ec0b080570fa2 0xdc20bcc04709f6 0x2c6420e873f180e) (w 0xd0c0d6823b044e 0x1a1c0bc89631062 0x1f440eb88a31122 0x384023805709f6)))) (q (q (q (w 0x1fe20bcc1fb02c2 0x228c04283e30092 0x300c61a87668337 0x66c0468bd50b1a) (w 0x80c00789750846 0xa6c1528be10c9a 0x7ec0b08057026a 0x22ba101c04702f2)) (q (w 0x22b4405422392ea 0x6b4325823b161a 0x75c4b18917152a 0x3c07084fb0446) (w 0x7ec0bc8ba10406 0x11c09a84fb02c2 0x5e6799816180ae 0x111c0ad808d0849))) (q (q (w 0x1f34423887b16ca 0x3c738829883f7 0x11c4238f1503f6 0x7ee0bc80e100ae) (w 0x22bc101c2a517b9 0xd4a131cb65088e 0x80c111826584de 0x7ec0c48263001e)) (q (w 0x5e20fdc16100ae 0x315435e41e983d2 0x80c01e88a90af6 0x21da111c0e11342) (w 0x26c2bd8f610c1a 0x88c007820317ba 0x5e40fd81e90312 0x3a0b0c05702c2))))) (q (q (q (q (w 0x13ec4168ba104de 0x2f3441d8837026a 0x11c02b81610f82 0x56a0b0c16300af) (w 0x2e84007844f0336 0x4d427d81d70fea 0x200c3ea87f3008e 0x15c0b087bb0ffe)) (q (w 0x15e02b87ff03de 0x20e20adc1b90979 0x13ec5868b190116 0x11c501408b9326) (w 0x56e024815a82c3 0x494423857b1b81 0x58402b8179829e 0x56c0a582728337))) (q (q (w 0x15c0b0819b0072 0x325419a81aa82c3 0x8f4268419b89f6 0x249c39082e30442) (w 0x66c0d48301164e 0x18a433e8687025e 0x35ac339866f1136 0x301c04581ad036a)) (q (w 0x211c0ac883f0c9a 0x4cc5528dd5189a 0x4ec2a38135049a 0x53c023812503fa) (w 0x3c0b080510136 0x972097c057002e 0x51c09281fd0276 0x2b40fa875882c3)))) (q (q (q (w 0x5e40b0857b015b 0x7f409d8147025e 0x4be023812500ae 0x22c0da819b0c2d) (w 0x4d41268c4d180e 0x11c09281fd0276 0x4bc3ff81ef00ae 0x15e0c1839c808f)) (q (w 0x25cc40d80731421 0x14d459140738372 0x1ce7b280728117 0x22c3bf412f808e) (w 0x90c007809b00d6 0x1fac3e8884b16da 0x11c1d58b6b025e 0x241c3258aee82c3))) (q (q (w 0x2db4007809b0172 0x5e61d583590f72 0x2a520cdc4c71645 0x1f1c12182a501aa) (w 0x7a618080830fa6 0x113c266820d0fa5 0x66c0078b9d03d2 0x2dac097817916da)) (q (w 0x5860b080470756 0x3c426809b18a1 0x1f0c3268b6d0336 0xeac5b581610fba) (w 0x42a097c12f008e 0x26c05c416187d2 0x11c0978aba8173 0x2a5a0b1c163025f)))))) (q (q (q (q (q (w 0x26c48380d511a6 0x1eec5b6800f089e 0x4bc3fa880302c6 0x23f2097c0470756) (w 0x21420b1c4fb1712 0xeac591817996d6 0x4be023812f0337 0x22e1d58b6b0115)) (q (w 0x131459141e9808e 0x7d626289ba83df 0x49409781e903f9 0x214c3d78056825f) (w 0x7a628088ec80af 0x45c07d8b1700bd 0x127434380dd1136 0x81a07dc2430682))) (q (q (w 0x1c742fd83bb0ad2 0x21142278034822f 0x7ee2bd803a806b 0x3c16182a5006a) (w 0x14040f48bdd1742 0x27f201ac047025e 0x662101cdc1029e 0xb0a01ac12f006a)) (q (w 0x168c0614207825e 0xec30b857b115e 0xd43f7800f089e 0x4bc50c8207008e) (w 0x93416588208187 0x11c01a81250186 0x13ac33682868187 0x119462484a3035a)))) (q (q (q (w 0x29ec0468ba3072e 0x12541ff8447054a 0x4bc5ee420d96ca 0xea11ec0c30447) (w 0x834007823d04de 0x11c01a82070186 0x4bc101812f1432 0x4bc0cc4035824a)) (q (w 0x183401ac0350187 0x130423688408407 0x4bc0f44207897e 0xa4c19d8e8883d3) (w 0xdec1eb803d1e66 0x4bc26288510106 0x8361018047006a 0x277c2bd86bd0931))) (q (q (w 0x12406b803b007a 0x3ccc14981b9097a 0x80c023812f0106 0x11c0f4820d1376) (w 0x2a2106c12f0332 0x11c0f4820d03ea 0x1244c140a9806a 0x83640f88e883d3)) (q (w 0x3cca111c0a90445 0xa940c4423d825e 0x3144157425d9e2a 0x88c04d823d04ba) (w 0x2a42808ba1001e 0x83211ec12f0406 0xa4a103cb65040e 0x20c44a8f3301ae))))) (q (q (q (q (w 0x1a842298376841b 0xfa41ba8c5d086e 0x35ac24d81910016 0x79c44d86b101aa) (w 0x3c5c1808687112a 0x131479982c3055e 0x3c04d825d041a 0x80c11e8223040e)) (q (w 0xd409780470a26 0xcf2061c0c30152 0x16c418087150d0e 0x3514157866f1136) (w 0x97402a81891e66 0x14400b800f0136 0xd4061860d0152 0x1560978199025e))) (q (q (w 0x15409281f503f9 0xd602380350186 0x22a4314821d082d 0x6bc26840479132) (w 0x226c45f892305ca 0x2a611f87c880ab 0x11a061c0351215 0x90c023c0e1054a)) (q (w 0x18fc22582168313 0x1543438343043a 0x215c4348189007a 0xf4c17e82fb0a8e) (w 0x90c15c80e1054a 0x226c45f83ca80ab 0x62434388fe8313 0xa9402a8047007a)))) (q (q (q (w 0x384679828d0486 0x30c1aa88db0572 0x9f40954047806a 0x100421f84c680ab) (w 0x9bc44e800f166a 0xa9401d857d115e 0x2a1c1aa8cf3051a 0x11c46d83ab09fe)) (q (w 0x11e01a8b4f006a 0x1c820c4c2ad0c3d 0x22fc4a7871517ce 0x6be18086870d12) (w 0x7ac5f982b10325 0x6bc4ea87c5004a 0x3bc44a5830b1582 0xc042d880e10952))) (q (q (w 0x7d6180892a83d7 0xae2101c03519e5 0xd41aa820303d6 0x13fc4858ad316ae) (w 0x236c2a38047006a 0x11c72c81eb806a 0x7ac11a4047806a 0x11ec02b4203806a)) (q (w 0x1a2406e8391012e 0x1f6449e8c5113aa 0x90c1528f170616 0x80c2d88cf30152) (w 0x7ac3f180470602 0xd40f58f5d006a 0xd43068ad2808f 0x27c19f4057808e))))))) (q (q (q (q (q (q (w 0x49c53c8330813f 0x61c45380490742 0x1d5c0fa85871c26 0x1345ab857d0572) (w 0xa6c15282b3051a 0x2d3c1aa85f309fe 0x38406b84ba8153 0xe6c15581f10d92)) (q (w 0x22b42ed85830722 0x1a2c28383bf117e 0x275404f840f0d0e 0x1694054893d166e) (w 0xd542d8890b0602 0xd402384e500ae 0x25c01283b4808f 0x4ac1728a7d0bea))) (q (q (w 0x18ac36287130252 0x1be437b871f0c9e 0xa9c0c940578952 0x310c1728a7d005a) (w 0x1b3c33a862b129e 0x279c18383030db2 0x19ea016c4a90486 0x11e02380a9806a)) (q (w 0x104206bcb2b052d 0x36840d541878dfe 0x2e7452e41eb9b2a 0x884112824483e3) (w 0x1a1c3908b3b04c2 0x228c32488910cfa 0x70c59d41f59ec2 0x1a1c39082e3166e)))) (q (q (q (w 0xc0432488910cfa 0x128c2fc41c381c2 0x16ac27e85af100e 0x1c54170823b0b2a) (w 0x398a101c3ff0cfa 0x2664367848d15e2 0x88e25486491122 0x8f63068cf311b5)) (q (w 0x8fe48d857d1361 0x16c2e4853d006d 0xb8c01e823b03b6 0x224445f812b05c2) (w 0xcfc44a8687011a 0x2dd42c58186806f 0x61e42787ad10d2 0xd0c0c3857d004d))) (q (q (w 0x192c44888ad0d0e 0x136c3044187854a 0x16c49083790a8a 0x4a4095808d007a) (w 0xbec11f85a3030e 0x2d3c2d2803705f2 0xde14682a501c2 0x3c0fc826f0165)) (q (w 0xd5409288db006e 0x38401a828d008e 0x8f415c860d0186 0xd4569803506aa) (w 0x16e06a83f6806f 0xa3414d874d01ad 0x193c01d826f115e 0x236c0f8844f0db2))))) (q (q (q (q (w 0x2d3c265800f0c1a 0x11c01b803506aa 0x6aa01bc03515a6 0x28741b840b389d2) (w 0x17cc30b40d789aa 0x10bc2ef4187806e 0xcbc357853b07e6 0x2a141ae81830922)) (q (w 0xb8c25784ad004a 0x1a2c45f865b115a 0x2459b86870d12 0xa5444c86c50536) (w 0x7d404681c3114a 0x9642be884f0f5a 0x16941808281004e 0x5fc1b8400981c2))) (q (q (w 0x3c23781cf1726 0xf4046809b0fd2 0xa341528e7d1ec2 0xae41aa81870012) (w 0xdc0618047006a 0x18a403688a48013 0x2252012c0d50252 0x94508405b80b6)) (q (w 0x241a012c08d00e2 0x2dea0c1c12901aa 0x2e442d541c384fa 0x2cd42028259097e) (w 0x80a012c3ab004a 0x79a0e7c5fd01aa 0x1a240e7800f04fa 0x61c012828d1e2e)))) (q (q (q (w 0xc040048b4f06aa 0xd406180370be6 0x12a426e4009808e 0x2600480a8804b) (w 0x240a7803511b5 0x22ec2be8270806f 0x221c0934047806a 0x4943fd87771b0a)) (q (w 0x2a60a0814b0276 0xdc054857d0099 0x17ea061c009006a 0x9a093c48f1882) (w 0xdc054857d008e 0xde00480350186 0x11e6268ce91eb9 0x15f45a78ce91ea9))) (q (q (w 0x53c01b80470152 0x19ec0048035024a 0xde3058009806a 0x11e15082250685) (w 0x1eba054c2c71565 0x8c02140c38af6 0x5b627d816c8047 0x185450c41879432)) (q (w 0x60e4608182839f 0x268436c803d0789 0x2e8c23284a309d6 0x29ec0468b65088e) (w 0x185441641f587fe 0x8960908bdc8407 0x1a841c183e90021 0xdd43b387c71422)))))) (q (q (q (q (q (w 0x4ac744809901aa 0x1b3c32786b1025a 0x8941d581f10db2 0x1f443d1800f0a26) (w 0x46272812112ea 0x4401e89f70449 0xee416e8b168023 0x13ac1f683850026)) (q (w 0x26645982cf086a 0x896272800f039a 0x8f64598e6f09d5 0x128c089860f1105) (w 0x217c11e8451166a 0x6fc11283ab03e2 0x2594367805f0322 0x192c44888ad0c4e))) (q (q (w 0x144c19c8b7b18ca 0x44121800f0136 0x27dc0fd80048023 0x2f62008c011007a) (w 0x440e741138242 0x1dcc1828650844b 0x354077865d141a 0xfa400984a10362)) (q (w 0x19f404d88b3086a 0x6fc0c889650c92 0x2dec325862700be 0x4e41f824318ca) (w 0xfa427a8a770941 0x6c61d5859f0b3a 0x9a442585d70025 0x6c40bc824318ca)))) (q (q (q (w 0x192433e86f3166a 0xeac121851316f6 0x44089822504fa 0x146c34011801e) (w 0x46008816d03f6 0xeac0f8844f0305 0x7ec3f28ca90027 0x443f587b90136)) (q (w 0x192008c121001e 0x294c0088b650a02 0x2862032c01106fe 0x164410384fb03ea) (w 0x262008c01100ca 0x2594367805f037e 0x192c44888ad0c4e 0x90c04d8b7b14ce))) (q (q (w 0x34749828880cb 0x2dc660400d8016 0x2f744ba87c10a8e 0x139409087a30fa2) (w 0x20dc195887a8133 0x2140118aa0816f 0x8ac01e800d0f56 0x36121809b00ca)) (q (w 0x345e3844f03b1 0x3c04c80b70af6 0x1d6a006c4e50242 0x9c443d839307ea) (w 0x2e84280837f16ca 0xfa475489d28047 0x1964d08a7b0092 0x167441e85b11075))))) (q (q (q (q (w 0x19bc31486f31146 0x31240d682890ce6 0x238c2ac8d3b198e 0x8c3078065011a) (w 0x13d428082430a8e 0x345b28ba10846 0x3600885130242 0x8e30784830fd9)) (q (w 0x1fac3ed83590fce 0x362728011001a 0x144453e836b0261 0x2a0c36783e9129e) (w 0x183c3e984a91cc6 0x2f744ba87c11b6e 0x19627280110242 0xabc0e681ff122d))) (q (q (w 0x6204cc4e5179a 0xd1c45a827506f6 0x3341cf81d501ca 0x2de040817b0196) (w 0x16b2065cb8f1325 0x2952072c07100de 0x4c62728d5b138e 0x1d4400183731849)) (q (w 0x37b407087ab105e 0x18bc2ef40038136 0x5b61f185890e7e 0x2144568049004e) (w 0x2dc0018aa10c96 0x1394065809b0262 0x183c04c84fb01ca 0x34008800f00ca)))) (q (q (q (w 0x1b9c13583688007 0x12a432480c707b6 0x1134738834d122e 0xc5e3844f0892) (w 0x4400780650c1e 0x9a001c00d09ca 0x14032c0e10af6 0xc5d084fb179a)) (q (w 0x2da001c00d0022 0x32c307874901ca 0x75c5d0828300fe 0x1ee4799835909f6) (w 0x3400187eb0fb6 0x139400881250242 0x2e8412180588007 0x140479982c301c2))) (q (q (w 0x103c078400d979a 0xe1c28184f70766 0x115475481a70d82 0x80c07083f10456) (w 0x29ea02cc2430136 0xe4c1f48753014a 0x20b40ac884b1d52 0x3c5d084f50646)) (q (w 0x151c289824300b2 0x440018113001a 0x2f72006c0031952 0x24a02cc7c3026a) (w 0x212c2a087530552 0x2b44184824680ff 0x1fc05b8773138e 0x245c27d864901ca))))))))) (q (q (q (q (q (q (q (q (w 0x56450c884d0196 0x3c04d860f105a 0x44001800d00b2 0x73a008c6150242) (w 0xc0088ba109f6 0x4d43ee4011801a 0x3400180111e66 0x12cc71640038c26)) (q (w 0x28640fd8014801b 0x2cd426786348023 0x4600883ab16ae 0x36540f484270209) (w 0x8446f08049180e 0xeac59a8f65146e 0x4402cc13b0a02 0x4630a8003024a))) (q (q (w 0x1b0c248854f19a5 0x3841f88015039a 0x26c5e68a190586 0x1441218017001e) (w 0x37bc797407f8242 0x365410c81b50356 0x4641b682330092 0x13ba049c13b105a)) (q (w 0x15e40ed855b0742 0x1246038d95042e 0x14400b800f0466 0x343204cc60f0242) (w 0x12bc37b807b0d6e 0x5240448f571eb2 0x49430780990e7a 0x3aa428180e10136)))) (q (q (q (w 0x3c03f854707e2 0x4840288243002e 0xfc475484f70dbe 0x3c28981250126) (w 0x4840288243002e 0x322a03dc07f0a8e 0x103407f860f046e 0x484028812500f6)) (q (w 0x1f9c01187dc80f7 0x8e3f587db06b2 0x71c09280930819 0x1fc03d854709ea) (w 0x5c00780230486 0x44090800300a2 0x2112008c6150c26 0x58c0f44023802a))) (q (q (w 0x7ec0c38119002a 0x5600880030c26 0x94c1ab827b0b51 0x36540da81ab0d3e) (w 0x183c02482330432 0x378203dc61309f6 0x32c03d8d61016e 0x1fe27d861301ca)) (q (w 0x1fc5e680650045 0x4ec09280150c1e 0x560088003002e 0x534394807b1e66) (w 0xc09d80150fba 0x2112001c6150022 0xc5a74005800a 0x121c085800e8023))))) (q (q (q (q (w 0x270445d8a1107d2 0xc09281210f92 0xae200ac0d50022 0x38400a857d0076) (w 0x18a402a40158006 0x158c0ed82e50d02 0x1561d584ff0486 0x23ac51e8ced0075)) (q (w 0x26c00940658756 0x184c1aa8065001e 0x484001828d00aa 0x15667680248027) (w 0x12a45bc8b4300c5 0x183c2be824310de 0x184c1aa88db011a 0x2cf2031c121051a))) (q (q (w 0x7b40c986510002 0x189c50682e50512 0x192c153829f0cfa 0x18c09488310c92) (w 0x151c2be884f0f5a 0xd54090828d0486 0xb441340018c26 0x167c2ce83e90a36)) (q (w 0x21f452084a900ae 0x215c3d882430a8e 0x21a415c860f011a 0x484146861306aa) (w 0xb943078d9c805b 0xb409486490cfa 0xae446d81550002 0x484146824309fe)))) (q (q (q (w 0x4400a88db0026 0x2a1453e40018006 0x1b3c39b894f007e 0x398c1d78c070256) (w 0x1d5c43784d50446 0x1104562857d0f5a 0x25c0488403004e 0x21ba016c547011a)) (q (w 0xb4013857d00aa 0xd54090828d0c1e 0x1454464402d8c26 0xe1402488ad0712) (w 0x192c25384a50952 0x2a841458a97010a 0xb400781f90136 0xae4000861306aa))) (q (q (w 0x5446d828d0026 0x600880030242 0x184c1aa847700c1 0x46411980490432) (w 0x236c00080030276 0x58450840018006 0xc000890a8023 0x135458080d68003)) (q (w 0x2001c37106f2 0x65c5bc40018c2a 0x4e59a84a311c6 0x1e6c1d5857d0f2e) (w 0x184c015879f134e 0x183c00087910f42 0x87c3cb40159dd6 0x2de42be8447089e)))))) (q (q (q (q (q (w 0x1e7c3cd87a11dba 0x1e44309860f0056 0x212200ac0150002 0x52016c6d10612) (w 0x2dac26340159dd6 0x42be8797166a 0x4c3cf403f8756 0x1e842be86130f2e)) (q (w 0x1e6c3c883ab007e 0x5ec37740138002 0xfe3cf823716f2 0x29aa02ac8cb0f21) (w 0xfc400788cd180e 0xfc02a87631c5a 0x1e5c30787a11992 0x90c009878f0afa))) (q (q (w 0x43c387910f36 0xfe2f18013802a 0x227202ac77d0289 0x1d4202bc44716ca) (w 0x38ac2288df502a6 0x1d941b04061993a 0x6fc0c940638ee2 0x15b46a282890b6e)) (q (w 0x25416f80290bf2 0x20f43a8830917d6 0x36c74f40298486 0x253c40e80630052) (w 0x19cc34086f70e36 0x1843be842d0d9e 0x90c46489a1001e 0x32742be804b1946)))) (q (q (q (w 0xbc22f8b608053 0x3afc6318beb0782 0x1b1436a8713020e 0xfbc34088bf0c86) (w 0xc2471680db0dae 0x1cec3bd887d106e 0x1f9c42b838d0eb6 0xfc3078c9d0052)) (q (w 0x5cc0b785470242 0xa600a801302d2 0xfc446d8711001d 0x183c42689c71c5a) (w 0x1dcc12185e3105a 0x4c0b480290fba 0x44d34013802a 0x15ec01040298026))) (q (q (w 0x4e0148013000a 0x5b2014c8c30041 0x150405880551172 0xa427d8ba10bc6) (w 0xac0b7817302d2 0x184c00980150002 0x236c5c48ad68053 0x4c00080290f22)) (q (w 0x36c01684ea8053 0x2f344508293055e 0x5bc0b4860f193a 0x15ec0158f3303f6) (w 0x1400980150002 0xa450c86130052 0x1d844ce883c8027 0xa602b8540802b))))) (q (q (q (q (w 0xb643a86650eb1 0x34fa00bc017001d 0x27a461f402f8002 0x1560dd8012807f) (w 0x1645ab402f805e 0x1e6c2bd80051a82 0x2de46a040578c1e 0x113c02b8edd0af6)) (q (w 0x1e443cd879f0f42 0xbc00980170002 0x4e02a860f0c26 0xbe27a8dc909f5) (w 0x4c090800117d9 0x4e29283d68003 0x202acac713d9 0x2469f40018c2a))) (q (q (w 0x5a02cc00100af 0x1e3c76e89d50de2 0x19ea030c7a10602 0x15f401040638002) (w 0x35411f83d280cb 0x29c4a0898f02ca 0x9bc457800f113a 0x236c025806510d2)) (q (w 0xa9402c80011216 0xd5402c80630376 0x1fe04685b280f7 0x9bc2238af3001d) (w 0x236c01082a5115e 0x6ec02c806300f6 0xa03dc35500b2 0x1fc1e940859726)))) (q (q (q (w 0xa943c089af010e 0x21e306807a80ff 0x7a044c16b1dd5 0x1cdc3bb8e550966) (w 0x3bac0ba806510de 0x2a3c34489f70572 0x19ec02580891e46 0x21c2a380011216)) (q (w 0x1640dd805900f6 0x196305801f86aa 0x2a54632827d1175 0x1424281859c80f7) (w 0x2c0c88188810f 0x2e5bd805f1542 0xae406a83ab0f8d 0x110c3908a0d06f2))) (q (q (w 0x1a1c0468475117e 0x2cdc628800f0eae 0x21bc03d8301069e 0x90c032801f102a) (w 0x1ee69f80010cf6 0x24cc0d181db1879 0x1ec2be887d0602 0x242c12184ff00ca)) (q (w 0x34fc000867b11b6 0x24e2c6849c80f7 0x19ec180857d1176 0x2d5c1148a310002) (w 0x433d8d3f00f6 0x1ee48584ff00ca 0x25e2c68585111d 0x2662be886f0952))))))) (q (q (q (q (q (q (w 0x23445f8b53131d 0xc0459b8c510d0e 0xae404c8020814b 0x236c053c67b0bc6) (w 0x194000890b00f6 0x19ec0a78d3e80f7 0x6ec03d800111b6 0x1ee00f861100f6)) (q (w 0x24400783df0ead 0x1dda058c08d0136 0x128c094848707c2 0xeac2fe88e901aa) (w 0x2cea05bc84f0f5a 0x31e44886870b1a 0x3c00880d50252 0xec2be80b1016e))) (q (q (w 0x2b4c03d802b003e 0x5fc04240b180ca 0x94550808d001e 0x4e401e86490eb6) (w 0x26407088e70dce 0x2b4c18080b10572 0x242c03188db0056 0x7c308807b00ca)) (q (w 0x1d6c151813c80f7 0x29c48540859db2 0x1ec032800111b6 0x34fa032c01f0c22) (w 0x236c33d814f0376 0x7c30880650002 0x35433e8b4a803f 0x1e840e180110c92)))) (q (q (q (w 0x4043f94065900a 0x2554390407b8fea 0x159431640a7922e 0x2c62b1855d0742) (w 0x1ee3c4809b00f5 0x1ae415180950035 0x240200ac0150ec2 0x1c1404187811a6a)) (q (w 0x213441e83f1002a 0x561218001100a 0x1d2c74e84510d69 0x199a00dc76b0e0a) (w 0x21c0ca8f290762 0x1bd434387130916 0x19fc45f80e30d8a 0x76c16f827f0d02))) (q (q (w 0x12a400d83010162 0x21e1f8800d0a8e 0x2cea00ac0150fd9 0x1a1c5bd805f0c7e) (w 0x19fc45f86290c4e 0x256c44f405f8d02 0x28c3ea40b1867e 0x3ac3c440a38002)) (q (w 0x1e44227820a816f 0x3c2f180cb8f3e 0x82a06bc3ab11c6 0x38e5b284470e22) (w 0x1c140fb8e9d0219 0x1fcc227836116ee 0xa043d388030fea 0x77441d40e58096))))) (q (q (q (q (w 0x263c04681c081d7 0x3bac0b3802101ce 0x3c38281f70a82 0x3ac41640e78502) (w 0x1d1c17f809281d7 0x24e16c8e710efe 0x20cc5e0826f0efd 0x3c07583f10126)) (q (w 0x1dcc26982d08127 0x39407380931096 0x144c2a3800f0196 0x7c09780a301ae) (w 0xa0407180010502 0x24e000801f025e 0x28e0498323003d 0x1e8401f89cd1e2d))) (q (q (w 0x3c0f7878f0c1a 0xb443b140d78f3e 0x1e2406b819b1cee 0x7c097879f0f0e) (w 0x35e05180930002 0x1fb2071c60d0125 0x1da40cd80e30622 0x35c049801f0112)) (q (w 0x38e00087d50fd6 0x115c3f980331e89 0x1d2c74e876b0336 0x3bac0b8816b181e) (w 0xce140800f1006 0x18dc052860d00fd 0x220a03fc089014a 0x1c143068b99001a)))) (q (q (q (w 0x27bc152883b07e2 0x90c019819b00fe 0x400f80d701c6 0xa04051800f0126) (w 0x47c1ca80d08067 0x354665407f9b76 0x5c09d85d900fe 0xef4172407f8092)) (q (w 0x19bc27b867d0dbe 0x6b40ed8c430d46 0x27403f8219042e 0xfc40248243011a) (w 0x27a4030407f802e 0x1e3c08d807f0f3e 0x20843c8844f0116 0x144c2a38c4d049a))) (q (q (w 0x1e7c5008033002e 0x1e0c3c487870502 0x186000801f025e 0xc0437886f50229) (w 0x18343cf87a1007e 0x5c0f7878f007f 0x1e24140879f1402 0x66c01f841e80ff)) (q (w 0x1e1c3c4806100fe 0x4bc140879f1402 0xcc00b8001003e 0xce019813b1dd6) (w 0x6ac018807714a1 0x13ec64a8a5b036a 0x7c000812f199e 0x4d430b40318066)))))) (q (q (q (q (q (w 0x4018801f0066 0xb7a019c60b0063 0x29ac018403f8602 0x4cc0e14061803e) (w 0xd0203fc0010f0e 0x1a1c07780830b1a 0x1e1c09988910022 0x1fe00087d500fe)) (q (w 0xc32041c0f5131d 0x1fdc3c48011003a 0x22fc5eb40938f4e 0x27618082df0b1a) (w 0x17c16f40938126 0x24c3fa87910602 0x208202fc24300ca 0x20c03f805f0116))) (q (q (w 0x15840ed803b1eca 0x7c01980010756 0x15e4030805f801e 0x238c02f40618066) (w 0xf2400f80610752 0x291c1a0405f80c2 0x11241ed858d0692 0x12a40238361089a)) (q (w 0x1860dd8132808f 0x122c363868f008e 0x1fb43ed84a907e2 0x1f7c3ea87e70fba) (w 0x144c2a380010f4a 0x2012032c033003e 0x383c277407b80f6 0x11a045c7a1107a)))) (q (q (q (w 0x11e3cd878f0f06 0x2a8413882210015 0x2c02387908017 0x207459b8b3b0542) (w 0x18a431386f50d0e 0xb7c340867f117e 0x403d808b0602 0xcc00f85130a8e)) (q (w 0x2e00780650486 0x2743fa80870fe5 0x97c00580150042 0x1aa466881db0356) (w 0x7c01980310002 0xa0400780650486 0x71c41e400b80be 0x163407d40478f42))) (q (q (w 0x1eac05882a1010f 0x90c00788370f1e 0x1634193408b8602 0x22c053802f0f36) (w 0xc04121800f0a26 0x3c2a3807b008e 0x86a049c4f50486 0x1564049804b016a)) (q (w 0x7c01980010016 0x17c00783a100ca 0x122c4a982de8017 0x3843c48edd0602) (w 0x2761f8824309de 0x3aa437b8edd0e85 0x76c2ae84f5005e 0x37540d483f1013a))))) (q (q (q (q (w 0x4ec77582430a8e 0x41d080650016 0x3c00f805f0066 0x37c1ed8b608017) (w 0x1e1a04ec09b1aa2 0x1134224809d145a 0x1e94289854706c2 0x1f7425487e70fbe)) (q (w 0x1f6c1f880330fda 0xc400f8a6b001e 0x3c000806500c2 0x28e018801f14d6) (w 0x1be43c4862b007d 0x37541f8802f1d52 0x90c51680470126 0x158427a81db0146))) (q (q (w 0x29ac007800b0ab6 0x7c01885470002 0x2e019857900be 0x7a017c3f11da5) (w 0x22c41e403f91c6 0x21f405787408117 0x22c05387b710c6 0x27fc01f800f00f6)) (q (w 0x7c28985470002 0x90c1d380310baa 0x17c0058c07193e 0xe9c516405f8066) (w 0x55a02fc00b00be 0x3134049c2c10e0a 0x2c0008c0700be 0x74077876a8017)))) (q (q (q (w 0x201405b82430022 0x1f543d387f70fea 0x1fa02fc0330002 0x1ac3c0407f8066) (w 0x1e84008809b01de 0x442c6888e8023 0x17ec0c2871c8023 0x21343c883010136)) (q (w 0x1fc1218011107e 0x3c01d84a300be 0x1594535897d166a 0xeac2b085770d76) (w 0xcc018801f0a8e 0xfa008c00b03c2 0xc400f8a6b074e 0xfc4006801a807f))) (q (q (w 0x12a401f800f00f6 0x1fd440287f30486 0xcc14080010faa 0x112404e400d8022) (w 0xfc41b08065089a 0x25f45358787001e 0x327c254822d180e 0x1f9c3ee87ed0fb6)) (q (w 0x144c2a387a50fbe 0x7840198031003e 0x102200dc0110016 0x26c32b8d51089a) (w 0xfc427b80e10456 0x218c41e80470f42 0x29c04540478486 0x233202fc00f0486)))))))) (q (q (q (q (q (w 0x144c023805f04da 0x151c006800f0016 0xcc008803f0036 0x17c3c84047803e) (w 0x7c2898047109a 0x6c00680110066 0xb4c4c74047807e 0x127434380d51136)) (q (w 0xc0410e81ad1676 0x12c00a897d0436 0x90c01f800f008e 0x784008800d0036) (w 0x182006c00b0066 0x11c45fe40118002 0x40dd81e1189a 0xc4308800d0016))) (q (q (w 0x361fe8b1a8017 0x34442855f06e1 0x3627d8b3307b2 0x2e018801f0016) (w 0x27a200ac6110011 0x27d200dc0010012 0x2d3a00fc7a10602 0x40cc40318016)) (q (w 0x99401040338016 0x401a89a70586 0x2c2808ba1001e 0xd6019860d0062) (w 0x12c4d38e49057d 0x14044b689a1007a 0x234406d8dc4807f 0x3ccc0008293172e)))) (q (q (q (w 0x182c01a40478016 0x1160228092806b 0x3bac0008037134d 0xd600580350276) (w 0x21a01bc0010029 0xc0405882a10186 0x29c5e6803b0486 0x144c4d3803f001e)) (q (w 0x90c01a82af0062 0x400581991e66 0x18625c809680bf 0x21143ac87050526) (w 0x19605282a30af6 0x1c145e683f1008d 0x194423875b0076 0x29401f800f0546))) (q (q (w 0x66401a82af00be 0xc479982430002 0x29412e86110016 0xabc799819900be) (w 0xd400582810002 0x4400a8786807f 0x1c140af40118002 0x15ec4238e571bc6)) (q (w 0x269a023c1990046 0x560008047002a 0x4dc06a872f0979 0x90c00a804b1286) (w 0xabc79981990602 0x401a803f0276 0x285425e40358016 0x2c799403f811a))))) (q (q (q (w 0xa941c0884480bf 0x2c01982c30af6 0x2421440658062 0x8a032c0650002) (w 0x2c03280238af6 0x19600080090852 0x192035c47516c9 0xfe4215407b8c16)) (q (w 0x7a42e284c908f2 0x1ec00582ae80ff 0x2447b08bcc810f 0x1d645ae87990546) (w 0x22e0358a6b0e22 0x1ce45bd80410085 0x1a1c06e807f1122 0x459b8895041a))) (w 0x26c03d80c30602 0x21c2bd808b001e 0x17c03280330062 0x21c00b006a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,118211728736409),(2,128657894416490),(3,8375664074963968802930),(4,136352328269855),(5,15772106807),(6,136904970133618),(7,1753174),(8,102265185058849),(9,128108608151694),(10,128655343992865),(11,704545),(13,9298276008122387439731),(14,309515236545769524621889232925),(15,6490995052982603528505246603280414),(16,1302640),(17,128657893761057),(18,351612753667989165536545333270),(19,7651328026),(20,1117015863091576921),(21,10604134430),(22,846825948905777046959218540599),(23,284753715308082447078618554382),(24,15436562487),(25,12482773047),(26,12483190839),(27,15101018143),(28,1843312),(29,1794160),(31,93700384934112810458611767),(33,37222826190240784353292204576518438943),(34,1008911880318738465),(35,128657894408225),(38,15100436592),(39,118209782210674),(40,12214255649),(41,8523418181985845526698),(42,767592644287603506904402681881),(43,1117019164311503006),(44,136354878406814),(45,436958948710481234456654919306464085663766),(46,8523359635189951357043),(47,12482723895),(48,37783101264002722010759197),(49,15436562496),(50,136354475753527),(53,136904701567129),(57,129208120205495),(61,139103254822967),(62,100612965269530),(63,75264155653147360264069234),(65,14698143894),(66,304928560693283888381161102029654516490272),(67,123157785575479),(68,15100797085),(69,41376968024646043559823607455539453984),(71,41376765168363263384443223655139500058),(76,623991297203860559581059440672),(79,37783211994006760236449824),(80,623989487689375270816709279792),(84,16711606441),(86,318542681460315040640108562946733098934296),(88,215421214094086426220741001247),(89,945857638117474418),(90,127008828088462),(92,1042382087327481035551121268767),(93,75264635128894884081279129),(94,123707273224246),(95,8523368639639487447063),(96,123706937647249),(97,15704399907),(98,47758325767883440792018972),(99,10588994110389473468448),(101,614085966415816501887655739422),(103,136901479833714),(116,118210050277488),(123,105565264421008),(129,5030619481231008661753662960197696),(132,15503646784),(135,64470093344386203849759068954793607185),(136,104576695600647841765367834),(139,4817131121846527992575238000453777203944292386),(142,1292581477405605903),(144,1581239),(145,8486511185786645037089),(147,7708172374925484602595248007774234),(156,539798076791228337436114542617),(159,864778000343892001),(168,101716906524814),(170,129208052883629),(173,1053969318881452177),(174,864778000075456545),(175,864777997390716961),(187,86745039725303814443991066),(191,14430085262),(192,5030513005690957106148773049131034),(197,15436316700),(204,15705047104),(205,129208120254683),(206,581888338956221946707763789855),(213,12081004712),(215,6510963002542203947807878729392159),(219,4543799551110257259754182165364767),(221,1302561),(226,27808651527870649867673622),(230,74962034901257475687391319),(231,15705055328),(241,129205167038621),(243,299607786041985620508739362830),(244,127008291586193),(245,1058446529826791566),(249,386577386038335460941741772061737450971162),(251,1116998272919207993),(254,105563720744993),(258,1040449723704852630),(273,710642567847198789508945674266),(282,136355147202680),(287,69520319015320778973880379),(288,136904835915959),(292,136351992594552),(294,1008911880251703329),(296,846779545558401138),(297,12148170866),(299,47524647472957889377966116950988480543),(300,12282388594),(301,12550824050),(302,74962034757124693277745207),(306,579423642696077408315296374816),(307,129205166923918),(312,981886980864598043),(322,127005875159182),(326,15436529718),(327,12550856818),(329,15704752156),(343,16913350780),(346,1058472368484491409),(347,37222278560234260733345524105107112080),(348,15436824666),(352,1008911879848984609),(353,16644915320),(358,26296202859673312393682958),(362,129208119943282),(375,136355213959288),(395,1040434329803808883),(401,129208120254679),(402,1950094376806252576),(408,1277980),(418,12215115830),(431,129205166882958),(433,1117019713463001203),(435,4685689732003375055817991654735903),(440,14228750536),(442,15089702383366206349318),(448,69819930703770761120120864),(458,14832836750),(462,15053106169082507141192),(463,16644907145),(475,34760011924706101771321366),(483,1135036313881780394),(486,12550840477),(487,1117019716349010086),(498,963203790936997240536834424849),(499,136354878382177),(508,120410819158130),(513,14430134386),(514,14698569842),(515,981904030141407347),(525,8265006121922577219617),(528,1135043461982658740),(540,120960977428594),(542,76171477175660780352585842),(556,1053942378966736919),(557,8634085150470546792537),(558,102815746965618),(576,134705946517685),(591,136903292002418),(606,128655344058510),(620,76170997470230225832083610),(625,14161272986),(638,15705358563),(639,15436898419),(640,15705333875),(645,1013428127752880278),(655,6899793938074766155806),(663,10671595670),(666,121510733349021),(668,130869429999517199419834399),(670,139103993176234),(678,940939013525403961419945697309),(691,579393721486876025016562384936),(698,8634085150470546735193),(700,138554371571884),(723,9003060573691461648498),(724,134155586650226),(725,134154512908402),(732,134151090159730),(738,136905641074802),(739,136905640812658),(740,1139528917520367730),(744,1135041810500395123),(759,75264229494205337833234615),(788,3514655),(794,139098825392161),(802,3547421),(807,3547423),(813,1032495794575179479632694444058),(824,1139531116342476954),(829,15436611648),(839,3547457),(841,138554237534395),(842,130872344585080843985477654),(843,124807925784691),(856,3383639),(858,284755528881373903497283764246),(859,3514711),(862,8633940996796946661425),(878,8523382168583801094294),(885,14429937823),(886,27808651527870649867649038),(893,1117019716348854414),(898,10671595673),(903,29319808829440772280672285),(904,15503909023),(906,3416445),(914,11474266657253639839758),(922,6899906535768945041562),(942,106115557187752),(974,136354609979506),(991,55616786528941771532173456),(1004,36574286156377732552253472),(1033,16644530296),(1035,86446866914381592246091807),(1040,1008911880251736097),(1044,1121501870935998497),(1060,126035128862779262621941786),(1092,126453434687504),(1094,114855701297610190408613948),(1095,37782916774043986778521632),(1096,3383583),(1098,19647258430245742634549270),(1101,3383607),(1110,3449209),(1111,4464621020978478514208),(1119,3383611),(1133,15436873824),(1134,103916399558813),(1136,1013397337870090382),(1138,9298217485518836818062),(1139,309519467786282299260091490318),(1142,136354945843383),(1144,1445724207446720572),(1145,128652457885712),(1147,127558852821161),(1148,129205166981262),(1157,15436562490),(1158,8264983605017978347550),(1159,123705729663121),(1160,1139526166391963754),(1163,86441553801713007995387935),(1178,725165861937872960),(1179,98967926169768),(1181,19647258394216945615552526),(1183,1139513522008596634),(1185,10738720922),(1189,309520072249192106574746091552),(1190,37783211921949166198456352),(1191,3383643),(1192,29319845736440270149992480),(1198,19647073926779507122053142),(1204,26599578080260235488083990),(1207,16624574865262352122691598),(1209,127005875388566),(1217,127008291586190),(1221,2880342351894699334834249099640858),(1222,129758144315579),(1223,10671571094),(1227,120410080764018),(1228,3416411),(1232,15503909006),(1234,842260001467932702),(1235,15704768542),(1237,127005875323022),(1241,136904970092731),(1243,19647110820264355939139598),(1244,8265123215508995563547),(1245,120960977182834),(1250,1121520564580032626),(1251,1135030266030686301),(1252,129206173802669),(1254,3039553),(1255,136904701427881),(1258,37783211921949166198521888),(1259,37783211921949165929889821),(1262,102816753819802),(1265,103366643630194),(1268,9298275992726473170974),(1269,963870386419859479),(1275,15772377230),(1277,129205167063182),(1279,123155906691102),(1281,1117021915707793522),(1284,12684992654),(1285,11409891470),(1288,129207314825370),(1291,134153036587122),(1292,15705309280),(1298,846816880043695580120248672326),(1308,1116998273120706712),(1309,9298276030114096889970),(1315,123617277192009961460531234),(1316,842273747041992818),(1326,12987052816778924843040),(1328,12282405017),(1335,9150580471538992431218),(1337,134702725243050),(1341,127008023134358),(1342,12765709902292852490266),(1344,1013413832088191132),(1351,11806461178467179749408),(1355,26599578080272879938953242),(1360,10551929453568162258970),(1365,124259512279154),(1371,869297544567799922),(1374,869297544366366874),(1385,16913318012),(1386,309521584070549411513952895005),(1397,103366643654770),(1403,1121511768352768114),(1404,1053968771273375903),(1410,111838699131638170830815282),(1412,1121499123700424818),(1415,1032495794575179479080858001434),(1420,127008761258150),(1426,12349530271),(1428,127006143864982),(1431,1445719259778662482),(1433,136904701657289),(1435,11806479192865622130720),(1436,139100771557490),(1437,11806479192865622065184),(1439,12617998506),(1447,1917158),(1451,138554237534427),(1458,15503917271),(1464,15975443353523980795952),(1469,10551929453568162258958),(1475,869297544567668850),(1478,129205166882930),(1482,100616455315570),(1487,120960977641626),(1488,136354945843415),(1489,15503909019),(1497,1121530463204606041),(1503,76169411027718040785748122),(1510,15705260122),(1517,123157517303862),(1518,15704965174),(1521,129205167079578),(1524,127005405561001),(1526,12214255646),(1528,129205234262170),(1534,11812552849),(1540,102816485294234),(1545,127004935708817),(1550,711654512695975969),(1557,9298023808193931911324),(1564,127008761372838),(1572,127558852731046),(1573,537320986753730234229943689230),(1574,1008911880251637793),(1579,12349530278),(1586,26296202859679909463449614),(1590,12617998509),(1594,123158188392512),(1598,102815008759950),(1604,102816753819818),(1606,12416532649),(1607,139100771688618),(1611,102815948292238),(1616,1013397337601654926),(1625,103366643630231),(1627,129205167120538),(1630,129207784521915),(1640,136904701657257),(1644,1053967119455453351),(1645,9298167934925336166493),(1647,7084391984306607366177),(1654,126453434687585),(1657,126456119107681),(1665,1622161),(1682,15772123323),(1686,1058472368820109454),(1691,127005942538418),(1693,127006546411689),(1694,869298644481982494),(1695,15436333086),(1696,1040418382992457758),(1699,1022419932166848682),(1700,1139513522210095258),(1710,7896044219949998620695),(1719,10588822941716789379103),(1728,15503655095),(1729,15975272211238770434062),(1735,11806974655895244832800),(1737,309519770017737215563647942678),(1741,102815948218510),(1765,9298212975316300472413),(1775,864778000343957537),(1776,1008893188419747873),(1785,1134992875521319005),(1801,1035907086716248113),(1833,8634040080387332194393),(1837,9150449851754554531870),(1848,1117015867252408409),(1852,8043645190834743615543),(1855,15503646777),(1866,12765664862997775466522),(1871,12765664863547799822362),(1881,12953542829),(1897,26297162157928485549760526),(1904,129758144512187),(1909,1310879),(1912,2535585955985303143781221217329166),(1922,8043465012764586795031),(1924,7505105637502890508614596360028190),(1927,127008761004201),(1930,1116998272918880313),(1931,96718677800160054364004384),(1933,864777999537807390),(1945,15704997946),(1965,127008761389254),(1966,128658297323616),(1970,15772377239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457481 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xcc42d5823b0039 0x260c03f85c507f2 0xdd4550401d8092 0x1a1c020839d1122) (w 0x1ce459d893b111e 0xa842b3801d0d7a 0x422684490086 0x26c42980c30602)) (q (w 0x21c2bd808b001e 0x17c03280330062 0x2cda020c00b006a 0xf9202dc30100b6) (w 0x1ce449d810f023a 0x214c180801d0d7a 0x10414e8042803b 0x26c0618001003a))) (q (q (w 0x21c2bd808b001e 0x17c03280330062 0x95a00ec00b006a 0x2c1408001018e) (w 0xa8c02d40418af6 0x10400e85750eb2 0x15ec045800f0136 0x1940198031010e)) (q (w 0x257200ec00b00be 0x2540d681670d7a 0x1c143ac84bd1dd6 0x350402580610526) (w 0x15ec045800f003a 0x19402f80350002 0x2c04380310066 0x245c2548176803b)))) (q (q (q (w 0x3c01d8bcd04e2 0xc04018806500d6 0x21c4019805f010e 0x4e201ac00b003a) (w 0xcc01a875b0076 0x45a01ac01d010e 0xa7415081f30c8a 0x21243448b371676)) (q (w 0x1dec6f980db1316 0x10642b87b10602 0x2f3402087050109 0x12c388800f0076) (w 0x7443880350f36 0x2c03d805f010e 0x2c50c80310066 0x760058001008e))) (q (q (w 0xfc65040358c1a 0x177a01fc04b0016 0x394c3ac802d00aa 0xec5e6402d801e) (w 0xfc016857b0a9a 0x1c5445680890526 0x226c45f86b1129e 0x268434386890d16)) (q (w 0xabc161804b1e2e 0x24018825d134e 0x7402f82810002 0x184400580350066) (w 0x2c00a801d803a 0x2c0dd801c8017 0x7602584bc8017 0x236a018c5351375))))) (q (q (q (q (w 0x2c02c834507ce 0xd6005828c8067 0xe0201fc00b0689 0x1e7c3c487911cfe) (w 0x2400587850f36 0xa12020c0330002 0x12c01f80438156 0x6aa019c0330082)) (q (w 0x85c14a81e10496 0x9410e829b011a 0x6bc01e8b3b166e 0xae418084a91de2) (w 0x34fc485867b15a6 0x13fc5ab80a90002 0x236c01a80330c16 0xaf40f5818e804b))) (q (q (w 0x14bc59282c90083 0x12c01a80ab026e 0x960198001004a 0xca02ac04917b5) (w 0x945a7405b8c16 0x17e0558082804b 0xae404c80e100f9 0x34fc485806311b6)) (q (w 0x9430583d50756 0x1865a780350066 0x3d942028af70529 0x13f4555406584b2) (w 0x239c15c406580ca 0x242c46d806315a6 0x182c03289ff007a 0x1240198025006a)))) (q (q (q (w 0x14bc020406180c2 0x2ac0678b251dd6 0x2be2020c04b0002 0xd402f8041009e) (w 0x96019802500c2 0xd65ee805513ed 0x12a42c681af1675 0xd43e0805b0fa6)) (q (w 0x1ee43e687c30f0a 0xd600580010f76 0x86449b82bd1b01 0x1060dc80a91356) (w 0x26dc04682051ab9 0x1f9c3c38729044e 0x30e42f78c48809f 0x3c1202ac1b916ca))) (q (q (w 0x85410e89b706ce 0x4240dc81ab03c2 0x3c03989ff007a 0xb2415e804f00aa) (w 0xf40248d810536 0x6e405481090082 0x13e0198025006a 0x15628082410a55)) (q (w 0x9401a81b9009e 0x10401f80358066 0xcc01280350096 0xd40068bdc806b) (w 0xfe0058033004a 0xfc0dc800d0979 0x1060198035004a 0x22443438b37055d)))))) (q (q (q (q (q (w 0x25cc14d808d025a 0x1244ff82591a6e 0x4247998041007a 0xcc01a860b001a) (w 0x3400e8025007e 0x9401a803f0372 0x29840f5400d8066 0x96626824d0092)) (q (w 0x114019c0ab026d 0x4ec0008025006b 0x2d3c005800d00a2 0x7ac15d8d80804b) (w 0xd4626824d0092 0x56c62640358276 0x40058051006a 0xfc02284bc807f))) (q (q (w 0x14401281b9006a 0x360058001001a 0x960058bed006e 0xd602c86110019) (w 0x142a01bc61100ad 0xc94363403f82fe 0xe840268e951c26 0x1d401f800f07aa)) (q (w 0x242c33d82b9047e 0x12c470805f0002 0x263c06a800d121e 0xfe01a80250156) (w 0x1d451c81c90165 0xfc3088b25172a 0x12c055898f1942 0x340008025006a)))) (q (q (q (w 0xce0258032806b 0xd409d8051006e 0xd6006800b0002 0x1e3c00f83f1165d) (w 0x6c3c3836309ea 0x2450188ed00e6 0x3c30681090002 0xd4012800d0646)) (q (w 0x10a00fc00d0c22 0x9401a801f0096 0x400489a6803f 0x740068611003e) (w 0xd401281b9003e 0xa6c5b886f8803f 0x3c6c27a8d810b36 0xd8c476801b07e2))) (q (q (w 0x280c0cd878f0f42 0xcc00886110012 0x4ec00680010c1a 0x7c0288109002e) (w 0x7a000c0350016 0x400e8001002a 0xd400f80510372 0x100c24f40018016)) (q (w 0x41d589968013 0x3c540ce88248017 0xce43e680e90f36 0x13fc005400d8002) (w 0x2e00083ab197a 0x460e81431349 0x5612780008023 0x200bc31b0001))))) (q (q (q (q (w 0x794000401b8632 0x7e12d8000803b 0x2012c0f90001 0xba4000403385da) (w 0xde0798000806b 0x201fc3150001 0xbc4000404181da 0x11617a80008087)) (q (w 0x2026c2f30001 0xbdc000404f8642 0x15e0ef800080a3 0x202cc2e70001) (w 0xc74000405b863e 0x186175800080bf 0x2031ca730001 0x11740004065931a))) (q (q (w 0x1ce59f800080d7 0x203dc9c50001 0x23e4000407d942e 0x20e64b800080ff) (w 0x2042c9dd0001 0x32cc00040879912 0x24639a80008117 0x2049c75d0001)) (q (w 0x352400040959a7a 0x2666368000812f 0x204ecd470001 0x10e400040a3879a) (w 0x29e6cd8000814b 0x2055ccb70001 0x2bac00040af99be 0x2de12880008167)))) (q (q (q (w 0x2061cbbf0001 0x349400040c79492 0x3465f88000819f 0x206bcbe30001) (w 0x237400040db9612 0x37e55e800081bb 0x2070cee10001 0x3acc00040e39b1e)) (q (w 0x39e147800081cb 0x2074c9fb0001 0x323c00040eb98fa 0x3be133800081db) (w 0x2078cb870001 0x120400040f3956e 0x3e65c6800081eb 0x207dc6930001))) (q (q (w 0x136400040ff91ca 0x41659480008203 0x2083c2ef0001 0x14c00041098f3a) (w 0x42e604800080a7 0x2086c8130001 0x2ce4000410f8492 0x4564f180008227)) (q (w 0x208bc6eb0001 0x1740004119862e 0x46e486800080bb 0x208ec51f0001) (w 0xb54000411f9366 0x4a612a8000824b 0x2003c0070001 0xd7c000412d9a5a))))))) (q (q (q (q (q (q (w 0x4c640b8000825f 0x2099c1e30001 0x6740004135927e 0x4de50581aa8003) (w 0x42041c10b0106 0x2c5a740fd81fa 0x1eec55087888273 0x4f6347864f0682)) (q (w 0x50e11a8cf31eb9 0x13fc068860301c1 0x3ec5a74145969e 0x51627f81450293) (w 0x53630781131041 0x1ac0a9c01d169d 0xf40964145828a 0x1a1c448812d8256))) (q (q (w 0xa3433d82a501c6 0x35407d860f1a7e 0x54c5a784ff021e 0x33b40134157828a) (w 0x3540798155026e 0x56600f804282ab 0xa4001801f0b91 0x4457857d001e)) (q (w 0xa3433d82a5001a 0x554087853d1a7e 0x185c0a2815302ae 0x55c0a9814502aa) (w 0x94c09b4001969e 0x48c2be815e8007 0x343078148801b 0xc021402989fe)))) (q (q (q (w 0x31340278049056a 0x3782001c60f1042 0x32091c0490082 0xe001812301fe) (w 0x36307804f1041 0x2bc00680f31475 0xc27e8159006a 0x5140a980010052)) (q (w 0xe305800191b6 0x3600184ff0291 0xf52014c2230259 0x23c1d083e31112) (w 0x2a84324899914fa 0x2b4c15c8029001e 0x1b406a8d3f051a 0xc09c801d00d6))) (q (q (w 0xe5a78001001a 0x3608d86130f11 0x34309814f0cf5 0x646d80010006) (w 0x236c00e8cf3021d 0xe00081430002 0x2d3a006c049014d 0xe00184ff023e)) (q (w 0x84c0d582bd18ad 0x262014c0a900ae 0x39a02dc1ab00b6 0x3ba000c0010006) (w 0x45c57c40038096 0x4001c1390006 0x29e15280e28003 0x2be25f83f90935))))) (q (q (q (q (w 0x38e27f860d01f5 0x2d3a077c60d0001 0x2f2071c00101c6 0x13406182f9151e) (w 0x38e07180f881ff 0x29e14680a70cf5 0x3e60e881cb0429 0x46e0a280d50259)) (q (w 0x49c01f84b30315 0x7415c8ad3014e 0x266438a868705f2 0x35408d86491122) (w 0x74087800b028a 0x34fc00e807301de 0x1040fe400b969e 0x38c00580010c2a))) (q (q (w 0xc0008611169e 0x6cc64682908003 0x10c00b806d0356 0x10c10480fb003a) (w 0x13fc07081290156 0x2d3c00e800101ce 0x15ec00281988003 0x3c5ee82c304ca)) (q (w 0x35c28080011742 0xe06b803b0046 0x2f3415781cd1b25 0x3c3078a1908b2) (w 0x2e06b85011742 0xa4c2548135055d 0x211c738870f0d6a 0x11645e6819904ca)))) (q (q (q (w 0x2c0658bdd0586 0x35c2808ba1001e 0x3f406f83308017 0x11c06b80239432) (w 0x35c00080030016 0x1f62005c6150007 0xa942d8809f0b06 0x2f740cc82c3055e)) (q (w 0x35c02682f90c1a 0x2e001800b0072 0xbe401fc0d91129 0x27e09a804d0526) (w 0x29e08e81410189 0x6d40a588f30df5 0x28c0d589a70af6 0xe402b8199014e))) (q (q (w 0x406b85010c2a 0x2e8400780030016 0xe06b85010002 0x2e052840514dd) (w 0x312420184210b4d 0x360c5ee40a796ca 0x29c0078a5d0db2 0xf4086800b138e)) (q (w 0xd2c04a8cd90432 0x183c50c80f101be 0x2e084804d01ae 0x2f340cc82a5013d) (w 0x32c5ee82c308b2 0x16ac0528403001e 0x2c30b86010c0a 0x185a005c04d01ae)))))) (q (q (q (q (q (w 0x35c005814d0046 0x101421e400b8002 0x119c21e4023815e 0x34a04acb650806) (w 0x10d4040817d088e 0x226c1b981d1005a 0x1c341eb821902a2 0x14e401e86870d72)) (q (w 0x15ec15281e701fe 0xac16184590332 0x2f400380a3036a 0xe408482f901ae) (w 0x183404a800f0c2a 0xa9401f402d809a 0xb0c22c8bcd0332 0xb41988bdd0056))) (q (q (w 0x3c30a82f901ae 0xb6026860d012a 0x6642bd81470159 0xb409d81fd0056) (w 0x183401c86150046 0x4001804d0016 0xe028805701ae 0x15ec01d8d93106d)) (q (w 0x185450c8005039a 0x2e840078459055e 0x7428080010c1e 0xd5a005c003003e) (w 0x6ac0da822f079e 0x16402b8001002a 0x8c280801e8047 0xc00e800b0276)))) (q (q (q (w 0x2f340178bdc8017 0xf41b986710047 0x1bec2988b190196 0x2e84007800b0c1a) (w 0x6d403b801d0a02 0x15c00180150356 0x1b84582402b8002 0x2c434a8a470df2)) (q (w 0xa942d887af10a6 0x11640cc82af0af6 0xe45ee82c3134e 0x6f40da802b0c2e) (w 0x2e8400780150356 0x15c11d80010a26 0x74280800b0006 0xb6064815c8057))) (q (q (w 0x1bec1e7839f0092 0x1bc0d581b511ee 0x15c0008069002a 0xac09d801d0a02) (w 0xc00f800b0006 0xae07281aa8017 0xbe0008d3b0216 0x27ac49d403f8016)) (q (w 0x32c0c680c90206 0x29ec3068059801e 0x323407c821d0462 0x4027805b17d2) (w 0xbe4097803d007e 0x1a4085807701a2 0x13e001800b00de 0x26c4b780d90fe5))))) (q (q (q (q (w 0x89c56a405b83ce 0x1eec3e987c10e4e 0x25625989d68103 0x396c3c787a113d2) (w 0x6b4040805b0f12 0x3741008331042a 0x32202dc2f90356 0x31940f381f7126a)) (q (w 0x2a3c4e68f088137 0x2f404d87890f42 0x67c64680f90202 0x185c272803900b6) (w 0x1245088a7b001e 0x4bc01e81070476 0x42c03b80d105f2 0x2fa201cc06f00d2))) (q (q (w 0x13c01c405b8462 0xfc00580030002 0x2f740f381988073 0x20c17c803d134e) (w 0x2e84007810f008a 0x140401f800b0002 0x17c09f40398072 0x42c04181ab0092)) (q (w 0x2c01c803f008a 0x1a4037802c809f 0x2fa464680f90462 0xfc01c813b009e) (w 0x1ac00580030002 0x34ec04940038016 0x4e00982188017 0x27a43b184b313a9)))) (q (q (q (w 0x1e2472d878f0f42 0x2e41328e70805b 0x2f74550864b0332 0x14045d0860d001e) (w 0xe430680ca8073 0x14045d0800f01aa 0x43078003003a 0x13e4cc8110807f)) (q (w 0x2a8432482af179a 0x24e4d38bdd00d3 0x9401f809b8662 0x2e8400782c30082) (w 0x35400e85010002 0x740e7403f8006 0x444d381410332 0xfc00e80410662))) (q (q (w 0x15ec488403f8006 0x18542bd8004813f 0xc3c5878648800b 0x6641578bcd1542) (w 0x1e82052c01d17ba 0x1e2472d878f012a 0x16bc04f8005014a 0x9c03e8331001e)) (q (w 0x2cc0128ba300ea 0xc019806101aa 0x16000803f003a 0xcc430a80111431) (w 0x2cc04ac1fd0023 0x74030803f000a 0x19c02c40058006 0x2fa464680f9043a)))))))) (q (q (q (q (q (q (q (w 0x4dc0d5803d0092 0x183c02082f9002e 0x4001806d01da 0x2e8c000403f800a) (w 0x3124306803e80b3 0x6ac0da8be903a6 0x406780ed002e 0x2c30b4017800a)) (q (w 0x80407b8a80807f 0x27e10d82150092 0x266440281110fe5 0x4ac040864903ce) (w 0x1a5c1eb803d0092 0x2c0168181013e 0xcc402c800f007e 0x33c17c8017078e))) (q (q (w 0x408780250082 0x5e002800301aa 0x269a016c0250005 0x5c087860f0072) (w 0x400180d5000a 0x2e8400780410136 0x140400180d50002 0x1d9a00bc02d002e)) (q (w 0x19243e987c1009e 0x340a016c12b059a 0x208409f809f0d2e 0x18d406780fb0016) (w 0x42005c0010082 0x5c002800b0082 0x3045fe400b8006 0x1044108ddf027e)))) (q (q (q (w 0x5c00280030016 0x34ec079802a8017 0x2d42d440118002 0x86c09b825300c6) (w 0x16aa00bc00d0092 0x7c0ac80750c02 0xae001800b000a 0x1a1c5ee8a8f0331)) (q (w 0xf417c812b1122 0x269c087821700e6 0x44092800301aa 0xe600080050016) (w 0x3dc0ac82011501 0x5c01586170072 0x1400880030082 0x252002c0010016))) (q (q (w 0xc09280050082 0x14a001c00b0002 0x23b4280801d0252 0xc07380010006) (w 0x1601189a68007 0x2e0cc858d1275 0x14a429882130025 0x4600e85010002)) (q (w 0x17c41b88395173d 0x8641ea8525074a 0x2fc00540178002 0x6344d385e901a6) (w 0x84c024852b0032 0x7401d8017007a 0x21405186110c26 0x13413d827905f2))))) (q (q (q (q (w 0x15c66881ab002a 0x5e00080031666 0x13ac4d389b912d1 0x1e4358808d0d9e) (w 0x3c2238407144a 0x4c01e80048033 0x5c4e380190be2 0x441b9837f001e)) (q (w 0x28c0428611012e 0x54026827b04f2 0x742808cd10356 0x1602b80010006) (w 0xd02008c0d900d1 0x336c157819911e2 0x25c01d81e907f6 0x6ac00a804d05f2))) (q (q (w 0xc00e850119a2 0x2f32009c0570002 0xcc40098bdd0022 0x184405180f7134e) (w 0x25c4d0800f0c26 0x15c66881ab002a 0xc002820f043a 0x16000801d0a02)) (q (w 0x6ac30880a31041 0x400e850119a2 0x14001861300ae 0x3a009c025000b) (w 0x561988ba30126 0x7430580130082 0xc000800501aa 0x4c02088208027)))) (q (q (q (w 0xc00286130c22 0x269c22c800a800b 0x3c03b803d1422 0xec03b82f90dba) (w 0x144022808300de 0x4e0028001005e 0x112008c0110525 0xdfc4e781ab00be)) (q (w 0x1a3c1a08c74802f 0x17c42238a250d72 0x1942bc836b0ba2 0x2fa41b983d1043a) (w 0x37404e89cf0a86 0x4cc308804905f2 0x47c309812f01a2 0x1c9414440198c16))) (q (q (w 0x6b401e8bdd08b2 0x11200ec215042e 0x1404787802381ba 0xc00b800f0032) (w 0x5e00980050002 0x1bb200ccd6f0261 0x643e083f101b2 0x85400781ad13fe)) (q (w 0x12461589c714f6 0x8ec03b806f007a 0x4bc06886110662 0xc305861301ae) (w 0x5c00980050002 0x2d941bf8f5a8027 0x2f3200cc5010002 0x464d38bdd0022)))))) (q (q (q (q (q (w 0x27fc11d8c2b0039 0x182c3098051008a 0x6ac00c800f001a 0x400185011e1e) (w 0x5c0098611000a 0x4e002810b0006 0x266474a8e7917b5 0x4ac14d8649056e)) (q (w 0xf40d689ff005a 0x282400783a1042a 0x67c4e4800d0402 0xcdc03680671746) (w 0x10403980250c22 0x4001860b0c26 0x5e00980d5000a 0x3a00cc0410025))) (q (q (w 0x9400c8ba30022 0x4001860b002e 0x312c0db40118026 0x12429182b70be2) (w 0x184c0748215007a 0x5e3058611138e 0x3a7c2918bb30141 0x4f402486c700fe)) (q (w 0x184c08f821d0472 0x663058611138e 0x111c1db80170f1d 0x148c15b85f113d6) (w 0x6407482150092 0x271c0368ba3001e 0x21c30882f904f2 0x47c30980f5019e)))) (q (q (q (w 0x1400080030c16 0x1040d281a101aa 0x540098011004a 0xc3058041004a) (w 0x4600980d50002 0x3134099805b0355 0x35c03786110836 0x12409b40138c26)) (q (w 0x184c410400d801a 0x140478780230c22 0xc00280110026 0x10441440138002) (w 0xc00880158c26 0x54002810b0026 0x862002c0030022 0x2532008c0490462))) (q (q (w 0x8642d5821d0b5e 0x10dc01e83e90912 0x4e31486b716f6 0x3b4c1f484891119) (w 0xd0410e8219007a 0x4e009868d0e36 0x19244228dcb0cb5 0x4c0478aa10af6)) (q (w 0xabc5e684590332 0x184c30889a717ba 0xdfc018800f05f2 0xdcc0da860b06f6) (w 0x140928003139e 0x45400f83370002 0x6ac00286130c16 0x14035800300ae))))) (q (q (q (q (w 0x2f6c22d8a968027 0x2bdc2f289ff019a 0x19c03e8027031a 0x2cc007806d00ea) (w 0x184c308837f0022 0xcc0da806101aa 0x273c1b98005024a 0x15c0d580010006)) (q (w 0x10419b40118026 0x184c305801f0086 0x17c05940158006 0xadc4f5800a802f) (w 0x19c0138af713fe 0xd4504803d00ea 0x494309861105f2 0x1400b819f01aa))) (q (q (w 0x40018ba300da 0x1400680150132 0x184402380110026 0x1409280030c26) (w 0x26e409e400b8002 0x122c4a886c70f22 0x17c410e84470142 0x149c29083a10432)) (q (w 0x184c02483d707aa 0xbe404283e90b8e 0x271c004800f016e 0x1c308849f080a) (w 0x14005807b0342 0x3600080030c16 0x27fc4f581c51799 0x344e3818d0f7e)))) (q (q (q (w 0x182c004840500e2 0xfa409286130c22 0x2dc13c8085093e 0x1ec0d080070662) (w 0x400280030016 0x14001800b01b6 0x93400d80ba800f 0x94c2e38007012a)) (q (w 0x184430981250016 0x160018001000a 0x35c06880911855 0x2a410a80550242) (w 0x54401480c70c16 0xc0dc8c57057a 0x412001c0050002 0x4002800300da))) (q (q (w 0x8bc02582188007 0x402b81ab036a 0x3c2002c02f0006 0x400281a50232) (w 0x22430b40058006 0x15c08c80050226 0x16e2003c0030002 0x45400380c30c02)) (q (w 0x402b8119003e 0x112002c0050006 0x174003c04b1412 0x40018005022e) (w 0x16aa002c00500d6 0x94c05b827b09c6 0x140d081a50232 0xa002c0030002))))))) (q (q (q (w 0xdc0024009806e 0x2400340058006 0xc08b805d00ae 0x252c42240078002) (w 0xabc0cc857b179a 0x8401882f90b5e 0x22c2d5818f043a 0xdec075821900de)) (q (w 0x12c4a1898f09c6 0x40da80031826 0x45419b87050582 0x182c0d589cf1826) (w 0x49400286130c22 0x15c0018001000e 0x4271849e8003 0x1ac0018007000a))) (w 0x18037000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h40 h55 h59 h61 h67 h69 h73 h87 h95 h103 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4076,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1113 82),(R u73 Z2103 73),(R u128 Z3216 128)⟩,⟨⟨(R u73 Z486 73),Z4166,(R u73 Z486 73),(R u73 Z486 73)⟩,Z1341,Z2270,Z3595⟩,⟨Z678,Z1504,(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨Z818,(R (R Z1796 u67 67) u97 97),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3960⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4118,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1197,(R u98 Z2157 98),Z3325⟩,⟨(R u73 Z539 73),Z1399,(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z722,Z1536,Z2623,Z3895⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2938 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨Z305,Z4134,Z305,Z305⟩,Z1242,(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨Z600,Z1426,Z2357,Z3735⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2681,Z3917⟩,⟨(R u18 Z974 18),(R u34 Z1924 34),Z2991,Z4040⟩⟩,⟨⟨⟨(R Z404 u104 104),Z4150,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1290 18),Z2242,Z3506⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2380,Z3774⟩,⟨Z796,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨(R u87 Z1053 87),(R u40 Z2029 40),(R Z3097 u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2117,(R Z3228 u125 125)⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2283,Z3615⟩,⟨Z702,Z1510,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z822,(R u34 Z1802 34),(R u55 (R u40 Z2865 40) 55),Z3966⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4122,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1205 u23 23),(R u98 Z2163 98),Z3337⟩,⟨Z548,Z1404,Z2332,Z3690⟩,⟨(R (R Z747 u31 31) u47 47),Z1542,(R (R Z2641 u119 119) u123 123),Z3902⟩,⟨(R u82 Z914 82),Z1886,(R (R Z2960 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u103 (R u87 Z336 87) 103),Z4138,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,Z1262,Z2224,Z3462⟩,⟨Z612,Z1430,Z2362,Z3745⟩,⟨Z784,Z1646,(R u55 Z2703 55),Z3924⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2997,Z4044⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4154 u120 120),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u18 Z1303 18),Z2252,Z3553⟩,⟨Z647,Z1479,(R u40 Z2453 40),Z3816⟩,⟨Z806,(R u98 Z1737 98),Z2762,Z3945⟩,⟨Z1076,Z2064,(R u128 Z3114 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4095 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1161 87),(R u34 Z2131 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z518,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z713,Z1527,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R u40 Z2875 40),Z3972⟩⟩,⟨⟨⟨Z262,Z4126,Z262,Z262⟩,(R u87 Z1214 87),(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨(R Z563 u67 67),Z1412,Z2338,Z3716⟩,⟨(R Z772 u111 111),Z1549,(R (R Z2646 u119 119) u123 123),Z3908⟩,⟨(R Z940 u23 23),(R u40 (R u34 Z1906 34) 40),Z2966,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z380,Z4142,Z380,Z380⟩,Z1268,Z2230,Z3488⟩,⟨Z616,Z1439,Z2367,Z3759⟩,⟨Z788,(R u128 Z1650 128),(R u55 Z2713 55),Z3930⟩,⟨(R u82 Z1008 82),(R u103 Z1997 103),Z3016,Z4048⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R Z4158 u120 120),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u82 Z1323 82),Z2257,Z3575⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3833⟩,⟨Z810,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,Z3951⟩,⟨(R u18 Z1083 18),Z2076,(R Z3121 u123 123),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4114,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2145 98),Z3317⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3637⟩,⟨Z718,Z1532,(R u55 Z2606 55),Z3876⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),Z2932,Z3976⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4130,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1234 u120 120),Z2198,Z3432⟩,⟨Z590,Z1421,Z2345,Z3724⟩,⟨(R (R Z776 u95 95) u111 111),Z1606,Z2656,Z3913⟩,⟨(R u87 Z961 87),(R u40 (R u34 Z1916 34) 40),Z2977,Z4034⟩⟩,⟨⟨⟨Z400,(R Z4146 u120 120),Z400,Z400⟩,(R u73 Z1277 73),Z2235,Z3496⟩,⟨Z622,Z1446,Z2371,Z3764⟩,⟨Z792,(R u34 (R u1 Z1663 1) 34),Z2745,Z3935⟩,⟨(R u82 Z1012 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4054⟩⟩,⟨⟨⟨(R u73 Z455 73),(R Z4162 u120 120),(R u73 Z455 73),(R u73 Z455 73)⟩,(R u82 Z1331 82),Z2265,Z3585⟩,⟨(R u73 Z663 73),Z1500,Z2513,Z3841⟩,⟨Z814,(R u103 Z1777 103),(R Z2805 u120 120),Z3956⟩,⟨(R u82 Z1103 82),Z2096,(R (R Z3200 u61 61) u64 64),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4077,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1114 82),(R u73 Z2106 73),(R u128 Z3218 128)⟩,⟨⟨(R u73 Z489 73),Z4167,(R u73 Z489 73),(R u73 Z489 73)⟩,(R (R Z1363 u31 31) u59 59),Z2274,Z3596⟩,⟨Z690,Z1507,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z819,Z1799,(R u55 Z2860 55),Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1199,(R u98 Z2158 98),Z3327⟩,⟨(R u73 Z541 73),Z1400,Z2329,Z3661⟩,⟨Z723,Z1538,Z2624,Z3896⟩,⟨(R u82 Z909 82),(R Z1875 u39 39),Z2946,Z3983⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4135,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1248,(R (R Z2221 u111 111) u123 123),Z3456⟩,⟨Z605,Z1427,Z2358,Z3737⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),Z2682,Z3918⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z2992,Z4041⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4151,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1297 18),Z2245,Z3521⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2381,Z3784⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨Z1058,(R u40 Z2031 40),(R u128 Z3108 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R u34 Z2122 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z498,Z1369,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z703,Z1513,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨Z825,(R u40 (R u34 Z1810 34) 40),(R u55 Z2866 55),Z3967⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4123,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1210 87),Z2166,Z3339⟩,⟨(R u73 Z550 73),Z1406,Z2333,Z3691⟩,⟨(R (R Z748 u31 31) u47 47),Z1545,(R (R Z2642 u119 119) u123 123),Z3903⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u103 Z1892 103),(R (R Z2961 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨(R u103 (R u87 Z346 87) 103),Z4139,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,(R u73 Z1264 73),Z2226,Z3463⟩,⟨Z613,Z1432,Z2363,Z3746⟩,⟨Z785,(R u128 Z1647 128),(R u55 Z2704 55),Z3925⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),Z2998,Z4045⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4155,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u18 Z1306 18),Z2253,Z3560⟩,⟨Z648,Z1481,(R (R Z2458 u47 47) u64 64),Z3817⟩,⟨Z807,(R u98 Z1739 98),Z2767,Z3946⟩,⟨(R u18 Z1077 18),Z2065,(R u128 Z3115 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1167 87),(R u34 Z2132 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),Z2307,Z3632⟩,⟨Z714,Z1528,Z2594,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2912,Z3973⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R u87 Z1216 87),(R (R Z2193 u47 47) u59 59),Z3417⟩,⟨Z565,Z1413,Z2339,Z3718⟩,⟨(R (R Z773 u95 95) u111 111),Z1550,Z2647,Z3909⟩,⟨(R u87 Z948 87),(R u34 Z1910 34),Z2968,Z4011⟩⟩,⟨⟨⟨Z382,Z4143,Z382,Z382⟩,(R u73 Z1271 73),Z2231,Z3489⟩,⟨Z617,Z1440,Z2368,Z3760⟩,⟨Z789,(R u128 Z1651 128),(R u55 Z2716 55),Z3931⟩,⟨(R u82 Z1009 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3017,Z4049⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4159,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u82 Z1325 82),Z2258,Z3578⟩,⟨(R u73 Z656 73),(R (R Z1496 u95 95) u125 125),(R (R Z2483 u104 104) u111 111),Z3835⟩,⟨Z811,Z1746,Z2787,Z3952⟩,⟨(R u18 Z1088 18),(R Z2088 u9 9),Z3177,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4115,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2148 98),Z3318⟩,⟨Z531,Z1394,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z719,Z1533,(R u55 Z2607 55),Z3878⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4131,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1235,Z2211,Z3437⟩,⟨Z593,Z1423,Z2351,Z3726⟩,⟨Z777,Z1617,Z2664,(R Z3914 u120 120)⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 (R u34 Z1917 34) 40),Z2978,Z4035⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4147,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u73 Z1280 73),Z2236,Z3498⟩,⟨Z628,Z1447,Z2374,Z3765⟩,⟨Z793,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3936 u120 120)⟩,⟨Z1023,(R u40 Z2025 40),(R (R Z3093 u59 59) u64 64),Z4055⟩⟩,⟨⟨⟨Z459,(R Z4163 u120 120),Z459,Z459⟩,(R u82 Z1332 82),Z2267,Z3589⟩,⟨(R Z668 u69 69),Z1501,Z2525,Z3847⟩,⟨Z815,(R u103 Z1778 103),(R u63 (R u55 Z2808 55) 63),(R Z3957 u120 120)⟩,⟨(R u82 Z1107 82),(R u73 Z2097 73),(R (R Z3201 u61 61) u64 64),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4078,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),(R u73 Z2109 73),(R u128 Z3219 128)⟩,⟨(R u73 Z491 73),(R (R Z1364 u31 31) u59 59),Z2275,Z3613⟩,⟨Z694,Z1508,(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨Z820,(R u40 (R u34 Z1800 34) 40),(R u55 (R u40 Z2862 40) 55),Z3964⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4120 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1200,(R u98 Z2160 98),Z3328⟩,⟨(R u73 Z542 73),Z1401,Z2330,Z3666⟩,⟨Z724,Z1540,Z2630,Z3897⟩,⟨(R u82 Z910 82),(R u103 Z1880 103),Z2947,Z3985⟩⟩,⟨⟨⟨(R u87 Z334 87),Z4136,(R u87 Z334 87),(R u87 Z334 87)⟩,(R Z1259 u9 9),(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨Z606,Z1428,Z2359,Z3739⟩,⟨Z782,(R Z1632 u64 64),(R Z2699 u120 120),Z3919⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),Z2994,Z4042⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4152,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u18 Z1299 18),Z2247,Z3525⟩,⟨(R Z643 u9 9),(R (R Z1473 u31 31) u61 61),Z2435,Z3799⟩,⟨Z804,(R u98 Z1735 98),Z2753,Z3941⟩,⟨(R u87 Z1064 87),(R u40 (R Z2032 u39 39) 40),(R u128 Z3109 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1156 87),(R u34 Z2125 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z512,Z1370,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z705,Z1515,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z827,(R u40 (R u34 Z1811 34) 40),(R u55 (R u40 Z2869 40) 55),Z3970⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4124,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1211 87),Z2170,Z3341⟩,⟨(R u73 Z551 73),Z1407,Z2335,Z3697⟩,⟨(R (R Z749 u31 31) u47 47),Z1546,(R Z2643 u119 119),Z3904⟩,⟨Z917,(R (R Z1903 u69 69) u97 97),(R (R Z2964 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨Z353,Z4140,Z353,Z353⟩,Z1265,Z2228,Z3465⟩,⟨Z614,Z1436,Z2364,Z3756⟩,⟨Z786,(R u128 Z1648 128),Z2710,Z3926⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3001,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4156,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u82 Z1316 82),Z2254,Z3572⟩,⟨(R u73 Z650 73),Z1490,(R u128 Z2473 128),Z3821⟩,⟨Z808,(R u98 Z1740 98),Z2768,Z3947⟩,⟨(R u18 Z1081 18),Z2067,(R u128 Z3116 128),Z4064⟩⟩⟩,⟨⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2135 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),Z2311,Z3633⟩,⟨Z715,Z1529,(R u55 Z2600 55),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2921,Z3974⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,Z1222,(R (R Z2195 u47 47) u59 59),Z3418⟩,⟨Z572,Z1414,Z2341,Z3719⟩,⟨(R (R Z774 u95 95) u111 111),Z1551,Z2652,Z3911⟩,⟨(R u87 Z950 87),(R u34 Z1911 34),Z2971,Z4013⟩⟩,⟨⟨⟨Z385,Z4144,Z385,Z385⟩,(R u73 Z1273 73),Z2232,Z3491⟩,⟨Z618,Z1442,Z2369,Z3762⟩,⟨Z790,(R u128 Z1652 128),Z2733,Z3933⟩,⟨(R u82 Z1010 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3071,Z4050⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4160,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u82 Z1328 82),Z2259,Z3579⟩,⟨(R u73 Z657 73),(R (R Z1497 u95 95) u125 125),Z2488,Z3837⟩,⟨Z812,Z1754,Z2788,Z3954⟩,⟨(R u18 Z1089 18),Z2093,(R (R Z3198 u61 61) u64 64),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4116,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1182,(R u98 Z2151 98),Z3319⟩,⟨Z532,Z1395,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z720,Z1534,(R u55 Z2613 55),Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨Z594,Z1424,Z2355,Z3732⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),Z2665,Z3915⟩,⟨Z970,(R u40 (R u34 Z1918 34) 40),Z2989,Z4036⟩⟩,⟨⟨⟨(R Z402 u104 104),Z4148,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1283 u81 81),Z2240,Z3500⟩,⟨Z632,Z1453,Z2375,Z3771⟩,⟨Z794,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R Z1046 u23 23),(R u40 Z2026 40),(R (R Z3094 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z4164 u120 120),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u82 Z1334 82),Z2268,Z3591⟩,⟨Z671,Z1502,(R (R Z2537 u81 81) u97 97),Z3848⟩,⟨Z816,Z1780,(R u63 (R u55 Z2811 55) 63),Z3958⟩,⟨(R u82 Z1108 82),(R u73 Z2100 73),(R u128 Z3214 128),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1119 82),(R Z2111 u97 97),Z3222⟩,⟨(R u73 Z492 73),(R (R Z1366 u31 31) u59 59),Z2276,Z3614⟩,⟨Z695,Z1509,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z821,(R u34 Z1801 34),(R u55 Z2863 55),Z3965⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4121,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1202,(R u98 Z2161 98),Z3333⟩,⟨Z545,Z1403,Z2331,Z3670⟩,⟨Z725,Z1541,Z2636,Z3901⟩,⟨(R u82 Z912 82),(R u103 Z1881 103),(R (R Z2959 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨(R u103 Z335 103),(R Z4137 u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1260 u9 9),Z2223,Z3460⟩,⟨Z611,Z1429,Z2361,Z3741⟩,⟨Z783,(R u128 Z1645 128),Z2700,Z3923⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z2995,Z4043⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4153,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u18 Z1302 18),Z2250,Z3546⟩,⟨(R u73 Z645 73),Z1478,(R u40 Z2446 40),Z3813⟩,⟨Z805,(R u98 Z1736 98),Z2755,Z3944⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 (R Z2034 u39 39) 40),(R u128 Z3110 128),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1158 87),(R u34 Z2128 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z517,Z1375,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z706,Z1516,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z829,(R u40 (R u34 Z1812 34) 40),Z2872,Z3971⟩⟩,⟨⟨⟨Z249,Z4125,Z249,Z249⟩,(R u87 Z1213 87),Z2174,Z3385⟩,⟨(R u73 Z554 73),Z1411,Z2337,Z3706⟩,⟨(R (R Z750 u31 31) u47 47),Z1548,(R (R Z2645 u119 119) u123 123),Z3907⟩,⟨Z926,Z1905,Z2965,Z4007⟩⟩,⟨⟨⟨(R u40 Z372 40),Z4141,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u73 Z1267 73),Z2229,Z3467⟩,⟨Z615,Z1437,Z2365,Z3758⟩,⟨Z787,Z1649,(R u55 Z2712 55),Z3929⟩,⟨(R u82 Z1007 82),(R Z1955 u104 104),Z3012,Z4047⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4157,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u82 Z1319 82),Z2256,Z3574⟩,⟨(R u73 Z651 73),(R Z1494 u95 95),(R u128 Z2477 128),Z3823⟩,⟨Z809,(R u98 Z1742 98),Z2773,Z3950⟩,⟨(R u18 Z1082 18),Z2070,Z3117,Z4065⟩⟩⟩,⟨⟨⟨⟨Z185,Z4101,Z185,Z185⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2137 34),(R u128 (R Z3316 u120 120) 128)⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z717,Z1530,(R u55 Z2601 55),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2922,Z3975⟩⟩,⟨⟨⟨Z293,(R Z4129 u120 120),Z293,Z293⟩,Z1225,(R (R Z2196 u47 47) u59 59),Z3430⟩,⟨Z588,Z1420,Z2343,Z3722⟩,⟨(R (R Z775 u95 95) u111 111),Z1552,Z2655,Z3912⟩,⟨Z952,(R u34 Z1912 34),Z2972,Z4015⟩⟩,⟨⟨⟨Z391,(R Z4145 u120 120),Z391,Z391⟩,Z1274,Z2233,Z3495⟩,⟨Z621,Z1444,Z2370,Z3763⟩,⟨Z791,(R Z1653 u95 95),Z2736,Z3934⟩,⟨(R u82 Z1011 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3087,Z4051⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4161,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u82 Z1329 82),Z2262,Z3582⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),Z2511,Z3840⟩,⟨Z813,(R Z1769 u39 39),Z2789,Z3955⟩,⟨(R u18 Z1094 18),(R u73 Z2094 73),(R (R Z3199 u61 61) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4117,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1196,(R u98 Z2154 98),Z3321⟩,⟨(R Z534 u9 9),Z1398,(R Z2327 u125 125),Z3644⟩,⟨Z721,Z1535,(R Z2618 u59 59),Z3881⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨Z302,Z4133,Z302,Z302⟩,Z1239,(R Z2218 u111 111),Z3445⟩,⟨Z599,Z1425,Z2356,Z3733⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2670,Z3916⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z2990,Z4039⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4149,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1288,Z2241,Z3505⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),Z2376,Z3773⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3938⟩,⟨(R u87 Z1051 87),(R u40 Z2028 40),(R (R Z3096 u59 59) u64 64),Z4057⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4165,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1337,Z2269,Z3593⟩,⟨Z675,Z1503,(R (R Z2538 u81 81) u97 97),Z3849⟩,⟨Z817,(R u103 Z1789 103),(R u63 (R u55 Z2817 55) 63),Z3959⟩,⟨(R u82 Z1109 82),Z2102,(R u128 Z3215 128),(R Z4075 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
