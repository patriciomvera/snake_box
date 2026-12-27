import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2209542 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044931) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 1794139) (lf 3490079)) (node (lf 113259362508934) (lf 7852236853) (lf 133606435250403) (lf 3342675)) (node (lf 84122774184073) (lf 12685090993) (lf 16980517101) (lf 3424633)) (node (lf 6509830169) (lf 114363102478534) (lf 1693423836756508728) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 14362124374) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 53332555817045) (lf 3506479)) (node (lf 7674638256168252850312) (lf 170428060811302) (lf 127558852821190) (lf 3440993)) (node (lf 50029725442067) (lf 98531217821732469624815622) (lf 13577380161131920359472) (lf 3473791)) (node (lf 1335331) (lf 15101206735) (lf 14020102025498824769596) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 26941189365777) (lf 139103053766813) (lf 3473723)) (node (lf 12013756563) (lf 1116994424494424216) (lf 132506789404841) (lf 3211625)) (node (lf 119857170497674) (lf 58829979607051) (lf 134706483716275) (lf 9664503824)) (node (lf 1482925) (lf 63227757748243) (lf 8658034801) (lf 16912769148))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 7717953587) (lf 1843297) (lf 3162443)) (node (lf 5838659603) (lf 11658900734477227950124) (lf 129758144315562) (lf 3457393)) (node (lf 8117414157133615939732) (lf 1663117) (lf 112434676557187076642734132) (lf 123155503644696)) (node (lf 7046766631) (lf 1540282755446358086) (lf 3424519) (lf 14362001466)))) (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 12765570287955625001034) (lf 3227941)) (node (lf 44533509398537) (lf 16443154611) (lf 827491) (lf 3473751)) (node (lf 10268893321) (lf 614467) (lf 1974385) (lf 3539321)) (node (lf 53328528744465) (lf 113813011087502) (lf 16712016057) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 133055269191766) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 51133398294557) (lf 3326257)) (node (lf 5570224147) (lf 1515577) (lf 1908841) (lf 3539297)) (node (lf 3959644179) (lf 127008023044231) (lf 132506990739632) (lf 3309953)) (node (lf 811043) (lf 123709085573265) (lf 139104664527037) (lf 1335397))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 62125695688721) (lf 16980353181) (lf 3277117)) (node (lf 15944596496403) (lf 32439015923739) (lf 131957033582760) (lf 3391851)) (node (lf 85837127537679366701088780) (lf 15772278987) (lf 1099011914909499570) (lf 133050571571216)) (node (lf 56628003282983) (lf 102158438020455122562727954) (lf 3162371) (lf 14362001454))) (node (node (node (lf 9731940491) (lf 138554169589866) (lf 9731940491) (lf 9731940491)) (lf 7717937171) (lf 12987084341976450695200) (lf 3359055)) (node (lf 712727) (lf 12684992669) (lf 68727060930667) (lf 3359091)) (node (lf 2214813719) (lf 1941725) (lf 139104933028021) (lf 131951596797976)) (node (lf 11879653543) (lf 14430134471) (lf 3457297) (lf 15435874362)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 94569476931722) (lf 121510733439179) (lf 3162411)) (node (lf 10035389090458612408328) (lf 12685058197) (lf 1892455) (lf 3391835)) (node (lf 12416393353) (lf 1630279) (lf 70926084186193) (lf 3391869)) (node (lf 123705863938201) (lf 44535523123217) (lf 70926889492541) (lf 376867))) (node (node (node (lf 40133852274697) (lf 14630559834) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 68725987057693) (lf 3408183)) (node (lf 82814444134824463330082835) (lf 8120639529) (lf 66527500755017) (lf 3342691)) (node (lf 6107389979) (lf 126458200121478) (lf 1990771) (lf 10939924496)) (node (lf 1859747) (lf 16174948497) (lf 139104597278908) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 16107044965) (lf 11476787339) (lf 11476787339)) (lf 16174686381) (lf 6510338127) (lf 3178821)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 59930564976683) (lf 3539307)) (node (lf 86322065875085) (lf 15772246155) (lf 66528306159701) (lf 10200834072)) (node (lf 6912532487) (lf 133605361344659) (lf 3293443) (lf 15435874350))) (node (node (node (lf 10537279629) (lf 136355683172466) (lf 10537279629) (lf 10537279629)) (lf 133052988022946) (lf 15101304993) (lf 3490127)) (node (lf 117657945956498) (lf 139100905906333) (lf 13429788191944845590572) (lf 3539315)) (node (lf 157236471267354) (lf 1695823) (lf 138555110105268) (lf 10469269532)) (node (lf 11879653513) (lf 16711950551) (lf 3375389) (lf 16643981370)))) (node (node (node (node (lf 4765048839) (lf 136353267253326) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 120960977617050) (lf 3359023)) (node (lf 114910844559497) (lf 3825623079) (lf 1612345848116297766) (lf 3244381)) (node (lf 1946378251) (lf 47834057990151) (lf 70926083956785) (lf 3359103)) (node (lf 10805780625) (lf 62128917192777) (lf 68727329235005) (lf 13825064995))) (node (node (node (lf 92368641532038) (lf 133055537627226) (lf 92368641532038) (lf 92368641532038)) (lf 166029477404714) (lf 139103322218715) (lf 3522871)) (node (lf 14161191059) (lf 16711622837) (lf 108807456308923179341512744) (lf 3457383)) (node (lf 120407060603019) (lf 1663051) (lf 1666395641519816754) (lf 113259361976336)) (node (lf 1417379) (lf 63227757764691) (lf 25636634718) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 16174686353) (lf 778331) (lf 3293509)) (node (lf 204823) (lf 33539064438813) (lf 1630361895557480490) (lf 3342701)) (node (lf 121508719730837) (lf 129207314768011) (lf 68727597867093) (lf 10201096216)) (node (lf 126455045701766) (lf 6241820755) (lf 3482023) (lf 16643981358))) (node (node (lf 113809185431691) (lf 4094074931) (lf 63229100089443) (lf 3244369)) (node (lf 31338296188951) (lf 1548449) (lf 132507057873069) (lf 3342709)) (node (lf 2214830105) (lf 1504253957957607498) (lf 1693423836756607080) (lf 10469531676)) (node (lf 15637749897) (lf 16644833494) (lf 3359007) (lf 14630469699))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 51133398278219) (lf 3522847)) (node (lf 113259295359110) (lf 93091568025198314593337364) (lf 128658297348258) (lf 3359063)) (node (lf 101715094462613) (lf 12685025441) (lf 139104396091565) (lf 3449251)) (node (lf 6509830161) (lf 936862535504150670) (lf 16712114409) (lf 10469810204))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 68725987057755) (lf 3522863)) (node (lf 7674638256168252833928) (lf 170428060811286) (lf 127558852821158) (lf 3473761)) (node (lf 32437539397643) (lf 127008023109831) (lf 132507057856689) (lf 3506559)) (node (lf 319523) (lf 16174948559) (lf 14020102025498287898684) (lf 14631067738))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 62125695688749) (lf 16980386013) (lf 3506491)) (node (lf 14161240211) (lf 33539064487979) (lf 136904835915945) (lf 3309929)) (node (lf 1286173) (lf 12175256455500754599946) (lf 134156727894226) (lf 126453501706256)) (node (lf 98967590600866) (lf 63228026183699) (lf 8658034785) (lf 475182))) (node (node (node (lf 1206988890464952330) (lf 131957099724906) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 63225878454323) (lf 53332555735073) (lf 3244363)) (node (lf 5838659603) (lf 11658900734476825231388) (lf 1062978719843958954) (lf 3482023)) (node (lf 8117414157133615939724) (lf 1810641) (lf 139104933028083) (lf 10201374744)) (node (lf 3825606697) (lf 1540282755446358038) (lf 3391755) (lf 14630469690)))) (node (node (node (node (lf 1335435) (lf 119860592590926) (lf 1335435) (lf 1335435)) (lf 58827831861259) (lf 12765570287955625000986) (lf 3260709)) (node (lf 10035244966473436856328) (lf 12685090997) (lf 860261) (lf 3490135)) (node (lf 101715094446217) (lf 680003) (lf 70926084186217) (lf 3187075)) (node (lf 10625756950164750401552) (lf 1712209) (lf 136905574121656) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 68725718605853) (lf 3162419)) (node (lf 3422773267) (lf 3825639449) (lf 66528037642343) (lf 3162467)) (node (lf 6107127827) (lf 126458200178887) (lf 132506990543024) (lf 83572547584016)) (node (lf 1368227) (lf 132505178595473) (lf 139104664395965) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 11215841098488869093392) (lf 1135030266232520860) (lf 3309885)) (node (lf 29139004497941) (lf 1414163272303001642) (lf 136355080093864) (lf 3441003)) (node (lf 85837127663781805736280084) (lf 13893197963) (lf 133605831098546) (lf 136349106503696)) (node (lf 6912548903) (lf 133605361377491) (lf 3187075) (lf 14630469678))) (node (node (node (lf 95118293049483) (lf 133057014022256) (lf 95118293049483) (lf 95118293049483)) (lf 92487031319405306755432466) (lf 106390194929471084095471648) (lf 3408207)) (node (lf 118207768879251) (lf 16980091053) (lf 62129722712109) (lf 3391859)) (node (lf 157232310468630) (lf 1810573) (lf 138555110105330) (lf 133051108442136)) (node (lf 12416524455) (lf 14430134423) (lf 3424531) (lf 15704342586)))) (node (node (node (node (lf 4764803079) (lf 128656685744206) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 120410684874907) (lf 3244331)) (node (lf 97316511015053) (lf 16443220149) (lf 57731273482311) (lf 3473755)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 70926084186161) (lf 3416479)) (node (lf 10805813393) (lf 62128917192783) (lf 70926889361469) (lf 1335342))) (node (node (node (lf 84122371432583) (lf 126458467762266) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 68725718556701) (lf 3424567)) (node (lf 10134659219) (lf 8120639513) (lf 66527500754985) (lf 3359079)) (node (lf 50031738707979) (lf 5436416071) (lf 64329148555347) (lf 9664053264)) (node (lf 434217) (lf 132506252353681) (lf 139104060407996) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 794719) (lf 3195205)) (node (lf 98966248267922) (lf 1548349) (lf 1630362445917470794) (lf 3178861)) (node (lf 103914386186389) (lf 129207314800843) (lf 66528306159669) (lf 10939990040)) (node (lf 127004935774343) (lf 119861130453138) (lf 3326211) (lf 15704342574))) (node (node (node (lf 11611021453) (lf 138554706460786) (lf 11611021453) (lf 11611021453)) (lf 133052920774802) (lf 15101206689) (lf 3539279)) (node (lf 117657945956486) (lf 1135011022027194524) (lf 13429788193594314358828) (lf 3228021)) (node (lf 157236471267350) (lf 44535523139655) (lf 2039929) (lf 10940022812)) (node (lf 15637815465) (lf 15101255833) (lf 3391773) (lf 16912449594)))) (node (node (node (node (lf 9666409167489918369799) (lf 138552290541646) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 4094042157) (lf 120960977551514) (lf 3408175)) (node (lf 6493974569610265067656) (lf 3825623063) (lf 1612345848116068390) (lf 3318163)) (node (lf 3959660571) (lf 56630151012359) (lf 13577380161132188991568) (lf 3383707)) (node (lf 123705863905425) (lf 62127843385361) (lf 68726792364093) (lf 13825761358))) (node (node (node (lf 92369178402950) (lf 136354072559706) (lf 92369178402950) (lf 92369178402950)) (lf 166029477404710) (lf 123709890977949) (lf 3359035)) (node (lf 10403111059) (lf 12416524441) (lf 108807751456828358694338600) (lf 3506535)) (node (lf 85772310036618) (lf 58829979639883) (lf 1666395641519685682) (lf 117657408552976)) (node (lf 1482915) (lf 63228026200147) (lf 8658067577) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 131956831289446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961228892078224) (lf 6376054863) (lf 3342661)) (node (lf 5838675991) (lf 68723570860077) (lf 130307900334283) (lf 3285391)) (node (lf 121508719730829) (lf 1712331) (lf 68727597867061) (lf 113259898847256)) (node (lf 1384489) (lf 7852433491) (lf 3514795) (lf 16912449582))) (node (node (lf 113809185431687) (lf 7852171315) (lf 106993846205060452603936802) (lf 3293521)) (node (lf 10330320810210796666888) (lf 1515697) (lf 16980484331) (lf 3252619)) (node (lf 2214830097) (lf 1504253957957607494) (lf 13872528070710125199416) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 15034138776) (lf 3408159) (lf 15033172035))))) (node (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 51133398212635) (lf 3178785)) (node (lf 1187857) (lf 12416622771) (lf 133056343859362) (lf 3408215)) (node (lf 10268893333) (lf 103366442483872) (lf 16175177901) (lf 3473785)) (node (lf 18143888220177) (lf 114363102478478) (lf 136905641238713) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 53332555816989) (lf 3178801)) (node (lf 1204243) (lf 170428060712982) (lf 127558852591782) (lf 3490145)) (node (lf 50029725442059) (lf 118211393151111) (lf 132506789224625) (lf 3539327)) (node (lf 352291) (lf 14027448465) (lf 14020088509751603462204) (lf 15033172003))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 26941189333009) (lf 15101304989) (lf 3522875)) (node (lf 14161436819) (lf 33539064487963) (lf 136905372803241) (lf 3342697)) (node (lf 33537319477275) (lf 12175328519691862294538) (lf 134156727894194) (lf 128652524994576)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 8657969249) (lf 548910))) (node (node (node (lf 1206988891270258698) (lf 133056611369066) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 3959840787) (lf 12987084341976450695248) (lf 3293515)) (node (lf 188423) (lf 12685058205) (lf 129207784521898) (lf 3506545)) (node (lf 8117414155484147122316) (lf 1941713) (lf 136905641320629) (lf 126454038577176)) (node (lf 7046832169) (lf 1540282755446259734) (lf 3244301) (lf 15033172026)))) (node (node (node (node (lf 1335443) (lf 123159127523406) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 12765570287955624935450) (lf 3309861)) (node (lf 10035389090457605734408) (lf 12416622741) (lf 893029) (lf 3539287)) (node (lf 10268876937) (lf 811075) (lf 62129722695761) (lf 3219847)) (node (lf 88521223381137) (lf 53331750412361) (lf 2072701) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 68725987057749) (lf 3424565)) (node (lf 5570256915) (lf 8120639541) (lf 62129454243913) (lf 3228003)) (node (lf 3959644171) (lf 117661570228358) (lf 132506722107568) (lf 85771570872336)) (node (lf 1400995) (lf 16175079633) (lf 139104597410012) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 11216124826914660876304) (lf 6510338139) (lf 3350935)) (node (lf 46731190542357) (lf 1414163272303001626) (lf 136355549880488) (lf 3457387)) (node (lf 85837127663781805736280076) (lf 15772377291) (lf 2007157) (lf 138548129792016)) (node (lf 3154436103) (lf 120410953375891) (lf 3195139) (lf 15033172014))) (node (node (node (lf 10537246859) (lf 136355548954736) (lf 10537246859) (lf 10537246859)) (lf 133602810945683) (lf 12987084341976450596896) (lf 3440975)) (node (lf 118207768879239) (lf 16980091037) (lf 68726792478765) (lf 3424627)) (node (lf 1288081172622163990) (lf 1941645) (lf 136355885498548) (lf 136349643374616)) (node (lf 11342766217) (lf 14430036119) (lf 3424537) (lf 16107044922)))) (node (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 120960977617098) (lf 3309867)) (node (lf 97316511015049) (lf 16443154581) (lf 57731273482279) (lf 3490139)) (node (lf 1269787) (lf 56630151028807) (lf 70926084153393) (lf 3441021)) (node (lf 123705863938193) (lf 53331750412305) (lf 68727329366109) (lf 475171))) (node (node (node (lf 92919001325703) (lf 128657491050586) (lf 92919001325703) (lf 92919001325703)) (lf 26941189349415) (lf 12839492372788973043740) (lf 3473719)) (node (lf 10403094675) (lf 66524279021593) (lf 66528037642313) (lf 3408231)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 64329148424243) (lf 9664151568)) (node (lf 10773348927599370633250) (lf 1728595) (lf 1139544861982818492) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 16643981413) (lf 11476885643) (lf 11476885643)) (lf 11879653521) (lf 6376087639) (lf 3227973)) (node (lf 98966516703378) (lf 33539064504349) (lf 1630362445917470762) (lf 3244397)) (node (lf 103914386186381) (lf 120410416439435) (lf 68727329415253) (lf 10200924184)) (node (lf 92370185240710) (lf 133055269986450) (lf 3350935) (lf 16107044910))) (node (node (node (lf 11611119757) (lf 138555109113976) (lf 11611119757) (lf 11611119757)) (lf 1482805) (lf 123709823778976) (lf 3178833)) (node (lf 117657878806662) (lf 1548473) (lf 139104396091627) (lf 3277173)) (node (lf 157236471218198) (lf 52232104534087) (lf 70926621122617) (lf 10469359644)) (node (lf 12416524425) (lf 16711868569) (lf 3490077) (lf 13825065027)))) (node (node (node (node (lf 9597689991) (lf 119861129461846) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 120410617757850) (lf 3440943)) (node (lf 7674566190327676371080) (lf 3825524759) (lf 1612345298024710182) (lf 3375457)) (node (lf 6107144219) (lf 56630687883271) (lf 13577380161132188991536) (lf 3408255)) (node (lf 15100813465) (lf 62128917192721) (lf 14020102025498824900700) (lf 14362001443))) (node (node (node (lf 92369178460297) (lf 138553095848026) (lf 92369178460297) (lf 92369178460297)) (lf 166029410254886) (lf 16980353243) (lf 3391803)) (node (lf 12013723795) (lf 16711622825) (lf 108807751488355205353373736) (lf 3539303)) (node (lf 119857237680274) (lf 50033081278475) (lf 1666395090623021106) (lf 119856431841296)) (node (lf 1417385) (lf 63228026216531) (lf 8658067569) (lf 16644333688))) (node (node (node (lf 1155085) (lf 133056342933606) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 778327) (lf 3211591)) (node (lf 5838675991) (lf 68723570860061) (lf 129758144512202) (lf 3375473)) (node (lf 6936696433977169445004) (lf 1810635) (lf 112434528969722038816768052) (lf 117657945423896)) (node (lf 3288670247) (lf 7852499029) (lf 3547567) (lf 548922))) (node (node (lf 79174434898054) (lf 4094107701) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 10330428900450345598996) (lf 1515681) (lf 139104127639725) (lf 3375481)) (node (lf 6509830173) (lf 1504253957890457670) (lf 1693423836756607032) (lf 117658213859356)) (node (lf 1400875) (lf 16644751512) (lf 3440927) (lf 15435874371))))) (node (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 50033349713947) (lf 3178789)) (node (lf 44531361882121) (lf 12685058227) (lf 133056612294818) (lf 3424599)) (node (lf 101715094462601) (lf 581699) (lf 16980484269) (lf 3506553)) (node (lf 53328528777241) (lf 114363102445710) (lf 16712114361) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 68725718605909) (lf 3244337)) (node (lf 1812127763) (lf 170427658059798) (lf 127008761233574) (lf 3514795)) (node (lf 50031738724379) (lf 127007486173319) (lf 132506990739664) (lf 3244417)) (node (lf 417827) (lf 132506252353743) (lf 139104664527069) (lf 15033720928))) (node (node (node (lf 9814001136677395988491) (lf 133055940280416) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 62125695688745) (lf 139103322218653) (lf 3244349)) (node (lf 1220629) (lf 33539064422427) (lf 136355549880550) (lf 3359083)) (node (lf 85835946946058649289785356) (lf 14698537163) (lf 134156727763122) (lf 131951059927056)) (node (lf 3154452519) (lf 102158438002440724053245970) (lf 14167680481138641338464) (lf 13825065006))) (node (node (node (lf 86321394720907) (lf 136355146301546) (lf 86321394720907) (lf 86321394720907)) (lf 7718002739) (lf 12986944728738600452128) (lf 3342667)) (node (lf 5838659591) (lf 16980091061) (lf 1941613) (lf 3539313)) (node (lf 8117414157133615890572) (lf 1712269) (lf 139104664576181) (lf 128653061865496)) (node (lf 7046897705) (lf 12617996332616565440534) (lf 3375377) (lf 827450)))) (node (node (node (node (lf 89070240874630) (lf 13825253454) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 12765570287405265141786) (lf 3326245)) (node (lf 10035389090458612408332) (lf 16443187381) (lf 958565) (lf 3359067)) (node (lf 12416393365) (lf 1459221260487163970) (lf 62129722695729) (lf 3375485)) (node (lf 10805813401) (lf 62127843434569) (lf 70926889558077) (lf 138548935098396))) (node (node (node (lf 13745036271623) (lf 123159932829786) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 53332555767837) (lf 3359031)) (node (lf 5570453523) (lf 3825541145) (lf 62129454243881) (lf 3309923)) (node (lf 6107127819) (lf 126457663250566) (lf 1085497268139327664) (lf 9663963152)) (node (lf 1466531) (lf 15101206673) (lf 139104597409980) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 15704342629) (lf 10403045515) (lf 10403045515)) (lf 11879686289) (lf 6510338135) (lf 3547567)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 1925227) (lf 3506539)) (node (lf 103914654638235) (lf 14698504331) (lf 68727597867123) (lf 85772107743256)) (node (lf 6912598055) (lf 133605092909203) (lf 3227907) (lf 827438))) (node (node (node (lf 95118293082253) (lf 138554572243056) (lf 95118293082253) (lf 95118293082253)) (lf 98968060313746) (lf 15101305041) (lf 3457359)) (node (lf 83573018345606) (lf 139100905971869) (lf 68727060930605) (lf 3506547)) (node (lf 1288081172622163990) (lf 1062970472298791052) (lf 138554908754100) (lf 138548666662936)) (node (lf 15637749927) (lf 118211594469526) (lf 3244315) (lf 16241279034)))) (node (node (node (node (lf 4764917767) (lf 133054732320846) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 990912328639266970) (lf 3326251)) (node (lf 97316510998665) (lf 9002857885867424759956) (lf 1612345848116297798) (lf 3539291)) (node (lf 1946378259) (lf 56630687948871) (lf 62129454063665) (lf 3506557)) (node (lf 15100813469) (lf 62127843434513) (lf 68727329366077) (lf 1335354))) (node (node (node (lf 92919001391241) (lf 131956025983066) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 15101305051) (lf 3506487)) (node (lf 12013707411) (lf 12416622745) (lf 66528037642281) (lf 3424615)) (node (lf 120407060603027) (lf 7047094345) (lf 1666395641519816786) (lf 9664225296)) (node (lf 1384611) (lf 50033618231379) (lf 1056863) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 16174686377) (lf 6376087631) (lf 3260741)) (node (lf 1237015) (lf 68723570860085) (lf 1630362445917274154) (lf 3309933)) (node (lf 103914386137229) (lf 129206509461643) (lf 68727329415221) (lf 10201022488)) (node (lf 126455112851618) (lf 133055538421906) (lf 3449251) (lf 16241279022))) (node (node (lf 774704907479523466) (lf 3825639475) (lf 1859683) (lf 3211601)) (node (lf 1253401) (lf 1548465) (lf 16175177963) (lf 3309941)) (node (lf 1318945) (lf 12322848423588720623686) (lf 66528306077753) (lf 10469457948)) (node (lf 15637881001) (lf 16711950489) (lf 3522845) (lf 14362001475)))) (node (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 1810525) (lf 3457327)) (node (lf 7674638256168252850316) (lf 3422871575) (lf 128108608643271) (lf 3408225)) (node (lf 32437539397651) (lf 98530627489893313900199942) (lf 13577380161132188794928) (lf 3441023)) (node (lf 15100813457) (lf 12396716473473078771784) (lf 14020102025498824900668) (lf 14362632278))) (node (node (node (lf 1138699) (lf 15033213024) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 14832853149) (lf 3440955)) (node (lf 14161207443) (lf 16711622809) (lf 136905372803303) (lf 3178857)) (node (lf 119857237680266) (lf 58829174300683) (lf 134706483716307) (lf 123154966773776)) (node (lf 1482921) (lf 50033618214931) (lf 8658067553) (lf 16912449571))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 3959857203) (lf 778319) (lf 3342663)) (node (lf 188435) (lf 11658617006051033448476) (lf 129758144512170) (lf 3441009)) (node (lf 8117288054694580748428) (lf 1941707) (lf 112434676543674628493180980) (lf 119856968712216)) (node (lf 3825541159) (lf 1761367) (lf 3383707) (lf 13825065018))) (node (node (lf 113259362508938) (lf 7852204085) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 10330428900450345598984) (lf 1450145) (lf 15906726061) (lf 3408249)) (node (lf 2214797329) (lf 114912858300615) (lf 1693419988130267192) (lf 119857237147676)) (node (lf 32438747504683) (lf 16644833432) (lf 3473695) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de39f82490f99 0xdda278c48d09e1 0x125a43cc39308a2 0x126243dc307061a) (w 0x1aca43ec1a30352 0x1c6c2fc46b38e36 0x21fe381861c8bf3 0x12ac42448818d6e)) (q (w 0x14403e48839082 0x221e3818700910b 0x1c0638087030dbd 0x1282444c1310fc9) (w 0x1c6c30c488b8902 0x223625585788c33 0x223e41981310fd1 0x5cc448c5f90d39))) (q (q (w 0x177c38c85b89127 0x225e38d8718912b 0x11b444cc5b90d3a 0x227635986fc9137) (w 0x227e255888d092e 0x1ae231dc71b0c75 0x228e24e88a18bb2 0x16e444bc8970df9)) (q (w 0x229e1a98414914b 0xe1a454c1ef0999 0x177430148ab86b6 0x8da457c171115b) (w 0x186436e48b1839e 0x22d639185b89167 0x180c2dc85dd0e49 0x187c37185fe8c07)))) (q (q (q (w 0x22e60988170916f 0x20ba455c8ab0711 0x8e245dc45308b2 0x1c2c31548bd840e) (w 0x22fe14785708c57 0x16ec2ad82d70b3d 0x91c25b851c9183 0x1604380851c9187)) (q (w 0x1c062dd84e90956 0x5ca462c8b702e1 0x9ba463c18101b2 0x89c2d748c9850a) (w 0x13d429348cb8446 0x233e1768162919b 0x234620d835b08e9 0x1fca469c439033a))) (q (q (w 0x1e7c00748d585da 0x23662ef870e91af 0x19ba46dc6a70d49 0x2376390866f8dc6) (w 0x1884338c6a70ce1 0x175e2eb863291bf 0x3a470c89108d5 0x1a3a471c1370272)) (q (w 0x239634e868f8e36 0x18f2473c5db0c85 0x23ae2fd88e98e26 0x1f8a473c8e70d29) (w 0x3a471c79711c6 0x1a3c38747a38f46 0x23be3e0800e91db 0x3a478c7a7001d))))) (q (q (q (q (w 0x175432d47978f2e 0xe02479c60f061e 0x1c7c2dc48f58646 0x23e61d0847491ef) (w 0xd1c20d48fb8886 0x234247fc43d11fb 0x176430f49018872 0x4fc004813c9207)) (q (w 0x117c22e8808827b 0x18be38d862e827f 0x18da482c25d0599 0x241e30082a50bb6) (w 0x17f4484c7030d0d 0x1a0a486c3e51217 0x175c2fe490f8e36 0x14842ee86e69223))) (q (q (w 0x245637187209227 0x187e11d85b90c3e 0x8ec48bc5dd0c45 0x246e38987109233) (w 0x11aa300c5db0c01 0x5b22edc5db0d4a 0x1e7c0e1416d921a 0x2476328830e8f3f)) (q (w 0x183a3e0c7c10385 0x18c22eac1b50baa 0xa9c166860f91d2 0x24862b18544923f) (w 0x137a491c055001d 0x113c23549258902 0x19a638d8668924f 0x1c4c34849298d3a)))) (q (q (q (w 0x5aa342c6851257 0x19bc2ff492d9222 0x209c25f8822925f 0x16fc2dd88489263) (w 0x17042e288489267 0x24de280852a926b 0x18ca49cc8a10d11 0x21fe11d863390fe)) (q (w 0x24ee3b785bd0ed1 0x356148815901a9 0xe020acc45d0f91 0x5ca148c47506ba) (w 0x24f63e4890d921a 0x1f1a49fc3a10521 0x116440e494188be 0x116441d494388ba))) (q (q (w 0x251e255849a928b 0x3a4a4c45f1031 0x1e6c007494b8f26 0x1174229881e8f37) (w 0x253e2298840929b 0x114c42384791085 0x1e9e22987a692a3 0x217a4a9c43f02bd)) (q (w 0x5ca4aac8410b86 0x14a24abc23b116e 0x46c3c249598996 0x1a9c391495b8fd2) (w 0x257630181728e47 0x24d442285c310d9 0x17662ec86e0926b 0x257e02b84e1090d)))))) (q (q (q (q (q (w 0x1e04425842b105d 0x88c11884e092c3 0x1b1e38d86c692c7 0xc9c1c349658dfa) (w 0xb7410382ce92cf 0x6f40e082c092d3 0x1bb638186ec92d7 0x25b602680510135)) (q (w 0x14a24b7c71b0dd1 0x73c419497189ce 0x236646c86e892e7 0x8f24bac6330541) (w 0x1c2c2e449778c66 0x6d4000860712f3 0x25f6100820912f7 0x15f24bfc4a90af5))) (q (q (w 0x1c4c37549818aa2 0x26164b786fc9307 0x8f24c3c52b1089 0xacc3b04989840e) (w 0x263619c84d29317 0x17262e585c90001 0x167a2e5c8e90d69 0x153c29d46b58a9a)) (q (w 0x2646389861a931f 0x6ac0eb463d8c7a 0x1fc410387d883af 0x265602882109327) (w 0x8f24cbc26705a1 0x17743224999839e 0x266e0e7849c8bbb 0x1c3a242c1b10909)))) (q (q (q (w 0x1684166899d8c76 0x26861a98388933f 0x268e028805309c9 0x137a4d2c4ab0b01) (w 0x153429c49a789ea 0x114c22f880c9353 0x26b645d83531357 0x16c24d7c54d0b59)) (q (w 0xa824d8c54d05a6 0x13d42d649b38c1e 0x26de2298760936b 0x10524dcc2670a79) (w 0x1e9c00749bb887a 0x36449682a28f4f 0x1c2c303492d8566 0x1baa4dec1b50cfa))) (q (q (w 0x139c4d746eb9322 0x114c3e649bf8a6e 0x270e2a685b09383 0x1b324e2c4531085) (w 0x272632089c78dc6 0x272e2d982930b59 0x135a4e6c2670599 0x272416749cf840e)) (q (w 0x1c4c36449d189ae 0x13524eac63113a7 0x26a4e4c2cf1392 0x139c2d949d784aa) (w 0x276e2ee82ca93b3 0x1b22459c8b30471 0x136411c86c99322 0x277627385269323))))) (q (q (q (q (w 0x19f24bac1cf12e9 0x277e328867d8e16 0x1944330c70b0cc1 0x206a4f0c30f0686) (w 0xd4c20e49e38a9e 0x26962db89a493cb 0x10724f3c4e90b45 0x13a428f49e98796)) (q (w 0x27b638186b693d7 0x149c29581f30995 0x27c619283ee93df 0x18ce1528633046d) (w 0x14ea4f9c3a70a55 0x27d62a7857d130a 0x177e2ef86e90a6d 0x135a374c9bf09a5))) (q (q (w 0x244c31149bf938e 0x1d4e3a9800e8c47 0xc3c00089790ca1 0x324018802f1227) (w 0x61407e80ff019a 0x97c132897a81fb 0x27de149857092f3 0x6dc00749f98b56)) (q (w 0x27ee31e8996836f 0x1f22479c8f30369 0x1f2a4fec7c708b6 0x1f324ffc7c908aa) (w 0x1b92500c7c708a2 0xd3420d4a038d4e 0xd4c1c04a05887a 0xc5c3e383a1140f)))) (q (q (q (w 0x282618884810fa2 0x11a2505c4390b61 0x107c0b78a0d9122 0xf2c4f48415022a) (w 0x10741ae8418941f 0x284e060813a9423 0x285622e80db02dd 0x11d250bc7130bf5)) (q (w 0x286e0cf8a19875e 0x28762dc88970af9 0x22642344a1f8a9e 0x288e495871c9443) (w 0x108c512c5b90812 0x244a513c44d0b7e 0x12042a14a29867a 0x28b647582ce9457))) (q (q (w 0x16b2517c11b142a 0x24440b94a318462 0xb2429e4a338546 0x15342bc4a3589b2) (w 0x28de25085430952 0x134a51cc2570a51 0x12fc2964a3b89d2 0x28fe098816e947b)) (q (w 0x28fc50bca170d21 0x244a520c131081a 0xf840708a43876e 0xefc5214a4587ca) (w 0xcec08e840c9487 0x29261b48526948f 0x1b3636686e30d25 0xe540b8889108d9))))))) (q (q (q (q (q (q (w 0x292e08d816e9123 0x2936395817b0e9d 0x28c04f801d0075 0x294619183ee949f) (w 0xe12529c4230819 0x11a252ac057009e 0x13ec26e48e591ca 0x280e50186a494af)) (q (w 0x12b625683990a35 0x5bc488c9110545 0x1f5427a87da94b3 0x5ca52dc5c10b76) (w 0x146a485c3e31216 0x10945104a5d8726 0x298626084a294bf 0x1f52531c38d08d9))) (q (q (w 0x1dd2532c46d0726 0x6043aa4a6782fa 0x5960b2877494d3 0x1c8e2dc87230d15) (w 0x180c51f4a6b87ca 0x29be38e85b894db 0x1c72538c4231441 0x16e4539c7110e26)) (q (w 0xc3a53bc59d14eb 0xcc089465b8cb6 0x29ee387859e94f3 0x125c2dc89150d71) (w 0x29f63ea84ab122b 0x16e253fc19d11f5 0x2a0e3718a818e42 0x1a2a53eca7d0fa1)))) (q (q (q (w 0x3a45354a858d4e 0x16e453985a294d7 0x9bc004821094e7 0x2a262ee8724950f) (w 0x2232545c5b905a2 0x2a3e3ea8a8d914a 0x1c9431cc64f0c71 0x1dd2548c5b90546)) (q (w 0xb745394a9385ba 0x2a5e1c58380952b 0x2a661c280250701 0xe2c54dc89908c9) (w 0xc940108388953b 0xb741664a9f93e2 0x146c50184649543 0x2a9631c82a69547))) (q (q (w 0x592553c54d14ed 0x3c06080b702fa 0xe74169873300f2 0x1a7438784650b46) (w 0x16e451087190e36 0xe143ea85bd0f26 0x1a742324165953e 0x2a6a554c7190e36)) (q (w 0x1f1c1c987d50b7a 0x5963ea81651557 0x2ab61c08a990661 0x11343ea81651556) (w 0x2a9c2a341658846 0xda41af84e702ca 0x1f542de836d06ca 0x1f6c211844d09ee))))) (q (q (q (q (w 0x11642dc416589f6 0x1ae43718721154f 0xfc43ec84ab092e 0x1e4c4ca84e508ee) (w 0x2ab418887d10faa 0x1f542de8381070a 0xc5c53547218fb6 0x2ac61f88aaf8f92)) (q (w 0x146c1cb8a1b0e65 0x16e438c871b0dba 0x2ac622b8ab09567 0x12ac3ed85bd1565) (w 0x1f1c22b8ab10fb2 0xda41af84e70e42 0x1f542de84ff06ca 0x13ec3ed84f70fa2))) (q (q (w 0x8420b2c1650f9a 0x10543e5472180aa 0x5961b4835f02ca 0x152c2728289150d) (w 0x13fc0b284810a86 0x11aa0b2c79306be 0x1ccc34e839d0306 0x3c38c80790e36)) (q (w 0x2a6455683cf0b72 0x1f542e28793070a 0x108c3ea81651556 0x113427d83650fb6) (w 0x1b8654186e0950f 0x2a1c3e64a838a36 0x2aae07483e2950f 0x1cca543c4f7150d)))) (q (q (q (w 0xd7c5434ab58306 0x1c0c336837a950f 0xe4c22783e10d0e 0x2ade074816e8cdb) (w 0x2ab43e383170cd9 0x1f441b287d506be 0xed43e683cb0f92 0x59454387cb09ee)) (q (w 0x1c8e39183e08cdb 0x2ab43e389fd062e 0x13ec1b287db0b7a 0x1f241da87d506be) (w 0x1f440b2866d07e2 0xfa41c04a8789ee 0x1f1c22b8ab29573 0x12ac1e587cb1572))) (q (q (w 0x1942559c7d10faa 0x11fc18786ab0e16 0x223424b838f0ab2 0x1b7437e86bb0a36) (w 0x1a0c345871b0d4e 0x27f418b84ab07c2 0x2acc3e48aad0f8e 0x13ec1b483650fb6)) (q (w 0x1f3c3c887c506be 0xed427384cf0a62 0x1f5452d866d02ca 0x13dc3e88a870fb2) (w 0x196434d86f6871f 0x160413f830f0abe 0x12ac24b46518af2 0x1a0e48483e28cdb)))))) (q (q (q (q (q (w 0x1a2e2b284ff0385 0x13fc004821109c9 0x1cca52dc3d306be 0x11a41ce81770146) (w 0x1c44389869f08ca 0x1c4622684230b3a 0x1f2c1e889230835 0x74c0f681e90e22)) (q (w 0xd941b684a309ca 0x1f6c261835f06d2 0x1e4c2a685630d16 0xe3c240816509ce) (w 0x12a41f484a083a7 0x23d43e383931546 0x139c1e9835f06ca 0x12040e98545018a))) (q (q (w 0x11342118165071e 0x106a0e9c7d50802 0xda427f84e50e42 0x1f2c24081ed86be) (w 0x1f6c1c781d30d17 0x296a0e9c79309f6 0xe3c24087118f26 0x1c860b283f10802)) (q (w 0x248e2a280c507a5 0x74e0e987210f99 0x1e4c0e981ed0f95 0xc3a0e9c38f0902) (w 0xe4c54d41ed8caa 0x128c014832c8cab 0x12a452dc4a10e43 0x128445484a6950f)))) (q (q (q (w 0x2ace1f481649153 0x2acc200871102c9 0x74c1c784811152 0x13dc1c787930d16) (w 0x16f427b87d482cb 0x5960b284fb0fb6 0x74e159819d0ea9 0x16b21c7c13105a1)) (q (w 0x108c54d468b8ac6 0xd8c34587db0e23 0x113402883850716 0x1d52559c34909c2) (w 0x288455dc18107ea 0x2afe2268423157b 0x1f6c2b188cb0421 0x13843c98ab3157e))) (q (q (w 0x3ac53448cb8692 0x232a559c793001e 0xce427048cb82ca 0x11343884abf83fa) (w 0x1c463ea87c70726 0x11243ba81871441 0x1f6c560c68b083e 0x232c1fa87550e22)) (q (w 0x1d52388c165089a 0x5f41fa8a0f01b2 0x10fc3ba84611382 0x1c443e5834d082a) (w 0x1c441f887cc8e23 0x1f34221868a8e23 0x232e2de85c50fb6 0x283e1c9844f1551))))) (q (q (q (q (w 0xe2c1d28ab5124d 0x1f1c34e8349155a 0x16e438c8a0f0e36 0x1f2422787d50846) (w 0x1a740be89269553 0xe4c2dc87190e36 0xd8c3ba8aad0f8e 0xd3420a841f087e)) (q (w 0x1f542278aa90f96 0xd24556444f8f92 0x1f42554c3a1124f 0x5943ea88cb1562) (w 0x113c3e68aa90f8e 0x5943ea88cb0e22 0xd3421b84149563 0x2ac4562c7cb1587))) (q (q (w 0x232c388844f0f9a 0x16e2227c1650faa 0x27fc3e687c7141e 0xd8c21e8443155a) (w 0x1f6c345841f06ba 0x232c38887c9089e 0x1032227c1650faa 0x39c5228a29025e)) (q (w 0xf841f283bf076e 0x1a1c38e87130d22 0x1cca343c71f0e06 0xe2c1cb8475032a) (w 0xf9406d87548d23 0x4c4206471187ee 0xe041d288848e3b 0x1adc24b83111156)))) (q (q (q (w 0x2a7c2dc871f0e06 0xd2426e847709c2 0x1704507c44d02ca 0x28a63e687d90956) (w 0x8442a381c10ae1 0x284402a800f0182 0x2a7c2708a290f96 0x16340b287930692)) (q (w 0x196632c830e9453 0x183424b869b062a 0x78c2a181b508ee 0x14842a685590ab6) (w 0x1aec372888d0b02 0x13bc35286a70e0e 0x12ac2e08aa308ca 0xd3420a46a58726))) (q (q (w 0x107c21187cb0e0f 0x28a43e38a010d4a 0x1f3c3c887c50f9a 0x113c3ec87d50fa2) (w 0x2a9c44b85809453 0x11dc2a148978566 0x125c553c54d148b 0x1c0c37e86b7111a)) (q (w 0x170438c871f0e36 0xa242b846b78956 0x16e238fc5430a96 0x1f6435bc5c10d6e) (w 0x12ac2e088969563 0x2b143e887d50fb2 0x113c51483f30eaa 0xd2454e8aac9453)))))))) (q (q (q (q (q (q (q (w 0x1f1421186a50f8e 0x1f642e087cf0f22 0x2b163e484550fa2 0x2aa43e383171229) (w 0x170422a8ac50f9a 0x1f443ea87d90956 0x113c2c6871f08ee 0x1a9248aca290f92)) (q (w 0x2ab43e687c713fa 0x105420f8363086e 0x28a448a87cb069a 0x1f443e787910f8a) (w 0x1a9622787d90faa 0x1f4248aca0f0f99 0x1ade3ea844d0d6e 0x1194446841f135d))) (q (q (w 0x22542e0869d0dfa 0x113448a87c70726 0x12ac2e081650f9a 0x1f443ea844f0fb2) (w 0x84248ac6a50fb6 0x258c1b783850092 0x283e1a483a109c2 0x1f1c22b88a50af1)) (q (w 0x16b42d9854d141e 0x5943c989150886 0x113c3ec84ab0b82 0x1a943ed87d10faa) (w 0x283e1a689ba922b 0xbb40c18a5f0ee9 0xe941b187330b66 0x28a62e08349155a)))) (q (q (q (w 0x28a43e383170d6d 0x1f643ea87d102ca 0x283c4ff87c90f96 0xc5c55846b78fb6) (w 0x1adc3e68aa90f8e 0x1f2c48a87c913fe 0x1f4435287db141e 0x2652227c7d5089e)) (q (w 0x13841c2852b0442 0x2882352c3490746 0x115c55e46b78302 0x245621185bf0f8e) (w 0x1f14232838d0d0d 0x16fc22b87cf0f22 0x1c6438d869d0846 0x12740f084bc8d0f))) (q (q (w 0x1a1c2dc41e1892e 0x16fc48a87c9062e 0x1a943e384570fa2 0x1a1e3c98165089e) (w 0x137c1a882210421 0x1a24388471989ba 0x11dc24b86b90dc6 0xfc43e483170e32)) (q (w 0xeb4293852b0952 0x1f1c22b86870f9a 0x1f440b287930d4a 0x2a744f74687889e) (w 0x5943e6844d0846 0x1a1c3ec85bb089e 0x1ae61d689ee8d4b 0x113c0b286870d4a))))) (q (q (q (q (w 0x149c26281c28d0f 0xd741b1828712c6 0x158c34585470b5e 0x191409882ce8d4b) (w 0x1f0c2dc87250c9e 0x16cc0fe85c305a6 0xd8c27087cd1402 0x27bc1d1835b075a)) (q (w 0x1a1c3ed86a50fb2 0x191622781650f26 0xd8c10882210a55 0x1e4c508841500aa) (w 0xc3a343c34d09c2 0x1a1c3e546a593be 0x113e0b2844f0c8a 0x60c322c2590e65))) (q (q (w 0x7f41c787c28d0f 0x1a9c34a471184ba 0x1c6e54485b88e33 0x1f4248ac0e90545) (w 0x49c3e149df951e 0x1c6e38d82cc9403 0x1f52507c4590f95 0x1f6a514c7d10cda)) (q (w 0x297e20f84230b5a 0x288e2dc8a230815 0x16b2544c4a90a51 0xc5c1bb4a8f8886) (w 0x2b1611182109563 0x2b1e1f8858314b5 0xd741a485b30e3e 0x137402c8ac50a86)))) (q (q (q (w 0x59422789250902 0x4c45294ac98f26 0x1f0c32186a70d2a 0x16cc3ed844d0e22) (w 0x1f341a6835d0f96 0x16456283391592 0x2494240854b09ba 0x113e3c98165089e)) (q (w 0x16e234ac4bf0a4d 0x4740b8471191ba 0x232c2e087d88f27 0x120e0d884829197) (w 0x7620eac1ab03a9 0x6c424341d98356 0x8460d68210890f 0x9c2139c1af04e5))) (q (q (w 0x6bc1374271835e 0x23260d788c884df 0x12e2446c5c11119 0x123c2af44b98916) (w 0xc8618383208abf 0xd0a1a2c3090689 0x69410743438612 0x12ee24584ba841f)) (q (w 0x158225ec48b0979 0x123c2ae4561891e 0x9ae0d3826a8abb 0xf22279c48d09e5) (w 0xc2c1e243c98616 0xf1e18583c6878b 0xc7a106c1a50419 0x6a423e431f860e)))))) (q (q (q (q (q (w 0x11ee0d4847a88fb 0x231a23fc1a908fd 0x116451f48c788a6 0x28fe2268a5291bb) (w 0x227a461c5c11185 0x6b44ca489f8b82 0x257e0d8895e932b 0x22424bec1a512f9)) (q (w 0x1134538489188be 0x290e1858a4294a7 0x24f2538c5c51545 0x5fc46e493d82b2) (w 0x17462e880009547 0x22e9c5d30001 0x173c00045cd8b9a 0x6e2f0801a8003))) (q (q (w 0x2c2023c5e3008d 0x181c0da40b18bd6 0x178630481b48b9f 0x6d22f1c60b0369) (w 0x18b414141b58c1a 0x17ae329830e8507 0x16e2187c657061d 0x1c9c2e345b98e4a)) (q (w 0x171e39485c68c0f 0x11a2f9c7130be5 0x1c0c2f640478e26 0x6e381801a8bdb) (w 0xa0a058c7030161 0x1b8c2f442838e06 0x17d635385f48bd3 0x1aaa2fbc64f0bed)))) (q (q (q (w 0x1c2c30846098e16 0x173638685cc8c17 0x1ab22f5c70d0bd5 0x1bec379460d8df6) (w 0x637d80008c23 0x7b22f0c6fb0bc1 0x1b6c2f141ed8df6 0xc3e36d830e8bc7)) (q (w 0x19ea316c69b0cc9 0x1a6c33f464f8d36 0x174634d85d08ca7 0x185a32bc69b0cb1) (w 0x193431446178c9a 0x174e32685d28c53 0x3a0d5c1ab001d 0x6c400741bb8376))) (q (q (w 0x6860d0800e8363 0x3a0d6c1ad001d 0x6e400741af835e 0x19363d4800e8373) (w 0x3a32cc7ad001d 0x1ed400746658f72 0x19fe3b9800e8cf7 0x3a34dc7bd001d)) (q (w 0x1cc400746a78f62 0x1e00381c2801f 0x70a005c00b0385 0xc3423e400d801a) (w 0x11ee186847a8387 0x70a23ec30d08fd 0x122423d41c38912 0x11f6244847c88f7))))) (q (q (q (q (w 0x290223fc45d156d 0x1544af46ab88b2 0x1b6e0bc8a2e8d5b 0x294a371c1831121) (w 0x117453546f38b7e 0x1c0e49c84968df7 0x113c385c3b50e45 0x94414b800c8e1b)) (q (w 0x232c3ea82f705f6 0x149c29581f30b06 0x232c3ea83ad13de 0x3143e383170e1a) (w 0x1f241e98aa90172 0x1f44227816513fe 0x1c964958a6e8e27 0x1f52393c2b30b01))) (q (q (w 0x221c39384ab0d72 0xfcc3ec875511ee 0x1c9e0b287d107e2 0x1c9a394c3110701) (w 0xfc44f7472788b2 0x1c9c46587d5075a 0x1c4e3e581650e26 0xdbc337838b06f5)) (q (w 0x15410882251502 0xd3427084370836 0x14ac1288210844b 0x89446587d5075a) (w 0x28244fe87c700aa 0x2aa420d84dd09c2 0xf2c21b834d0f92 0x89622781650e26)))) (q (q (q (w 0x31410881c104dd 0x1c2450088ae8e27 0x12a40c885790eea 0x1f1c22b8a5b07fa) (w 0x14aa393c7d902ee 0xfa4454873185fe 0x15142a68ac70e4e 0xd6c02c84750e26)) (q (w 0xd343e5835d0692 0x120426e844f124a 0x1f52389c22502ca 0x1c4c46587278e62) (w 0x13741ad835d08ea 0x89611281650902 0x1f6a389c33b1561 0x146c27384e9151e))) (q (q (w 0x1dce11287d30956 0x2a82389c7130f8d 0x120c2a147a9824e 0xbe42d847ad844a) (w 0x1ed60cb87748f63 0x1ee60058007035d 0x6443aa81311429 0x1dcc3ea47bd82ee)) (q (w 0x11d43b9c38b075a 0x23a43d48775088a 0x22465408a6f0bb2 0x2a3c49cc36508e9) (w 0x1f0c44887db0886 0x224612e87cb141e 0x9740e980d91521 0x22441f9875508b2))))))) (q (q (q (q (q (q (w 0x120c2a280c507a6 0x1eb43e887cb044a 0xe8438948918fb2 0x11143de84750716) (w 0x180447487a90eea 0x2a0445a8a6f0cde 0x1ef61f889228e27 0x89424188910f5a)) (q (w 0x22461b4852a8f5b 0x1f6c3ea8501151d 0x1f624afc5bb0b82 0x1eb42a1895f0f7a) (w 0x1f1a3d6c2250906 0xeb41d089df08ae 0x1f2c22c89de8f7b 0x282628089ee92bf))) (q (q (w 0x120c38f87bd12be 0x1eb43ec854d044a 0x12cc479495f8f96 0x1c4c3e14a2f8962) (w 0x9741f887c913fe 0x1f2c3e884830a96 0x158c3ed82250fa6 0x1682389c7ad12be)) (q (w 0x107c222895f9526 0x1b86370851e9483 0x29043878a0f1129 0x15f2520c4430fb6) (w 0x1f6444a86fd03a6 0x1f0c520847508b2 0x15343e587d90f7a 0x36c1f14a418f5a)))) (q (q (q (w 0x2a4e45a8a8514a7 0x1f244ff8aa18eaa 0xed452083f107ee 0x140435c47138e26) (w 0x16ec2e087db0faa 0x13442d246b98fb2 0x24ac48d82cf081a 0x160c52445a591d2)) (q (w 0x1f6c2de87d5075a 0xb742d285fa93ff 0x1dd40988a150856 0x5dc0ce81970eaa) (w 0x27fc1f884750f92 0x16f43ea83ad0f86 0x1f4c35c85630fb6 0x16962db854d044a))) (q (q (w 0x1c4a4ffca1702e1 0x16963e587ad0b4a 0x1c7c2d9814f0275 0x285209dc54b0182) (w 0x27f43aa88b50c02 0x4ec1f883f70f92 0xd7c1ad847502ee 0x105408a834f068e)) (q (w 0x4ee21b84831422 0x11d4389c19d07f9 0x1b743ec84370ee6 0x89409d83cb112a) (w 0x2ab23b9c7d10b4a 0xeb43e387ad868e 0x15341f089df062e 0xed445a8a850ee6))))) (q (q (q (q (w 0x4ec3e883cb0f92 0x56411287d90b4a 0x1694112813b0796 0x1d540ac8a928ee7) (w 0xf2c3e4877307ee 0x1694112813b076a 0x1f5235cc6b90277 0x1dce1b283ad1196)) (q (w 0x14bc1288257000d 0xd7c0d788cb0faa 0x3042b28583069e 0x28442a1854b082a) (w 0x27f606e8172835f 0x1dcc23a85b702ee 0x294c34688ad086e 0x1f243aa81af076a))) (q (q (w 0x1ae43b983f107ee 0x894241813b0b6e 0x5c209dc5a5086e 0x16961be81af925e) (w 0x5dc0cb8775023a 0x22d438c8a468d73 0x294e17c84749483 0x28ec549c9c71501)) (q (w 0x9ba558c7d30faa 0x23b42064ab7850e 0xb7421581270b46 0xc641898912958b) (w 0x2b262158a46958f 0x2a1a522c3b51489 0x11dc51d4acb88ee 0x2b3e23b854a959b)))) (q (q (q (w 0xebc0cac19508e9 0x271c5664ad1888a 0x2b4e56287c2959b 0x1c441bc4ad58676) (w 0x1dd422286910e23 0x1f54274833b15aa 0x11d2348c2250fa6 0xc4437d4ad5832e)) (q (w 0xe8447a83810f92 0x11d456987b495af 0xe8456b833906ba 0x13a409d86910f8e) (w 0x1a4611287d30faa 0xce419d88f50f8d 0x2b4e301816e8f6b 0x1dd412c873302f6))) (q (q (w 0x4c41b484450a56 0x6743e1847501d2 0x2b5e1fe87c9075a 0x14b452482ff08e9) (w 0x4ec56b84bf15b3 0x19142964ad7875a 0x18042548aa315b7 0x1f0c06c88b5112e)) (q (w 0xfcc3ec8755075a 0x1a463488ad707e2 0x2c00680071295 0x2b5e1da8546912f) (w 0x19c41bc4add84ba 0xe843e388b50676 0x11d256fc7d30716 0x8941fe8adf033a)))))) (q (q (q (q (q (w 0x2b7e34887db0886 0x1a2c2d8836514a5 0x1f6c2218adf0ac6 0x6bc1bc4adf8d22) (w 0x2b861598a1c835f 0x1534571c3f30eaa 0x2b7c3ec8365151e 0x6ba572c6910fb6)) (q (w 0xbe42d941af872e 0x2ba647a835f15cf 0x1f54575c50115cd 0x47457487c7035e) (w 0x286c0cb87330eea 0x110c23a81770f6a 0x9741da8ace95d3 0x1f4c5728ae8959f))) (q (q (w 0x1a443ed813b044a 0x89656f83f115be 0x1dd4348c11d1429 0x5dc0ce81970eaa) (w 0x1f542748a7295bf 0x26741674a738fa6 0x6be0bf81ae95cb 0x17f2574c4bf1491)) (q (w 0x2a1455546838d06 0x13a43704aed916a 0xf2c57687c88dc3 0x10dc1ad8415076a) (w 0x1c9a577c2250f96 0xd1c1af87c7035e 0x284420a81150672 0x1ccc3aa83fd0796)))) (q (q (q (w 0x10dc23a8a1b033a 0x10541da83e28e4f 0xfbc194894a95e3 0x89439387ca95e7) (w 0x1141a1472795de 0xed45764aef89aa 0x2bb621b835b082a 0x14b257ac3470709)) (q (w 0x257257bc4bf05fe 0x5dc0ce875501b6 0x2bb621b8aed08ea 0x105257cc3b50831) (w 0x2bb43e44afb86b6 0x8943e5872707e2 0x1c9e19483ee844b 0xf2c20a83471281))) (q (q (w 0x894507843702b2 0x16ec57487d882b3 0x110c46587db0faa 0x5643b9813b06d2) (w 0x1f542808730844b 0x232e2dd85c10fb6 0x16f43ed85630f61 0x89423a88cb0fb2)) (q (w 0x1f523d8c1590ee6 0x232c3ec87b115ee 0x5643b9813b08ea 0x23b42054159844a) (w 0xae415e8896844b 0x285450b840a8ee7 0x5dc0ce8755023a 0x49c11285a08f63))))) (q (q (q (q (w 0x14d4205422585ba 0x23a449585a10f52 0xb7444a8a6f0e1e 0x99c52c4535824e) (w 0x1d540e987c301b2 0x74e5008177033a 0xef456f80db0d05 0x1ea60ce87550d07)) (q (w 0x232e2d684e70a35 0x12d425b821b11e5 0x146c28f859f1182 0x1b0a476c6dd0e1e) (w 0x2b2c2bc4a018cae 0x74c3ba4a158a6e 0x271c34441d3832e 0xc5c23c83e109a6))) (q (q (w 0x28ea52cc3bd0676 0x153c23c888d12ca 0x2b2e18b816c92cb 0x2ac445484790fa1) (w 0xce41bf87d3090e 0xdfe3eb8415114e 0x104c52a8a991295 0x2b862a78ae095bf)) (q (w 0x65c3ba811b02e1 0x2bb62dc88ad02ee 0x582112c42b0449 0x23ca57bc77505da) (w 0x13a428d4afd89de 0x14d629a87c295ff 0x65c3ba842b0f61 0x2c0619c84148f63)))) (q (q (q (w 0x2c0e08e842b0815 0x15b2582c2930b65 0x2d40694b078526 0xfba069c16702c6) (w 0x12a42934b09804a 0x14d43ba4b0b8af2 0x2852586c41f088a 0x1bb43de87c9077a)) (q (w 0x5643eb88f7110e 0x2c342a7847515c6 0x1ef63ec81590fae 0x28562d68b070b65) (w 0x24e650a84431271 0x2852571c44302b2 0x2b8c3ed4b0786ca 0xc823dec7cb0f7a))) (q (q (w 0xe4c3884ae38cba 0x2c3617687748e23 0x1f2c20f84250b66 0x8642794b0f8a02) (w 0x16ca588c4d909a6 0xbb42d84b1385da 0x2c5e1738896962b 0x149c29584c10452)) (q (w 0x14042d685af06c6 0xf1e35283c69633 0x1192512c33b1449 0x236c1f0840906e6) (w 0x29bc45a89091256 0xe4c1bc4b1b91ee 0xb4c10a82ce963b 0x154c2d881b50f86))))))))) (q (q (q (q (q (q (q (q (w 0x107c3c887cf0a9a 0x2c7c2018536963f 0x2c7419d840508f6 0x12dc25a86570d5e) (w 0x1f3c28d851f0956 0x17741c984210f8a 0x19c447b86ed0b72 0x2c7e44a86dd116a)) (q (w 0x2c4a590c4e71625 0x12e2591c775083e 0x2c9e2bc8b2583ce 0x11e42998b29943a) (w 0x1b5458888f7110e 0xeec2f581ed0d82 0x29bc4e9833b144a 0x2c4612c852a8a67))) (q (q (w 0x19142954b2b89ea 0x1194596c38b072a 0x8a451c8896965f 0x2cce1de8b1a9663) (w 0xbb459ac4490b65 0x102259bc17d0eea 0x12041da84dd0672 0x19543e64b39889e)) (q (w 0x175436c4b3b8faa 0x1f6458f87cc967b 0x285258fc7c70faa 0x107c2988b1f09ce) (w 0xcec38887d4963f 0x2cfe3eb81650fa6 0x1f4c16781fd1249 0x1c442ee833b080a)))) (q (q (q (w 0x153416989df0b72 0x2cfc52f85b30f86 0x2cec20f8b1f0fae 0x1f1c3ec87cd0faa) (w 0x14043ed44058fb6 0x22d446d8b2e8e23 0x2cbe59c89ee963f 0x1f342808b371441)) (q (w 0x2ce63e584050fb6 0x10943ba87111625 0x1f342028b39083e 0x103a202c7db0f96) (w 0xe342994a35946a 0x78c2bd453388ca 0x167259cc4b70a42 0x108c32a4b3b89d2))) (q (q (w 0x11841b88404967f 0x2cfe59f84058802 0x2c7e3ed84f5163d 0x15e42ce84a913b9) (w 0x23dc4438b1f0a9e 0x11941c58a6f1236 0x6d258fc8b511b6 0x168413e81e709da)) (q (w 0x287c32b85790b3a 0x289429983bb0a9e 0x11941c68b1f0fa6 0x29bc46d88871236) (w 0x1f143e788b511ee 0x2cfc3ea87d90f22 0x2c7e23d85388a67 0x14cc202c4230809))))) (q (q (q (q (w 0x2cfe11082108a67 0x12a45a0c2590a59 0x2d160b287d69687 0x139c1ed859d0e21) (w 0x2b41c683c70e23 0x246c46d840d08ca 0x289453788b51256 0x1f3c5a287d30676)) (q (w 0x2cba5a2c3df0f8a 0x24ac46d84650716 0x1f5c5a28a6f116a 0x2cbe32a87d50a66) (w 0xe341e383db1615 0x103423280ad0716 0x22d4443892b11b6 0xcec51288f714de))) (q (q (w 0xf7c5a28b2f0fa6 0x14cc3ec87c50f9e 0x1c7a585c6550faa 0xc641be4b2f8902) (w 0xed422787d6968b 0xc5c0e14b479636 0x1045a4c37d09b2 0x24743578b450b92)) (q (w 0x1034232838d0cae 0x24ac4e9867111b6 0x1f4c19d8a6f116a 0x2c6c1df83b7168e) (w 0x1f143e78b0b0f92 0x1372299c5330f22 0x9fc2af4b0b8902 0x10142994b478b02)))) (q (q (q (w 0x14ce5a38578880b 0x21e25a3c2ed0609 0x1512201c3e10806 0x3a41f24b4b8ace) (w 0x79c2af8a1c969b 0x1bdc29984b90366 0x221c2f586570d82 0xb9c2d841b391ee)) (q (w 0x13042bc88970a9a 0x107c12c852d0952 0x221c3e885030e66 0xf2225cc38b11ee) (w 0xf261f083e50152 0x5943e984d306e6 0x139c3eb855f8386 0x153c5938a1e969f))) (q (q (w 0x1b04357867d169e 0x10b42f58657123a 0xe341ca84b90fb6 0x10143ec87c50f9e) (w 0x242455785090f92 0x29bc4e988f7110e 0x2c9e189837a8973 0x2d3e21a869903da)) (q (w 0x12043e98b0109a5 0x23dc44383b5146e 0x1f5c3e58a6f13a6 0xcfc2694a378622) (w 0x38c2e981650fa6 0x1abc0e18a3707c6 0xc4c18c86570cb6 0x1f143e787d706f6)))))) (q (q (q (q (q (w 0x23dc48487d10f22 0x22d43388a6f13a6 0x1a1c1824b0189ce 0x287c2cf82a905a6) (w 0x1f6c2168b010a9e 0x12e423681770a02 0x1f2420f84050fb2 0x236c537891b155e)) (q (w 0x157a25cc4e7116a 0x195c48e86af0cfa 0x139c3e287cf071a 0xe34593455f8fae) (w 0x23dc4438b289603 0xcfc07185d2964f 0xde419c8b0b0fa6 0x2c9c2ca8a3707c6))) (q (q (w 0x70c1e48319165a 0x6cc36086af0cfa 0x17ac32b865b123a 0x1f44284841f0f9e) (w 0x22d43388b010fae 0x1f143c888f71212 0x17ac3608b2681c7 0x1f6c2a78b010367)) (q (w 0x1f3c0718531142a 0x107c20287d90f8a 0x19c455785090f92 0x225a071c4b9116a) (w 0xbc417784a503d2 0x16cc18884a90a52 0x1dd43ed83e10af2 0x10bc21683d907ba)))) (q (q (q (w 0x242444384b901c6 0x1f2420f87d911ee 0x2c2a071caaf0fa2 0xd6420d43dd869a) (w 0x1a941e444b98272 0x1a961da844e8793 0x15f2360c7d707c2 0x1f2251bc579164a)) (q (w 0x1a1c2364aaf81d2 0x2c9629385290716 0x13bc28f821b0b3d 0x11ec29c8277036a) (w 0x15e425a86570d5e 0x1bb42a78a1f1672 0x29bc48d88f7110e 0x15e2594ca810bb2))) (q (q (w 0x222a596c51b0b2a 0x2ca43eb86c10622 0x1e443e287cf099e 0x2ce63e888f71212) (w 0x23b413e821b05bd 0xb7e2a78a1f0b3e 0x8540da88c10419 0x70c55884d5067e)) (q (w 0x1f4c274851f05be 0x1e443e287cf1672 0x29bc48d89d3112a 0x1abc3ea8a810bb2) (w 0x195c30986470956 0x12a425b84b503da 0x1f3c218842d165a 0x176447b88870f8a))))) (q (q (q (q (w 0x184e3ea83931502 0x23b628f823f168d 0x1f143e7817d169d 0x22d446d846d0ce2) (w 0x1a6421a4b2d8726 0x150a21ac17d03da 0x2cb43ea4699876a 0x1f643e480e30c26)) (q (w 0xf6455540e3880a 0x1f2447b890901c6 0x14dc05783c481c7 0xf2c22740af8a72) (w 0x13dc1a684dc8c27 0x2ce627a8a14965b 0x252a592c4f71649 0x105420d83cd0272))) (q (q (w 0x2d3e172800a968f 0x121c2508329168d 0xcd41bb8339164a 0x6cc2bc838d0952) (w 0x1f143e785310a9e 0x236c33888f7110e 0x2c962488509116a 0xca45a8c0ed07dd)) (q (w 0xd3c09b894b07fe 0x1f5c1e584150832 0x107c23087d9164a 0x10b420287cb01c6) (w 0x2b6a592c4310eea 0xdea56dc38b072a 0x19f456d80af0926 0x15e425484b1123a)))) (q (q (q (w 0x1bb43e287cf0a9e 0x22d433888f7110e 0xd8404e4493885a 0x2d56231817096a7) (w 0x6041888b510ea9 0x252c5aa846d06ee 0xce408a8057026e 0x107c1e584150832)) (q (w 0x1f525a8c4310eea 0xe341c981b30926 0x153c21687c50f9e 0x2c9424987d08367) (w 0x2d443eb83df0fb2 0x22b445a867111b6 0x10143e580e30b72 0x191c16f851e8927))) (q (q (w 0x12d459481ed09d2 0x6cc24987d5111a 0x2d443eb854f0af2 0x1f143e78431085a) (w 0x10143e587d90f22 0x22b444a80e307be 0x246c47b88870b72 0x22d446d867114de)) (q (w 0x28520d9ca810bb2 0x1f6c20f82df8a02 0x10d2249c5310366 0x1f143e78579096a) (w 0x236c23688f7110e 0x5f45864435916a 0x107c21a854d0b62 0x236c1c9846d0fb6))))))) (q (q (q (q (q (q (w 0x139c4764435916a 0x260450a87750552 0x11b40bb8435085e 0x14c424987d50726) (w 0x23dc443841f0fb2 0x2a042ec88b511b6 0x6ce20281b30fb6 0x107c20c811516a9)) (q (w 0x10d63e587d70796 0x124e55980ed14d1 0x11b41bb831107de 0x106419c8057086a) (w 0x6cc3eb83cb082a 0x22d4456867111b6 0x1f2c071841f0b72 0x96418240e3880a))) (q (q (w 0x168415482d30367 0x191e50f854f086b 0x1ccc32382df0fb5 0x236c0bb8465072a) (w 0x29bc45a8a211236 0x38c32a87d50fb2 0x110453348ed8a62 0x1ccc32387db1303)) (q (w 0x236c0bb8465072a 0x29bc45a8a211236 0x10143e587d911da 0x191e07186550faa) (w 0x1b021eec16507b9 0xf743e546c18622 0x17521eec7d10fae 0x79c36284ed04fa)))) (q (q (q (w 0x2c9c2ce85a10af2 0x246c47b8887143a 0x157c58848ed94de 0xf743e988ed0ab2) (w 0x10143ec87910f9e 0x191c32a87d50f92 0x29bc4e988f71212 0xe54399838d0716)) (q (w 0x38c45a88db08ca 0x246c21a8a1c87bb 0xf2221ac17714de 0xf7418b84350ab2) (w 0x10143ec87c50f9e 0x191c32a87d50f92 0xe3447b89091442 0x236c23283950e66))) (q (q (w 0x15e21eec0e3116a 0x191e47b88871686 0x1f44323854d1631 0x11941ca87330716) (w 0x1f543ed88b511b6 0xc5c5a648ed8caa 0x23dc48488ed14d3 0x38c3ec87c907ba)) (q (w 0x3042498af287bb 0x23b620a8419069e 0x28441b5804f0139 0x127c1f784930212) (w 0x6043aa88ed1492 0x120a476c3cb02ee 0x150c2a388ed089e 0x15342a787d70796))))) (q (q (q (q (w 0x11941c58a21086a 0xb7a21ac8b511b6 0x14c416f48ed887a 0x140459b49819302) (w 0x150c58c84829567 0xf2c323854d1656 0x10d43ed89810fae 0x11941c583950e66)) (q (w 0x1f5445a8a2111b6 0xf7407187d90caa 0x267a071c4050f96 0x7a40ea43dd84ce) (w 0x10d61118210880b 0x2cea322c6450a5d 0x59458546478a9e 0x267e144826e9303))) (q (q (w 0x11b40bb817d15ed 0x2bde1ae8b0a95e7 0x9fc2ea86d909e1 0x22342c0821d03c6) (w 0x1a842ec88870a42 0x12ac2328a710d46 0x2c96470816e961b 0x2c9e07680eb1295)) (q (w 0x2ca620d80c307a9 0x2cae21b834d1586 0x1ef259dc0e30f9a 0x38c3e68371032e) (w 0x2d0e1d684748f7b 0x153c11287bd0ee9 0x1f243e583bd0fb6 0x8963eb8b3b0fb2)))) (q (q (q (w 0x38c3e68aed1685 0x4dc1ea84148f7b 0x65c23a88d106b6 0x13a42cf82dd0eea) (w 0x1f5c2a787bd0faa 0x1f4c537891b0fb2 0x257a1eac0e30f9a 0x1f341ea841f0876)) (q (w 0x1f643eb854f01c6 0x14ea1eaca6f1236 0x1f2c3dec3bd04ce 0x89447b86ed07aa) (w 0x1f6c3eb854f0f92 0x2412112c7c30fb2 0xf5620c8547022a 0x8924afc50f0af5))) (q (q (w 0x89607187cd02b2 0xf82576c31707c1 0x2b843aa4b3b876a 0x2d5630481c295c3) (w 0x2d5e20c83b50a75 0x2b820e9c1d30f95 0xce420d4ae187e6 0x1f34570822496b3)) (q (w 0x1f6c3eb87d901c6 0x2b8623d8536844b 0x38c3e681590449 0x8942218938844b) (w 0x5c249cc0e30f9a 0x2d6e45a81150c02 0x89450a835f0836 0x1dd25aec93902ee)))))) (q (q (q (q (q (w 0x18043c9c1970f26 0x1f345ae87cb116a 0x2d7649c817701c6 0x24e45ae843903a5) (w 0x1f5c07187cd044a 0x38c3e681590fb2 0x74e1b484dc81c7 0x12ea112c5db1169)) (q (w 0x236c23645db9402 0x2d762ca84d29273 0x1ba25afc02903a9 0x106420d83b50672) (w 0x128c5af84a08dd3 0xe4c57487d496bf 0x107c5104ae98716 0x2b6e25f8ada96c3))) (q (q (w 0xa44a583cd0659 0x149a014c4a10946 0xa426d8b6386b6 0x12fc20c841b06b2) (w 0x13dc12c85288053 0xa408a86e30e66 0x1f340718371097e 0x3a41a68af08053)) (q (w 0x6043aa83f50f92 0xa43ea839308da 0x23dc48487cd01c6 0x1372014c8b511b6) (w 0x121459644db89ee 0x2bc618b837a8dc7 0x2d961c98a810cde 0xfd43aa818108d9)))) (q (q (q (w 0x1f541c98b650f92 0x236c01487d10dc6 0x1f2c3e680e3116a 0x2d9e02a82108053) (w 0x13fe26e84e509fe 0x38a5b4c42d08c9 0x1dcc2c54adb95b6 0x13e42ce854d16d7)) (q (w 0xd8c293841f09ce 0x2b6c232869f1236 0x38c20f87db097e 0x13dc29346e38dc6) (w 0x1b8c32a87d495b7 0x1f2c014841f0f9a 0x2ca659484148dc7 0x2db627e89630b65))) (q (q (w 0xbb45b7c4fb0b65 0x236c236817d0eea 0x2cc25b8c393116a 0x12fc2d985290ad2) (w 0x1392598c4f5136a 0x2d9e20d8b6d16ce 0x1dd45b0c17d16c1 0x1f2c37180290882)) (q (w 0x7942ed40298f9a 0x1b8e09b84188bb7 0x2d1c1a7894b079a 0x1f6c51084310eea) (w 0x121c25f84a10652 0xfd43aa818101c6 0x38c1b884bf14b6 0xe4c44d4b47890e))))) (q (q (q (q (w 0x1b74543851a96e7 0x6043aa83f5112a 0x2a1e1c980e306e2 0x2d1c3ea84e916e6) (w 0x2d1e3ed87d3090e 0x8342ab82630a71 0x1e443e786170baa 0x10b42aa859c84c7)) (q (w 0x85425782630cb6 0x12b426a851b0a3e 0x2ac41c984e9067e 0x11e43e287cf0faa) (w 0x1bb444a870f0dba 0x1f4c53789d311ee 0xdcc5ae80ae84c7 0x1b0c33e81e1062e))) (q (q (w 0xe342168657123a 0x1a7423c846d1442 0x23dc37689ed112a 0x1f22057ca6f13a6) (w 0x6043aa83f514d2 0x2a141318509015e 0x1f6c5a387d1116a 0x38c2b987c50f9e)) (q (w 0x1f4c3e687cb0fae 0x14045b140af8052 0x128452d83e9082a 0x2c843ba41e1897e) (w 0xe4c236817d150e 0x12a42c188ca84c7 0x1f5444c82628aab 0x786071837103c2)))) (q (q (q (w 0x5c2131c3170df5 0x185e45a8601166e 0x185c0c0850114c9 0xfd43748755022a) (w 0x1bb44e982630f92 0x225447b8a6f0d3a 0x2bc0f087d108f2 0x1f343e587d701c6)) (q (w 0xa601487d3090e 0x107c0718ae91535 0x1d541fa87c8815f 0x1f44510818104c6) (w 0xa420f80e3015e 0xd3452b40298f9a 0x173c305820c815f 0x23dc376853683c3))) (q (q (w 0x4541da8a10841b 0x5dc06d816f07c6 0x10dc594835b08ea 0x2a1430083f70eaa) (w 0xfc43e487cb116a 0x225a014c02901c6 0x174a131c2ef05e2 0x1f0c51a820b0786)) (q (w 0x1f143e784210cb6 0x2d021e1c4d90f22 0x1bcc0c487330762 0x1f2425f83f50eaa) (w 0x38c32a8b330faa 0x182e01484230fae 0x139c3ba82630b69 0x195428d841f084a)))))))) (q (q (q (q (q (q (q (w 0x22543ea86dd0726 0x12a42c184bf0986 0x38c30587db0052 0x195420f8b708c2f) (w 0x23341b18b308cfb 0x185c071867d0faa 0x1f52305c60b0fb6 0x19f61c58393119a)) (q (w 0xddc3ea838b0a59 0x2d7c18881e910f2 0x22d433884a10946 0xdde30b860b090e) (w 0xddc19d860b0fa5 0x2c421bbc7cd0052 0xe54399860b89ee 0x195423287d50716))) (q (q (w 0x225434e87cd0846 0x60423446178052 0x13ec3aa8a5f0d87 0x225434e87cd07ea) (w 0x185c3ed85830052 0xef457646e981c6 0xc541e186c290f3 0xcec23c84970636)) (q (w 0x1f3425486e90fa6 0x27b438c88950d3a 0x29bc4e988f70dda 0x21e43e483f50eaa) (w 0xddc3e888b5150a 0x1ba607187d70052 0x11b423281871645 0x185c3ed84fb0cfa)))) (q (q (q (w 0x1d5444a869d0f9a 0x2a1443c87c907ea 0xa41bb87d1116a 0x185e37480e30fae) (w 0x19160c4838b0c89 0x225434e86c30f99 0x1f2433ec3f50eaa 0x1f4445a8a8510f2)) (q (w 0x38c3eb802906ee 0xc6c18a83c28d87 0x1b0c1be84790676 0x274c30b87d30676) (w 0x29bc33887190dda 0xddc3e888b511ee 0xdde3eb80290f9a 0x1f241de83f71541))) (q (q (w 0x1f5c071837707e2 0xeb456d40298052 0x296c1f4844e86ef 0x14aa1e1c88b0902) (w 0x11a423286870716 0x59457b868a8c2f 0x1ba621e868a8d87 0x13a453848cb82ca)) (q (w 0x98c3ba4a358726 0x295e20f84250b62 0x150c3ea84bf0905 0x1f4c2548583146a) (w 0x297e06c816e946b 0x29961b4835f0829 0x2992534c0d707dd 0x5f449c4a878796))))) (q (q (q (q (w 0xe4c2aa87750dca 0x12fc26187d504c6 0x1d540c086f284c7 0x15563e680e307ea) (w 0x2c6c1da844f0051 0x1abc5a446e58f9a 0xe3452186570082 0x274c2328b45147e)) (q (w 0x29bc34e86710e32 0x1f4c19d8895116a 0x1f2458d83b70dca 0x1f143e784230aaa) (w 0x1f3401485310f22 0x119432287d48aab 0x2d4432a8a21146a 0x22d434e86010ce2))) (q (q (w 0x2a1c2278755112a 0x1f3407183cb07ea 0x191601485550f96 0x228424b847709b9) (w 0x1f4418b83e10d12 0x5941da834d1616 0x2bfa0b2c7cb089e 0x2cec2a149398726)) (q (w 0x28d63e88483062e 0x2a1449c87d5097e 0x1f4c44a88b50dba 0x38c254858302ca) (w 0x1f2401485550f9a 0xc5c38641658c8a 0xa41b883c30fa2 0x1c360b286450f92)))) (q (q (q (w 0x2da428f8b010bb5 0xe4c274893916ca 0x19c444a86dd0d3a 0x29945b145db916a) (w 0xed45554939882a 0x1f2c232841f1272 0xdcc38883e09273 0x139c2af84d3085a)) (q (w 0x11dc49c838b0a4e 0x14c41b887d114b6 0x157e3e987db0f92 0x225438789dd0b39) (w 0x10b41e447118716 0x15341bd838d0e22 0x120c1f083b50a86 0x1f542af8491062e))) (q (q (w 0x19c454289d30bb6 0x22d4537869d0e1e 0x59438687d3112a 0x1f6c2aa86450f92) (w 0x14c42b987c50f9e 0x5963e680e30052 0xfd427d8ac10ea9 0xa40b280e30f9a)) (q (w 0x155645084968793 0xf842a2868908ee 0xed41e98317018a 0x12a4361844f0fa2) (w 0x100a2afc7c90ac6 0x22d43728671150a 0xf0c3e883170f9a 0x38c0b284010abe)))))) (q (q (q (q (q (w 0xf243e483710052 0x107c4da87d48787 0x38c2b186e50786 0xf243e4802902ca) (w 0xf0c46587ca8787 0xf0e014816501c6 0x130c3ea8a570ca9 0x38c2b187cd097e)) (q (w 0x1f521e4c02902ca 0x158c3e686551632 0x100e014816501c6 0x162c20182bd14ad) (w 0x38c2b187cd0792 0x9ba1e4c02902ca 0xf3c5128a57037e 0x120c2a18545076a))) (q (q (w 0x38c2b187cd0792 0xf0c3e9802902ca 0x1f241e48a348abf 0x158c45a8a850abe) (w 0xf0c014816501c6 0x157e54386e88793 0x16c4118826316d5 0x1f34201841f0d16)) (q (w 0x38c01481650ac6 0xc5c385854284c7 0x1f2413187d10906 0xf0c1e487cb0abe) (w 0x38c01481650ac6 0x596037809a81c7 0x150a131c5030b5d 0x56401443c39246)))) (q (q (q (w 0xce4394402981c6 0xef451383e101c7 0xf2455d87c88793 0x1a7454284650716) (w 0xf263798895116a 0x299a201c8b90f85 0xf243e345db887e 0x15342c543c98052)) (q (w 0x1b0e1888b4c8c8b 0xed420e811502e1 0x1a74456890f07c2 0x2ca2372c4690d52) (w 0xe0418886e50bb6 0x176e3e480290f8e 0x176a372c3230941 0xe2c01487c7068e))) (q (q (w 0x2af444a869d08ca 0x1f5c3ed83c90f96 0x1ba602289e08793 0x38a1e4c3c90f99) (w 0x11941f084090716 0x22d434e8a850e32 0x1c2e01487c7112a 0x19f43e4870d877a)) (q (w 0x1aa233ec7d70f9a 0x4540c08469115e 0x1f1c1fa88ff0eaa 0xd1c59447118052) (w 0x1c44491c43d1197 0xa43e3867d0f96 0x8421e4c3c90f9a 0x1374028867d844e))))) (q (q (q (q (w 0xe1447a848509ca 0x1ec03c894a8e23 0x277627e85ae9273 0x106a4f0c9950709) (w 0x35c0b94a35887e 0x299e1a488f494af 0x1c42543c4fb1429 0x1c341c587c90692)) (q (w 0x236c01487c708ca 0x1f2c3e687d7116a 0x1c4602883848e1b 0x177a54dc35709ca) (w 0x22a41da869d08ee 0xe2c1b1837f08ca 0x1f1c4ef832311ea 0x1f643eb854f0052))) (q (q (w 0xdfe01487c706a6 0x2d9a2efc363150d 0xd4c47a8485087a 0x1f1c1bf87db0bbe) (w 0x2a742ed437f8052 0x176e01487c706a6 0xf243e6837f0f9a 0xe8c47a437f8e1a)) (q (w 0xa43e385df86a6 0x27861a989e09543 0xe2c1d58ab508d5 0x167438b88db13c2) (w 0x13e427a87db0a9e 0x121426e84e509ce 0xf243ec87cd1542 0x1f1c38683530fae)))) (q (q (q (w 0x1c342ed837f0052 0xd2426d437f8f9a 0x176e0618ade89b7 0x1c361a988a70836) (w 0xe1c38bc02303a9 0xc8c25389e183de 0x1f1c1bf84870dca 0xe8c45446e58052)) (q (w 0x121c37283c90646 0x1b9601487c706fe 0x1b0c25389e10941 0xa43e388b5150a) (w 0x185e27386168d87 0x1b0e24386c30f91 0x1b0a4f0c54f0b41 0xdfc3e686e5153a))) (q (q (w 0x6432e831e8d87 0xe642a884990bd6 0x1f5453e89df0956 0x1f4401487c50f9e) (w 0xfba372c8f713da 0x14c2048493076a 0x124e1c083870672 0x125c25486870a59)) (q (w 0x1f442498a9d8622 0x1f1c51084650dca 0x225434e84790052 0x23dc4f688b50e32) (w 0x1f2c1ef87d90fa2 0xd1c1c04aa18fae 0x11943728a9d1583 0x11e401487c71442))))))) (q (q (q (q (q (w 0x23dc4f688950d3a 0x2a841ef87d90fa2 0xe2c23246e58fae 0x225434e86e5153b) (w 0x147410a84d48dcb 0x195c0ef81b509d6 0x15442a985810932 0x1f544ef84ab0732)) (q (w 0x11e43c887c50f9e 0x27b444a86fd0dba 0x1f4453789d311ee 0xce430b84d29543) (w 0x11941c587d30702 0x135402289128c2f 0x12c429384e709a6 0xee41e080150952))) (q (q (w 0x12741f083e5092e 0xe2c55086170622 0x1f3c37287c908ca 0xa43e387910f8a) (w 0x2a1444a869d08f2 0x274c47b89ed116a 0x1f4c3ec87d114de 0x17ac32e40158fae)) (q (w 0xdfc36180148773 0x2c5a00ac3c90f9a 0x72c24c437f85d6 0xa642bd41cb8966) (w 0x12c607481728793 0x12ce3ba84411629 0xe1230bc37f0b61 0xf3c51389390672)))) (q (q (q (w 0x1f2a361c44f076a 0x1f6c00a86c30c26 0x1ccc1c580290f8e 0x1f3444c8465073a) (w 0xd244c046e58faa 0x1a96352870a944f 0x1a943e583531559 0xe2c51386e50f92)) (q (w 0x543e6889908ca 0x1022352c0290f8e 0x1572372ca3b148a 0x2aaa2aec6570dee) (w 0x1674140855d07b6 0x225445a870f150a 0x13a43e287cf14e6 0x2aec3e487d50fa6))) (q (q (w 0x226423484650732 0x14c43e687db0d4a 0x15763ec87d5002a 0x1a963e68abd0fb1) (w 0x1804074813102e9 0x12ca37bc7c3116a 0x158c37b87cb02fa 0x1c8a259c89908d2)) (q (w 0x12cc3e446f78622 0x1f343ec855d0d4a 0x2b3445444b3802a 0xe2c3da84930d26) (w 0xc8c44c846908ca 0x15cc3ea80290f8e 0x1a9624088a88abb 0x1c8e01487c70646))))) (q (w 0x1c64232838b0925 0x15743e947b58d3a 0x12cc3ed85730e46 0x2b022aec7cd002a) (w 0x1f2c44a869d153a 0x1f34191855d0e47 0x1c2a2aec0290f8e 0x2a763e48b2f076a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,8929233008367007137838),(13,15532473782929555783687),(20,70375053058094),(35,15384917846937680576523),(87,139103993348315),(88,127242468005662085500534803),(105,66497856865312223794495628),(106,121508719665298),(113,114363101438023),(126,46525008256857432120329658076886081546),(157,133606099656750),(158,14631010459),(159,14362984543),(172,16309297198),(178,53199119357155448965939336),(182,3468379737510031605782),(202,1013430876397346961),(208,80273610948643),(213,91819019944070),(214,94018043199622),(215,34155622747824185818685457),(216,124804368777350),(217,1085470876638642321),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(229,1612355193965133865),(233,129207784677578),(234,11275657350),(235,15436415143),(236,15436406918),(240,2028384577127457100133599765872650),(246,1787984033285210178),(262,4722888963654916227154),(263,10994736881380184383498),(264,11544125578),(274,4722803383716721328160),(305,1139544862318100653),(309,11289920815357093109778),(311,12081062034),(312,16241819827),(313,16241811602),(321,127243722429311588778786836),(328,1013424279260807328),(367,1139547061408899292),(391,1805998431794692162),(399,12027664488512367419398),(400,12027736550504451858438),(417,1486237360290619402),(418,1486246157188947978),(443,132506923630817),(447,139100905865262),(455,1414180314733232170),(476,1472732059369275458),(481,1099011914909565142),(482,12470404365078758055954),(483,282280555275775397087674908690),(484,113643749955257345633574951),(490,777500098112323837167787278395),(494,316950433269082897175210844186),(513,1288081176581750816),(514,11879637126),(538,12684976266),(551,133606435078190),(573,194620672491619),(574,194621209395299),(575,157236001505306),(577,15705358563),(578,16242229475),(579,16242262243),(585,470986523040219317628613504778541159792673),(598,111225898279994892151955529),(600,157236471717920),(601,72543813894749501671571502),(604,1058466873409249419),(605,13282196222757367775272),(606,13282196226605859799080),(621,132506923581647),(632,1639378441399517228),(633,1639378441600868396),(639,129207784521883),(665,931043344366755122988932989012),(666,316950433232094833437697228829),(682,1914087023150121030),(686,5111761501162809121800810559930414),(687,1139547611231641815),(688,13724936103172250435636),(722,3468343710914586083354),(732,28992077918),(739,14905550244087023403104),(740,14351864145614343323654),(741,2941243),(742,14499438098204019736582),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3449143),(748,3481969),(749,8080624278169260875822),(750,3547451),(751,8892389116448727556303),(752,14647165183078376472610),(753,14794739135668052885538),(756,3481873),(757,1769969634775728194),(758,3449113),(761,3416349),(762,3514653),(763,3547421),(764,3383583),(768,3514655),(769,19261292638),(771,14610402338907670577248),(772,3187043),(773,132506923434129),(774,3252579),(775,2580791),(776,3252597),(777,1094503916765896750),(779,1139544860908650542),(780,3383599),(783,576512432571539494),(785,11179303431549678649392),(788,3350833),(789,3186995),(790,3318091),(791,3383607),(793,2066251534878925701142),(796,3547447),(797,3383611),(798,2580783),(802,136904768422005),(803,940873120095347694268727517276),(806,80273610948709),(807,3318097),(808,62476312257366017395436925937101897794),(809,3318099),(810,4722875442960161013839),(811,1824012830304174146),(812,1035908187906162790),(813,1837523629186285634),(816,3187019),(818,1089951383434608754),(820,3383631),(822,13208413754460270772294),(823,3481935),(824,3514703),(829,1080944184179867760),(830,15906201738),(831,702641815480746012),(833,557121681185835137880675434521),(834,2842967),(835,1085464823485284385),(837,1139547611231781084),(839,3383643),(840,10551947485558857768985),(842,1121528814205984976),(844,134156727894099),(845,1116972981198831736),(850,9150679567226556440774),(851,1053922586415644778),(853,3394610777814538125334),(854,1090000867430719627),(857,3383655),(858,14020628948305098670140),(859,576514084926357529),(860,557121680411058369388050169902),(864,103371828443044442245095470),(865,40380067270600766454941383171485949998),(867,3383659),(868,2973999),(870,2974043),(877,3210003717241516040217),(880,38690238422652149052342320),(881,990912328638898323),(882,492786361361846212639671108527951201394762),(884,247615211787421710526913724459),(885,3039535),(886,3449203),(889,68725987041312),(891,896286700899852370),(893,8590647366),(896,37783396483988588098682928),(897,1544791853705740358),(899,129207382008018),(901,316941969976585272188394422318),(902,8670960626971994349614),(904,936862535503929483),(905,136354543091873),(907,11275657359),(908,3514715),(909,4722789854223926706202),(910,12765570287955624935483),(911,1135043461848514770),(912,8560329705974331457735),(913,512567022815021741669106794542),(914,23287824478),(915,1040449725516660871),(916,114363102478407),(920,132506990543009),(937,684627416971264024),(953,136901614207022),(969,86446497862410378450157600),(971,80273610948666),(973,927821796849270862),(975,963869287847886934),(977,981864992377716826),(979,1008886590141939807),(980,68008017722880265854574638),(982,1035948325181456591),(984,557121681554770019354866761774),(986,4784070666152705706217713953233689165007536161),(988,810746350761476242),(990,13651113095329869389883),(992,1135006073687965820),(1083,1008885488952279089),(1084,103367400792110192407535695),(1085,196819561537603),(1086,196819561537571),(1087,170977279729702),(1088,2941231),(1089,9150621011627119288416),(1090,94017909022854),(1091,3449209),(1092,123151745507355),(1093,1094503917638443206),(1094,1693419988130340967),(1095,126458467762203),(1096,132505983910064),(1097,194070110797846),(1098,27717009502),(1099,98967590600750),(1100,23690477662),(1101,576514084926259232),(1102,3088743),(1103,4464634545523806453830),(1104,3481959),(1105,1914086473058533414),(1106,25301090398),(1107,1058466873409683663),(1108,1117024664487215302),(1109,13893157006),(1110,3547423),(1111,238050575908890),(1112,1360143715536330794),(1113,202863116935210),(1114,28723642462),(1115,2482463),(1116,1288081176581857312),(1117,15034171487),(1118,1360145915297792047),(1119,138555110105273),(1120,14020088512500382261301),(1121,13577348635934796931113),(1122,166582320103450),(1123,19193929753),(1124,12416606354),(1125,1089992070801309903),(1126,1139543212648366288),(1127,9335043381186522202252),(1128,1013430877135569050),(1129,1139534415480963225),(1130,103914385932346),(1131,963850593868234838),(1132,3121523),(1133,3514721),(1134,1288079525166710806),(1135,2744623),(1136,86745150360733360006496288),(1137,707150362641645626),(1138,12802616901239355179040),(1139,2842939),(1140,3416379),(1141,2580767),(1142,1139547061408899291),(1143,1134987379708313724),(1144,1008886590141939808),(1145,247613397955916374972330999842),(1146,1040449725382910154),(1147,28186771550),(1148,123709823770784),(1149,139103322103968),(1150,120960977592474),(1151,139102919450778),(1152,1139534415481012378),(1153,3481903),(1154,1414228693312036890),(1155,157783676993558),(1156,3449175),(1157,423386199231823894),(1158,423386198426517526),(1159,3383639),(1160,157783677091862),(1161,247613397955916365074981273606),(1162,170430141235250),(1163,3547439),(1164,238047489024038),(1165,3416445),(1166,1747451636638875714),(1167,2213875028713502097430),(1168,1139547611231699122),(1169,1139543761330290895),(1170,1094504467595583658),(1171,1058472370632261839),(1172,2892111),(1173,3416411),(1174,544963044850221081),(1175,2744607),(1176,9187528005075795230806),(1177,136354475286653),(1178,136355549806721),(1179,139104395854000),(1180,932325396946477102),(1181,1135039057694302232),(1182,963808806251528214),(1183,123708951281824),(1184,13825204270),(1185,14631485535),(1186,136354072559711),(1187,13208413754460270542886),(1188,136353267253343),(1189,80273610948654),(1190,15034138719),(1191,126458870415455),(1192,8929278097140443013215),(1193,8080394566547161645196),(1194,1117019166458519654),(1195,3468204084480583139350),(1196,9150670557827942449320),(1197,126454307012635),(1198,70375052673046),(1199,930969599633468180381940777009),(1200,9298167939323382202461),(1201,129206173802669),(1202,37783396492999086157127754),(1203,1040445877024571527),(1204,94905289007684416478355482),(1205,136351858401432),(1206,6494024117452704669832),(1207,3383667),(1208,132506721845357),(1209,1035947767102824487),(1210,1364647315700596783),(1211,170977212579878),(1212,2028404386283890317982686632820742),(1213,2028404384168011861222355525255174),(1214,2170465435547780508135207559380998),(1215,13873000952519625441336),(1216,1094503917571096622),(1217,3416435),(1218,3088755),(1219,8707872123468460720224),(1220,1360145915297783846),(1221,1008889887535661113),(1222,1630414672786972770),(1223,13651153631026661179442),(1224,3948044625222478192682),(1225,136347495784491),(1226,11544125583),(1227,1414193508872699930),(1228,166033168392234),(1229,1612345298024710191),(1230,3121467),(1231,16443138194),(1232,1058466322848465038),(1233,129207784038539),(1234,13872496541113814605880),(1235,1139543212648317098),(1236,1666466560019808306),(1237,15034073183),(1238,129207650312287),(1239,139104060407925),(1240,139102985822269),(1241,173176839880742),(1242,1139544862318485724),(1243,123155503636504),(1244,1666395090623021115),(1245,139102919475402),(1246,12507342870528068485154),(1247,1914089222441615402),(1248,15033163822),(1249,139102986403957),(1250,128657893703775),(1251,3481963),(1252,32644945174212514352021530),(1253,139104060407989),(1254,1414193508939948058),(1255,13355929156954310008879),(1256,32644945066126123295129626),(1257,3416427),(1258,2974007),(1259,6235720152578331345032),(1260,139102986403949),(1261,1950091627960090666),(1262,1139544861915447469),(1263,72544035255678937418416174),(1264,114852675792889122835365948),(1265,9298086821201158496334),(1266,1058466323049865370),(1267,114852675792884724251983932),(1268,1094495120404332698),(1269,111225898334040836727767088),(1270,3449191),(1271,1117025214578606288),(1272,968389382498336903),(1273,1085497267669557424),(1274,38690238458685343312314418),(1275,138555110105277),(1276,136355885326525),(1277,1364653912971624474),(1278,1288081176313200665),(1279,190771575914522),(1280,1625854446699872322),(1281,3023201),(1282,139103993290906),(1283,1058466322915647686),(1284,1139547061341700304),(1285,1139544861244612796),(1286,10589007612394208985120),(1287,14630510638),(1288,14698561690),(1289,98416760938634),(1290,1139547061408858332),(1291,2842911),(1292,123709823385745),(1293,15101296785),(1294,576527280542302264),(1295,4722929499351238295608),(1296,576514084926357536),(1297,4722789871818260496410),(1298,38689574254288856049926223),(1299,1094503917571137582),(1300,108207716328559133046915118),(1301,1099011915513651410),(1302,1292566082363932698),(1303,2454431560583631633385445453561890),(1304,1139544860908822701),(1305,423369154654109718),(1306,120410080518298),(1307,931039717589282765553613455432),(1308,132506990739625),(1309,13356005721448725102666),(1310,1121528813870252208),(1311,12765709902292852490266),(1312,38689574254288856049901597),(1313,247615514129579594972783525894),(1314,134156726853715),(1315,104576031423286146071388189),(1316,132506722214096),(1317,10551960980964577091606),(1318,702645114417455128),(1319,62870636630567371377090700),(1320,1040449725517127830),(1321,123709823779005),(1322,114363102093451),(1323,157240296980512),(1324,284758853980834212433132970063),(1325,1044962122311319758),(1326,111225898279994892219064399),(1327,1288081172622163993),(1328,1085494518957285542),(1329,106390194929471083222999072),(1330,15906595026),(1331,1058472920455184591),(1332,118211594469399),(1333,70375053123654),(1334,4722789871266356789270),(1335,27918336094),(1336,34156139369260889318064208),(1337,594281945740359472264587477038),(1338,25569525854),(1339,4722929496601989464156),(1340,55616491349509745386070151),(1341,15200693646216236204092),(1342,594280736814521845436060844078),(1343,139103322103961),(1344,28455207006),(1345,4722875449008146071632),(1346,3514711),(1347,1139547061408850140),(1348,132506990280809),(1349,4722789853673566847002),(1350,4722911482203815600222),(1351,139104597410017),(1352,576512433108434966),(1353,24361566302),(1354,38690238400127003955519517),(1355,113813011087441),(1356,114363102478471),(1357,1058470171206344843),(1358,2810231495502911397005914355965486304850567214),(1359,968389382498762887),(1361,10551947470165225160721),(1362,238047623168022),(1363,133604756594787),(1364,1058472371370508495),(1365,188022797295698),(1366,1035945575999725770),(1367,14361673751),(1368,594281945740359474463745065006),(1369,1139543203385819169),(1370,79171347136545),(1371,12685041810),(1372,968389932321726666),(1374,75263564947476446159011886),(1375,129758143275051),(1376,120410483581126),(1377,129207717552338),(1378,316950432973840415854866948125),(1379,2028456387322359815825276063072266),(1380,104576695564620694282690589),(1381,31133308234819159082614806),(1383,133597307232307),(1384,15100780689),(1385,576512431497625622),(1386,123709823778973),(1387,134156727500883),(1388,132506722246864),(1390,134156726722611),(1392,111838699131638170830815314),(1393,14462706768234112671750),(1394,1715904447336759322),(1395,139104060407969),(1397,139104395952289),(1399,896368328807712184897381187659),(1400,12322888963682485272655),(1401,58491163808906188670820013388704907310),(1402,120410483581070),(1403,1094504467595583709),(1404,120960977158227),(1405,120960977617105),(1406,20771479616325677961960456857401491490),(1409,12765709900643585114141),(1410,1139545411738632373),(1411,1139547061408727249),(1412,968389378673074311),(1413,1094504467595583690),(1414,1427416492866818277542650877824179688400617506),(1415,9335137988660507156526),(1416,132506990542993),(1417,139104060407965),(1418,139104597278877),(1422,12322934001328496173130),(1423,111838699131638170830815282),(1426,316941969976585266137389023254),(1427,968358042658750510),(1428,1089992070801309898),(1429,1090000317541212374),(1430,132506923581659),(1431,9298276039463637147858),(1434,139104060145821),(1436,9335169527061703123164),(1437,1540347077346385990),(1438,13466573562360965169186),(1439,11879669898),(1440,132506722107537),(1441,132506252443808),(1445,1139544311555596466),(1447,851274898848587915),(1449,7674759853358191853704),(1450,213862662848611),(1451,111833755868118619438080050),(1452,120960977158219),(1453,85220741857312),(1455,127558852821160),(1456,995365892903387165),(1461,1121530463204507694),(1462,1139539913106604205),(1463,139103993299132),(1465,4722875442960160907296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209542,get4 s2209542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e18880e707c9 0xce41a083810ba6 0xe642a6865b0dca 0x274c232859d0716) (w 0x1a743878a850e32 0x22d453783b7077e 0x1f4c274870b112a 0x1e443e287cf153a)) (q (w 0xa43e387db0faa 0xd4c4c046e58f92 0x70c5778ab09303 0x156448e86090cc2) (w 0x274c232859d0732 0x2254537869d0e1e 0x1f2c4c087d309d2 0x1f3c248855d0dca))) (q (q (w 0x14c401487c70f8a 0x12cc3ed85730faa 0x92a2aec7cd002a 0x13a428e821b03c6) (w 0x1b0c31487d314e6 0xe741cc87330cb6 0x1bf423285810716 0x22542ac869d0dba)) (q (w 0x1f1c3e287cf13be 0x1f543e884ab0052 0x150c2a689de8497 0x1f2c1e586130906) (w 0x5425987db0496 0x1472125c55d0f9a 0x2bf40da85a30436 0xe6424c865703be)))) (q (q (q (w 0x150c232858108ee 0x1b7437e870f13da 0xedc2a6855b0d3a 0x277c44a88f7076a) (w 0x1e443e287cf0e16 0x184e3ea87d10956 0x11941c586c10701 0x225445a869d150a)) (q (w 0xa43e387cb06a6 0x78c2ea46298a62 0x196c28e85810436 0x156436e86fd0732) (w 0x22545398a710ab6 0x18a43e984e913be 0x12ac12587c90c26 0x1f3c3ed855d0fa2))) (q (q (w 0x543e687910f8a 0x2882125c4b30faa 0x1f3444a88b50f6a 0x1c8c01487c70646) (w 0xa43e387cd0646 0xa451387c68abb 0xe040738a428c27 0x143426983390682)) (q (w 0x182437a81c30a66 0xe2c1cc891d061e 0x1bf454289d308ca 0x22d453783b70d3a) (w 0x184c3e9870b112a 0x14c43c887c50f9e 0x1f1c248858d0faa 0x1b8a073c7c90052))))) (q (q (q (q (w 0xf440be87750882 0x1ccc57a830f9272 0x11a4232838b073a 0x39c3e588990a67) (w 0x1f3401487c70aba 0x5412584b30faa 0x11dc34c840a81cf 0x124c1888a7d0262)) (q (w 0x277c45a854d0e32 0x11a4232838b0f86 0x157601487c71132 0xd4c1888a971619) (w 0x11dc2418a29099e 0x221c446854d0a86 0x1f3c34e86a10d66 0x14cc3e887d50f22))) (q (q (w 0x1f2c1e5858d0faa 0x14ce01487c70aba 0x157645a87190819 0xce43e186138262) (w 0x18a601487c70702 0x1a664ef8aa714f9 0x18a4188870b076a 0x1f2444c84650716)) (q (w 0x2a1459d46298a66 0xe1c18888b50d32 0xe2c1ce8733061e 0x1f1c44c846908ca) (w 0x14cc3e487d50052 0x92c07386290f96 0x39e00a87cd0966 0x113a125c35f0a4d)))) (q (q (q (w 0x12c2187c3491572 0x1f2423486a9115a 0x14ce3e68abd0967 0x60c39983ab1681) (w 0x1f3401487c70a66 0xe02299c0e7097e 0xc441d186298692 0x243c22783b507c2)) (q (w 0x249a227c7c90d3a 0x113e22784650716 0x1eb429385830785 0x1ccc1d58aad06be) (w 0x113c2418a210306 0x14cc55e80290f8e 0x1f6407380150f9a 0x1a7c0c18468889f))) (q (q (w 0x102449c892b0e66 0x1f2c52883b5079e 0xce41a58347164e 0x14ce19188f51156) (w 0xf2c49584930f95 0x1c7c5378a2107d2 0xc3c1ff85330906 0xa43e380150f9a)) (q (w 0x39c1d1844f0ae6 0xfe2187c0290f8e 0xc3e187844f0ae6 0x28e2249c35f13dd) (w 0x100c3e545338982 0x22b452b83ef0796 0x282234cc4690d52 0xa43e386990646)))))) (q (q (q (q (q (w 0xa43e383a30ae6 0x3ac1f744b38966 0x1a661c38939079e 0x113c1878ab30965) (w 0x5600a87cd01ce 0x39e28d8a0308d9 0x176426a84ad0dd1 0x29bc5408ab113a6)) (q (w 0xa43e287cf08f2 0xc3e3e987d509d2 0x18040b8811511f9 0x108c3e5841f116a) (w 0x1f1c3ed87cd002a 0x12fc5af444f8052 0x1a8610584d88967 0x2942360c3d10dc5))) (q (q (w 0x14c4a5802107ae 0x1b0e19188f5070e 0x100a371c3231155 0x16ca201c7cb0c06) (w 0x2942372c8f506be 0x15e2374c0c30176 0x2a1437746f58dfa 0x1c2e1af83808ddf)) (q (w 0x15342b189df0fb1 0x1ed61a384148e47 0xd1c47f85db0829 0x226600a841f0bb7) (w 0xa43e38403089e 0x100c1c5889a8807 0x280c29044038f9a 0x23f61918ac0889f)))) (q (q (q (w 0x108c3e5841f1196 0x1f1c3e680150fb6 0x4dc5ac490f8052 0x2bd4273893909a6) (w 0x29bc34389d30a56 0x1f4c3e8830f08f2 0x10b420f870d121e 0x1dd40c187330fae)) (q (w 0x1f6c21187cb0862 0x1f1c3e68403002a 0x60c39983a50052 0x1f3420180290f8e) (w 0x1a1e49c8ab4861f 0x1dd418786c115ea 0x1f6c21187cb0862 0x1f342018015083e))) (q (q (w 0x1cca187c0290f8e 0xc3c01487c7074a 0xc3e3e684030306 0x1bda386c3bd07c5) (w 0x1a1c3e48387077a 0x100c3eb87cb0d86 0x1a1e01487c70f9a 0x4543748aaf02e9)) (q (w 0x6043aa80cf15e6 0x107c45a860111b6 0x10943ba830f08c6 0x1f1c3e68403002a) (w 0xe943e586870052 0x100c55a80290f8e 0xef41f046878f9a 0x1f241fa87d88d87))))) (q (q (q (q (w 0x5d42a680e913be 0x1f0c17681310b62 0x1dd420f81810eaa 0x100c1878015084a) (w 0x1a1c45a86010f9a 0xe9434c46878f96 0xc4453546998646 0x1d5434c87c9070e)) (q (w 0x1f1c3e684030302 0xdb40b346998052 0x24e406782ed0b66 0x5dc0c087550d32) (w 0x10943ba83a50806 0x5420f830f0f9a 0x2c5234cc0290f8e 0x1dd420f86990e46))) (q (q (w 0xc3c3e68015084a 0x1f2c2018687156a 0x1f3400a8b0f0f9a 0x22643e34015861e) (w 0xe9418780150052 0x1f3455a80290f8e 0xef448540158806 0xc4449e430f81b6)) (q (w 0xd1c3e4838101b6 0xe8456a440387e2 0xa43e380150d0f 0x1bde172815c8d33) (w 0x1a6600a84450d31 0x1f6c3e5842b0a69 0xb3a29ac6990eea 0x2d6c20b469991ce)))) (q (q (q (w 0x11d41c0817707d2 0x541d08437068e 0x52391c0290f8e 0x1d5244cc535086e) (w 0xe84201c3f70806 0x5dc01487c7002a 0x239c389801491cf 0x541d0889908ea)) (q (w 0x14d439180290f8e 0x11d40bb84028a6b 0x5643eb4403886e 0x1c7a29ac0150a6a) (w 0x110c54347138906 0x11d40bb87928e47 0xa43e383a10886 0x16e445680150a6a))) (q (q (w 0xdfc2da47938f96 0x14ac29381f30b06 0x22942c048998a02 0x1e4c21c85da914b) (w 0xa43e383a10a6a 0x160c30b4015802a 0xda42d74029898a 0x13142c1837f0a6b)) (q (w 0x169c2818b6a8c2f 0x1f6444c86170a4e 0x1f6c2e287d50b86 0x28e41bf46178b7e) (w 0xd8c01485010b66 0x1f542e187d90053 0x185c2df87db0b8a 0x1e4e2b485ae86ff))))))) (q (q (q (q (q (q (w 0xc3a1bfc37f0f99 0xfdc3e4875502fe 0x12fc09d87d707e2 0x96439985bb0fb2) (w 0x239e00a85bd0faa 0x13dc3e48a590fa5 0x1f642de87d507e2 0x239c29584e70b76)) (q (w 0x12fc3e8813b0fae 0x1f642de87d50f8e 0x1f2c56c80150b76 0x1f6c2de87d506fe) (w 0x1f541bf83ad002a 0x4ee00a87db0b7a 0x1dd4399811d035d 0x6740cb819f0eaa))) (q (q (w 0x242e221847491cf 0x11c4487c4fb0b59 0x13403b49398b06 0x13ec1b78b6d09c2) (w 0xce419d87d308e2 0x242c0cb819f11ce 0x4ec1bf87c70f96 0x6141874077802a)) (q (w 0x1ccc2d982ed0eea 0x286c3e487550fae 0xfdc1b1815906ca 0x36451948e787e2) (w 0x1f6447380769297 0xdfc3e587d50b82 0x1c0a03bc13b002a 0x1f4c18b887908f2)))) (q (q (q (w 0x12a425f89390fa2 0x14043e487d70a4e 0x1f2c48583f102b2 0x22a381c37f0f8e) (w 0x175419080610026 0x17ac32d82b50cba 0x153421483910afe 0x16d4206837904ea)) (q (w 0x17a433786b9112e 0xc0c248892b110e 0xcec11f81f304a2 0x27bc2fd85fd0bfe) (w 0x14040b887d30a56 0x1dd4399811d0e46 0x6740cb819f0eaa 0x1f5c23a81770f52))) (q (q (w 0x1f3c25481590886 0x4e3ec87910f8a 0x149a045c5670b61 0x16ba009c0130a02) (w 0x1c0c00942b58ace 0x541bf87c70f96 0x1b3a009c0770276 0xeb4009413b8ce2)) (q (w 0x4e00a837f00ee 0xb3a03bc9ff1591 0xe8c30b43038bba 0x1dca1bfc5c50faa) (w 0xdfc00a44298a06 0xef43d8437f8026 0x5643eb83f10f92 0x15fe00a85bb0fb2))))) (q (q (q (q (w 0xd741b486951559 0xfc42bf84750b6b 0xe9c2dd87d90f96 0x4c00a85bd0faa) (w 0x15fe3ed837f0f9a 0x1d543eb868308e9 0x56422183a10f92 0x4c3e583f107ee)) (q (w 0x4e2bf837f0f9a 0x15fc30bc15905bd 0x4c3ec85c10faa 0x110c1bf87cd002a) (w 0x4e2bf837f0f9a 0x1f641bfc43d1131 0x1f6c2e287d50b86 0x1f543ed80290b7e))) (q (q (w 0x170c2e285bf0fb2 0x1282014c013002a 0xc4418b87d1097e 0x121c0bb80db127a) (w 0x1f2459587551686 0xfc41fb8159086e 0x16f42dd87d50fb2 0x1f0c08d81ae8aff)) (q (w 0x22643ba87330faa 0xfdc3aa8197033e 0xfc40ac8b290672 0x15fc3ed843908ea) (w 0x1f3400a80130f8e 0x10e430b41af8052 0x185e3ec85c10faa 0x1f342bf87db035e)))) (q (q (q (w 0x4c00a87c70052 0x1a0e1ad8b28835f 0x6bc0ac861707e2 0x1f342bf87db0872) (w 0x4c00a87c70052 0x16fc20187cc8053 0x17141bf87d4835f 0x564465437f8fb6)) (q (w 0xdfc3e683f10872 0x4c00a81af0fb6 0xe8c3ea41af8052 0x6bc1d087cd0b8a) (w 0x176a0d7c029002a 0x1f6c3ea8439074e 0x170c2dd85c10f9a 0x5401481af0fb2))) (q (q (w 0x15bc2c540138026 0xa623b8498802b 0x6be2ad855915f9 0x13921bfc1270815) (w 0xb742d144038902 0x15fe19288aa8adf 0x12de25a84b715f9 0x176e094812d0ba5)) (q (w 0x185e095812f0ba1 0x101235cc3b1126d 0xa1c2d844058046 0x106c06184148e07) (w 0x1dce06d890c8e67 0x126a3bac3a908e9 0x59a3c8c581113a 0x293a05ac163016a)))))) (q (q (q (q (q (w 0x16ca3d4c0a303f2 0x28ea3d8c229045a 0x49c4b447c3948a 0x47422c81708f8f) (w 0x13840e082108f97 0x152c2a384830ae2 0x211c2a783dc8f9f 0x10f442582dd0f9e)) (q (w 0x29944248733083e 0x242db83f5068e 0x26ac37480c1022a 0x4dc3c0894d079a) (w 0x27021eec8bb0fca 0x2b923e7c91f039e 0x153427085a103fa 0x211c2a585470906))) (q (q (w 0x212c16e87cf04ce 0x2994399841f087a 0x30408a85b7068e 0x26ac1e686e9129e) (w 0x1f9409b8781129a 0xf744db80d91176 0x281c1b284dc87bb 0x1f4603e83848f9f)) (q (w 0x1f4e20b80bb0f4d 0xb744b4899d13cd 0xc9403d83868fb3 0x226621e841890f3) (w 0x26ac4a68a9f0fa5 0x13c20b47d39176 0xd541c0838906c6 0x1f4e1b187d28713)))) (q (q (q (w 0x2a6a465c2670a71 0xc943d388e786ca 0x26b44d584dd129a 0x24341b28a06921b) (w 0xf341e5848509ba 0x26b445d89ab129a 0x9ec2f08662921b 0x1f4c1c0427b8686)) (q (w 0x22ec4a6838907de 0x22ec4d583471356 0x29541ee87a68713 0xc9420e841506c6) (w 0x114c4a68389068e 0x14da1c4c9ab1176 0xed430d8983135e 0x22ec1c483cb108e))) (q (q (w 0x8ea1eec453129a 0x212c1ee87d3839e 0xf7622988771382 0x724104820104f5) (w 0x8e451d853d0a6e 0x245c363896f0476 0xf744f586e70dba 0x12143e789c512a2)) (q (w 0x10041b885b70922 0x211c1da87a5107e 0xe041b2838b0796 0x1ec43b89c10826) (w 0x22ac1e6804f0f4e 0xe244a683e91176 0x8e20e4c4531356 0x138437381fd122e))))) (q (q (q (q (w 0x129c25484870a42 0x21dc0e48841094a 0x8c03d83651382 0xe04027838b0f4e) (w 0x26ac2db84131156 0x22ec1e583cd08a6 0x7261c4894d07d2 0x9ee45d89ad0835)) (q (w 0x16dc1eec6230475 0xe941c589c110ee 0x12a40e283470702 0x114c4d584a1094e) (w 0xe244a683e91176 0x26ac1aa841a8c47 0x106a373c1c91176 0x1f3e0e488bb06b6))) (q (q (w 0xce44c882070fc9 0xfa44d587cf0702 0x253c4a889c51382 0xe241e584870c46) (w 0x72413d894d1176 0x1e9c03d845310ee 0xe241e689ab0dce 0x26ac455894d1176)) (q (w 0x7261c4894d07d2 0x9ee4d583471175 0x9ec311c3a30701 0x26ac1f481c9108a) (w 0x7264a6838908a6 0x9ee4f582071165 0x8ec11f8877130d 0x73c24e86bd122e)))) (q (q (q (w 0xc4403c89c106d2 0x2a641c083850f4e 0x23d44a783cd08a6 0xe240e484111356) (w 0x24344a8894d1176 0x26ac47a894f0796 0x22ec1c481c90822 0xd8c0e44389929a)) (q (w 0xd8c20d41c98712 0x152c4cf85428713 0x1e9e276859e8dcf 0x152a197c32f07dd) (w 0xa242a547cf8796 0x152a459c3cb0a86 0x22ce1e588b304de 0x128425381ef03a9))) (q (q (w 0x22ee31e82ce83df 0x24363f282071085 0xb3249cc47709b1 0x18f4165493d9366) (w 0x8e24a6c2390c7b 0x19f426e494f93f6 0xc8c253467d89ca 0x26061c4838492a3)) (q (w 0x16c24c3c32303dd 0x11e429b45358a6a 0x267612487349323 0xee618383b9063d) (w 0x14ea44ec89d1349 0x245c11b499f9306 0x26b613382a09357 0x26be186848912f5)))))))) (q (q (q (q (q (q (q (w 0x11ea4d9c3230949 0xda427149b7839e 0x8f2271c34d0836 0x94253463d8c7a) (w 0x12a428e40258046 0x27160e788409383 0x277e1c584a90a59 0x27ae12f82d70595)) (q (w 0x25ea4fdc8f90391 0x52a030c05f00c2 0x14e2090c1210192 0x2adc2d749ff88f2) (w 0x15142a180c509f6 0xd7c2724a038ac6 0xfa41964a2789be 0x8440018a9b03de))) (q (q (w 0x6fc1b284f70992 0x314513826f0382 0x29161a882109453 0x162c5148a5789ba) (w 0x289c13788c90382 0x28a62a28543018a 0x148252cc9410025 0xe4c0734a6b872e)) (q (w 0x1c405140e78b8a 0x1f7c08d877a94e3 0x1fb408d878894e7 0x2a1e27c84de94fb) (w 0x297254bc0e91465 0x276c2dc4a5d8b8a 0x2c003866493b7 0x2c0038796953b)))) (q (q (q (w 0x22fc2a24a9f801a 0x14a41b2852c9543 0x2abe24084a6954f 0x129a558c4810945) (w 0xe7440a4ab38622 0x10943c74ab5872a 0x13e44ac4abb8846 0x1ce03980a292b3)) (q (w 0x1dda55ec3ad0a59 0x14a2560c7e5084a 0x1ac40e14acd89ea 0xcba56cc5d515ab) (w 0x10c441e432f879e 0x205a55dcabb0efe 0x158c2d749e393c6 0x26c1b380a095b7))) (q (q (w 0x2b7e19e8a428143 0x258256bc54d15ad 0xe4c23549619576 0x2b96255851c9577) (w 0xc12574c3ef027d 0x26d2576c1eb03d2 0x16ca4dac4f5160a 0x12fc2944aef86c6)) (q (w 0x2bf6128852a95e7 0x89257fc6ed0a79 0x13d42d74b018716 0x2c3615e858a960b) (w 0x2a0a587c33b0819 0x28a2541c5bd09d2 0x10f42d64b158902 0x2c6610384d4962f))))) (q (q (q (q (w 0x2c6e0de84cd16bd 0x2c86196800507a5 0x9ba591c8df0475 0x7a45af4b278012) (w 0x2cce2408a029663 0x173a59bc00303dd 0x170c43a462b8c56 0x2a0259dc9331096)) (q (w 0x1572451c4791146 0xcec434455d824e 0x2d1e36e851a968b 0x2a4246cc8d90b3d) (w 0x14f25a4c2ad04be 0x1bbe1de870d0dde 0x297a5a6c4c5154d 0x276428f4b5182f2))) (q (q (w 0x225432a86dd083e 0x111423a4b5b8726 0x2d8e21d88d096bb 0x2d961ad836509c1) (w 0x10dc47c4b6788ea 0x2dae301817496d3 0x2bba3e8ca990fa1 0x116438e4b7186ca)) (q (w 0x1ee600687b88e3b 0x279a4f0c5bb13c1 0x117455549e78b7a 0x1c3622a870c9557) (w 0x2c0a523c457148d 0x115c5644b0388b2 0x2dd622c88b89593 0x12c2348c1790d21)))) (q (q (q (w 0x114407344b188ba 0x26be0d489ae81cf 0xf1a55dc5c51575 0x16f43ec43c78616) (w 0x25660de89588fb3 0x287a546c5c11519 0x171432a4a1f8b76 0x12de24584b68cab)) (q (w 0xc3a0d7c48d035d 0x122c517430f88b2 0x1dce22e8772945f 0x2d6a565c45b1595) (w 0xc0404b5b88a2 0x14079407f80fe 0x1714256408181e2 0x3ce22a86c281e3))) (q (q (w 0x2aea256c4511639 0x170432346c388a2 0x195622886548c8f 0x9ea512c4571449) (w 0x17145ad427b8b7a 0x212c0be878e9577 0x2d6e2b88544963b 0x1062584c0211611)) (q (w 0x12043904b77883e 0x11e424c47219116 0x2dee1a9898096f3 0x2df640d83950e99) (w 0x11f25bfc3170935 0x13342514b818d62 0x218425588749707 0x295e52b84de970b)))))) (q (q (q (q (q (w 0x24945858059167d 0x173c5aa84d4967f 0x2e1e149858a96ab 0x2e2639f83971019) (w 0x1c005800d0d35 0x2e3619684a69717 0x2e3e414854f1059 0x13625c8c0bb01dd)) (q (w 0xef429b46cd8d9a 0x98e2b682629727 0x1a6c477854f1539 0x1a6e003800b001a) (w 0x1c005800d0361 0x1d241cb8816972b 0x78610b81e0972f 0x52c06480cb00c1))) (q (q (w 0xf2c2a14061829a 0x2dde1da8b769733 0x29d62dd8a7513c1 0x2b5e2058ad70b41) (w 0x22d444a87190e1e 0x2e7612b89f29737 0x2e7e15e84c30029 0x14e25d0c2670545)) (q (w 0xae45ca48d991b2 0x722586c58b161a 0x11643af4ba3886e 0x1d6a5d3cba3174b) (w 0x343a94ba988be 0x16c25d5c0070016 0x1c3534a319462 0x6b25d6c00d0016)))) (q (q (q (w 0x1e6a5d7c00d000e 0x2ec6006800b000e 0xee25d9c1cf1021 0x16a42944bb587b6) (w 0x2dc42964bb78b16 0x14aa5dcc257098a 0x2ef62808bbb95de 0x162a5dfc5010b5d)) (q (w 0x1dfa5e0c5af0a46 0x5c45ba8bc38236 0x2f065e08bbc978b 0x1bae29c86eb046d) (w 0x12cc32c8479039e 0x81c5ca823f04ce 0x2eb43cb8251112e 0x1c54e81ad134e))) (q (q (w 0x15a45ca800d0016 0x2ee45e0854d0ac6 0x19125dccbbd04a2 0x1264322c5390952) (w 0x11e40e788a10dda 0xb2c32c86410c7e 0x225c13382070966 0x2a7c16989a7175a)) (q (w 0x1ee44908a9d035a 0x340058007172a 0x225e5dc82e705d6 0x1e1a5e0c6ed0bf9) (w 0xb2c16682070236 0x2f1e5e285fb11d2 0x27425e4c5630b15 0x24a423349d1840e))))) (q (q (q (q (w 0x203419d882e9797 0x2f0e0988bc2979b 0x225c12b84c5176d 0x162429448979772) (w 0x16ba5dbc8970602 0xbec2944bb98b0a 0x225c5db8bb9179f 0x2c644ea82a0976f)) (q (w 0x162444b49d5839e 0x10a621488969773 0x2a7c133847913a9 0x2ee42148b5f0cb2) (w 0x1c5d689210cca 0x2e5400587b9001a 0xaa427384f50a06 0x10a644b82bd0572))) (q (q (w 0x79425e83db1401 0x127429e8539066a 0x11e410382370932 0x260c31a88a11206) (w 0x73c13382a10c62 0x10a62148bb6912f 0x275607480d90eb9 0x183e151860f05a1)) (q (w 0x2c006800711e1 0x2ede08e87769403 0x2ee60bf81810e7d 0x2f4611c88b716e9) (w 0x19625e9c00b001d 0x1966005800d000e 0x255a54ec00d1539 0x1d5c3f480d9039e)))) (q (q (q (w 0x8e446f837897ab 0x139c19c84d691bf 0x73c4d585b897af 0x81c0c18bd09357) (w 0x2f6e1d5852c97b3 0x1b0a5eec3cb1421 0x117c2d248939126 0x2f7e2de8a808b4b)) (q (w 0xc125f0c0e90549 0x175c0bb82a10552 0xb4c16388f702e2 0x2f9608d8b5097c7) (w 0x2f9e0538265054d 0x123c0ef827f0369 0x2fae50b8b0297d3 0x26b25f6c1c70475))) (q (q (w 0x1bf431c857b092a 0x216224ac8950b72 0x2fbe11d88bd039e 0x1b825f8c4e91631) (w 0x10325f9c5bd072e 0x10b432b46998d32 0x2fde216865a97eb 0x2b662a7855b15b1)) (q (w 0x13c25fcc4b50cb5 0x175210cc51d0432 0x12625fdc2b1055a 0x232a5fec4ab039e) (w 0x259a5ffc829171e 0x271c26a496780f6 0x26f64de83c49803 0x73c411848114c1))))))) (q (q (q (q (q (q (w 0x4b42e44a61838a 0x301625f858a9807 0x30062748c0117bd 0x16e2603c3b30a55) (w 0x4c451f43038606 0x28fe19c8353103a 0x13824b8c4a912e1 0xd342704c098692)) (q (w 0xd4c4a14c0b89ee 0x153450e4c0d827e 0x4c438d4c0f8a8a 0x152a608c81d1286) (w 0x24ac56b4c1387a6 0xba43cf4ad79236 0x10ec0cb88d0982b 0x45408d877d182f))) (q (q (w 0x306e1d087ac9833 0x5d260ac2e51829 0x207260ec2cf11d6 0x172260cc1311832) (w 0x108c5924c1f81ca 0x114e2df84530262 0x25fa592c4c11599 0x285c523497f8a9a)) (q (w 0x308e1628a909843 0x454098841b1039 0x309e5b88474984b 0x2d5a2b0c3db0ac1) (w 0x29bc38d8983022a 0x10e44a14b579822 0x4cc5454c298392 0x30b62b185b09857)))) (q (q (q (w 0x1e7a617c3630709 0x236c2344c3185d6 0x209c4988aa69867 0x209c4988abc986b) (w 0x28a427386b4957b 0xcd425e46b5924a 0x1c6a25ec499093a 0x16e431c826517ce)) (q (w 0x2f6e2548bda97cf 0x72a61bc4e71631 0x17442e786af08fa 0x120435a4c398b92) (w 0x11ec2ab85388d6b 0x174c2e886b1036a 0x2e840e681c7014e 0x190a2abc267135a))) (q (q (w 0x46c21882cf1866 0x5dc0c7877d0b7e 0x2f6a218c81f0392 0x148c5af4bdb84b2) (w 0x25ea619c481167e 0x37c0728c3b8562 0x71c10e897a987b 0x8e411e85a3039a)) (q (w 0x4b440e841b083e 0xb3c13281150262 0x20843fb82cb13d6 0x15645174c3f8f3a) (w 0x167c46084991883 0x208c2738477039e 0x7fc20184e109ca 0x1fdc51f8c3f03fa))))) (q (q (q (q (w 0xc1261fc5bf0f3a 0x15145508b5b0526 0x8fc0e788230902 0x8e411e843104ba) (w 0x30e2218c82d0596 0x97c164817501ca 0x3941568c3a9873 0x2f9c61c82a70542)) (q (w 0x18e445a8601039e 0x81447b89ed0b72 0x442ed4c3983fe 0x118c5fb81ef02e2) (w 0xdf42d183330622 0x249419c84e706f2 0x30e441184810806 0x231c3ae843103fa))) (q (q (w 0x20843fb8c3f1012 0x180441587c90f3a 0x245c45a87190ce2 0x225438785b90bba) (w 0x16fc0e488f713da 0x133c298882d103e 0x30ee4cc88228863 0x26041e94c3f8f92)) (q (w 0x244d180550dce 0x310e24084030cfa 0xb0c1538c3d0541 0x208c61f81cf040a) (w 0x20843fb8a3f1886 0xb5c16d87c90f3a 0x232251fc7e1105a 0x12045c68b5b000a)))) (q (q (q (w 0x73c1828823056e 0x8e411e823f038a 0xa825c6c18f0f92 0x173c61fc2b1038e) (w 0x5d406f80e50b92 0x8141638c438586 0x28fc463875d171a 0xb7416d82d70efa)) (q (w 0x20843fb843105a6 0x180441587c90f3a 0x18e448b88b50e32 0x207c2df81c90b72) (w 0x2c62218c7e1105a 0x1ac42e781c3043a 0x7340e385db0b92 0x30ec24888bd047a))) (q (q (w 0x1fdc1678129025a 0x27ac298879d1042 0x28fe4168825040e 0x166c0c18b010a55) (w 0x2c64413824d09ce 0x1ac431381c317e2 0x8fc0e385d50bc2 0x1e7441088bd047a)) (q (w 0x27ac53789d3122e 0x16fc2dc85dd040e 0x994545459b85b6 0x12442cd4b018252) (w 0x20941038a3f1876 0x245c3e485310862 0x29bc4e985b90bba 0x724416881f0b7e)))))) (q (q (q (q (q (w 0x71c4d744318fc2 0x4b416d823d039a 0x27ac5808a8b0596 0x166e2dc85dd122e) (w 0x29d451fc41f16ad 0x37c07289ae96af 0x73c24a82a70562 0x125613385b90c72)) (q (w 0x2fec2ea81c71359 0xb5c24a847b0d62 0x1e7441084cf16ae 0x7fc10285b90c72) (w 0x209224ac2670b36 0x99c2cd8495040e 0x10c44148b8f17fe 0x1f2441588f70dda))) (q (q (w 0x207c2df81c90fc2 0x90c61a4431905a 0x7340e385c90b9e 0x8e411e823f039e) (w 0x1e7441087f7025a 0x8f414f81748b37 0x1f242cd8a8b16af 0x245c45a86011602)) (q (w 0x16fc2dc85dd13d6 0x300a2cdc7e1105a 0x76c60a4b018252 0x5f44bc83050efa) (w 0x5d40b880e502ee 0x1e7441087f70592 0x12f25c6c81f0392 0x11f42cf84990a1e)))) (q (q (q (w 0x1afc2e786af04fe 0x3940f185c90ba2 0xafc5c682a70542 0x231c11d875d047e) (w 0x15cc3ce88210fee 0x18040ff8205040e 0x16e431c8917116a 0x23dc4f688950e1e)) (q (w 0x16fc0e481cf17ce 0x14c435a8823103e 0x1c3c103882503fa 0x207c2df81c9112a) (w 0x173c11f8bec8d6b 0x5dc15f85c9060a 0x5c43ae80df01ca 0x20843fb88c702ea))) (q (q (w 0xb4c16b82c70f3a 0x180448b86b5171b 0x20b42df88b50b72 0x207c2cd81ff040a) (w 0x166e3e487e10392 0x7340e38b010b9d 0xb2c4f5823d05b6 0x16e42ee89171516)) (q (w 0x9fc51f85a08d6b 0x78c0728b010b9e 0x245c4d682a70476 0x7fc44a870f0c72) (w 0x20843ce82670d6a 0x16e42ee89cd0fee 0x1ac45f48b1e947f 0x7342ab85db0ba2))))) (q (q (q (q (w 0x27340948a3f039e 0x1bb42dc85dd0c72 0x81c0ff820511ee 0x1e742df82670d6a) (w 0x7fc5c687f71042 0x180448b86b5040a 0x20a413388b50b72 0x207c2df84310b36)) (q (w 0x1e7441087f70392 0x10c63f0882d0f92 0x120458588e70cf9 0x240c3e489991046) (w 0x29bc09f8c0d0c82 0x20b441585bb11d2 0x13a44f988268aaf 0x67c5a1459b89ce))) (q (q (w 0x90c12088270e76 0x167c2d18ad9083e 0x8fc0e3859b1392 0x20844cc8239047a) (w 0x190448185bb0f3a 0x2094167863b0e1e 0x23a4537813f0aae 0x10c460c87c9059e)) (q (w 0x20b441585bb0fc2 0x180448b8b568aaf 0x22d42dc8a8b11cf 0x20ac2dd8c190f92) (w 0x272621887e1105a 0x250c4f9c43b11f1 0x1df40cb89c9027e 0x20b43f0855705ba)))) (q (q (q (w 0x120460745578862 0x30e40ba88230536 0x14c43ce88210fee 0x22d43008207104a) (w 0x30642dd871b04ba 0x28fe06f8c1e9393 0x2d5e2e78b1f82ea 0x18e44e482d71885)) (q (w 0x1fdc45a85b90c02 0x16ec60c879d1042 0x306a4e4c1ff040a 0x4fc4a18c0d0806) (w 0x81c41289c9171b 0x1f24415855703fa 0x155e3f08431105a 0x8f411f81cf1579))) (q (q (w 0x224423a49c98472 0x29bc2de89c897db 0x300e32088e91206 0x239e45a88e70b71) (w 0x5d4607c3f713a9 0x188460fc601182b 0x239c2de89c91873 0x239e60c8c0305a2)) (q (w 0x300e0cf843713f5 0x272611c82491391 0x30ee0cb843b13f5 0x1df44e482dd1175) (w 0x250c601873b1876 0x239e60c88e7027e 0x22d24e4c47d0931 0x11f425e4c43983e))))))))) (q (q (q (q (q (q (q (q (w 0x2af42ea86b10d8a 0x208411d823f048a 0x31162b985310f3a 0x8140e681c712f1) (w 0x22b458f4c4783fe 0x311412286bd0b9e 0x8ec3ce88210fee 0xecc27b852a963f)) (q (w 0x8ec11f8b1f0e76 0x310c2de8827188e 0x1e7441087f704be 0x20940ff82051832) (w 0x307c3214b1f840e 0x310e60c82cd183f 0x30646218c39163d 0x2af45308c32963f))) (q (q (w 0x16f40e788271046 0x18042eb88b5054e 0xb0c60781750bfa 0x81c4128c19163e) (w 0x20b4218855711ce 0x20945c687c90fc2 0x155c47381fd040e 0x1f84218882d0f92)) (q (w 0x229c2cd88248aaf 0x27842cf83b5083e 0x18ec376870f0a76 0x2534165823f0c7e) (w 0x27ca2cdc5bb04ce 0x166c16e877d032e 0x2e3c35a813f1286 0x1e7441087f70b76)))) (q (q (q (w 0x166e4148267105a 0x8f411f81cf1869 0xb4432089030472 0x2532453c2671832) (w 0x1df439d82dd0492 0x4fc4a18c3b1806 0x20ac45385bd0d6a 0x1e7441087f70b36)) (q (w 0x166e4148267105a 0x23dc24a86ed17fd 0x2e3c41685bb1052 0x1df421d8b28892b) (w 0x139c23b88d905ba 0x250c60684e109ca 0x20b42dd8b8f092a 0x1c6a24ac82904ce))) (q (q (w 0xb1c60a48a79832 0x99c45a8601114e 0x11dc51348d99052 0x260c166858f0a72) (w 0x306460a85fb11d2 0x20a4133882d11b2 0x20940fe84951056 0x12563e4859b040e)) (q (w 0x209424a8b2b1285 0x10c42ab859b040e 0x276a218c7c90fc2 0x2e040e54495840e) (w 0x155e13289790ba6 0x2484412825d0929 0x12a424c84771406 0x27b40e785630b16))))) (q (q (q (q (w 0x2b34413459b91ee 0x14e42b0853c905b 0x1be446cc47b0ac3 0x173c2ea860911cf) (w 0x15144bf84a2929b 0x814615497f8902 0x154405483c50ba2 0x29bc4c185390a7a)) (q (w 0x11044ec49db8ca6 0x4cc021881d09ae 0x276608d877c8267 0x8fc25484ab1059) (w 0x5e00b823b0936 0x209c11d823f1599 0x11f424c84a90956 0x5c1528bfb0d62))) (q (q (w 0x266410281ff0aae 0x1e7441087f7104a 0x5c4bd4557839e 0xa9c10281ff055a) (w 0x1fdc1658c3f0542 0x5e0e7879d1042 0x209400b82670aad 0x245c31c89ed1312)) (q (w 0x16e447b8be711d2 0x30c200bc1cf14de 0x7f4513482d85ce 0x12044ccc23d12f7) (w 0x16e448b8989104a 0x27ce2e180171046 0xab4530ca3f0b9d 0x2c642738b34957b)))) (q (q (q (w 0x4cc2e886af0386 0xb3c41289d905da 0x99414c8c4712fe 0x1e7441087f704ba) (w 0x7340e288230a62 0x12a428e882684cb 0x249425189a709ce 0x7f411a89d98902)) (q (w 0x99424a82cb104a 0x5c41189f3038a 0x221c53789d311d2 0x170c44a86dd11ee) (w 0x26b455e82a693e7 0x30fc3ce88210fee 0x154c29c4abd84ce 0x2c7e35781b508f6))) (q (q (w 0x73458f81290ba1 0x30fc10281ff157a 0x99c4e684950596 0x260c31c89f31052) (w 0x5c53785b911d2 0x1f843ce88210fee 0x170c0e484310f92 0x2b324f9c81f1056)) (q (w 0x12a4255882704ae 0x1e7c27a82b4957b 0x12ac55e8827105a 0x209c1288acc957b) (w 0x2af625484ab157a 0x2b6c49084fd0905 0xa84416879f04ba 0x166c15482b9057a)))))) (q (q (q (q (q (w 0x16e431c81cf0922 0xd4c25688088b37 0x304427288098672 0x1254165882503fa) (w 0x166c414848504ce 0x22d4537867111d2 0x10a441385c50922 0x2b362618b0c8b37)) (q (w 0x2b6a59ac2eb105a 0x11dc59a8b1909ce 0x10f42d84b818ac6 0x3141e1826f05ce) (w 0x19044e38b810a86 0x81c2b1825d0596 0x1f842188b33104a 0x2a4c5c04b8d8f92))) (q (q (w 0x2ccc4128b8d1242 0x208c21488270b8a 0x10c40e4881f0b36 0x2a4e4f987e10f92) (w 0x14f413f83db1379 0x202427284770a72 0x8ec1238c110802 0x1e7441089ad17ce)) (q (w 0x245c4c188b50ce2 0x125441285b90c72 0x23a416581ff03fa 0x202613385c514de) (w 0x13f410c84a91619 0x2cd42e885af0dae 0x14e429e854d015a 0x16343ce87f708ee)))) (q (q (q (w 0x209421488270b8a 0x128c27389c08daf 0x73411a86d709be 0x7f41028809038a) (w 0x260c36e88250596 0x225424a871b11d2 0x2a4c414826714de 0x7243f0859b1046)) (q (w 0x10a441385c50f92 0x166e40f843113e6 0x1b5e10d81ff046d 0x73c404c2c30479) (w 0x133c55e89c8937b 0x262441249c18a62 0xa845fd86b11382 0x18e44f686d7137a))) (q (q (w 0x170c2dc88f7122e 0x7243ce88211056 0x30b24dec1cf103e 0x26f44e0cadb06d2) (w 0x166c16984310fc2 0x245c11e49bd8f92 0x28fa4f9c5b91393 0xab42e789f3040a)) (q (w 0x26b4549c2a7187e 0x16e448b86390dae 0x20843fb882b0b86 0x2f8a55ec2670f3a) (w 0x245c4f987d3047e 0x171445a85b90c02 0x99c55e8429104e 0x1f840e789bd1052))))) (q (q (q (q (w 0x207c0e484310f92 0x245c40447d38b36 0x166c41585c30b72 0x1f843e481c9103e) (w 0x202454982a09013 0x1e7441087f70dae 0x18e448b859b0f92 0x207c41585c30b72)) (q (w 0x22f2404c7e10392 0x15344af49bd8436 0x139c2d784f3117a 0x182436c81c31632) (w 0x20944de85cf0baa 0x97412f829912fe 0xb4c2c6879d1042 0x14c40e381c51046))) (q (q (w 0x4c4057881c92bf 0x143c2794a938902 0x174c2a686d90af6 0x136427380430b5e) (w 0x1df255ec58d1632 0x2af2099c1230266 0x22f44de85d315aa 0x1e743fb82a3014e)) (q (w 0xb8a55ec2d30266 0x172459ac649023e 0x26f45c6c5cf0bc6 0x20940998abd055a) (w 0x20843fb8a8b1526 0x208c169858d0f3a 0x18e448b8a6f13a6 0x14c447b88870b72)))) (q (q (q (w 0x8d44ec8824937b 0x257c4de81fd040e 0x245c53789d31046 0x1b7447b88870b72) (w 0x71c0e681c5112a 0x2c7c09685d092bf 0x1fdc05382390436 0x29bc4c1879d1042)) (q (w 0x99c54585b9122e 0x86c11c49bd8b86 0x47c2a883c493b3 0xb8c29c853d024e) (w 0x194c358864908f6 0x276458f8bfb0bc6 0x133c4de8c231692 0x260c2c6879d1042))) (q (q (w 0x2a2c2dc891714de 0x2872329c5c304ce 0x172410d85cf0502 0x1fdc5d080a7117a) (w 0x18e448b879d1042 0x3092053c5c30b72 0x135c3be83390892 0xab45c6821f05b2)) (q (w 0x194c4128133014e 0x1e7441087f71516 0x29bc4e982d30b1a 0x29e41482670b86) (w 0x14ec35885530ba9 0x2c7c4ed80a908f6 0x17440ba8a6f1306 0x8140ff82c7163e))))))) (q (q (q (q (q (q (w 0x20a413380a7040e 0x20240e681c712be 0x22d453786011306 0x20843fb882b0b86) (w 0x10c43e487e10f3a 0x1f4c2cd881f0392 0x24845c08824814f 0x97413388291666)) (q (w 0x166c16989c08aa7 0x239a329c0a70862 0x28fc36948098d62 0x17540f181e70432) (w 0x27cc10382051012 0x1b5c15082a704fa 0x260c3ce88210fee 0x16e431c891714de))) (q (q (w 0x8662e288950dba 0x275415f81990609 0x8e411f82490e76 0x1e743fb85da8daf) (w 0x147419b84ba91cf 0xcde10d821f0a3e 0xcdc2f18b35135d 0x1be440485610266)) (q (w 0x308c13e88e70d8a 0x1e744108a8b0dae 0x209c2b982d30b1a 0x16e448b89830852) (w 0x274c2a988950dba 0x2e82099c82314de 0x1ac42e9827d0152 0xa0429c853b08f6)))) (q (q (q (w 0x81c10281ff129a 0x8640e681c70266 0x18e42a986531052 0x29bc2dc89d31306) (w 0x1f843ce88210fee 0x208c2cd81c90b1a 0x17143e487d30ae6 0x10c40538429104e)) (q (w 0x13d429540a7903e 0x23a460c82ce8153 0xeb405441338c36 0x4ce099823c8433) (w 0x1bf444a80af1285 0x73c411848112fe 0x275219bc829038a 0x16a43cf8aed033a))) (q (q (w 0x24945a5854509fa 0x208c152848112fe 0x23dc00b8639110e 0x5e19b88290b72) (w 0x95c41682b50f3d 0x86627a821904a2 0x186431786b30aad 0x303420144bb84ce)) (q (w 0x26922a9c8291046 0x209c2a984bb0dfa 0x4cc0fe80170432 0x20a412e8825066e) (w 0x81c099401784ce 0x274c44382648267 0x20a453788f711d2 0x1dd2132c1cf04ce))))) (q (q (q (q (w 0x5fc0b544bb833e 0x180425d873b0aaf 0x29fc167875d0c86 0x99409f8c291832) (w 0x5c1038133053e 0x99660c8c1c802f 0x20941038133053e 0x16dc2e088270432)) (q (w 0x5e1338829002e 0x4ce09f8a7f13a9 0x30a425d45618c66 0x1584124873b027e) (w 0x170419b89c90b72 0xcde4148219104e 0x250c505854d0af9 0x1c242cdc5b90ac3))) (q (q (w 0x22b42ab46199392 0x12ec384875d0e76 0x4fc614856114fe 0x18640e7895f053e) (w 0xb0c16282d31052 0x2d0a2abc267002e 0x18660ce85618886 0x18644ea89770549)) (q (w 0x25e41a086aa8c67 0x1df440e82d902f2 0x1fdc20f84470872 0x16ca329c79d1042) (w 0xa7c32986ab8a02 0x1d7431981cd038e 0x155c2e088270c32 0xb4c1618337104a)))) (q (q (q (w 0x99c12e882b002e 0x99609f8264802f 0xcde159875d14fe 0xb242abc13f16d5) (w 0x1d7453f829b066e 0x81c13243378566 0x17044138219104a 0xa6c1338829066e)) (q (w 0xa6e159875d14fe 0x209c09f85c113e5 0x29fc14d82c30c32 0x5c15982990eba) (w 0x29c21887c90fc2 0x18644ea40179056 0x4cc53785c1104e 0x18fc47485d70546))) (q (q (w 0x73c49e429b8596 0x14c44538c190aa6 0x209410c88270b82 0xa6e14d81fd040e) (w 0x1d7453f813f114d 0xa7411e43378566 0xb2c320890304ca 0x209c10c8825040e)) (q (w 0x1d7453f83370b82 0x166a132c29b0566 0xa6e31786390dfa 0xa8c0e7813312bd) (w 0xb4c14d82650542 0x2754307413384ca 0x186441282071832 0x4cc2e088270432)))))) (q (q (q (q (q (w 0x16e414e89188267 0x306411f85c10aae 0x186409f8305104e 0xacc3ae8a7f033a) (w 0x99416981330552 0x29c21887c90fc2 0x2c7a099c0171056 0x30fc15085d1039e)) (q (w 0x37c103820503fe 0x2a2c4c1863901ca 0x86653785b91522 0x1d7439d817f1259) (w 0x4fc6148a7f0976 0x130424384a284cb 0x98c3cf429b964a 0xa6c4168305056e))) (q (q (w 0x9d4530429b833a 0x8e43cf820503fe 0xa6c11f825704a2 0x208c15189d5066f) (w 0x73c0e389030bae 0x24f4320863f038a 0x8642e08827139a 0x1e744148c1904ca)) (q (w 0x154e41587f71042 0x269c2d784771351 0x7f4103882509ea 0x166e474898305a2) (w 0x73c4ea83371045 0x30fc15082a3038a 0xb4c2cd861b0c62 0x8642e088270aa6)))) (q (q (q (w 0x20843fb8c1904ca 0x1f24414882b0f3a 0x8140ff8a608433 0x20843fb8a8b0aae) (w 0x26ba132c13f0f3a 0x8f429c820503fe 0x39406f89030dda 0xb3448f86410c7e)) (q (w 0x8fc30d823a866f 0xcdc16983050b36 0x17ec17b859a866f 0xa7441181750536) (w 0x209c19b81c5039e 0x306413285c10aea 0xab41548829027e 0x1d7453f819d0562))) (q (q (w 0x4cc10c882b0566 0x10c43e487e1002e 0x111c4684017814e 0x1e7c2838ada8267) (w 0x86615c82bd105a 0xf0c2a183d104dd 0x20b426184831242 0x2a3c61684fb05ce)) (q (w 0x158c10c8bc90886 0x86600b80a70862 0x27ec300817702d5 0x2a4431b813f1852) (w 0x99c1fb89d51742 0x27540b5429b9832 0x190c53f81770c02 0x273421c813f13f6))))) (q (q (q (q (w 0x30641338c110e36 0xa9c0e7894c866f 0x260c2eb820703fe 0x5ac2fd85fd129e) (w 0x5ae133817f0492 0x1cec0cf83a91215 0x2754157826502d6 0xcdc13e83f70eba)) (q (w 0x16343ce88210536 0x99c21488270ae6 0x307c4e6416b9832 0x9960b585b71832) (w 0xa6e31b860102e9 0x260c48188bd1299 0x17ec2ff824905b2 0x65c0b7873b0efa))) (q (q (w 0x1e744108177033e 0xcdc5b8890a866f 0xa9c13e82af039e 0x1d744ea829b1742) (w 0x16dc13282d307ee 0x15cc2c68c1902d6 0x20a41338429104e 0x1f243f080170432)) (q (w 0x8e200bc0a70862 0x4c456b40a7916e 0x1544c0416b8846 0x5aa10cc4e51346) (w 0x1c720b5c131120a 0x8b427042658676 0x1414295422d8442 0xb2a19bc3b10537)))) (q (q (q (w 0x11246164431840e 0x13ce59e84f28aa7 0x6522abc315092d 0xc404841958876) (w 0x24619d89ce8063 0x22f20cdc19b1431 0x2722bac2071176 0x153c3c7459b8212)) (q (w 0x21d4211883a8c1f 0x18ce18884a48c5f 0x4d600085ef0269 0x17be0b988b70479) (w 0x194e183830b07cd 0x1b5e074891108fd 0x266a37cc4230b41 0x8a45794775862e))) (q (q (w 0xe4c3a3479d8462 0x21123cfcab50e72 0x2c5d747c98b7a 0x1f862b183c28fa7) (w 0x187a404c4fb1811 0x270c29d461f839e 0xe4c22786c28a77 0x1d34211873c889f)) (q (w 0x1e2408e8836903f 0x20ae61087ca9047 0x1f2a217c42f0cb5 0x2c8c578482d915a) (w 0x97438d48a7839e 0x202c093877a9177 0x123c245857891cf 0x24f6074881c920b)))))))) (q (q (q (q (q (q (q (w 0x58a4a7c1fd0479 0xdc04d495f80de 0x1c0068bd292ff 0x26f614487b89353) (w 0x270e00180050281 0x44a4afc2f112bd 0xbbc0b049cf81a2 0x264c43342ef81a2)) (q (w 0x25de4bb82a69327 0x210a4edc2670e35 0xdc08949fb979a 0x26ae0fe89aa9433) (w 0x2052530c1cf16fd 0x19fa549c81309d2 0x19fe0058007001a 0x2c003800d0cf5))) (q (q (w 0x99c1de853c956b 0x1e843fc88f2957b 0x108c41a48f39062 0x15942c54adb90d2) (w 0x9745fd8a909647 0xe3e103838e964b 0x1c72523c425148d 0x1f4a366c2070d9a)) (q (w 0x2cd60f982218442 0x2de259ec17d0eed 0xbac1314b49839e 0x20b6416869684c7) (w 0x219a523ca4702fa 0x2dfe43488630852 0x2e063dc800d1825 0x2f1245cc8b90fd5)))) (q (q (q (w 0x2e363f1877f02fa 0x2e525c7c2511729 0x1f2a5d7c2eb05ce 0x2eba212c42511c2) (w 0x60c39648e18986 0xb9c29a4bd382fa 0x2f9e0ea8b8297c7 0x20ea5ffc7b91825)) (q (w 0x219c43a878d0f8e 0x46c4b447c78fe2 0x1fc443a878d1807 0x303e0c187349813) (w 0x30462e285bf10dd 0x304e3f6820710c5 0x2b2260acb750fe5 0x70412d4ac9905a))) (q (q (w 0x81c31e425b837e 0x26764ce87ec8c7b 0x306640a82490e71 0x1cb260fc17b0f01) (w 0x29f412487350236 0x22e645c88349843 0x2ffa229c18308a5 0x1e8a5ffc00d172a)) (q (w 0x308e006800b000e 0x30960c0817d0e9d 0x20da614c4f50a65 0x1fc2615c7ed16ea) (w 0x2c2a618c83b0262 0x2ad2201c403044e 0x1caa619c24f04b2 0x195261ac1830302))))) (q (q (q (q (w 0x61c3bd4c398846 0x61c3c44c3b8eb6 0x93c1824c438ed2 0xb9454e4c458326) (w 0x312e1a9867c9893 0x221c53b850d0af1 0xb946114c4d91ee 0x1ee44904c4f85d2)) (q (w 0x98e0e0826298a3 0x20f2629c4f514ad 0xba46224c15982a 0x60450688dc988b) (w 0x4c441e4a0d8846 0xd7c2954c558fe6 0x108c3f14c5791ea 0xba45a74c598fe6))) (q (q (w 0x30266048866969f 0x316e40b83950e91 0x31764378a1f10d5 0x21a262fc3231151) (w 0x21b2630c7f3040e 0xbac4ee4c5d98ba 0x318e25588a493bb 0x582560cac10fc5)) (q (w 0x16545a34c658326 0x12ac5468655112a 0x13045534b478726 0x1192634c25718cf) (w 0x313645a88db189a 0x9e01383ed0659 0xcb60c78b4f0609 0x31ae3bb811d0fc5)))) (q (q (q (w 0x1dfa636c23f0609 0x29da637ca4b11ba 0x231411c4c7189d2 0x2fa60d18be8918b) (w 0x2bc2619c2551865 0x10a41314af188b6 0x2e7e0df8b9e84c7 0x2b92531c45114c5)) (q (w 0x6940f04ae58b82 0x2b660d48ad883c3 0x311a54bc45d152d 0x116c4fe4c47834e) (w 0x123624684f288b7 0x25e2228c4511125 0x117c4ae44f3834e 0x109622684249127))) (q (q (w 0x182328c9050ca1 0x11340b54061830a 0x11362e18a6282d7 0x2c3a37cc5bf0df1) (w 0x123c56c445788ae 0x113e2e2844e92f3 0x1b8222ac4550ddd 0x94c19b46e18b7a)) (q (w 0xcde0be842484a7 0xde20b5c5bf02d5 0xf5c5844425872a 0x89e11387d28ddf) (w 0x27f639a84250fbd 0x210a531c5a90a89 0x15b45054ad989d2 0x31ce06d8a4a961f)))))) (q (q (q (q (q (w 0x81c60982490e89 0x31de093878e98eb 0x31e639e817f0ebd 0x1f2a63dc17f0e59) (w 0x1d3441e878f02f6 0x31f60bc878e8f97 0x11d263fc1790f11 0xb9450046838d06)) (q (w 0x320e0bc8a4a9903 0x31ea642c2e50609 0x2bc2526ca4d02f2 0xe5c13d4c7b872e) (w 0x194e32987f684f7 0x1cfa643c54f0edd 0x195a5e9cbd3183e 0x31fc3b4439b8736))) (q (q (w 0x31fe43b8844983f 0x1d2a644c1790f01 0x9243a14c8b82fe 0x15441dc4c8d90b6) (w 0xb3456e837e991f 0x2b0a648c63b0d1e 0x92413d4c938796 0x32561e5841484f7)) (q (w 0x325e16e811b0599 0x32663b581790f15 0x1e2c3f78c0310c9 0x326e22185b29807) (w 0x115a64ec25d071d 0x292c3c24c9f824e 0x328e12a83049943 0x6ba652c39315e1)))) (q (q (q (w 0x2a3457285210732 0x1b74255887b10fa 0x21ee47b89ed112a 0x44a43ec1391469) (w 0x572572c0cf031a 0x110420c4ca7831a 0x1c4602c87109953 0x2822655c4930701)) (q (w 0x88c6294cad8746 0xa243814caf934e 0x304061854a8e07 0x22942ad8c409963) (w 0x117c4054c41943a 0xc9c2424cb388b2 0xc1a989a10cfa 0x268622f8810864f))) (q (q (w 0x20ca65ac45f1029 0x116441e4cb788b2 0x141eb89f09973 0x1bbe00286ee93e3) (w 0x1e6a65dc4fb151d 0x117c40d479b88be 0x32fe22c87a2997b 0x1c7a660c459106d)) (q (w 0x117446b4cc387e2 0x1c54443857891af 0x20e238ac4ab0b6e 0x32dc4b28cc588b2) (w 0x116441a4cc79982 0x116622c873c9993 0x10e41f58a651429 0x1c543234ccb8392))))) (q (q (q (q (w 0x1c5622f88168c8f 0x1b743638a3b08f2 0x33362db84e90a36 0x2642667c45f1025) (w 0x1b7420a896f076a 0x153c666851b0672 0x333c27485b70956 0x26144464ccd8e2a)) (q (w 0xfc44a4854f1322 0x153c32349858392 0x1c0412484588c8f 0x283c65c8cc91982) (w 0x1c061af8b2888b3 0x33461d383f11411 0x106a669c36913dd 0x22a266ac35514aa))) (q (q (w 0x335e1e583e9090e 0x265a22fc45f0fbd 0x14ac1af8417022a 0x245c2ee88bd047e) (w 0x81c25485790e12 0x153c2db894116be 0x72409f83f11292 0x99c4c783b518d2)) (q (w 0x15f437e896f199e 0x2ea41598cbd0a9e 0xfc44a485b707e6 0xb7c22f81c9027e) (w 0x4fc0e483f10e2a 0x3645d04417890e 0x15f4384863908be 0x7241f98ba90566)))) (q (q (q (w 0x25242a785b7027e 0x335c5324709997a 0x1c5420b8709142a 0x105e09f81c907e2) (w 0x14dc23b8b2d1151 0x153c2be86fd12de 0x2b0c65e83b507d2 0x1c542db84170e46)) (q (w 0x25241f98ba90566 0x105e09f81c907e2 0x27fc384c26708bd 0x153c2be86fd12de) (w 0xacc2db82df197a 0xfc44a483f31752 0x1c54667813f0392 0x203c1dc42df9342))) (q (q (w 0x2594199837307b2 0xf7c6668647130a 0x1acc24c866d0032 0x2ea415989a50dfa) (w 0x12ac09f81c907e6 0xee638a8ccf08f2 0xdd4199848f191d 0xed4269851b1322)) (q (w 0x332c50a8ae909ce 0xc4400c83b9197a 0x25bc2ec866d0932 0x1bf438286b30d8e) (w 0xb7c65a84ab134a 0x1c542db8ccf08f2 0xfcc5d482b307be 0x4fc0e483f11292))))))) (w 0xcc4171342 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,770094),(10,9298280542513306992820),(11,1753174),(12,73148646153823889644961887),(13,15532473782929555783687),(18,127008760782983),(19,13826056343),(20,1612413468148555814),(24,82209907541635740633079825),(35,15384917846937680576523),(48,3166841946425577600608726120151796729356886022),(57,7674638263316085088392),(59,309517352055417516911547883546),(63,13825605775),(64,14362542231),(69,1139544311153000629),(72,109411771653779054783848495),(80,792721505079378056),(83,157783140196394),(84,1139543212648169648),(87,139103993348315),(88,127242468005662085500534803),(90,8117414157133615882380),(105,66497856865312223794495628),(106,121508719665298),(113,114363101438023),(115,4169450606599229530144),(120,13577312604388663763017),(121,1540294300586926150),(126,46525008256857432120329658076886081546),(144,703177750965524787600633831443),(153,9335065931620453425306),(154,1825580289944514897476308764278790),(157,2974031),(158,14631010459),(159,14362984543),(172,16309297198),(178,53199119357155448965939336),(181,1032536902406527520764768780347),(182,3468379737510031605782),(202,1013430326641533073),(205,123709823328401),(208,80273610948643),(213,91819019944070),(214,94018043199622),(215,2535600817311215543840439949131810),(216,124804368777350),(217,1085470876638642321),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(228,1835103),(229,1612355193965133865),(233,129207784677578),(234,11275657350),(235,15436415143),(236,15436406918),(240,247606446115881703097323814922),(246,1787984033285210178),(247,127008761233542),(262,4722888963654916227154),(263,10994736881380184383498),(264,11544125578),(268,8670987648569691422859),(272,98967926169768),(274,4722803383716721328160),(275,130304208887976),(278,129206173704365),(293,132506722107595),(297,16174653585),(301,131953543487632),(305,139104463233197),(306,12765628834750780792891),(309,11289920815357093109778),(311,12081062034),(312,16241819827),(313,16241811602),(317,37783101309046414865981457),(321,127243722429311588778786836),(328,1013424279260807328),(333,132505111232685),(346,1139544312226742453),(375,76472675473257231524511897),(385,4722789854223926640666),(391,517963990765404185),(399,12027664488512367419398),(400,12027736550504451858438),(403,8929282597998270988423),(406,6789194545029046280331),(407,73450730012249808406995078),(411,576514084724932637),(417,1486237360290619402),(418,1486246157188947978),(443,132506923630817),(447,104575551798932480008347677),(452,120410550648986),(455,11585037213481465954351),(461,122407908650548009959440401),(481,1099011914909565142),(482,12470404365078758055954),(483,34458075595187426402304018),(484,113643749955257345633574951),(490,777500098112323837167787278395),(494,38689795660247136882516006),(513,1094503917571096749),(514,11879637135),(523,73148535473359447387652191),(530,12322861942084184129553),(532,16980582641),(535,123314123386407213708361757),(536,11585037196439035723823),(538,12684976266),(550,12987052816778052313120),(551,34155991763780352463994912),(552,4169401060405050343446),(553,37782510941179011878010897),(554,4243192539750297124886),(555,12765628834750780792858),(556,5111761502069281805823476696342584),(557,1288077327485632537),(559,13825204282),(573,194620672491619),(574,194621209395299),(575,157236001505306),(577,15705358563),(578,16242229475),(579,16242262243),(582,37480832969646964994277410),(585,1117025214175772875),(586,38689574254271261716135983),(598,1504264404458922058),(600,19193847840),(601,1121528813870399656),(603,2535600816102142132265419658395682),(604,1058466873409249419),(605,123709823770769),(606,891425031574052344718489354278),(621,132506923581647),(625,1058470171944239258),(632,1639378441399517228),(633,247607957310045204831870730246),(639,129207784521883),(665,132506990731433),(666,16980541628),(669,111834973357749775526150194),(681,1139547611231387805),(682,1914087023150121030),(683,13208337187768711635017),(686,38689094629935189449990173),(687,1139547611231641815),(688,139104395993248),(695,114852675792881974466011165),(698,3947873480190300905498),(703,118211392684167),(717,62870046267198069988769932),(722,355825057190379546),(730,9187564037727950864591),(732,28992077918),(739,14905550244087023403104),(740,14351864145614343323654),(741,2941243),(742,14499438098204019736582),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3449143),(748,3481969),(749,15089733922307694616582),(750,3547451),(751,8892389116448727556303),(752,14647165183078376472610),(753,14794739135668052885538),(756,3481873),(757,1769969634775728194),(758,3449113),(759,3468199578132176699414),(761,3416349),(762,3514653),(763,3547421),(764,3383583),(768,3514655),(769,19261292638),(771,14610402338907670577248),(772,3187043),(773,132506923434129),(774,3252579),(775,9297861641219789971484),(776,3252597),(777,4722789871818260430907),(779,14942272563556993163270),(780,139104395993241),(783,576517383460880431),(785,132505044336838),(788,129206576603334),(789,11326751249810657181730),(790,3318091),(791,9298276025712023183453),(793,127558852329543),(796,3547447),(797,3383611),(798,3947873480190435123238),(802,111834825621627466419028018),(803,309521584070648513799190732892),(806,80273610948709),(807,3318097),(808,7626502961104250170341420549341250),(809,1540348726613663766),(810,62128917282895),(811,1824012830304174146),(812,1035926881885814886),(813,1837523629186285634),(816,3187019),(818,1089951383434608754),(820,3383631),(822,13208413754460270772294),(823,3481935),(824,3514703),(829,1080944184179867760),(830,129207784521866),(831,810742502202245148),(833,8929237562552558993568),(834,2842967),(835,123709823770781),(837,1139547611231781084),(839,3383643),(840,1288079527045734425),(842,1121528814205984976),(844,232760536037143348928926007322),(845,76171477310752275358351477),(848,13355924648406880313355),(850,9150679567226556440774),(851,1053922586415644778),(853,139104395952316),(854,1090000867430719627),(857,3383655),(858,21270183481375530474336862734947532834),(859,576514084926357529),(860,139104395591825),(864,1094495670428213395),(865,12987016787981905813536),(867,3383659),(868,2973999),(870,32342381650910975959195695),(875,391843957262516250),(877,3210003717241516040217),(880,4612194984015461744688),(881,127008023109774),(882,76473081477297478594846908),(883,133605831098514),(884,1040449725315375251),(885,287236849347309189185243791398),(886,3449203),(887,1089990971020664967),(889,68725987041312),(890,1855553423341944936),(891,6678442016945235722380),(892,14020088509750865256508),(893,8590647366),(896,1090001416717295830),(897,139102986346675),(899,129207382008018),(900,113257415958579),(901,130306088231110),(902,1540294300586926102),(904,114363102224523),(905,9298276039463570030802),(906,133054732320863),(907,11275657359),(908,3514715),(909,4722789854223926706202),(910,1558296054712582203),(911,1135043461848514770),(912,8966176093294126874830),(913,1139547061408850145),(914,23287824478),(915,1040449725516660871),(916,114363102478407),(920,132506990543009),(921,120960977551507),(937,684627416971264024),(953,47833453690905),(954,13208332681419566997551),(968,38690090808164962095530022),(969,1139547610761625781),(971,80273610948666),(973,927821796849270879),(974,1121528813870096557),(975,1080977169931051089),(977,981864992377716826),(979,114852675792886373519163437),(980,70427603630808318149271692),(982,1035948325181456591),(984,139102986313901),(986,120960977617103),(988,98968060395688),(990,13651113095329869389883),(992,1135006073687965820),(993,896342341883292443312474710090),(995,777502516148493557004636192815),(996,1080987064529297504),(997,10552672637125198479484),(999,1094498968963571890),(1000,936862535503708298),(1001,98967590625448),(1004,309519165923766777377276010522),(1008,9335174031210079535318),(1028,139103993192618),(1039,9298140877039728304144),(1041,1080983767806246939),(1045,3948017612972643057693),(1046,190771374587933),(1083,1008885488952279089),(1084,968388282986668167),(1085,2596457950851410630761258080927784),(1086,120410080518283),(1087,170977279729702),(1088,2941231),(1089,9150621011627119288416),(1090,94017909022854),(1091,3449209),(1092,123151745507355),(1093,1094503917638443206),(1094,1693419988130340967),(1095,126458467762203),(1096,132505983910064),(1097,70374046040086),(1098,27717009502),(1099,19940752691209069401735408180678557743),(1100,139102919475354),(1101,576514084926259232),(1102,13245307242607689850936),(1103,4464634545523806453830),(1104,3481959),(1105,38689869460746878073749542),(1106,576527279736995896),(1107,31133308234819711992725551),(1108,1117024664487215302),(1109,13893157006),(1110,3547423),(1111,238050575908890),(1112,1360143715536330794),(1113,1094498968963571858),(1114,28723642462),(1115,2482463),(1116,10552591572328549957664),(1117,6604510890821396422682),(1118,1360145915297792047),(1119,138555110105273),(1120,14020088512500382261301),(1121,13577348635934796931113),(1122,3468204084480851574810),(1123,19193929753),(1124,12416606354),(1125,1666395641519816763),(1126,1139543212648366288),(1127,9335043381186522202252),(1128,1013430877135569050),(1129,1139534415480963225),(1130,103914385932346),(1131,963850593868234847),(1132,61816607172050968150277726847409487922),(1133,3514721),(1134,1288079525166710806),(1135,28412708595820634847961130),(1136,9335174025712857014461),(1137,707150362641645626),(1138,12802616901239355179040),(1139,8043708243427744768027),(1140,3416379),(1141,2580767),(1142,1139547061408899291),(1143,1134987379708313724),(1144,1008886590141939808),(1145,65889777961272512348520488),(1146,1040449725382910154),(1147,28186771550),(1148,123709823770784),(1149,139103322103968),(1150,1040451924875935951),(1151,139102919450778),(1152,1139534415481012378),(1153,3481903),(1154,206716776947813),(1155,157783676993558),(1156,3449175),(1157,139103322112160),(1158,1053965464549842987),(1159,139104597401820),(1160,157783677091862),(1161,247613397955916365074981273606),(1162,170430141235250),(1163,3547439),(1164,238047489024038),(1165,3416445),(1166,1747451636638875714),(1167,2213875028713502097430),(1168,1139547611231699122),(1169,1139543761330290895),(1170,1094504467595583658),(1171,1058472370632261839),(1172,2892111),(1173,3416411),(1174,544963044850221081),(1175,2744607),(1176,9187528005075795230806),(1177,136354475286653),(1178,136355549806721),(1179,139104395854000),(1180,1630427866859126826),(1181,1135039057694302232),(1182,119861129461783),(1183,123708951281824),(1184,13825204270),(1185,14631485535),(1186,136354072559711),(1187,13208413754460270542886),(1188,136353267253343),(1189,423369154654109721),(1190,4125806661722910743014263376384913609589063714),(1191,166037731794982),(1192,1040455773166624934),(1193,8080394566547161645196),(1194,1117019166458519654),(1195,3468204084480583139350),(1196,9150670557278186635437),(1197,126454307012635),(1198,70375052673046),(1199,76472675437228434505547921),(1200,1135030266030686301),(1201,129206173802669),(1203,1040445877024596103),(1204,94905289007684416478355482),(1205,136351858401432),(1206,6494024117452704669832),(1207,3383667),(1208,132502963200105),(1209,1035947767102824487),(1210,1364647315700596783),(1211,225205822710661142),(1212,37783396502000237560561704),(1213,15772434475),(1214,2170465435547780508135207559380998),(1215,53198971783200660266270860),(1216,986402131404865678),(1217,3416435),(1219,1040455773166624902),(1220,1360145915297783846),(1221,1008889887535661113),(1222,1630414672786972770),(1223,13651153631026661179442),(1225,136355146301483),(1226,11544125583),(1228,1360216295249141798),(1229,1612345298024710191),(1230,1080943079298834479),(1231,1878064824006098994),(1232,126457662455903),(1233,129207784038539),(1234,13872496541113814605880),(1235,1139543212648317098),(1236,810742502202146832),(1237,6309362990592127533103),(1238,1396179110363332646),(1239,29922832695026112912244742),(1240,139102985822269),(1241,1044962121573064870),(1242,1139543212648267957),(1243,1594332548849590311),(1244,1666395090623021115),(1245,139102919475402),(1246,134702188298408),(1247,1914089222441615402),(1248,139104933011644),(1249,14631002247),(1250,1035951066040360999),(1251,3481963),(1252,238047421874214),(1253,139104060407989),(1254,1414193508939948058),(1255,55617266144289887205113992),(1256,32644945066126123295170586),(1257,3416427),(1258,14362542103),(1259,6235720152578331345032),(1260,1360120625725022250),(1261,4722884448507866341402),(1262,139104597401773),(1263,132502963167313),(1264,14020088512500852293692),(1265,9298248997517256466510),(1266,1058466323049865370),(1267,14020088508102268911676),(1268,1094495120404332698),(1269,1414199006430928938),(1270,3449191),(1271,1117025214578606288),(1272,8929206034605582499975),(1273,576512432504389670),(1274,38690238458685343312314418),(1275,138555110105277),(1276,136355885326525),(1277,8634085152673193787467),(1278,100952906644951583387369530),(1279,13651113095330943262770),(1280,1008905284121591904),(1281,1139547611231772898),(1282,139103993290906),(1283,1058466322915647686),(1284,1139547061341700304),(1285,1139544861244612796),(1286,316950432568012046232249901078),(1287,14630510638),(1288,14698561690),(1289,98416760938634),(1290,1139547061408858332),(1291,2842911),(1292,55616823422429918951276689),(1293,15101296785),(1294,576527280542302264),(1295,563016481593081912),(1296,576514084926357536),(1297,4722789871818260496410),(1298,4722848418613416312911),(1299,15772434602),(1300,1121530463943221474),(1301,1099011915513651410),(1302,1292566082363932698),(1303,299613227610234528381664591906),(1304,139104597278893),(1305,423369154654109718),(1306,120410080518298),(1307,931039717589282765553613455432),(1308,132506990739625),(1309,13356005721448725102666),(1310,1121528813870252208),(1311,1751936541212729354),(1312,38689574254288856049901597),(1313,247615514129579594972783525894),(1314,129206240772267),(1315,481938492550144029),(1316,132506722214096),(1317,10551960980964577091606),(1318,85772108693537),(1319,62870636630567371377090700),(1320,1040449725517127830),(1321,123709823779005),(1322,114363102093451),(1323,129758144512172),(1324,1687598),(1325,1044962122311319758),(1326,13577312604388730871887),(1327,1288081172622163993),(1328,13208337187767973437487),(1329,9335147006313780191410),(1330,15906595026),(1331,1058472920455184591),(1332,118211594469399),(1333,111225898279992691517685777),(1334,4722789871266356789270),(1335,27918336094),(1336,7674638256169058181256),(1337,113260167282715),(1338,4612231017210527318076),(1339,4722929496601989464156),(1340,55616491349509745386070151),(1341,15200693646216236204092),(1342,131951865233435),(1343,139103322103961),(1344,28455207006),(1345,4612194984016132948048),(1346,3514711),(1347,1085496717980573866),(1348,132506990280809),(1349,4722789853673566847002),(1350,544999334170386526),(1351,139104597410017),(1352,576512433108434966),(1353,8855491110951476633678),(1354,38690238400127003955519517),(1355,47832514314272),(1356,114363102478471),(1357,1058470171206344843),(1358,1089970077414260850),(1359,98967590600762),(1360,9298276039463032791218),(1361,10551947470165225160721),(1362,238047623168022),(1363,16175136944),(1364,1058472371370508495),(1365,22951944274),(1366,1035945575999725770),(1367,1094503917571063974),(1368,1094503917638443174),(1369,127008760971335),(1370,1080962878159519856),(1371,12685041810),(1372,968389932321726666),(1373,9334899240155895947312),(1374,13651108582384393183291),(1375,129758143275051),(1376,1008926173768163386),(1377,129207717552338),(1378,316950432973840415854866948125),(1379,2028456387322359815825276063072266),(1380,4612167953620597473309),(1381,3800421135784605859862),(1382,9187577554025263235241),(1383,133597307232307),(1384,15100780689),(1385,576512431497625622),(1386,224308023312483),(1387,69290938346567771454956415572857290778),(1388,8634085101539662078048),(1389,9298212975316300472413),(1390,134156726722611),(1391,2028466291749516073564784185065478),(1392,111838699131638170830815314),(1393,14462706768234112671750),(1394,55616380669045303061651592),(1395,139104060407969),(1397,139104395952289),(1398,103365435777184),(1399,139104060317884),(1400,1504258906229702735),(1401,1121528814205984944),(1402,120410483581070),(1403,1094504467595583709),(1404,120960977158227),(1405,120960977617105),(1406,132506990543021),(1407,1896078671618916402),(1408,14351864159359312551942),(1409,1558314196654506013),(1410,1139544862318485692),(1411,1139547061408727249),(1412,118211594018951),(1413,1094504467595583690),(1414,1121530463204958380),(1415,76473708765680674817933492),(1416,132506990542993),(1417,139104060407965),(1418,1121530463943221479),(1419,139104597410011),(1420,13355929156955920621615),(1421,1117024664487215277),(1422,1135030261869674529),(1423,549957784193497929607120731413282958934050),(1424,981902380672598215),(1425,1121529913448792245),(1426,8295948749117688159678453701165078),(1427,12081062027),(1428,1089992070801309898),(1429,1090000317541212374),(1430,132506923581659),(1431,9298276039463637147858),(1432,1044962122311016615),(1433,1139547611231772903),(1434,128105185681579),(1435,127008761233547),(1436,9335169527061703123164),(1437,138555109933185),(1438,85768417001505),(1439,1094504467595583665),(1440,132506722107537),(1441,132506252443808),(1442,9298212923638247186507),(1443,316950433453541336762848886863),(1444,13208386729564038815791),(1445,1139544311555596466),(1446,136905372336297),(1447,103915124400267),(1448,1288081172420837401),(1449,7674759853358191853704),(1450,492747810991224017340240771176099479879714),(1451,47521929323023784203688194234481065994),(1452,120960977158219),(1453,9298276039463032750258),(1454,123709018079389),(1455,127558852821160),(1456,995365892903387165),(1457,1013430323420307610),(1458,15772295338),(1459,1058469622255534240),(1460,123709756661920),(1461,70375052623894),(1462,1139539913106604205),(1463,139103993299132),(1464,16980254908),(1465,4722875442960160907296),(1466,157236270161952),(1467,120406858768467),(1468,13208386729564038815782),(1469,1058466322848104590),(1470,9298086833846011830353),(1471,1053910490579599466),(1472,73450582451812417672675496),(1473,9150666051479267508390),(1474,9298276032309361516649),(1475,1121523863249158325),(1476,8265069165717538734161),(1477,1116991675178483832),(1478,10552519480649047588954),(1479,1085492316847087784),(1480,85222352937094),(1481,13651113095330339184727),(1482,124806650757288),(1483,8929151952371149840465),(1484,1099011914909573335),(1485,4929066279031579845472555744329754),(1486,1085497267669557417),(1487,1135044011537260713),(1488,1396179110363332630),(1489,14832853087),(1490,119856968753176),(1491,121506236194840),(1492,113259898986520),(1493,810742502202212376),(1494,1053941280395296874),(1495,139103456174248),(1496,927840490828922958),(1497,1035941169227751463),(1498,289708195511483172388663255046),(1499,85768014348315),(1500,123154966257689),(1501,1139543212715114672),(1502,139104395690160),(1503,139104597450940),(1504,3039519),(1505,119857236893723),(1506,10552519480648845975584),(1507,4746623636263194528108324619411488),(1508,1139547611231748280),(1509,12359755430232475697184),(1510,8265123242997524987979),(1511,132506990739641),(1512,3357573160184586780704),(1513,123155772473377),(1514,69518842861409839280939040),(1515,1630433370859986986),(1516,32342344752901634981748753),(1517,132505043869801),(1518,133605361377434),(1519,233104854622302),(1520,170430141235238),(1521,16980541621),(1522,1288081174434127897),(1523,9150666051479267508358),(1524,1819518574713471015),(1525,1292601818639646749),(1526,1085491219214500000),(1527,11142887389281170882607),(1528,109412398870107956040917039),(1529,37783101309054662545375249),(1530,122408351372412926619615298),(1531,123315045737123898500644930),(1532,123314898221722502496419906),(1533,15089981642828732006434),(1534,13208413754460270772271),(1535,8966099522201434030248),(1536,4612194984015730294826),(1537,94909606117808148738621487),(1538,1121530463808970936),(1539,1085497267669303441),(1540,94909975115782900746747951),(1541,132506923524266),(1542,129206979223647),(1543,79171347234849),(1544,138554572284001),(1545,1080992560945946667),(1546,1288168046523809824),(1547,123709756252314),(1548,8855364976073895190575),(1549,1035951624051933391),(1550,3468258134273449738262),(1551,1080949682677350433),(1552,8855139796090580492315),(1553,981883686357368922),(1554,85772108308513),(1555,1139534415548350624),(1556,1139543212648358057),(1557,1288161449453944864),(1558,1139547611231649980),(1559,121509928059022),(1560,136354072559643),(1561,98967925956720),(1562,83572548182049),(1563,13356510121307851415599),(1564,563012082338586703),(1565,7600761203479598972961),(1566,2454419169999088384029753662955530),(1567,1396182408294162473),(1568,2596457950851041655330342263160866),(1569,8855139800492855271457),(1570,101166680875153),(1571,30225580726323877744304167),(1572,8929075406574271570034),(1573,1058470171944542346),(1574,316950433453554853059289137244),(1575,981888633891168346),(1576,76473745663672969002844328),(1577,1139543212648317100),(1578,138553095847963),(1579,8892371093253386789040),(1580,1135026959375114298),(1581,8929151952371149709393),(1582,76171477310785256680046648),(1583,9150666051479267893455),(1584,1135035757279698987),(1585,4722911480553876996152),(1586,8117414155484147122321),(1587,132506654736553),(1588,16175128745),(1589,119857236885531),(1590,103366442352689),(1591,86446239585475346231984150),(1592,38690238436166247341867100),(1593,86441664482177448709169177),(1594,72544182901655031775617067),(1595,9297861642867312123931),(1596,981868291314892833),(1597,12322934004626561294353),(1598,1134992876326101017),(1599,1080987065535692849),(1600,8264992619920727711840),(1601,10551960980964375732246),(1602,828761849050955933),(1603,9297843626821280489496),(1604,1008892084880678937),(1605,1116971880478416921),(1606,8855473062466562695215),(1608,68626344792006845190309010120823250970),(1609,1094503917168582871),(1610,1094495670428688586),(1611,1414199006430904349),(1612,1089956881932107809),(1613,139104060448956),(1614,11585361481452877209647),(1615,104576031414278396255363101),(1616,708171221461708928260222746646),(1617,846777896358117521),(1618,12322934004627232448591),(1619,56825306493165181198278796),(1620,1139531116342124698),(1621,9150670554527931424966),(1622,1139547061341700303),(1623,1139543212648317117),(1624,133605830647955),(1625,14631419999),(1626,131955220676703),(1627,126458467762271),(1628,138553095848031),(1629,139104597401825),(1630,138552290541663),(1631,981864992377716831),(1632,131956025983071),(1633,9298253512118980239570),(1634,133055537627231),(1635,4908937404823839196400982357172298),(1636,128657491050591),(1639,128656685744223),(1640,9335137995266167857359),(1641,1117025214175879376),(1642,990912328505090187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf44b78709131d 0x32f41da8cb5134a 0x643918ac3165a 0xacc20b89a1090a) (w 0x252438a83f31752 0x6609f81c907e2 0x28541da89f51979 0xd6c1b282b3082a)) (q (w 0xfc41f989491752 0x1c5409f81c90b6e 0x117c00c871504ce 0xacc0ce8ba88033) (w 0x2ae420a42df8392 0x5a1bac019068e 0x7241d0837508ba 0x101429540198032))) (q (q (w 0x23d44a886e306be 0x122c0e781e086eb 0x12742cf84d3008a 0x13541338261092e) (w 0x27fc18884e70396 0x32dc65589ef08f2 0x1b1c4b7891b06ea 0x15f437e86ff0d66)) (q (w 0x16dc1f98ba50566 0x153c65989430392 0x646648cc5128a 0x38c44f4045890e) (w 0x33042a78cb3198e 0x317c6628cb708f2 0x25146598943008a 0x11624380191992)))) (q (q (q (w 0x221c24c83c913fd 0x1b7436f86b312de 0x32dc25584790a36 0xe9c6608c5f09d2) (w 0x332424380450716 0x32cc4a181c90b6e 0x6466289450a9e 0x78627b89ee808b)) (q (w 0x283a1dcc34911ea 0x1acc4a383c9839e 0x22341c086fd0622 0x299c65b8cb30692) (w 0x32cc4a183b91982 0x11466289450a9e 0x2e92022c0191972 0x105e0e482b3033a))) (q (q (w 0x32cc0e483a10089 0x250c0e483f10032 0xdd462f40458032 0x33440e44375890e) (w 0x1acc1e4849888bb 0x33044d284ab0dfa 0xdd465b847908ba 0x33144a18475082e)) (q (w 0x33240e480451966 0x7241f88019128a 0x32cc1d080191286 0x1c8a1bac0190392) (w 0x1141ba81c907e2 0x1c9a00cc0191286 0x304151879b01ae 0x15f42a6854704ba))))) (q (q (q (q (w 0x1b443658639110e 0xfcc5d482b30b6e 0x1cc45a140458392 0x11451d8cb506eb) (w 0x105402b83390392 0x120c00c83cb0832 0x32f4532871f08ee 0x641e58ccf1292)) (q (w 0x641e58415068e 0x11600c83cb15f6 0xf4446b83471531 0x105c3da813e882f) (w 0x105e09f801919aa 0x2a6446b4497808a 0x134e09f8cd50e66 0x4fc0e483a1092d))) (q (q (w 0x81c26c4045808a 0x1b1c23b845f1282 0x15f450986fd0f9e 0x16cc16f854d029e) (w 0x2bec53284750b5a 0x1142db8ccf1292 0x105402b83390392 0xd1c00c83cb0832)) (q (w 0x11600c83cb082a 0x11409f83a1082e 0xfc40e440458392 0xe84022841700af) (w 0x7240228057027e 0x6464981c8808b 0xe842694057808a 0x11402b813f181a)))) (q (q (q (w 0xd7c39840458392 0x330a09fc8f500af 0x1174655814f87d2 0x11d41f8813f0906) (w 0x35c528413f8392 0x8c0d582a5079e 0x160425484a5038a 0x1b443658639110e)) (q (w 0x32e216fc3230b6e 0x11dc16f8a3b15ce 0x22a419c835f0696 0x32cc47a83230dc6) (w 0xfcc5d282b30032 0x11d44a183f1128a 0xb7e0228cc10392 0xc444a381cf02b1))) (q (q (w 0x1acc00c8cb30702 0x2e9415989a50dfa 0x7241f8894507e6 0x116220bc0451286) (w 0x1c7c1e78cbf10f2 0x32dc24184170696 0x4fc6608cc905be 0x25141f98ba50566)) (q (w 0x7244a1801907e2 0xd7c57380451966 0x32dc6608475082e 0x32cc0e4813f05be) (w 0x11466480191286 0x11465981c90742 0x12ac1e487908033 0xe041598cb70622)))))) (q (q (q (q (q (w 0xfcc1a48ba511ea 0xee466089450b6e 0x250c65983f10032 0x32cc1d080450392) (w 0x1f4a00cc1c9008a 0x2e8c00c404584a2 0x334c1ae88f4827f 0x640e483a705bf)) (q (w 0xf2609f8cb31286 0x330462f8647196d 0x107c66484870792 0x110c65c8cc5128a) (w 0x72400c89431966 0xd740e943c9827e 0x299c2428019082f 0x4fc4a18cb30792))) (q (q (w 0xf2600c81c908de 0x24fc47a83e90e25 0xf24659847106ba 0x72400c84431286) (w 0x640e4846f027e 0x724238801888b3 0xacc44e866c88bb 0xfcc49f8ba70622)) (q (w 0x25144a180190392 0x120465b813f1966 0xb7c660841708ee 0xf244a1801908ba) (w 0x11bc09f8cb308b2 0x250c1f880190392 0x129200cc1c9027e 0x48c2e4413f8046)))) (q (q (q (w 0x7a45a6411f823e 0x48e25984bf0946 0x7262e085bb10dd 0x21a440d84571079) (w 0xf2663b883c85bf 0x105e2dd85bd10d9 0x102a22cc01912b9 0x285c22ec0190262)) (q (w 0x2f6439c445f91ba 0x125e40688131016 0x12ce61a8bb90ec1 0x81c2dd82dd0605) (w 0x206c40c877b11ce 0x1a62269c0191026 0x160600c812705ba 0x1d3c2dbc2b31149))) (q (q (w 0x1602323c0190f1a 0x16dc3af46cb8676 0x6432386cb1076 0x20ec365878c8b6f) (w 0x2a522dbc5b70b76 0x105c41b877f09d2 0xb1c4f346cb8032 0x1c6438784d708ae)) (q (w 0x2f7c45a8895138e 0x1b7e00c84e90b7a 0x2e6a132c265106d 0x2bda37fc0191176) (w 0x16ec537470586d2 0x81c49585810f1a 0x64098833b08ae 0xb742dd86fe8b03))))) (q (q (q (q (w 0x4c42c0878710ce 0x136456784088b03 0x18ec19d82070862 0x102600c86c70d1e) (w 0xde231dc33b0d31 0x1c2600c881b16fa 0x27ca389ca1708ad 0x224238ac019039e)) (q (w 0x1c9422b472786c6 0x4c4398c80d1086 0x6451047338032 0x1cce20f87330f23) (w 0x4a398c0190e61 0x964393479b840e 0x1d12443c7390f6b 0x29bc49584570f6a))) (q (q (w 0x221c00c8131083e 0x107c39987310306 0xd8c66947318262 0x1a5c4568b748e67) (w 0x107c406884308ae 0x125c52c48878262 0x1c9a24bc23f04b2 0x1b7a446c35d045a)) (q (w 0x49c37f46df8676 0x1b7c132489d85ba 0x1b7e09886fe84cb 0x644318c130c75) (w 0x227e474816a8c77 0x1ea61b1836b0f51 0x151245dc0d91419 0x1a5c23b85dd193a)))) (q (q (q (w 0x4c419d84570d9a 0x60406c84508d9b 0x235e0cb8b5c88a3 0x4a4a0c1c910e9) (w 0x29222c0c0190b02 0x81c36585b70952 0x1c142698581106a 0xfcc1f8846f083e)) (q (w 0x1e22269c0190026 0x1e1432384ab13de 0x105a2c0c89d0f1a 0x20da2c0c58113de) (w 0x16ec1598c6313de 0x160441d875f1066 0xfcc22284d306d2 0x6420f846f07e2))) (q (q (w 0x160656c884489a7 0x210c19d841f0c25 0x221a2dbc019101a 0x21141fa87b50966) (w 0x20bc2db85bd1266 0x151c51f8b248b6f 0xed41cc891d0cb6 0x11942a685590682)) (q (w 0xb6c626871d08ba 0x1bfc40a892b11b6 0x4c43988a6f116a 0x1fd43cc88191026) (w 0x134c2db85bf101e 0x1cc21a0c019083e 0x191e26985b70b7e 0x1954495826510c5))))))) (q (q (q (q (q (q (w 0x191c00c85bf14de 0x107c26985b70682 0x60c588873c84cb 0x202c32a8a21106e) (w 0xda41b1841f04ca 0x6426985b70b7e 0xd06274809084cb 0x11a435488ad14bd)) (q (w 0x107c3ad81810262 0x2882323c0190b7e 0x6420f87b50966 0x16fc45d87688d97) (w 0x11443b347318032 0x119434e86c70682 0x16fc00987310726 0x107c32386cb0032))) (q (q (w 0x11461fa85b70b7e 0xfd422886b70ebd 0x107c2db85bf04ca 0x2d5a132c01909a6) (w 0xed438f84770396 0x117416b82db067a 0x27b436f81310e3a 0x22d447b892b0c02)) (q (w 0x2034420884914de 0x20bc41f87fb0f4a 0x20da0e5c0191676 0x2052228c80b0726) (w 0xc1411f825910f6 0x1ce462082a90562 0x1bfc0c182d305b6 0x4c43cc87f51442)))) (q (q (q (w 0x16de40c88110032 0xcf46208c3d02e9 0x5ac38e82d705b6 0x1ecc400885b0262) (w 0x16dc32a886d10a2 0x1804537892b11d2 0x20da0b5c019116a 0x5ac40585b78caa)) (q (w 0x2cec0c781cb13de 0x3645b5416b87fe 0x72e3b080190262 0x4c323c1fd17a1) (w 0x224425984e1047e 0x72c2de88450f6a 0x5ac1fa835d105e 0xd8c1b482650e0a))) (q (q (w 0x6420f84d30896 0x6435b875a8397 0x19540c087688d6f 0x1b1e36580191442) (w 0x107c1fa85bf0d6e 0xda4382816b0396 0x107c269844b06c6 0xcec51d416b84ca)) (q (w 0x9965ba882e8397 0x2a8418282590f95 0xb4423b82d304ba 0x4c63084d9059e) (w 0x134e00c88690792 0x271c26981c914dd 0x1a4c49588ad0bba 0x21a416f833b0d2e))))) (q (q (q (q (w 0xf2443a883d1036 0xacc63142df8032 0x1ccc43081c910de 0x21d43b782df0e0a) (w 0xfc41f98471088a 0x72600c816b083e 0x20f4434833b0c25 0x21ba16fc0191036)) (q (w 0xb7c382865513de 0xd8c40d841f1676 0x7241b4816b1096 0x1c740c088e485bf) (w 0x20f4434833b083e 0x1c22269c0191036 0x2df43a681891796 0x107c2698c110f6a))) (q (q (w 0x206c41e88690676 0x134e1fa876f0032 0x206c425841f0d8d 0x1f6c0c486468c27) (w 0x22443a684e1047e 0xd8c3098c110f6a 0x1dbc1b4835d1096 0x212c16f83f509a6)) (q (w 0x5ae0b5883d0392 0x1e020c4c0191129 0x2f3438e41c9993e 0x236c23482df9086) (w 0x6453788b51256 0x64483816e89a7 0x6439282de8c27 0x1e04392837e85bf)))) (q (q (q (w 0x1b3440646478032 0x180a35bc843105e 0x6441d8b8d0b86 0x134e35b84d30c07) (w 0x170c40c86cd16fd 0x134c3da8bd28d8f 0x107c35b86030d8e 0x6400985090b1a)) (q (w 0x180e47582d089a7 0x1ade40c85c11029 0x1b1e43385c110c5 0x1b2e41d85c1106d) (w 0x1b3640685c31031 0x1b7e50085c31715 0x280237fc25704a2 0x19fc6118bad148e))) (q (q (w 0x14cc393849704a2 0x264c2e18842892f 0x1c2600c8013040e 0x1c7641d85c3105d) (w 0x216a392c2510a5d 0x1d2a398c85f0b82 0x125a3edc5c1072e 0x27ba24bc5a70ace)) (q (w 0x169c4fc849715de 0x21ee09882cc892f 0x24e2443c7050e65 0x72440648bb840e) (w 0x29bc221892b1086 0xb7a0e4c019083e 0x2bf450042df883e 0x159c048848d03b6)))))) (q (q (q (q (q (w 0xb543498535138e 0x1a6422b82d305b2 0x1c245e68369024e 0x1e9440688430f02) (w 0x4c0e483630886 0x14240b5858d083e 0x140c39240918032 0x5ac22480908393)) (q (w 0x110c49a82de8123 0x155a048c16b0122 0x27b42a1865108ee 0x23dc2a683db0dfa) (w 0x220c1da8a8d112a 0x107c38286471082 0x1fec424858d0a62 0x20344438845126a))) (q (q (w 0x640b580910886 0x134a048c16b0892 0x244230816b092e 0x125e32a878885bf) (w 0x64510817d0ef6 0xb7c269c461126a 0x5ac2248091083e 0x107c44384d285bf)) (q (w 0x5ac22482df0122 0x20bc2e18b608123 0x244221877f1076 0x5ac224801902d6) (w 0x49c3cd86988123 0xfc44218781179a 0x239c16742df8032 0x1aa434e85dd0812)))) (q (q (q (w 0x2b742054409840e 0x1aa42ee813110f6 0x134e00c869d0d1e 0x204c61d840908d1) (w 0x49c64845578032 0x1a7420487870c8f 0xe4c62144098032 0x642ab846908ca)) (q (w 0x1e24093863a8aaf 0x10242ab85c5102a 0x155e56684828813 0xb7c21484090025) (w 0x14d416983f5083e 0x64048816b0ac6 0x20bc21485b685bf 0xfc420f82df1016))) (q (q (w 0x5ac224816b0122 0x239c648877a85bf 0x6432344098032 0x21ec56e845c8b6f) (w 0x9942fd88e91256 0x158c3b0878102f2 0x10242db84968c77 0x24ac1e3845c8813)) (q (w 0x52c09085fb019a 0x1e243b48c2b071a 0x119c2e2881510a2 0x1a74612813108d2) (w 0x6429884090be2 0xfc41ef84290c76 0xf1e16983f50ac6 0x32c18d811f0295))))) (q (q (q (q (w 0x1b4c36a85e106f6 0x2974227821d09e2 0x17dc33485d90952 0x1aa434e86a31792) (w 0xe4c36181db057a 0x277417388371846 0x1dfc41981870852 0x1e84405882f0ebe)) (q (w 0xb4c1e387f91062 0x163420f87050a6a 0xfd40b5856307e2 0x6416f84cf0122) (w 0x1f0a048c16b0892 0x31c451289d30a9a 0x290208fc33b14de 0x1fac3ef87e3083e))) (q (q (w 0x5ae00c80910eee 0x5aa08fc019023d 0x2443f987f10b76 0xb7e4168b0282d7) (w 0x1d5a18dc4171281 0x16e44568b5107e6 0x6418d8777023a 0x1c1422587330122)) (q (w 0x5ae04887e302d6 0x64431882300ed 0xf1e0e7874280ef 0x5ae22583f102d5) (w 0x102600c871302e1 0x2a0433787b513f9 0x5ac22287e50897 0x16ec3ef87eb0676)))) (q (q (q (w 0x1fc400c80910fe6 0x16fc22544978122 0x1fcc19d83f10fca 0x112e00c87df0fd6) (w 0x16de40685bf1035 0x1f8c048844b092d 0x2a4c26a444b8122 0x212a24bc81b1026)) (q (w 0x16f408f45818b02 0x1f7c3f587f30fda 0x1f8c2258091083e 0x11dc33e411f8122) (w 0x5ae222816a8897 0x216a2f8c6550fd9 0x8fc4d5463b839e 0xda439384e10026))) (q (q (w 0x16fc2f8801906ba 0x1f7c3f987e90fca 0x5ac3828091083e 0x1f24425411f823e) (w 0x110c08f416b9822 0x1f8c52387de8be3 0x2443bb87e50fd6 0x6043ab46478be2)) (q (w 0x47c22486468ca3 0x1fb41c983368c8f 0x170c3ef87e3110e 0x2443bb87e50fe2) (w 0x57219bc5f10c8e 0x112419b46698206 0x32c0a54337823e 0x1b542e485e1024a)))))))) (q (q (q (q (q (q (q (w 0x87427881d10da6 0x12a422780e70932 0x4840ed82bd1792 0x2ebc0c385f70d66) (w 0x1d5c354869d05a6 0x1ddc1fa84650a6a 0x1f8c3ca858d083e 0x11dc2b187dd0fce)) (q (w 0x1fb41c985c50fd2 0x112400c87e50852 0x133c19b8a031666 0x2443ef85f10c8e) (w 0x22b43684091823e 0x39e00c8a228197 0x3142022c2570089 0x278c40c411f972a))) (q (q (w 0x49600c816e8243 0xf820b7c01902e5 0x6423641738032 0x74600c8468830f) (w 0x5d20b8c01902e1 0x6420641758032 0xf8600c840a866f 0x119a205c01908d5)) (q (w 0x64232440d8032 0xf9600c83e4889f 0xf8a1f3c01907cd 0x6420743e38032) (w 0xde600c8378881f 0xdf21bdc01906f5 0x644ab437d8032 0x119e00c8a3288cb)))) (q (q (q (w 0x292a234c019143d 0x64548446b8032 0x17c600c8a1c88db 0x23da2dcc0190b71) (w 0x6453745f78032 0x1a4e00c88b48c8f 0x2a2a34cc0191501 0x6456946a38032)) (q (w 0x1ace00c8ac48d53 0x226a009c0190025 0x642ae46c38032 0xdfe00c837e8abb) (w 0x228a369c0191505 0x6410646d58032 0x89600c8224841b 0x2d42382c0191519))) (q (q (w 0x6446f47138032 0x1e6e00c8a768e4b 0x2f523dac0191789 0x6453a47c38032) (w 0x1c6e00c871a8f93 0x2fca411c01917c9 0x645ef482d8032 0x221e00c8bc69107)) (q (w 0x125244ac0191801 0x6437044958032 0x226e00c8ad68dc3 0x307235ac0190d69) (w 0x6430f48a38032 0x229e00c88a68c3f 0x22ba181c0190605 0x644a548af8032))))) (q (q (q (q (w 0x237e00c89da916b 0x231245cc0191171 0x6463148c58032 0x239e00c8c5c91cb) (w 0x2d1a47bc01918e1 0x642f749078032 0x109600c84248bdf 0x320a499c01918dd)) (q (w 0x6463949398032 0x229600c88a49283 0x2dca329c0190ca5 0x640b649438032) (w 0x251600c8a6c82db 0x21ca00cc0191941 0x17142df886b0852 0x25260e78464928f))) (q (q (w 0x1a4419c8a17066d 0xcde08e8829155a 0x16d61d383f10b69 0xe04348c3110ee5) (w 0x252e0bb83a706be 0x21cc3c5842b066d 0x1eb441c8429032e 0xfdc3b5894b0d2a)) (q (w 0x16d41f884751052 0x36c0b64337874e 0x12841bb84868b6b 0x2b2c188885d097e) (w 0x36c19b88170ee6 0x1fbc08d819d0ed6 0x252e1f888288f5b 0x1eb64a581770f59)))) (q (q (q (w 0x1a5442e83170ee5 0x11d41fb83690ed6 0x1eb419b894b102e 0x50c1fb8c98866f) (w 0x235c3c54337866e 0x5219bc3ad066e 0x10a40df84c5057a 0x120c25f8b0c802b)) (q (w 0xf923d6c50509ee 0x134270485d950a 0xac0d8835106de 0x9b40eb807f0102) (w 0x964128803d0f72 0x120c2628aa90656 0x1eb429586950a4e 0xfc42a38543075a))) (q (q (w 0x5fc22d403d87ee 0xdf418b87650e86 0x7f45d984e10672 0x22b433782390476) (w 0xf8c3468689122e 0x1d740bf8948809b 0x2754026873b1262 0xfc4284825902b2)) (q (w 0x13dc295823f07ee 0xfc424183771552 0x14145864081875a 0xeb40408695097e) (w 0x11d2040c03d076a 0x22b4092405780ae 0x27540ebc3e30d1a 0x15c20d8115002e)))))) (q (q (q (q (q (w 0xed41fb847502ee 0xfc404083c3007a 0x73c4bb403d875a 0x20617f8b4280af) (w 0xf601e8583154e 0x2e0214dc2510535 0xcda195c3c30aca 0xb743f4403d807a)) (q (w 0x20ac3bb43c38f0a 0x116e3f187df0fd6 0x25dc30081cf0031 0x151c11c825d0c42) (w 0x13427083b503fa 0x2ab42c187c30906 0x1a542938a4d0656 0xda411f825904ae))) (q (q (w 0x2754222829b1122 0xcdc009835d002e 0xf423783f707e2 0x1a0a00cc03d086e) (w 0xbe41f8803d886e 0x11c4380852a809b 0xf2195c30508e6 0x1341f8832b05fe)) (q (w 0x2d0a01ec0190a62 0xf417e804d886e 0x1fa42ba8858807b 0x273217ec3c312b6) (w 0x250416e85fb11d2 0x10a43bf883d0ebe 0x65c0ce80191786 0x2eda195c03d02ee)))) (q (q (q (w 0x1c3219bc12511ba 0x6419b85fd1212 0x1f8a1e1c177032e 0xf0a01ec03d0656) (w 0x6741ef803d13aa 0xf41f88016807b 0x209c1de82de807b 0xb7e2de88370f12)) (q (w 0xcae19d82070e49 0x45441c835f1469 0xdea1e1c17116ea 0x46c0b8446f925e) (w 0x2fdc02185d288e3 0x5ba282c40b06f2 0x2b448940a7814e 0xf34528457587b2))) (q (q (w 0x1a0e494840a879b 0x1a72392c4f915e5 0x1cee2e1844f0312 0xb940aa89d71539) (w 0x18040ba475d85d2 0x45406b87ad8d26 0x95454e482b8b8a 0x40c068809b188a)) (q (w 0x20ac43541018202 0x41c196482b84b2 0x13c415809b006e 0x41e3a4876b00ce) (w 0x59a415c2b71539 0x276080809d06c6 0x1e2a46ecc39102d 0xaec415491380e2))))) (q (q (q (q (w 0x1d74489809c9057 0x41c3328021003e 0x1e2c3a4876b0176 0x2a7412a897e803f) (w 0x4040ae82e905ca 0x57a04ec78b1226 0x271c1a0410186c6 0x106c44188651072)) (q (w 0xd943eb881709c2 0x1e4028805310d6 0x2cc06a86650762 0x21cc01080a30202) (w 0x2ce300869280a3 0x106441c81310f59 0x1240ad8665017e 0x21cc01b85bf00a2))) (q (q (w 0x1fbc17282ed153a 0x20ac01080d7060a 0x2a7406886f68093 0x126024809304aa) (w 0x1bc17486691889 0x1e2c00f809d0092 0x60c0be876b0e92 0x1cea00fc1770302)) (q (w 0x42c43880a30716 0x58c0ae82bf083e 0x93c03782e9188a 0xe9446e88388093) (w 0xec4439838910d6 0xc1405182ed06b6 0x34454e8255006e 0x3122028c0491056)))) (q (q (q (w 0x144089815d006e 0x2a72028c0491056 0x20ac06881571946 0x25c6428a9c8127) (w 0x1440498113006e 0x1e2c024c0491056 0x5dc0c1817d0e92 0x25c0894051803e)) (q (w 0x24e0aa8151060a 0x27608883630145 0x311408780bf82ce 0x41e127806f05d2) (w 0xb940a98a191539 0x195440b41519056 0x26420f835d070a 0x3440898167012a))) (q (q (w 0x96412a886b153a 0x20ac0498151060a 0x5f43a4878b020e 0x14400f81770306) (w 0x7c0c0876a803f 0x9641d98bec803f 0x7c568884680a3 0x41e62382a48127)) (q (w 0x1dac049817f0e91 0x311c11d40939932 0x9640bd874882a3 0x11d4222878b1122) (w 0xeb400f884702ee 0x309a0aac01f108e 0x2afc2ae415b888e 0x15bc41c830309ce))))))) (q (q (q (q (q (q (w 0x107c21b811b05ba 0x2b440cd878b1806 0x11145b343418fde 0x8e445e81fd10ca) (w 0x1d24124817b0f16 0x240c2ee870f0682 0x16f444185b90312 0x7c423817710e6)) (q (w 0x21ac3eb87ef0126 0xfdc583415582aa 0x211c0bb815508ea 0x5542218093003e) (w 0x28a00fc01f108e 0x1c4049c15f021a 0xd060df84cc82ab 0xdea2aec2070d45))) (q (q (w 0x19961c981871252 0x21c2334c2490471 0x175237bc5c3128e 0x13d464d475d8436) (w 0x99c08d86d68faf 0xddc2608a088daf 0x22bc339482b875a 0x11be237816e9123)) (q (w 0x23761d18695124d 0x1bae0e782670dd5 0x106c1da811503ad 0xde20ebc35f14ca) (w 0x242433783e315be 0x17f42ff83190626 0xde2489c16f08de 0x99c1534929925e)))) (q (q (q (w 0x24c623c86ea925f 0xdf2448c89106f1 0x99c45a49418672 0x2fbc30f87e8928f) (w 0x24cc19b87e29297 0x24ce27a8aee866f 0x16ca4abc35b09b9 0x140c4d3888d0446)) (q (w 0x102e20f840a8a07 0x22722ecc5d90d31 0x10ac44d488d8856 0x227654283e69137) (w 0x13624aec99f0c8d 0x1c4a4b2c1a50352 0xeac295411d823a 0x25fe4df869892df))) (q (q (w 0x14b24c2c4451685 0xec405149918982 0xa2c5c3499780e2 0x267e15c8b228517) (w 0x29ea4d0c9c70d31 0x269627485bd0312 0x2bd20ecc02303b1 0x110c0cd49a7874a)) (q (w 0x26fe2b485349357 0x25fa4ebc1911309 0xce41bc497f8676 0x278e481869893b7) (w 0x8ec11e8c751339 0x27d61b1838093e7 0x1a4a4fec4431429 0x57a42ec31710ba))))) (q (q (q (q (w 0x153c3cd49ff86ce 0x28361ae83849407 0xfc4507c4430635 0x307c348893e9427) (w 0x209c50783f70ed2 0x1a4623a8b5d1426 0x24fe1c58a0f08e9 0x21ac18b8af710b5)) (q (w 0xda416f80770ee6 0xfdc41b8769183e 0x242c4378475086e 0xe2c34888150f12) (w 0xe2c5ae893f07be 0xb7e509847480ef 0xe2c16f8077104d 0x22407f4077908a))) (q (q (w 0x311c2fe80a70bda 0x364496861308d6 0x1f543f68a7d0566 0x21b43c488511002) (w 0x67c3a3819702ee 0x211403b819d0ed2 0x3341ec81488113 0x1dcc199865701ff)) (q (w 0xfc441380db07c6 0x2144400858d0b8e 0x2242b9819d0ed2 0x17cc0cf874700be) (w 0x5c42fe89090bf6 0x5dc0cb87890232 0x1fb216fc84500ee 0x5dc0a6869185ba)))) (q (q (q (w 0x1fb23eac1970f12 0xed456188630416 0x1f54215883707c6 0x65c3c4805f0232) (w 0x209c06d819f0e8e 0x82e0ce876907e2 0x242410582df10dd 0x17ec2fe85f3008e)) (q (w 0x5dc08c805f02e2 0x65c3c4819f0e8e 0x11e044884500ee 0x3fa02fc3330ee5) (w 0x33407d83e3010e 0x209c06d805f0cae 0x214440085c707e2 0x65c3c4819f0e8e))) (q (q (w 0x2242b9819d0ed2 0x24242f685fb0be6 0x1dc0bb81710bfa 0x36c07d40ff908a) (w 0x334348814a81f7 0x65c3c481198866 0x17ec2f9819d0ed2 0x209a105c17702e2)) (q (w 0x211404482df87e2 0x5242c981468857 0x172406480fb010e 0xe7c2d2842b0632) (w 0x20042f5891d0cee 0x67c3a388510f66 0x6743b481970f12 0x17b42fd85f3008e)))))) (q (q (q (q (q (w 0x82c0bb81710bfa 0x11e422807701fe 0x11c043c05f05bd 0x1dc0ce876902ee) (w 0x3ea023c089108a 0x17240f6802f019a 0x11a066c6750cf2 0x211403b819714fa)) (q (w 0x1dc0cb8a7c808f 0x16d441340fb908a 0x1da407fc37307e2 0x3ec0238089033a) (w 0x51e422807702ee 0x3342e383bf1605 0xb7c02f839f0c9e 0x1ecc40081470686))) (q (q (w 0x1e240cf874710a2 0x15cc0ce8769032e 0x17ec49580470112 0x3ec0b885fd0bda) (w 0x17e422807702ee 0x20041c8811903d9 0x17ec2f9878910a2 0x21c1cf40cd82e2)) (q (w 0x19842e38675019a 0x67c3a386630c5a 0x15cc0ce8769032e 0x1dc0bb80fb0112) (w 0x1f4440a4087908a 0xe2c043805f007e 0xce44228077033e 0x6743b480ff008e)))) (q (q (q (w 0x11c0bb80fb0112 0x136201fc84500ee 0x24f41f240479342 0x10dc0cd405f81e6) (w 0x20dc09887ec810f 0x3ce13386a2819b 0x47207dc8ad02dd 0x23ac64b40ff97d6)) (q (w 0x47613388230233 0x46c0a3c8eb02e9 0x13dc46e4149992e 0x16cc11184de8337) (w 0x10fc1e185b283db 0x1ad43c582d310e6 0xa7c41c811b0862 0x177411e8b7502e2))) (q (q (w 0x224c2dc8917115a 0x7c3db88531006 0x65c0ad420b840e 0x135a16fc2ed053f) (w 0x16cc27984e7067e 0xb4c16c81c7039a 0x240c16782d1047a 0x17ec2ff88e913a6)) (q (w 0xb7c3c5811b02e2 0x81c00f88531006 0x4c10586f7108e 0x21ac00c88708687) (w 0x20e21b9c5bd0b76 0x107c21c811b0812 0x21cc16f83430f16 0x82c37b884706e6))))) (q (q (q (q (w 0x20e2105c013003e 0x286c5958b971226 0xfdc1f8882913aa 0x214c43585c110e2) (w 0xd0e1b8801f0f6e 0x110c1a184291671 0x46c0b886010d26 0x219400f82df0f16)) (q (w 0x45450243438416 0x22b45ba81711072 0xd0c42386f70b72 0x82e1058865003e) (w 0x63c0248c5b030d 0x5c408a811b0f16 0x36434e88ad0ed6 0x224c0c485b901ae))) (q (q (w 0x21cc1b8801f0b7e 0x10ec3c540498416 0x20e408a811b11a2 0x1dac5ba8171033a) (w 0x224c2dc80d9115a 0x21cc024884706e6 0x20e2024c01f0416 0x5c408a813116c6)) (q (w 0x7c238420b803e 0xd0e2dc88ad0fde 0xd0c3c581970415 0x82e3f785b9115a) (w 0x1f5c2958c3710c9 0x18240e188c5047e 0xb3c16982d90b9e 0x97c0e781c7188e)))) (q (q (q (w 0x21c415982a3054a 0x214c4018429074e 0x364009801f0f6e 0x17ec4e988e90236) (w 0x1dac41185fd0bae 0x1e2c024881714fe 0x2024432434385be 0x92433488bd03fa)) (q (w 0x4c485819f0e92 0x1dac41185ff1206 0xe8416f878b14fe 0xdcc439834310d6) (w 0x1fbc02488170416 0x1e2c1a38a348417 0x454098811b1072 0xdce05981708687))) (q (q (w 0x82c42386f70686 0x1fbc00f8049102e 0x1261a98218803f 0x2332105c35b16a5) (w 0x2c4a10cc0a903e6 0x66405143438882 0x212c256881a8723 0xefe1c986e0873f)) (q (w 0x24243c88b7707c5 0xd4427043c38bee 0x1e7c5c488448813 0x36e06d816e8857) (w 0x1192059c0b316e9 0x1f922c9c8770966 0x16964c987090b86 0x16d636684290b6d))))))))) (q (q (q (q (q (q (q (q (w 0xdea2e3c3ad0a4d 0x7f436d45eb872e 0xccc19a851a8c5b 0x1e2423587ec8667) (w 0x464235464f82ee 0x1d3c06d877c8233 0x2ad42e08b8a81b7 0x2e2c2dd87c08cc3)) (q (w 0x1cfc2e1874a8ceb 0x19e608d88c48cef 0xc12348c5bb1031 0x150a351c2550576) (w 0x66435146cd8ac6 0x1b6e1b487008d47 0xee20fac1f50075 0xfdc39143b9874e))) (q (q (w 0x1bde2de88f68dc3 0x5522bac30b0ae9 0xf7c02f4155831a 0x36e52680da80bf) (w 0x75a380c5c5120d 0x16fc28241d786d2 0x1c262e088e48a0b 0x280a332c5c50cc9)) (q (w 0x17144a147498b76 0xaec15b80068ed7 0x1e7e1d288788ee7 0x1ede4c380250dc5) (w 0x106a3d3c2db0f4d 0x1f4621c89fd06be 0x1f5626b86c90479 0x1fc2044c7db0111)))) (q (q (q (w 0x29f42e0878d0236 0x1d2c2e087468fb7 0x20ec2dd883c8fdf 0x1d342dd874a9007) (w 0x205606b816e9013 0x1fca045c2e70115 0x1e3240bc7f10b76 0x200c09383c90b76)) (q (w 0x20dc63d88328793 0x1e2240ec81d0e7a 0x1fc2413c78d0b82 0x21ea414c7ed0b82) (w 0x1e220a3c131028e 0x1d8241cc78f0b7a 0x1ee2423cc251912 0x285c0b847038e06))) (q (q (w 0x2cd4293486587c2 0x289c27b89570a56 0x21c606c875e90d7 0x212415980d908d9) (w 0x12c0b348738ec2 0x1f7a09ec141027a 0x1ed243dc80b0262 0x842466cbc3145a)) (q (w 0x31ac0b848dd964e 0x3642f747b58f6a 0x23de027814091cb 0x27ea483cb451079) (w 0x5ac2da89070b7e 0x21bc483839e927f 0xe54112439f9036 0x4c441749078306))))) (q (q (q (q (w 0x4ee09d83789287 0x206a4d0c0eb15c9 0x4f40b049fb8846 0x27ee4fd880a827b) (w 0x89e26e822709c9 0x1382272c35510f9 0xd6420d805509f6 0x16cc21a84e080ab)) (q (w 0x10f402a834d09f6 0x10d61ae822c80ab 0x4a43ec3631491 0xe4c3f649fd839e) (w 0x28162b28a289407 0x7440c3838d17ed 0x74622486aa830f 0x21f2355c03302c9))) (q (q (w 0x155434c4a0f897e 0x924453455588ee 0x284e19d8378914f 0x1e1a50bcbc318d5) (w 0xc0a50ec74502f6 0x95c4c84a1f840e 0x288e188837a9443 0x23a44e689b10f79)) (q (w 0x92443647bd9306 0x1e3438287849363 0xf441c4a258f12 0x1c34342837e9467) (w 0x14197437f877a 0x1a16159874e865f 0x77e0f381df0931 0x28f20f6c4fd03d9)))) (q (q (q (w 0x32c251ecaf306ca 0x23d40484a418902 0x31a45c74a4786ba 0x292e2df879a9493) (w 0x29663f584790fd1 0x83a52fc2071161 0x12ac5a4420f8c2a 0x1c6c62383028c2b)) (q (w 0x29b60fc803894cf 0x1482537c131081d 0x2e4c41045d98bb2 0x123c244883110a6) (w 0x214e1ae8a989043 0x214a53ac3490cf9 0x1c44270485386c6 0x16fc5bf435786ae))) (q (q (w 0xda42974a778b86 0x1c4402d4a7b86c6 0x1e452a834b00d2 0x128c0fb8b8280d3) (w 0x2a060fc84cc8e23 0x1a74227850d0e91 0xb6c3bb4a838312 0x14342cf827d0baa)) (q (w 0x14360f387710f06 0x167c28f827d0eb9 0x2a2e13b8b1e8ebb 0x1d7427484ef096e) (w 0x12d45fb8bf50a1a 0x1e0c382857903ce 0x10b42a787790ee2 0x62438786fd0dba)))))) (q (q (q (q (q (w 0x14362e085f70dda 0x1e3428684690f19 0x2a0c37a450d8f02 0x17043c0850d0312) (w 0x1dfa286c78d0a9e 0x8341da83bb1586 0x12dc2ea86b108f6 0x1f243a4827d09de)) (q (w 0x17043bc87710f06 0x79c2a786f70f0e 0x1c142e0857d0af2 0x62437e457d8a9e) (w 0x14342e0857d0deb 0x2cac3bf457d8f1a 0x13a425b8787084e 0x31b23aec7790ee2))) (q (q (w 0x1d742cf851f05a6 0x11a42bc82a9055a 0x14c423a83f30716 0x1c3c37e86dd083e) (w 0x153c0ce85c10312 0x14363c6857d0a1a 0x1e34286868508d1 0x182438a81c28a1b)) (q (w 0x22f412182470b9e 0x209a2bec20717e2 0x1a161f884431686 0x28c424188e11619) (w 0x110c3f08cbb0b62 0x18641fe475d8ac6 0x2baa3f0c42907be 0x1df434288e18886)))) (q (q (q (w 0x2bac5a146858fc2 0x1a344568aa28fc3 0x1e2c594877f0e1a 0xd941ad868b0eee) (w 0xfdc3a780dd1216 0x286c39683f10efa 0x1a1634288270886 0x1df655b89f90a8d)) (q (w 0x15fa3c5cb310945 0x15fe4a889870e2e 0x84238bc363148d 0xf3c55b49f986ae) (w 0xba40064a318a8a 0x2f41f74a8385ca 0x160c2a18547093e 0x2a4606c80a6951b))) (q (q (w 0x36438982b31221 0x2a560bd81709223 0x19e254ec249014d 0x11c42ff890302a2) (w 0x2a860248c4a82a3 0x24a551c0d902dd 0x7f40534093831a 0x107c3418378831b)) (q (w 0x1a0e20e84190672 0xce434e840b0829 0x4540b888910bf2 0x67447c440b8d06) (w 0x38607081748bf3 0x5d2054c9330151 0x27242dc46838262 0x1c8c64387049123))))) (q (q (q (q (w 0x2aa63b685311267 0x15562c685550e3d 0x13ec5b689f909c1 0x7c2aa876f0886) (w 0xfa43b284ab1552 0xd2431488f50622 0x1d6c1f8876d0b82 0x2a3c1f4870a8aab)) (q (w 0xe84382854d0a86 0x1d6c66887690906 0x18a63b283f10eda 0x6d41cd8a1b0e55) (w 0x9fc2ac81e3042a 0x1c24369851d09ae 0x1d4425584e90e0a 0x62436e87630eb2))) (q (q (w 0x1d9c2dd8699138e 0xd7419c83f10eda 0x27e44f7876893f3 0x1d6c1d083f106be) (w 0x27e6314876f0eca 0x18a44fc814f0701 0x53e241875b0742 0x1a6445087290cd9)) (q (w 0x1db43ad83a10b82 0x85c517462987e2 0x15e42cf84d504fa 0xf6437e870f138e) (w 0x1d2410681890d32 0x139c2a785bb08d2 0x1d4465689ef0ede 0x1d9423c876d0eb2)))) (q (q (q (w 0xd7c50a876e841b 0x1c14314854f06ba 0x7c23c820d0ed2 0xfc43b68765029e) (w 0x53e3b3875b0742 0x317c4a8840518ad 0x1b8c1f88531090e 0x8363ad83a1029e)) (q (w 0x23d41ae808118ad 0x2063ad83a1029e 0x14fc0bb881514a1 0x28ec3b78a8f0522) (w 0x2043b488a908ee 0x16e434c88ad138e 0xce4191876707e2 0xe840a788f506be))) (q (q (w 0x206106801f0eb6 0x1da42d982f718ad 0x1db42dd85c10ede 0x23d41ae835f0102) (w 0x1d6c1d083f1029e 0xee42aa87688103 0xfc43ad83a10102 0x9241cb83dc8103)) (q (w 0x286c0ac872b039e 0x2041b88c930122 0xfc43b684ab0b82 0x24cc00f414f8eca) (w 0xfc43b2814f0eda 0x1da41d681e0829f 0xdd20a7c3f1029e 0x15e20acc3ad09ee))))))) (q (q (q (q (q (q (w 0x16ec00f854f0dea 0x110c21b876f0e2e 0x1db41bb84a902b2 0x1d5a0f0c14f07e2) (w 0x2bdc00f87c905ba 0x11141b4876f0e9e 0x2b82106c41f0886 0x12dc2e783bb0c12)) (q (w 0x1d5a10bc54f043e 0x109c32b81b505b6 0x1d4413e82170e92 0x17dc37687630eb2) (w 0x85e25a81e70b82 0x13bc25b86571515 0x85c2d0859f084e 0x153c3b187590ea2))) (q (q (w 0x17dc37681890e1e 0x79e25a81e70b82 0xfa429b84771151 0x79c3af8ac3076a) (w 0x17dc37e86ed0af2 0x7c2a784690312 0x17040a78491099e 0x7843b483f10eda)) (q (w 0x1a941f48b2e83cf 0x53c1f8858d03ce 0x7b452241e183c2 0x13ec24084dd124a) (w 0x8340f0876f0e46 0x53e1f8876d029e 0x15e42138bfb17f1 0x8044bc86f70be2)))) (q (q (q (w 0x230c37e81cb12fe 0x271c0c486dd09d2 0x20b20e5c5c10d32 0x10dc50d872b0492) (w 0x1d643a881cb0ebe 0xf2c1ea41cb8ec6 0x171a0f3c54d03c3 0x12a43b481ed89ce)) (q (w 0x8362bc89a50b3e 0x153c0f0c1e1003d 0xfc43b6820d0a9a 0x16e42ee84370eae) (w 0x1d9c0c4870f0dfa 0x72c009420d829e 0x1d3c0cb8b430ed2 0xfc43b6820d05ba))) (q (q (w 0x12440a787670102 0x22620e5c4370eae 0x8361f887d10796 0x32520f3c1e7003d) (w 0xb4c00f85b306be 0x1d541038a1f01e6 0x72c3b7820d022a 0x10dc0a787570ece)) (q (w 0x1dbc3f087688397 0x10dc0e585bb0b82 0xcaa0e5c3f10eda 0x1f843b483970492) (w 0x53c3b380810eaa 0x1cac0e5875f0eae 0x1d3a106c4431436 0x20410bc1971592))))) (q (q (q (q (w 0x72c3af814f0ece 0x87e0bb820d0ede 0x2d0a10bc177042d 0xb743e4421f843e) (w 0x1114523874f003e 0x1db41d6821f083e 0x1dbc0e5875707e2 0x9ec009421f841a)) (q (w 0x1acc3a78ad10e56 0x16ec10f876909d2 0x1d7c19d820d0ede 0xfc43b687570396) (w 0x72e040814f0ece 0x1cac5cc80911435 0x1b4c38283970a9a 0x120c040876706e2))) (q (q (w 0xfc43b684ab029e 0x150a106c1cb0eca 0x1c1210fc5b11462 0xfc43b6821f0a9a) (w 0x53c0e584830eca 0x1da4106876f0886 0x13ac10184d4841b 0x19b418a865b0baa)) (q (w 0x9fc0ef8551138e 0x2294382869913da 0x7c23c87570bee 0x1da42e084ab041a) (w 0x1d9c3b187590ea2 0x72c3b28081029e 0x232a106c3f10eda 0x16ec2a785f70dda)))) (q (q (q (w 0x7c23c8a090ede 0x1d3a10fc76d0eca 0x107c2198b43032e 0x167427389ee84f7) (w 0x28ba148c76d0b76 0x1e9c148827b055a 0x1d643a885f10af2 0x1c3c37e820d075a)) (q (w 0x1d9c3ab85bb0312 0x1db40e58765029e 0x85c5a1427b87e2 0x15345cc875f0122) (w 0x120c1b8876f04f6 0x8341d68757043e 0x53c3b380810396 0xfc40e58a0907e2))) (q (q (w 0x1172040c20d075a 0x108448e414f883e 0x85e22088ce841b 0x1ad210fc2070d69) (w 0x1d9c1ac805b03fa 0x1d443ac8763043e 0x11dc57f85f684f7 0x87c3b3827b1346)) (q (w 0x99c10b876f0b7e 0x2f74508801f076a 0x1d643a880670272 0x9ee3ab87550ec6) (w 0xed429e847709c5 0x7c3ab82671422 0x1ad40fe85f70dda 0x1d543b1801f04ce)))))) (q (q (q (q (q (w 0x16fc3a887590eae 0x250420a42918ede 0x35c1f7843f0622 0x2c24193875b0f5a) (w 0x104c225853c862b 0x4dc3a98315076a 0x19c43768291022a 0x7c13386930bee)) (q (w 0x1dbc2df827b0eae 0x1eb416487148523 0xc441f780d7054e 0x12043b281cf093a) (w 0x1d5c00288b308ee 0x22842dc86390796 0x10fc36043158d32 0x1dbc2df83150ea6))) (q (q (w 0x9ee13d87550522 0x136419c843f1929 0x99c00f87cf08ee 0x1a6410f89c704ba) (w 0x97c2be4291840e 0x87c48b89c704ce 0x1d9a18ac5b90d32 0x1dbc13d85bf0522)) (q (w 0x1d543b187590ea2 0x3cc00f427b8eae 0xce420d8c95022a 0xa4634c89c709ae) (w 0x17143b684290ed1 0x81c148432b8b86 0xa445b787668523 0xbb42d984e70656)))) (q (q (q (w 0x211c259827b0882 0x5dc3b087550eae 0x16fc195876e84f7 0xcae13e85ce8523) (w 0x164a1acc89f003d 0xdd600985c5138a 0x4c1ba863b12ed 0xa46148876086eb)) (q (w 0xdde41b8a9d0e79 0xee63a581831091 0x20ba1ddc2b9052d 0x20321eac8370b8a) (w 0x210439f8845114e 0x24321eec42b0f9a 0x16942148c130b8a 0xed455544058026))) (q (q (w 0x1e1c0998834882b 0x45408d813102ee 0x8ea099c17502de 0x175c0e38be103c6) (w 0x10862ff89030bfa 0x46c15981071221 0x7c2218c2c820f 0x15cc630894d080a)) (q (w 0xb341698983039e 0x2c040ba85fb11d2 0x6940ff81c70b9e 0x1ffc4278c47039a) (w 0x62213c013040e 0x163c4218c130a72 0xb3421385bf0b7a 0x5d42fd88e91306))))) (q (q (q (q (w 0x173c3588b0108f6 0x71c0ff81a50baa 0x213c62381cf039a 0x109e00982070ffe) (w 0x210a219c5c514ed 0x5a225c43307ee 0xb741f8891f01ba 0x73c4c28787024e)) (q (w 0x20d4091876710b2 0x99c02684870896 0x6401e8b7f0a62 0x218c21988430ae6) (w 0x112e21c8b4281bb 0x3642fe85d7020d 0x213c0cb87871046 0x158421988430ffe))) (q (q (w 0x1d9a083c4331086 0x16ec63081070c32 0x210c3f580dd1326 0x109a083c8630866) (w 0x119445a84278556 0x1e1c63a80d902a2 0x6740cb819f0ece 0x1fac3ff884f02ee)) (q (w 0x210c08385090d8e 0xebc4f944b78866 0x1fac3ff884f188e 0x21a428484b71216) (w 0x10cc42181070b7a 0xa9c21382a2896f 0x17fc2eb8903096e 0x1fac06c81330bfa)))) (q (q (q (w 0x142436385bd10d2 0x1d9c2198843020e 0x41c28486c707ee 0x20a2083c4331086) (w 0x109e1fb81338ac2 0x81c21383f7102d 0x16fc6304427820e 0x41c10384050fca)) (q (w 0x3fc1de8016880b 0x1f8c4c2877707e2 0x16f43f6804d0032 0x109c3ab8c61102e) (w 0x3fe0838207080a 0x116c25bc1790eed 0x116e20f8439088e 0x244c3458b290fc5))) (q (q (w 0xd6c0bf8365002e 0x116c50d873507e2 0x23ec48587df0716 0x1d5c06c87e7034a) (w 0x41c1038405084e 0x101407f813301fe 0x206a07fc107040e 0x16f43a341338d22)) (q (w 0x16fc3e044278e9a 0x16f442b445b9402 0x9244a444eb90a2 0x195a277c86f10c2) (w 0x52c1ec839b0062 0x32408b80b105c2 0x6d42f1897d0c92 0x81c0d288b50556)))))))) (q (q (q (q (q (q (w 0x71c2fe85bd0402 0x17ec2f98465039a 0x3640b785ff0bd2 0xc414c80fc8063) (w 0x5bc23285fd0bda 0x1ddc39a899d01b2 0x6740cb819f0eae 0x1f9c3ee84051826)) (q (w 0x41c1048207034a 0x205a018c0ff02ee 0x81c202803d11c2 0xc601880ff020e) (w 0x2c642085bf10c1 0x3263b785bb0ed9 0x1cfa07ecb3b033a 0x210a07fc74d0b7e))) (q (q (w 0x22045a441078866 0x12a42c541179162 0x364148414b822e 0x826074801707ea) (w 0x73c30e85d7054e 0xa2460280b11162 0x97459d845b0572 0xa661288257047e)) (q (w 0xc414c8289177d 0xc414c84290dbe 0x1c0a14cc25704a2 0xa6412882570886) (w 0x19644ba88b085c3 0xa145ca86750246 0x8fc12e80310552 0x3f21cdc25104ae)))) (q (q (q (w 0x10160bb803d1522 0xb44098804d1005 0x205c11c861b11d2 0x29a219c031080a) (w 0x275423a8445149a 0xfdc2c583f10a4a 0xb841cd84050866 0x9641288299137a)) (q (w 0x8fc12e803104ae 0xb8622281608533 0x5c258817b1072 0x2dc31083f10c02) (w 0x96c13782390182 0xbfc0b5823f084e 0x16f43b7439b8636 0x10ce41c8179183e))) (q (q (w 0xfc41fb89d5014e 0x5ac11f839b15a2 0x364040439b8636 0x175c48a82a3002e) (w 0xe6a29fc2390c3a 0x209a1cdc2990062 0x15560bb81970cf2 0x2e0a2b0c17b0cf1)) (q (w 0x71439887ef04aa 0x180411b88b1152a 0xb4432086431206 0x20a40ad88270fb6) (w 0x9c44e08541126a 0xe6c17f85350512 0x974018823f0532 0x73c38887308533))))) (q (q (q (q (w 0x18fc2eb82a1038a 0x56c15487db05a2 0x21b21cdc829060a 0x1fbc1248769125a) (w 0x65c0cf85550fb6 0x20a41cd8177033a 0xe6c1d689368737 0x16c22bec25d0a82)) (q (w 0xc4138857d0886 0x180c3da457d8532 0xa2429a4593942e 0x2704138457d8afa) (w 0x15f62be859d937e 0x2ef22cec59d1269 0x15f62be859d0532 0x14fc12488b50ed1))) (q (q (w 0x5dc45a80fc8a7f 0xf429f84268b3b 0x5dc0ce819f0b3a 0x211c3938c648a7f) (w 0x2dc14888b51772 0xaa446482bf0182 0x15f40b58b3b04ba 0x150424345a18532)) (q (w 0x15a2a0c123180a 0x16842a080b10412 0x2cec0b5825d0062 0x325413942098afa) (w 0x29941af83fd018a 0x5dc0ce81970b26 0x205c12e836908ea 0x9c22d0c3ad0a56)))) (q (q (q (w 0x641828531050a 0x21ba2d0c5a1007a 0x29c124899d0292 0x36404089d48293) (w 0x28cc21381490b4b 0x5dc0ce8197033e 0xb8421945c78636 0x2dc1f88017152e)) (q (w 0xaa446482bf0182 0x168418d85c7060a 0xc414c857d0412 0x11144ff420984ba) (w 0x5ec0a4429996ba 0xfdc5274149884e 0x6f41178149075e 0x3a414c883905e6))) (q (q (w 0xbe418d83f1002e 0xa661d7890a845f 0x20a4170c17b1199 0x1d721d7c7ef104e) (w 0xa6450883af07e2 0x31405b822f05da 0xbe455b82710182 0xa1c169825d0062)) (q (w 0x16f442d422f8412 0x275405343af90c2 0xbdc117457d82f6 0x14c4138422f8412) (w 0x8bc10482870032 0x171e1d6852a8b43 0x82414386750462 0x1c7a2f1c5a1045e)))))) (q (q (q (q (q (w 0x31a42418ab7018a 0x168411785e30412 0x1686104828704e2 0x642a0814b0cb1) (w 0x95c33a8bad137a 0x168411f83010452 0x8bc10482870062 0x150612b800c8603)) (q (w 0xff22d0c17b1189 0x11d45ce819d065e 0x120c2a185ab0b52 0x1ee421483ad1322) (w 0x2adc06280bd0a82 0xc04175822f04e2 0x1fc2117c209050e 0x5a180c7e50b86))) (q (q (w 0x221c5ee832f8962 0xc416586430c02 0xff612e820905a6 0x211c5e982bb1431) (w 0x2dc18083fd02ee 0x9c436f80bd0182 0xbb41758429156e 0x2de1178209050e)) (q (w 0xbcc0e7879d0161 0x2f659d82d30c7a 0xff63f285bf0fe5 0xba40588c6908b5) (w 0xff431e80bd039e 0xa1c169825d016e 0x2de11781070412 0x1b342418acd1729)))) (q (q (q (w 0x2adc13880c50ac6 0xa1c49a816b05d6 0x2de104822f016e 0x12fc091899f090d) (w 0x2de44b884d4817b 0x11e44e486bd0da2 0x73c0838031003e 0x5c3e7893e818b)) (q (w 0xe8c2db8af106f2 0x159422d829b0716 0x2cec05b8545169a 0x19ca104c4910906) (w 0x73c01882091392 0x16fc3c040c5818a 0x364232422f8f1e 0x7a138c2910966))) (q (q (w 0xeec2a685651262 0x1584117827101a2 0x94407f845b07fa 0x31411f825704b2) (w 0x41c05b8031039e 0x292451e40c59676 0x208a07fc123017a 0x2de2138c11b145a)) (q (w 0x824553801f0952 0x19c430e89ed05ee 0x73c062823d0c42 0x41c59d80ff0162) (w 0x73c47240c58062 0x3fe0bb803d01fa 0x217a104c7271685 0x1e3a1ddc8610b76))))) (q (q (w 0x9c60cb80fd04e2 0x46c0bd8a2d08e1 0x215c5aa886888b7 0x205c60482670b76) (w 0x9e424681a70062 0x16ec15982710a7e 0x17ec47489d31812 0x3642f7816f0346)) (q (w 0x3fc40b8241048a 0xf407e84051012 0xc40bb8197033e 0x31410480c50a12) (w 0x1fb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,46),(10,136905439977641),(11,1753174),(12,136905372737650),(13,15532473782929555783687),(15,1982578),(18,127008760782983),(19,13826056343),(20,1612413468148555814),(24,128651517878315),(30,136905372737697),(31,1080934836585889873),(34,132503232192683),(35,576519582752784426),(36,1058470171944542347),(38,132506252435616),(40,132506251952273),(42,16980467931),(43,463898252564316182),(47,1540350927046369350),(48,3166841946425577600608726120151796729356886022),(52,114363102011531),(57,7674638263316085088392),(59,8855157802246981025873),(63,13825605775),(64,123709487775768),(67,123709756219537),(68,74962255901851660701016143),(69,139104530170037),(72,1094496220117393614),(73,544756487922148345432622899340),(78,66799977621737040052887692),(80,792721505079378056),(83,216198623455870998),(84,1139543212648005808),(87,139103993348315),(88,1135033564968001638),(89,70374851567648),(90,8117414157133615882380),(91,128654873993263),(94,1121528814071767221),(95,3813551096499689358700330731315340),(98,9298244509317704196143),(100,1135043455740813336),(101,2973983),(102,131956025983003),(105,66497856865312223794495628),(106,121508719665298),(109,10552501466254229504028),(110,75264265928263093891588143),(112,157236001456147),(113,114363101438023),(115,576511335945879578),(120,13577312604388663763017),(121,576523978181787674),(125,29058400278),(126,9298244509314482970671),(128,7711459685072970612876),(131,128657893892202),(139,34760565385583351933820970),(140,4611951758295341178902),(142,563013179299569689),(143,9335174031206992150696),(144,9298276038911934242894),(145,136905372786914),(146,157232310468630),(153,1135043459364692046),(154,1825580289944514897476308764278790),(157,199566729797706),(158,66498963705985443386523794),(159,1044962120431689863),(163,409860555399381014),(164,5111761474865166920670148968030230),(165,5050924161663268136488699775279146),(167,1558366973212639291),(168,247607957310045207031363928093),(170,66498594717059124198318225),(172,132506923573468),(173,1139534413400637597),(178,53199119357155448965939336),(181,138554573062273),(182,391851652635901974),(183,19193397270),(184,19193397274),(185,188022327492678),(186,19193348118),(195,8276094666767776804783862839787552),(196,3383424),(198,770141927713800214),(202,1013430326641533073),(205,1121528814138736847),(208,80273610948643),(213,91819019944070),(214,94018043199622),(215,2535600817311215543840439949131810),(216,124804368777350),(217,1085470876638642321),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(228,1139543212446843053),(229,1040455223410360344),(232,139104395690141),(233,129207784677578),(234,11275657350),(235,1067473514048782358),(236,15436406927),(239,1612345298024603689),(240,777500097263769103972054827067),(243,777492843671939859775008243771),(246,132506722246765),(247,127008761233542),(250,101715027239046),(260,132506252083360),(261,914318695018381448),(262,117269494288334069109948482),(263,14905446625006609326090),(264,11544125578),(267,9335038877586894831756),(268,1139543212648169641),(271,2596457946619690480110059634679842),(272,98967926169768),(274,576514084792041504),(275,1058470170803470504),(278,129206173704365),(279,1135030261869715484),(293,132506722107595),(297,16174653585),(301,131953543487632),(305,139104463233197),(306,10552546536331604877344),(309,11289920815357093109778),(311,12081062034),(313,16241811602),(317,8265127751547974066200),(321,127243722429311588778786836),(325,136904768463029),(328,123155503915032),(332,139103321718929),(333,16174940333),(335,139103321948317),(346,1139544312226742453),(367,16980385949),(368,65892212823396703455649809),(375,76472675473257231524511897),(382,70730646652359981306085423),(384,136354475286586),(385,576493741612023834),(391,517963990765404185),(394,2596457948433337617075271555735586),(397,138555110064257),(399,12027664488512367419398),(400,12027736550504451858438),(403,8929282597998270988423),(405,117269494126184688160931874),(406,6789194545029046280331),(407,19194888224),(409,13577380161132188737607),(411,1288149350664634390),(416,136355549880501),(417,139104060399773),(418,1486246157188947978),(427,1062978718636040331),(428,126035128894307208792604731),(441,8590196762),(442,4868347824999926533880703590154262),(443,594277110627219172277757411350),(444,183623811194954),(445,183623811194950),(446,183623744045126),(447,34760011924705550136483862),(452,120410550648986),(455,11585037213481465954351),(456,7674638252319962136712),(461,344406966260196979200167136170474975125546),(463,827020117424760866123944673404),(471,1135039062928793702),(476,1117015862554853409),(477,1135043460975304806),(479,4612194984015663063088),(481,66194370797589734313164822),(482,12470404365078758055954),(483,1035907082286850064),(484,76171477202652687275352091),(486,8523382168583599734931),(490,1080987070502019162),(494,72544035688071232769228887),(496,1558296054712647706),(497,188022327492630),(498,188022327394326),(499,1540278906820018198),(510,138553498542138),(513,1094503917571096749),(514,623994625882223423587961135146),(516,129758144053387),(517,66196436832925989313568800),(518,1585320401323032608),(519,1558295504352788506),(522,22952960087),(523,136355549028477),(528,157785757442089),(530,1504255607157899281),(531,1135039057157431312),(532,16980582641),(533,1080987069696835665),(535,123314123386407213708361757),(536,11585037196439035723823),(537,9298239962832291504161),(538,129207448772781),(549,1139543211977171104),(550,12987052816778052313120),(551,1585337444088905808),(552,8855419053355559501905),(553,37782510941179011878010897),(554,4243192539750297124886),(555,12765628834750780792858),(556,8590196758),(557,270248416054059025),(558,1558296054712647739),(559,3394610782212584636438),(562,216198623187435542),(563,30789681283094),(564,68727597850680),(565,1288061931168702486),(566,70372502683670),(567,360331405596819478),(568,157234122457117),(573,194620672491619),(574,194621209395299),(575,157236001505306),(577,15705358563),(578,16242229475),(579,16242262243),(582,37480832969646964994277410),(585,1117025214175772875),(586,4722848401019082522671),(587,896344759624742151614636867626),(598,1504264404458922058),(600,19193847840),(601,123155504037921),(603,85765799551001),(604,1058466873409249419),(605,123709823770769),(606,891425031574052344718489354278),(617,106696706686524288022315067),(621,132506923581647),(625,1058470171944239258),(626,120410416062603),(629,138554572284005),(631,623994323835069282400499580945),(632,1639378441399517228),(633,247607957310045204831870730246),(639,129207784521883),(641,1139543212648317101),(642,263428181326936634102202956220396484785082261823438854),(646,9150287690829002579996),(665,132506990731433),(666,16980541628),(669,111834973357749775526150194),(681,1139547611231387805),(682,5030631860932489033582286196826154),(683,9187577555674530676905),(686,4722848400468722704410),(687,1139547611231641815),(695,114852675792881974466011165),(698,247616118444865889210602700806),(702,64683139375779692006318097),(703,1040455773166624936),(704,9298240005718076661856),(713,8043483010118183108640),(717,62870046267198069988769932),(718,9298275994376545435698),(720,1771099123350293921809),(722,15100739607),(730,1085490669324083278),(731,1135030265225158734),(732,3539072),(739,132506990682288),(740,14351864145614343323654),(741,2941243),(742,14499438098204019736582),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3449143),(748,576522881690370096),(749,15089733922307694616582),(750,3547451),(751,8892389116448727556303),(752,14647165183078376472610),(756,3481873),(757,1504264403250888721),(759,211692274780995606),(760,70376865300536),(761,3416349),(762,3514653),(763,3440768),(764,123709823770777),(768,3514655),(769,1292565532004139034),(771,14610402338907670577248),(772,3187043),(773,132506923434129),(774,3252579),(775,9297861641219789971484),(776,3252597),(777,252222472001372182),(778,108203325485551235583762479),(779,14942272563556993163270),(780,139104395993241),(783,70375656783919),(785,132505044336838),(789,11326751249810657181730),(790,6309178319365556379673),(791,9298276025712023183453),(793,127558852329543),(796,3547447),(797,1080990361922691111),(798,3947873480190435123238),(802,111834825621627466419028018),(803,3408000),(806,80273610948709),(807,10552618562593588379670),(808,83569393745953),(809,188030850195478),(810,62128917282895),(811,1824012830304174146),(812,1035926881885814886),(813,1837523629186285634),(816,9150666023438097121409),(818,508960089508986912),(820,1360149213027319825),(823,3481935),(824,3514703),(826,9298276004824792498305),(827,1117015862554927120),(829,1080944184179867760),(830,129207784521866),(831,810742502202245148),(833,157236270161942),(834,9335065899184591740956),(835,123709823770781),(837,1139547611231781084),(839,3383643),(841,3506304),(842,1121528814205984976),(844,3473536),(845,76171477310752275358351477),(848,13355924648406880313355),(849,103365435662481),(850,9150679567226556440774),(851,1053922586415644778),(852,70370891874326),(853,435807185773817442327222927495),(854,1090000867430719627),(858,2596457944502815885657300934148130),(859,1117024662808698958),(860,139104395591825),(864,1094495670428213395),(865,70375254392864),(867,1117024664687747178),(868,2973999),(869,1117024663614005338),(874,4722884455657577693222),(875,4243142982560129482781),(877,133056813555926),(879,9150593965844059193473),(880,1139543762404122777),(881,127008023109774),(882,76473081477297478594846908),(883,133605831098514),(884,1040449725315375251),(885,287236849531992808751834193962),(886,3449203),(887,1089990971020664967),(889,68725987041312),(892,14020088509750865256508),(893,8590647366),(895,9150670551227517247617),(896,4612231016111619711055),(898,66528239034471),(899,129207382008018),(900,66528037625912),(901,130306088231110),(902,1540294300586926102),(904,9150666051479267647654),(905,157232109142041),(906,70375656775722),(908,3514715),(909,576493741612089370),(910,1117015867520983130),(911,1135043461848514770),(912,8966176093294126874830),(913,1139547061408850145),(914,9187564045425672847533),(915,16175046832),(920,1117024664419311718),(921,136355616964829),(925,66526963794000),(949,62128917176352),(953,101716369547399),(954,13208332681419566997551),(958,9150679556779517911186),(965,127558852821169),(968,70375254491168),(969,1139547610761625781),(971,80273610948666),(973,576529479565672540),(975,118211392708743),(977,981864992377716826),(980,8597178130634061840529),(982,8590147606),(984,139102986313901),(986,157244793782304),(987,127008761372879),(988,98968060395688),(990,1032518465439183130984138104858),(992,1135006073687965820),(993,8486186852938812874784),(995,777502516148493557004636192815),(996,563016481593065532),(997,10552672637125198479484),(999,1094498968963571890),(1001,98967590625448),(1002,3984978645766476480550),(1003,1139543212648308924),(1004,309519165923766777377276010522),(1005,1117024659453255707),(1008,139104395993308),(1015,1117024658647949328),(1025,1135043460169998426),(1028,1135043455203942416),(1035,138555109154874),(1038,827016490278295077665666449487),(1039,9298140877039728304144),(1040,1666464917665529957),(1041,157234122432537),(1043,1117024659453255708),(1044,136355549028410),(1045,9335169526511544574121),(1052,1135039057962737692),(1059,123155772538913),(1065,14832754823),(1070,576517382991372310),(1074,414381199000338458),(1077,132506923581620),(1080,119856968712215),(1081,9150593950447943024690),(1083,1008885488952279089),(1084,968388282986668167),(1085,119860592492571),(1086,16175136989),(1087,170977279729702),(1089,28455182449),(1090,94017909022854),(1092,123151745507355),(1093,1094503917638443206),(1094,8965694149300729634845),(1095,126458467762203),(1096,70371898638374),(1097,70374046040086),(1098,563012083009732650),(1099,19940752691209069401735408180678557743),(1101,8458366497383761163933457907425306),(1102,1932092074401251350),(1104,3481959),(1105,270248416054034454),(1106,70376865202232),(1107,34155954825249611701411857),(1109,13893157006),(1110,3547423),(1111,29058400282),(1112,1360143715536330794),(1113,1094498968963571858),(1114,30789681283097),(1115,2482463),(1116,1288158150919012384),(1117,13356465085309967097903),(1118,1360145915297792047),(1119,138555110105273),(1120,14020088512500382261301),(1122,216198623455871002),(1123,19193929753),(1124,12416606354),(1126,8043483010668542902304),(1128,1013430877135569050),(1129,1139534415480963225),(1130,103914385932346),(1131,15101198493),(1132,61816607172050968150277726847409487922),(1133,3514721),(1134,98968060395691),(1135,576523978249035802),(1137,707150362641645626),(1139,9298276038914215903288),(1140,3416379),(1141,2580767),(1142,1139547061408899291),(1143,1134987379708313724),(1144,1008886590141939808),(1145,65889777961272512348520488),(1146,1040449725382910154),(1147,119857170497679),(1148,123709823770784),(1149,139103322103968),(1150,1040451924875935951),(1151,139102919450778),(1152,1139534415481012378),(1153,3481903),(1154,206716776947813),(1155,576514084792033297),(1156,3449175),(1157,139103322112160),(1159,139104597401820),(1160,544963044648894489),(1162,170430141235250),(1163,3547439),(1164,238047489024038),(1165,3416445),(1167,2213875028713502097430),(1168,1139547611231699122),(1169,1139543761330290895),(1170,1094504467595583658),(1171,1058472370632261839),(1172,157785287942218),(1173,3416411),(1174,544963044850221081),(1175,1396179110363185174),(1178,136355549806721),(1180,1288061930967343126),(1181,1135039057694302232),(1182,119861129461783),(1185,1008926169741352987),(1186,576510784042172438),(1187,517946396498984985),(1189,11142887389285801394223),(1190,4125806661722910743014263376384913609589063714),(1191,166037731794982),(1192,1040455773166624934),(1193,8080394566547161645196),(1194,1117019166458519654),(1195,129758144512209),(1196,9150670557278186635437),(1197,126454307012635),(1198,576524531696025650),(1199,76472675437228434505547921),(1200,1135030266030686301),(1201,129206173802669),(1202,199018785882147),(1203,1040445877024596103),(1204,94905289007684416478355482),(1205,136351858401432),(1206,6494024117452704669832),(1207,1085497266461343889),(1209,1035947767102824487),(1211,225205822710661142),(1212,37783396502000237560561704),(1213,15772434475),(1214,2170465435547780508135207559380998),(1216,986402131404865678),(1217,3416435),(1218,132506251952285),(1219,1040455773166624902),(1220,1360145915297783846),(1221,1008889887535661113),(1222,1630414672786972770),(1223,13651153631026661179442),(1226,11544125583),(1227,8892123365033888587912),(1228,1360216295249141798),(1229,1612345298024710191),(1230,1080943079298834479),(1231,136905507012789),(1232,64986551913254707258335368),(1234,563013732679901244),(1235,120410415964302),(1236,810742502202146832),(1237,139103321661585),(1238,1396179110363332646),(1239,29922832695026112912244742),(1240,9150665990444492906513),(1241,1044962121573064870),(1242,1139543212648267957),(1243,1594332548849590311),(1244,1666395090623021115),(1245,139102919475402),(1247,139104932561077),(1248,139104933011644),(1249,14631002247),(1250,1035951066040360999),(1251,3481963),(1252,238047421874214),(1253,139104060407989),(1254,1414193508939948058),(1255,55617266144289887205113992),(1256,32644945066126123295170586),(1257,3416427),(1258,14362542103),(1259,132506251927705),(1260,1360120625725022250),(1261,183632065593423),(1262,139104597401773),(1263,132502963167313),(1264,14020088512500852293692),(1265,2482304),(1266,1058466323049865370),(1267,14020088508102268911676),(1268,1094495120404332698),(1269,1414199006430928938),(1270,3449191),(1271,1117025214578606288),(1272,8929206034605582499975),(1273,11142914413083662606374),(1274,121509928059078),(1275,138555110105277),(1277,9298140911124588765262),(1278,843815),(1280,1008905284121591904),(1281,1080917242319331386),(1282,1121529913650462901),(1283,1058466322915647686),(1285,1139544861244612796),(1286,121509995208846),(1287,136905372786909),(1288,14698561690),(1289,1504261105521393743),(1291,14631010331),(1293,15101296785),(1294,1053928084376207393),(1295,4722848401019082498074),(1296,132506654998697),(1297,183631797157967),(1298,9150666050924813647900),(1299,15772434602),(1300,1121530463943221474),(1301,1099011915513651410),(1306,120410080518298),(1307,931039717589282765553613455432),(1308,132506990739625),(1310,136905372786864),(1311,1751936541212729354),(1312,1094503917570711699),(1313,247615514129579594972783525894),(1316,1085494519024484529),(1317,563013732344275036),(1318,85772108693537),(1320,1040449725517127830),(1321,123709823779005),(1322,114363102093451),(1323,129758144512172),(1324,1053968764360220730),(1325,1044962122311319758),(1326,13577312604388730871887),(1327,11142315362309506465839),(1328,13208337187767973437487),(1329,9335147006313780191410),(1330,15906595026),(1331,316942875637788182249593954330),(1332,118211594469399),(1333,111225898279992691517685777),(1334,128102769434758),(1335,1558295504352788539),(1336,7674638256169058181256),(1337,113260167282715),(1338,129207784562826),(1340,55616491349509745386070151),(1341,132506722214064),(1342,131951865233435),(1343,139103322103961),(1344,136355549880457),(1345,103915124400275),(1346,3514711),(1347,1085496717980573866),(1348,132506990280809),(1350,75264598438096210168004755),(1352,216198623455871001),(1353,8855491110951476633678),(1354,157232109142033),(1356,114363102478471),(1357,1058470171206344843),(1359,98967590600762),(1360,129207784661199),(1361,19193397273),(1362,238047623168022),(1363,16175136944),(1365,22951944274),(1367,1094503917571063974),(1368,1094503917638443174),(1369,127008760971335),(1370,1080962878159519856),(1371,12685041810),(1373,9334899240155895947312),(1374,13651108582384393183291),(1376,1008926173768163386),(1379,2028456387322359815825276063072266),(1384,15100780689),(1386,224308023312483),(1389,9298212975316300472413),(1393,14462706768234112671750),(1394,55616380669045303061651592),(1398,103365435777184),(1399,139104060317884),(1400,1504258906229702735),(1401,1121528814205984944),(1403,1094504467595583709),(1404,120960977158227),(1406,132506990543021),(1408,14351864159359312551942),(1410,1139544862318485692),(1412,118211594018951),(1413,1094504467595583690),(1414,1121530463204958380),(1415,76473708765680674817933492),(1418,1121530463943221479),(1419,139104597410011),(1420,13355929156955920621615),(1421,1117024664487215277),(1422,1135030261869674529),(1424,981902380672598215),(1428,1089992070801309898),(1429,1090000317541212374),(1431,9298276039463637147858),(1433,1139547611231772903),(1435,127008761233547),(1437,138555109933185),(1438,85768417001505),(1439,1094504467595583665),(1440,132506722107537),(1441,132506252443808),(1444,13208386729564038815791),(1445,1139544311555596466),(1446,136905372336297),(1447,103915124400267),(1450,492747810991224017340240771176099479879714),(1452,120960977158219),(1453,9298276039463032750258),(1455,127558852821160),(1457,1013430323420307610),(1458,15772295338),(1460,123709756661920),(1463,139103993299132),(1464,16980254908),(1466,157236270161952),(1468,13208386729564038815782),(1469,1058466322848104590),(1473,9150666051479267508390),(1474,9298276032309361516649),(1477,1116991675178483832),(1480,85222352937094),(1482,124806650757288),(1486,1085497267669557417),(1487,1135044011537260713),(1488,1396179110363332630),(1493,810742502202212376),(1494,1053941280395296874),(1495,139103456174248),(1496,927840490828922958),(1497,1035941169227751463),(1498,289708195511483172388663255046),(1500,123154966257689),(1501,1139543212715114672),(1502,139104395690160),(1503,139104597450940),(1504,3039519),(1505,119857236893723),(1508,1139547611231748280),(1511,132506990739641),(1512,3357573160184586780704),(1513,123155772473377),(1515,1630433370859986986),(1517,132505043869801),(1518,133605361377434),(1521,16980541621),(1523,9150666051479267508358),(1524,1819518574713471015),(1530,122408351372412926619615298),(1533,15089981642828732006434),(1534,13208413754460270772271),(1535,8966099522201434030248),(1539,1085497267669303441),(1541,132506923524266),(1543,79171347234849),(1546,1288168046523809824),(1547,123709756252314),(1548,8855364976073895190575),(1549,1035951624051933391),(1551,1080949682677350433),(1552,8855139796090580492315),(1553,981883686357368922),(1554,85772108308513),(1556,1139543212648358057),(1559,121509928059022),(1560,136354072559643),(1561,98967925956720),(1567,1396182408294162473),(1570,101166680875153),(1571,30225580726323877744304167),(1575,981888633891168346),(1577,1139543212648317100),(1578,138553095847963),(1580,1135026959375114298),(1586,8117414155484147122321),(1587,132506654736553),(1596,981868291314892833),(1598,1134992876326101017),(1599,1080987065535692849),(1600,8264992619920727711840),(1605,1116971880478416921),(1606,8855473062466562695215),(1610,1094495670428688586),(1611,1414199006430904349),(1613,139104060448956),(1618,12322934004627232448591),(1619,56825306493165181198278796),(1620,1139531116342124698),(1622,1139547061341700303),(1623,1139543212648317117),(1624,133605830647955),(1629,139104597401825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc202898505f9 0x48c430803101fa 0x31400c8531090e 0x1faa138c1cf01ff) (w 0x12a40f640dd81ba 0x6423c811709aa 0x3fc11b861b13a6 0x8fc284827101ba)) (q (w 0x37601880fd018a 0x3fe43485bb10cd 0x115a0f6c54b003d 0x10dc22288030792) (w 0x186c4958b43083e 0xc411f84050472 0x37440b80ff01fa 0x16ec3e540ff818a))) (q (q (w 0x188447486010f8e 0x10dc22282390c36 0x3fc09983a708ea 0x8fc12c840501ba) (w 0x31601880c501fa 0x37606287e10886 0x14ac4e582290dbd 0x140407ec4290b66)) (q (w 0x11e400f40ff9442 0x1b7c273808b09aa 0x10a412b825101fa 0x126c07187d481fb) (w 0x14b429584a909ce 0x18744e989ed01fa 0x25540e7823d0c36 0x10a4083803101fe)))) (q (q (q (w 0x38e06e85b5018a 0x10a429989cb0dbd 0x16d41d180e281fb 0x2f4c2c940e381ba) (w 0x3f628080fc81ff 0x99c5bc85cb0595 0xbac17386de8453 0x9c61338056846f)) (q (w 0x190c1de871908b9 0x15fc00b4279871e 0x107c21e871d04f2 0x2ed213cc42904ce) (w 0x14e429e848b066a 0x1af43788b49093a 0x9c44e480e901ca 0x9e44aa81cf08f2))) (q (q (w 0xc042da842904ce 0x41c0188531090e 0x374062842901c6 0xe8c57e86de84e3) (w 0x7c5df85a70ace 0x3742da823704e2 0x9c607180c50852 0x14aa13cc3690a65)) (q (w 0x120c2a283a30b4e 0xc0213cc25704f2 0x2bbc0e782d30452 0x14cc29584a912aa) (w 0x8a612b84291472 0x7c114836901c5 0x16d4071827104f2 0x2dc01880dd020e))))) (q (q (q (q (w 0x95c5dd40dd818a 0xce44f4871c81c7 0xde45098115002e 0x23a433882cf15e2) (w 0xe2c11e861b0c42 0x14ac114801f039e 0x255407182d30602 0x31421480310a66)) (q (w 0x38e12b810701ba 0x38a09dc13b09ad 0x1352071c0c50a02 0x73c23c823d0d92) (w 0x8dc2808aee8453 0x9c606280e30852 0x159c2a483b502e5 0x298425481c90dbe))) (q (q (w 0x1c743e78017062e 0x187419d890913da 0x8a411e87d5003e 0xc42418955039e) (w 0x38c08380dd016e 0x72613880c50852 0x7143388ab306f9 0xcec26b87d50d9e)) (q (w 0x10f413180fc8453 0x14c424382290e3a 0x10a408380dd0062 0x2ef207ec1c9018a) (w 0x2d2c36f81c984a2 0x2ef2114c429046e 0x1b4448b8239047e 0x7c114847709aa)))) (q (q (q (w 0x41c05b803101fa 0x31421480e3046e 0x1e04093830081fb 0x16cc20f844908ae) (w 0x10a415a88ed0e3a 0x23b438e833b084a 0xad412c8677020e 0x10a411b82510dbe)) (q (w 0x1884338861b1256 0x139c018823f0472 0x31407180dd01fa 0x8dc07e84e71776) (w 0x38e062842901c6 0x301a07ec5010189 0x3f464d422984b2 0x2eaa07ec0c501c6))) (q (q (w 0x228c4d480d91356 0x19fc54f811b08b6 0xb4c17682eb05ce 0x38c062803101fa) (w 0x31422180e284c7 0x73c51087e884e3 0xcec09d87d50716 0x37401887eb0fc6)) (q (w 0x5dc466427984c6 0x287446642fd88ea 0x1cf4170877e8793 0xecc1e4813b0676) (w 0xc413c82fd0716 0xbb416980e301ba 0x31413885ad09ce 0x16a412b85c681bb)))))) (q (q (q (q (q (w 0x38c062826301ba 0x37417c844a81bb 0x31607e80c501c6 0x73c0e1848d1631) (w 0x2674133859281bb 0x3140188a17118a 0x1fb42e287e481c7 0x1e242e2878081fb)) (q (w 0x21a42de88628277 0x135c288807684c7 0x13cc165407786f2 0x2ad42e28a0084e3) (w 0xf1c124863a84f3 0x314018823d0472 0xbf622d87ee85c3 0x31449a8031033e))) (q (q (w 0x49c48086ca8793 0x26fa093c935022a 0x15340a5440585ce 0x142c44b86eb0552) (w 0x274c26c84d50612 0x11e408b861b0916 0x216a08bc5731162 0x16ca0a5c8410b8a)) (q (w 0x130c22482790a0e 0xdd42f781c50946 0x31420280310326 0x46c301437582ee) (w 0x3641ba813b1046 0x99c243803101ee 0xdd606280fd003e 0x4ec08d860308e1)))) (q (q (q (w 0x5dc1ba8291031e 0x3f400f82670062 0x110409d4375818a 0xe3c3d8811b07aa) (w 0x130c474827905a2 0x52c11c878b0c36 0x1014018823f022e 0x3f400f8267090e)) (q (w 0x8cc2d94425818a 0x4541ea8441042e 0x208c168838f0276 0x18dc318860111d2) (w 0x9e414880d91742 0xc1415482bd057e 0x7c1338375084a 0x31407e84050062))) (q (q (w 0x1ef42fd42179382 0xc450b833706ee 0x235c52681d7018a 0x110c2d98b711436) (w 0x275400b89c1003e 0x75e10b83f707e2 0x235c526899d014d 0x27540eb8b711436)) (q (w 0x31401883f707e2 0x38a0ebc2170886 0x286c36d88d7149a 0x16cc1fb83f116e2) (w 0x75c08389c1003e 0x75e0eb81070886 0x85e124817f014d 0x306219bc4431435))))) (q (q (q (q (w 0xb8411c84a71446 0x19040e289030cde 0x121c13382cb0c7a 0xdd60628031003e) (w 0x24842b18557023d 0x8e428c803e823f 0x190448180c506ea 0xc400f82670596)) (q (w 0xdd417c88fa86eb 0xbac173811f05a6 0xdd623080b703ae 0x38c08a88d30ead) (w 0x26742d0817b1522 0x31401887770e6a 0xb9c08f801f05da 0x38e05b81d705d6))) (q (q (w 0xdd43c3845b0e89 0xbb4169803101c6 0x71411e40e383ae 0xdd601884c30946) (w 0x135412082ab0919 0x52c23c8117112e 0x2144400874706ea 0x15cc06280310f66)) (q (w 0x52a1bbc1db020e 0x171443b811706ea 0x41c062803106ee 0xc44491805e822f) (w 0xfd42508a5b002e 0xa44170805f8986 0x240c4e38a85022e 0x99c16586410c86)))) (q (q (q (w 0x121c07180fd04f2 0x2dc018811f003e 0xbac169858d018a 0x7a071c1d705ce) (w 0x19145a4405f80be 0xa4402f814b08f2 0x180454286ed1046 0x1904321863f1142)) (q (w 0x7c24382670596 0x9e409d82bd023e 0x2dc018810701fa 0xb9c17582d3018a) (w 0x38a02fc1d705da 0x1fba02fc05f066e 0x180441387db152a 0x1554310815b0532))) (q (q (w 0x24d441480311162 0x2a5205bc05f018a 0x209c3f782e1116e 0x24d40ad829901c7) (w 0x38a083c05f018a 0xb14083819f032e 0x120c05b823f0736 0x24d441480310922)) (q (w 0x135205bc05f018a 0x18240e180e3891a 0x21442fd85cf13a6 0x92454a82d50f66) (w 0x65c3f78c21104e 0x1b1c2c68031033e 0x31449a81db1052 0x38a083c21b00be))))))) (q (q (q (q (q (q (w 0x11dc3d985fb13a6 0x1c4416a8249152a 0xc1441387db0fde 0x41c0ad8aed0532) (w 0x1634018823f0436 0x24d40ed88290d8e 0x31402f80b70e62 0x1f6c2d087ee816f)) (q (w 0x15540ad8299104e 0x31449a88290062 0xbf441340e380be 0xc40ad81078532) (w 0x17c06289351052 0x65c1e48826822f 0x24d407180b7022e 0x2de02f80c51052))) (q (q (w 0xb4c17682f9020d 0x20a449a8031016e 0x2f8a05bc05f018a 0x26ac16040e38ace) (w 0x41e175824f060a 0x1adc279833f00ed 0xb4411e8a7f039a 0x274c481866f0582)) (q (w 0x17ec2ff830511d2 0x8fc12288511002 0xc42d08249152a 0xbac10984610d8e) (w 0x38c33081070fde 0x17c4148127126a 0x56c4134077818a 0x1984175893500ee)))) (q (q (q (w 0x1de06280e300be 0x173c11e860901b9 0x1ecc42889d31206 0x91412485fb0bfe) (w 0x1f6c2d08a9505aa 0x65c3f788270792 0x19841098077033e 0x1b1c49a858d0062)) (q (w 0x7c071805f1052 0x20203bc0b7018a 0x5d407480171356 0x1fbc062805f126a) (w 0x190c3008823152a 0x99c01887db05a2 0x17c41380771052 0xd942d94077818a))) (q (q (w 0x2de223847505da 0xb9c33040dd926a 0x37403b410785d6 0x1da06ec0c500be) (w 0x17c49a80dd032e 0x23ac389405f818a 0x29f43f6876912d2 0x5fc548407790de)) (q (w 0x91c0e78b5481bb 0xb6411c85ef0a26 0xb44167826704be 0x17fc47489d31206) (w 0x1fcc08d88230bf6 0x1dc06c85bd0f7e 0x13ac01884331276 0x5ac568883904c6))))) (q (q (q (q (w 0xc6c1fb805f018a 0x1de062805f02d6 0x164413381c309a9 0x1ac458088a305a2) (w 0x23a44f585d50b9e 0x17ec36881cf039a 0x17bc3d9880110de 0x9044ce816f01f6)) (q (w 0x3640bf82450492 0x109c1fb893b01ba 0x13ac0b5826300ee 0xc4062805f0636) (w 0x2c542c28ab08063 0x99c02fc305003e 0x2c0445182d105a6 0x7140e6863b0b9e))) (q (q (w 0x23a401885ef13d6 0x20043d9816f0bf6 0x120425e83ae80ef 0x1ac43628a2708fa) (w 0x99c12f801f0baa 0x1dc0fe8235054e 0x9044ce87b310de 0x133c11f82450492)) (q (w 0x109c27585730062 0x5bc2fe89ed0bae 0x17842f2806480ef 0x23c64b84670556) (w 0x16f4400803f188e 0x17ec47484eb08c2 0x8ec0e381a50bd2 0x7fc0b785ff1206)))) (q (q (q (w 0x5fc03b80dd040a 0x289a01fc42701b2 0xaac4a6801f0902 0x201c623806588ce) (w 0xc426781ff007e 0x17ec4c184eb0ae6 0x71c06e81fd034a 0x1dc11d81cf075e)) (q (w 0x3640b785ff1206 0x1fca01fc42702fe 0x8ea03bc7ed0b7a 0xabc2f08627049a) (w 0x97c62381ff054a 0x4643d98801059e 0x46c06c85bd05ba 0x17f42eb85fb11d2))) (q (q (w 0x23e41185ff1206 0x5342f085e500c5 0x21415382c304be 0xeba031ca1b083e) (w 0x18c0e78c4700ca 0x46c06c8573099e 0x175c2fd89830be6 0x201c3df88230bfa)) (q (w 0xc45688839011e 0x7f4275803f010a 0x18e03b820503fe 0x1960e382af0549) (w 0xb4c133805f075d 0xb4411f81c5039e 0x18c05385ef1146 0x1942fd88e90236)))))) (q (q (q (q (q (w 0x20e441185fd0bae 0x1dc018803f15a2 0xfc568843301b2 0x138201fc93b00ee) (w 0x13ec00b82d30c5a 0xfc45b8835b0d0a 0x7f45b2405f9216 0x267439a80dd00c7)) (q (w 0x2dc485833700be 0x15f202fc031007e 0x1cac3a7824900c6 0x2dc02f87690102) (w 0xc401f890b066e 0xa6c27b8a56807f 0x14c45078485075a 0xc401f80191686))) (q (q (w 0x7c13e894c8033 0x7fc59982a3059a 0x260c2eb811b02a2 0x17f43ab876511d2) (w 0x16f40e381cf0bf6 0x92405384650962 0x1da449d801713aa 0x2043a8872b0e9e)) (q (w 0xc426787590ec6 0x65c0cf81770ae6 0x1bc201fc019007a 0xc4267894d115e) (w 0x14e45e0882280bf 0x18e133848f0912 0x17c0e3887f00c9 0x12442b981a500bf)))) (q (q (q (w 0x7c03182670b1a 0xb5410b80311666 0x2532047c24905b2 0x10844c181ff0556) (w 0x36c2fd821708ce 0xc426787710f06 0x31613389d5002e 0x194c030841f16dd)) (q (w 0x71c0e685f5150a 0x273448f86430346 0x7c0318267011e 0x31408d80311666) (w 0x65c0cf81770ae6 0xbe42c68491007e 0x27540188b33003e 0xc3c3f140618032))) (q (q (w 0xfc0bb80611656 0x5c0188b33003e 0xaac46c40618032 0x183430882671306) (w 0x181c3f685fb0dae 0x23e0bb864f0f12 0xef43de841f08bd 0x208c08d873d0bf6)) (q (w 0x18439a872d1656 0x133c00b89d5011e 0x67c0bb857308c2 0x124401f803d032e) (w 0xc4599801f0b1a 0x2532030c3f10032 0x27343df82ab05b2 0x46c133811d0dae))))) (q (q (q (q (w 0xc44bd8148811f 0x81400884f2818b 0xb7418888a303de 0x9041da886f07ce) (w 0x9740a8854b0492 0x23c00f8481018a 0x1dc00b86530236 0x175c484806507e2)) (q (w 0x17ec2fe88e91306 0x109c41c80d902de 0x133c248806109d6 0x67c0bb85730062) (w 0xfc00c803d032e 0x11f4133807680c3 0x175435886c5097a 0x27b415382a504ee))) (q (q (w 0x1ecc12282410bae 0x5bc2de84650bfa 0xebc06c84ef039e 0xc426784eb084e) (w 0x1de4ce87c280cb 0xe84047ca9b14e9 0xc417c89c1090a 0x67c01e803f00ca)) (q (w 0x1842b9801902ee 0x22bc3468aaa818b 0x202a06dc017077a 0x22bc06d8673103a) (w 0x1dc0cb8bc307e2 0x19417c89c1003e 0x5dc01e803f00c2 0x640cf80c50ae6)))) (q (q (q (w 0xbe44e08485015e 0x15cc018806100ca 0x6401e819f02ee 0x8fc4ef4019807e) (w 0x228411d8af114c2 0x1a3434489170cde 0x5fc232403d839e 0x964404803f81b2)) (q (w 0x824030c31b047e 0x19600c831b0192 0x6c1dd8311155d 0x44017849903aa) (w 0x99c279801f08fa 0x14b42548817040a 0x21542ea86b108e6 0xa9c15282b3100a))) (q (q (w 0x17f40d285d713da 0x5bc12282410bde 0x202401f80d900c2 0x3240328177033e) (w 0x6401884cf0636 0xacc4d8401184ea 0x1fbc06c8613007e 0x67c0cb80a90fb6)) (q (w 0x6e018830502ee 0x4c441381790c25 0x16c4365844701b2 0xaa41478b051416) (w 0xbe17380310036 0xc401787d71051 0x17043b4402f85ce 0xbc3b687d700c3)))))))) (q (q (q (q (q (q (q (w 0xbe17380190062 0x1da4032c4431369 0xc400c876d0b82 0x196032803080ef) (w 0x110c00840c58022 0xbc062825b1436 0x251c40b40118022 0x31657b801e805f)) (q (w 0x324159817f005d 0xbe00c82291012 0x120452b40db803e 0x73c1dd80db01bb) (w 0x13dc01881c10032 0x13dc01840db8062 0x19406d801081f7 0x1e3414e811881b7))) (q (q (w 0x21d40bb81970b3a 0xc142928474822f 0x1e3415482e5088a 0x640bf811d116a) (w 0x6443a80c904ce 0x7c40b8267022e 0x7040e783bb01ba 0x6401882291012)) (q (w 0x174405682cc8233 0x7fc102858f036a 0x260c11c853d0a72 0x19cc33589170bba) (w 0x2b4319837a815b 0x7c40b826708ee 0x68c0e2827516be 0x201443a81cd038e)))) (q (q (q (w 0x73c1dd80dd10aa 0xe2c294823f0382 0x46429383a70266 0xc407d801100ca) (w 0x2532032c0db0032 0xb440ff80631222 0x11ac2fd88e91306 0xa7c41387db02f2)) (q (w 0x120406c801f04ce 0x73c39888291706 0x105c0838077038e 0x7140d180650636) (w 0x6426782750022 0x13f464d40118062 0x41c01880110cc2 0x2e5462940658032))) (q (q (w 0xbac05440778062 0xc4032807704a2 0x45c11e40658022 0x7c0fe8267005e) (w 0xde419c840309c2 0x2a8c2ff89030cde 0x2564064830502ee 0x4cc1c582c1102e)) (q (w 0x13e4128852b074e 0xc6c01880110cea 0x2a8a017c01900ca 0x258c52683391252) (w 0x944295838b0192 0xba418d803109f2 0x14ac1d38133005e 0x19d412884f90452))))) (q (q (q (q (w 0xc400880650636 0x276c27040118032 0x17bc2ff81fd0cde 0xe2c0e7817f02de) (w 0x14ac09983bb1012 0xc45ce85330452 0x364008831b04ae 0xc6c27b80190192)) (q (w 0x1c8a017c0310032 0x7ac00d4065955e 0x64008802f038a 0x1adc044846e8037) (w 0x19404283110646 0x440178c2908c2 0x1ef2032c0310032 0x4c41de8865083e))) (q (q (w 0x1de00f8b0f0d96 0x1dc24084fb14ad 0x17ec00d8065002e 0x6fc06c817f02de) (w 0xbc6148829037a 0x6e01880190022 0x1fba030c0610ed9 0x30a4030801b066e)) (q (w 0x640188011005e 0x7fc16a805e8037 0x24b403181470346 0x293406c803f014e) (w 0x163414f8131104e 0x1fbc11f80610922 0x1b2c414801f04ce 0x7a40f98ab1161e)))) (q (q (q (w 0x6400d8255037e 0xc4008802f1852 0x120453189248037 0x2734166801f04ba) (w 0x116c2fd81fd11d2 0xbe409380d902de 0x18441487ef030a 0x6c176882705a6)) (q (w 0x440178c290032 0x6e01783370062 0x119423e85150931 0x133c0ff85cf0c12) (w 0x8f413381cf0062 0xa9c43688550f76 0x27b448182ab0566 0x17f42ff86130bae))) (q (q (w 0x73c41181790236 0x209a01fc0d91052 0x440ed803f05be 0x6c00c8731005e) (w 0x44017882b00c2 0x2a52008c0310032 0x28943398127115a 0x1534578882905da)) (q (w 0x13ec65d80170b66 0x1fbc0ce844307e6 0x26ac53f86b70112 0x118401880110636) (w 0x13ec58540198e62 0x110c23a86e106b6 0x440ce831b0032 0x186400840198062)))))) (q (q (q (q (q (w 0x6745a1401b8032 0x2af45e08174805f 0x4201fc0e90262 0x5a02fc019005e) (w 0x7c01f806187e6 0x205c52b80dd08ee 0x440ce804d1006 0x6e00d80310032)) (q (w 0x17c00d82510e4d 0x6401884f70032 0x44399802e8037 0x441fb801b0032) (w 0x10ac5e9840c8023 0x134c493839107ba 0x107c1b1836b07aa 0x2c5c24282d305da))) (q (q (w 0x130c0fc85af0b5a 0xfd400b858303e6 0x5ac01884fb01fa 0x11541ea40198022) (w 0x2f2400f805504ce 0x9e452b84770032 0x5c07480fd057e 0x5ac01884fb07ea)) (q (w 0x10d418240198022 0x1e4a00dc2eb0b66 0x13ec00d801905ce 0xafc018801102d6) (w 0xc5c01e83e48033 0x99c0b380fe8037 0x2d9400f8b2903fa 0x441828259167e)))) (q (q (q (w 0xa2c1b3803109ee 0x70452b8b0d052a 0x12fc008842907fa 0xbe01884f70d2a) (w 0x2bcc017804516c9 0x12fc34a887d06b6 0x66c2db801b0162 0x6421480e909ee)) (q (w 0xc400883f5002e 0xc5c0584019857e 0x66c51e816d0b6e 0xff411780e90236) (w 0x5dc01880110852 0x5c00c818f05fe 0xdfc1ea401b87ea 0x270420f843d003e))) (q (q (w 0x3f409d80e916de 0xfd400b801b02d6 0x63c17c80310022 0xa454340198032) (w 0x15c31a81fd1142 0x6e0e78031054e 0x1244242835d044d 0xbac01884fd0b66)) (q (w 0xa6008816b04f2 0x4ec6228bb902dd 0x14e437888ad1046 0xa40a58b5f08ee) (w 0x160c2b1801f04ce 0x9e44ee854d0b0e 0x36407e816b0062 0xa600880190522))))) (q (q (q (q (w 0xb9c2b484fb0b5d 0x8441ab8090805f 0x13ec26e84e1090a 0xfec261835d087a) (w 0xf61b181bd0b16 0x22b441184490275 0x99c23b85390de2 0x158c2d3801f14ae)) (q (w 0xa4407e803d0a9a 0xa415e81bd0032 0xc4008816b005e 0x1bc44568938807b) (w 0x11dc17685390276 0x5ac0188a570b66 0x4407e826701b2 0x15342b1801f09f6))) (q (q (w 0xa40de80190522 0xc4008816b005e 0x5ac01e890f007a 0x3ec014c0110062) (w 0x5dc0d984b2805f 0xf41298c80807b 0x8bc0b784b30302 0x126435e88ad1046)) (q (w 0xff42548589098a 0x11dc00c829101b2 0x28a424080b1039e 0x4401484290062) (w 0x1165e7858a807f 0x7c52b82670035 0x12fc01f80b1090a 0xc401780450952)))) (q (q (q (w 0xa421480d907fa 0x6e00880190522 0xd6c01e818d09c1 0x14a4293823f05ee) (w 0x4414880d90062 0x6c2c3858309ee 0x6601880190052 0xc0200dc0910d15)) (q (w 0x13845e981fd17a2 0x23b40e8835d0e3a 0xad412c85b3047e 0x13d405482510dbe) (w 0xc449a8c29046e 0xa600880191676 0x13d4054825114ad 0x4400c8b3b126a))) (q (q (w 0x24d40188caf0062 0xbe00880191676 0x245c1ad894f09c1 0x28e425484990d7a) (w 0x2cec27a8baf0432 0x25540e789350062 0xbc23b80110032 0xad437f403f8052)) (q (w 0xbc242803f0152 0x24d459d84f50052 0x4c01880110032 0x661cb88a68023) (w 0x1762014c01106e5 0x68c4bb402f8022 0x103a018c1a5034e 0x38201fc12f067a))))))) (q (q (q (q (q (q (w 0x249400f40458256 0x15e2408a0480ab 0x36400b83f50eb5 0xf2c00f405f81d2) (w 0x196136801e80c7 0x7a03bc565003d 0x151400f40898ace 0x2a62a1801e814f)) (q (w 0x7a056c547003d 0x120400f40b18a92 0x36e298856c8193 0x15e2070c531090d) (w 0x442bd40fb8022 0x3fe1e8801e81fb 0x147a083c3cf003d 0x4428d41178022))) (q (q (w 0x47600885a28233 0x167a08fc0110a39 0x4422741278022 0x4ee29882728267) (w 0x11620a3c0110a41 0x14c435641498022 0x5364f4801e8297 0x1e420a8c5310909)) (q (w 0x1c7c00f415b8022 0x5b6008846c82d7 0x7a0c2c0110df5 0x222c00f418d965e) (w 0x62600881888337 0x28da0cfc0110be1 0x442dc41a78022 0x74600885f68367)))) (q (q (q (w 0x1a4a0ebc0110c8d 0x4434c41e98022 0x82600886a883e7 0x7a10bcb0b003d) (w 0x1a9400f42198abe 0x8a6360801e844f 0x7a117c8b3003d 0x4436142379452)) (q (w 0x96e00886d484a7 0x7a131c01114d5 0x1c8400f426d96b6 0x896008822484e7) (w 0x2e7a13cc5310d35 0x443cd428b8a62 0xa56373801e8523 0x7a14cc0110e35))) (q (q (w 0x4424a429f97ba 0xb062a9801e8557 0x2412161c0110d69 0x4430f42cf8022) (w 0xb7e008889285a3 0x237a170c0110605 0x14c447342f98022 0xbfe515801e85fb)) (q (w 0x15ba180c0111149 0x444a243038022 0xc6e29888ec861f 0x27c219bc5310ddd) (w 0x14c4193433d8a62 0xd5e658801e864f 0x1c52048c091003d 0x325400f43738022))))) (q (q (q (q (w 0x39e00880e686eb 0xdde00f80111119 0x52090c5310241 0x2ffc00f40158a62) (w 0xe5e008894a86ff 0x3ca1cdc01113c5 0x2ac400f40f38022 0xe9e008885c8743)) (q (w 0x11a1d6c99f003d 0x441e140478022 0xeee00887ac875f 0xcca1dec5310ad5) (w 0x4444d43338022 0x14c41eb43c3803e 0xf2e008895c8793 0x1572045c08b003d))) (q (q (w 0x4443943cf8022 0x2ce00880b287a3 0x287a0c3c011030d 0x4453343d58022) (w 0xf76520801e87af 0x241a1f2c77d003d 0x14c441043fb8022 0x100e546801e87fb)) (q (w 0x2242202c0110815 0x4410f440b8022 0x460088314843f 0x7a15ac2b5003d) (w 0x37400f40e381c6 0x6e00d801e81bb 0x1fa200fc057003d 0x58a02bc7eb04b6)))) (q (q (q (w 0x2de20a0c0b50282 0x2d243f4425b8956 0x2b040ad43158fd6 0x1dac3ef440d8fca) (w 0x5b2207c7ed0fca 0x5f43c3441784ce 0x109613383ce8843 0x109e056854d033d)) (q (w 0x1c34214c90903a1 0x10d61ac81d68867 0xc1221ec0c10159 0x97405644478222) (w 0x113e22286868897 0x6460c8844511f1 0x72222ac4230449 0xaec00541c985d6))) (q (q (w 0x60c0074457856e 0x3b4478400f91e2 0x116e57681d488b3 0x117e3bf817d105d) (w 0x173c0e382470475 0x8141dd8465947e 0x3cc48b82d905aa 0x46c3e681b305f2)) (q (w 0x20fc3fd88450fca 0xb8a16ac17d0f4a 0xb66163827d13b2 0xb8e23d8be90a71) (w 0xb6416582ab03fe 0x7342e886af0c96 0xa9c0968129039e 0x245c13383bb02da)))))) (q (q (q (q (q (w 0x1bb40d985dd0c72 0x26dc29c42d983a2 0x1abc13e8281135a 0x7fc10285d108ca) (w 0x5a41e782f901e6 0x1bb416c80e501be 0x6cc0e889170c72 0x1e24009827d84ce)) (q (w 0x1dc43c187790eee 0xa7a140c58d05aa 0x112a117c22f06ae 0x19bc0f942d58a9a) (w 0x6760ce804c85b3 0x7421abc38b04a5 0xd408943cf8dda 0x112e48d81d6806b))) (q (q (w 0x924168446793ce 0xf8e21483e288d7 0x11b603c83a50705 0xf8a237c89d03d1) (w 0xf8e00b83b501ae 0x1cf2239c6831339 0x3240f744798306 0x12160c7815e8903)) (q (w 0xf864b08a1707c1 0x1d0c42081830291 0xbe254802e890f 0x1cbc3a280110e99) (w 0x122e39a87370e82 0xf4a1f1c3eb07c5 0x92452f43eb8822 0x1cfc42087e5108a)))) (q (q (q (w 0x6cc11289171086 0x10461ce863a844b 0x2182246c3ed1155 0x20cc3f4874308a6) (w 0x303c3f244539082 0x73c1538267092b 0x7a4300848702de 0xf94243c1d10bae)) (q (w 0x574242810111ea 0xd2c009844f031e 0x13c24643e580da 0xfd41a5846d07ca) (w 0x35c1f183ed020a 0xd2e00180ef01ea 0x20ba1f1c1150775 0x245c11c813308e6))) (q (q (w 0x6cc0fe860111b6 0x4c03f805b03d2 0xd7420f83f30856 0x1b40c78953090a) (w 0x16c12a839080b7 0x40417282e90016 0x42403683e302ba 0x63c07a80d7020a)) (q (w 0x16e1a5800301de 0x245c1bd8bb30475 0x4160f481b30ce2 0x42631d82350cd1) (w 0x2a9a1f2c0d70775 0xdcc22943ed84ae 0xdbc270838b03fa 0x1ccc27b83510972))))) (q (q (q (q (w 0x121c136436f80da 0x7e44cb836f0906 0xbb41fa83ed0982 0xaec12b826f060a) (w 0x275c009818f037e 0x52c09c809083f3 0x1b40f7815d02ce 0x148c01383f50996)) (q (w 0x59a013c0d10006 0x9c068887d00da 0x63c19682510016 0x4541f24027969e) (w 0x40c22b806b02ba 0x16c0fc8b4f004e 0x3d4077818f0696 0x6ca013c0d70006))) (q (q (w 0x1ae152805b8c72 0x3be0c98259132d 0x3f2081c11b05f1 0xfa419840fd853a) (w 0x2bcc05e8a488297 0x3a432940bd8246 0x81c02341238fee 0x1f7418683090026)) (q (w 0x10fc09b816083f3 0xcb606484da853b 0xd2e185830d1371 0xcb60fc832d0ffd) (w 0x1fd41b7c2d906f9 0xcb61848307065a 0x29ba1f2c1c918a5 0xd2a185c30b0612)))) (q (q (q (w 0xcb6196834b879e 0xc26184830706dd 0x7ca196c32d0fb9 0x1f140e7849d1142) (w 0xcb43fe830d060e 0xc34183899a865b 0xc361a587dc860f 0x1eda1a5c0c91541)) (q (w 0xd4c4dd43cf8192 0xc2c40387f900c6 0x1aec45087191106 0x48c1e787fd060e) (w 0x7e418684290ffe 0x1f143ee83090fea 0x2842091c32d1002 0xd8c47a41f99722))) (q (q (w 0x3240028294860f 0x2440ac82268613 0x9418483d30dc6 0x8da002c0050192) (w 0x32400281598b06 0x2c82002c4810336 0x294c2d9423787d2 0x32427d8957018a)) (q (w 0xfc42c18272818b 0x32411b80a9031a 0xd24002c0c5000a 0x6fc5af40c5842e) (w 0x23a11bc26f0192 0x31400280c906ca 0x23e0978170800b 0x1b62062c3b10a55))))))))) (q (q (q (q (q (q (q (q (w 0x51c10e84f117f6 0x5a0a3c39314ba 0x9ce1888323030a 0x1d32184c0c904d9) (w 0x6040bf884b15a2 0x324057430b98fa 0x13dc14d80dc815f 0x32411384f712ae)) (q (w 0x324194819b02b2 0x295c2818b1a82b3 0x13ec10b83490036 0x63200dc0c9015e) (w 0xd0411b419b820e 0x6fc5f3422784de 0x66c064822704da 0x16410b84f702b2))) (q (q (w 0x289c0ac819b035a 0xfa414a40598192 0x3240ac800903de 0x7540de88dc8337) (w 0x100c0f683a100ca 0x1640cd81ad020e 0x6c0648a2702b2 0xa40208a3e8037)) (q (w 0x22417f40598246 0x15340534065831a 0x23c51f820c8113 0x94c0ad8601071a) (w 0x2b8a0cdc12303d2 0xde41be85cd071a 0x7a40a4867101ca 0x48c56341ad8246)))) (q (q (q (w 0x2114043874683ab 0x1e2460f817d02f6 0x89e1cd88bc810f 0x25f211bc2d30595) (w 0x48c000429b8246 0xbfe09185d08003 0x195a186c1230ba5 0x48c32d432d8246)) (q (w 0xe3609185c88683 0x185a1cdc1230b99 0x48c0d743cf8246 0xf4e09185da835f) (w 0xb0a1f4c12317e9 0x48c51f42c38246 0x100e09184f287db 0x311a214c1231601))) (q (q (w 0x48c21744538246 0x4d60918134885f 0x61a22bc1230a09 0x48c1eb41878246) (w 0x46091801087af 0x832138c12304e1 0x48c10f420d8246 0x11960918464843f)) (q (w 0x5b2091c12304f9 0x9a13ec19f05aa 0xf2452840278012 0x11b6163823885ab) (w 0x2602239c07913e5 0x122c3a3448186aa 0xcc41b18382890f 0x1e0418187e48663))))) (q (q (q (q (w 0x2f4a181c5811096 0xe0e240807909ca 0x10dc2fc448b889e 0xe0c245848d949a) (w 0x106a1c1c48100f2 0x121a245c355086e 0x89423983030822 0x122c1c1848100f2)) (q (w 0x62438781b3122e 0x53400981510092 0x8fc393422586aa 0x8940d98917072e) (w 0x54402488ff09ca 0x4c20d841f060e 0xf1a024c355029a 0x1e603c84730212))) (q (q (w 0x5c0f48a8502e5 0xed402489f50622 0x1261aa841d0836 0x124084c1150051) (w 0x4e44d38bd2829b 0x12320b9c049009e 0xe1409c81730752 0x5341aa8049009e)) (q (w 0x53603184188093 0x23bc1f981371639 0xc2c3b7804f1612 0x896070802482e7) (w 0x5ce0318173053d 0xdd447780330415 0x60c21f81370e9a 0xa7c1f9884b163a)))) (q (q (q (w 0xc2c3b7817702e6 0x1f043b989ce82e7 0x1c404d8255049e 0x2c740c1874d0066) (w 0xfcc105c1771096 0xc0e185876f11de 0x59c24289f70879 0xd8c5064355819e)) (q (w 0x1d3403883550122 0xfd44258b1d0306 0x5dc181810707e6 0xc0e0b9830b0ede) (w 0x138435e81fd1391 0x5ac23b8483093a 0x29444308013039e 0xd54048835d06d2))) (q (q (w 0x2c740c1874d00e2 0xc441f983f51096 0x1dbc0bb810707de 0xb641cf416b8616) (w 0x1c2436e814685b3 0x5644308b850312 0x206c43782d9099e 0x60c3a6807b01de)) (q (w 0xfd44258b1d10ea 0x5ac477801d07e6 0xc2c3b781730606 0x1fca0a3c7bf10ae) (w 0x1efc42b81598246 0xec4305416b82fa 0x5cc0b5886e82e7 0x5ae42581830e9a)))))) (q (q (q (q (q (w 0xc0e18583f30edd 0x2a0c05a416b82d6 0x82c04d88ef006e 0x1c40c0876f02ee) (w 0x2c7442581830e9a 0x51c0b580128417 0x27c1b1820a82d7 0x60c3a6807102ee)) (q (w 0x21ba04fcb1d1096 0x89407788610c2a 0x27c0098083003a 0x21a40c1874d163a) (w 0x212c0b581d113da 0x760a388750606 0xde408b84d10471 0x96443780130726))) (q (q (w 0x1b74337801d047e 0x6cc0c481f3122e 0x1d3440d816b10d2 0x76181884b0306) (w 0x96443781590025 0x111a0acc7bf10ae 0x1ec01b88ef1506 0xe940ac809f0146)) (q (w 0x1c40be814702ee 0x1d340c0876f163a 0x27e181884b0306 0x1dbc04f83f50039) (w 0x76181884b0302 0x27e0f48601118d 0xb320a3c33f0d41 0x21b20acc2cb0082)))) (q (q (q (w 0xe342e7416b8caa 0x8960c187468417 0xbc603782f102cd 0xdba181c3930809) (w 0x3ac22c433f862e 0x82e102820a86ab 0xe9443c803b0145 0x26b407c82a68077)) (q (w 0x24207cc63904ce 0x1192069c0d3087e 0x3cc48b82d7040a 0x48c1dd81b305f2) (w 0x5444ab852a86df 0xdbc3b4872509f2 0x1d5c09884250ece 0x1d8c109824f0026))) (q (q (w 0xe0e0a1875f0ea2 0x2eac15c82e50079 0xb6c17c4393802a 0xc1216dc12306de) (w 0xb6a1b7c255057a 0x1da400987570262 0x1d443b183830726 0xe0e0a184b30ebe)) (q (w 0x132400f80110ecd 0xb0401e876f0ed2 0xae417283ad0eae 0xe0c3a88763037e) (w 0x11840c0827b184a 0x10d43b7403d8026 0xdbc16982ed0eae 0x1d7c0bb803d1756))))) (q (q (q (q (w 0x9ec61283830966 0x28a01ec4610302 0x34c1d2879f03ea 0xba4037824f188a) (w 0x5dc1c1803d0382 0x309423084b304f6 0x25ac622403d8302 0x118401e83fe8383)) (q (w 0x39e1da80e6807b 0x7d614782850159 0x1d8213dc47717f9 0x123c2e740818102) (w 0x7fc1028539071a 0x100a142c1a504ce 0xb3417081ff040a 0xa92147c1b30bba))) (q (q (w 0x53c09e42c1938a 0xed40838063105e 0x105c0f481f50e32 0xb020a7c28d0fca) (w 0x53c18241f58192 0x7041598a0105ca 0x53e04080d91092 0x7061828c451901)) (q (w 0x1bc20b803b01a5 0xaa415c82f51402 0x5dc3f2814f0382 0xee01e808101b2) (w 0x8e410e82c504e1 0x203426a8175028e 0x73425189b308ee 0x17744e382a5138a)))) (q (q (q (w 0x7cc30089170c72 0x81c1e881e90366 0x20406c883f0fca 0x7ac15e80131086) (w 0x34e0ed82a903ee 0x21141368c670905 0x1e941e8801104ba 0x212c42181bf107e)) (q (w 0x2d340088844828f 0x212c421883f0f4a 0xf441338146829f 0xc143f282ed029e) (w 0x4c01e817701a6 0x7d413640d38076 0xacc12e82670c72 0x36442483d10366))) (q (q (w 0x49c28782d0828f 0x2a9c2c588450a9a 0x49a0a7c84b0952 0x295c05384e70a9a) (w 0x27140a7849883eb 0x7d423b80c91082 0x6240e8870f13da 0x6f412e82671096)) (q (w 0x271455281b2829f 0xa34145801a851b 0x3640098147029e 0xb4c0df803d0102) (w 0x1f940bb830505da 0x51e069803b007a 0xe84035c9c500d5 0x7dc0f587e5082e))))))) (q (q (q (q (q (q (w 0xec06981470552 0x4c01e808101b2 0x1ac009403b95a2 0x34e008884a80d7) (w 0x34a0a3c84301c6 0x20fc3d28843137e 0x7fc2e740d3908a 0x99c16d82c30852)) (q (w 0x7c264414f8246 0x73407c41eb875a 0x34c0f5814f0366 0x20415982af1092) (w 0x4c422883f0f4a 0x34e01e87e504ea 0x211441f87a5028d 0x105c035801b0fca))) (q (q (w 0x36417287e501a6 0x9541278ad11402 0x2040a1803b04b2 0x48a01dc013007a) (w 0x1ae3c187710a1a 0x1e1400280c9045d 0x6cc31c82a5039e 0x5e406c877700d6)) (q (w 0xec423803d0102 0x443bb406b8026 0x1e0c3b884430616 0x211c0bc87870026) (w 0xec035803d0102 0x286c1f8878d0566 0x20401d884702f2 0x1ea453d406b807a)))) (q (q (q (w 0x286c0358c1f04b2 0xee0bb803b108e 0xec25984451499 0x34e1cd865c80d7) (w 0x12d40e683210086 0x2ac1bd83790e12 0x1ce43a382a3054a 0x5fc06c83bb0e5e)) (q (w 0x7a433882b30602 0x322c1ef81b30c72 0x11d45a183f10716 0x2934259844f00d6) (w 0xf404080130076 0x14343c4403b82ee 0xfcc01d403d8f1e 0x3b401381b680d7))) (q (q (w 0x49c1bd8a9281f3 0x7a42a7870f0ce2 0x25b420482d90312 0xcdc1f781b70622) (w 0xd941ad83890792 0x26c051838b074a 0x51e01b8071132e 0x2124317816b1031)) (q (w 0x1a7a0a3c3f5028e 0x20ec3f8813306b2 0x5ae424862f10ea 0x4cc3f2845d105d) (w 0x7ae1f683ba836f 0x20bc302803f0262 0x1e940c587e5101a 0x4a01fc1e90e32))))) (q (q (q (q (w 0x4c41dd80e5051e 0x230419988f28317 0xefc2748895042a 0x1c04419821715b6) (w 0x62c41e8837085a 0x1bf4167870f0dba 0x27ec1bd8c590312 0x19c438c81b7007e)) (q (w 0x5ac0c481e90d3a 0x29c0568477076a 0xec41c481470ae2 0xe2c1d2836506b6) (w 0x3540ab809307ea 0x9bc07c811302a6 0xaec16982ed1342 0x76c12a86a3006e))) (q (q (w 0x50c04280f7037e 0xfe0bb803b00d6 0x2d408588f702c9 0x2a7c11982f112be) (w 0x235418282b70b66 0x107c3f184230fe6 0x42c038809a810b 0x32049c305027a)) (q (w 0x4f2053c0cf05e2 0xc1415b80a7021e 0x1bc3e040a785da 0x3de1828163056e) (w 0x3e617282e90f81 0x23dc02780eb0039 0x1bc05a8092828f 0x3dc15b87c1028e)))) (q (q (q (w 0xfc05380f9060a 0x24a07bc1770076 0x58c0a080b5009e 0xadc611809380de) (w 0x24a0a3cc4f060a 0x70415b8a0105d2 0x1ac07b81470846 0x107c01f81770076)) (q (w 0x1bc08781668127 0x28c1d2808281ef 0x1dcc03881670216 0x20e09c830501ee) (w 0x109433d8c0b0d4d 0x19340d0801305b6 0x1dcc54f87d3045e 0xec15b8143172a))) (q (q (w 0x51e09c8137022a 0x20c0a386ab0371 0x107c01f81370272 0xec0bb83050126) (w 0x20c0878c648107 0x107c0bb803b060a 0x99c13c83ca8107 0xbe20a3c3b507ea)) (q (w 0x8bc0a38419022a 0xb941748b95153e 0x24c04182d305da 0x20e01f803b083e) (w 0x8bc1fa87c91715 0xb9417480f9172a 0xfc01d82d305da 0x36c2d840938106)))))) (q (q (q (q (q (w 0x8bc23487c10882 0xaa401f8b951716 0x24c18282b7057e 0x3da0a3c03b02ee) (w 0xc1401d8147087e 0x502049c1770126 0x24006806f013a 0x4441b18a70813b)) (q (w 0xadc04e810f027a 0x5dc01d809d860a 0x1be207bc093007e 0x177438789cd0112) (w 0x2e5422e86970d1e 0x2c2044ca9f0262 0xfd42b88b8b0f92 0x2e545008089076a))) (q (q (w 0x2a0c6278ab701f2 0xb4c17682e505d2 0xec041809301ee 0x29e2041c03f00d6) (w 0x2834048409381da 0x11240608297077a 0xfd414e80b502ba 0x268404a80970132)) (q (w 0x2954048409781a2 0xef414b409986c6 0x4e422480990276 0x19c0ae816707ea) (w 0x34404980970376 0x289c3534067856e 0x50c11781230022 0x19345ca8221153e)))) (q (q (q (w 0x1c006800b0342 0x4c407381ec8127 0x1ee45ca87c10846 0x261c55d8bb0812f) (w 0xb6c04b82d10cb2 0x6840498c230262 0x1c0068a010c9a 0x2a7c6198b950016)) (q (w 0xec035814300ce 0x93c11f803f02ee 0x7b2033c0830026 0x108c16d8089076a) (w 0x19340d08c230262 0x2e540038a010126 0x2adc07c8a9f1866 0xbb41728b4f1506))) (q (q (w 0x93c009806705a6 0x50c035803f0106 0x19fc0be8a00807f 0x99c08380ac80cf) (w 0xb742b8829904ba 0x1ca041c11b0b1a 0x212c039c11116e2 0x93c18282bf0106)) (q (w 0x5f43f2803b02ee 0xc14039803a8107 0x2b2044c177049e 0xddc4178063117e) (w 0x2c7416e829904ce 0x46c04188c90112 0xc1415f817d0fca 0xfc3518067049e))))) (q (q (q (q (w 0x20e01d817700d6 0x22646482a9084d 0x30fc2ad80e50415 0x9740cf827d0586) (w 0x2240528571015a 0xafc154821308d2 0xec0bb824f060a 0x2260d986390b1a)) (q (w 0x24e30782670795 0x25e03183e108bd 0x1c6404483b50126 0x1e0c3b8858d03d2) (w 0x93c18282bf0f1a 0x19c0bb87770026 0xfc035803b0d46 0x1cc3c740898106))) (q (q (w 0x5dc12783050112 0x1ac01d86a300ce 0xbca039c083007e 0x1ac01f80730502) (w 0x22621088428107 0x20c049c6b905e5 0x1ac01f806704aa 0x87c009408380e6)) (q (w 0x1dc43c182670133 0x1f92052c17d167a 0x294058c7810206 0x276c4b140a58112) (w 0x5f43bd81e90ce2 0x294295838b0162 0x8c412782d312de 0xbac01f806b163a)))) (q (q (q (w 0xf2073c0730106 0xfc01d817d07ea 0x39c039808305d6 0xb4c01f806b0162) (w 0x764050408380e6 0x372050c4c703f6 0xf5404440b189f6 0xdc1fa80a10162)) (q (w 0x46c169806705e6 0x20c00987810fca 0xbd40bb803b007e 0x376039806b05ee) (w 0x107c4b0833906e9 0x2242c087d913a2 0x39e58e88450f02 0x258c1bb834d105d))) (q (q (w 0x3741758b1d01ce 0x1e043f2811b0026 0x1cc169806b007e 0xfd43c640dd8106) (w 0x8bc23b84990956 0x73c450835908be 0x1e14009888303ae 0x5f43c4803b00aa)) (q (w 0x107c0f3896080ab 0x6cc23389a50bba 0x8c458e80550112 0xb4c03582eb0446) (w 0x1560be8789167a 0xf5408a829f142d 0x4c05080b10112 0x95401b82bb07ea)))))))) (q (q (q (q (q (w 0x2cf402a806705e6 0xfc01d817701ba 0x20c03982d300d6 0x1cc11880c480ab) (w 0x964049805504b2 0x15601f807300aa 0x14ac273844b0239 0x2b403189610762)) (q (w 0x14ac27b80a480cf 0xa1c58e80670762 0x1ac01f82d30526 0xadc12c830505ce) (w 0x19e02a81770076 0x75c031835908bd 0x5f459e803d015a 0x18c4174073963a))) (q (q (w 0x75c17c83c3015a 0x1cc3c087e50236 0x1ce0358b1d05a6 0x1ca041c17d0f11) (w 0xb9c149828707ea 0xfc0bb830500e7 0x19c01d8055056e 0x20e04188448127)) (q (w 0x19c01d807300a9 0xed404b4073807e 0x28613d8784812f 0x108404b80650152) (w 0x744008871913da 0xfd401e878d03d2 0x2cf400980670106 0x1540be87830ee2)))) (q (q (q (w 0xfc0358b1d0076 0x19405081ec814b 0x1c644f68421012e 0x1e340f481d10022) (w 0x1dc459e8083007a 0xfd458e817d0f06 0x1ac03380a50512 0xec02a803f0026)) (q (w 0x22c1b482b4807b 0x1cc01e80658502 0x1ac01f806700aa 0x1961738064807b) (w 0xb740d983d71231 0x1f9408d8065163a 0x15401e883f0f02 0x1ac01f8067047e))) (q (q (w 0x7aa01ec0930026 0x71c0e685cf0852 0x8e411d820503fe 0x1f9401fc1b3122e) (w 0x8fc13a87a5107e 0xadc17283050026 0x1ac01e8bd302ee 0xfc39a40558076)) (q (w 0x9d40c187410e5e 0xc1411f801300aa 0x1ac01e8bd305ca 0x1560bb803b056e) (w 0x3b43b98035000d 0x3ac013800e806b 0x1ac01e8bd30076 0x44c0f88304804f))))) (q (q (q (q (w 0x1d400640658576 0x270c013800f00ca 0x5dc0b081670096 0x1ac01e8bd30076) (w 0x924422400d80aa 0x6242f3808d0306 0x13841c284870856 0xd841b3836d0a5e)) (q (w 0xbe424a404b80ba 0x45406180c1015a 0xfd42b8804b02be 0x2a0c108807d03e2) (w 0xbb416980130012 0xba401a8a6d005a 0x1ac01e8bd3001a 0xb60bb803b00aa))) (q (q (w 0x1f9414780e50775 0x1cf417c83588097 0x12c0c187350e9a 0x6240eb86fd059e) (w 0xee4036815f022a 0x3c5a781db07ea 0xbb41698013005a 0x2f4c00682e9006a)) (q (w 0xec02a806b007a 0xbd4089402d82ee 0xba401a8027005a 0x2f4c01d8177001a) (w 0x3602a806b007a 0x2f4c09c8137001d 0x12141b08a34805b 0x5dc1748035005a)))) (q (w 0x1ac01e8bd30076 0xd202ec00d00aa 0x5840b3802d00ea 0xec0bb800d00ba) (w 0x154035803d17a6 0x1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1787947744971800582),(2,1058472921126355058),(3,98967590600839),(5,98967590600843),(6,120960708673569),(7,8264798949741574537249),(8,37783101309057959738073122),(9,46),(10,136905372278899),(11,1753174),(12,4169428079254035619857),(13,129208120172658),(14,9298127369542132793377),(15,1121525515335147634),(18,127008760782983),(19,118207634522145),(20,262170),(23,128100688592944),(24,3154403350),(26,64986404406859960685854855),(29,14429650977),(30,14429593633),(31,3689614555710449115170),(34,157236270391315),(35,58830449360938),(36,14698537099),(37,67703535679612528424714266),(38,132506252435616),(40,132506251952273),(42,14429888545),(43,8634112117636982063142),(44,1751923896829083671),(45,311),(47,136903022723095),(48,15100747862),(49,120410953375858),(50,6936736968023016128660),(52,114363102011531),(53,15101255713),(59,136905640812658),(60,6125881982252308332617481857671215),(63,13825605775),(64,118207701319704),(65,1080987066341130273),(66,36225033005225416256262484250849943610),(67,1080984317562060833),(68,1053965468576858145),(69,139102986346610),(71,157236269940747),(72,995415378846400626),(76,4612167958567057768482),(78,539798683135958294081857331345),(79,794649),(83,5131994389234109364183554839486609),(86,134154512908402),(87,1139539913844940914),(89,6107389984),(90,8117414157133615882380),(91,139103321718941),(94,1121528814206009575),(95,3813551096499689358700330731315340),(100,129208120270962),(101,2973983),(102,131956025983003),(105,1472695771055865862),(106,121508719665298),(109,136355884990579),(112,15705333875),(113,16980025458),(119,132501688426632),(120,13577312604388663763017),(121,63225878364186),(125,206716307144808),(126,13872496542763148697623),(127,120410684416114),(128,7711459685072970612876),(130,8486430059414795190319),(131,118211661160562),(132,1269792),(139,1657386792527724592),(140,1657386792527921232),(142,1711436585126035516),(143,1657386792527921200),(144,9298276019114752237646),(145,2515303551217686788698920873893916),(146,157232310468630),(147,1711436585663037500),(153,193520556802128),(154,222846737750257574251306500102),(159,1044962120431689863),(164,262166),(165,126457998794886),(166,990912328974418034),(167,156548666157459208137429632056290038743046),(168,15436898419),(170,66498594717059124198318225),(172,1414163272303001611),(173,6510313504),(178,53199119357155448965939336),(182,3758506006),(183,19193397270),(184,19193397274),(185,16175161489),(186,19193348118),(194,712774),(195,123323420671525002857275424),(196,413),(198,9298276035065322029170),(200,123708950945945),(202,1013430326641533073),(205,30226724568587028102643735),(206,132506252435609),(207,8121122872),(211,113652309244507547402813512),(213,91819019944070),(214,2069045965934911787579189697331210),(215,309521584144435491191459741730),(216,124804368777350),(217,432),(218,14905419600110310195234),(225,194621209362531),(228,16980517037),(229,1040455223410360344),(232,420),(233,129207784677578),(234,247614305093061500953086279690),(235,416),(239,1612345298024603689),(240,777500097263769103972054827067),(244,428),(246,124258908258418),(247,127008761233542),(249,424),(250,940905462587521425004127207484),(252,986403777316839558),(260,2147696662),(262,14315123814493904920648),(263,14905446625006609326090),(268,1139547609620996210),(271,37782879916581337239511074),(274,1080943082923106337),(275,58827831902255),(276,990912325082046578),(278,129206173704365),(279,124259512541298),(283,1414234190802993194),(293,132506722107595),(297,6510215200),(301,108203325485551235583762470),(305,13577312602188029493265),(306,10552546536331604877344),(309,11289920815357093109778),(310,9298276030114096889970),(311,12081062034),(312,6368924221690545797376028109258758),(313,15503843527),(318,945822449852153878),(321,127243722429311588778786836),(322,61479127524810860338346756622883373062),(326,8486511133002838695958),(327,30225359365392793736527878),(328,68727262249052),(330,124258907996274),(333,264949393471234821048244518918),(335,120410952908914),(341,481918149437308975),(353,37782621477511772579905570),(359,25233924197),(360,6912606255),(362,69823509831548701609443443),(367,5301862422),(369,67133519155187911042231414372339908647),(375,76472675473257231524511897),(380,63225945612314),(382,9298276037806315667512),(383,1823976541990764550),(384,8121024568),(385,8080619722335448588320),(387,1040453024387555530),(388,76171477279255116050219122),(390,1841990940500246534),(391,50031738748950),(394,108207494967626950399967279),(397,1139547061341610099),(399,12027664488512367419398),(400,12027736550504451858438),(403,8670956116770867437683),(405,117269494126184688160931874),(406,222657816199240),(407,19194888224),(408,69521389052605890435334278),(414,8043748803866770071667),(415,56630687948874),(416,224307083640904),(417,139104060399773),(418,1486246157188947978),(421,1058472920723611762),(426,8265109703064537874528),(427,14026547232),(441,6912598058),(442,990912328974811250),(445,183623811194950),(446,183623744045126),(447,8043744285425212391538),(454,1751918947952836614),(455,11585037213481465954351),(456,7674638252319962136712),(459,1360215745761771567),(467,56630687948822),(471,8080367511959551344662),(476,1117015862554853409),(477,213014),(482,12470404365078758055954),(485,63779392602162),(486,8523382168583599734931),(487,1824007879146037254),(489,1842004685469474822),(494,1058472916428152946),(497,1269782),(498,139104396075234),(499,1540278906820018198),(500,14942425704640249831496),(501,995413179554685074),(502,213857293492234),(509,53332488609809),(510,1666451723256750181),(513,30225322435874200030887942),(517,3154460710),(518,1008926173767876640),(519,1080987069696131104),(522,22952960087),(528,1053928081825996833),(530,517972784979501082),(532,1751932692922064902),(533,1080987069696835665),(535,15052993577442286829597),(536,11585037196439035723823),(537,63228026216470),(550,12987052816778052313120),(551,15101190301),(552,8855419053355559501905),(553,3689614555160626159655),(554,563003285842821152),(555,32156760415885819592554071804247473655328563937286),(557,103365301502086),(564,68727597850680),(565,62129319567377),(566,11142108172536653406235),(567,47834259308566),(568,157234122457117),(572,981863890114265121),(573,194620672491619),(574,194621209395299),(575,157236001505306),(577,15705358563),(579,9298240005712707444752),(585,1117025214175772875),(587,896344759624742151614636867626),(598,1504264404458922058),(603,85765799551001),(604,1058466873409249419),(605,123709823770769),(606,891425031574052344718489354278),(625,1058470171944239258),(639,129207784521883),(666,16980541628),(669,111834973357749775526150194),(698,247616118444865889210602700806),(717,62870046267198069988769932),(722,15100739607),(743,14315123789751604543522),(747,3449143),(750,3547451),(751,8892389116448727556303),(757,1504264403250888721),(768,3514655),(785,132505044336838),(789,11326751249810657181730),(793,127558852329543),(796,3547447),(808,83569393745953),(810,62128917282895),(818,508960089508986912),(824,3514703),(830,129207784521866),(849,103365435662481),(851,1053922586415644778),(881,127008023109774),(882,76473081477297478594846908),(884,1040449725315375251),(886,3449203),(889,68725987041312),(898,66528239034471),(899,129207382008018),(900,66528037625912),(901,130306088231110),(925,66526963794000),(949,62128917176352),(954,13208332681419566997551),(971,80273610948666),(977,981864992377716826),(986,157244793782304),(987,127008761372879),(1039,9298140877039728304144),(1065,14832754823),(1077,132506923581620),(1080,119856968712215),(1083,1008885488952279089),(1085,119860592492571),(1090,94017909022854),(1092,123151745507355),(1095,126458467762203),(1109,13893157006),(1110,3547423),(1116,1288158150919012384),(1117,13356465085309967097903),(1118,1360145915297792047),(1120,14020088512500382261301),(1128,1013430877135569050),(1130,103914385932346),(1137,707150362641645626),(1146,1040449725382910154),(1150,1040451924875935951),(1151,139102919450778),(1162,170430141235250),(1163,3547439),(1165,3416445),(1175,1396179110363185174),(1182,119861129461783),(1185,1008926169741352987),(1192,1040455773166624934),(1197,126454307012635),(1202,199018785882147),(1203,1040445877024596103),(1207,1085497266461343889),(1209,1035947767102824487),(1212,37783396502000237560561704),(1218,132506251952285),(1220,1360145915297783846),(1221,1008889887535661113),(1222,1630414672786972770),(1223,13651153631026661179442),(1226,11544125583),(1228,1360216295249141798),(1230,1080943079298834479),(1235,120410415964302),(1236,810742502202146832),(1238,1396179110363332646),(1239,29922832695026112912244742),(1241,1044962121573064870),(1249,14631002247),(1250,1035951066040360999),(1251,3481963),(1257,3416427),(1259,132506251927705),(1264,14020088512500852293692),(1266,1058466323049865370),(1267,14020088508102268911676),(1270,3449191),(1271,1117025214578606288),(1273,11142914413083662606374),(1278,843815),(1280,1008905284121591904),(1281,1080917242319331386),(1283,1058466322915647686),(1288,14698561690),(1291,14631010331),(1293,15101296785),(1294,1053928084376207393),(1296,132506654998697),(1299,15772434602),(1306,120410080518298),(1313,247615514129579594972783525894),(1317,563013732344275036),(1318,85772108693537),(1320,1040449725517127830),(1322,114363102093451),(1323,129758144512172),(1324,1053968764360220730),(1330,15906595026),(1332,118211594469399),(1334,128102769434758),(1337,113260167282715),(1338,129207784562826),(1341,132506722214064),(1344,136355549880457),(1346,3514711),(1348,132506990280809),(1356,114363102478471),(1359,98967590600762),(1360,129207784661199),(1361,19193397273),(1363,16175136944),(1365,22951944274),(1374,13651108582384393183291),(1384,15100780689),(1386,224308023312483),(1389,9298212975316300472413),(1394,55616380669045303061651592),(1404,120960977158227),(1412,118211594018951),(1420,13355929156955920621615),(1435,127008761233547),(1438,85768417001505),(1440,132506722107537),(1446,136905372336297),(1452,120960977158219),(1457,1013430323420307610),(1458,15772295338),(1460,123709756661920),(1464,16980254908),(1466,157236270161952),(1469,1058466322848104590),(1488,1396179110363332630),(1494,1053941280395296874),(1497,1035941169227751463),(1513,123155772473377),(1515,1630433370859986986),(1517,132505043869801),(1546,1288168046523809824),(1547,123709756252314),(1549,1035951624051933391),(1559,121509928059022),(1560,136354072559643),(1570,101166680875153),(1578,138553095847963),(1586,8117414155484147122321),(1596,981868291314892833),(1599,1080987065535692849),(1606,8855473062466562695215),(1611,1414199006430904349),(1618,12322934004627232448591),(1619,56825306493165181198278796),(1620,1139531116342124698),(1622,1139547061341700303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ac01e843f17a5 0x4cc425402d801a 0x107c048842b13c2 0x138403c839680bb) (w 0x30bc183888500fa 0x1a74387891700ba 0x29ec1dc81890366 0xfd41ae801306d2)) (q (w 0x112403281f105a6 0xec0bb8a6d0072 0x34035803d17a6 0x1f201cc027005a) (w 0xd741b18c2f14aa 0x2f4c006836b02ba 0x9c01c811305ea 0x5dc01d806b007a))) (q (q (w 0x48432a884a80bb 0x2440cf846905fa 0xb420f852f00ba 0xda422483630552) (w 0x2f4c00682bf0772 0x5dc01380390226 0x17601d806b007a 0xaec02e852b0999)) (q (w 0xda41b18113057e 0xec01381770072 0xe408982fb001a 0xe601d8177004e) (w 0xb411589c302b9 0x5dc02a803505d2 0xe4035803d17a6 0x11a4048405d8076)))) (q (q (q (w 0x7401688530552 0x3b4001800d0892 0x17418282bf0772 0x15401c803505d2) (w 0xf401d817717a6 0x43c182400380d6 0x26a40c18a00801b 0x3a00ec25704a2)) (q (w 0x12a003c0070016 0x177412281e11286 0x1f943d281b3007e 0x207a005c0130e7e) (w 0x2c05680630306 0x33c137841f0b32 0xf45e9803b0006 0x123c2c6805500d6))) (q (q (w 0x14ac1c58132805b 0x474169800c806b 0x1a74387803509ce 0xc0bb801d0312) (w 0x154035803d0076 0x165c214828e801b 0x210c4c48b19039a 0x15cc24889790612)) (q (w 0x6cc48b854f0b1a 0x156c2e781f3138e 0xfb201ac7a5091e 0x27141b982a5040a) (w 0x9042e780351082 0x6cc01f8639048a 0x343d2873f0fca 0x123c2a7855b005a))))) (q (q (q (q (w 0x33c1378013033e 0xec001858d0ae2 0x15cc035803d17a6 0xb4006403580aa) (w 0xab42b985710a9e 0x3602a858d006a 0x49c2738a8901f5 0x62437e870f001a)) (q (w 0xd4154830505a6 0x1ac01e8055003a 0x8d4153400d82ee 0xfc161863902d2) (w 0x20fc3d281b30096 0x1f9400582670fca 0xb4c06a800d107e 0xaa415882ad060a))) (q (q (w 0x33c2c68571006a 0x7400981770006 0x1ac01e8bd300aa 0x1a005c5730076) (w 0xbb40e483050576 0x3600e8bd302ee 0x7642581830e99 0x7400583f50771)) (q (w 0xc0678055001a 0x1ac01e8bd30076 0x361fa803a8017 0x9e01d80ed004d) (w 0xa0a016c34f1469 0x97c01ac55b05ae 0x1f9401f81d1055a 0x8b201cc7a5107e)))) (q (q (q (w 0x129403f83970692 0x245c11d81c50056 0xae009823f0366 0xca4192842b0209) (w 0x434013802b0622 0x8fc006800b099a 0xba40bb83050026 0x15400180cf000e)) (q (w 0xec035803d17a6 0xae1a8822c804f 0xac24381830071 0x3c009823f0b1a) (w 0x1c1748305004e 0x33c063805502ee 0xee40058bd30006 0x1ac01e803b001a))) (q (q (w 0x3e0c18486800f 0xfc22982ad0069 0x69411d81d10e6a 0x9e0d989170472) (w 0x1bf416780390306 0xae1dc823f0312 0x7141ce802f03f5 0x245c167823b004e)) (q (w 0x8940c481b30dfa 0x153c18440278072 0x163425484c701f6 0x153c00d8c8c805f) (w 0x6d201ac0fb0932 0x143c460811d07d2 0x289c23b8035096a 0x7ec0e2823d03fa)))))) (q (q (q (q (q (w 0x1c3c48b89ed005e 0x1d0439784870dfa 0x6240d981d10486 0xb4c0ed82250306) (w 0xac013899d060a 0x1542c680cf04de 0x31c00683b9021a 0x1ac01e8bd30006)) (q (w 0x5dc01d80070026 0xee40138c7f0016 0x1c009802b021a 0x31c005800d0076) (w 0x43c035803d0006 0x1f92003c03b0006 0x2f4c0a1801b0246 0x2c422883f0f4a))) (q (q (w 0x1ac01e80070026 0x210c11387e4804f 0xbe00988770057 0x9c420846b0e7d) (w 0x2c422803d005e 0x45a013c01300d6 0x1d0c11f88f50856 0x2dc4382835f060a)) (q (w 0x62436e84e7021e 0xee42d985b10a9a 0x8940bb8003001a 0xbb401381830016) (w 0xf4003801d17a6 0x74224803b00d6 0x1ac01e8bd3000e 0x1e08a80f28007)))) (q (q (q (w 0x6d4231821b0239 0x6bc1968119023e 0x165408c400b8ab2 0x3ec00583990e76) (w 0x1b7437e82b1055a 0x75c0c483011236 0x2b9405d81008017 0x8407a400d819e)) (q (w 0x106c56d8654803b 0xec41ad881310c6 0x44c1b18153074a 0x26c051800d003a) (w 0x95401b82ed0006 0xba41728bad0576 0x166a006c07102ee 0x9cc1c3401d803a))) (q (q (w 0x44c01980950662 0x204a00ec35d003a 0x107c1b1801d0caa 0x964068886302ce) (w 0x5dc6228305175a 0x1c400686a30006 0xd8c0888390803b 0x1c40bb80be8043)) (q (w 0x7415b8bad049e 0x1a9a013c00d0d46 0xdec0278311027e 0x216420f867102c6) (w 0x1334384865503d2 0xe941d8881310c6 0x42c0b280a30716 0x219c5d6824f004e))))) (q (q (q (q (w 0x7415482bf056e 0x1c400686a302ee 0x2eb41278020803b 0x1da010c6a3056e) (w 0x2eb41fc82970866 0x20d40748021188a 0x2d465381370182 0x1a8c038801d019e)) (q (w 0x5c0bb8461001a 0x6043b3400d8006 0x60c3a2400d801a 0x14d2006c421001a) (w 0xed41e5401d85da 0x433183448043 0x4a409681ad01ca 0x204c01482df0336))) (q (q (w 0x3442787af0f6e 0x1fac24880e107be 0x52c5328ada8003 0x153c54c83811496) (w 0x27bc434849309ce 0xfd44338cad0746 0x4540aa40278002 0x1d14014878704b2)) (q (w 0xe2c1ca841f08e2 0x6cc129815b115a 0x343f580271026 0x742388786804f) (w 0x153c45688690fd6 0x218c38281b30a9a 0x340008859004e 0x2b6a000c3f510ce)))) (q (q (q (w 0x76006815b045e 0x7a4300822f1171 0x9e2418001001a 0x23d41a38b751069) (w 0x94c3b5838b1026 0x18043f58027001a 0x22c5d6402f83d2 0x127c53440358392)) (q (w 0xdd408a824b0412 0x7456d8063029a 0xe2c20f8a21006a 0x4006825302b6) (w 0x60178863004e 0x3a4006830f0fd5 0x7641a8001104a 0x2094074800d0411))) (q (q (w 0x4541d740278002 0x3a40068027005f 0x60008825003a 0x6000809f0ecd) (w 0x11a00ec12b0411 0x1e02013c0410086 0x442140358882 0xe6444882e806f)) (q (w 0x216a01dc0e9125d 0x8f201ec8110ed6 0x10ca01fc1a50346 0x9fc093404b81d2) (w 0x15618686b0809f 0x4bc521405d88fa 0x19e008883480cb 0x1f94035c7e70335))))))) (q (q (q (q (q (q (w 0x3a400d801680db 0x1c60d589508037 0x1a61d2806914e9 0x3240e983eb0319) (w 0x1d61ca825280e7 0x53203bc44116b1 0x56c104841f022a 0x1fe072816e80f3)) (q (w 0x822045c29f002d 0xb24153402f805e 0xfbc06b8078811b 0xdd2049c32300c6) (w 0x173a04ac437068e 0x25e09884291062 0x26e10184ed09a9 0x27e101821d09a9))) (q (q (w 0x22a01ac4390069 0xc0c424408b81d2 0x101c1f340a190da 0x21aa052c317067e) (w 0x1f7a00fc01f0192 0x74c20d40a99406 0xb609c802c815b 0x2c614a83dd0831)) (q (w 0x18041f98aa30395 0x3a40a440b583d2 0x2d405fc0170177 0x3061fa8756816b) (w 0x20f40c383d302e1 0x1a7405987a11062 0x30e0f486010312 0xbb40c986a3014d)))) (q (q (q (w 0x1ed4438873d047e 0x30c0098b75117a 0x6c132800100ea 0x245c0f4860101ca) (w 0x2cc40540a78366 0x52404880b5014e 0x1f8c03687de8123 0x2d40a480910f2a)) (q (w 0xfd44384091817e 0x52407480170166 0x1f7c0cd82de814f 0x1f9c3ca87e50fc6) (w 0x69a053c0b5014e 0xd0419085510cca 0xa41e9865f0d8a 0x20c4417880b089a))) (q (q (w 0x394059883b0f42 0x2d4248814901d2 0x2440c486fd0d3a 0x8340ad4091814e) (w 0x23c036801d071a 0x1f8c3ef844d00fe 0x1f9c3ca87f10fca 0x1a7430080a70122)) (q (w 0x7605a818903d2 0x10fc38380991085 0x263c64b83b50f02 0x1b6133883f0f4a) (w 0x32a417683b50a75 0x11c408a8781006a 0x99c036884b0052 0x180437685dd0fca))))) (q (q (q (q (w 0x21240f481d10366 0x93201ac01d016a 0x22f40e3821b0ed6 0x6b41a282ab1312) (w 0x10a409686670c4a 0x4c01f802907a6 0x6cc03a891700db 0x3a4200849104ce)) (q (w 0x3f2047c0e501be 0x1045a0823d0952 0x115c186838b0152 0x1e543f381870a9e) (w 0xc6c2074091889a 0x4c01480910fe6 0x1bf433889170e6a 0x7a40d980750d3a))) (q (q (w 0x39406f80b50312 0x7401a808f0fe2 0x81402a403585be 0x87c161853908f6) (w 0x1e64407881b0242 0x1560e886ed04ce 0x11042d882ef01b5 0x45453982ed031e)) (q (w 0x1d6c00980550052 0x124406f80e501b2 0x52401a87df003a 0x74084829e806b) (w 0x1560748017006a 0x1e400b408f85be 0x154047880d005e 0xd600e80b5006a)))) (q (q (q (w 0x1b202ac3f50ec1 0x245c200849104ce 0x7a4300807f0366 0x5c02a80c100ea) (w 0x2d407480df01b2 0x1b616f8035003a 0xd4036805f0291 0x1d84332876880db)) (q (w 0x29941fa8311017a 0x36400b806307de 0x2d406b801b01d2 0x5240368035003a) (w 0x494065849680eb 0xdc08a80bd040e 0x11dc0648a1114ca 0x4c031822f0432))) (q (q (w 0xbc00b40798fbe 0x1d4406805f00f2 0x7405a803500da 0xbb42a78c14803b) (w 0x1f423b8c650a6e 0xe40ad841f0f6e 0x5c43da8c31089e 0x1ba405c86010dda)) (q (w 0xcf40f481d10012 0x1b8c52883b505aa 0x7406b80e9002e 0xbe0d880708013) (w 0x13345b281bd1329 0x3844d985df140e 0xf3401780250046 0xc8c37180090092)))))) (q (q (q (q (q (w 0x7406b80e9002e 0x2dd43ab40098292 0x36400b83f510e2 0x7a4300814901d2) (w 0x23f201ac009005f 0x5c1f8805506ae 0x2400e80e901b2 0x9f2004c149006a)) (q (w 0x24c42483551316 0x294406b80950092 0x2fc00e800900c6 0x9445d8012806b) (w 0xce402980b30f46 0x294400088f5020e 0x35c00d838b0dc6 0x75c0a4825313a6))) (q (q (w 0x7405f80350012 0xfcc059882e8003 0x40a480d90102 0x1b92000c035017e) (w 0x107c1c587f311aa 0x56c12986f3081a 0x1f8c00e80bf08c2 0x1ed200dc001006a)) (q (w 0x180400d87e5089e 0x7401a800103d2 0x11c1868ad48003 0x75c4e9820712ca) (w 0x294458481f88037 0x5c03183f50dc6 0x4004801d0176 0x129a000c001005e)))) (q (q (q (w 0x34015400984e6 0x714004401d917a 0x7442eb80e10076 0x129a004c003002e) (w 0x1f8a012c03b038a 0xa14003402b8866 0xed41e0827f13ca 0x14f429c81cd038e)) (q (w 0x5b42eb86ed0076 0x1e074826703a2 0x92017c07b064d 0xc00b81d10bae) (w 0x5f40a740258002 0x14e441b882f04fe 0x71c0128477157a 0xec5d081a3039a))) (q (q (w 0xff42eb80e904ce 0xc00b81d10dda 0x11dc00340258002 0xc00b80091542) (w 0x22aa003c0130002 0x9cc25381ef0046 0x28d401788e28013 0x1cd400480e106a6)) (q (w 0x1c3f28b3d0306 0x5dc5b484010002 0x9cc01240078002 0x3a401580070026) (w 0x1c0008003002e 0x8e07483ba8013 0x242278025942e 0x40018017000e))))) (q (q (q (q (w 0x1d5c0c88776800f 0x2639a817f02f6 0x8e445e847b0509 0x6cc48b81d10dda) (w 0x8d411b8304805f 0x9fc29c4035847e 0xd445e802f08f6 0x7340e383d30d62)) (q (w 0x177415480310076 0x4a42eb86ed122e 0xeec0e881b302da 0x3a40bb849104ce) (w 0xbe0008003002e 0xc4c18c85751555 0x7a454281850caa 0x19c4021c4ad0086))) (q (q (w 0x14e1dd804783d2 0x1e543ef87ed0fca 0x5c074802f0fce 0x4c00380010006) (w 0x714254863280ab 0x1cd411d82630bd6 0x10dc50d406d933a 0x1b603687ec80e3)) (q (w 0x1b45688071142d 0x6cc36e8671122e 0x1f7c1dd818903d2 0xc00b80e9005e) (w 0x4c02a80070002 0xbfc35882e2800f 0xb2c09483d303fe 0x99c17c843102b2)))) (q (q (q (w 0x6cc2ee81d10dda 0xeea017c1cd0346 0xbe01a802f08da 0x1774154803b0026) (w 0x6cc0b685d7122e 0x5c074817703a2 0x124400082670006 0x2a1457c8aaa806b)) (q (w 0x3a40ba8115087e 0xc00b81e90c02 0x401a87e5167a 0xd400b80e90056) (w 0xba02ac0010006 0x6cc2ee891702ee 0x99c074816d0552 0x5c0e885d70076))) (q (q (w 0xecc0ca402f8006 0x5fc0bc87350eee 0x1f8a036c19d0eae 0x1c02a806d0096) (w 0x40018017006a 0x1ec0d881ee800f 0xed423789a70622 0xd602482290832)) (q (w 0xd2025c00d1085 0x5c074843f07c6 0x15600380010006 0x9c4214832b1229) (w 0x77412181cd0806 0xc411c89890f06 0x175c074811b025a 0x6cc2ee891703a2)))))))) (q (q (q (q (q (q (q (w 0x1d61038003002e 0x15404180890776 0x1c1a5801301d2 0x1560008003002e) (w 0x3400780770035 0x744f98c7f039a 0x4c08a812d0252 0xeec5e981b3122e)) (q (w 0x3a4248834b00aa 0x1c0008003002e 0xc44188066801b 0x3a409880cd18aa) (w 0x2452007c003002e 0x73418284030552 0xbb411f82470486 0x3c00e89891062))) (q (q (w 0x5dc098812d019a 0x6cc48b81d10bae 0x1560258003002e 0x3400180170046) (w 0x3401280010026 0x960008003002e 0x94033c0c900d1 0x11e401c4025800e)) (q (w 0x8c00b40698262 0x403cc00300ef 0x34000802500d2 0xce420a841c801b) (w 0x4a44c481cd0036 0x2a140258115025a 0x5c0d9891703d2 0x5c07483bb0006)))) (q (q (q (w 0x1d404140258006 0x6c19c841b0882 0x4b40948989039a 0x6e0d98917022a) (w 0x4c00384910049 0x3c1dd40258002 0x3e001801701d2 0xeec02ac055142d)) (q (w 0xc00b80e9004a 0x2b2034c0130002 0x3a41dd8115069a 0x400180170192) (w 0x19f203ec00700d2 0xdec19c8311166e 0x21ec01c8451095a 0x19c41dd8131019a))) (q (q (w 0xc00b80e903d2 0x1a4064800d0002 0x27a006c07d000e 0x1894358824d0386) (w 0x7740e6842907a6 0xc400e89890306 0x245c02580e90072 0x5c0eb89d30366)) (q (w 0x124401283bb0006 0x4001801701d2 0x4c0068509000e 0x7400f83f8803b) (w 0x3400380010006 0x7621f8034801b 0x7447183a512cd 0x11c00b401d8802))))) (q (q (q (q (w 0x1f943ca87e70006 0x1f7c1dd8001001a 0xc00b80e9003a 0x60c39a8b3d000e) (w 0x76000800d0fca 0x2aac2bb83b504f9 0x1f9c07487f10016 0x7a454287e50f2a)) (q (w 0x47a005c003002e 0x162c18284a9047e 0x1534169800b057e 0x13a42118291023a) (w 0x1f94328800702ee 0x62438786dd001a 0x9cc252400b8002 0x259c051845b1502))) (q (q (w 0x1fc439d80a9074a 0x93c03782bf010a 0x38c351837f188a 0x1f8c00587f311aa) (w 0xc0bb87ed003a 0x19440c18735000e 0x343f587e5167a 0xcc3cb400b8002)) (q (w 0x10fc114802d01de 0xeac385896e803b 0xc640328174803f 0x2aac00f87df0626) (w 0x6143008a850622 0x96400e87e303d2 0xc00b80e90016 0x2cf43ca87e7000e)))) (q (q (q (w 0x1f940c187350ca2 0x1cd2005c00d0002 0x43f2818300ce 0x76003800b001a) (w 0x743ef80e900a5 0x1f9c00180170fda 0x400687e50f2a 0x60c39a800b02e6)) (q (w 0x2e00680010fca 0x2d8c04380751439 0x3a40bb83bb022a 0x1c40098003002e) (w 0xeea006c0010016 0x285c0ba401d942e 0x3400780b7003f 0x5dc00981e90c02))) (q (q (w 0x4001801701d2 0xd6c27f400d8016 0x3fc039847511a2 0x2bc06483f7031a) (w 0x104c33e400f800a 0x10ec5b184b90162 0x2932012c0050192 0x14007802500e2)) (q (w 0x40018177001a 0x2612002c00b000e 0x1804026801f02ee 0x5c074817703d2) (w 0x2c00280010006 0x13a423b898c800b 0x9cc3f981ef0702 0x12ec1d489670886)))))) (q (q (q (q (q (w 0x274c00287eb0012 0x26005800103ae 0x10e40a289e70fe5 0x2d8c4688777083e) (w 0x2aaa006c11502ee 0x4bc1be81d5076e 0x343f180450676 0x3a400487df02ea)) (q (w 0x143f587950fce 0x19c430081890e1e 0x5c00581e9150a 0x143f680010006) (w 0x9425b87568013 0xc0bb8009001e 0x1400580070002 0x5d44c28a16800f))) (q (q (w 0x1c03681e90c02 0x5c074800b000a 0x600081770006 0x73c426821f10c1) (w 0x81c133823d0346 0x23fa002c1b3122e 0x40028425022a 0x73c01e4005806e)) (q (w 0x81c002823d138a 0x401b81b3122e 0xbc0e7803a800b 0x8f2003c003002e) (w 0x14133838f12e6 0x175c48b85dd000e 0x81c00081d10366 0x444304005806e)))) (q (q (q (w 0x2f5c20d4009909a 0xcba005c4410686 0x18040098005045e 0x36000848303d2) (w 0xdcc018800910b5 0xdcc00d4009840e 0x3a400483bb040e 0x120c1178017001a)) (q (w 0x4c00280370002 0x81c1b9888e800b 0x40f4860102e2 0x260028013006e) (w 0xc00b80550045 0x1600980050012 0x14f429c83db0789 0x12b41fa87688013))) (q (q (w 0xfc1e98667068a 0x19c407280d900be 0x4b40d9891703d2 0xb7c5d982a6801b) (w 0x206401080a0801f 0x78c4d782ad04fe 0xdcc16889ad03fe 0x1a04004847b039e)) (q (w 0xfc1e9800d0d62 0x1bb4267812d0252 0x39420081b3122e 0x2a8400780e9002e) (w 0x175c133800502a2 0x5c4000801303a2 0x2662006c1e90c02 0x245c009813112e6))))) (q (q (q (q (w 0x4600081510366 0x1804002800d02e2 0x22c0a4400d83d2 0x1c1a00fc1150037) (w 0x5c031815b083e 0x7a4300801f08fe 0xab41fa8c308043 0x7fc12382a1012e)) (q (w 0x21c41b982d10592 0x7442eb80e5127a 0x1e840008973111e 0x8e06681490262) (w 0x5c2012c1a900b9 0x1400680210046 0x360f486010026 0x4411e81fd09c5))) (q (q (w 0x6cc48b8005022a 0x400989c502a2 0x340f4860102e2 0x5c400f8022801b) (w 0x4c0f48601001a 0x4c02d8006801b 0x216c0218810800f 0xdca008c84d0f56)) (q (w 0x5a00fc1cf011a 0xc0f486710022 0x3fc0d840118002 0x1245bd89e500f6) (w 0x7c3a180111542 0x60c00b80e9022a 0x175c0098005000e 0x4006800303a2)))) (q (q (q (w 0xc00b80e90776 0x3a400f4005801a 0xeec008c003002e 0x21040e885d70026) (w 0x5c0748001000a 0x4a002c00d0006 0x5c074888f003e 0xc0e885d7000a)) (q (w 0x3a41dd8001001a 0x160068003002e 0x256c10f800b10c1 0x68c4b981cf109a) (w 0x99c08a8131047a 0x6cc48b8207084a 0x3600081d713a6 0x45404583731065))) (q (q (w 0x81c098816f0043 0x3400081e90c02 0x7a430081710026 0xf640ad4023806e) (w 0x6d413f83cb078a 0xb444d681ff03c6 0x122423d81cf06e6 0xbfc35886810012)) (q (w 0x99c072803f07a6 0x175c094812d0262 0x6cc48b81d10dda 0xa9c55089728013) (w 0x22007c013001e 0x7442eb800f01d2 0x54400984cf0262 0x4011802904ce))))))) (q (q (q (q (q (q (w 0x6d415684bc8013 0x175c4f682a103be 0xb240ff86bf03a2 0x841f682ff004a) (w 0x25cc3d088331062 0x454098812d0116 0x401480e501be 0x52400984cf0a12)) (q (w 0x2600280230012 0x3601b800d0025 0x137c2e784e7009d 0xb1c0ff89ad03c6) (w 0x1c3c2eb82d103fa 0x6240e883ed0586 0xf9414689c51096 0x1e9441f812d0026))) (q (q (w 0x99c00081511082 0xa40028009001a 0x3400d8038801b 0x260148009022a) (w 0x70c04d4007800e 0x218431286b1049a 0x734005842907a6 0x26244ad888f038e)) (q (w 0x45400880310472 0x175c103801701d2 0x274c0d9891703a2 0xeec000800303ae) (w 0x1428480370026 0x60c001801701d2 0x1d0a003c0070012 0x7442eb801102e6)))) (q (q (q (w 0x1c00080130306 0x2403c8009000a 0x4c02d8010800b 0x400480051082) (w 0xc00b80e90776 0x1ac3ef40058012 0xc7a003c7e30f2a 0x3a407280df01a6)) (q (w 0x36406080168013 0x96c3f8814901d2 0x73c0e889ed0fd6 0x126a005c0010fd2) (w 0x115407885170012 0x1a8c04e400d89d2 0xb4411f800d11aa 0x1f943ca8a17025e))) (q (q (w 0x27b40c486dd0fd6 0x1d5c0cc81cf03a2 0x1fa4235873501b2 0x3a400b822f0fc6) (w 0x1400580010906 0x8bc003837102e2 0x120c3f280e9002e 0x2c00081e90c02)) (q (w 0x52400287ed0026 0x97420a81ec8017 0x7a45428483054e 0x3a400081d10bae) (w 0x27f40058003002e 0x3600280010fd2 0x984205831d0535 0xa9c02b84af04d2))))) (q (q (q (q (w 0x1fa43f381cf062a 0x7444f685d70fd6 0x5c074800d0026 0x143f6800b0006) (w 0xc44311400b8002 0x14ac254835f0936 0x1a006c3a30a5a 0x120c0748017045e)) (q (w 0x245c11f8396800f 0x1a007c0010366 0x7444f687e5001a 0x3c00087e9039e) (w 0x4c0a480050016 0x240978028800f 0x1f7a006c79506e2 0x1e543f3800d0336))) (q (q (w 0x73c02b83350fca 0x7444f683150fd2 0x360028001000e 0xdc400480270051) (w 0xcd452c87eb0f2a 0xc543f481cf00ae 0x2600081d113da 0x1894126842f07f5)) (q (w 0x1640f28135061a 0xdcc16880270402 0x3400487df0052 0x73c18a8057066a) (w 0x1f943f487950fce 0x14240e889ed0fd6 0x40038a590016 0x4c00280df01ca)))) (q (q (q (w 0xc5413640078292 0x2a7c5538b4d0952 0x311418282e505da 0xa9c152825d0552) (w 0x1cd40098259039e 0x5c0c18b3d01d2 0x2c00381770006 0x120c0e885d713da)) (q (w 0x143f280010fd2 0x8541e7820e800f 0xdcc16887e30082 0x4c01481150116) (w 0x43f4879501ca 0x52400384cf000a 0x854123862a8013 0x2ac1b982d104d6))) (q (q (w 0xa9c15282770776 0x1fa43ca87e7039e 0x24001801701d2 0x140e885d70fda) (w 0x1f7a005c0130002 0x11dc3ba849917b6 0xc1416988d503ea 0xa9412e82a9188a)) (q (w 0x1c3c2eb89ed054e 0x4c0e7818903a2 0x3a439a800b04b2 0xc00b8183167a) (w 0x43f4800902ee 0x2600380050fca 0x10410a82ff041d 0x37c072837305a2)))))) (q (q (q (q (w 0x133c3f4879502e2 0x40f48601000e 0x2e0a48013000a 0x5440038aa10055) (w 0x5c07480010012 0x36002800b0006 0x5c0068ca50fbd 0x7a4338800b0006)) (q (w 0x1f9400087e90fda 0x543f8400d800a 0x139c0938a9f0a9e 0xc1452b82d305ca) (w 0x175c15282a9188a 0x1fcc0c481d10e1e 0x4c1f28259039e 0x60c59e80e90e6a))) (q (q (w 0x2c0bb8003002e 0x1c0048151001a 0x143f280010fd2 0x3a403085a4800b) (w 0x1f7a003c149000a 0x5c07487e9074e 0x1e12004c0010006 0x45408d8011182e)) (q (w 0x5c07480050776 0xc0d986390012 0x6439a40098002 0x12005c7e90fbe) (w 0xc60d400d889e 0x3e0008005000e 0x4c0078009000d 0x3e50b80288013)))) (q (q (q (w 0x5c07480090039 0x3600680070006 0x4a008cad10009 0x5c00087ed0016) (w 0x7c447400b8006 0x6cc31c80130776 0x5c07480110016 0x400480070006)) (q (w 0x24007800b801a 0xc50b8076801b 0x2e00680090016 0x21ea006c19700a1) (w 0xc00b888f014a 0x2a140a48c790776 0x1694006844f03d2 0x24002800113ae))) (w 0x1e400340018016 0x48001142e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209542 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4095,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,Z2276,Z3465⟩,⟨(R (R Z351 u79 79) u87 87),(R u18 Z1306 18),Z2525,Z3706⟩,⟨Z593,(R u96 Z1643 96),(R u102 Z2793 102),Z3860⟩,⟨(R u15 Z784 15),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u44 44) u59 59),Z3952⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),Z2330,Z3542⟩,⟨Z404,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z3760⟩,⟨Z625,Z1770,(R Z2884 u55 55),Z3884⟩,⟨Z830,(R u102 Z2039 102),(R Z3200 u61 61),Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1185,Z2365,Z3594⟩,⟨(R u65 Z449 65),(R Z1444 u91 91),Z2680,Z3794⟩,⟨(R (R Z670 u79 79) u93 93),Z1872,Z2947,Z3910⟩,⟨(R u82 Z910 82),Z2080,(R u63 Z3269 63),Z4016⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,(R u27 Z1239 27),Z2435,Z3661⟩,⟨(R u15 Z525 15),(R Z1522 u32 32),(R (R Z2750 u119 119) u125 125),Z3829⟩,⟨Z720,(R u102 (R u98 Z1938 98) 102),Z2991,Z3931⟩,⟨(R u18 Z974 18),(R (R Z2191 u44 44) u59 59),Z3343,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,(R Z2297 u61 61),Z3491⟩,⟨Z372,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨(R u108 Z600 108),(R u34 (R u1 Z1666 1) 34),Z2859,Z3864⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),(R u108 Z3117 108),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2336,Z3551⟩,⟨(R u1 Z421 1),Z1394,Z2647,Z3764⟩,⟨(R u15 Z630 15),Z1792,(R (R Z2907 u119 119) u128 128),Z3891⟩,⟨(R u18 (R u1 Z840 1) 18),Z2046,Z3221,Z4003⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1192,(R u102 Z2375 102),Z3602⟩,⟨Z460,Z1464,(R (R Z2696 u100 100) u114 114),Z3803⟩,⟨Z693,(R u102 Z1881 102),(R Z2963 u125 125),Z3915⟩,⟨Z924,Z2089,Z3317,(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4161,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u27 Z1251 27),(R Z2458 u44 44),Z3680⟩,⟨(R u27 (R u15 Z531 15) 27),(R u96 Z1540 96),Z2755,Z3833⟩,⟨(R u15 Z725 15),(R u102 (R u98 Z1948 98) 102),Z3004,Z3936⟩,⟨(R u82 Z997 82),(R u108 Z2198 108),Z3395,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,(R (R Z1070 u87 87) u93 93),Z2307,Z3517⟩,⟨(R Z378 u7 7),(R u82 Z1331 82),Z2594,Z3735⟩,⟨(R u108 Z611 108),Z1746,Z2873,Z3874⟩,⟨Z816,Z2018,Z3192,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z159,Z4125,Z159,Z159⟩,(R u82 Z1120 82),Z2345,Z3574⟩,⟨Z429,(R u27 Z1403 27),Z2655,Z3774⟩,⟨(R u15 Z634 15),(R (R Z1796 u97 97) u100 100),Z2912,Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 Z2053 102),(R (R Z3226 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4145,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1223 96),(R u63 Z2390 63),Z3632⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2710,Z3809⟩,⟨Z702,(R u102 Z1888 102),Z2968,Z3920⟩,⟨(R u27 Z937 27),Z2109,Z3325,(R Z4028 u87 87)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4165,(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R Z1283 u91 91) u93 93),(R u108 Z2474 108),Z3686⟩,⟨(R (R Z561 u79 79) u91 91),Z1546,(R Z2778 u38 38),Z3841⟩,⟨(R (R u15 (R Z748 u7 7) 15) u31 31),Z1958,(R (R Z3017 u106 106) u114 114),Z3941⟩,⟨(R u82 Z1008 82),(R u108 Z2255 108),Z3451,(R Z4063 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨Z398,(R u27 Z1343 27),(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R u15 Z620 15),Z1764,Z2879,Z3880⟩,⟨(R u96 Z820 96),Z2028,Z3196,Z3993⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4130,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2358,Z3579⟩,⟨(R u65 Z441 65),(R u96 Z1433 96),Z2670,Z3789⟩,⟨Z653,Z1852,(R (R Z2934 u59 59) u61 61),Z3906⟩,⟨(R u82 Z902 82),Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1228 96),(R u63 (R u15 Z2398 15) 63),Z3639⟩,⟨(R u27 (R u15 Z518 15) 27),Z1508,(R (R Z2726 u55 55) u61 61),Z3817⟩,⟨Z716,Z1898,Z2977,Z3926⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 Z2122 34),Z3335,(R Z4032 u87 87)⟩⟩,⟨⟨Z330,(R u18 Z1293 18),Z2499,Z3691⟩,⟨Z571,(R u96 (R u95 Z1635 95) 96),Z2783,Z3849⟩,⟨(R u15 Z778 15),(R (R Z1982 u7 7) u55 55),(R (R Z3092 u44 44) u59 59),Z3947⟩,⟨(R u82 Z1012 82),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3460,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,Z2281,Z3467⟩,⟨(R (R Z352 u79 79) u87 87),Z1311,(R (R Z2537 u97 97) u114 114),Z3716⟩,⟨Z594,(R u96 Z1646 96),Z2794,Z3861⟩,⟨(R u15 Z786 15),(R Z2006 u111 111),(R u108 Z3111 108),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2332,Z3543⟩,⟨Z405,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3761⟩,⟨Z626,Z1789,Z2898,Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R u102 Z2040 102),(R Z3201 u61 61),Z3998⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1186,(R u102 Z2369 102),Z3595⟩,⟨(R u65 Z450 65),Z1452,Z2682,Z3799⟩,⟨Z671,(R Z1874 u38 38),(R (R Z2959 u123 123) u125 125),Z3912⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2083,(R u63 Z3270 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z4158,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z1242,Z2450,Z3665⟩,⟨(R u27 Z528 27),(R Z1526 u32 32),(R Z2751 u125 125),Z3830⟩,⟨Z721,(R u102 (R u98 Z1942 98) 102),Z2992,Z3932⟩,⟨(R u18 Z981 18),(R (R Z2193 u44 44) u59 59),Z3363,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1043,(R Z2299 u61 61),Z3493⟩,⟨(R Z374 u7 7),(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z605,(R u34 (R u1 Z1668 1) 34),Z2870,Z3866⟩,⟨(R Z803 u32 32),Z2011,(R (R Z3119 u123 123) u128 128),Z3958⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,(R u82 Z1114 82),Z2339,Z3553⟩,⟨(R u1 Z423 1),(R u27 Z1397 27),Z2652,Z3765⟩,⟨(R u15 Z631 15),(R (R Z1793 u97 97) u100 100),(R (R Z2909 u119 119) u128 128),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),Z2047,Z3222,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1203 u32 32),(R Z2378 u106 106),Z3603⟩,⟨Z471,(R (R Z1469 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3805⟩,⟨Z694,(R u102 Z1882 102),(R (R Z2964 u123 123) u125 125),Z3916⟩,⟨(R u27 Z926 27),Z2102,Z3318,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z281,Z4162,Z281,Z281⟩,Z1260,Z2459,Z3682⟩,⟨Z542,(R u96 Z1541 96),Z2757,Z3835⟩,⟨(R (R u15 (R Z745 u7 7) 15) u31 31),(R u102 (R u98 Z1949 98) 102),(R (R Z3012 u106 106) u114 114),Z3937⟩,⟨(R u82 Z998 82),(R u108 Z2200 108),Z3405,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4109,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,Z2320,Z3521⟩,⟨Z382,(R u82 Z1332 82),Z2597,Z3738⟩,⟨Z612,Z1751,Z2874,Z3875⟩,⟨(R u96 Z817 96),Z2019,Z3193,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z172,Z4127,Z172,Z172⟩,(R u82 Z1121 82),Z2348,Z3575⟩,⟨(R u65 Z434 65),(R u27 Z1404 27),Z2656,Z3784⟩,⟨Z638,(R u34 Z1800 34),Z2920,(R Z3900 u87 87)⟩,⟨(R u18 Z891 18),Z2057,(R (R Z3227 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,(R u63 (R u15 Z2392 15) 63),Z3633⟩,⟨(R (R Z509 u66 66) u106 106),Z1500,(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨Z703,Z1892,Z2969,Z3921⟩,⟨Z953,(R (R Z2112 u97 97) u106 106),Z3327,(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4166,(R u102 Z289 102),(R u102 Z289 102)⟩,(R (R Z1287 u91 91) u93 93),(R u108 Z2479 108),Z3688⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1551 u93 93),(R Z2779 u38 38),Z3845⟩,⟨(R (R u15 (R Z749 u7 7) 15) u31 31),Z1959,Z3071,Z3942⟩,⟨(R u82 Z1009 82),(R u108 Z2256 108),Z3452,(R Z4064 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),Z4113,(R Z113 u7 7),(R Z113 u7 7)⟩,(R u18 Z1087 18),(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨Z400,(R u27 Z1344 27),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R u15 Z621 15),Z1765,(R Z2880 u55 55),Z3881⟩,⟨Z821,Z2030,Z3197,Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4131,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2359,Z3589⟩,⟨(R u65 Z443 65),(R u96 Z1437 96),Z2671,Z3791⟩,⟨(R (R Z665 u79 79) u93 93),Z1866,(R (R Z2935 u59 59) u61 61),Z3907⟩,⟨(R u82 Z903 82),Z2070,(R u63 Z3265 63),Z4013⟩⟩,⟨⟨⟨Z244,Z4154,Z244,Z244⟩,(R Z1231 u87 87),(R u63 Z2399 63),Z3641⟩,⟨(R u15 Z519 15),Z1509,Z2732,Z3823⟩,⟨Z717,(R u102 (R u98 Z1932 98) 102),Z2978,Z3928⟩,⟨Z970,(R u34 Z2125 34),Z3337,(R Z4033 u87 87)⟩⟩,⟨⟨Z333,(R u18 Z1297 18),Z2511,Z3694⟩,⟨(R Z587 u44 44),(R u96 (R u95 Z1637 95) 96),(R u102 Z2787 102),Z3854⟩,⟨(R u15 Z779 15),(R (R Z1983 u7 7) u55 55),(R Z3093 u59 59),Z3949⟩,⟨Z1021,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3462,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z2285,Z3469⟩,⟨Z353,(R u82 Z1316 82),(R (R Z2538 u97 97) u114 114),Z3718⟩,⟨(R u108 Z595 108),(R (R u96 Z1658 96) u128 128),(R u102 Z2795 102),Z3862⟩,⟨Z788,(R (R Z2008 u111 111) u119 119),Z3112,Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2333,Z3545⟩,⟨Z406,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨Z627,Z1790,Z2904,Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R u102 Z2041 102),(R Z3202 u61 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1188,(R u102 Z2370 102),Z3596⟩,⟨(R u65 Z452 65),Z1453,Z2691,Z3800⟩,⟨Z674,(R Z1877 u38 38),(R (R Z2960 u123 123) u125 125),Z3913⟩,⟨Z917,Z2086,(R u63 Z3272 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4159,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u27 Z1247 27),(R Z2456 u44 44),Z3668⟩,⟨(R u27 (R u15 Z529 15) 27),(R u96 Z1538 96),(R (R Z2752 u119 119) u125 125),Z3831⟩,⟨Z722,(R u102 (R u98 Z1943 98) 102),Z2995,Z3934⟩,⟨(R u18 Z983 18),(R (R Z2195 u44 44) u59 59),Z3375,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,(R Z2300 u61 61),Z3495⟩,⟨(R Z376 u7 7),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨(R u108 Z606 108),(R u34 (R u1 Z1669 1) 34),Z2871,Z3868⟩,⟨Z814,Z2016,Z3177,Z3959⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,(R u82 Z1115 82),Z2341,Z3566⟩,⟨(R u1 Z424 1),(R u27 Z1398 27),Z2653,Z3769⟩,⟨(R u15 Z632 15),(R (R Z1794 u97 97) u100 100),(R (R Z2910 u119 119) u128 128),Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 Z2051 102),(R (R Z3224 u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1208 u32 32),(R u63 Z2385 63),Z3613⟩,⟨Z472,(R (R Z1470 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3806⟩,⟨Z695,(R u102 Z1886 102),Z2965,Z3917⟩,⟨(R u27 Z934 27),Z2103,Z3319,(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4163,(R u102 Z282 102),(R u102 Z282 102)⟩,Z1271,(R Z2460 u44 44),Z3683⟩,⟨Z547,(R u96 Z1542 96),Z2762,Z3837⟩,⟨(R u15 (R Z746 u7 7) 15),(R u102 (R u98 Z1950 98) 102),(R (R Z3015 u106 106) u114 114),Z3938⟩,⟨(R u82 Z999 82),(R u108 Z2205 108),Z3434,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z385,(R u82 Z1334 82),Z2598,Z3739⟩,⟨Z618,Z1752,Z2877,Z3876⟩,⟨Z818,Z2020,Z3194,(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,Z1130,(R Z2354 u38 38),Z3577⟩,⟨(R u65 Z437 65),Z1414,Z2664,Z3786⟩,⟨Z643,(R u34 Z1802 34),Z2922,(R Z3902 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,(R Z3229 u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4149,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1225 96),(R u63 Z2394 63),Z3635⟩,⟨(R (R Z510 u66 66) u106 106),Z1506,(R (R Z2722 u55 55) u61 61),Z3813⟩,⟨Z705,Z1893,Z2971,(R Z3922 u87 87)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2114 u97 97) u106 106),Z3328,(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4167,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1288,(R (R Z2485 u111 111) u128 128),Z3689⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 (R u95 Z1633 95) 96),Z2781,Z3847⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1969,Z3084,(R Z3943 u87 87)⟩,⟨(R u82 Z1010 82),(R u108 Z2259 108),Z3456,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨Z401,(R u27 Z1349 27),(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R u15 Z622 15),Z1766,(R Z2881 u55 55),Z3882⟩,⟨(R u96 Z822 96),Z2031,(R Z3198 u61 61),Z3995⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),Z4132,(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u102 Z2363 102),Z3591⟩,⟨(R u65 Z446 65),(R u96 Z1438 96),Z2673,Z3792⟩,⟨(R (R Z667 u79 79) u93 93),Z1867,(R (R Z2938 u59 59) u61 61),Z3908⟩,⟨(R u82 Z906 82),Z2076,(R u63 Z3266 63),Z4014⟩⟩,⟨⟨⟨Z247,Z4155,Z247,Z247⟩,Z1235,(R u63 (R u15 Z2401 15) 63),Z3644⟩,⟨(R u27 Z522 27),Z1510,(R (R Z2747 u119 119) u125 125),Z3826⟩,⟨Z718,(R u102 (R u98 Z1936 98) 102),Z2989,Z3929⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3339,(R Z4051 u93 93)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u18 Z1299 18),Z2512,Z3697⟩,⟨(R Z588 u44 44),(R u96 (R u95 Z1638 95) 96),Z2788,Z3858⟩,⟨(R u15 Z781 15),(R (R Z1984 u7 7) u55 55),(R (R Z3094 u44 44) u59 59),Z3950⟩,⟨Z1023,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3463,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z2294,Z3488⟩,⟨Z366,(R u82 Z1319 82),(R (R Z2539 u97 97) u114 114),Z3719⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),(R u102 Z2799 102),Z3863⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),(R u108 Z3113 108),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2335,Z3547⟩,⟨(R u1 Z417 1),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨Z628,Z1791,(R (R Z2906 u119 119) u128 128),Z3889⟩,⟨(R u18 (R u1 Z838 1) 18),Z2045,Z3220,Z4000⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4138,(R Z218 u7 7),(R Z218 u7 7)⟩,Z1189,Z2371,Z3601⟩,⟨Z459,Z1455,(R (R Z2694 u100 100) u114 114),Z3801⟩,⟨Z692,(R u102 Z1880 102),(R (R Z2961 u123 123) u125 125),Z3914⟩,⟨(R u27 Z922 27),Z2088,(R Z3290 u32 32),(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z275,Z4160,Z275,Z275⟩,(R u27 Z1248 27),(R Z2457 u44 44),Z3670⟩,⟨(R u15 Z530 15),(R u96 Z1539 96),Z2753,Z3832⟩,⟨Z723,(R u102 (R u98 Z1944 98) 102),Z2998,Z3935⟩,⟨(R u18 Z985 18),(R Z2196 u59 59),Z3392,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4106,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,(R Z2302 u61 61),Z3496⟩,⟨(R Z377 u7 7),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨(R u108 Z607 108),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2872,Z3873⟩,⟨(R u96 Z815 96),Z2017,Z3190,Z3960⟩⟩,⟨⟨⟨Z146,Z4124,Z146,Z146⟩,(R u82 Z1119 82),Z2342,Z3572⟩,⟨(R u1 Z426 1),(R u27 Z1402 27),Z2654,Z3773⟩,⟨(R u15 Z633 15),(R (R Z1795 u97 97) u100 100),(R Z2911 u128 128),Z3898⟩,⟨(R u82 (R u65 Z864 65) 82),(R u102 Z2052 102),(R (R Z3225 u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4143,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1222 96),(R u63 Z2388 63),Z3620⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),Z2700,Z3808⟩,⟨Z700,(R u102 Z1887 102),Z2966,Z3918⟩,⟨(R u27 Z935 27),Z2106,Z3321,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,(R (R Z1282 u91 91) u93 93),(R u108 Z2472 108),Z3684⟩,⟨(R (R Z559 u79 79) u91 91),Z1545,Z2768,Z3840⟩,⟨(R (R u15 Z747 15) u31 31),(R u102 Z1955 102),(R (R Z3016 u106 106) u114 114),Z3939⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3445,(R Z4062 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),(R Z2324 u111 111),Z3525⟩,⟨Z391,Z1337,(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u15 Z619 15),Z1763,Z2878,Z3878⟩,⟨(R u96 Z819 96),Z2021,Z3195,(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),(R u102 Z2357 102),Z3578⟩,⟨(R u65 Z440 65),(R u96 Z1432 96),Z2665,Z3787⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z3904⟩,⟨(R u82 Z901 82),Z2065,(R u63 Z3235 63),Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1226 96),(R u63 Z2396 63),Z3637⟩,⟨Z512,Z1507,(R (R Z2724 u55 55) u61 61),Z3816⟩,⟨Z714,Z1894,Z2972,(R Z3924 u93 93)⟩,⟨(R (R Z965 u87 87) u91 91),(R (R Z2115 u97 97) u106 106),Z3333,(R Z4031 u87 87)⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1290 18),Z2488,Z3690⟩,⟨Z565,(R u96 (R u95 Z1634 95) 96),(R u102 Z2782 102),Z3848⟩,⟨Z777,(R Z1979 u55 55),Z3086,(R Z3945 u93 93)⟩,⟨(R u82 Z1011 82),(R u108 Z2268 108),Z3458,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),Z2329,Z3540⟩,⟨Z403,(R u27 Z1355 27),Z2623,Z3759⟩,⟨Z624,Z1768,(R Z2883 u55 55),Z3883⟩,⟨(R u96 Z823 96),(R Z2032 u38 38),(R Z3199 u61 61),Z3996⟩⟩,⟨⟨⟨Z194,Z4133,Z194,Z194⟩,Z1182,(R u102 Z2364 102),Z3593⟩,⟨(R u65 Z447 65),(R u96 Z1439 96),Z2678,Z3793⟩,⟨(R (R Z668 u79 79) u93 93),Z1868,Z2946,Z3909⟩,⟨(R u82 Z907 82),Z2077,(R u63 Z3267 63),Z4015⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,(R u27 Z1236 27),(R u63 (R u15 Z2402 15) 63),Z3651⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1521 u32 32),(R (R Z2748 u119 119) u125 125),Z3828⟩,⟨Z719,(R u102 (R u98 Z1937 98) 102),Z2990,Z3930⟩,⟨(R u18 Z972 18),Z2170,Z3341,(R Z4053 u93 93)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u18 Z1303 18),Z2513,Z3704⟩,⟨(R Z590 u44 44),(R u96 (R u95 Z1640 95) 96),(R u102 Z2789 102),Z3859⟩,⟨(R u15 Z782 15),Z1985,(R (R Z3095 u44 44) u59 59),Z3951⟩,⟨Z1025,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3464,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
