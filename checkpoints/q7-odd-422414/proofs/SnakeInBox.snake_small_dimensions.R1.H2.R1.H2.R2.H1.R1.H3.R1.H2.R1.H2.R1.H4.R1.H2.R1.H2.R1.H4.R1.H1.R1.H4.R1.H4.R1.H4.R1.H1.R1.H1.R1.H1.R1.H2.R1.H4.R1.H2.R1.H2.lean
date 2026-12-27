import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2574600 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456051843126) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 7181262859) (lf 16712114409)) (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 14564368595) (lf 3424567)) (node (lf 30238650327047) (lf 12416622741) (lf 15101264080) (lf 3539313)) (node (lf 103364630364308) (lf 1548461) (lf 16175177901) (lf 15369207836))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 7046897705) (lf 15906480269) (lf 3187075)) (node (lf 783705509597364358) (lf 62125695688721) (lf 972895731106496662) (lf 3260741)) (node (lf 118209782210711) (lf 1515577) (lf 2007269) (lf 3219847)) (node (lf 35736342749213) (lf 106115490054320) (lf 1085497268139327664) (lf 15369224222))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745468587) (lf 62128917192781) (lf 3522833)) (node (lf 1812127763) (lf 106114751733905) (lf 123709622509769) (lf 3473751)) (node (lf 972878684850667656) (lf 136901614297257) (lf 66528037642281) (lf 117657408552976)) (node (lf 53330676293657) (lf 1679555) (lf 16309313747) (lf 15033172003))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 12470512450370236071954) (lf 3326245)) (node (lf 29139004497941) (lf 16308953267) (lf 9150593986187843141784) (lf 3424615)) (node (lf 10671579275) (lf 12617924778) (lf 7181459531) (lf 123155503644696)) (node (lf 1417385) (lf 1646665) (lf 2040039) (lf 117659421818926)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15772246155) (lf 136905641238745)) (node (lf 2080497675) (lf 96768768688294) (lf 14564368533) (lf 3277117)) (node (lf 100615582834835) (lf 16443154581) (lf 1859683) (lf 3277173)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 1657386792527921232) (lf 133051376877596))) (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 183623811121166) (lf 3293443)) (node (lf 97316511015053) (lf 106114751783085) (lf 53332287348809) (lf 3162443)) (node (lf 1253401) (lf 35737953558553) (lf 1612345848116068390) (lf 3342715)) (node (lf 53328528793625) (lf 12953518256) (lf 7852679219) (lf 133051511095326))) (node (node (node (lf 110510650499207) (lf 128657222615126) (lf 110510650499207) (lf 110510650499207)) (lf 11745452171) (lf 123709085556881) (lf 3244315)) (node (lf 5570453523) (lf 7084346957107568115856) (lf 119311441666201) (lf 3244381)) (node (lf 17044376608779) (lf 136902151184553) (lf 132506789404873) (lf 131951059927056)) (node (lf 417827) (lf 1745101) (lf 2007157) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 14295916691) (lf 3162411)) (node (lf 117108257235091) (lf 3825639475) (lf 1654938) (lf 3178857)) (node (lf 1269899) (lf 11946770586) (lf 129758144512202) (lf 131951596797976)) (node (lf 1876141) (lf 7047094345) (lf 1990871) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 123158187999296) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 7315497035) (lf 25368084586)) (node (lf 87420906365067) (lf 1450033) (lf 1540279456911474758) (lf 3440961)) (node (lf 118208171548823) (lf 1396146674501828646) (lf 8929278099347788546210) (lf 3375481)) (node (lf 87421510402190) (lf 12684992669) (lf 132507057856721) (lf 95668115193886))) (node (node (node (lf 10134560903) (lf 15704342595) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 7583965261) (lf 3482023)) (node (lf 792713258540826760) (lf 97318524493969) (lf 66526426882073) (lf 3440975)) (node (lf 101715094462613) (lf 66524816023593) (lf 15504007335) (lf 85771570872336)) (node (lf 18143888220177) (lf 680003) (lf 7718199347) (lf 12214255651))) (node (node (node (lf 110511187435657) (lf 15033213024) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 132505178546321) (lf 3473695)) (node (lf 14161191059) (lf 8855301943827363070096) (lf 136903762026649) (lf 3473761)) (node (lf 10671595675) (lf 9150449853405433594008) (lf 132506789159081) (lf 86871619387416)) (node (lf 1466531) (lf 5839069255) (lf 16712114419) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 131956831289446) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 8929188018558074372242) (lf 3457327)) (node (lf 954862087250813074) (lf 4094074901) (lf 53332555702301) (lf 3244397)) (node (lf 51129237069837) (lf 1423171020843745308) (lf 1941613) (lf 10940022812)) (node (lf 56628003282983) (lf 14027399367) (lf 1761463) (lf 136351119769646)))) (node (node (node (node (lf 873787397950750854) (lf 128655746220096) (lf 873787397950750854) (lf 873787397950750854)) (lf 2751782921) (lf 14027432139) (lf 1999036)) (node (lf 96217938927759) (lf 35737416622121) (lf 14564384979) (lf 3547567)) (node (lf 100615985488019) (lf 12416639155) (lf 958565) (lf 3506553)) (node (lf 10671538318) (lf 1441187618913452064) (lf 132506990739664) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 16241279043) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 5436416017) (lf 3293449)) (node (lf 936845489248256136) (lf 132503030849681) (lf 103972048106303450790821912) (lf 3293523)) (node (lf 828746454143238280) (lf 106115288719529) (lf 62129454243881) (lf 100065222246416)) (node (lf 53328528777233) (lf 1728707) (lf 16443662547) (lf 1335363))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 1080978823225868432) (lf 3195173)) (node (lf 12013756563) (lf 12282405043) (lf 136903761928345) (lf 3162467)) (node (lf 10537361547) (lf 12685041819) (lf 1925227) (lf 105563317338136)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 16712114357) (lf 100067235512366))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 6241853525) (lf 3309875)) (node (lf 47830836387863) (lf 12685058227) (lf 1585320401323098192) (lf 3441009)) (node (lf 103914386186381) (lf 1581245) (lf 132507057873069) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 1693419988130267224) (lf 117659958689846))))) (node (node (node (node (node (lf 155659) (lf 128655075131446) (lf 155659) (lf 155659)) (lf 100616656707719) (lf 12175328511995280900106) (lf 16712114393)) (node (lf 25840603766799) (lf 97318524510351) (lf 16443416787) (lf 3473719)) (node (lf 47830836371463) (lf 16443187381) (lf 1843416) (lf 3359091)) (node (lf 103364630364300) (lf 1548445) (lf 15906480301) (lf 126454307012636))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 7046766601) (lf 5436399631) (lf 3195139)) (node (lf 783713206178758790) (lf 62126769446957) (lf 1777753) (lf 3293509)) (node (lf 118209782145159) (lf 35737953558581) (lf 1892455) (lf 3244411)) (node (lf 53328528793629) (lf 106115490054320) (lf 1990771) (lf 126454441230366))) (node (node (node (lf 9740205152083657170950) (lf 14362124374) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361732267) (lf 53331750395921) (lf 3326229)) (node (lf 3422740499) (lf 132504104607913) (lf 136904298930391) (lf 3490135)) (node (lf 972878684850651272) (lf 106115288703129) (lf 108807456308923179341512744) (lf 123154966773776)) (node (lf 53330676293649) (lf 1679561) (lf 16309313715) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 15705350250) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 14430150867) (lf 3162407)) (node (lf 46731190542357) (lf 16308920467) (lf 14161633435) (lf 3457383)) (node (lf 10671579275) (lf 12617924762) (lf 7181262891) (lf 15369175064)) (node (lf 1482921) (lf 5973286983) (lf 2040023) (lf 123156980039726)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 1053954476615417994) (lf 136905641107641)) (node (lf 3154239499) (lf 96768768688270) (lf 16443416725) (lf 3350935)) (node (lf 118207768879251) (lf 1499191) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 1288047087694594062) (lf 12953559213) (lf 1657386792527921200) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 1876163) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 183623408467982) (lf 3326211)) (node (lf 114908697059469) (lf 97318524526737) (lf 66526963769431) (lf 3293515)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 1612345298024710182) (lf 3416479)) (node (lf 35736342749201) (lf 1597507) (lf 64329148424243) (lf 136350046027806))) (node (node (node (lf 92919001325703) (lf 131955757547606) (lf 92919001325703) (lf 92919001325703)) (lf 15772016811) (lf 132505178579089) (lf 3391773)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 136903762043033) (lf 3318163)) (node (lf 1270030489893355530) (lf 136902151184537) (lf 132506789404841) (lf 133050571571216)) (node (lf 811043) (lf 1876173) (lf 66528306159701) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 16309215443) (lf 3309867)) (node (lf 99516339626131) (lf 4094074931) (lf 14094516378) (lf 3211625)) (node (lf 1286173) (lf 1548349) (lf 129758144512170) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 7047159881) (lf 1990839) (lf 128654538260526)))) (node (node (node (node (lf 1597579) (lf 12885729344) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 6241787981) (lf 16443613373)) (node (lf 96216999387275) (lf 35737416622125) (lf 1540279456911474710) (lf 3473729)) (node (lf 100615582834823) (lf 1396146674501828630) (lf 827491) (lf 3424633)) (node (lf 87421510402190) (lf 1581121) (lf 132507057856689) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 15705071722) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 5436448785) (lf 3514795)) (node (lf 936828446616682632) (lf 132503030849705) (lf 66526963769429) (lf 3457359)) (node (lf 119307280507029) (lf 66524816023577) (lf 1044962122311188646) (lf 86871082516496)) (node (lf 35736342732825) (lf 811075) (lf 63228563054643) (lf 12215148598))) (node (node (node (lf 110512261243017) (lf 15369764960) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 132506252353681) (lf 3490079)) (node (lf 10403111059) (lf 1466419) (lf 136904298930377) (lf 3490145)) (node (lf 10671595675) (lf 9150418326558640242840) (lf 136904835670185) (lf 10939990040)) (node (lf 1859747) (lf 6912925767) (lf 16443662549) (lf 16241680498))) (node (node (node (lf 24740957888523) (lf 133056342933606) (lf 24740957888523) (lf 24740957888523)) (lf 15906349229) (lf 1744981) (lf 3506479)) (node (lf 954862087519248530) (lf 7852236853) (lf 1567303803253391388) (lf 3342701)) (node (lf 85835946946058649289785356) (lf 12953559221) (lf 13429720636300764741676) (lf 95667980976156)) (node (lf 30239724199943) (lf 14564335817) (lf 1117025763931635894) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 15906480331) (lf 1933500)) (node (lf 96217938911371) (lf 62125695688745) (lf 14564384967) (lf 3178821)) (node (lf 118208171532435) (lf 100617327796375) (lf 1876195) (lf 3539321)) (node (lf 87421510402190) (lf 1441187618913386528) (lf 132506990739632) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 16241942642) (lf 11208417415) (lf 11208417415)) (lf 58827026571307) (lf 7584096337) (lf 3326217)) (node (lf 936845489248239752) (lf 106114751766673) (lf 123709622509781) (lf 3342675)) (node (lf 972861642219094152) (lf 106115288719513) (lf 66527500755017) (lf 105562780467216)) (node (lf 53330676293661) (lf 1859779) (lf 16443662515) (lf 1597603))) (node (node (node (lf 2885804043) (lf 133055940280416) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 1728595) (lf 3227941)) (node (lf 14161240211) (lf 12148170899) (lf 9150593986187843240136) (lf 3228003)) (node (lf 1286299) (lf 12684976283) (lf 7315742819) (lf 10201096216)) (node (lf 1384611) (lf 127007083520135) (lf 16443416757) (lf 105564793733166))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 7852466261) (lf 3326259)) (node (lf 47832447000599) (lf 12148170901) (lf 1585320401323098144) (lf 3457393)) (node (lf 103914386137229) (lf 12685058205) (lf 15906726093) (lf 13087506460)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 1693419988130267192) (lf 123157516910646))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 15772262603) (lf 16712114361)) (node (lf 2080514063) (lf 97318524477583) (lf 14295916693) (lf 3506487)) (node (lf 47832447049751) (lf 12685058197) (lf 1843408) (lf 3178869)) (node (lf 103364630315148) (lf 106115557138589) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 183623811153990) (lf 3227907)) (node (lf 82209907429036952849072140) (lf 62126769446953) (lf 53332287348821) (lf 3342661)) (node (lf 7896026202252887867526) (lf 66524279136309) (lf 1612345848116297798) (lf 3277179)) (node (lf 18144022437905) (lf 12953551032) (lf 7852679267) (lf 128653464518686))) (node (node (node (lf 84122371432583) (lf 15369683030) (lf 84122371432583) (lf 84122371432583)) (lf 11611234443) (lf 62128917192721) (lf 3490073)) (node (lf 5570224147) (lf 132503030800529) (lf 123709622509721) (lf 3539287)) (node (lf 1269787) (lf 136902151184565) (lf 108807751456828358694338600) (lf 126453501706256)) (node (lf 319523) (lf 1745097) (lf 16309182643) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 16107044965) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 118211795902611) (lf 3211559)) (node (lf 10182981059645284720658) (lf 8929043885775664726162) (lf 1720522) (lf 3506535)) (node (lf 1302683) (lf 12617859226) (lf 130307900137643) (lf 126454038577176)) (node (lf 1876137) (lf 7047028807) (lf 2039991) (lf 11677769774)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 1679437) (lf 1121530463204868280)) (node (lf 2080497671) (lf 96768768655502) (lf 1761367) (lf 3375425)) (node (lf 87421443301511) (lf 31339772698647) (lf 8634112179769926238370) (lf 3342709)) (node (lf 1288047087694561294) (lf 12953559197) (lf 1657386792527724592) (lf 10603487262))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 1712209) (lf 3350935)) (node (lf 97316510998665) (lf 132503030849709) (lf 53332287348761) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 66524279136281) (lf 15638257891) (lf 3383707)) (node (lf 53328528793617) (lf 581699) (lf 7718330451) (lf 11677319203))) (node (node (node (lf 110511187370119) (lf 133055269191766) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 132506252353737) (lf 3359007)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 136904298930389) (lf 3375457)) (node (lf 87421711769747) (lf 136901614182553) (lf 136905372803273) (lf 136349106503696)) (node (lf 1368227) (lf 1026937276964864194) (lf 66528306159669) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 14430134419) (lf 3359023)) (node (lf 99516339658901) (lf 7852171315) (lf 14094516378) (lf 3309929)) (node (lf 15944730714125) (lf 35738221977629) (lf 129758144315562) (lf 136349643374616)) (node (lf 1368103) (lf 5973286921) (lf 1892567) (lf 131953073193006)))) (node (node (node (node (lf 1335443) (lf 15369502784) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 7315628109) (lf 1999084)) (node (lf 87420906365063) (lf 26941189365777) (lf 1540279456911376406) (lf 3506497)) (node (lf 118207768879239) (lf 1396146674501730326) (lf 860261) (lf 3449251)) (node (lf 10671571094) (lf 35738222010417) (lf 132507057660081) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 6510223433) (lf 3547567)) (node (lf 7674638247921714299016) (lf 106114751783057) (lf 66526963769417) (lf 3490127)) (node (lf 119307280490633) (lf 106115288719541) (lf 1908841) (lf 10939924496)) (node (lf 53328528777241) (lf 1630403) (lf 13651113095330339110962) (lf 12885426211))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 1080987069898653896) (lf 3522847)) (node (lf 12013723795) (lf 63225610018867) (lf 123709622395033) (lf 3514795)) (node (lf 10537361555) (lf 9150449853405433495704) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 368681) (lf 5839052807) (lf 16443662517) (lf 16643981347))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 6241820755) (lf 3522863)) (node (lf 1237015) (lf 93091568025198314593337364) (lf 1843297) (lf 3285391)) (node (lf 86322065875085) (lf 12953559213) (lf 16175177963) (lf 100066027552796)) (node (lf 56628540203047) (lf 15638077641) (lf 2039929) (lf 12214362166)))) (node (node (node (node (lf 1006706695) (lf 133053792796736) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 15906513101) (lf 16376496316)) (node (lf 96217938911367) (lf 35737416622097) (lf 14430134471) (lf 3195205)) (node (lf 100615985488007) (lf 12282388631) (lf 1908965) (lf 3162491)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 132506990543024) (lf 123155906297886))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 58827026554891) (lf 6510223377) (lf 3457297)) (node (lf 1204243) (lf 132504104607917) (lf 136903762043093) (lf 3359063)) (node (lf 972878684850667668) (lf 136902151184567) (lf 66527500754985) (lf 9664225296)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 134706483716307) (lf 14362001443))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 63227757764691) (lf 3260709)) (node (lf 14161436819) (lf 16308936883) (lf 9150593986187843240088) (lf 3309923)) (node (lf 10671579283) (lf 12013887643) (lf 7315742795) (lf 13087473688)) (node (lf 1417379) (lf 963880284776317062) (lf 9150688575524852891828) (lf 11677491246))) (node (node (node (lf 918828891648401546) (lf 133057014022256) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 7852499029) (lf 3424565)) (node (lf 30238650327059) (lf 16443154611) (lf 1585320401323032608) (lf 3482023)) (node (lf 846763051944411276) (lf 1548469) (lf 15906726061) (lf 117658213859356)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 1693419988130136120) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 13758980235) (lf 16712016057)) (node (lf 3154255887) (lf 792729753094504590) (lf 16443449557) (lf 3522871)) (node (lf 87421443301523) (lf 16443220149) (lf 15101264080) (lf 3195253)) (node (lf 1302559) (lf 12953559221) (lf 1974385) (lf 131951865233436))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 183623811153934) (lf 3285391)) (node (lf 82209907429036952849072136) (lf 62126769446929) (lf 66526426882133) (lf 3162439)) (node (lf 7896026205551422750854) (lf 35737953558569) (lf 1612345848116297766) (lf 3309947)) (node (lf 35736342749209) (lf 12953551024) (lf 7852679251) (lf 131951999451166))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 15772000427) (lf 132506252353741) (lf 3522841)) (node (lf 3422773267) (lf 132504104607889) (lf 136903762043081) (lf 3211609)) (node (lf 17044376608787) (lf 106115288604825) (lf 108807751488355205353373736) (lf 128652524994576)) (node (lf 352291) (lf 1876169) (lf 1099011914909499570) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 16108003440) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 16309199059) (lf 3309863)) (node (lf 86321931657363) (lf 1482805) (lf 1720474) (lf 3539303)) (node (lf 1269907) (lf 103366039781530) (lf 129207851638955) (lf 128653061865496)) (node (lf 1482925) (lf 4899528713) (lf 1990887) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 6241755211) (lf 942187)) (node (lf 3154370575) (lf 96218677297294) (lf 48934106488855) (lf 3408193)) (node (lf 100615985504407) (lf 30239992635415) (lf 8929260084949279064226) (lf 3252619)) (node (lf 1288046537603203086) (lf 12685058205) (lf 1657386792259289136) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 6510223437) (lf 3449251)) (node (lf 114910844559501) (lf 106114751783081) (lf 66526426882121) (lf 3359055)) (node (lf 84122774184073) (lf 66524816023605) (lf 128108608643239) (lf 83572547584016)) (node (lf 53330676293663) (lf 614467) (lf 7718330419) (lf 11678277678))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 15771984011) (lf 123709085524113) (lf 3440927)) (node (lf 12013707411) (lf 8855301943827497287824) (lf 123709622493337) (lf 3440993)) (node (lf 87421711769739) (lf 9150449853405433594024) (lf 136905372803241) (lf 85772107743256)) (node (lf 1400995) (lf 1630279) (lf 13724904574675183108148) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 128658296356966) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 16309182611) (lf 3440943)) (node (lf 117108525703317) (lf 4094107701) (lf 53332555767837) (lf 3342697)) (node (lf 33537051025421) (lf 35738221912093) (lf 129207784521898) (lf 86871887822876)) (node (lf 30239724216359) (lf 7047028745) (lf 1892535) (lf 133052584837166)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 7315496973) (lf 16376496316)) (node (lf 96216999387271) (lf 62125695688749) (lf 1540278906820018198) (lf 3522881)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 893029) (lf 3473785)) (node (lf 10671571086) (lf 1441187618913452080) (lf 132506789224625) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 7583965257) (lf 3178761)) (node (lf 936845489248256140) (lf 132504104607919) (lf 66526963769369) (lf 3539279)) (node (lf 119309428007061) (lf 101717107974297) (lf 66528037642343) (lf 95667175669776)) (node (lf 35736342732817) (lf 1663171) (lf 16443662563) (lf 12886237248))) (node (node (node (lf 1812045835) (lf 128657893703776) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 1008921229187940496) (lf 3178789)) (node (lf 14161207443) (lf 11289920812058490978322) (lf 136904298930329) (lf 3539297)) (node (lf 10537361547) (lf 12685041835) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 434217) (lf 98531217821732469624815622) (lf 16712114389) (lf 16644333688))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 7852433491) (lf 3277107)) (node (lf 30238650343447) (lf 12416622771) (lf 53332555800609) (lf 3375473)) (node (lf 103914386186389) (lf 12953559197) (lf 132507057873101) (lf 105563585773596)) (node (lf 56628003266567) (lf 14027399305) (lf 66527500640313) (lf 13087719478)))) (node (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (lf 3825541129) (lf 14027432077) (lf 3162371)) (node (lf 711647915559436422) (lf 62126769446959) (lf 14430134423) (lf 3227973)) (node (lf 118208171532423) (lf 828762948696850582) (lf 1941733) (lf 3187075)) (node (lf 18144022470673) (lf 106115557171377) (lf 132506722107568) (lf 10604027934))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 10994736873683535806474) (lf 7583965201) (lf 3490065)) (node (lf 3422724115) (lf 132503030833297) (lf 119311441764505) (lf 3424599)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 66528037642313) (lf 13087408144)) (node (lf 53328528744465) (lf 1646787) (lf 134706483585203) (lf 14362632278))) (node (node (node (lf 2885902347) (lf 15435874405) (lf 2885902347) (lf 2885902347)) (lf 4094009357) (lf 63227757748243) (lf 3309861)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 9150562459341049888920) (lf 3359079)) (node (lf 10671579283) (lf 103366039781530) (lf 7315742763) (lf 117657945423896)) (node (lf 1482915) (lf 1035937878814244998) (lf 2040051) (lf 13087653934))) (node (node (node (lf 918828892453707914) (lf 136355548954736) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 7852433429) (lf 3359031)) (node (lf 47830836371475) (lf 12685090997) (lf 1585320401054597152) (lf 3506545)) (node (lf 86321998758028) (lf 12684992669) (lf 16175177933) (lf 123155772080156)) (node (lf 96218610196615) (lf 1663051) (lf 1693419987324829752) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6a441c5170ae5 0x1cea442c2a1054e 0x22164428737053e 0xf32443c43b0849) (w 0x22142c7488987e6 0x2236041827c9117 0x1932447c72d0dbd 0x2246346864d8e5a)) (q (w 0x1c5433748938312 0x215429b885c912b 0x226625b8764912f 0x1cb4346489b8a6e) (w 0x216425b8768913b 0x18d434b489f90fe 0x1b8438a864e8d2f 0x21d444c88549143))) (q (q (w 0xe7431986949133 0x1c5438948a38ca6 0x17ec453c691114b 0x1c5437c48a9873a) (w 0x13241e648ab8e26 0x22b6396866c8993 0x22be0c6864d0e21 0x22c638987150d9d)) (q (w 0x22d62fe88b389fe 0x17e245bc1af09fd 0x193436648b98a6e 0x1c4245ec18d1177) (w 0x1c4c2fe48bf8e5a 0x223c38848c18c5e 0x231631886e29187 0x19fa336c89d0cd9)))) (q (q (q (w 0x1064444489d917e 0x22fe39686f69113 0x1bc232ac6350ca9 0x15cc32d88c78e1e) (w 0x15cc463869e9193 0x1b5431f4573877a 0xa3a463c6ff0c7f 0x7d413d48cb8496)) (q (w 0x233e2de8568919b 0xe72468c8ad0ded 0x1bf432848d3853e 0x14dc44548d58ce2) (w 0x6bc0d587429117 0x13fc2fb858e91af 0x1a3436686f7073a 0x744171801891b3))) (q (q (w 0x2376090819a91b7 0x1b7a46fc32b0621 0x23540c546df917e 0x6a407b818c91c3) (w 0x23962ba859891c7 0x140c28284811111 0x15a2473c4e909ce 0x22440c648e98aea)) (q (w 0xd0c0f548eb8736 0x23be1c1836291db 0x652478c1110331 0x1efc00c48f38222) (w 0x26c00c48f59046 0x23de3ec87f70f66 0x1b4a47cc38d0f29 0x23f634a88fb8daa))))) (q (q (q (q (w 0xea247fc6fd0d65 0x1b5435a49018586 0x1a02481c6730d6b 0xe340c2462f8c5e) (w 0x20343db8018920b 0x1f0c41380188f6f 0xef431686a48f87 0x9bc1d349078cc2)) (q (w 0x23b2484c38b0c36 0x12fc26448ed868e 0x19c631886708993 0x1392485c69304fe) (w 0x19fa486c3b70772 0x229c2fe467f8e5a 0x244633f868c921f 0x18cc3424913862a))) (q (q (w 0x245e3298315122b 0x246628f85210c29 0x193c35fc7150d7d 0x1af248ec4951237) (w 0x2486388891f8e5a 0x1c02491c62f0c9d 0xc5a492c58f0c6a 0x6248ac653122a)) (q (w 0x19d2493c7f70f66 0x1afc35846358c6a 0xe2c15483a69253 0x1fe4195884e9257) (w 0x12ac404492d901e 0x1b32497c7fb0ff2 0x18cc3294931923e 0x2044195885c8c67)))) (q (q (q (w 0xabc0f546538ff6 0x21143df87e106e6 0x58400c493384d6 0xb5c3138676926b) (w 0x1efc0f546278cba 0x1a6c1de4677908a 0x73c0e88360926f 0x147c29086169273)) (q (w 0x23b649c88ed1277 0x18b60ec862d0cc1 0x65a330c0d709cd 0x41c0ca49398136) (w 0x24d249fc15d127b 0xd8a3dfc7bf1046 0xde41d2493586f2 0x1ecc49f80189283))) (q (q (w 0x23f41cd47b38fee 0x25160b2819a9287 0x66a4a3c24b0511 0x15b24a4c1610136) (w 0xadc1d1494b8496 0x232646481d8929b 0x6524a7c90b0735 0x1cb4357495182be)) (q (w 0x10a44aac6cd12a7 0x256647f865092af 0x2314360495b8852 0x1a0644a868092bb) (w 0xe2c44ac2bd074d 0x1e444ad818c92bf 0x258648e818c92b7 0x624b1c8a30319)))))) (q (q (q (q (q (w 0x3ca3d7c7af0fbe 0x924145496585f6 0x9fc46a818c92cf 0x83e0e6820e92d3) (w 0x16742cd83f50aa9 0xdcc16c836092d7 0xfcc1fc859e92db 0x25c631886fa92df)) (q (w 0x25ce3f084ab0fe1 0xd461aa81e306a1 0xd560f081e706a5 0x162a4bac29d0739) (w 0x1cb4381497791a2 0x25e611682c88e07 0x25ee1da83b90941 0xd824bec4630799))) (q (q (w 0x260611c897f85a6 0x21ca4c1c23507f9 0x21324c2c5ed0bd2 0x26164c288470bce) (w 0x261e17b82ff06c5 0xa024c4c22d0ced 0x1c7c30f46818d02 0x76400286571317)) (q (w 0x8ee11d823d131b 0x17f211ec5350bf5 0x1224079498f896e 0x21d42f6884e9323) (w 0x17842f188469327 0xe6a4c9c993132b 0x178c42649978d1a 0x17a442749998bbe)))) (q (q (q (w 0x26764cc88811337 0x267e3fc85eb1099 0x267c2f885e9100d 0x9f4336839a933f) (w 0x188430f80049343 0xc5444e85fe8c3f 0x22761b583988c43 0x268e0e681cf051d)) (q (w 0x2696194832b0ed9 0x1f6a106c1cd0419 0x139a4d3c7d90656 0xcb42fe49a982ca) (w 0x263e196898e9357 0x14aa4d6c0f50335 0x146c28749af83ea 0x18c434149b183a6))) (q (q (w 0x1b4037856e9367 0x26de2b8856a936b 0x1ac2b749b98472 0x234413f49bb80d2) (w 0x26fe195839c937b 0x1aba4e0c5750ad5 0x18c434946af917e 0xdac30c46318df6)) (q (w 0x15d430a46fb8b92 0x270e1958794917f 0x27162f285e30ff1 0x271e2f085df0a1d) (w 0x27262f585ef0a1d 0x13b24bbc97704f9 0x6524e5c16708da 0x121c2ee49cd81ae))))) (q (q (q (q (w 0x27464888312939f 0xbf430c49d38732 0x275e2e4861893ab 0x18524ecc16709cd) (w 0xa2a4edc61b060e 0xa2a4eec26704d6 0xec10849df844a 0x2786145828f044a)) (q (w 0x1772371c9b30dc5 0x26ce30d8615060e 0x13924f1c5c90c2d 0x16e430a49e588ce) (w 0x27941e6841d09ca 0x27a6241847093cf 0x2c24f5c3390745 0x16542c249ed8582))) (q (q (w 0x27c6158828c93df 0xdac4f9c5710c35 0x27de2a4859893eb 0x13b2468c8d104f9) (w 0x17f24fcc3b70772 0x14d429249fb8b92 0x1aa638f86a893fb 0x18624ffc89d06c5)) (q (w 0xa743a44a0186f2 0x9dc14f8a038fda 0x280e4428a02940b 0x207a503c91f0ded) (w 0x11ac2764a09865a 0x1b8638a86e09417 0x1552506c1e705a1 0x283e2cc859d0462)))) (q (q (q (w 0xf32508c4870799 0xf321fdc48707f6 0xf32509c4bb0982 0x1c444fd44d389a6) (w 0x285625885fc93f7 0xb3616781e10599 0xda2167c535046d 0x1b8c18a4a1785a6)) (q (w 0x93414746e38a52 0x2346468858c9433 0x6233ac9250ce9 0xe9a3a9c75d0ea6) (w 0x1a6a492c3a905fe 0x1a6e1de80051316 0xd4a0edc1db0031 0xd4e1d383a5045a))) (q (q (w 0xf324c5c44d0799 0x2440cb4a1b87ea 0xf2426f8502943b 0xb841b44a1f8786) (w 0x241e48381d89443 0x288e28283f30a05 0x1852512c36b0c35 0x146c2864a27890e)) (q (w 0x250e4a184fa8a1b 0x1bfa514c44509fd 0x10142744a2b8daa 0x28be25684fa945b) (w 0xc4c518c9110739 0x28d604187389467 0x16a4313c62703b1 0x246c2494a3785da))))))) (q (q (q (q (q (q (w 0x3e40c44a398312 0x28f622485049477 0x143e2f485ed0a1d 0x139c272806f0815) (w 0xc4c491818c80df 0xbf42df85dc947f 0x243e48783989483 0x166a521c16506c5)) (q (w 0x24c427f4a458586 0x133c1e64931892a 0x13342694a4789aa 0x262e223898a89a7) (w 0x292617e830706c1 0x62c45dc8bb09fd 0x17fa525c085087a 0x22ce29b84b71166))) (q (q (w 0x1d3a526c3b712f9 0xa3a527c72f033e 0x15ec2b449df93be 0x1b4e51586d294a3) (w 0x65a515c43b0b19 0x10ec27e4a5382a6 0x295e204856e94ab 0x109252cc0910321)) (q (w 0xc4a52dc4ff12aa 0x22ec0c44a5d9246 0x298621d858894bf 0x41448ec91d0311) (w 0x29961278a2094c7 0xea2533c43509fd 0x8941074a698582 0x29b60d1877294d7)))) (q (q (q (w 0x1dca537c38d0749 0x1a941de4a718706 0x29ce02281388d4b 0x5140ad8a6d0311) (w 0x3ec0e0893094db 0x162436f852494eb 0x1b0a36fc5370876 0x22ac2c446c38daa)) (q (w 0x1fa43f685371172 0x1a1e34c868694ef 0x29de3f6843b14ed 0x10ec44386af0b11) (w 0x29ee216850494f3 0x1af439686f70b12 0x1cb625185028d7b 0x1af608286bd0929))) (q (q (w 0x1af453ec1650f21 0x29e43f184e70e5a 0x1f642b887ed0a6e 0xf4c2ef87f10bd6) (w 0xe8a35ec5e90fc2 0x15d435e4a7f8586 0x179c3f489e507fe 0x279620d84e48d7b)) (q (w 0x1f9c3ef86bd079a 0x162450384908d7b 0x281e4b9843b07a6 0x622540c3d30921) (w 0x10742804a83820a 0x2a1e23383cc950b 0x2a1a544c5370a49 0x1a7c1de4a8b8aee))))) (q (q (q (q (w 0x1f842b88a068d3f 0x1fa43f887ed0a6e 0x281c28187e2940f 0x1f9c2bd83cd0902) (w 0x179c35e845b0fbe 0x1af454585df0bd2 0x185235ec7df0fce 0x10142724a078ba2)) (q (w 0x1a8e35183bc9517 0x17e2546c25d0ae5 0x19440c54a8f9162 0x10a4359c6b30dfa) (w 0x255c27f4a91810a 0x2a4e1cd87da92af 0x24c254ac16909d9 0xc4a54bc0f90352))) (q (q (w 0x2a243f64a99820a 0x229c1cc4a9b8fd2 0x174c30a4a9d8bfe 0x2a861bb8362953f) (w 0xf32551c6bd0c29 0x121c2814aa59516 0x2a8c3ef87e7154a 0x2a9e1e98886954b)) (q (w 0x22e438987150d62 0xf32389c3ff0b92 0x1fb450784190ba6 0x2a943f189730e26) (w 0x1f9c55185b70ad2 0x1f843f486bd0fbe 0x179c2f485df0fe2 0x2a8e49084908e27)))) (q (q (q (w 0x62a552c14506d1 0xca41ce4aa9810a 0x26c61dd89b09557 0x14324b2c0cf12c9) (w 0x14842ee450d83a6 0x14460e985108bbb 0xb921eec3b507b9 0x73c12842e583a2)) (q (w 0x11c61dc847084a3 0xf7a108c1cd0421 0x147c2c243b5876a 0x102e1db840a87bf) (w 0x155a2c2c3b71111 0x14742aa45578a3a 0x22261c98a028aab 0x27a21fdc52107f5))) (q (q (w 0x14844e749e98772 0x271e0e989c6939f 0x29024e4c1d31391 0x74c2874a038a42) (w 0x150e28a85428a1f 0xf5a2e7c5190b9d 0xebc20143d7875a 0x8fe0e3823e8807)) (q (w 0x151a2a2c5150a89 0x72416b45478a2a 0x11861d8846085af 0x7e20fdc1c503f5) (w 0x72c28541f9838a 0x142e28f89ee8397 0x23b24f7c09b1431 0x268c4f048ed86f2)))))) (q (q (q (q (q (w 0x278628c8a369347 0x29d211dc1c70475 0x18a40024a19895a 0x18ae31580048c53) (w 0x12311c6230009 0x195c0ec40058c4a 0x195e32c81d88c4b 0x76232cc65b03b1)) (q (w 0x197c0ec465b8cba 0xbd633e82f483b3 0xef232ec69d0779 0x1c8c30843bd8d42) (w 0x19f639286108cbf 0x184234ec7270c21 0x1c7430846a18e52 0x192e395864a8c23))) (q (q (w 0x18f217ac71505e9 0x1b54322463d8dfa 0x190634c86408c8b 0x1b62323c6990c8d) (w 0x1c7c35346998e3e 0x198e38f86628d4f 0x1842334c71f0cd1 0x1c8438346118e3e)) (q (w 0x188e39086228dab 0x197232bc7210cad 0x1c3c36d465d8e42 0x1638780048db3) (w 0x1a7a32cc70f0cb1 0x1bd432d469f8e1e 0xef637a83bc8cb7 0x1aaa31cc6cb0c71)))) (q (q (q (w 0x1b2c35c46ab8d96 0x18a636586288d73 0x18ea351c6cb0d45 0x1a2c321463b8d16) (w 0x19ee345867a8c87 0x62315c68b0c55 0x77c00c41cd839a 0x74e0e9801883bf)) (q (w 0x620e7c1cf0031 0x77400c41d183a2 0x1a2e3dc801883bb 0x62365c78f0031) (w 0x1f4c00c46db8f8e 0x1bf63e780188deb 0x62383c7710031 0x1f2c00c470f8fae))) (q (q (w 0x6639a80188e2b 0x7aa005c00b03d5 0x540f540118022 0x7ae3dd81ea802b) (w 0x72e28983b30395 0x1442289c3bb0a19 0xeec4e345118a36 0x1c7e1dd89c88e3b)) (q (w 0x143a390c4831405 0xeec0e9450f8776 0x1a2e1d5868a83a7 0x142a0f5c82b03d5) (w 0x1e64365450b883a 0x1b6e41786da8d97 0x1bf237ac83b0de9 0x1dec38346fd906e))))) (q (q (q (q (w 0x1c3e41f870e8e0f 0x6238ac8330e29 0x7244f040198e7e 0x1c960d68a4a8e47) (w 0x1f9c3ef8a870e25 0x12bc25386a28e4f 0x1cae55188b88e53 0x170439ac4050ad1)) (q (w 0x1af638986bd0e4e 0x1ba1cac3950bf5 0x1f7c3f383cd08ce 0x2c0e846bd8d7a) (w 0x14f448347138022 0xd4092453b8a76 0x1dc603682508a7b 0xd8c3c7c26704a1))) (q (q (w 0x3c06d87b986d2 0x1f1e318858c8f77 0x18a433c47cb8736 0x17f449084928cf3) (w 0x1f4e39481d88f9f 0x279a3ebc57f141d 0x14143f387df0832 0x1acc21546bd8d7a)) (q (w 0x186413983de9057 0x40c07f862a905f 0x18c0bf4907831a 0xe9a490c14f032e) (w 0xccc54e49c78712 0x27864b8858c9393 0x60c065830501e1 0x942078c19502fe)))) (q (q (q (w 0x229c2ff49e780d2 0x14d4501c39d114f 0x28de2ce85990522 0x4400a800b0f5d) (w 0xd1c1a182bd1483 0x292e3f383a5074e 0x109a53ac43f0b19 0x21421f86b38d66)) (q (w 0x2a8e1bc861a950f 0x186c2e4836b121d 0x1dcc0a98790955b 0x139a557c1b3034e) (w 0x3e451c4ab188b6 0x2ad607a84969567 0x29023e7c0fb0f9d 0x2ade3f383450692))) (q (q (w 0x2ae62c486af0849 0x186255dc5710ad1 0x3ec2494abd8906 0x18542b88588957f) (w 0xf4c24886c112e2 0xdc0e64ac18a6e 0x1f3e19687ce9587 0x17f2376c6a30dd9)) (q (w 0x1c44562c3990df6 0x1b1448f8697158f 0x1bae37585429593 0x3dc3ec46578cae) (w 0x2b3604a81989597 0x2acc32785a71181 0x2b2424948c19476 0xc4c2d585fc959f)))))))) (q (q (q (q (q (q (q (w 0x2b4e30787ea95a3 0xccc55788c114f9 0x28043ed4a7d828a 0x1d5425184e714fa) (w 0x120426784870fc2 0x1f9c1e685030976 0x1af43f787f10fbe 0x2abe07a819894fb)) (q (w 0xf3453e84cd0a05 0x185253ec7df0fce 0x2b562eb882f905e 0x13a256bc14509cd) (w 0x2b6e1ff8ad9828a 0x139256ec5d70c29 0x166a56fc45b07fe 0x18c42c74ae18af2))) (q (q (w 0xc1c30d4631873a 0x2b9618385dc95c7 0x2b9e0ca813302fd 0x2b9630a8ae50c35) (w 0x9ac520c7e71481 0xa601483d695d3 0x2902575c08d0d35 0x2bb61c383a9068e)) (q (w 0x1ada577c26b0c35 0x2b92578c3990d2e 0xb1c1d34af3944e 0x1f6c39b8773071a) (w 0x2bd60e081bf036a 0x2902375c65d0dd5 0x166a57bc3470686 0x109257cc59d07ea)))) (q (q (q (w 0x10aa014c4270052 0xf561ea8495004a 0x2bee209840f0849 0x109402e80250c55) (w 0x2bb452540258852 0x6e43ed8737058e 0x292e57a87550376 0x31423080250d75)) (q (w 0x102a012c491092a 0xb0452040c58836 0x24241d283a9070e 0x6ec0dc87db0e6e) (w 0x1a7c36484f28d77 0x1a7e2bb873489e7 0x100a163c2c70751 0x176214842500ba))) (q (q (w 0x1aec3ed8af70ea9 0x2a3235dc1bb036a 0x14dc2c4858f082a 0x120c1ad84e68d93) (w 0x22fc572861b0ad6 0x1b243f687358aea 0x1fc43ee87e50ab2 0x1bba546c5231362)) (q (w 0x23f427d46ef8c5a 0xd6c30d4aed8732 0x2bde35d877295eb 0x1a940c580890c55) (w 0x1b5c07f83d10caa 0x6c27f8a5f14b6 0x1ebc27784f10346 0x5940b387730f22))))) (q (q (q (q (w 0xffc204814502b6 0x1f743f284e509ce 0x5940ca4afd8f5a 0x2c0620484e895ff) (w 0x169c45c4b0382d2 0x1b3c48f88a50922 0x176c5724b058d9a 0x176e2a582bf1482)) (q (w 0xde4583c8ed0749 0x2c2645b87db1212 0x1672585c2fd0bb9 0x15d445f88e50bb6) (w 0x10ec21e87ed0e6e 0xd43d745db885a 0x59449f8197032a 0x109a584cb090f22))) (q (q (w 0x13a40408b0d87fe 0x1e44587c1650336 0x1e42588c0f5020a 0x116c273816514da) (w 0x254c48f8b110926 0x2c4636b86cd0caa 0x1f3c3ed85c91401 0x2bf43aa845b0382)) (q (w 0x2c4427c84ff1612 0x169c2494b099606 0x1f642ed8b089623 0x25cc3f087f10bde) (w 0x176e3f7860f0fd6 0x15d450783c515c9 0x1f9c216843b0fda 0x2b042e4872a9613)))) (q (q (q (w 0x2c1427c8afd08b6 0x25cc3f887350fda 0x1f843f483d31362 0x183c3f585db1612) (w 0x1e3c1b445db8fde 0x1e3e32a81888e57 0x1caa560c3590c31 0x106c30a861b0b7e)) (q (w 0xd92395c40b09c6 0x16fc1b14afd86f2 0x179c2ed4b058c32 0x2c4e2db856a9613) (w 0x2ba258ac5710c29 0x186c57c85d50aa2 0x1fb42ba88bf11ca 0x1f62574c42d0876))) (q (q (w 0x1e440d185eb14c6 0x5140ad81650ee6 0x2c243f483d309ce 0x2c5e3f089730bb6) (w 0x9424884771171 0x1b3c4a9891f114a 0xf4c21d84f90d9a 0x2c6e0ad83629633)) (q (w 0x109258ec9fd11c9 0x28b41ff872715d2 0x22fa393c3d309d2 0x172467c575119e) (w 0x72c57d86dd0d56 0x1fb454d843b1632 0x1fac39384e3119e 0x23fc2d187ad0fba)))))) (q (q (q (q (q (w 0x116c24886c1118a 0xe62355c7e907a6 0x1dcc3ed89a71496 0xdac1c0838306f2) (w 0x1cac0388a2106ca 0x13a41ff8aa70fda 0x1b0447f86c50d2e 0x1c9e044869a8dbb)) (q (w 0x62c57d84ef086a 0x68c07f84fb09fe 0x1dcc3c8801b14da 0x5a40ad81650f5e) (w 0x1aac2ac86dd028a 0x11bc3d687dd0fca 0x1b0447f86c50caa 0x116c24886bf0d9e))) (q (q (w 0x176c3f887e907a6 0x1f845848973162e 0x1f9c28787348bb7 0x17c456587548d57) (w 0xf3c07a84a10992 0x1e440d18a5b14be 0x5941ff84050ee6 0x139c272814502b6)) (q (w 0x13fa36ec7e70fbe 0x186447d838315ee 0x29dc2c485c90dfe 0x10ec57285710afa) (w 0x1fc43f687e90a6e 0x10ec36e84630bda 0x183c3f586ab0fda 0x13f236ec5db0fde)))) (q (q (q (w 0x254c36886f7151a 0x12841e7842511fe 0x1e443d781a3022a 0x59c1ff87e90ee6) (w 0x13942f6815b02ca 0x1aac3f6843b09ce 0xbe4172472b9606 0xda4467c3650e6b)) (q (w 0x269e274856512e7 0x62c04484f10d35 0x68c27e44f789ee 0x29b43b980fd09ee) (w 0x1e444d3814502b6 0x23ec2f887d9161e 0x1bdc37f865512a6 0x1f942b885890e02))) (q (q (w 0x6c21d87ad0fba 0x183c3f58b030f5e 0x1fa429b8ae50fde 0x118c3d781150bda) (w 0x12dc3aa872b08da 0x1b7425184b50966 0x1fac58186ab0fda 0x176c3f887ef0c1e)) (q (w 0x1aae1ac861a89ef 0x13de2ed85e909ed 0x176e1f983f911c9 0x93c36ec15706c9) (w 0x13a406d84708e57 0xf242028a8b0f5f 0x292e4c58504934f 0x1eea53bc45b0921))))) (q (q (q (q (w 0x12ec28147bb81ba 0x2b9254dca4b151b 0x141453e841d0792 0x29f627b87e31446) (w 0x36c565c40b09d1 0x2ba60378471001e 0x1f8c53e8a230d79 0x32c07944f789ee)) (q (w 0xe62065c1410286 0x2244c646bd8df6 0x65422d8ab48df7 0xc841cc4a7d89ce) (w 0x29141488a92956b 0xf34520854d15f2 0x17641b5840504ce 0x186c2b4856b0bae))) (q (q (w 0x1f9c3ef8575117e 0x17435489369527 0x99c35d8a7080bb 0x1aee2ba861b0ad6) (w 0x10ec3f6854d11c9 0x1bb42a2454d885a 0x2bde2bf861494e3 0xf34584c483117d)) (q (w 0x1f7c21d854d0fda 0x1afc53e454d8fce 0x1f841e984250d62 0x13a41ff854d0bc6) (w 0x1fa40b28a2d09ce 0x183c3f584f70bc2 0x15363f187ef0f22 0x1e4622f80ff092d)))) (q (q (q (w 0x117421a842f0e4d 0x1e4424884250856 0xf32393c3d307aa 0xf3225ec4c7097a) (w 0x29f626c84d189a2 0x10ac252808915d5 0x10d41e987910e4e 0x1ab42014727885e)) (q (w 0x2bae2bb85988f23 0x2a4a3d7c7af09c9 0x1c9c21246bb8d76 0x1c9e1e986c30d6a) (w 0x186a528c40514a1 0x1862549c57d0702 0x2c5e2ec8b0f86fa 0x1c9a58cc5e109ed))) (q (q (w 0x1aec2b4869507fe 0x1eb43ee87e50aea 0x28643ec46bb89ee 0xd341a087db0eaa) (w 0x1fc05a4341956e 0x8c430c84550706 0x125a2a9c6010aa6 0x195435f8a6d1562)) (q (w 0xffc55386b70d62 0x154c30685d70f5e 0x12b439b8755009e 0x256c4988081010a) (w 0x2c0c52887d9020a 0x10ec1a081870bca 0x1fbc4d886bb0fda 0x1f8458c87e907a6))))))) (q (q (q (q (q (q (w 0x1fac5498b171482 0x1f6a2a9c4f70fc6 0x68c0d7877314de 0x1fb421d83410aa6) (w 0x1fbc3f083d30d76 0x1f8c58c89b10fd2 0x2c5c3f58a931482 0x364172434189ee)) (q (w 0xd022a9c36106ca 0x1fbc30784f70bc6 0x294426843418a9a 0x10ec54b875509b2) (w 0x26c41e986bb0fda 0x1f7c3f08b190fd2 0x128c27b87ef0fce 0x1fac1a084f70bc6))) (q (q (w 0x1fbc3f1854d0c1e 0x2b4a268c5030683 0x134426984c3134e 0x13dc3f387df0682) (w 0xffc55d43418fde 0x13664c588e489a3 0x18622a6c98b15d5 0x3dc0c446bb84e6)) (q (w 0x1cde0b283648e4f 0xd0627b85df0681 0x2afa27bc3750745 0x2b541e64755895a) (w 0x1eb656e83cc8ee7 0x1f8e0c58149120d 0x2b923f2c6d30b19 0x136a3f3c3cd0af6)))) (q (q (q (w 0x1fa62ba85db144e 0x12423f5c7210c39 0x3a406f47ed923e 0x3a645884fa81bf) (w 0x22c615182a50c59 0x6322d5c5ab0625 0xcf41d24907820a 0x256e06c84e6867b)) (q (w 0xe941d382bb11d9 0x106c2cc4a4186f2 0x176c51383cc94db 0x152c5224a978aea) (w 0x2ade1718368948b 0x171c55dc35909cd 0x2afe2e984670c32 0x2b4e2c486d309fd))) (q (q (w 0x139a56ac4ab09fd 0x2a3c27f4aeb88d2 0xf242bf8ae4951f 0x2c7e20e83cc9633) (w 0x163a590c3c907bd 0x11145148b238da6 0x2c9e0a68192964b 0x5f2594c1190329)) (q (w 0x130c3d74b2b870a 0x2cbe07b8a3e965b 0xc52598c5d50c31 0x3742384b338d0e) (w 0x2cde20c87ae966b 0x15fc30a86090b31 0x2ce618183a48c13 0x1f9622287e51451))))) (q (q (q (q (w 0x28aa591cb2309fd 0x4dc0c24b3b92e2 0xec06b81cc967b 0x2d061248364967f) (w 0x20225a1c14d124d 0x9dc0504b458666 0x2d261258368968f 0x2d0a5a5c9530851)) (q (w 0x93c1b44b43829e 0x12dc1998aec969b 0x2d3e336827c95db 0x2d4614982990c49) (w 0xa66149829903b1 0xda25a9c16509d9 0x2d5e1b28b5585f2 0x1ffc00a8011124d))) (q (q (w 0x2d6e21e873896b3 0x2d625aec15b06c9 0xe0c30d4b598016 0x2d8604b828c96bf) (w 0xd925b1c2b90515 0xbe430c4b658496 0x13a406d84e496cf 0x258607c896096d3)) (q (w 0x2dae0cb80990e71 0x2db628685c70be5 0x249a5b7c2dd06c1 0x2dce0b08b7182ba) (w 0x13824aac955084d 0x139a26ec4dd078a 0x13860ad8383160a 0xea25acc7ff16b1)))) (q (q (q (w 0xe925bac2c1068e 0x2de61c28b778686 0xd8a4e3c2bb138d 0x5540c04b7b85c6) (w 0xe141d24b7d8706 0xa7c29b8a0296ff 0x17fc46185289407 0x186a5c0c5371187)) (q (w 0x2e161358b8384de 0xa225c3c22b0421 0x3641b04b898402 0x2645ad4b8b86ca) (w 0x9c403e4b5b8fb2 0x2d6203ec17f0302 0x1772138c343068e 0x173a5c6c5b90906))) (q (q (w 0x1dba385c2ed0e16 0xbf41724b8f8372 0x35401a81d09723 0x784156896a9727) (w 0x2e5e37b858e972b 0xe7233ac67504fd 0x3540e849139226 0x254608d89509733)) (q (w 0x25ca5cdc2551319 0x7341474b9d8492 0xca44894b9f839e 0xda41b982e49227) (w 0x46c0ca4ba186ca 0x1d7c08d87529747 0x7dc0f8898c974b 0xc5c11c8a16931b)))))) (q (q (q (q (q (w 0x19a43124a1784f6 0x2aae14f8aaa974f 0xc42336c66d04f5 0x26825d4c68d0cfe) (w 0x35c0cd4bab853e 0x54c2744bad82be 0x1c0078124975f 0x2ece0fa88549763)) (q (w 0x2ed61e6846709cd 0x9ea55ecabd09cd 0x160c30d4bb783da 0x15ac20d856e9773) (w 0x2ef621f8a909777 0x1cca4bbc29f12ed 0x10a25dfc087011e 0x10fc2c74bc187a6))) (q (q (w 0x2b4e21d8ad29787 0x1d0a5d9cbb30ff5 0x255427f4bc5887e 0x25825e3c43b12ab) (w 0x4142494bc987a6 0x1e540d6873a9797 0x3dc4b14bcd9022 0x15e62bc856a979f)) (q (w 0x2a9a5e8c105147d 0x1e9c3d1879515e2 0x10ec2134af18f36 0x21c41e9842a97a7) (w 0x2f5e047879497ab 0x16b624885ad0a49 0x2f661e9891f111e 0x2f6e3a582b51039)))) (q (q (q (w 0x21ac008800b0de9 0xabc154800a97bb 0xabc1548bdc97bf 0xabc154871297c3) (w 0x2f960b2836897c7 0x2f9e086809d0331 0x2c0e781cd0511 0x2b0a5f4c1eb0022)) (q (w 0x2b0e145828900ce 0x2b0a5f5c16106c9 0x545f44bed9716 0x2fb65f6836497d3) (w 0x1b2a5f7c3d30f45 0x543d0800b0022 0x543db4bf18f42 0x904124800b17e7))) (q (q (w 0x445f94bf5902a 0x1eda5f9c8150016 0x5740cd4bf7813a 0x2740ef4bf9820e) (w 0x26c5fb4bfb8136 0x3a607485fc97ef 0x1eda5fec4ab101d 0x13b25ffc15d02c2)) (q (w 0x9cc1b04c0181ba 0x91c38f83190ad6 0x205c1e9880e9807 0x301e2f385e9180b) (w 0xa22604c2ff06c1 0x154a605c22d044e 0x3742734c0d8702 0x1aee35d8614981f))))) (q (q (q (q (w 0xf4c3f64c118e42 0x2e562c08b948fdb 0x90c609c57d0ad5 0x9044ee83648487) (w 0x302617b8c08982b 0x305e0b0815d0f85 0x115a60cc43b09fd 0x262c2cf4c1b8792)) (q (w 0x307e4a98426983b 0x2e8a610c5750b35 0x107c0c24ba3829a 0x26c00c4c238a0a) (w 0x66a612c09d0132 0x30a608f8c27813a 0x73c615c46d09cd 0x9240b289f91852))) (q (q (w 0xd141a4800a985b 0x30c620d8a12985f 0xd8a619c0390335 0x47c6194c3585ca) (w 0x30de4c38c349867 0x5840cb806906c9 0x30ee17283689873 0x2e4e0cb8b9306c5)) (q (w 0x2e4a61ec3d31001 0x264409c4b939872 0x2646086804b0282 0x186261fc3730749) (w 0xdf41b04c418606 0x3116113828c9887 0x232a623c24b0add 0x2db2624c1990076)))) (q (q (q (w 0x27342734b6d8bce 0x312e1a483a8939b 0x171c12585e70a19 0x5c5bd80db1716) (w 0xdcc62083a481b7 0x2d860ff8b608a1b 0xac40ff8097050d 0x112422783cc96f7)) (q (w 0xd401d828c8893 0xfb40108042989b 0x8431c81d88043 0x76605280a704ae) (w 0x162a12bc3c51835 0x306e14f86398a6e 0x313e15f82c517e1 0x1092028c0510275))) (q (q (w 0x2d72494c4911252 0xde41d14b5d8706 0x314e4fa858c98a3 0x8c0214c558736) (w 0x29c27f842907da 0x2b8c45f4023887a 0xdf430b4ae38aea 0x183c3d44c578bb2)) (q (w 0x316e3d285df18b3 0x1e9262ecc570aea 0x31864728c5f8c1e 0x316e2a78c2118b5) (w 0x1ea2631c98b0a01 0x28643a84c6198c2 0x16545af80cb07a6 0x318c3ce8c61085a))))))))) (q (q (q (q (q (q (q (q (w 0x8bc3ca860d0bae 0x1e6462d82c3045a 0x1e4c2ef854f0f42 0x1e8c2f1879b0bca) (w 0x22fc62f40cb8bc2 0x177c3d480cb0c06 0x286662f87a88197 0x32e62e80cb17e1)) (q (w 0x185262dc5750c2d 0x11441e64c5d8b22 0x31860ad84e698bf 0x155a632c38f0c31) (w 0x240c13f455787f2 0x1f3e25887ce98cf 0x31a63ab85f10ebd 0x31ae40484b10ead))) (q (q (w 0x31b625584b10ec1 0x31b43b684ad10b9 0x210425b875e98db 0x31c625b875098df) (w 0x14a2639c3390751 0xf2422c4c7587a6 0x31e62808c77878a 0x31be6368c6f109d)) (q (w 0x1d9a63dc5f111e9 0x216a63ec857095a 0xa2263fc76b095a 0x10b42804c8180d2) (w 0x17c45fe881e9907 0xe145f84bfd8bca 0x32041464c858712 0x321e2298bbe9903)))) (q (q (q (w 0x32261a4834517e1 0xa32645c5e70f51 0x1c9a115c2310456 0x26c4b34727833a) (w 0x323e16d8362991b 0xd8c1b282491731 0xeb41e88a709923 0x70c3ce4a718a2a)) (q (w 0x292246bc8d70e66 0x10ec4024c938496 0x325e032807e992b 0x326615d82c116b1) (w 0x63264dca130a0d 0x23c0c54c9d811e 0x41c0868926993f 0x14461dd85109943))) (q (q (w 0x1c7a38ec51b0e39 0x146c287471f8a36 0x142e137850a8a1f 0x9c259fc3b9167d) (w 0x235c5e642718676 0x8610c802091af 0x1c4a10cc10f1941 0x16a43854713802a)) (q (w 0x2f360868acc8e17 0x300a5cac1e91729 0x243403741e983d2 0x26460f189909807) (w 0x29c2650c15f1399 0x7144c64a7187a6 0x14ee28a853a931b 0x2cb2574c90d15d1))))) (q (q (q (q (w 0x7ac3894b2d899a 0x36e17180da8e27 0x26425cec00f1739 0x70457649918012) (w 0x328e13483de95db 0x2c2a27bc35509ed 0x5340c04b0b8b76 0x26b2075c38501d6)) (q (w 0xcd41d149ad8102 0x147c2cd4ca597d2 0x5345944ca78a3a 0x32ae0da87769953) (w 0x10a2656c3ff17a5 0x652657c3d30876 0xe7c30b4cb1821e 0x15163778544873f))) (q (q (w 0xe92377c0990331 0x14dc4404c85990a 0x545cf4cb390e6 0x7ac5ef8011196b) (w 0x1c3a65bc2a9055e 0x21b40058011002a 0x29b620c8a6c9973 0xd8a210c42100fd)) (q (w 0x1dc41b14cbb81a6 0xdcc0f3896d197b 0x33062ba8aa2997f 0x186a4f5c2c313d5) (w 0x231c0534cc38b02 0x540e948c79786 0x146e28d800b0022 0x1d2a662c2d90e25)))) (q (q (q (w 0x196c3444cc7887e 0xd2415783a28d13 0x332e29b85fa9993 0x30060b38c0106c5) (w 0x18aa666c24b17d9 0x13a2667c149028e 0x25c1474cd182b6 0x3356170836099a7)) (q (w 0x186430d8b210bb9 0x335e47d8c189643 0x1a8a66cc207051d 0x26ec4654cdb881e) (w 0x2e0e5c18b2099bb 0x9266fc1671585 0x3ec310402587a6 0x146a310c32d0962))) (q (q (w 0xd8a670cc091816 0x47c5d24ce386fa 0x242c1cb4ba5891a 0x4400a875299cb) (w 0x339e3b1800b0ec6 0x54008800b0e29 0x9045c54ce990c6 0x5400581ce99d7)) (q (w 0x33be0ff828899db 0x73c4e0860f19d1 0x54008800b17ba 0x17442ec851b03d6) (w 0xaf453f86190a42 0x5253fc3790746 0x1bb42a34cf19232 0x1bb61bc83608a8f)))))) (q (q (q (q (q (w 0x5400581eb039e 0x1604679c0110e26 0x29fc1a483450a3e 0x33d41cf859a99eb) (w 0xe7e53f86070c0a 0x1d7a302c3790c2d 0x1b8a303c10501ee 0x2c3e146e383ea)) (q (w 0x1cba53fc011002a 0x1fe267ac1b9036a 0x33de303875701f2 0x33e60d281a90e85) (w 0x2f72429c85314fd 0x7d44b44a7f802a 0x9f4481842697bb 0x20240fa887499f7))) (q (q (w 0x33fe047842a99fb 0x41418a4d0187a6 0x341608289149a07 0x17ec2d2c5a50a4d) (w 0x304e1238c129a0f 0x1e72684c3d31055 0x8e413d4d0b811e 0x343e01a81949a1b)) (q (w 0xe62688c29f0735 0x25a2689c329034e 0x20c4b14d15811e 0x19ec3864d17853a) (w 0x2814442881a8cf7 0x221615a83a68e1b 0x274619489d11555 0xe9a5b1c09916c5)))) (q (q (q (w 0x7fc1464d198576 0x3476041818a9a37 0x23d268fc0830f35 0x2d72690c197029e) (w 0x2e4c0ca4d238496 0x13f2692c1511727 0x16c11f4d278d92 0xaac158867680b7)) (q (w 0x9ec02d827e9a53 0x299e25a8a6680b7 0x23d2695c08f0f35 0x2cec3494d2d82aa) (w 0x34be0aa83629677 0x276249ec14d1279 0x10542b94d3188de 0x259e04989668ae7))) (q (q (w 0xc42699c14f1439 0xddc6924d358d0e 0x171c2b384ec9a6f 0xab433b4d3988de) (w 0x10142b64d3b8566 0x140a2bbc5771a7b 0x1d0469fca3d148e 0x21140d781ab1082)) (q (w 0x35060d3875f1046 0x2f0a284c509136d 0x41c5934d43854e 0x35161a38676964f) (w 0x2dfa6a3c1ed050d 0x177c4964d49868a 0x3536080861e9a97 0x16326a7c54b1841))))) (q (q (q (q (w 0x1a4c4b88d5193e6 0x35563268aa89aa7 0x344a5c3c037170d 0x291a6abc64d0d1a) (w 0x153c3064d59883a 0x172445f4d5b869a 0x357e222858c9abb 0x2a1a6b0c5d10c31)) (q (w 0xe341d34d6387fe 0x22ce21d88b29acb 0x2aa26b3c5c91995 0x35a627e86d70caa) (w 0x353211ec8a50479 0x1c242e74d4d81fa 0x35ae04787e08e13 0x16726b6c5d30c31))) (q (q (w 0x114c2824d6f8aea 0x35ce67b879a9ae3 0x2bca6bac4a30a01 0x356628285031ab2) (w 0x12e26bbc8d504f9 0x15b225cc65d0d8e 0x317a363c26504de 0xafc33b4c5f8896)) (q (w 0x313447a4d79858a 0x35ee08488f4989b 0x173a4fbc45113ed 0x11ee2fd85ff08f6) (w 0x167a6bec0870e81 0x112c3d64d7f88a2 0x360e2a883cc9b03 0xe5629b83950c71)))) (q (q (q (w 0x140a6c2c48300dd 0x1ac3634d8789a6 0xa74043827c8d8f 0x362e19583989b13) (w 0x26fa33cc67905ad 0x22f427f49bf853a 0x1b7612486dc917b 0x340a6c6c08111d5)) (q (w 0x19240a549239246 0x52e0638005800a 0x241a324c08f12c5 0x23541404d8f811e) (w 0x10b405a48d5831a 0x364e04189689b23 0x125a6cac8910315 0xd026cbc3ad0762))) (q (q (w 0x31c33c4d998496 0x2143a346798392 0x367656183409b37 0xffc48f8a7709d5) (w 0x367e27f8a5b0d9a 0x36860828a5d1505 0xdc20a5c0590295 0x20c47543718d12)) (q (w 0x368e19182988d13 0x334a6d2c3d3135d 0x10d44984cd38496 0x1a226d3c3d10952) (w 0x10ec3a44689853a 0x92c5524da9887a 0xca407d89d2954b 0x904155828a9b57))))))) (q (q (q (q (q (q (w 0x36be03d83cc9b5b 0x1d5a6d8c08f0f25 0x1d625a2c9a5168a 0x1d424d2c9a51412) (w 0x28262468cf701f6 0x32722bcc2470af1 0x446764db381f2 0xd3409f4ced83d6)) (q (w 0xb143894db5809e 0xbb433c4db7857e 0x32f665e83609b73 0x2cee14f8b3b0735) (w 0x21dc6ddc60f10f9 0x29fe4358a7e9b7b 0x26826dfc0870e95 0x330a6e0c29d010e))) (q (q (w 0xcac39c4dc38702 0x27843284dc58e9a 0x3162b280c493c3 0xa7c5154dc780e2) (w 0x1bd430787149b93 0x373630788769b97 0x20626e7c60f1039 0x10ec40d4dd18c1e)) (q (w 0x218e30788629ba7 0x3756439860f10dd 0x1b4c5304dd787a6 0xa7c5eb46d394aa) (w 0x33424580f29bb3 0x376e2458964819b 0x295420a855d0805 0x1a926eecdc917a6)))) (q (q (q (w 0xe626efc4f109de 0x183c4264de186da 0x379630788489bc7 0x319e0fa8c671781) (w 0x21f26f3c0c90e45 0xe446614de98aea 0x187c10f86249bd7 0x24464888d029bdb)) (q (w 0xd926f7c2470aa5 0x55c6964df1848a 0x37ce03c81829a5b 0x338a6fac04f0161) (w 0x126fbc011198a 0xe446f94df980be 0x3b41c781808723 0x368e6d18398871f))) (q (q (w 0x1f0a697c2df1a5d 0xc5a6fdc15702aa 0x35dc0c746818d02 0x6ec0e187309bfb) (w 0x380658b82e49bff 0x237a701c1090d95 0x247c01249819302 0x7d463a4e0592a6)) (q (w 0xcac25585fe98eb 0x1a6634c8b509c0f 0x19da0c8c0950321 0x543834b5186f6) (w 0x2962704c0110016 0x5437e4a59829e 0x1dda00ac0110016 0x117434d4e0b8706))))) (q (q (q (q (w 0x1a6e0d1877688bb 0x1eda6e7cdcf1031 0x9946764e0d82ae 0x2c8416187129c1f) (w 0x2132708c3791276 0x6b43984de59bca 0x1c4c65e4e138346 0x385e1c38b769c2b)) (q (w 0xb2e0f181e70595 0x2e3e7098b8f0e65 0x384e6ef863b0045 0x234611c857111a1) (w 0x109a70cc19f0efd 0x10240ed4e1b8d6e 0xdd468c4e1d876e 0x1da40e0881a9a33))) (q (q (w 0x6bc0d487589c3f 0x6bc0e087509c43 0x1cbc15d8ce69c47 0x1d3a712c1ad0352) (w 0x1dba713c1a90346 0x389e7138751036a 0x22ea00ac8670029 0x21c245dcdb30876)) (q (w 0x22ec4b08e2987a6 0x6fc3a048bb811e 0x6fc3984e2b8ebe 0x382267accf50e9e) (w 0x205a716cce7036a 0x34743cd4e2f8a6e 0xb046254e318e82 0x13f421d889e9c67)))) (q (q (q (w 0x1d4244fc4f509f6 0x1cba71ac1ad037e 0x38d671a87330352 0xd92480c3391201) (w 0x6d43c04e3782a2 0xe82716ce2d19ce 0xe1453f4e398576 0x2efc6d488bc9c77)) (q (w 0x12b40d488ba917b 0x38f60478bc89177 0xd8467683350749 0xde449d895f198a) (w 0x38fc2f788ba9c7f 0x33b45718cbe9177 0x24ec4af8cc506c2 0x2af459a4e3f86f2))) (q (q (w 0x2cd60ad8c6106c6 0x314416082c31179 0x12b407c88bb0672 0xe2471c48bb8352) (w 0x38e62a78236917b 0x1d2a720c43b10f9 0x23c5e34e43887a 0x391620d84e8978f)) (q (w 0x213a723c36b0301 0x32fa724c5f10bca 0x120c2734cbf85b2 0x3936127856e9c97) (w 0x38fa727c4b71c91 0x300a71fc2771202 0x15f430d4e518906 0x1344569438b8716)))))) (q (q (q (q (q (w 0x212c6f28537178e 0x26c42f88e49108e 0x22ec0d48e4f0bde 0x1e9a45dc5eb1c7e) (w 0x2f643664bc78876 0x31625ecc43b09fe 0x2fc454987a50bd6 0x22ec4a083350672)) (q (w 0x31661508b249177 0x3822470c8e104f9 0x183c3b54e098f02 0x2a4c3b385eb1c7f) (w 0xcec19c833519ce 0x212219dc8bb1282 0x58c0cb48bb98fa 0x4745664c7d8122))) (q (q (w 0x393e03380a09c93 0x2252729c15f1651 0x9d421048958712 0x33618480cc84eb) (w 0x2e92210c2770e19 0xc2c504470d8222 0x2e9617f8c409413 0x32ea2a6c3cb0a99)) (q (w 0x389471040d581aa 0x25ae653896a9977 0x31e22a2c5150a89 0x145c2b94ca78902) (w 0x1a260d586888ae7 0x2cd268bc1ab1a2d 0x71c0ec4b358706 0x15361e0854c83b3)))) (q (q (q (w 0x13a2712c43d084d 0x147c3894e5580d6 0x25b64b6856b06c2 0x46608e8119039d) (w 0x139c23883c91595 0x94470883609caf 0xde465f861b04de 0x38461348cec997f)) (q (w 0xce419a8a9319e5 0xe941d3833d197e 0x9dc1bc893b1872 0x994128433b8676) (w 0xcf61608c7284cb 0xcea19ac335187d 0x1594276433b8bd6 0x31ce2ba861a89db))) (q (q (w 0x163c65fc6af1781 0x2a860ad8aa09cb3 0x258265fccbf1785 0x31e42ee4961811e) (w 0x1f0a63cc619139e 0xc641b04e5b9a66 0x287c22c85049cbb 0x39860d287309cbf)) (q (w 0x1e1a527ca4f0ea1 0x32e2731c7a7033a 0xe82732c37506e6 0x6747304e67870a) (w 0x133c5254e61949e 0x393c0ca4e698a06 0x33143764e4f8332 0x186c5c1857d1c22))))) (q (q (q (q (w 0x273c30c4e6b9276 0x39ac1d34e6d8a06 0xde419a89410672 0xcec73688528673) (w 0xde419a890112be 0x32fa19cc5e50672 0x365c4104901887e 0x21242588766997f)) (q (w 0xce62f583389b2f 0x22ae31c88ab1171 0x251a45cc2af0681 0xb7c0e84e6b83fa) (w 0x39be089831e9cdb 0x1e724b6c24b12d9 0x2e3e5c787431c32 0x1da219cc3390681))) (q (q (w 0x6743bf4e199cc6 0x21c415087449cc7 0x25b41578e6a9ce3 0x2e0a1c5c3790716) (w 0xe2c1bc83a7066a 0x32921c5c3391362 0x25b64f582b7172a 0xce44b685eb0715)) (q (w 0x1cca19cc3791276 0x3984527876f0362 0x212c25588588717 0xabc1d4496d90fe) (w 0xe9c285861a93d7 0xce2527c38d0a0a 0xb041d043398bde 0x2e561208cec9707)))) (q (q (q (w 0x280a652c1fd1901 0x1bf43a98e618666 0x1d4a739c6db0f6e 0x1e5273ac7b70666) (w 0x83a73bce211c46 0x6fc39d420f8452 0x9ec6ec82808453 0x234c71785fe9bb3)) (q (w 0x1b5c3678697114a 0x70c61246cf89fe 0x7043a94c2597ee 0x30940cb816117fe) (w 0x39e673b8e531cee 0x66266bccd70d29 0xe6a612c10f184a 0xd8c73dc36b19ae))) (q (q (w 0x39fe0a88cb09cfb 0x6ec0d787870f4e 0x309649f8c249d03 0x3a0e1b283811bed) (w 0x3a161b48ce317e9 0xe0c36e8d2f0f6d 0x3a1e6128e789a5f 0x20742f88bd9101d)) (q (w 0x3a2640b85370bd6 0x2e4a745c759096e 0x39dc3bb8bff0706 0x20343ac8e8b036a) (w 0x1cae3958dd09d17 0x37de74182451bed 0x2072741cbfd1d11 0xb7c17081d10e56)))))))) (q (q (q (q (q (q (q (w 0x68c3bb838306c6 0x1cae4068cb10f2a 0x68c3bb81551c19 0x1cac706cbff0f2a) (w 0x1cae19c8e8b1d06 0x1d94199843b0d9d 0x3a0e2b8861c8d9f 0x1dac3078b030ecd)) (q (w 0x17ac3678a030666 0x1b3e39583410672 0x1b3c73982df1cf9 0xd04395829f0672) (w 0x5a40b38e728d9f 0x1b3e1a083390d9e 0x31a24cbc36b132d 0xc2c36784ab096e))) (q (q (w 0x31a61c18d248d9f 0x70473b874f0eba 0x1cac19c86cf0376 0x8e41b589a08d9f) (w 0x39ce1b48d2586c6 0x10ec73ec3d314b5 0x13a41ff84091bca 0x13a2744c5eb0be2)) (q (w 0x2c0c4374e8b80e2 0x17ac74488730c1e 0xd8c16f81ce9d13 0x27e473d8e8d86ca) (w 0xd04395829f1d12 0x1bd2744c1691cf7 0x14dc2f58c7b17b2 0x39ec74481670db6)))) (q (q (q (w 0x218e431886a97b3 0x39ee27484091bc9 0x2f6425585eb0be2 0x45e08b8d7a9d13) (w 0x1a3418f88ad176d 0x8e4676839b067e 0x338c422836b0702 0xb7c2f88e8d06d2)) (q (w 0x3a2408b8c7b002e 0x1b3c1a0872b053e 0x31ea08bcbd90956 0x12ac08b816902ce) (w 0xb84590411797b2 0x3a34127824505b2 0x1e641c1836506c6 0x6ec3678cb10ede))) (q (q (w 0x1b3e3958117035e 0x2ede0b081570edd 0x1c1a5ecc10f1c05 0x1b2a63dc15d02a2) (w 0x2edc63d876f02aa 0x45c0dd81af0d9e 0x10246e641178e56 0x45c2f5887d09d2)) (q (w 0x13a42b286148d9f 0x1cae199890f0b92 0x296a336c66d0735 0xffc05183d31b22) (w 0x1fc3368a0516d2 0x29ac107893f145a 0xcfc084831f03da 0x8e4676872b0ed2))))) (q (q (q (q (w 0x25b41b583830702 0x1ee41b48ce31096 0x5c16f85f11d1a 0xd0427a86cf0dfa) (w 0x21c443383391036 0x59c37e40a3822e 0x28c367c169041f 0x3a0470f40a3822e)) (q (w 0xce408b881b0146 0xa7c21d8b228147 0x8a43ac41178a6e 0x1cae6588a1d0453) (w 0x652502c46f09cd 0x29ae3a986cb17b2 0x1ddc08781b50eb1 0x2da6033814f0332))) (q (q (w 0x1d3a34dc69b0f29 0x1b320a7c14f021e 0x33746e847ed8fda 0x26c45f9881d03fa) (w 0x2f66124836905c2 0x15ac0fe851f1bed 0x320266ec24919ba 0xd941b5839b0522)) (q (w 0xf7c4d94d7b8492 0x13a4273840708c6 0x23ec27f84ab1cf6 0x7f421d8d7b0d2a) (w 0x2f6466e88631bee 0xdf41c082e11362 0xce4124836506d2 0x2f662f588729367)))) (q (q (q (w 0x28a52bc24d14ad 0xda24d9c1691366 0xda26bdc24b05be 0x27e40e88d91839e) (w 0x380e71f87669ba3 0x2a7270fc0d713b1 0xb7c70f831f0642 0x33b40fe8dcf0956)) (q (w 0xe042f58de510c6 0x3a341b48ce306d6 0x2a7600b82df1af6 0xf4c56984d114b5) (w 0x14dc54e4e3f8876 0x21bc3078bd8953b 0x37442f88a9d1af6 0x21be4d980a30672))) (q (q (w 0x1bd43078e3f0e29 0x74c47a84ab0bd6 0x59c36d85f10a6e 0x1dba437c9b310de) (w 0x1a6e34d81bb035e 0x34bc36e81af14d5 0x3094094869b0706 0x6bc3d146dd9cf2)) (q (w 0x70453549b3902e 0x2a761c18e8c94d7 0x5545ecc1af0d95 0x2f643db4c259c1a) (w 0x1b7600786dc97b3 0x1b746e880171539 0x56461246dd8d36 0x3a1c34d86dd153b)))))) (q (q (q (q (q (w 0x1b76051833910de 0x26c443e8cdd1b99 0x21be124836905c2 0x309643b85eb1b75) (w 0x28c43786fd1af6 0xdac55a40a38dba 0x1b7436780a290df 0x1b3e04d88dc8147)) (q (w 0x13a4307840910f5 0x1e4236ec5eb1102 0x2954553862b15f6 0x254c47d808b07a6) (w 0xe6c0fb868d0d2a 0xa7c739866d0ab2 0x20f43ea87f104a2 0x1c3c05e884f10ea))) (q (q (w 0x220205ec3690472 0x35ec43d860f0bd6 0xdac1b48267017a 0x1c3c41f8e8d05be) (w 0x21fc19c881f0dba 0x1c3a05ec5f10146 0x1c3a0fbc15d02c2 0x2f4051816702d2)) (q (w 0x32a4699870e817b 0x6bc3c5874d0f56 0x207c05e81bb0386 0x2d2051c3390146) (w 0xedc0e840bd809e 0x35ec12583690ade 0x426084831e8dbb 0x32923c8c7d70799)))) (q (q (q (w 0x7f414447d58566 0x2d0474647d78566 0x3a3474583648fe3 0x7443dc48dd93f2) (w 0x1d2c05e876a956b 0x2bee17e8b66817b 0x2d0645f8ae31719 0x11c430f8473126d)) (q (w 0x374202ac00f00aa 0x37925b3c7b905be 0x14ea652c4ab0be2 0x183c29487c91062) (w 0xa441498279017a 0xcbc199839b0856 0x2b2434b88ff118a 0x10f421786c50d82))) (q (q (w 0x11cc6cf8491085a 0x116c6f2847107a6 0x373c27483ff0be2 0xd941b58dd5194a) (w 0x1ac03880651bee 0xd0419c8b670f76 0x2d0448c84e909ce 0x37da032c4e70146)) (q (w 0x13a458c840b0faa 0x196051806510c6 0x28c0328b4109cd 0xedc0e740658bd6) (w 0x15d44e089b50ad2 0x1940b381691b96 0x1962f580a31362 0x9e60e181c10e5d))))) (q (q (q (q (w 0x43e395810f143a 0x6540878a6b0f6d 0x31ea087c1871652 0x14a670681610376) (w 0x6640dd81c1029d 0x1a6a0a7c06716d2 0x6ec383453b953a 0x43c0a787b702a6)) (q (w 0xe0c46e410f9ca6 0xce4032810f0d36 0xce4087869b153a 0x6e439d406580ca) (w 0x1172087cdff0eee 0xbfc18f414f88be 0x1e9c730875088bb 0xa3c1168b9488bf))) (q (q (w 0x15ec30a472b851a 0x29ae124836891bb 0x1ee254ec40709d1 0x27a44174b4185be) (w 0x2da60b484e896cf 0x1eba575c15f15d5 0x16625cac3c90836 0x2a7228ec51d0a3e)) (q (w 0xc741b4451f82c6 0x2a762038b68863b 0x31ee469829f1215 0x1392652c46d13b1) (w 0x107457944098812 0x15aa66ec4c31426 0x28246b94d2f95ea 0x35ce0b28b929413)))) (q (q (q (w 0x2b326cfc1b70e5d 0x11ac5454acd823e 0x12ec48c87e71426 0x372e61683689b77) (w 0x37460d981bd0e61 0x66a6cfcd9f0e9d 0x58c5804dff9762 0x2e4136807e82c7)) (q (w 0xa9c53a426d8166 0x1ce46a1880494eb 0x38362ef85529603 0x367a71fc9bb032d) (w 0x26943f94d9f9ba2 0x6ac0d087309ca7 0x1d8467c879c8e63 0x6bc40c4cf99c6a))) (q (q (w 0x6743ca4e3590ae 0x1d3a73cc7770eb2 0x47c5cc4e7b834e 0x3a1e0d3880c9d03) (w 0x344e68980f71125 0x9e43b081bd0e85 0x3a260e087c284f3 0x35a2746c2c31895)) (q (w 0x68473d4d69887a 0x3a3e04380189cf7 0x141a4f5c34713d5 0x6843ce4e91889e) (w 0x1a6e34d88110efe 0x4ea749c9170311 0x2be274ac0e70216 0xa7c1cb4af98aea))))))) (q (q (q (q (q (q (w 0x9e411488109d2f 0x3a665a2839c8453 0x6dc3a98c7d0e5d 0x28746e84e9b8366) (w 0x3a6c3a78707176e 0x6cc3b74bb7830e 0x2546cf4dd18ea2 0x25445db811f0332)) (q (w 0x39e473d8dd0976f 0x307e60f868c9b3f 0x1c4a6e8c1f5129d 0xd941b182dd0482) (w 0x39ee46d87b89cf3 0x3a6e03b807904a1 0x339274ec15111e5 0x34cc3a94ce5968a))) (q (q (w 0x3a8607b8c9c9d3f 0x2fb2751c249039d 0x3a961cc829106d6 0x2012686c2911a19) (w 0xa7c753c87103ea 0x26f64de8bc29d53 0x3272755c13102f9 0xa9c4b14917922e)) (q (w 0x156c31c4ead810a 0x10fc04386748ab7 0x3abe40d873b0842 0x1cca758c0f7122d) (w 0xe723b7c76f036e 0x6bc3d54ea59d4a 0x6bc3c94eb390ba 0x7d47584eb58ff6)))) (q (q (q (w 0x20145de87389d6f 0x153c2cc4bbd8f26 0x3aee4488d109d73 0x351a398c7310edd) (w 0x63418a82910102 0x1a5c32a8687073a 0x74401a828e8edf 0x33626a3c2df0636)) (q (w 0x18242694cd9806a 0x22546a48a7e9d7b 0xa2c1a048959d1a 0x33dc50487929d1b) (w 0x3afe48d84969413 0x2002760c3d3092d 0x3b0e42387a317a2 0x842599cb330d89))) (q (q (w 0xd145f44ec5806e 0x2e1c14543498692 0x2f744234b878512 0x1d025eec79b0ff2) (w 0x2140c64d1f9a3e 0x3b2615388ea9d8f 0x2d2c3464ecb810a 0x3b3604787a89697)) (q (w 0x29a767c08f0851 0xa9c3a54ed1888a 0x354e6a9839c9da7 0x23526bbcd770319) (w 0x7c6f64ed5811e 0x62c060805704be 0x20c0c680a5014e 0x85c5cd401f85de))))) (q (q (q (q (w 0x9f4060805f0056 0x18d40c6818b04fe 0x18aa12fc2ef0caa 0x9f4060802b00be) (w 0x22b464e818b04fe 0x652015c08f0c9a 0x8842a24b9b82a2 0xe7412f839a8a8b)) (q (w 0x53437a425f8d2e 0x37b652c8bcd032a 0x3b5e04a80910de9 0x1e240e18ded0e95) (w 0x1ea40e0876b0376 0x34cc37a4ded835e 0x1d2c6f68107021a 0x70c3d4876b0f12))) (q (q (w 0x37b60d781c10376 0x34da76cc5e110e5 0x34de6f6881d1076 0x41e08681070de9) (w 0xe140bc89ed14fd 0x31f408349ed8712 0x6d40dc876b0e96 0x29fa083cd370f12)) (q (w 0x3b405888bd0582 0x29fa097c12f0262 0x4bc0c24d378686 0x3b765bc8a7e9db7) (w 0x3b7e3c480790582 0xe8469bc3471a6d 0x27b476d80791dbe 0x56437a80350062)))) (q (q (q (w 0x1d2c3b5881d01a6 0x34dc1d441598f12 0x60276dc0790743 0xb0453f80ed070a) (w 0x3b6e3c480791db6 0xe1453f82c11be9 0x3b6c097817d0712 0x3b4595412f8f12)) (q (w 0xe8405482c114fe 0xe2475588bc8153 0x56409780a900f2 0x68c3b5874b0f12) (w 0x41c3d481a9035a 0x29fa054cded103a 0x271c69b80ed14d2 0x5f40278e3a820f))) (q (q (w 0x271c69b81070272 0x4be5c18a7e820f 0x56669b80ed02f6 0x13c0568e6714fd) (w 0x34dc08381590272 0x68c3a58789138e 0x20740ca87a9035a 0x3b72056c0a91bda)) (q (w 0x41e69b8139009e 0x41c0bb80ed025d 0x1d2c3c489c71a6e 0x37b440e81ad0346) (w 0x3b5a083c0ad0152 0x1e240dc874b02be 0x41c3d4819902a6 0x662056c0a9015a)))))) (q (q (q (q (q (w 0x1e240ca814d1dae 0x6fc0da87a90e96 0x2a4056876b0352 0x141405781848153) (w 0x14142248489074e 0x20ec054885b0a06 0x8cc53f40ad90d6 0x2b6056838513da)) (q (w 0x1124244838d0301 0x21ac41d85030a0a 0xd5405680a910b6 0x28f428184d30672) (w 0x21ac41d80a910b6 0x2a4282885a815b 0x2ac2448904815f 0x140c05680af0892))) (q (q (w 0x2a442d886b1076 0x54c07840ad94de 0x284c25d8107883e 0x6943d480a910b6) (w 0x21ac41d80af0ed6 0x216a097c0ad0e96 0xfcc2c380a91cbe 0x4be09780ad015e)) (q (w 0x216c26984cd020d 0x1dac0d287a90152 0x1d2c435883b015e 0x1f2057c12f015a) (w 0x287c244892102a6 0x20ec4358a9b1496 0x216c057887d112a 0x1d2c0d287a90152)))) (q (q (q (w 0x216c281876b015a 0x121c50040ad8152 0x20ec43584490a06 0x6c43a580a910b6) (w 0x1414056876b0f12 0x3562056c0a910b6 0x2a442d883b10d6 0x5845a640af815a)) (q (w 0x4be26b8502820f 0x2a442d80ad015e 0x5fc09a80ba815b 0x21ac69f40af80f6) (w 0x4d6054885b1076 0x6ac3d4841f15cd 0x4d43a581b70f12 0x140c41d886b148e))) (q (q (w 0x2b440e80a910b6 0x54c054885b0a0a 0x6ac3d481b70f12 0x2b440e81350e96) (w 0x12040a984e6826b 0x1e2428185050892 0x6f40d987a90e96 0x207409a876b034e)) (q (w 0x21ac054885b015a 0x3dc4cf40ad9076 0x53612589de826b 0x28520acc2690c35) (w 0x1934452868d0d7a 0x2b120afc3330c9e 0x193c32688a50d1a 0x5ee3468ac682ef))))) (q (q (q (q (w 0x201a0c2ccd711a5 0x17b41da43558bde 0x140442d43898942 0x265a1d0c42d0876) (w 0x1044352861d0056 0x163c2c683e50ae2 0x120c1d08ecf084e 0x1c0435b84730902)) (q (w 0xa7c056808f04be 0xed643488390fa2 0x15b411c8ad911c1 0xffc056855d10f2) (w 0x158c35043e58ae2 0x1bdc31a802b04fa 0x20e41f2858d0e02 0xf9621380ad0fa2))) (q (q (w 0x3a0a208c43b12ad 0x25c41cd8dc906d6 0x13fc36b86d10d2e 0x2a6054843b053e) (w 0xb5e2e7867b05ad 0x2a624384a30151 0x1a4c4b88a7b0b19 0x15c41b58333072e)) (q (w 0x2bcc30c88810ed6 0x2a442d84cd099e 0x300a054c487053e 0x21f445f84810792) (w 0x24da054c4870152 0xa8444644878c22 0x20741488d8c899b 0x29fc6628c428ac7)))) (q (q (q (w 0x59427445cf90d6 0xb7c06983688c3b 0xa24363828e8cf7 0x1af6124831b198a) (w 0xda2363c065103d 0x277c00843198632 0x109a446c249182a 0x179c40b48958d5e)) (q (w 0x47c08d87b6917b 0x255e2288d80920b 0x111c2a6854b0f21 0x13622a6c3c30792) (w 0x32c3d544d99b06 0x27b658b8676932f 0x29a6008800b1969 0x154a54dc2490399))) (q (q (w 0xa3c1a04ac59812 0x9440388b68958f 0x2cae481828095cf 0x2d362e3871f16d9) (w 0x2db63ac80fb0fe5 0x14125c1cb451ca5 0x69c6d94cb58892 0x3606465834099af)) (q (w 0x300a6c1c0f30275 0x30ea6c6c57f0aea 0x1aca61dc00f00e2 0x139427383ff028a) (w 0xbfc6228be88d67 0x16442ca86190c1a 0x1eb41a085d70b02 0x111c2268c871316)))))))))) (q (q (q (q (q (q (w 0x204280890d1232 0x125c56f842a889b 0x193c32886bf11fe 0x20aa2c8c907020a) (w 0x139c1ff8be9828a 0xffc2154c4589ca 0x37b61e98ebe990f 0xf3262ecc5d0c19)) (q (w 0x363430a4aeb95d6 0x3dc0d389129beb 0x394e1ad84e89c77 0xe6a689c1a71a25) (w 0x3e42494e5f854e 0x303c1b44e678962 0x26c04e88f502ba 0x27c69482889d07))) (q (q (w 0xda417c8009001e 0x1e6c0c5814506ca 0x203c1cd868d0c9a 0x15c44a54d298102) (w 0x3b6e2f58d4a9d57 0x2e242978ae10ced 0x14be1258d3b0512 0x6c44078b770ebd)) (q (w 0x35043cd4ae1836e 0x2f3463e88f496ef 0x19da6a0c79b127e 0xcd668c833d066a) (w 0xcf641183731ae5 0x302411c808f1bf9 0x1e6c5048987028a 0xad43f08291067a)))) (q (q (q (w 0xdcc1d28343124a 0x387c47a4335866a 0x65c0ca8a1d012a 0xddc3be819d0f36) (w 0xea41a3875f074e 0x346419a86770582 0x23d404a80b0867b 0xcf40b0815d00fe)) (q (w 0x674420879b143e 0x8cc3be875f036a 0xe9c1d48377068e 0xcd433b82c11896) (w 0x35043af42339a32 0x8cc40781b30342 0x23d41c180d4866b 0x294c50e8b9b012a))) (q (q (w 0x203c5bb83350efa 0xcd43be815b0466 0x1e6c5938d2081ab 0x1d040dc877d035a) (w 0x8ce06a88411c56 0x1a419ac37706c9 0x8cc47a8067067b 0x1df40d6879b127a)) (q (w 0x1d040e1880f0372 0x8ce06a88411c56 0x8cc492c10d1735 0x38ac0d6877d0f36) (w 0x3543a088410372 0xddc59e8a6e8467 0x208c5238505083e 0x203c2818233108a))))) (q (q (q (q (w 0x1d04492879b0356 0x2bfa492c23301aa 0x1df40cf879b021a 0x249606a8741124a) (w 0x24f60a88d0f14a5 0x6c40d2877d0f36 0x3543a089250ebe 0x261e2f28338924b)) (q (w 0x6943be8e370f35 0xd143af8e0f0362 0x3543a088450696 0x287e1d383a5045a) (w 0x249449f8beb11e9 0x1df46968364964f 0x383c593879b033e 0x3543a0884506a6))) (q (q (w 0xe941168987124a 0x49250fca1f074e 0x34b43cd819501d6 0x2b843af877d034a) (w 0x1d041d28a1f0686 0xde44c3892501aa 0x140c099892081d7 0x34b449f819511ea)) (q (w 0x6ac3af877d0f36 0x3ac40781bd036e 0x3543a08233124a 0x23d4035861c81ab) (w 0x24fc0ca8197021a 0xd1c53740eb82a2 0x182c181834e8267 0x228e451818a8467)))) (q (q (q (w 0x34fa490c37f16a1 0x5fa492c8451046 0x96c1b84a1f8156 0x1934346839905d6) (w 0x3d40c68a3f12c6 0x210c0a1813b0642 0x5ac3fc80d50f7a 0x1e6c099880f0426)) (q (w 0x1ac6684ae18102 0x2b84073882303b6 0xff46d74b27809e 0x3f46fc4b3d8176) (w 0x9f43268c9d0316 0x212c14f88d9115a 0x213c59e842d18be 0x5041a6822d046a))) (q (q (w 0x25c01a80390fc2 0x2b840778b270036 0x211441087bd1046 0x21040b587f901aa) (w 0x4cc407804f124a 0x1a9246cc0810f36 0x17f4346847d0056 0x29f4427892d073a)) (q (w 0x10bc4258d79015e 0x13ec21684350876 0x97c36b871b09fe 0x20843de88431046) (w 0x249442080d5108a 0x56c099880f03c6 0x152c2cf402b8946 0x4e407784da815f)))))) (q (q (q (q (q (w 0x167a1fcc23507f2 0xfe411b8137143e 0xd3471c4435809e 0xa4414f884b086a) (w 0xd401b87e10056 0x203c0278925012e 0x10d6040815b0266 0x112e03d844b0175)) (q (w 0x11f650f80ef18bd 0xfe42ff80f5115d 0x24b423e859f0a6a 0x208c2258a7d109e) (w 0x13c49280d5108a 0x128c040815b0266 0xe621fcc79b11b2 0x39c5be447d9c8e))) (q (q (w 0x10d4411806303b6 0x1f82031c79b11b2 0x76c34b80931a22 0x60c07386d706d6) (w 0x2ec2168a1f116e 0x208c1fc884b00c6 0x13c492884101aa 0x128c0ad8133101e)) (q (w 0x18e3cd88d9086a 0x1f820bfc0e702fd 0x18c14882b10056 0xae3cd808111b2) (w 0x249442080d51831 0xfe6047825e80c7 0x1ef442180630dae 0x4cc40780d51042)))) (q (q (q (w 0xac43f082910f36 0x24b42ef8c3480c7 0x35468888d306d6 0x50c0738435901e) (w 0x203c06a88d30642 0x104098823689b7 0x76c1fa83f103fe 0xfd607780e7079a)) (q (w 0x9c17985a90cf1 0x22d4189831500b2 0xe644278a5f031a 0x4ec190834d01ea) (w 0x136c1a083f50286 0x35442288211046 0x195434b81e30ff2 0x10b445b86d70d0e))) (q (q (w 0x11f21fac133101e 0x29f41e6892d01de 0x1b5c34b83f507e6 0x10b403b807b116e) (w 0x208c03180b90162 0x249442080d5108a 0x56c099880f009e 0x2272031c02b0f36)) (q (w 0x208c53e8181125a 0xfd640780d5108a 0x3d464e872b0681 0xfd40a1813b044e) (w 0x3bc36b86970caa 0x2e42168c5f116e 0x18c4258d790896 0x210406a88451046))))) (w 0x203c02781e3124a 0xac3cd815b0266 0xc7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948530528354027813552134),(5,1026919682631073927),(8,1026919682631073931),(10,1080962878159519856),(12,657604719695413264),(15,26127374804763130214761429541334613198299161944081),(16,1188999232510689289),(17,479173073410974450646344410554907928698894),(18,56831271426894235268499945912483201058),(20,100957333674372041076719688),(21,4340886316438703106139413774721110),(40,7969898747490334834833),(42,329428892308288283059520311762498661531654),(45,91284894117780385517895718),(46,6774587281134231325916529580097602),(49,4340886316438703106139413774270550),(50,9150620989088540336225),(55,128656954982594),(62,7526978731887322857610),(81,9150666050926625734753),(84,8929201529900201680943),(86,16241279009),(87,1085494517749383337),(94,4908858160339018662918310913572880),(98,130305752391818),(101,1121528809910419486),(102,134700644655253),(106,14362001441),(109,1099011912359075987),(111,64383048328715367900954771),(116,36574286124867380446691360),(117,963857741969039446),(120,7822135645915600584844),(131,129204562944139),(132,6789226075724599992467),(135,864776900026572833),(139,299615645461932316530670166048),(140,7158160953350030549130),(151,16711950489),(153,106114214764697),(154,513457638600810519),(165,19949157744674682062364678),(166,129204361699470),(167,19109680895795185690677187267669344262),(172,12617883819),(175,10588976081697312604185),(177,15771885707),(187,10588976082247068614688),(189,15200662100674456518688),(191,707149814161367180),(194,34155733468816078933450784),(200,716157013214765191),(229,194621209395299),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(236,24846642993039092099235815724867576661325478240270),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(244,129205032902829),(245,107214464712872),(251,1116980129165262968),(252,10847144907794660253702),(253,10847144912192706764806),(262,1035927981531660455),(263,1080949131982192752),(264,1035927981128999046),(268,716156463526002742),(276,1008911879848984609),(277,128104850071694),(281,9039881982802352586920),(285,2170465435547780508135207559380998),(286,1896143544348737592),(287,1342130966025822218),(289,129207784300717),(296,1053937981860438154),(299,123159598211216),(303,71946493676246668789299004826024402958),(306,1053939631262097546),(310,62871669594184056575180936),(312,869296444452053046),(314,130302598029450),(316,1008889889078911009),(332,122105197422654854925770786),(355,132504104665233),(357,1080963428250927248),(358,1080969475564880016),(359,6789194545579405934697),(363,4317051569788533760018),(370,1089971177462849682),(378,127243722429311588778786836),(396,101717107884186),(398,100616723710103),(410,106114281873562),(412,16644579511),(413,106115153797167),(414,869281050081222795),(416,1425454),(420,75264044855604722401665196),(424,1116998273120780440),(425,9150454358654328406168),(426,133056410042422),(440,30225396227354094496661532),(452,7969961829224554872966),(453,711654513233231905),(455,99516339667097),(456,95118293155985),(458,7627097171416228316220263823319101),(463,16712081601),(464,1089989864730796113),(474,599227362099058003644449677343),(478,14794739153262386675778),(490,12619077197077225750535),(491,12027736550504451858438),(494,117661167575174),(495,1080994218401956012),(498,6774924005057227229143384566521870),(508,8782530966338704686193726175051807),(509,1103501219409182857),(513,1486246156249423882),(516,15772303499),(517,128656552321162),(520,4169401058205423108110),(528,1080969473349263407),(538,53173460742475804225522999461688295471),(548,8412728724089973784721),(550,9187564039927107928079),(558,6973693518111768363158),(559,39880044870635198900265773264640671774),(560,1522279351851835410),(568,1089988771796639890),(573,113652751966364216383176756),(574,96719858540445189613748256),(579,34458297019166705230348354),(604,2434136767347830231678982132613144),(606,9187505488733838868674),(612,8412692696941886718105),(614,11142342353119804121105),(616,129207783759947),(617,9187505493132019597506),(620,596758131740184376055030104233),(622,1117015867454570648),(624,1990813),(630,1067482318397333658),(633,30226576963107594317611036),(635,9150454355355390812312),(644,129204025663587),(645,130307833077937),(646,1581237),(647,1859799),(648,16242262243),(649,15705358563),(653,124806650757288),(654,16175112400),(655,13758619787),(660,7084265881866364264481),(663,596758131850873848794443014230),(669,7084261378266736893985),(670,7896026202252887867535),(673,13282160193960348811304),(674,297137347494716231541116469282),(675,2434166482744992868098160277864488),(678,614091105937177056825088426153),(681,1089974476131958954),(682,1117020816129196200),(683,1117024664621359272),(685,111225640025577310462435376),(689,4908818546559033628816563004235798),(697,32947139713123221101887532),(699,132506923409578),(700,132506923581613),(706,1026940026280878283),(712,3210048751038095417358),(722,13208395741161340067878),(725,93696068076206599713513494),(726,886468435529128895567408848966),(743,8929048384976641654898),(749,132506923507913),(750,1117027414004367540),(770,16376496321),(771,963853886832238615),(772,1121528812930728141),(776,26106282090),(782,1654943),(783,14351864145614343323654),(784,4464580488031405129753),(785,14499438098204019736582),(786,14315123789751604543522),(787,282280554021248159845097685010),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(792,34155991687204313848217632),(793,3514655),(794,3547439),(796,13577348635934797389872),(797,3350793),(798,3481873),(799,3514641),(800,3547409),(801,3350805),(802,3514649),(803,3547417),(804,19647110820272602343530518),(805,3416349),(806,3383583),(809,9150593972441799458873),(810,3547423),(811,2271889873848535090615370251567138),(812,14647165183078376472610),(813,14794739135668052885538),(814,14499591248083033849922),(815,26576044138),(816,10336002195),(817,3186983),(820,3186987),(822,19647258394225192691089440),(824,3481903),(826,34155991687194967395319822),(827,963869287847886934),(828,34456821063449881121734662),(829,100616723685523),(830,26844479594),(831,3383607),(832,16624574905800796888285198),(835,3547447),(836,2398346971400487747601),(837,80273610948675),(843,3547457),(844,107295856132375647535620130),(845,1008911880251736097),(846,27112915050),(847,132506923581645),(848,27381350506),(849,14942313105852063088706),(850,15052993570294320398402),(851,3187015),(852,3187019),(853,15839158427),(855,3023183),(857,945799904360652814),(858,3514703),(860,3318099),(861,1999021),(862,581900733988161334595084804235),(863,3449175),(865,3514711),(867,74961887183172657987985472),(868,500915750973232424705161973518060919259202),(869,711649014735487006),(871,7932924206644854997131),(873,4169450606599229636640),(874,3219829),(876,3252579),(877,1035908187906162790),(878,71032730654935730143445126),(879,36574175493948582075834438),(880,3449191),(881,31435871654542306642878486),(885,2271889873848535144671761798807592),(886,12953469098),(887,96217938968721),(890,1089951383434608754),(893,16616688715104353167133543610252910598),(894,1080944184179867760),(897,3383667),(899,702641815480746012),(900,1801504180029521972),(901,222109201236019),(902,968361341193633816),(903,1116972981198831736),(905,1026919683100868776),(906,1053922586415644778),(910,2040035),(911,1859767),(912,136355885244595),(913,526949196901974034),(914,436897544447148049),(915,10551785325185745502233),(916,122408203798455938494070850),(918,1843289),(920,711654512695713825),(922,1089975025887764626),(923,12617859231),(937,684627416971264024),(938,12618009843415447429145),(951,8782716688776668839248514517295126),(952,1053937981860438171),(953,75264487762133717532344514),(967,1950076232918056982),(968,614091105752709608941368705218),(982,9187541523577433555138),(983,133055269994698),(985,6715330999292930342966),(987,864771402066083904),(988,1053940181017772170),(989,128657021845651),(991,7895922621110390145110),(993,1008886590141939808),(995,1445717610041311280),(997,34156139261156903793066016),(999,4464634531228745654297),(1001,20106601897586841678289148997976522786),(1002,1085468127255666827),(1003,1085468127255675049),(1009,8296213655892576140887563882962958),(1010,34156139337730741036646417),(1011,74962330098709955241115842),(1012,9150670557277784318166),(1013,1117022464121471155),(1014,1589827299216908370),(1016,7158183477946310934662),(1045,2730433392477196206094),(1047,134156526633164),(1065,1008905284121591904),(1073,16242262245),(1079,1441255797023055904),(1089,1639370194860736556),(1090,106115489980561),(1091,1504264404458881094),(1092,1080959577744744497),(1093,911181903773496907051444265040),(1094,8412526041762085585035),(1095,3383655),(1096,2629919),(1097,1445673074652561430),(1098,202865264640014),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1103,106394622792095407274688544),(1104,2941215),(1105,19647110820264355939172366),(1106,3449209),(1107,1445722007819452472),(1108,36574286156377732283760672),(1109,36574286196933771584536624),(1110,3383599),(1112,123616834470152191827386402),(1113,36574175471427282584993817),(1114,36574286124865180886564896),(1115,12986944725439260139551),(1116,106114751733806),(1117,8634085150470546735193),(1118,133603548512320),(1119,16376537323),(1120,2454456314850465775970684909076505),(1121,36573843430029008950460454),(1122,3481959),(1123,279805883901501164654713487368),(1124,269902968788123804504984715298),(1125,129204361674894),(1126,11142297321521979711530),(1127,8929043885225304866962),(1128,71635164107590728847581198),(1129,11806425149669892284448),(1130,14206428078128464511811598),(1131,1008911880251637793),(1133,1094481374092542086),(1134,16376488141),(1135,11437526296992653131814),(1136,14508844018487257410519054),(1137,10551974489564368805902),(1138,132506923630800),(1139,125359426650266),(1140,132506923581642),(1141,19647258394216945615552526),(1142,106115288629401),(1143,11946664090),(1144,118208171548814),(1145,118208171557017),(1146,963850593868234838),(1147,55011991514685236757053486),(1148,851267201528234014),(1149,3514721),(1150,2892097),(1151,3481935),(1152,34155991790799199368519694),(1153,2744623),(1154,7932964730244871307328),(1155,10551929453568162258958),(1156,1581229),(1157,1445681871819423758),(1158,195),(1159,36574286084320138514333728),(1160,11843201539279130247199),(1161,19647073926779507122053142),(1162,1292563332980850710),(1163,16926990828142991851642902),(1164,229),(1165,2810143),(1166,26599578080260235488083990),(1167,3383639),(1168,963874235381686358),(1169,10588822942266880737311),(1171,819735405792378934),(1172,3247018815225808371782),(1173,12953444525),(1174,9150548936445525671993),(1175,9150593984536427307062),(1176,29319698144468883111936022),(1177,7896075762191498395694),(1178,12953469082),(1179,14315123807345938333762),(1180,96217939001483),(1181,1876156),(1182,10671595655),(1183,10671562899),(1184,1581240),(1185,29319845722916825407553568),(1186,10671538318),(1187,129204428857510),(1188,96217938968715),(1189,129758144315567),(1190,1085473625686343855),(1191,19647258394225192422604814),(1192,14429708435),(1193,3383631),(1194,3579064711052293046286),(1195,75264524664629064541683857),(1196,2744607),(1197,14094327955),(1198,2941271),(1199,16174817453),(1200,26599578080268481892442137),(1201,19647110820264355939139598),(1202,116560246309013),(1203,96768768483467),(1204,14508844000472858901004302),(1205,9150670557827942449320),(1206,9150666047630171045977),(1207,132505715417264),(1208,3481969),(1209,1089971176791556242),(1210,11806208971939372072977),(1211,34156139369243293977493518),(1212,7084382987553988771984),(1213,118761685803158),(1214,8412683687543608770754),(1215,12617859123),(1216,93698687540876768562208806),(1217,65289669010057027776749704),(1218,7651246166),(1219,1581239),(1220,7896039728446677811286),(1221,8892357587952331268290),(1222,2089335797133173826439968242941962),(1223,13872496542762679066649),(1224,6789163014883785252999),(1225,8053899350),(1226,16710942806),(1227,1085462078800461854),(1228,16711041110),(1229,136355750281302),(1230,8053997654),(1231,7651115062),(1232,19647258394225192691040270),(1233,8486322025257252348046),(1234,1116998270905163831),(1235,133056679297229),(1236,1720479),(1237,13872496542762075086873),(1238,87421509361679),(1239,13208332681418425950255),(1240,16242229475),(1241,8486367051903113371681),(1242,129207784136843),(1243,129207784259693),(1244,129207783759915),(1245,129207784038539),(1246,34155991543079228959498254),(1247,96718529974000387191210001),(1248,132506923581610),(1249,7084261359569871495198),(1250,16710811702),(1251,106114483200145),(1252,36573843362462369484898329),(1253,14430060691),(1254,10671571091),(1255,1117027414004408500),(1256,279794095952431733781381193750),(1257,19647258430258388293386262),(1258,12617949363),(1259,1540213),(1260,1720467),(1261,1933493),(1262,103915594293390),(1263,96218677321870),(1264,1292595222710714416),(1265,15839232117),(1266,15906521293),(1267,1053937981860438159),(1268,1103514963975757970),(1269,106114617516185),(1270,1121513966503526486),(1271,1058442130840871051),(1272,788222854663643278),(1273,1540205),(1274,892989),(1275,1085497268072161425),(1276,1597594),(1277,1855617744771940408),(1278,1612416766616289350),(1279,11806717932574542856224),(1280,1999041),(1281,299615645461891771489036132384),(1282,16308715667),(1283,16712098028),(1284,963870386419859479),(1285,133605092835482),(1286,8855301946026721869968),(1287,74962293209726508034818248),(1288,9039931536143424225474),(1289,8412728726839155589314),(1290,13872496542762007986201),(1291,767614103938161574013628104726),(1292,133056611729438),(1293,8597209675625951494338),(1294,87421510361227),(1295,7711446172624418381967),(1296,133602945089690),(1297,1843401),(1298,1933373),(1299,15839469781),(1300,12987016787981636993041),(1301,1657386792527863856),(1302,15772262554),(1303,12986944727638752886809),(1304,1400655221998616608),(1305,19647110851799450076315670),(1306,6715263390866586460175),(1307,596758433233301074223644999712),(1308,26599578134303431016529942),(1309,10551929440923711389721),(1310,15101173905),(1311,16926990841650492131688462),(1312,12953264273),(1313,12617924767),(1314,1085497268072095913),(1315,8412728726838417309849),(1316,16443154602),(1317,1085492869623087298),(1318,8412683687543608795336),(1319,128657961525405),(1320,15772434637),(1321,10671595662),(1322,1585329197751697440),(1323,129207784300683),(1324,716158662482206859),(1325,3579064711052293357600),(1326,1292563883072307222),(1327,29319698112917294823981078),(1328,1657386792527921249),(1329,26599578080272879938953242),(1330,1094503914349478027),(1331,1585333595798052896),(1332,68915929865478614002499726),(1333,97868280184971),(1334,132506722083019),(1335,12953518237),(1336,36271648796553706417479720),(1337,6789090952341408063623),(1338,1657386792527601681),(1339,1540347076943732806),(1340,4169450606599229489222),(1341,1843281),(1342,9187505488733100589209),(1343,1089970077414260850),(1344,1540287703315832914),(1345,10551929453568162258970),(1346,130307229155533),(1347,4169297444625050714129),(1348,13208413754460270772294),(1349,15772303565),(1350,15101255893),(1351,36574286156395326617550880),(1352,2951794321361710825489),(1353,1925293),(1354,14094516363),(1355,8892389114799325806786),(1356,11437373169657520209951),(1357,7158124924553548415110),(1358,1679499),(1359,16309387477),(1360,12953469085),(1361,1933505),(1362,129204563075099),(1363,12322934004627232448586),(1364,1288047087694594065),(1365,96718234826095207838384153),(1366,74055413859582765645103136),(1367,10671472663),(1368,1261651),(1369,26599578134303431016529945),(1370,70729318567867413383168134),(1371,133602072543379),(1372,4169450606598088638534),(1373,14094409907),(1374,14295728282),(1375,16309305557),(1376,16376029339),(1377,7158129430352400441490),(1378,1089974476333301930),(1379,93469629595694),(1380,12655011418502538395680),(1381,128656551919754),(1382,118208171483271),(1383,299608089085196348100224221206),(1384,7626953570371634206016490371997718),(1385,4169450606599229603872),(1386,12987052816778589241376),(1387,1720347),(1388,1654811),(1389,614427),(1390,16712040661),(1391,680011),(1393,16175161525),(1394,136355684122836),(1395,128654538801323),(1396,1089999767047143628),(1397,8412634141899722317971),(1398,4464548965583463874585),(1399,15839142061),(1400,326709291889890813168877540765267168329758),(1401,136355684122841),(1402,15839092891),(1403,16376537293),(1404,132506923376816),(1405,1482931),(1406,12953403546),(1407,1302678),(1408,111230030661435568656228406),(1409,1925259),(1410,133604824285338),(1411,106115489955993),(1412,132506923475155),(1413,136355885252787),(1414,183632065593358),(1415,1999029),(1416,12618099930801560543254),(1417,1103515515208163498),(1418,1998957),(1419,2039989),(1420,136355684163789),(1421,12617924765),(1422,108207753244613107694452806),(1423,8744783628215627874498),(1424,74962330121231250302075052),(1425,34155991763778153507848224),(1426,34155991763778151360233489),(1428,100615985512595),(1429,1508731716511252494),(1430,1121529363223486666),(1431,16926990841650492131713038),(1432,16308994229),(1433,1544765462204956694),(1434,16242098333),(1435,1089988771796623565),(1436,134703127953589),(1437,34156139337718097458356256),(1439,116009685147786),(1440,8633900480895726542986),(1441,6715331001493094449206),(1442,1116992773347090489),(1443,648596970684858415),(1444,129204563075226),(1445,176476985540622),(1446,614092012926716688527108096178),(1447,1445681871819456526),(1449,14094516383),(1450,103915996922010),(1451,12148097178),(1452,819754099772031030),(1453,55011991501149145550733358),(1454,1392797),(1455,1933469),(1456,792729753027223687),(1457,1085463728873529489),(1458,129205234163866),(1459,73148867577800420365009042),(1460,1654923),(1461,6715403060186576240656),(1462,7084369463005371957271),(1463,133603280724138),(1464,6715331000392441970742),(1465,819742553758810166),(1466,106114214731921),(1468,106115020071065),(1469,788223404620783751),(1471,106115221594269),(1472,36574175471422335722389542),(1473,1116998272919207993),(1474,1450157),(1475,8597218666330316988586),(1476,1040428282691272873),(1477,12617859219),(1478,136355885244596),(1479,1008893188419747873),(1480,1103514961828012178),(1481,106665245663386),(1482,133056813514957),(1483,1855545175863590960),(1484,873796744135131270),(1485,10671595670),(1486,1089971177127100555),(1487,7158124910807975280774),(1488,8929093426470473384082),(1489,118208171581587),(1490,1515701),(1491,11031603344631304355874),(1492,1445686270402904102),(1493,34154552751084675411476494),(1494,116009148244110),(1495,13557293213),(1496,963870386017198219),(1497,8486511180284925698087),(1498,8966144552701491953818),(1499,7932816109807967150113),(1500,13758857389),(1501,129207784546474),(1502,594266230811594681704119533594),(1503,86871082655759),(1504,1504258906229702670),(1505,1657386792259026961),(1506,1008885488952279121),(1507,1080950778497736734),(1508,31133086873864435977625614),(1509,12617969311018801094687),(1510,87421443252359),(1511,160949132097932079029763121166),(1512,26296202859679909463449614),(1513,1504264404458881038),(1514,100954161410866409458188302),(1515,864777994169081871),(1516,58034269170230913495998497),(1517,8929021365024385925136),(1518,38219645765129442846264554911344803854),(1519,8412584591307564245127),(1520,73147133340642768407642226),(1521,564559297937638673671957897362),(1522,11946770591),(1523,96217938993287),(1524,5718823967707441127438),(1526,873801693615481002),(1527,1035914781552861214),(1528,810742502202261534),(1529,864790096045736000),(1530,7084360468456138932288),(1531,7084337941660231131200),(1532,87421443268750),(1533,7158151948349799022735),(1534,864791740279365696),(1535,864778550032515136),(1536,13557530771),(1537,15705194700),(1538,1035945574924869696),(1539,133603548258368),(1540,12416622762),(1541,101716571013289),(1542,1089971177462800554),(1543,12013748371),(1544,136353603281069),(1545,15772434605),(1546,96218878525582),(1547,1008893738108371040),(1548,1585329197751664672),(1549,111225640025577860217970735),(1550,72846340947976033335263408),(1551,176476985573390),(1552,132506923630768),(1553,1013422628717961364),(1554,131957100306544),(1555,788217356300238983),(1556,968370137823658119),(1557,14429667475),(1558,118209245438111),(1559,9187505475537685807239),(1560,71637267540893617756922050),(1561,968383331963191431),(1563,8929070910122409279634),(1564,12617769099),(1565,8929138462467418177675),(1566,1035927975692394550),(1567,12953518261),(1568,12617982133),(1569,12148162730),(1570,945794406802513934),(1571,129207784521903),(1572,1058442130370969735),(1574,64684025391509564325707862),(1575,8892141388778314014750),(1576,12953518256),(1577,1657386790648520752),(1578,111232981829703800906448928),(1579,16712040629),(1580,34155991763778151293124625),(1581,134156593750204),(1582,9187577559522083479736),(1583,8892357580805304238225),(1584,1720477),(1585,8892357587952599728322),(1586,16376045725),(1587,31133049948863736691679246),(1588,13020422301),(1589,9150404799260976144438),(1590,1117015863091470423),(1591,1117015867252736089),(1592,5829855740962542395422),(1593,16175161532),(1594,13208337187767973240879),(1595,131955691233424),(1596,74962330121226302499750032),(1597,34154552733070276633559054),(1598,10671497355),(1599,8929233021562488823895),(1600,96768768655499),(1601,15101263953),(1602,7121271967152904314910),(1603,183632065511438),(1604,9187347845151808798750),(1605,127004197142558),(1606,96768768598155),(1607,103366240977043),(1608,7158183473546855112838),(1609,134705946468527),(1610,1080963972637270070),(1611,918845935957803149),(1612,7121262966551994310710),(1613,8412728725739174199490),(1614,1288055334098952214),(1615,1288055334098952218),(1616,1302675),(1617,1080994218401956011),(1618,1761427),(1619,1080987619922960528),(1620,100615985537171),(1621,7084252339176946802713),(1622,1504313883556061198),(1623,12322934004627232448526),(1624,100615985512601),(1625,9150675058121249792105),(1626,1026944424327266449),(1627,8412584591307564245134),(1628,1116991675178483832),(1629,54408192786748712834834463),(1630,1053945678844510380),(1631,188030850195478),(1632,16175161537),(1633,16174776493),(1634,1026921332368310440),(1635,1089950282312196177),(1636,1121502422705234089),(1637,13872496542763753201720),(1638,1058452577677869231),(1639,123615100178952994481725446),(1640,1654941),(1641,1058442130840756359),(1642,133603280740522),(1643,10551929459066727030809),(1644,824254950485975175),(1645,122407429003676895716900930),(1646,73148424815411904225353922),(1647,873795096478564507),(1648,1022418831984132266),(1649,12148162714),(1650,5030488237821493635886841556418574),(1651,810742502202212376),(1652,1053941280395296874),(1653,103365838479507),(1654,1026919682631098536),(1655,792729753094529159),(1656,98967590600851),(1657,1026926829993558184),(1658,702645114417979425),(1659,963870386016215063),(1660,1008893188151312417),(1661,2951812344557387202574),(1662,9150620988537844391975),(1663,1504242962169978911),(1664,12322888959833321889823),(1665,11437373169657520111647),(1666,10588822941716789379103),(1667,931039112868091513011654033446),(1668,31133049921829493402714126),(1669,1008893184392421391),(1670,1360184405720948774),(1672,11806425149670160719904),(1673,2398346975798534291481),(1674,1771099121151472033814),(1675,2398328957001978265617),(1676,12953428113),(1677,792729753027199111),(1678,10551749296938616569873),(1679,7895918111459421577231),(1681,15772016797),(1682,440758341246273838331061338126),(1683,33618462754481151593722803553762962172834648440864),(1684,2386441102180882785355768267222581574736674848),(1685,963857187447627791),(1687,129758144512155),(1688,1990803),(1689,87421711687819),(1690,1950089428668399654),(1691,8929093428119875035250),(1692,73753441172555982942978195),(1693,8892294512816187367510),(1694,129758144340138),(1695,1026944423118971025),(1697,1657386792259166225),(1698,64684652625860011387723862),(1699,58639654565881044645634186),(1700,136902151151773),(1701,8966081495708430155833),(1702,117570471175457090184601610),(1703,1085496718316142761),(1704,1657428024549310512),(1705,56823682846371937645887520),(1706,1860004240370647057),(1707,10588723865274101784601),(1708,9150675057029187911833),(1709,9187577559522083152025),(1710,16175161461),(1711,13577312604388260708369),(1712,16712097980),(1713,7489887018278237454353),(1714,12953452701),(1715,13873054991866326212664),(1716,3579082699059637731345),(1717,963865983540518927),(1718,16309199036),(1719,132506923434160),(1720,16175079569),(1721,13020659871),(1722,15101198425),(1723,14508844018487257410486286),(1725,1058446529491320979),(1726,963849490866233359),(1727,1085495067035435153),(1728,129203757498414),(1729,534854176681254366302696521864),(1730,1103510565862080706),(1731,1121521666641985730),(1732,1360122824748253201),(1733,11806461178467179749408),(1734,16175177938),(1735,10551929453569168900127),(1736,7158138426005172338822),(1737,14508844000472858901004305),(1738,1445673074652561422),(1739,8634040080387332194393),(1740,15771983918),(1741,1053921484755689487),(1742,7158129427602614665262),(1743,864778000343957537),(1744,26296202859679909463449626),(1745,67132504405819075231679726134323593248),(1746,13208332681419566800943),(1747,436896997509955606),(1748,131951059804241),(1749,26296534923593984359268377),(1750,96218878451854),(1752,819741997224288271),(1753,10551929449170115747865),(1754,75263602025642968384438417),(1755,8892357563211104788625),(1756,35365286378642323902906374),(1757,74962071799250879921062082),(1758,133057015005296),(1759,1089950282311655439),(1760,2398346971401226027025),(1761,1974445),(1762,9150404794861318774800),(1763,15906463915),(1764,13577312604388260847663),(1765,968371788164882586),(1766,131957099749488),(1767,133056612008000),(1768,255035295351214087569393582094),(1769,1080969470195408960),(1770,133056612319334),(1771,1089999768119861319),(1772,91280983642259673844105254),(1773,134702188167317),(1774,500954136914577836717814827453420782338058),(1775,123314123386407213708361757),(1776,11806208971939774726173),(1777,133055269134422),(1778,133056612188246),(1779,526966789557813288),(1780,1090001417723068528),(1781,16174653597),(1782,1292589723743305750),(1783,8929282580954163347629),(1784,103365704106123),(1785,846771848238809233),(1786,16376537298),(1787,1026921331629965451),(1789,1008892638596743264),(1791,64684246680382504472526987),(1792,1121529360337494162),(1793,133056611680280),(1794,8376917447770183825685918350065698),(1795,113643491624268673533354039),(1796,810742502202245148),(1797,105565800366108),(1798,1121499673523552426),(1799,1026919682966642856),(1800,1067478468093370536),(1801,2158003674857811199545077031855264946255767951643041210382),(1802,70730573009529115946352808),(1803,12953493657),(1804,8855148809893817745441),(1805,237499880914958),(1806,1058457524204880006),(1807,1237139),(1808,864774697848676383),(1809,711652310518341665),(1810,1504255606821888014),(1811,711654513232846881),(1812,1080990361923018823),(1814,54408008319310178454085665),(1815,8486367031562886520896),(1816,708166385832406592823859871770),(1817,136902151053457),(1818,8634085138372831223839),(1819,103365502820509),(1821,2398324453952576544793),(1822,31133086873872682381991961),(1823,1058470167917576331),(1824,1090003058870198353),(1825,1089950282312065105),(1826,15906480282),(1828,100615985438855),(1829,16443416730),(1830,129207784521867),(1831,783713756404383878),(1832,134705879621836),(1833,13557538987),(1834,10335936651),(1835,8929278091646307811466),(1836,34155991790799201516257294),(1837,67705712670180088998838368),(1838,103366509650090),(1839,11806425149670160597009),(1840,299615645461891771488432029721),(1841,8264843959342521901081),(1842,1116998823144915064),(1843,12618117929806504124441),(1844,1085492869622939801),(1845,1058446529558601897),(1846,873798945037435014),(1847,6789226075724599992455),(1848,8855473062466562695215),(1849,53802880862786068028850190),(1850,58034047809302028981575737),(1851,864778000075071521),(1852,8966144543903720997018),(1853,73450877491609213990944902),(1854,31133418919791602235424800),(1855,100615985537177),(1856,7932973748439779303562),(1857,7895994686951637770326),(1858,7084351461256682750016),(1859,878307482668359705),(1860,67705232969259177191153689),(1861,11476877451),(1862,96768432914478),(1863,5387097863744825712655),(1864,123709555286161),(1865,16926990787607296603275286),(1866,7969961800084342595720),(1867,11806425149670160793647),(1868,96723215973969593341706272),(1869,8633859946850014077069),(1870,118208171581593),(1871,48060594291948071934803992),(1872,10551785333982039891993),(1873,873794546454118534),(1874,96721223694094330923253792),(1875,8855473083357954695207),(1876,72544035498842526474166311),(1877,129206173687917),(1878,34154552733062029826506769),(1879,72542633375177580191539238),(1880,16926990828142991851642905),(1881,9150593953745940783137),(1882,8264961087019841667105),(1883,31131906138136776894832665),(1884,1121528814205796521),(1885,10588940040805330313248),(1886,75264524628598618792263874),(1887,1292580927314640918),(1888,1540287703248683030),(1889,4665484102188652763256395961466894),(1890,1035927981128999055),(1891,1288047087694561297),(1892,279794096136818100928419864590),(1893,34154552751076428335988753),(1894,1089957978893049871),(1895,1504246260704862239),(1896,673473537104535523494402834440),(1897,8928872712701510950961),(1898,1734183115005916078102),(1899,8928940284290255675506),(1900,136905438937190),(1901,1094492370080809017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574600,get4 s2574600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c18a80270295 0x193433f818d0312 0xc8407a847d0d1a 0x20843de81430276) (w 0x13c0b587f901aa 0x1e6c0ad8133101e 0x1020a1c0630946 0x1ec0ed83cd07e2)) (q (w 0x8b411380b100ee 0x39c077804f0262 0x8dc03d8a1a8263 0x193464e414b8162) (w 0xac43f084350d1a 0x3d4093803b0296 0x317c42581310282 0x78c06a88451046))) (q (q (w 0x1e6c0ad804f0266 0x3bc03184a30056 0xff2093c14301ce 0x5040ed83cd007a) (w 0x8b4118807700f6 0x39c09380b90166 0x18c251814301de 0x13c42288230056)) (q (w 0x24840c0402b81d6 0x19da01ec15b0056 0x248401e80ed1be6 0x23aa015c15b0056) (w 0x634326868d1b46 0xf141f98d82807b 0x9444f38dfe80c7 0xdd41548bec81d7)))) (q (q (q (w 0xe41ee41278482 0xdcc1ba86768263 0x282452e87268287 0x52e3af87f90f36) (w 0x9f4128829109ed 0xd8c338823900da 0x63416986510dda 0x1d7c504832d165e)) (q (w 0xde442787f901aa 0x13321eec79b0fc2 0x25c4338858d0abe 0xa321f9c2a10ca2) (w 0x23c5a743f58402 0x19221fec29f11a6 0xb4c7394435853e 0x3d41b5808113a6))) (q (q (w 0x112e0ca8b93032e 0xa2223ecd1b173d 0xe9226dc28b1d8a 0x1efc0cb41438286) (w 0x285a27bcbf9179a 0x65a395c6350d0e 0xb040a147bf82ca 0x1f846be81438752)) (q (w 0x1d7c07a8912913b 0x34ac06a84f70332 0x2274407829f1afa 0x1f843fc81f50102) (w 0x62c0a48d4c89ef 0x20843de879b17ba 0x23d244ec7f901aa 0x227449f8bcd1872))))) (q (q (q (q (w 0xac3be836f0c4a 0x19cc1b5875f0c66 0x253c19483270646 0x203c14f8c7b04fe) (w 0x148c06a87bd1086 0x22be3f087f903ea 0x10a0a1c4f70286 0x19d4111804387de)) (q (w 0x19cc31f84451da2 0x2102111c2a104fe 0x88c422882311ce 0x38c40a2889d0c6e) (w 0x7d413f86730c66 0x13dc5ee80f70202 0x1f840a187410542 0x1e6c3fc80d50a46))) (q (q (w 0x253c21f801e8447 0x1df4537880f18f6 0x1ef4421879b0446 0x18cc31f80d51042) (w 0x1d04150827f0ce6 0x1f843fc81f50286 0x3d457f401f89ee 0x220c2ef8de28447)) (q (w 0x98c42786590de2 0x19d42c68537082e 0x22b437b87bd1086 0x29410f81f504fe) (w 0x9fc339863f014e 0x10fc06a81f50542 0x88c18a831705d2 0x9fc337862f003e)))) (q (q (q (w 0x13dc0a187410542 0x7e3f087f903ea 0x112a0a1c16511cd 0xa7c0b285e1125a) (w 0x1fe406a88230726 0x203a10fc8470fc2 0x88e00f821f1282 0xbe4131c0dd05c9)) (q (w 0x8e473984e706ca 0x22b40c5827d028a 0x24b4469868d0c9a 0x88c3cd80d50bc2) (w 0x1f844a0880f053e 0x23c00f88470bce 0x7e111879b0fc2 0x29a111c44509f9))) (q (q (w 0x18dc21f858f0086 0x40407b81ef1a9a 0x345c2668c7b00be 0x1ef43cd8d1f1c62) (w 0x193414f87f91042 0x18f44b8868d115a 0x7c19088d30d26 0x10e3a080d50fc2)) (q (w 0x208c02181650895 0x7c190829f0ff2 0x2f92021c0d50fc2 0x9ec188823905a6) (w 0xa7c3fc821f03ea 0x234c346867f115a 0x3543f0801f0642 0xe4c04788ae843f)))))) (q (q (q (q (q (w 0x87c3cd80430fc2 0x178469f835085f3 0x7c1c988451046 0x105e5048c9c86a3) (w 0x211a225c4d51d21 0xbe602182f906a2 0x17c66786ad1bb9 0x258c0c5827d0202)) (q (w 0x193414f88210f7a 0x25c43468953115a 0x234c34a88fb0d26 0x1df4420808f01aa) (w 0x1f8400f83210ff2 0xbe4015821f0f36 0x87c3cd84170086 0x354469868d0c9a))) (q (q (w 0x10e00f83210fc2 0x2b1210fcd1911d9 0xa844de42f982b2 0x213c3a08d1f0a6e) (w 0x245a10fc34b043e 0x211c0fa821f1412 0x1f843fc80d50bce 0x10c407801f0642)) (q (w 0xa441d3421f830e 0x1f8406a8d6b1aee 0x7c10f8ac50472 0x2824021880f06f2) (w 0xbe44764351830e 0xde400f821f06a2 0x35ca00fc043101e 0x203c1bc821f9046)))) (q (q (q (w 0x7e00f879b0086 0x10e1a983031401 0x1df217cc379074d 0xd0c6a243518296) (w 0xe641758626882f 0x1c8c2fd871b0d2e 0x149a27bc2a50546 0x1a4c44789710ab6)) (q (w 0x14dc27b839d0d1a 0x210c06185df109e 0x212442680d50f7a 0x142431c455b908e) (w 0x223c4b884f70a4e 0x267434686930a6e 0x30c2ad824b1d4a 0x211c4118311062a))) (q (q (w 0x30e42187bd01aa 0x213a27bc24b1d49 0x35842b885c9072a 0xe641b5861b0c32) (w 0x19fc4b8868d0e22 0x213406a80c30d06 0x306442040c3908e 0xe5606a84a309ae)) (q (w 0x21342f38edb0185 0x30e407801f0ff2 0x14262bd84051295 0x27b22adc71d0ad5) (w 0x92c465828b044a 0x109c64188408c6f 0xffc31b808117a6 0x156c2be871d0ade))))) (q (q (q (q (w 0x3794125850914fa 0x168c00f88451046 0x1fe4194875f125a 0x220a2adc953101e) (w 0x97445886f30c1e 0x12e41f58a610b1e 0x13bc278843b09fe 0x35441087bd1086)) (q (w 0x1b3437b83230656 0x1fe419480c30ab6 0x3544208a55101e 0x1df4061855b0d9a) (w 0xa9c21f8d5084bb 0x1d04153839b06d6 0x354411825d1a7e 0x156c37b868d108a))) (q (q (w 0x1fe4194875f0186 0x357c420425d901e 0xe6c1b882610a06 0x5ac0158741054e) (w 0x1b3437b839504ba 0xc8c3af855b0d1a 0x210c4968329064e 0x203c3fc80d50f7a)) (q (w 0x92c4bf402b8186 0x97633f8de50622 0x208c34684f71bc9 0x30c2d1802b01aa) (w 0x232a1cac01f101e 0x1e6c112818b0102 0x2d240a2816519be 0xe041be82d30cee)))) (q (q (q (w 0x379412e83110496 0x208c1ca864d0cfe 0x168c00f87f901aa 0x2622015c02b0186) (w 0xe941d3892b0a1a 0x30c1bc802a8187 0x1e6a015c02b003e 0x2bec2a940c38316)) (q (w 0x15c4302425d86c2 0x19444b8843f0b1a 0x2fec0a2879b0316 0x2d945c587411492) (w 0xabc49982b50cee 0x49c14480810522 0x354411824b1196 0xac0f6801f04ee))) (q (q (w 0x13921cacde5024f 0x52c476834b1822 0xb745ef83a30642 0xffc0ad877d072a) (w 0x23d404b8741150e 0x7c42282d301b2 0x3543cd814500ce 0x18646b388468297)) (q (w 0xd244278de50bce 0x90414183a30642 0x193c452814b06c2 0x211406a80810316) (w 0x1e6c0a28127003e 0x28243c7871a8297 0xe8c19084170bf6 0x175429b8ced055e))))))) (q (q (q (q (q (q (w 0x177c30c884f0b92 0x211c3cd884501aa 0x7c1b082410bce 0xb745f182868507) (w 0x208c141835d01b2 0xac0f6801f108a 0x49c6f2814b028a 0x204146414b82ca)) (q (w 0xc8420b875f165e 0x35473c82af0746 0xac0f688450ff2 0xd94120836305a6) (w 0x87c3cd801f0296 0x2c846648cec8297 0x87e120861905fa 0xde4093814b1bc9))) (q (q (w 0x10b42828840824f 0x186c2b8858914c2 0x203c06a839906d6 0x17ec38b8971024e) (w 0xe641b586190b92 0x211c29b880f01aa 0x49c2ac8de50bce 0x2a1453088408297)) (q (w 0x161c30a882f0ae2 0x17ec2ff85c90946 0x1a4434988a512e2 0x179c42385370296) (w 0x39120a5c5591bca 0x3584503882f06b2 0x52c4ce42838ba2 0x15646f28d4b0c1e)))) (q (q (q (w 0x1cd4552414b824e 0x19343cd8d290316 0xdac1cd868d1d06 0x35458b85df0aa6) (w 0x232c0408127101e 0x7b412582890522 0x7c0a588490056 0x1cd47418d288693)) (q (w 0x232c09380d506d6 0x7b412582890522 0x7c0a588490056 0x79c66982d08697) (w 0x154c03388f503c6 0x49c2c38b651716 0x7b412582891196 0x7c0a588490056))) (q (q (w 0x105e04e879a872b 0x514033818b11ea 0x232c04087351692 0x1a34326802b03da) (w 0x21241a4892d09ee 0x7c093880f0296 0x12e61ca882301aa 0x3540a2815d0185)) (q (w 0x30c1a58b488187 0x204061c3950972 0x193401581ed1196 0xd2449684f70d1a) (w 0x49c407814b1092 0xd2e41180d5003e 0x211c2db8b150c71 0xa24148834b0bce))))) (q (q (q (q (w 0x213c01581ed0496 0x24b427b869312e2 0x203c0a588490692 0x208c06a801f024e) (w 0x211c2f380c28697 0xd2c2b585710c72 0x1a34349864d12e2 0xd24427892d09ee)) (q (w 0x232c14480810522 0x203c0a588490496 0x7c01581ed024e 0x185a00fc0d51046) (w 0x2702015c37d1492 0x87432b40c38496 0x14cc1f88130824f 0x152c10080af051a))) (q (q (w 0x212c0618de4815f 0x15d40154131803e 0x14444d8852f0496 0x4c600f884b0262) (w 0x150c37486a70051 0xffc2fe85fb07d6 0x2294427892d1aba 0x1a3434885e112a6)) (q (w 0xa44407842d0736 0x353c522836b11ca 0x19dc2a982130a96 0x148c06a802b181a) (w 0x14442ba856d1362 0x22a20a5c01f1096 0x16742cc82910a6a 0x7c639884a843b)))) (q (q (q (w 0xd2e63985108693 0x1d041a5836b1b81 0xd2e40780d5058a 0xd2633b837d0691) (w 0x1f841a4834b1a9d 0x26c400f884b0262 0x14440a582470472 0x212c28885751546)) (q (w 0x15c002414b803e 0x8f611e869080af 0x175c30c886f18b9 0x1d047258c5e8697) (w 0x203c1b5835b1b82 0x208c45f8cc10c36 0x15d43f0884501aa 0x270411c801f1096))) (q (q (w 0x4c400f884b1bca 0x8c41a441318296 0x27046b788e5048e 0x4c40a5801f1096) (w 0x34344e041319bca 0x1b4075414b9ade 0x23c1ee424784a2 0xe7c3f082470f36)) (q (w 0xe8c11a8c21068e 0x7c42582c306f2 0x23d44718416848f 0x172436b80db0caa) (w 0x210463788b509fe 0x2043af884f01aa 0x36c6b68c1c81b7 0xa34640859f085a)))))) (q (q (q (q (q (w 0xc841cf88451046 0xe8c1138235068e 0xd4206dc3790586 0xd940a28b5d0e6e) (w 0x91c1bc836105a6 0xe8c190834701b6 0x4c43fc86770586 0x36e00f884b06f2)) (q (w 0x160415e85e712d5 0x212c1cf813103c2 0x17545004235803e 0x4c411a80db048f) (w 0x18e1fb806281b7 0x18a11acb0509d5 0x8d40ad8167189a 0x10b445a840b18de))) (q (q (w 0x1544631859f1082 0x3542bf83cd12de 0x174c2e4884f108a 0x34ec5f6824b0492) (w 0x19dc30d88230baa 0x4c449686190baa 0x177c00f884b01b6 0x40466740638262)) (q (w 0x21411ac18b031a 0x3234205861c857b 0x1d046ef82bd0f36 0x21042168c5f09fa) (w 0x25bc2a88c630b3e 0x144c55f83cd07c2 0x210c45f8af70bce 0x1fe441088230f7a)))) (q (q (q (w 0x34ec1c1877d108a 0x23ec346864d06fa 0x177c49683990d2a 0xdac00f884b0262) (w 0xb0e06d880f01aa 0x24b42cd823d0731 0x17242e88613109e 0xdf433b8d3b0586)) (q (w 0x212c06a806306d6 0x36c4078131003e 0x8f631d8dde80c7 0xa7427e898f1c25) (w 0x1d04420808714ce 0x254c452863d11f6 0x1a542168c5f1316 0x87434686910d26))) (q (q (w 0xe0c30983990efa 0x2084411884306d6 0x8762e4884501aa 0x15fc2ba85b91805) (w 0x213c496821d0c36 0x212c3fc85d10ba6 0x36c4078131003e 0x87610980630fc2)) (q (w 0x14c2cf822d027d 0x13f43af84a3085a 0x154406a8aed09f6 0x21c14e80228587) (w 0x8b42cf8c5f0e82 0x128c6378053027e 0x18ec38585fd131e 0x13c42778ddf0d46))))) (q (q (q (q (w 0x208c42188410586 0x254c10988451042 0x1a4c31e8691114a 0x1a342fa869511f6) (w 0x15441f080d50732 0xb0e04089448047 0x291c1488a0919ca 0x15440118c63183a)) (q (w 0xc541e680f301ea 0x144c0fa8abf11be 0x208c2f38d31108e 0x7c42588450ff2) (w 0x17d433f877d0262 0x203c06a83990d1a 0x1f8445f8af701b6 0x212c30c836b0706))) (q (q (w 0x4c42d1899d003e 0x4c433b821d1a96 0xd82011c06301b6 0xdf41a48ce30ee2) (w 0x4c401181e305ba 0x7c4258dc300c6 0x8e0fa8984803f 0x1a92031cb010fe5)) (q (w 0x1a9206dc4a50952 0xb92098c4370862 0x2e6210ec46d08d6 0xd264658b490076) (w 0xe9c1d2822d1c1d 0x2e742f389a286a3 0x277c10843958492 0x179c40043dd851e)))) (q (q (q (w 0x26c5b843e187a6 0x239a1f8c7bf013a 0xfc61f887f70ffe 0x395a1fbc57515c9) (w 0x25145ce83491c3e 0x23dc529434982ca 0x1d5c3ba893f17ce 0x1fec13b81bf0372)) (q (w 0x2d0c0ca441787e2 0x65c65088f68863 0xd2221bc27716e6 0x168c3fb8437013a) (w 0x47c4a24349891a 0x10de04e8349003e 0x2dcc5ce8951124d 0x168c1a4801f086e))) (q (q (w 0x201c0ae8a048693 0xf0c03f44378692 0xec2aa80b51736 0x167c49381ff0066) (w 0x2d8c15c8249051a 0x10ec39c88051b5a 0x9dc2168b5b087a 0x177c2f383f10ff6)) (q (w 0x2d621b8349100e 0x25244a2809d124d 0x105c5b54437886e 0x59421b80f51262) (w 0x177c49787fb016a 0x20041e983f10bd2 0xd244cf88070bce 0xd2607a86ee816b)))))))) (q (q (q (q (q (q (q (w 0x29427f863d0da1 0x105e2588bc887e3 0x1bf221bc4c11b75 0x1fc45c584b982d2) (w 0x83a275c207106e 0x20dc3f884eb0492 0xe0400a420f840e 0x83e0fe820f06fa)) (q (w 0xa3c275c0671ca9 0x14be124820f0a1b 0xa24605826b0029 0x397418f42ff85fe) (w 0x21f44a38dcc8a87 0x1e9c0d58d088a97 0x20404e814507fe 0x232c1258b650ade))) (q (q (w 0x15564d888711b7a 0x21dc5ea83ff0add 0xe6c346860f12a6 0x20404e87a70356) (w 0x15541b58357051e 0x152c14882b10e92 0x36f22a5c9b110fa 0x904144826f0ad6)) (q (w 0x17c4425854b002a 0x83c2f585ef1362 0x14bc16f86fd05b2 0x150a137c9871036) (w 0x83c137831f05fe 0x9be1258c24841f 0x224c1cc420f841e 0x336403386fc85ff)))) (q (q (q (w 0x12e2297c20f051e 0x19ec1b4852f040e 0x6ac47544b9841e 0x26c3a4881b0f4e) (w 0x204049829117c6 0xc6c14782891a8e 0x20dc1b584b905b2 0x83c33d80f510ce)) (q (w 0xa3c0338d468973 0x12e41b083650636 0x83e137820f106e 0x9be40f81a10f15) (w 0x201c3d480ad120d 0x220419588d28637 0x204225cc807103a 0x2d241a0452f9c42))) (q (q (w 0x41c12788ce8a87 0x152e2708b34820f 0x277a2aac5b909cd 0x25aa2adc40b00d6) (w 0x9ea2c0c1e10b02 0xf6c299427b853e 0x27942b28c0287b7 0x186c37685b789ca)) (q (w 0xacc5c445d186f2 0x18ee6ca839a8c6f 0x11e420a83eb0d49 0x13f42c6858f116e) (w 0x18ac69f885b0876 0x22404680fd0e96 0x23ec0c581891552 0x1a543b5864d12e2))))) (q (q (q (q (w 0xe6c689868d0d26 0x21ac43488390fa2 0x163232bc0ad1076 0x26645724659912a) (w 0x141233bc3c9150a 0x20ec435867719ba 0x284c2814677891a 0x19de41d886b0cee)) (q (w 0x19ee0b387bb09cd 0x4fa09ac48d0269 0x140c22a404d809a 0x35bc11888e488ab) (w 0x35c068813e8463 0x29f41a685e308e2 0x14e1e283c300a6 0xa7c52a825f0dad))) (q (q (w 0xca45e74683811e 0x1ba61ff8eaa8d5b 0x23c12f86b707c9 0x2b443488390fa2) (w 0xcac51888de87cb 0x1bc61c18e368ddf 0x1bce0f381e30b9d 0x1c5e475830d129d)) (q (w 0xd840a2823911c1 0x5540be47239ce6 0xdac75d818a8e83 0xa7c7398723028a) (w 0xf9c11e80208e47 0x10a405384fd09fe 0x254c31e88fb04fe 0x1a343498695115a)))) (q (q (q (w 0x13543f34021887a 0x16c43e7423d899e 0xca418a44d58b52 0x242c4ba475f81ee) (w 0xd023b8c29d0106 0x1c6c683477d811e 0x3afc483478f8dce 0x6ac76547bd820a)) (q (w 0x1f8615687128f9f 0x1fc616c87d70512 0x1fe61e981a912c1 0x1d843ce81a70a5d) (w 0xf440a7452f9cee 0x21161c08bb89047 0x212664e895919fd 0x2162433c08f0f45))) (q (q (w 0x15aa437cda9178a 0xaec1d448838496 0x225621f84289127 0x1ce22a2c3e90a89) (w 0x3ec24a489d810a 0x1bb2457c4ad1153 0x32c43b348cf95f6 0x1e960d081b30f4a)) (q (w 0x9941608a491c29 0x9961bc86190576 0x2c64601848315d1 0x1c9a476c5f111b3) (w 0x380c25b817782ee 0x28643c4832b009a 0x56c42d8dcf0dea 0x25340368c2d028a)))))) (q (q (q (q (q (w 0xc241b183cd18c6 0x11b418383031492 0x1c84241849f0932 0x2c6460188d9171a) (w 0x2204056883b10c6 0x2ba2036c8ed100e 0x18042eb87af14da 0x394a036c06d0bc6)) (q (w 0x89c6058c81018a 0x37d4574848118ba 0x2bdc30a86190bc6 0x3162a782b30b3e) (w 0x29fa113c35b19bd 0x1b458b86bb018a 0x2be15980ae860f 0x2b2a184c1651b95))) (q (q (w 0x20ec1598227173a 0x18043ea840a8c03 0x89c1838b1909d2 0x18641c08a7f0566) (w 0x1862183c83b00da 0x1b6183837d00da 0x12c37089fd046d 0x1dac2b0864f067e)) (q (w 0x23c71e882b0316 0xf4c0a281651432 0x2400388791cae 0x376c56084e6860f) (w 0xf34054813f090a 0x44c18f82370aa2 0x180641d833f0096 0x160457383070b9d)))) (q (q (q (w 0x17bc2f8899f1baa 0x17d4185806d0682 0x80c57385ce860f 0x17d42f783070b02) (w 0x80c300430780da 0x2b9c3b585cf1632 0x16046e7854b0962 0x17bc19c85f1133e)) (q (w 0x1b41a08863060e 0xc1e2f288810616 0x10b412f86b71781 0x1d2c280829d0106) (w 0x1f444318d3f148e 0xd0441d88691072 0x38f4701454b80da 0xd0450c872d0a96))) (q (q (w 0x18062f78dd500da 0xc7437a8e551289 0x18044d481650f76 0x373c42d8ae71632) (w 0xce4032899f0b02 0x220405683070bde 0xc1e036830b0bca 0x1ee42c0cafb05c9)) (q (w 0x1eec4b9860180e2 0x1aee4d481650c3a 0x139c27487bb0c01 0xd6c66182508c03) (w 0x3032396c60102d2 0x34743a547d583ce 0x1dac3468d3f0c9a 0x2b441d8d130732))))) (q (q (q (q (w 0x32f417e855290f3 0x25ca476c7d50c32 0x21e40a284e70f76 0x218c39688ed06d6) (w 0x1b435d8a190682 0xc1c40388810656 0x1cb639688ec90f3 0x21e447ac81d06f2)) (q (w 0x1cb243cc30700da 0x327a396c06d060e 0x1b447bc341028a 0x389421680bc9217) (w 0x23c213806b11c6 0x13a41ff8c970816 0x1a3432689531216 0x373c53f832b0732))) (q (q (w 0xde41be83810706 0x1aec50c872d06d6 0x201c03683411632 0x216c44080ad060e) (w 0x178c57440bd90f2 0x19346d94879878a 0x356c34689991c06 0x21e41e680a90696)) (q (w 0x167c2cd841d0c26 0x1cb41c08a7f0a9e 0x373c35d8a19162e 0x218c05680bd073e) (w 0xc1c03683411076 0x201c35688f4817b 0x2f4148806d015a 0x375420b8880860f)))) (q (q (q (w 0xc2c2f785e5133e 0x2b41a0808f060e 0x1b43be430780da 0x345408289988697) (w 0xd042f08dd503ea 0x1b405e8291015a 0x8c13f439f900e 0x258c3468105115a)) (q (w 0x2b41a0832b073a 0xd2c03680bd0522 0x23d41cf8881100e 0x2a4079402380da) (w 0x2408981410272 0x1bcc032822f045a 0x152c573885b0b9e 0x22046e78b19170a))) (q (q (w 0x261c4cf8b351baa 0xc2c2f785e50be2 0xd04183876b0046 0x8e03680bd015a) (w 0x2e14573831d0329 0x8c3d481650d76 0x318a011c06d017a 0x5a437a406d9426)) (q (w 0xc1e4be8c02817b 0x1234574434b9632 0x184c1b0439f8786 0x20bc5728b911946) (w 0xf7a20bc3c50786 0x105a2a5cca30faa 0xc2c01180091332 0x173e1e18ae8882f))))))) (q (q (q (q (q (q (w 0xe7e1e2839f082d 0x201c2f883c50b9d 0x79c172439f873e 0x2400387b904a2) (w 0x240038e56882f 0x1a3451283988de7 0x59450c8a830c9a 0x373c19586f3028a)) (q (w 0x1dcc2a588811546 0x218c1cf80ad0046 0x1bce6f288071076 0xe041ad8b7b14fd) (w 0x2b9462b861b0e5b 0x51450c8a870e96 0x1ebc72b89a907fe 0xf2443ccb9508e2))) (q (q (w 0x2b4011887d0de6 0x23aa379c009000e 0xa7c082808f144a 0x2a8c4d48dcf1432) (w 0x21f41e48b9508e2 0x379400480ad0046 0x105e20b897291c7 0x105a47ac00902ca)) (q (w 0x152c55144178012 0x2a0c326868d0972 0x23d450c8417028a 0x1bcc1a088e30ee6) (w 0x2b4011887d1bca 0x201c41d8863073e 0x218c1cf8306882f 0x186a379c4171076)))) (q (q (q (w 0x2a8c6e787230e6a 0x12e4700872291c7 0x12e6011887d1b9e 0x94425c837911d9) (w 0x1934471868d0b06 0x21f4379808f0316 0x2400380ad0046 0x51447a8a190682)) (q (w 0x23c20d88e28973 0x139c2748463079a 0xd0447a8a190972 0x24056802310fa) (w 0x105c41d8863073e 0x338c2f185dc8973 0x185400483c91722 0x106e20b84e90836))) (q (q (w 0xa9415180fd0df5 0x19541ce81890316 0x17242fd871b0d2e 0xcac2f686191966) (w 0xb9c1be8b171102 0x21f443488390fa2 0x201c00d80ad0046 0x59450c8145082e)) (q (w 0x3b4c32b42e79b9e 0x51430c836b0e5a 0x201c011887d0bba 0x59450c83c90972) (w 0x178c20d82e71b9e 0x195415e42e7882e 0x314438086a517b6 0xc0c53084b50966))))) (q (q (q (q (w 0x22042ee8cb3151e 0x172442d843b0bc6 0x2a8c50086770ae2 0x1e2417383930bda) (w 0x106c0b2815b1432 0x20e43e883c9081a 0x2b4011887d10d2 0xc1c25c8417100e)) (q (w 0x20ec431839f082e 0xf2443c85f1057b 0x1c056802310fa 0x118c5b342e78012) (w 0x2401183cd1806 0xb9c41d8863073e 0x216c33b8b9485cf 0xd0415e833b1546))) (q (q (w 0x23c391430785ce 0x186c50c83590677 0x17c472b8b9502ca 0x1c056802310fa) (w 0xb9c1a082bd0012 0x2862183c3071b9e 0x102c601861d076a 0xb9c1a0800710fa)) (q (w 0x1dcc19c8dcf079a 0x218c41d839f060e 0x2d0215ec2bd0046 0xc1e37a82e782ce) (w 0x139c54e8b8d105d 0x5a46fb81e30046 0xaf413b830710c6 0x20bc3908368860f)))) (q (q (q (w 0x139c2748a9d00e2 0x1794183433982d2 0xe7e33d86f4860f 0x29fa05ec1670179) (w 0x2ea446943b58702 0x106e13b867a882f 0x1dca25cc2bd0dea 0x9141b34657953a)) (q (w 0x30ec5b442458702 0xaf405e83df18ae 0x12e432b83c3060e 0x195e431883b0046) (w 0x195c0f382e50489 0xaf405e84b9001e 0xe7c0118339060e 0x13a2122c277057a))) (q (q (w 0x9246fb8a9d0ab6 0xaf405e8863173a 0x1d2a183c2450682 0x1adc6da86971cbe) (w 0xf4c494842518fe 0x180c6ea83a10a02 0x21f420584190bc2 0x35c22d80ad0046)) (q (w 0x379427483ff01a2 0xe0453f836b194a 0x338c23485dd06c6 0xc1c37a84e701ba) (w 0x18521cfc2bd017a 0x8c1cf882f172a 0xaf418386f5194a 0x87c1b143079b9e)))))) (q (q (q (q (q (w 0xd04183837915fa 0x218c15e80bd048a 0x29c402e40238046 0x163c23c84f10952) (w 0x1adc21d8a5509fe 0x2ba210fc7010dae 0x16342b88add166e 0x208a122c501085a)) (q (w 0x28ec24a84930292 0xffc70183d501f2 0x134c59684d7081a 0x87c42b82450946) (w 0xe6c3c2868d0c9a 0x2184431836b0706 0x183c41988310f92 0x1b1435b848d0046))) (q (q (w 0x2ba210fc5f50e02 0x18642eb861b172a 0x183c43b821f048b 0x2ba210fc48d0046) (w 0x186c30c857f0bae 0xb142cf42bd891a 0xc1e216843d0e8e 0x2ba43d784190b31)) (q (w 0x22ec6ad85d70c26 0x13fa1cfc54f0946 0x13d415e839f060e 0x1b5c24680230c1e) (w 0x2f046ea42bd8a9e 0x111c26985e1089a 0x183c4198863085a 0x3af428043078046)))) (q (q (q (w 0x87c15e8857060e 0x20cc4318ce90426 0x1adc0c380230c1e 0x12341c08244843f) (w 0xaf458b821e857b 0xaf615c859e843f 0xc1e21d88d910ed 0x186c46c8b9507bd)) (q (w 0x36121cfc48d0c32 0x183c41985dd0792 0x395a1d0c37d0046 0x40c1f3807500aa) (w 0x2940a280c10852 0x2aa40428ec7014e 0x140421684530e8e 0x20bc03784690902))) (q (q (w 0x218430a8b9515d2 0x183c41988310f92 0x124202ac48d0046 0x2240468423029e) (w 0x13ec2178ddf0fc6 0x215c53384ab09fe 0x193431e83a100aa 0xe6c3c2868d0d26)) (q (w 0x1f24430836b0706 0x1b5c36286b71062 0x8c307821f10f6 0x17744228e5080ab) (w 0x15430c839f03ce 0x17bc6ea4055843e 0x2262c7853700eb 0x19203acbc100e9))))) (q (q (q (q (w 0xae42f7828d040e 0x1d404080850e8e 0xfe41a0808910ee 0x200c43087c91062) (w 0x8c307887b0656 0x254c02a8697073a 0x1d636889710d9a 0x375429a83d30b59)) (q (w 0x1d1c15c85ef0b3e 0x10b421d843d10ee 0x1b3448f888f00ea 0x1f2441883f90682) (w 0xcac40184ab10c2 0xe74011860f10f6 0x186203ac0550d2e 0x12ac03a84ff060e))) (q (q (w 0x21ec1cd836b091a 0x8c30780550d2e 0x2266ac885680eb 0x21ec199876700ea) (w 0x8c307883310c6 0x15602a8697073a 0x304081816f00ad 0x2aa40428ec7014a)) (q (w 0x1d62f08dd480af 0x241c32888ff1782 0x30600782e6814f 0x2aca0a7c91f1621) (w 0x2864199890f0b4e 0x4747018d97028a 0x373c1b58113063a 0x183c2f2887b06f2)))) (q (q (q (w 0x87e2f88de50046 0xb9e18f83591cad 0x80c2f88ae7043e 0x33a4060883303b6) (w 0xdf4011860f0702 0x6840b28a18843f 0x1e141bc8dcf0f4a 0xc1e011860f0706)) (q (w 0x140414e84530e8d 0x2ba450c848100aa 0x215c0cd833909ce 0x19472a831d080e) (w 0x87c003816916d2 0x17bc6f28ae7060e 0xde46e783810be2 0x8c30785e510f6))) (q (q (w 0x2b9c18c40558682 0xc6623184e6843f 0x5a41c0821f00a9 0x28640b28e56843f) (w 0x379450a85a71cce 0x87c2f88e030046 0x1a34348891f114a 0xcfc70181b30732)) (q (w 0xdac06080550642 0xe0467483791b9e 0x21ec1c1878506fa 0x156011860f0bca) (w 0xb9a060c2df0211 0xcfc06081db0226 0x92428640c183fa 0x1540fe88330182))))))))) (q (q (q (q (q (q (q (q (w 0x8c307838119d2 0x375a02ac5f106fa 0x1a3448f84910bde 0xccc48783990b4e) (w 0x379402a8e031b2e 0x373c1b583070be2 0x183c2f2887b06f2 0xf4c03a40558046)) (q (w 0x16c426a849710f6 0x247c6f28dab01f6 0x200c19483990d1a 0xe0c3c281b300aa) (w 0x373c1b580230c1e 0x3062f1807586f2 0x14dc42b8c6310ed 0x17ec4c781f90946))) (q (q (w 0x188c2d48665121e 0x51c4e980270632 0x3dc0c681450292 0xc2450c875f1a26) (w 0x30443d8ca505ca 0x1f24431827700ea 0x33a410988331062 0x19fc326837d0702)) (q (w 0xe6434888a50d1a 0x6cc02a88030652 0x8c30783830f0a 0x1d61bc8dcf06d6) (w 0x183c25b850310ad 0x22ea084c4a30046 0x42443d85030bc6 0x8c30781290946)))) (q (q (q (w 0x3dc35d8a188213 0x21ec48785a913a6 0x6cc03a81090182 0xde46e7836b0652) (w 0x15440183830f0a 0x2ad203ac0230c1e 0x26a430e87bb1876 0x3752060c16511ea)) (q (w 0x237c00f81f50bda 0x1a344e9867f020a 0x68448783990b52 0xcac1c1878506d6) (w 0x8c30780551006 0x2862084c3791b9e 0x20cc1a081090182 0x8c307805506fa))) (q (q (w 0x274c07a81948213 0x5941b5890f0b52 0x183c02a88030656 0x7f61bc8dcf0046) (w 0x22641981bb0111 0xf7c03682270631 0x18542808a850a16 0x5ca036c381098a)) (q (w 0x333c31580e500e6 0xfa46ef86430c5a 0x1b442b88b709f6 0x3f408285ff003e) (w 0x192c45288fb0202 0x1a4434a8a1913a6 0x16a42e685cb0d1e 0x243c1cc81fd0b92))))) (q (q (q (q (w 0x21ec19581090112 0x20c43e4886110c6 0xde46e7836b1066 0x33a410983830f0a) (w 0x154401837d0702 0x8c30780750ece 0x139c1e98a7680e7 0x247c1cd8291044e)) (q (w 0x20cc36b86cd0d2e 0x37941bc8dcf06d6 0x8c30780730bc6 0x1e140dd88771832) (w 0x183c1bc8dcf0706 0x1cc2f08dd50046 0x166c30980c48113 0x33a4044854f0566))) (q (q (w 0x8c307837d0702 0x298c50c408980e6 0x25cc1e9814502ca 0x2b9c2f0867b1baa) (w 0x15440185e31bca 0x1e140dd838100e6 0x2241bc8dcf0706 0x3742044c0230c1e)) (q (w 0x215a062c29d0106 0x1d9c0398089025e 0x1ce011860f00ea 0x31da044c3d30b21) (w 0x178c2ee83c50696 0x218c044801f00da 0x154401837d1066 0x8c30780750ece)))) (q (q (q (w 0x1b603984a30a02 0x377c352844309f9 0x1a5432688fb046a 0x12d425983990d1a) (w 0x10f405340e58656 0x39443d85e31bca 0x21843a3806d10ae 0x373c1b588310f92)) (q (w 0x200c1c1878506f2 0x1cc011860f00aa 0x3962a7859e80db 0x21dc458844101b5) (w 0x1f24430842d01ca 0xe6419180a71062 0x241c475864d0d1a 0xdac2f18de5020a))) (q (q (w 0xe0467483791b9e 0x1cc02a880306fa 0x29e011860f10ae 0x377c352842f09f9) (w 0x1a5432688fb046a 0x12d425983990d1a 0x215c053887b0656 0xdac41887c910c2)) (q (w 0xe0c3c283791b9e 0xac403980551006 0x8c307838119d2 0x20cc4318d3f06fa) (w 0x8c30780750ece 0x21dc0828ec8814f 0x14442f680af1bca 0x33a41bc8dcf06d6)))))) (q (q (q (q (q (w 0x154401837d0702 0x3754011860f0e8e 0x36d2036c0a700da 0x2e742388b3f01a2) (w 0x18342eb822709ce 0xd3402782b1046e 0x33a441985e30456 0x1d9c02a837d0702)) (q (w 0x1d1c03984a300ea 0x183c0368081010a 0x10ec69340a78046 0x21dc6bf834a815f) (w 0x25c447d822b015e 0xe6400f86930d2a 0xcac25584b50966 0x218c6ea80a710f6))) (q (q (w 0xdac419883110c2 0x15440183791b9e 0x2143a382b100e6 0xe04674806d0102) (w 0xfd41be80230c1e 0x33a404287470562 0xdf4011860f0702 0x366a053c06d0102)) (q (w 0x1b405388571a7e 0x1d43b3883310c6 0x76a036c0230c1e 0x29e0cd8bf9021a) (w 0x29c04e893f0e29 0x1b450c8165173a 0xdf41c08ce91066 0x183c03a876700aa)))) (q (q (q (w 0x34fc3a3406d8046 0x20cc0dd81b710ae 0x173417a40a78f0a 0x62c05281d902da) (w 0x1784326863d10f6 0x375434686910d26 0x253c4d08717061e 0x1a2404180c50736)) (q (w 0x10b43a38a19053a 0x21842808d3f0182 0x84c3c2836b1066 0x1b41a080551006) (w 0x1d9c03984a3014e 0xdf41c08ce900ea 0x183c1c183791b9e 0x23ca057c8630046))) (q (q (w 0x18044b940c582ca 0x29c02a806d0cf6 0xde46e788630706 0x8c30780750ece) (w 0x29c03688f681a3 0x218c1c183791b9e 0x8c30780750ece 0x19340628a1901a2)) (q (w 0x12ac1cc801f0d1a 0x154401836b0656 0x1cc05380af10ae 0xde46e780750ece) (w 0x218c011860f0706 0x36e2f1887a81a3 0x396011860f01a2 0x3cc4b2816706d1))))) (q (q (q (q (w 0x175c6ad87728213 0x4f2097c3c50792 0x23c01e416d869a 0x3042068a190d46) (w 0x20c43e48861079a 0x12a41a0880306d6 0x3d442b8de5094a 0x2b9c097810902da)) (q (w 0x2bc068887b01ca 0x128c6e780a700da 0x15403a876700e6 0xe0c1be838119d2) (w 0x8c307883306f2 0x39409785cf10c6 0x128c41980d110f6 0x33a403a876700e6))) (q (q (w 0x8c307837d0702 0x4740cd403d90c6 0x1b60b28055813a 0x380c6cb83331181) (w 0x28640a280230c1e 0x39ba039cde502ca 0x179443d8073066e 0x79c65e82070be2)) (q (w 0xd8c0b481670e2a 0x1d6011860f007a 0x44c101833f063d 0x29c708861a814f) (w 0x5a40b3871506c2 0x1cc43d40a786c6 0x29c1b185e50be2 0x8c307803d00ea)))) (q (q (q (w 0x1c84037407390c6 0x186c30c8245172a 0xf4011860f1066 0x1e12039c5f100e6) (w 0x38d40d088e702b6 0x373c0398d731432 0x183c4198863130e 0x21ea039c03d0046)) (q (w 0x1d67018b8302ee 0x200c25184c50986 0x6840a2839300e6 0x8c307815b0f0a) (w 0x152a053c1651432 0x2a14037846318c6 0xf430d8073014e 0x218c011860f1066))) (q (q (w 0x27a45ca806e814f 0x183c0b38833014e 0xf430c861b0046 0x27a45ca8c02814f) (w 0xf430c861b02ce 0x131c2648074815f 0x200c41988630946 0x6840a2839300e6)) (q (w 0x8c307815b0f0a 0x1d605781651432 0xc0c3b381150099 0x172443d85dd131e) (w 0x1d9c07a804c8183 0x1c6c32a87270312 0x178c2ee80c10606 0x363423183cd00ea))))))) (q (q (q (q (q (q (w 0x1cc401883310c6 0x59c0b48715028a 0x59450c87850342 0xf430c80cd0c36) (w 0x183c053885702b6 0x1cc2a580af0046 0x2aa203ac03d0c36 0x36a060c2a713c2)) (q (w 0x2dc1488d530656 0x10ec0608747012e 0x10742bf8877197a 0x215c05780750b06) (w 0x15c413a8b91014e 0x200c01e861b0c32 0x5a438a814500e6 0x56c3c281a102ce))) (q (q (w 0x59450c80230c1e 0xd8c06e858080eb 0x1cc01e807509ce 0x29e13184e680eb) (w 0x120c2e840af86c6 0xd741288cc90bba 0x9a470880af02d2 0x2ce45008aa30aa6)) (q (w 0x1cc01e88631402 0x8c30780751032 0xf60d08ed48047 0x1d32039caf10f39) (w 0x2b6c2154075810a 0x195447f818b019b 0x34624886c50d82 0x8a06dc5eb0045)))) (q (q (q (w 0xe0c58d40e58bbe 0x24404c82508213 0x6dc0cb83690e86 0xe0434d881102ca) (w 0x32f2089c77f06f2 0x2e3c34d88851a32 0x209c08481131ae6 0x32840e741138a0a)) (q (w 0x6540cb8069006a 0x1a6c0b2836913f2 0x9941d3412f86f2 0x5945c7869b110a) (w 0x5b649d836302d2 0x44c27a8109025e 0x1e540cf873a8227 0x34fc0b9c7310eee))) (q (q (w 0x243448c81431b3e 0x4be0848379025e 0x186c48685d3163d 0x24ec0b68a230c32) (w 0x44c0118109025e 0x4be0d386ac8227 0x1dc20b6c5e51c19 0x147450741778356)) (q (w 0x87e0d68d6883fb 0x1532115c1e509b1 0x7ac53442378796 0x49e28a8126848b) (w 0x8f2029c1e500a5 0x4441c441e589ae 0x9960b0888c847b 0x41a16fc3c508a9))))) (q (q (q (q (w 0x10fc0604107801e 0xb9e0d786828183 0xa2a010c0870041 0x17d403242f58496) (w 0xc1e0d58eac80cb 0x14a11bc3c1046d 0x130c21b4053877e 0x99604d82648613)) (q (w 0x30216fc3c905bd 0x6e401040c18356 0xc762f4801e8043 0xcde2498de70bf9) (w 0xcfe1a383430015 0x2a642fe80271b71 0x8a013c0591a06 0x2143de434b8bce))) (q (q (w 0x434613434d87a6 0x206c29b88bc8713 0x2fd440f82b30bfe 0x247c34b87110732) (w 0x14021cfc4930d8a 0x128c63786150a16 0x44c011828d073e 0xdac1b48ce3091a)) (q (w 0xd8c1bc80db1706 0x8c2aa8b4d08b6 0xec00680f5091a 0x49401185df0336) (w 0x19840cd80db091a 0x11bc0e741258336 0x2744fc828d89ce 0xda41248023024a)))) (q (q (q (w 0x11fc05f82d6824b 0x26ac095831305da 0x191c25880fb065a 0x247c38886c50d0e) (w 0x4960b28124817f 0x290c1b4838101d5 0x123406d812502ca 0xda474587b881d7)) (q (w 0xe24146412582ca 0x27e41b481250492 0x3ae075802302ca 0x4965a683bb0b8d) (w 0x1bb449d824706a1 0x3a2146c02306f2 0xdf428d40e98956 0x7d401e42d78702))) (q (q (w 0xf611c88750682 0x1ef43a6808113e1 0xa2a176c3d3069a 0x2040ff82251536) (w 0x116c1dc808905da 0x32e443a802308de 0x22630c838106fa 0xda40a28ded1505)) (q (w 0x21d43c58089007a 0x116c08985e709c2 0x1eac082828d103e 0x39406d880901d6) (w 0x5a4535403d8046 0x8c2dc803c8113 0x1a5c0a289fe807b 0x2f2c08286c51472)))))) (q (q (q (q (q (w 0xe261e18c0285db 0xd6c1cfcb7b1971 0x186c1a0874d0702 0x31144f2808f010a) (w 0x1c3c1e98389079a 0x155443a816902ce 0x4942ea85d30bce 0x177c43687ab107e)) (q (w 0x12340898023007a 0x3444603403d81d6 0x179c047884917aa 0xac41cd8bf28743) (w 0xe841a082270522 0x10641b583810f22 0x2794272861b07fe 0x194447f85e70782))) (q (q (w 0x5140c4864d0d1a 0x206c543873a877f 0xd0411382910736 0x23fc34683bf0742) (w 0x5140c486510c9a 0x279430d836b07fe 0xf0427284190f22 0x2dec3be43a18bce)) (q (w 0x2a1c1e98739188a 0x20144008b59124e 0xd6c3c883a1020a 0x186c1ff84190702) (w 0x300c1e089e509ca 0x5a40a285e70bea 0x44c06d838902ce 0x174c2ea8521051a)))) (q (q (q (w 0x17d424681250aaa 0x1ca1c4c023007a 0x1e441b5890f1aea 0x27941ff84190c36) (w 0xcac60184e50786 0xe243c987990f2a 0x3ac08980db0bce 0x174c29085c9051a)) (q (w 0xf42fa848d024a 0x270c3c940738046 0xfac1758126824b 0x1a342fd85fd0732) (w 0x714149829f114a 0x258c5e8864f0c9a 0x4140478c9d122e 0xe8614981268713))) (q (q (w 0x12421dfc1051d81 0xf2e48f83c187c2 0x96c28c82f30fa5 0x23c4b183890732) (w 0x1a3448b81ef038a 0x96e0828c9d0c9a 0xfcc749821303f1 0x2c00d8ec7069a)) (q (w 0x206c3db873b028a 0x10b420c84e913b6 0x2a1463183391a7e 0x204433388450a02) (w 0x12c425587290eb2 0x206408285f50946 0xf3420688131016 0x9c4834339902a))))) (q (q (q (q (w 0x247c32a86870e22 0xce42498a390d8a 0x41401185a31016 0x199c1e981f88673) (w 0x18a40eb8d03092e 0x31c33c867f123e 0xe644e9868d0392 0x2340a2836306d6)) (q (w 0x32744838a8300b2 0x145423d40c7820a 0x7e433286d50cba 0x24ec1e6840d04b6) (w 0xf4c10a836b05d6 0x125c1ce8399005a 0x1afc3468d031532 0x193c32688a50c5e))) (q (q (w 0x12bc2538105018e 0x34fc39e402d85da 0x1d6c41287bd010a 0x12ac01683ad1052) (w 0x168c19c82ed0962 0xee401e828d0226 0x1cc233846f08b6 0x2b645de402d8046)) (q (w 0x14046318d3f0832 0x1234251892f18d6 0x2b2424841d78ffe 0xf341f085f503ae) (w 0x36c01687ff0fe6 0xf414680eb0226 0x1cc233845b0772 0x2b241e0402d8046)))) (q (q (q (w 0x116c01e81130046 0xa3406d87f300e6 0xe742478b4a83af 0x20141538307010a) (w 0x14046318739085a 0x128c4978c6b1a7e 0x44c06d87f303ae 0xf42fa828d091a)) (q (w 0x8c03984670772 0x20ba0ebc02d078e 0xf0c03980230b72 0x179c42a41f9805a) (w 0x1954063421587a6 0x85441284970d8a 0x168c0fc8c631022 0x116c1dc828d0226))) (q (q (w 0xf1c011807308ce 0x128c0eb8105005a 0x202a016c03d0956 0x1c44483802705da) (w 0x1b1448f86550d0e 0x4140168bcb1472 0x44c01185a303ae 0x1cc22d803d051a)) (q (w 0xb660c879c804f 0x247c24885e717dd 0x31e3ca845b02f6 0x18c429b85e70f45) (w 0x1e9c399842d054e 0x1e746318d3f0a02 0x128c25884ab0ea2 0x9c3d08795018e)))))))) (q (q (q (w 0xf414680eb0226 0x8c03984670772 0x190402b839a804f 0x1c0415386970caa) (w 0x14040318805085a 0x128c49785f718c6 0x1ec43ff87f5091a 0x15e2fa8dc50656)) (q (w 0x15c04283e101a1 0x15e19585f51b8a 0xae42ce8275016d 0x20404783410112) (w 0x179c40083d301a2 0x119c22d83b918be 0xf2c36640638ffe 0x42403188051832))) (q (q (w 0x49402b8d3f0ff6 0x44c22d846701d6 0x17d45c187ff0046 0xcac03983b9051a) (w 0x24bc06d803d004e 0xcac3ff80571a7e 0x116c1dc848d0226 0x2e0c011807308ce)) (w 0xf401381250bea 0x15e06d80eb051a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19948530528354027813552134),(5,1026919682631073927),(8,1026919682631073931),(10,1080962878159519856),(12,657604719695413264),(15,14362787926),(16,6510901100098929594213157218484241),(17,1982698),(18,56831271426894235268499945912483201058),(19,128654806540344),(20,100957333674372041076719688),(21,15839174826),(22,106393736979063258690617374),(30,128654806810711),(33,9150454358654529749144),(38,65289410679054060817121415),(40,7969898747490334834833),(41,9187568535829147361433),(42,824254949747802247),(43,128654806540353),(45,91284894117780385517895718),(46,6774587281134231325916529580097602),(50,1035928528602734689),(54,100617059295367),(55,128656954982594),(57,128656954769495),(58,1116971880478400527),(62,7526978731887322857610),(68,11946811531),(81,9150666050926625734753),(83,1089971177462849690),(84,8929201529900201680943),(86,16241279009),(87,1089974476131958938),(90,100067303481398),(94,133051309932658),(95,103669853657478479409840153),(96,4169450585154323169297),(97,132506923581615),(98,14429708441),(101,1121528809910419486),(102,183623139680270),(106,14362001441),(109,1917111),(111,64383048328715367900954771),(114,2040042),(116,36574286124867380379582496),(117,128654807130199),(120,7822135645915600584844),(131,8929282577654084747403),(132,1458333),(135,864776900026572833),(137,15704932385),(139,299615645461932316530670166048),(140,7158160953350030549130),(146,7084369466306188484638),(147,277330306866150144393750085666),(151,2398324453952106733582),(152,15053052125886106181698),(153,106114214764697),(154,968336594128019479),(161,125359426650271),(165,91282791770018201899229222),(166,129204361699470),(167,15237537589268316872726),(172,12617883819),(175,10588976081697312604185),(177,15771885707),(182,136901815599274),(185,864778000343892001),(187,2398328957002448101393),(189,15200662100674456518688),(191,707149814161367180),(194,34155733468816078933450784),(200,716157013214765191),(229,194621209395299),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(236,24846642993039092099235815724867576661325478240270),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(242,73148683083344133221793945),(244,129205032902829),(245,107214464712872),(251,1116980129165262968),(253,10847144912192706764806),(254,9150670557827942711496),(262,1035927981531660455),(263,131953677688944),(264,1035927981128999046),(268,716156463526002742),(270,968389930576674995),(271,436899743470403601),(273,12987016787981905428497),(275,873802243371294875),(276,1008911879848984609),(277,72846451614922529348010153),(280,132506923434153),(281,9039881982802352586920),(282,8296213649545309759541139105619982),(283,9150670557277851328681),(285,2170465435547780508135207559380998),(286,65289927305007554123473030),(287,1342130966025822218),(289,129207784300717),(290,8412526041763293757582),(291,16309035189),(296,1053937981860438154),(299,123159598211216),(302,133053524918442),(303,71946493676246668789299004826024402958),(305,1089987120515678387),(306,1026919682832326795),(310,62871669594184056575180936),(311,9150449837458353037343),(312,869296444452053046),(314,130302598029450),(316,1008889889078911009),(317,11142342363015744405542),(321,1121529913986072755),(326,15705055410),(332,122105197422654854925770786),(350,1085495067505189009),(353,10671538191),(355,132504104665233),(357,1080963428250927248),(358,1080969475564880016),(359,6789194545579405934697),(363,15235260584),(367,131955892592849),(370,1089971177462849682),(371,2292159902540341457798651953037343),(378,129204428857486),(380,1581232),(383,19647258430245742634549270),(388,1058469622054576322),(396,14430150810),(397,86447125146319662665621518),(398,16308944982),(410,106114281873562),(411,62480652685583583982843168605641965590),(413,6567549832735775522847),(414,869281050081222795),(415,8412584594056007590023),(416,1425454),(420,96217938927639),(421,1917159),(422,31133049957870934872547345),(424,1026926830530494635),(425,9150454358654328406168),(426,133056410042422),(440,30225396227354094496661532),(453,711654513233231905),(455,99516339667097),(456,95118293155985),(458,6715403057437596565643),(463,614072667604566413065298436216),(464,2271889873847502041422045460684834),(474,1089975025753456754),(478,14794739153262386675778),(479,12618036865013211652127),(491,12027736550504451858438),(493,8560329705973458714759),(494,8486322025257252274310),(498,599197437569307554348553068575),(504,240186966941090537341242687500),(507,1117025764670005460),(508,8782530966338704686193726175051807),(509,1103501219409182857),(510,34154552733070276901994527),(513,1486246156249423882),(516,15772303499),(520,4169401058205423108110),(523,279794095989347741577211330592),(525,15704678447),(528,1080969473349263407),(536,6715331001492758904886),(538,34154552733070276230897686),(548,8412728724089973784721),(549,123708548259985),(558,6973693518111768363158),(559,39880044870635198900265773264640671774),(560,1522279351851835410),(568,1089988771796639890),(573,113652751966364216383176756),(574,58639396293446314056859786),(579,34458297019166705230348354),(606,9187505488733838868674),(612,8412692696941886718105),(614,11142342353119804121105),(616,129207783759947),(617,9187505493132019597506),(618,4464630027627306311705),(621,8486322025807343861928),(622,1117015867454570648),(629,1171595),(630,1067482318397333658),(633,30226576963107594317611036),(635,96722736412679516805595168),(644,15772262575),(647,1859799),(649,15705358563),(653,124806650757288),(655,13758619787),(660,7084265881866364264481),(663,1008911880251703329),(669,7084261378266736893985),(670,7896026202252887867535),(673,129204562903086),(674,297137347494756763937762803746),(675,2434166482744992868098160277864488),(681,1089974476131958954),(682,16443662490),(683,1117024664621359272),(689,4908818546559033628816563004235798),(697,32947139713123221101887532),(699,132506923409578),(700,132506923581613),(706,1026940026280878283),(722,13208395741161340067878),(725,93696068076206599713513494),(731,15906521259),(749,132506923507913),(750,1117027414004367540),(770,16376496321),(771,963853886832238615),(772,1121528812930728141),(776,26106282090),(782,1654943),(783,14351864145614343323654),(784,4464580488031405129753),(786,14315123789751604543522),(787,282280554021248159845097685010),(788,14942159955973048975366),(790,15089887040847405711394),(791,3449143),(792,34155991687204313848217632),(793,3514655),(794,3547439),(795,1085494515534741673),(796,13577348635934797389872),(797,19647258394216945615585294),(798,3481873),(799,3514641),(802,3514649),(803,3547417),(804,19647110820272602343530518),(806,3383583),(809,9150593972441799458873),(810,3547423),(812,4169450593403546238990),(813,14794739135668052885538),(815,26576044138),(816,10336002195),(817,3186983),(820,3186987),(822,19647258394225192691089440),(824,3481903),(826,34155991687194967395319822),(828,34456821063449881121734662),(830,26844479594),(831,3383607),(832,16624574905800796888285198),(835,3547447),(837,80273610948675),(843,3547457),(844,107295856132375647535620130),(845,1008911880251736097),(846,27112915050),(847,132506923581645),(848,27381350506),(849,14942313105852063088706),(851,3187015),(852,3187019),(853,15839158427),(855,3023183),(857,945799904360652814),(858,3514703),(860,3318099),(862,581900733988161334595084804235),(863,3449175),(865,3514711),(867,74961887183172657987985472),(868,500915750973232424705161973518060919259202),(869,711649014735487006),(871,7932924206644854997131),(873,4169450606599229636640),(876,3252579),(877,1035908187906162790),(878,71032730654935730143445126),(879,36574175493948582075834438),(880,3449191),(881,31435871654542306642878486),(884,129204361207883),(885,2271889873848535144671761798807592),(886,12953469098),(887,36572404367797585294180384),(888,11409809565),(890,1089951383434608754),(894,1080944184179867760),(897,3383667),(899,702641815480746012),(900,1801504180029521972),(901,222109201236019),(902,968361341193633816),(903,1116972981198831736),(905,1026919683100868776),(910,2040035),(911,1859767),(913,53801368229771473083162638),(914,436897544447148049),(915,10551785325185745502233),(917,130871901818182681642713110),(922,1089975025887764626),(923,12617859231),(928,846763051541749900),(937,684627416971264024),(938,12618009843415447429145),(951,8782716688776668839248514517295126),(958,11677196303),(967,130568453148416927244681254),(982,9187541523577433555138),(983,133055269994698),(985,6715330999292930342966),(987,864771402066083904),(988,1053940181017772170),(990,26297162157928485549760526),(991,1302670),(993,1008886590141939808),(995,1445717610041311280),(997,34156139261156903793066016),(999,4169256927621567135761),(1002,133053122191530),(1003,1085468127255675049),(1008,72846193157825370428661928),(1010,34156139337730741036646417),(1011,74962330098709955241115842),(1012,9150670557277784318166),(1013,1117022464121471155),(1014,1589827299216908370),(1016,72846193171336169176514726),(1020,31133418919791600020480025),(1045,2730433392477196206094),(1058,1679533),(1060,2730433400723600564246),(1065,1008905284121591904),(1075,1035914782559297551),(1079,131956428898385),(1089,129758144512175),(1090,106115489980561),(1091,1504264404458881094),(1092,1080959577744744497),(1093,911181903773496907051444265040),(1095,3383655),(1096,2629919),(1097,106115221528721),(1098,1504264402646474766),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1102,819734300642762767),(1103,106394622792095407274688544),(1104,2941215),(1105,19647110820264355939172366),(1106,3449209),(1107,1445722007819452472),(1108,12617969311017995788313),(1109,36574286196933771584536624),(1110,3383599),(1111,12618009843414642122777),(1113,36574175471427282584993817),(1114,36574286124865180886564896),(1116,106114751733806),(1118,133603548512320),(1119,16376537323),(1121,36573843430029008950460454),(1122,3481959),(1123,279805883901501164654713487368),(1124,269902968788123804504984715298),(1125,129204361674894),(1126,11142297321521979711530),(1127,12953493674),(1128,71635164107590728847581198),(1129,11806425149669892284448),(1130,14206428078128464511811598),(1131,1008911880251637793),(1133,1094481374092542086),(1134,16376488141),(1135,11437526296992653131814),(1136,14508844018487257410519054),(1138,132506923630800),(1139,125359426650266),(1140,132506923581642),(1141,19647258394216945615552526),(1143,11946664090),(1144,118208171548814),(1145,118208171557017),(1148,851267201528234014),(1149,3514721),(1150,2892097),(1151,3481935),(1152,34155991790799199368519694),(1153,2744623),(1154,7932964730244871307328),(1155,10551929453568162258958),(1156,1581229),(1158,195),(1159,36574286084320138514333728),(1160,11843201539279130247199),(1162,1292563332980850710),(1163,16926990828142991851642902),(1164,229),(1165,2810143),(1166,26599578080260235488083990),(1167,3383639),(1169,10588822942266880737311),(1171,819735405792378934),(1172,3247018815225808371782),(1175,9150593984536427307062),(1176,29319698144468883111936022),(1178,12953469082),(1179,14315123807345938333762),(1180,96217939001483),(1181,1876156),(1182,10671595655),(1183,10671562899),(1184,1581240),(1185,29319845722916825407553568),(1186,10671538318),(1187,129204428857510),(1188,96217938968715),(1189,129758144315567),(1191,19647258394225192422604814),(1192,14429708435),(1193,3383631),(1194,3579064711052293046286),(1195,75264524664629064541683857),(1196,2744607),(1197,14094327955),(1198,2941271),(1199,16174817453),(1201,19647110820264355939139598),(1203,96768768483467),(1204,14508844000472858901004302),(1205,9150670557827942449320),(1206,9150666047630171045977),(1208,3481969),(1209,1089971176791556242),(1210,11806208971939372072977),(1211,34156139369243293977493518),(1212,7084382987553988771984),(1213,118761685803158),(1216,93698687540876768562208806),(1217,65289669010057027776749704),(1218,7651246166),(1219,1581239),(1222,2089335797133173826439968242941962),(1224,6789163014883785252999),(1225,8053899350),(1226,16710942806),(1227,1085462078800461854),(1228,16711041110),(1229,136355750281302),(1230,8053997654),(1231,7651115062),(1232,19647258394225192691040270),(1234,1116998270905163831),(1235,133056679297229),(1236,1720479),(1237,13872496542762075086873),(1238,87421509361679),(1239,13208332681418425950255),(1240,16242229475),(1241,8486367051903113371681),(1242,129207784136843),(1243,129207784259693),(1244,129207783759915),(1245,129207784038539),(1247,96718529974000387191210001),(1248,132506923581610),(1250,16710811702),(1251,106114483200145),(1252,36573843362462369484898329),(1253,14430060691),(1254,10671571091),(1255,1117027414004408500),(1256,279794095952431733781381193750),(1257,19647258430258388293386262),(1258,12617949363),(1259,1540213),(1260,1720467),(1261,1933493),(1262,103915594293390),(1263,96218677321870),(1265,15839232117),(1266,15906521293),(1268,1103514963975757970),(1269,106114617516185),(1271,1058442130840871051),(1273,1540205),(1274,892989),(1275,1085497268072161425),(1276,1597594),(1277,1855617744771940408),(1280,1999041),(1281,299615645461891771489036132384),(1282,16308715667),(1283,16712098028),(1284,963870386419859479),(1285,133605092835482),(1286,8855301946026721869968),(1288,9039931536143424225474),(1289,8412728726839155589314),(1290,13872496542762007986201),(1294,87421510361227),(1295,7711446172624418381967),(1296,133602945089690),(1297,1843401),(1299,15839469781),(1300,12987016787981636993041),(1301,1657386792527863856),(1302,15772262554),(1303,12986944727638752886809),(1305,19647110851799450076315670),(1306,6715263390866586460175),(1307,596758433233301074223644999712),(1308,26599578134303431016529942),(1310,15101173905),(1311,16926990841650492131688462),(1312,12953264273),(1313,12617924767),(1315,8412728726838417309849),(1317,1085492869623087298),(1318,8412683687543608795336),(1319,128657961525405),(1320,15772434637),(1321,10671595662),(1322,1585329197751697440),(1323,129207784300683),(1324,716158662482206859),(1325,3579064711052293357600),(1326,1292563883072307222),(1327,29319698112917294823981078),(1328,1657386792527921249),(1330,1094503914349478027),(1331,1585333595798052896),(1335,12953518237),(1337,6789090952341408063623),(1338,1657386792527601681),(1340,4169450606599229489222),(1341,1843281),(1342,9187505488733100589209),(1343,1089970077414260850),(1344,1540287703315832914),(1345,10551929453568162258970),(1347,4169297444625050714129),(1348,13208413754460270772294),(1349,15772303565),(1350,15101255893),(1351,36574286156395326617550880),(1352,2951794321361710825489),(1353,1925293),(1354,14094516363),(1355,8892389114799325806786),(1356,11437373169657520209951),(1359,16309387477),(1360,12953469085),(1361,1933505),(1363,12322934004627232448586),(1365,96718234826095207838384153),(1366,74055413859582765645103136),(1367,10671472663),(1368,1261651),(1370,70729318567867413383168134),(1371,133602072543379),(1372,4169450606598088638534),(1373,14094409907),(1374,14295728282),(1375,16309305557),(1377,7158129430352400441490),(1378,1089974476333301930),(1379,93469629595694),(1380,12655011418502538395680),(1382,118208171483271),(1383,299608089085196348100224221206),(1384,7626953570371634206016490371997718),(1385,4169450606599229603872),(1386,12987052816778589241376),(1387,1720347),(1391,680011),(1393,16175161525),(1394,136355684122836),(1397,8412634141899722317971),(1399,15839142061),(1401,136355684122841),(1402,15839092891),(1403,16376537293),(1404,132506923376816),(1405,1482931),(1406,12953403546),(1409,1925259),(1411,106115489955993),(1412,132506923475155),(1413,136355885252787),(1414,183632065593358),(1415,1999029),(1417,1103515515208163498),(1419,2039989),(1420,136355684163789),(1422,108207753244613107694452806),(1424,74962330121231250302075052),(1425,34155991763778153507848224),(1426,34155991763778151360233489),(1428,100615985512595),(1429,1508731716511252494),(1431,16926990841650492131713038),(1432,16308994229),(1433,1544765462204956694),(1437,34156139337718097458356256),(1441,6715331001493094449206),(1442,1116992773347090489),(1443,648596970684858415),(1444,129204563075226),(1449,14094516383),(1450,103915996922010),(1451,12148097178),(1452,819754099772031030),(1454,1392797),(1455,1933469),(1456,792729753027223687),(1458,129205234163866),(1462,7084369463005371957271),(1463,133603280724138),(1466,106114214731921),(1468,106115020071065),(1469,788223404620783751),(1471,106115221594269),(1472,36574175471422335722389542),(1473,1116998272919207993),(1475,8597218666330316988586),(1476,1040428282691272873),(1477,12617859219),(1478,136355885244596),(1479,1008893188419747873),(1480,1103514961828012178),(1482,133056813514957),(1483,1855545175863590960),(1484,873796744135131270),(1485,10671595670),(1486,1089971177127100555),(1487,7158124910807975280774),(1488,8929093426470473384082),(1489,118208171581587),(1490,1515701),(1491,11031603344631304355874),(1493,34154552751084675411476494),(1494,116009148244110),(1495,13557293213),(1496,963870386017198219),(1497,8486511180284925698087),(1498,8966144552701491953818),(1499,7932816109807967150113),(1501,129207784546474),(1503,86871082655759),(1504,1504258906229702670),(1505,1657386792259026961),(1506,1008885488952279121),(1507,1080950778497736734),(1509,12617969311018801094687),(1510,87421443252359),(1512,26296202859679909463449614),(1513,1504264404458881038),(1514,100954161410866409458188302),(1515,864777994169081871),(1516,58034269170230913495998497),(1517,8929021365024385925136),(1519,8412584591307564245127),(1520,73147133340642768407642226),(1521,564559297937638673671957897362),(1522,11946770591),(1524,5718823967707441127438),(1527,1035914781552861214),(1528,810742502202261534),(1529,864790096045736000),(1531,7084337941660231131200),(1534,864791740279365696),(1535,864778550032515136),(1536,13557530771),(1537,15705194700),(1538,1035945574924869696),(1539,133603548258368),(1540,12416622762),(1541,101716571013289),(1543,12013748371),(1545,15772434605),(1546,96218878525582),(1547,1008893738108371040),(1548,1585329197751664672),(1549,111225640025577860217970735),(1551,176476985573390),(1552,132506923630768),(1553,1013422628717961364),(1556,968370137823658119),(1557,14429667475),(1559,9187505475537685807239),(1560,71637267540893617756922050),(1561,968383331963191431),(1563,8929070910122409279634),(1566,1035927975692394550),(1567,12953518261),(1568,12617982133),(1569,12148162730),(1571,129207784521903),(1572,1058442130370969735),(1575,8892141388778314014750),(1576,12953518256),(1577,1657386790648520752),(1578,111232981829703800906448928),(1579,16712040629),(1580,34155991763778151293124625),(1581,134156593750204),(1583,8892357580805304238225),(1584,1720477),(1585,8892357587952599728322),(1586,16376045725),(1587,31133049948863736691679246),(1588,13020422301),(1589,9150404799260976144438),(1590,1117015863091470423),(1591,1117015867252736089),(1592,5829855740962542395422),(1593,16175161532),(1594,13208337187767973240879),(1595,131955691233424),(1596,74962330121226302499750032),(1597,34154552733070276633559054),(1598,10671497355),(1601,15101263953),(1602,7121271967152904314910),(1603,183632065511438),(1604,9187347845151808798750),(1605,127004197142558),(1607,103366240977043),(1608,7158183473546855112838),(1609,134705946468527),(1610,1080963972637270070),(1612,7121262966551994310710),(1613,8412728725739174199490),(1614,1288055334098952214),(1616,1302675),(1618,1761427),(1619,1080987619922960528),(1620,100615985537171),(1621,7084252339176946802713),(1622,1504313883556061198),(1623,12322934004627232448526),(1624,100615985512601),(1625,9150675058121249792105),(1626,1026944424327266449),(1627,8412584591307564245134),(1628,1116991675178483832),(1629,54408192786748712834834463),(1630,1053945678844510380),(1631,188030850195478),(1632,16175161537),(1634,1026921332368310440),(1635,1089950282312196177),(1637,13872496542763753201720),(1638,1058452577677869231),(1640,1654941),(1641,1058442130840756359),(1642,133603280740522),(1643,10551929459066727030809),(1645,122407429003676895716900930),(1646,73148424815411904225353922),(1647,873795096478564507),(1648,1022418831984132266),(1649,12148162714),(1651,810742502202212376),(1653,103365838479507),(1654,1026919682631098536),(1655,792729753094529159),(1656,98967590600851),(1657,1026926829993558184),(1658,702645114417979425),(1659,963870386016215063),(1660,1008893188151312417),(1661,2951812344557387202574),(1662,9150620988537844391975),(1663,1504242962169978911),(1664,12322888959833321889823),(1665,11437373169657520111647),(1666,10588822941716789379103),(1669,1008893184392421391),(1672,11806425149670160719904),(1674,1771099121151472033814),(1676,12953428113),(1681,15772016797),(1682,440758341246273838331061338126),(1687,129758144512155),(1689,87421711687819),(1690,1950089428668399654),(1691,8929093428119875035250),(1692,73753441172555982942978195),(1694,129758144340138),(1695,1026944423118971025),(1697,1657386792259166225),(1700,136902151151773),(1703,1085496718316142761),(1706,1860004240370647057),(1707,10588723865274101784601),(1708,9150675057029187911833),(1712,16712097980),(1713,7489887018278237454353),(1714,12953452701),(1719,132506923434160),(1720,16175079569),(1721,13020659871),(1723,14508844018487257410486286),(1725,1058446529491320979),(1728,129203757498414),(1731,1121521666641985730),(1732,1360122824748253201),(1733,11806461178467179749408),(1735,10551929453569168900127),(1736,7158138426005172338822),(1737,14508844000472858901004305),(1740,15771983918),(1742,7158129427602614665262),(1743,864778000343957537),(1744,26296202859679909463449626),(1746,13208332681419566800943),(1747,436896997509955606),(1748,131951059804241),(1749,26296534923593984359268377),(1752,819741997224288271),(1753,10551929449170115747865),(1755,8892357563211104788625),(1759,1089950282311655439),(1761,1974445),(1762,9150404794861318774800),(1763,15906463915),(1764,13577312604388260847663),(1769,1080969470195408960),(1772,91280983642259673844105254),(1775,123314123386407213708361757),(1776,11806208971939774726173),(1780,1090001417723068528),(1781,16174653597),(1783,8929282580954163347629),(1784,103365704106123),(1786,16376537298),(1789,1008892638596743264),(1794,8376917447770183825685918350065698),(1795,113643491624268673533354039),(1796,810742502202245148),(1797,105565800366108),(1799,1026919682966642856),(1803,12953493657),(1804,8855148809893817745441),(1805,237499880914958),(1806,1058457524204880006),(1809,711652310518341665),(1810,1504255606821888014),(1811,711654513232846881),(1812,1080990361923018823),(1814,54408008319310178454085665),(1815,8486367031562886520896),(1817,136902151053457),(1821,2398324453952576544793),(1823,1058470167917576331),(1824,1090003058870198353),(1825,1089950282312065105),(1828,100615985438855),(1829,16443416730),(1830,129207784521867),(1831,783713756404383878),(1834,10335936651),(1836,34155991790799201516257294),(1837,67705712670180088998838368),(1840,299615645461891771488432029721),(1841,8264843959342521901081),(1842,1116998823144915064),(1843,12618117929806504124441),(1844,1085492869622939801),(1845,1058446529558601897),(1846,873798945037435014),(1848,8855473062466562695215),(1850,58034047809302028981575737),(1851,864778000075071521),(1853,73450877491609213990944902),(1854,31133418919791602235424800),(1855,100615985537177),(1856,7932973748439779303562),(1858,7084351461256682750016),(1859,878307482668359705),(1860,67705232969259177191153689),(1862,96768432914478),(1863,5387097863744825712655),(1865,16926990787607296603275286),(1866,7969961800084342595720),(1867,11806425149670160793647),(1868,96723215973969593341706272),(1869,8633859946850014077069),(1870,118208171581593),(1871,48060594291948071934803992),(1872,10551785333982039891993),(1873,873794546454118534),(1875,8855473083357954695207),(1876,72544035498842526474166311),(1879,72542633375177580191539238),(1880,16926990828142991851642905),(1881,9150593953745940783137),(1882,8264961087019841667105),(1883,31131906138136776894832665),(1884,1121528814205796521),(1887,1292580927314640918),(1889,4665484102188652763256395961466894),(1891,1288047087694561297),(1894,1089957978893049871),(1895,1504246260704862239),(1899,8928940284290255675506),(1900,136905438937190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22474282b908f9 0x306404083411036 0x19543668907193a 0x28e4362891f028a) (w 0x34fc40884ab1796 0x22f2031c105102a 0x1fcc031873b069a 0x9c5c1812500ae)) (q (w 0x1cc1dc845b08de 0x3ac08980db0046 0x9e01e85f5051a 0xc7201ecb7906a1) (w 0x15e01180db004e 0x18e5798c3109d1 0x1ba039c5510b41 0x292c2238481152e))) (q (q (w 0x1be282890d1232 0x2261bc893b19e5 0x212205bc0870e91 0x398c3b040c787a6) (w 0x2bec38940d19c4e 0x44e48a8c9c81d7 0x75e004800f013d 0x207a0fcc1830d35)) (q (w 0x4943d542159d66 0x206c195887e824b 0x22cc40d425b900a 0x204440b881f0eb2) (w 0x1e8c22f87aa851b 0xc1e4a98ece85db 0x9ce6b08273140d 0xc762138bd31789)))) (q (q (q (w 0x1e9a19cc4c91d29 0x1754632434d811e 0xe2615987e086a3 0x59c1718d3906d1) (w 0xee619589d285c7 0x237c195867f02f5 0x203465a88108783 0x4143d143c3902a)) (q (w 0x99c30d43c79002 0x7fc1a042678afa 0x200407d87648797 0x1d0a1eaca810926) (w 0x43c3bf8811036e 0xf7e040842a821f 0x1721f0c0450275 0xf9e212840f075e))) (q (q (w 0xf1a1f4cc6710e1 0xfce249849107a6 0x239a1fac7ed1831 0x1e8469f440782b6) (w 0x82c147440b8f32 0x10660738740881b 0xb7a211c2fd00ad 0x326c509844908a6)) (q (w 0x288c50842df947a 0x14dc72c44378a06 0xf4c08286e28883 0x21c1508c668887) (w 0x504180813a888f 0x114e5ba81ea889b 0x203222ac2d300ad 0xd4a22fc77b0342))))) (q (q (q (q (w 0x8aa23ec987071a 0x1ce2115c575153e 0x163223fc7f30356 0x2a4c011448f853e) (w 0x129c0ac8cd4894f 0x12c43a841598702 0xedc2b744a78f56 0x13dc1ddc24b0776)) (q (w 0xd161a28c3e8973 0x247c33f85ab0925 0x8c16e8056898f 0x13861f5857289b3) (w 0xfb61f583ed118d 0x23ec11181710149 0x1d62052c4450c7e 0x5c63a787610376))) (q (q (w 0x1e72285c1b30efd 0x1402286c7fb1b42 0x1446408880d0612 0x2e0a28ccb19152d) (w 0x205c3ac88b30be2 0x382c6b9451d903e 0x203428e8e77036a 0x239440d451d8eb2)) (q (w 0x35bc11882c88a43 0x15361ff861c8a97 0x207a1a5c5590695 0x17ac3f9454f8bbe) (w 0x206c21f84470aa3 0x12ac2a7455b8e76 0x2a042518c631022 0x156c21586b10d7e)))) (q (q (q (w 0x2542f38817180a 0x119c5fb87b70682 0x139c1ff845b08de 0x204406881509d2) (w 0x1eda233c007101e 0x17a42338e55140a 0xc11f446782ca 0xe31286270cd2)) (q (w 0x195447f80cd031d 0x33624a86c50d82 0x33606681050aa1 0x1e5460285030946) (w 0x3322a8c5e7101e 0x2044407854f0956 0x17a42a88795180a 0x33623380810bce))) (q (q (w 0x1482233c8db1691 0x17e2290c5350a6e 0x33b4452837d13c6 0x27042ba82310cde) (w 0x17e20a5cc130296 0x153e45286e10b4a 0x1be46ec89b914c1 0x1474062854f0cde)) (q (w 0x1444290814b1036 0x207c28788150046 0x7d42f4881d0bc6 0x17c43f985ed102e) (w 0x147648289448297 0x93c1408dd90102 0x16242b8856b0472 0x17b440b81f50a1e)))))) (q (q (q (q (q (w 0x17a401185f10fe6 0x20428e8bd68a43 0x8e412782810a3b 0x1be4290881b1382) (w 0x207c287854f0cde 0x17b440b81f50bc6 0x52c21685f10fe6 0x14862f4881d0046)) (q (w 0xa441ff851d19f5 0x308411c824f0ad2 0x14dc40d89c10aea 0x143c01185210a6a) (w 0x17b440b85e3103e 0x52e0a5842d0bd2 0x298428ec42d0a21 0x147421345218b12))) (q (q (w 0x148437b895317a6 0x27042b8881b0a6e 0x178c40f850f0ad6 0x33b228ec5ed102e) (w 0x14446e9823113b6 0x19cc35a8427085a 0x147411c8dc70502 0x2a4c0fa881507fe)) (q (w 0x17b440b8bd70046 0x14462f485f10fe6 0x22b429b86f70a41 0x15c42ba82811036) (w 0x14442b785690472 0x207c2878bd70046 0x205c0fa85e90bc6 0x14462f887f30bda)))) (q (q (q (w 0xc643ac84b70785 0x3abc0a58165018a 0x178c40f881b0a6e 0x1fcc2f6881703ea) (w 0xfda062c5110be2 0x17a42f181650632 0x17a401180c50a22 0x52e1b98b6e818b)) (q (w 0xc662b488d10add 0x206c3a481ab0f4d 0xfde23f87928787 0x11fe14e808304bd) (w 0x3aa288c4810275 0x12ac24840eb9232 0x144624285108a3b 0x234a290c29f1645))) (q (q (w 0x153e19984b1114e 0x81c12082ad0511 0x1e840d087808aa3 0x684383455b902a) (w 0x31f4383457d8f6e 0x16060f18a0c8aff 0x3244132824916a9 0x232c04e81d08b13)) (q (w 0x16465a48d7b13de 0x24022ccc6af1785 0x188442e459b8a6e 0x11822d2c7fb0ec2) (w 0x37ba230c70b0d72 0x261c69b834306ea 0x16ae0b086f486eb 0x16b604e809b0de9))))) (q (q (q (q (w 0x16e667d83ff09d1 0x3b622e3c0dd12b5 0x1cd41d245cd83ea 0x261c2e382e505ee) (w 0x238405286728b9f 0x29604182a1099a 0x3dc393832d14b9 0x8c1ba89408543)) (q (w 0x257c6608cbc86eb 0xf41af45d186f2 0x16ac0cb403d86ee 0xd7e49f8ed7179a) (w 0xa5c14d82e90005 0x25a446a8317062a 0x193c31788690fa2 0x11dc2304003831a))) (q (q (w 0x21347338a150192 0x22041968b2f0bda 0xc0fa88730bc2 0x193c2ac88a50d7e) (w 0x201c07b818d0046 0x24d2001c76b130e 0xc3d485cf02ca 0x2b443e87ef06ea)) (q (w 0xc04087be8007 0x17443f780031d9a 0x6143f740038b9e 0xc40e83330382) (w 0x2ab445f40c9896e 0x32443e80230aea 0x1dac0e08333096e 0x316a064c003103a)))) (q (q (q (w 0xa6e1b580230b92 0x26743aa80fb1665 0x3ac43d489a908b6 0xca40e087ef0b9a) (w 0x201c4408003103a 0x1dac06488810bca 0x15c42478de88193 0x109c11c83ff0ada)) (q (w 0x22b44a9897104fa 0xa744ba868d0d26 0xba63f78003103a 0xccc40385e51101) (w 0x36fc17483758652 0x1dac3a581bd0fde 0x1daa174c003103a 0x1186001881d06ea))) (q (q (w 0x124c2ff84770dd5 0x213425889ab01f6 0x21cc2f085ed1102 0x21a441c81ef03ea) (w 0x1a44452868d123e 0xc40e81bd12ea 0x15ba23bc74b0fde 0x1c7c43983d3190e)) (q (w 0x11dc40385ef133e 0x10e413e827f0472 0x254c6638dbf0866 0x11844ba868d115a) (w 0x1d2c14e81bd05d2 0x1dac001881d0fde 0x3246b8885a85d3 0x4d4426443385d2))))))) (q (q (q (q (q (q (w 0x1a343268cd7193a 0x1fbc219887d11a6 0xc40e876b015a 0x254456686f4826b) (w 0x2a4281443398fa 0x664018826d0892 0x328476b86f514a6 0x1ea463e8433134e)) (q (w 0xba441d886b026a 0x216c001881d0fde 0x20743b583750192 0x8a054c0230006) (w 0x2a428180c983ca 0xf9209ac86b1076 0xa7c09a885b0876 0xba63f78003103a))) (q (q (w 0x15d44e089db1c1d 0x26c44358d6f0462 0xdd6174887d0046 0xf961e984ab0929) (w 0xbac14981270bf5 0x28fc1cc839d0536 0xba443e87d10656 0x22941ba8523011e)) (q (w 0x1b34533868d0c9e 0x216c3f78c9d0c9a 0xc40e8135015a 0x261214dc37506aa) (w 0xa6c2f78807020a 0x1aca14dc3750a46 0x10b462f808f1612 0x1fbc41d886b0536)))) (q (q (q (w 0x8c174887d015a 0x20e427784868537 0xbae011855910d2 0x8c415f8b1714fd) (w 0x23c359842d1ade 0x220401180ad0fde 0xafe174887d0536 0x26743de83d31db1)) (q (w 0x22042f28807015a 0x23c15f845b0536 0x11e466d429b8fde 0x13fc27e869d07c6) (w 0x1adc36b8e250852 0x21a441c87d108fe 0x207409a80ad10b6 0xa6c3a580830006))) (q (q (w 0x8c2ac842d0fde 0x13cc12c80a4857f 0xfb423c84150ae6 0x11145148223091e) (w 0x152a052c083053a 0xba62ba8d6f15de 0x1c04052887d057e 0x15643e8847f0dae)) (q (w 0x2b414d874b0046 0xc40e813510b6 0x29641c88690fde 0x2943d4835f0151) (w 0x139c08884708537 0x95c0b2893f032a 0x2943d480a9026a 0x8427942578536))))) (q (q (q (q (w 0x28a420a847907d6 0x11143e582230b1e 0x23ec01182e910fa 0xe6c349869512e2) (w 0x20e414d874b053a 0x2a409487ef10d2 0x207409a80ad10b6 0x1382010c2570006)) (q (w 0x123c2c7847904c2 0x1b5c38082231452 0x201a054c445053a 0x26642f28873088e) (w 0x11142fb88810bc2 0x21f4054869712ea 0x842ac825705d2 0x4d4056883910b6))) (q (q (w 0x1d2c3f78003103a 0x105446442238536 0x1f4411187e504c2 0x884177829d10d2) (w 0x21f4054869712ea 0x842ac825705d2 0x4d4056883910b6 0x1d2c3f78003103a)) (q (w 0x18b435042238536 0x1b444b8848f04c2 0x1f44110822309fa 0x25d4177844510d2) (w 0xba443e80a90d2e 0x20e442d855904ae 0xc40e8135015a 0x8414d874b0fde)))) (q (q (q (w 0x26fc255899e8447 0x4d4056885b1102 0x1fbc001881d0e96 0x59405742bf8d2e) (w 0xafc30c85e50bb2 0x21f4054822318b2 0x216c41c855905d2 0x2943d48135015a)) (q (w 0x1d2c010836b04ae 0x1fbc001881d0536 0xfac2fb85468007 0xc01140218442) (w 0x29637b8c528007 0x5742d68c490de9 0x2a61b5800316ca 0x26d4057c5311361))) (q (q (w 0xc05489ef1272 0xbc400e86788153 0x4ac096831300b2 0x191c343831b1506) (w 0x41405688390caa 0x2d9200ec7a9100e 0x12ac21d8a5f028a 0x216a02cc36b0006)) (q (w 0x21ac08280591ab2 0x178444080ad1076 0x2a43d4887d06aa 0x4d62f6884c80b3) (w 0x275c50a405980b2 0xcb4258801d0e36 0xdac4c38807130a 0x11ec2a08624803b)))))) (q (q (q (q (q (w 0x1c141b6836f114a 0x12e430887890d22 0x2074199824b16ba 0x220402c876b003a) (w 0x21a43e885230bc2 0x2b443e85590006 0xc9c69a401d8152 0x334c403870103da)) (q (w 0x14e43a58cc50b16 0xdbc31280c10426 0x1e24169857106da 0x18441488145017a) (w 0x2d945ae83611106 0x21a43e8824b199a 0xdac2ac883b10d6 0x154a02cc0030486))) (q (q (w 0x20744c3824b119e 0x1ea443e836b00b2 0x744d888730152 0x371c30d40598006) (w 0x5342b18e6a8153 0x25cc1b586bd130e 0x3d44358b651692 0x88e0018249001e)) (q (w 0xee01d80351195 0x1bd45cc80d31691 0x34e001803b1076 0x21ac2c482230f51) (w 0x34c001803b1076 0x26d405788ca8447 0xc069822300ce 0xc52057c023015a)))) (q (q (q (w 0x12c445440d3865a 0x9261be83b48447 0xe6a12bc24b0045 0x3902052c68d014a) (w 0xac453f429b8572 0x192155c0030556 0x100a104c2070412 0x1aa41eb80290002)) (q (w 0x1b2449b805d0d4e 0x13f453384b309e2 0x254c4b888fb09fe 0x10ec34686930d2a) (w 0xdc60786f48053 0x13ac66f828906d2 0x8c41d82f50496 0xa6c72140378006))) (q (q (w 0xdf4155405d8006 0xdcc168429b806e 0x252a15fc26b03c6 0x2942b88953195a) (w 0x53440e80810f96 0x161c15f8a7f055e 0xa4401180ad0006 0x17414d826b06d6)) (q (w 0xacc124429b806e 0xdc001829b10fa 0x10f46aa80a48537 0x2f843a5887d103a) (w 0x2b443582ab0712 0xd845c580370522 0x1cdc3d48b65028a 0xc011824b0536))))) (q (q (q (q (w 0x369c20782ea814b 0x1d2c7218427043e 0x7b44658cd30102 0x194431788ff062e) (w 0x201c0828a830c9e 0x51405680a505b2 0x1ea41b082d3017a 0x56c3c4824b0e6e)) (q (w 0xc011829b16ca 0x13c41f182ea814b 0x2b410f8a910e4a 0x92c39b87a9028a) (w 0xa6c5b2815b0f12 0xdc02e80030046 0x2204265813e80bb 0xcc71d86ef0ed6))) (q (q (w 0x1d2c5ed8cd303da 0xa4401180ad0006 0x302417d8807015e 0x1743a582ab05b2) (w 0xb4c3d480a5109a 0x2d941b08737017a 0x8c001824b0536 0x82c6694037806e)) (q (w 0xe646638c1e80bb 0x207415580810656 0xdf41bc8b89029a 0x7412580ad0492) (w 0x178444085ef100e 0xffc12e887d0006 0x2962f780030496 0x2f6001824b04b9)))) (q (q (q (w 0xac440e8cc70f95 0xa4405e824906f2 0x252c2988571128e 0x742f780a5188e) (w 0x7643e80ad0006 0x36843d485ad0331 0x514169881d0656 0x2d941b08b8b056e)) (q (w 0x2bc056883b199a 0x201c12480030496 0x17842f786371102 0x7409a80030496) (w 0x2c6454b8502803b 0x7401140a58bc2 0xdc511885a803b 0xf142ed8c62815f))) (q (q (w 0x1f9c54685f2817b 0x21ac41d85f5003a 0x8c185803710b6 0x2eec6c340af815e) (w 0x26c441d886b0496 0x22040018023003a 0x2be01b885b015e 0x7f209ac593170d)) (q (w 0x2f62ba80bd0bca 0x26c400180c30045 0x38140bd4003803a 0x34fc3b583330962) (w 0x1f441e6845908e6 0x2b441d886b1072 0x261c40e801d10e6 0x1794440899f085a)))))))) (q (q (q (q (q (q (q (w 0xdc42d89a70006 0x2bc40385f10046 0x15c41ff8ab882f7 0x5ec1e28ae50f5e) (w 0x267c1e985f1085a 0xc43e8cb310e6 0x2bc40385e5003a 0x16429b89c88007)) (q (w 0x2204251876b10fa 0x17942808a47017a 0x21ac001802314a2 0xdc42d80ad1076) (w 0x207400e89b110e6 0xe0578807130e 0x225200ec1a51d8d 0x1d8c3f340378b32))) (q (q (w 0x12ec26085e90eba 0x11ac27340598986 0x1aaa031c4c300c6 0xb8410e806313ca) (w 0x164509805709b2 0x16401187630eba 0x282c4b940598a06 0x2b62f4802280c7)) (q (w 0x15d42ed8a2709bd 0x2f62f38002815f 0x34cc5668ba30ea5 0x7f65d88a5882f7) (w 0x8767248ca91d3d 0x1d4a124c5df0005 0x8740fe893d0cc2 0x388c0a9819504f2)))) (q (q (q (w 0x5ec1c981710ec2 0xe4c13c8e2302e2 0x17a400141718ec2 0xc0c1608cba83fb) (w 0xe3453783a70c32 0x1d643b0817b0ea2 0xcf43a9417b82e2 0x24f44a88a5302a6)) (q (w 0x5c43ac817b19f2 0x2b344a8875282f7 0x5ec7138cf518fa 0x2cc4044417b8ec2) (w 0xde417c82af0552 0x9766498422843b 0x9e615780891402 0xe8c4c382571589))) (q (q (w 0x95e1bc821d04f2 0x87412b82410fa9 0x6b442e421d930e 0x1eba12bc7ab0e9a) (w 0x2a8c10e8cbd0aca 0x261c2a98a010bae 0x242458b83790bbe 0x3c276825084f3)) (q (w 0x9e45c8826306ba 0x28045518b170aa6 0x8741bc89870bbe 0x14dc2d242799212) (w 0x21745d9885510b2 0x1da407d88048537 0x32f44ea8b208557 0x2a8c2b288ce855f))))) (q (q (q (q (w 0x13fc26386cc85a3 0x2c2c30b42e1916a 0x290c30e8abd0aca 0x261c02142eb82ca) (w 0x10e1bc83a504f2 0x9e606c85bb1721 0xde44848b070085 0x340c10d827e8087)) (q (w 0x19c4327862f03de 0x1bc28141ef8ca2 0x1d2404383e880df 0xebc67f42f1900a) (w 0xbe647f82f5875a 0x32f218dc0f700b1 0x16cc124433386f2 0xbde17b83a2867b))) (q (q (w 0x185218dc31b0c0d 0x10fc22343559626 0x414505884e86bf 0x207c43f87cf06db) (w 0x1ac5f183890e9a 0x20fc14782890126 0xd941b58369156e 0x21b45ab82650f56)) (q (w 0x3b1a147ca211012 0x6ac1b6c36d122a 0x9943d5836905a6 0x7b4404886d16ae) (w 0x259c3a6828b00d6 0x28840038211044a 0x67c1b64373851e 0xdcc40f83770f16)))) (q (q (q (w 0xa2c4b3806b0e9a 0xa3c0f68211044a 0x2d5c43682650f56 0xb4c510880906ca) (w 0x3992108c00706d2 0xa22132cbdf19de 0xe0465c428f8522 0x266a0ffc1ff06db)) (q (w 0xa3c04088eb020a 0x20245ab81ff050e 0x7fe1b2836b1442 0x193403a89071335) (w 0xe6c65c868d16f6 0xdac0ff829104d6 0x2d5c1b288090f56 0xe7c3a640759442))) (q (q (w 0x1d413781ab06fe 0x1eac1b28b57103e 0xd945ab886d04ca 0x7fe04e89dc80eb) (w 0x2740ff89df1971 0xd9410888db00ea 0x1d641f836916ae 0x7fe10388cb0045)) (q (w 0x10fc3e589b70045 0x7fc04b874d0356 0xa3c43f80550f56 0x261c103881f0fe2) (w 0x26c4436836b0e6a 0x1561b2800900ea 0x15602a8c0f0e1d 0x26c402a8a570045)))))) (q (q (q (q (q (w 0xd9202ac36900ea 0x30203acb5706da 0x32e20ffca870aba 0x92c5ab814d182a) (w 0x99668289068423 0x1cd203ac24b00e9 0x29a137c1d70bde 0xda441f826f0b22)) (q (w 0x179c108836516ae 0x1545c482b10402 0x7203ac24b00ea 0x1c043b6865501ee) (w 0x21fc2ab8bc3027e 0x143c021401d8a6a 0x316c2c0801d0a66 0xec41f8ccd0522))) (q (q (w 0x78c4048ac50e9a 0x92c2f3855305f6 0x1eac2f385ef1722 0xe246498c5a803b) (w 0x1d41ac8ccd10da 0xb442c040a7907e 0x92c4d88553188e 0x1ba4060420186b2)) (q (w 0x2f8c40f81ab150e 0x29c43f820105ba 0x333406c814510da 0x1eac41f807506b2) (w 0x358c62340a78e9a 0x207c4d8887f0356 0x29c4c38cd50fe2 0xbc3d5874d003a)))) (q (q (q (w 0xa1404e80970072 0xd6406c8ccd0e1e 0x19c0a2883f10da 0x18ea00ec24b00ea) (w 0x2f7c01cc81f0356 0x75c5618291057e 0x21b404087ab013e 0x1d40338145107e)) (q (w 0x92c00e836106d6 0x2740fb40a78e9a 0x25c0b3870e8183 0x1d40608067014e) (w 0x20fc15c8cde814f 0x7de05380750496 0x2b0c14882b70071 0x29c0fb874d03ae))) (q (q (w 0xdac0a2883f0102 0x1eac125801d06c2 0x290a00ec0750182 0xd5c02b4039981e) (w 0x1c3c00e80c10072 0x2f9201cc09b013a 0x30401c84e701ba 0xe604d809d0e1e)) (q (w 0x2402b88db0045 0x7441f8075801e 0x25c049870e814f 0x67c203878a8127) (w 0x1eac41f886d04ae 0x2b402140c18e9a 0x7401140ad803a 0xe241ae8cde83ef))))) (q (q (q (q (w 0x7fc43f805709b2 0x21ec41f886d028a 0x15c2e284e683ff 0x2b440f81f703fe) (w 0x29c049874d0182 0xe601c87ab003a 0x367c0b9855b1a7d 0x1a6a053c69b0127)) (q (w 0x1e6465a40ad8a06 0x2b426781730ab6 0x32d2060cd9f0d36 0x2b426780c108be) (w 0x1a6c6cf81730ab6 0x306450852a815b 0x1cba0b8c1710eb1 0x1d420b9c733034e))) (q (q (w 0x5ce0b981bd0356 0x71c0e481c50d01 0x7de2f680428393 0xa0ffcc710f55) (w 0x17ac001420188d6 0x95e16e80028423 0xa137c5a30bb9 0x1704001428591b6)) (q (w 0xa3e2e18002850f 0xb9215fc5bd0005 0x168c23842d18b46 0xb96237800285bb) (w 0xa1b6c5c50005 0x168c2f943738b7e 0xdde2dd800286eb 0x27a21cfca0b0005)))) (q (q (q (w 0x168c4d843b58b46 0xf8e2d189ce87af 0xa1f4ca650005 0x168c57243ed953e) (w 0x103e2d187ae8807 0x1f9a20ac5a3134d 0x168c57944238b46 0x10ce2d18b188853)) (q (w 0xa21ccabf0005 0x168c5d0443d976a 0x111e2d18b9c888b 0xa22fc5a3186d) (w 0x168c6ac4461980e 0x11be2d1855288d7 0x2e52238c5a318f1 0x168c66e44738b46))) (q (q (w 0x11ee2d1873488ef 0xa243ce7b0005 0x168c5c8448f9442 0xa0e14180028963) (w 0x41a259c5550005 0x168c02941078b46 0x132e2d1897280a7 0x792011c5a30045)) (q (w 0x168c3ea41e58b46 0x9ce139800289bf 0xa115c22b0005 0xd440014247848e) (w 0xb8e171800286a3 0xa0a5c14b0005 0x168c06440cd819a 0x119e23380028193))))))) (q (q (q (q (q (q (w 0x1462131c5a304c5 0x168c05244e18b46 0xabe2d182ae814b 0x1cea001c3550005) (w 0x96446643559b8a 0x13ce455880489db 0x139a27ec1651851 0x132c23342018402)) (q (w 0x249a287c24b0776 0x35ec05a45198be2 0x13f428c801700ea 0x8c10040b582ca) (w 0x2d41858ca50a1e 0xe5205ac16509fa 0x2d436789490136 0x9341ee40b582ca))) (q (q (w 0x63a100c0070136 0x15142c5418f922a 0x2b3472d424d8b1a 0xf7621d8a5a872b) (w 0xf8a218c2190861 0x8a12eca0104ba 0x1ffc26484fd8a12 0xa43fd450f8fee)) (q (w 0x138418484f7100a 0x1fd43fe80230c1e 0x202424687f70ffe 0x1dd405a87930342) (w 0x9743f9850f168a 0x68427e84bc8343 0x1ce20d0c7f70ffe 0x201212ec1b1147a)))) (q (q (q (w 0xd042518e610866 0x20042f188090342 0x131402c825d0bda 0x1dd43fb87ff1426) (w 0xde421982ae84bb 0x9743f98423108a 0x1ffc50984c10976 0x9762f181a10fee)) (q (w 0xabe2bd85830665 0x32f41488a9709e5 0xc0c15781e718a2 0x17241f182fd0ae2) (w 0x1ffc1bc8a011546 0xabe40484a30fee 0x39844028a970045 0x1fdc3ff84c90eae))) (q (q (w 0xbf63f988090946 0xbf421981171009 0x1fec15787f30376 0x20242f6880104ba) (w 0x128c0d083410bc6 0x1fa401141178eea 0x2a5a0d0c4f5022e 0x20140d080230c12)) (q (w 0x13fc21687f70ffe 0x6862518c190946 0x16341b7853f0ae5 0x377a12ec39b0b1e) (w 0x204316841107a2 0x13dc125828b065e 0xa7c15282a30682 0x201421d825d0522))))) (q (q (q (q (w 0x1ec43fe88090fd2 0x7c25187f70fea 0x10c3f984ef09ea 0x2045e0880084bb) (w 0xd04125828b1712 0x3154145c291053e 0x105454b42a38876 0x2a4c5ac82a3100a)) (q (w 0x10c3f9825d162e 0x254c30789710046 0x1b5c36686d10d2e 0x7c3fb87ff0342) (w 0x249a0d0c775022e 0x1ce45e6893f18fa 0x6d40dc87930eae 0x6863ba81a10346))) (q (q (w 0x65212ec1170085 0x8c0b181650432 0x250c0b783f08547 0x36a444e82a7043e) (w 0xd042848a97100a 0x1ec43fe873908fe 0x1b5c3fb87ff0fea 0x5be25181bb09f6)) (q (w 0x20040b4805d03a1 0x14dc1b08b651716 0x1fdc4a1858f06d6 0x128c27d86d112e2) (w 0xdf45ac421f8496 0x87c148828b199a 0xb9c1a0824b09be 0x29f440288090876)))) (q (q (q (w 0x1fd43d887fd152e 0x1b344a987f70ffe 0x6ec011816f09f6 0x1fcc2518117003e) (w 0x5be3ba81a104ba 0x137424a85e11879 0x13d40c3816f1412 0x105427d86cd123e)) (q (w 0x9743f981bb0046 0x45c00f81a10eea 0xffc5a9416f8946 0x20041ea8aa708b6) (w 0x1e4c15184dd0bc2 0x247c4a984f502de 0x2a5c40284fb0d9a 0x1fcc0dd8023082a))) (q (q (w 0x7c0d0877504ba 0x1ffc3fb84a3022e 0x68669f873882df 0x87e2728481081d) (w 0xb7406e856517c9 0x134c4d484290902 0x8c06484151412 0x1fec10f87f70ffe)) (q (w 0x1e4a12ec11702de 0x139c4d481450312 0x6cc0af8acf08b6 0x7c02187f31706) (w 0x11cc52387571012 0x128c3fb87ff0852 0x45c0b787fb0eea 0x1054011425d84ba)))))) (q (q (q (q (q (w 0x5bc3fd825d09a6 0x45e08b87f70ffe 0x130c269847316bd 0x5be08b87f70ffe) (w 0x2af416e80dd06cd 0x33441848c610aca 0x8c214838302b6 0x3763fb811702de)) (q (w 0x3c61e6841f01e1 0x12245d88a1f00f9 0x65407883c90976 0x54c5118505032e) (w 0xe944e3827080fb 0xe1c64c40f1871a 0x346413883a9074a 0x6dc0d087fa82a7))) (q (q (w 0x5be3fb87ff0376 0x64c05980770431 0x3ad407887f28327 0x3c63fb87ff1a7e) (w 0x2545a1817f124d 0x2ae0cb80ab0122 0x2ae0558bcd1685 0x4e430c822d0465)) (q (w 0x5d40bc821907c2 0x2cc0c980771686 0x2ae05581530172 0x2ac04880950861) (w 0xe441c78b588157 0x2ac022804f1686 0x54c3f940ab81e2 0x2ae055877502de)))) (q (q (q (w 0x140c51e8a130085 0x6cc0da87f30ff6 0x1d5c3fb87ff0eea 0x310464c40b38156) (w 0x2e61c68a6f074e 0x7043fd807d0a05 0x1fdc3ff80b90fe6 0x1f605980ab0eae)) (q (w 0x2e61c684370c31 0x69c3fd87f3147a 0x2cc03e87930352 0x1fdc3ff80ab0eae) (w 0x291c09b8c2280fb 0x1d5c3fd8503074a 0xfdc0d281ad071a 0x1ce43fb87ff0f26))) (q (q (w 0x4dc23e40ab80fa 0x1864611860b0606 0x9c2059c38d0a06 0x1fea078c7571212) (w 0x1ce407881bf0166 0x3c2059ca6f00fa 0x2cc05c87fb037e 0x1ce43fb87ff14de)) (q (w 0x16145d740b380fa 0x1d5c2828503099e 0x1fcc0e181bd0ff6 0x1ce43ff80ab0166) (w 0x147c10c40ab80fa 0x2d644f589911c9e 0x291c70b890904e2 0x1e4c3fd87f30a06))))) (q (q (q (q (w 0x67c0dc81b70eae 0x1ce405587750362 0x1f63fb87ff00fa 0xd4c30d857b148d) (w 0x2ae1c68503149e 0xe0c282841d0c35 0x78412084da8167 0x4c5ec88268173)) (q (w 0x5c19c40f1801a 0x8b41808010826f 0x1eda008c3a7074a 0x4e65d18d33159a) (w 0x20420a9c1c10a15 0x54e0b881531956 0x16e20b7ce270f39 0x3340b284cb0472))) (q (q (w 0x1f6c2c384210102 0x25439d843f17ee 0x205c220880e82eb 0x17942f7881f0be2) (w 0x1cec210843f02ea 0x1f6c0408587012a 0x13ac3db417597ee 0x11d4540417582ea)) (q (w 0x884177837082f3 0x234c688852104c2 0x1b5c34b843b1b92 0x64e60c86d112e2) (w 0x2a845008ca50961 0x1f640c987f30086 0x8c54b8d23100a 0x1f43d887fd0946)))) (q (q (q (w 0x45c0b587ff0fee 0x28b206ec0dd0ff6 0x37408b802302b6 0xbec06782d081bb) (w 0x111a067c3630302 0x274206411782c2 0x5742e38b4882d7 0x64c0e88be48327)) (q (w 0x45c12583bb02d6 0x45e1a080230bde 0x8fa0b5c0b50681 0xf4c5c0419384b2) (w 0x243469f41a183ea 0x2f643e141ad9232 0x6ce0d7881a8363 0x6de0fe82d11541))) (q (q (w 0x21520dcc91905bd 0x6fe44c87a314be 0xf320f0c69f0045 0x24642c242199232) (w 0x8ce48c84c88443 0x2932120c9191425 0x2464269425d9232 0x9c648c8a4684c3)) (q (w 0x1eb2005c9190015 0x2464389428b9232 0xa9e48c843c8547 0x2f7a157c91917c5) (w 0x246422442df9232 0xbbe48c8c6285cf 0x32da17dc919185d 0x246466242fd9232))))))))) (q (q (q (q (q (q (q (q (w 0xc0e48c846a8603 0x33b2199c9191a7d 0x246423b43399232 0xdc648c8db686a7) (w 0x317a1c3c91912ad 0x2464122438f9232 0xe4648c8aea848b 0x50a1d4c9191cd1)) (q (w 0x246470741439232 0xf3648c87f08793 0xcfa0f2c91903c9 0x2464203433f9232) (w 0xe2648c838887a3 0x32201ec9190079 0x246427040c99232 0x29648c80a487c3))) (q (q (w 0x4da055c9190155 0x246400841379232 0x34e07d80d28023 0x32fa1f1c6531531) (w 0x31ca1f8c821020a 0x101e6c583f786d6 0xeac25580a51049 0x247c4fd88be814b)) (q (w 0x202c19580a50922 0x20f41d883ad0086 0x2f42f688210bc2 0x1cf2052c34b1062) (w 0x2142168535057a 0x231421584250a4a 0x41465f86c111fe 0x20841d983af075a)))) (q (q (q (w 0x239215ec0a5105a 0x1094292842d0a6a 0xd2e36088ff118a 0xecc1d783ad197e) (w 0xd2a206c0a5105a 0xd2e1d983af075a 0x10ac35886e11639 0xecc1d781990102)) (q (w 0xea4412440f875a 0x202c39e839d0386 0x308414882b70572 0x1a5c37085250a6a) (w 0x10b421286b70d62 0x3d407d875b081e 0x208415e8797081a 0xecc1d583af075a))) (q (q (w 0xae60fe80a5105a 0xae4206c3d70185 0x25143cb42b9814a 0xebc1d6808119fe) (w 0x1b9435a83af0856 0x1b9c343831501ea 0x7d41d683b30a56 0x29441682b90fba)) (q (w 0xcac38e883c8573 0x4d415b88831016 0x92c052830b170e 0x32fc20681fc826b) (w 0x1ac4370852b061a 0x4d4472842d084a 0xecc1d783ad0696 0x4d6052882d0572))))) (q (q (q (q (w 0xc364788aaf197d 0x1d6c19482c71015 0x21c3cb873d061a 0xebc2158cff0102) (w 0x1b9436186b50642 0xecc3ee81f50a56 0xb1e052882d075a 0x139a09ac1350572)) (q (w 0xc360b282b986da 0x8c0fe82bd0f2e 0xc4215ec13500ae 0x1a1c02b82d3058e) (w 0x1f740fa852b0dce 0x2944168135057a 0xae2052c3b3075a 0xddc30c413586b2))) (q (q (w 0x156402b8023026a 0xecc1d689ae826b 0x2094199875a857b 0x6bc0d382c78e7a) (w 0x1a4a0d5c3ab0356 0xa7c0d5839d05f2 0x1cda17cc0a5106a 0xcac17c879705d6)) (q (w 0x254c17a42eb907a 0xc3c2f68cbe85eb 0x1e5c5f2823904f6 0xecc2da82d305ea) (w 0x22b405288350762 0xaf44168703123e 0xf7c0cd42f5911e 0xc3e1d783ad02ca)))) (q (q (q (w 0x3d418782f90f2d 0x254c17a85a90626 0xdac1cb868d0cfe 0xa7c41e832b05d6) (w 0x2122175c0a5106a 0x6ac2f18821020a 0x1e5c3ee83af075a 0x26b413f42f59016)) (q (w 0xaf437386350e56 0x5942f0882d03ea 0x202c14f82eb05ea 0x4d441880a5106a) (w 0xbae12481358fba 0x3a5c466836b1301 0x1b9c34b86350d0e 0xecc1d681f51512))) (q (q (w 0xcac0528835053e 0xbd405e882c85eb 0x1f7440582eb107a 0x14144124135826a) (w 0xeb44438425085a 0x1b8415e42eb875e 0x7dc175882d0d62 0x1f7409a80a5106a)) (q (w 0x12ac2818824826b 0xec41d684910946 0xeb428e42bd9042 0x257415e42eb8762) (w 0x1e5a15ec83d1512 0x4d41f88cbf0692 0x10b429b8ab885eb 0x9042f18501107a)))))) (q (q (q (q (q (w 0x8c44185090ae2 0xebc1d681fd07ae 0x20b405288350756 0x178c41e42f9826a) (w 0x221c35886e11512 0xebc1d682f9104a 0x29441a882d0766 0xaf4141805685f3)) (q (w 0x29441a83b3075a 0x10fc17a873c8507 0xeb435a86c3084a 0xbe40528835075e) (w 0x1a2c0ae8466857b 0xfc43cb8201013a 0x20421586b10d7e 0xc2c1d583af1196))) (q (q (w 0x14ac0f682f9026a 0xeb41d982bd0dca 0xbe44168283105a 0xac4678868a82bb) (w 0x2c5c53a873d19a6 0x92c60985710512 0xf5c011888314ae 0x7b410e880b02ba)) (q (w 0x1bfc544852b107a 0xeb441682bd0dca 0x4d405288350766 0x21444382c682bb) (w 0x1dbc3de88ff0652 0x4140d586c50d82 0x45c405879707e2 0xebc1d68821043a)))) (q (q (q (w 0x29441a83b10756 0x17b409a815d04ee 0x4d4011824b02ba 0x10946418824810b) (w 0x2961d783ad110e 0x2160ae80850179 0x4d604282110fe9 0x12ac0aec5e51079)) (q (w 0x2142f887f48357 0xa0e0408a52843b 0x124436088ff0856 0x20841d883af075a) (w 0x39fc3ad42bd843a 0x2143fa82bd095a 0xaf6412821d1042 0x22fc57185e51719))) (q (q (w 0x59427383dd106a 0x6ec1d783ad0046 0x2143fa89871016 0x2143fa81ab026a) (w 0x6ac2f888208357 0x2143fa82bd0ef2 0xbac41e41ab904a 0x1fd42f885e51042)) (q (w 0x1b7c0ae41bb810a 0x220c0618571106a 0x1fd401183b3075a 0x6ea0aec135010a) (w 0x1f7467f86b10d7e 0x1e5c1d783ad02ba 0x20b41eb88250356 0x2143fa85ef026a))))) (q (q (q (q (w 0x2142f787f4826b 0x124425180a482bb 0x2a2437286b50d86 0x20841d883b3075a) (w 0x20b42f2883d043a 0x21604287f502ba 0x21441a806f0269 0x1b740b381cc80df)) (q (w 0x2161038a570776 0x2a3a052c52307ae 0x10ec29b83f50b4e 0x20453d8658826b) (w 0x220c2b888cb0522 0x148c1eb8c4707fe 0x576052824b0512 0x1b7434d8be90f39))) (q (q (w 0x210404b809907a6 0x57432c843b10de 0x15c41ff80810522 0x17c44658b5d0512) (w 0x2941258883188e 0x148c1eb858714ae 0xea422c4099930e 0x288c19980b30a0a)) (q (w 0x2ce1bd8c8e814b 0xd820aec38f0b39 0xca448b41ab88ba 0x355c75041bb834e) (w 0x47c0c8421d834e 0xb1e04786ca857b 0x2043658b9f0ef9 0x371c27184ca85d7)))) (q (q (q (w 0xf141ec84030942 0x320c3ce42f5994a 0x1eac29b8a791572 0x15d404787a30f4e) (w 0x232c1a08d2f0ae2 0x139c25083cf007e 0xffc04082f504ba 0xf5c2f185f1080a)) (q (w 0x8c65282eb0bda 0x2c212ec2c3076e 0x896020820d044a 0x11c1fd8b0f0015) (w 0x2041a08bbf044a 0x9140758c42808f 0x371c03f8047029a 0x126c24c842918c2))) (q (q (w 0x20465282eb04ba 0x17c420283b70586 0x17b41eb8c130bc6 0x9b45df40478046) (w 0x23c17640eb8102 0x311c10583d684bb 0x9b61dd88cb173e 0xb4408482750449)) (q (w 0x15a42f8820d03c6 0xd041618bbf07ae 0x20402389cb04da 0x17b4019803f0046) (w 0x78e24e84e4807f 0x12410c846309c9 0xf5c52881e30082 0x2efc006803f0bda))))))) (q (q (q (q (q (q (w 0x272c13683410586 0xb1c0118081008e 0x11c4e5826d0682 0xfe04080230586) (w 0x1b2c0e688cb0ef9 0x8c65280418102 0xeec04787de808f 0x11e01180470f32)) (q (w 0x27e4024c1cf0995 0x11c090811b02ca 0xc242814047807e 0x7fa0e6c00d0237) (w 0x2f5c5c1825d1d26 0x2bec16841e39b62 0x6fc0fa81e283ff 0x342c6d885ed0bc6))) (q (q (w 0x389c0a2812301ea 0x8c01d83411a16 0x11c08a815b023e 0x2a0dfc42d007e) (w 0x6fc0f1cae3058a 0x240ff86ed0162 0xec1a08bbf039a 0x48c08f80310102)) (q (w 0x1fc0118047007e 0x3ac0118a9302b6 0xc401d834102b6 0x8c023803f023e) (w 0x8c2bd8d3c8063 0x16da018c031008f 0xc41ad861b093e 0x127c2734031807e)))) (q (q (q (w 0x8c581803f0062 0x30545ab82448063 0x37a01fc24b029a 0x6943ca407f88ca) (w 0x2c60b987590e76 0x37e3cc8e870eb9 0xd02075c01701e1 0x28f412040f18562)) (q (w 0x5361ff89548247 0xfa0b9cdc70805 0x241c5418081028a 0x3de07b81ba837f) (w 0x49e14982f3024d 0x67c42c83330e91 0x1e1c3d38e190346 0x6ee14889a0833f))) (q (q (w 0x1852106c2e513b1 0xda40b384e91b8e 0xd8a112c1670b8e 0x21c212ec1670b8e) (w 0x87406388050bde 0xffc029876901f2 0x212c20a84e90432 0x2f52063cb490682)) (q (w 0x8e41ff8ea71656 0x18742f085e50102 0x11b44258bad17ca 0x2764234822504de) (w 0x5c03a8b490682 0x974106837d02ce 0x1e9c0cf80c6843b 0x9bc40d8015043a))))) (q (q (q (q (w 0xe0c1bc838106fa 0x59c00b8075044a 0x11b412e836b041a 0x562e389d908d2) (w 0x139c20a84690431 0x7d40694075802e 0x362c4488906818f 0x67e037823a81a7)) (q (w 0xef2106c06f0c51 0x1bc351421d80de 0x8ee037861e844b 0x9212ec06f1319) (w 0x1bc2b9402580de 0x9be0378dde84db 0x97a002c06f0009 0x1bc11a425f80de))) (q (q (w 0x4c60378130846b 0x8213ac06f07f1 0x1bc23f402180de 0xa603780288563) (w 0x652037c0150df9 0x261c5fe42c3823e 0x5bc0c380d0858f 0x50e486814281a3)) (q (w 0x14ea010c5150041 0x261c222416f8a52 0xbb64868302830f 0x2a0a179c4ad0ff1) (w 0x2b4217ac1051d7e 0x329c16e42f98656 0xf340d5800a8607 0x6ae10385510fae)))) (q (q (q (w 0x160460581e90015 0x25c4c380350356 0x7a6103824b0512 0x17c41818abb08e1) (w 0x16040f4831f0bca 0x92c10882890356 0x244c38035012e 0x25e10388cb040e)) (q (w 0x69c42c83330ed1 0x1e9c41b83c3035e 0x2ac424941a79036 0x18920d5c68d123e) (w 0x6cc3d341e98476 0x81e21d86b28367 0x2d6211dc90d039d 0x114226424b95c6))) (q (q (w 0x56c0674309822a 0x389c0d4839311f2 0xd4423e40cf930e 0x15fa067c0cf1c4e) (w 0xc3e67a8acd12a2 0xc3c5378ba508f9 0x3212067c1b5019e 0xd1471641b59c66)) (q (w 0xcd2187ce331a32 0x35244e3833902a2 0xc3e0678e33061e 0x33d46a48ba3036d) (w 0x6de0678987061e 0x389c4e38c890369 0x6a406781b719f2 0x33e27a817b09ea)))))) (q (q (q (q (q (w 0xe520bdc0590ec1 0x28743e141a99746 0x6d65668951182e 0x2f940ca89f91d01) (w 0x594161823b02ca 0x1ac0c3839e836f 0x5940cb81b700d2 0x69439f418792a2)) (q (w 0x30245bf41a58f32 0x4c00b81eb0476 0x5f200bc1b9001a 0x461c280770022) (w 0x37ec00880b30f85 0x5f615d82c110a6 0x261c0ad845f14dd 0xe140be81fd0012))) (q (q (w 0xaec160801710a6 0x48a00bc0cf1aca 0x6e2091c5030f32 0x344091819d0ef6) (w 0x61c067817b002e 0x2ac1a98246802f 0x140c28284c3130e 0x5c1c58cf9034a)) (q (w 0x5e067817b030e 0x5c055c4c50a05 0x2de44e38452819f 0x48e5ba801681a3) (w 0xaec1e482a306c1 0x5f608a8a7282f7 0x5f40ef81570021 0x3440bd834301da)))) (q (q (q (w 0x5c6b282bb0246 0x33c416d803c8023 0x48c00b801102aa 0x461c68d650576) (w 0x38245f881a310a5 0x5c1a38d19007b 0x3464498011019e 0x5c0688b750079)) (q (w 0x5c70b8011019e 0x2e3c5bc80168023 0x22201ec0cf0022 0x2e3c01e81331212) (w 0x460678011002e 0xcfc0058a6f1321 0x23cc47880670142 0x5c0088e171212))) (q (q (w 0x5c5208011016a 0x43c08f8b9a8023 0x5e0558011012a 0x205c3a281c310a9) (w 0x47c00b8198807b 0x440e68228802f 0x66400b80950046 0x1a6a00bc1fd023e)) (q (w 0x1414008806782b6 0xe0c34d4089802e 0x2240c18011002e 0x1a6c006823300f6) (w 0x5c282852f11ae 0xf644c140898022 0x1ec03c82190016 0x17c41a740cf801a))))) (q (q (q (q (w 0x33c05d85e3045a 0xc2409d814101de 0x235c08a80450112 0x44282852f0d36) (w 0x26cc42a4089802e 0x2c405588d68177 0x14ba067c0170022 0x4406780450372)) (q (w 0x2c2022c017001a 0x3400880cf8372 0x19d2068c0ab002e 0x3140fa829f0062) (w 0x14dc1168b610682 0x178c03e8215069e 0xc2421685f103fa 0x4542f680bb0282))) (q (q (w 0x34446b852f008a 0x69c0448011002e 0x45409d80ef071e 0x235c34d852f008a) (w 0x34008801701a2 0x884668400d8112 0x3434d8089097e 0x4400b80d10a5e)) (q (w 0x1c34262897a801b 0x203439f81bd00b2 0xd3a009c0110026 0x4f402785f103be) (w 0x8f4242851108ca 0x34008844f05ce 0x444262897b0bc6 0x216200bc4c50a0e)))) (q (q (q (w 0x37c06740458366 0x6c40ab8df080b3 0x3403c837f0832 0x4446b869b0a5e) (w 0x55c1c1836480f3 0x8a044c0110d36 0x2260fe8089049e 0x2240d8815502fd)) (q (w 0x4434d852f001a 0x33c416d807e8113 0x39c028804f0432 0x8cc09b81550216) (w 0x22403b807b0362 0x1a6c46b80eb00f2 0x13e00680110a5e 0x13c00880590156))) (q (q (w 0x4844a88062809f 0x1ac034804f032a 0x1460278161032e 0x7740de88f119cd) (w 0x6405081df03b6 0x25443db80b50026 0x4e0068011009e 0x2eda00bc017009d)) (q (w 0x8ec00980170de2 0x3400880510f6e 0x652009c04f12a2 0x43c08881b502de) (w 0x13c006801102a6 0x70409c400d8026 0x3a740b882290352 0x440278013001a)))))))) (q (q (q (q (q (q (w 0x104c10e8708801b 0x17fc07180e107de 0x4b427f84fb1356 0x191447d87110256) (w 0xb4c18986850cfe 0x12dc19680570046 0x4e245813e8023 0xc5a00bc2ad0681)) (q (w 0x660fa8da5067a 0x28bc074814f0d99 0x1462168a36809f 0xd0202cc1bf0681) (w 0xbe4249403f807e 0x18e452862f0d7e 0xd02034c0990681 0x224425c40778972))) (q (q (w 0x5540594079837e 0x1fe15680b880f7 0xa02044c20d0531 0x241a04cc1c7038a) (w 0xdac0dd40a19246 0x145428b858a8157 0x2d611187588167 0x2be410c8e4b117d)) (q (w 0x23ec56a40b98866 0xa621d86950052 0x33e28a851714c1 0x1da2068c1010319) (w 0xd0414f8889035a 0x38e138813e81c3 0x139a074c2370455 0xa9a075c61906e6)))) (q (q (q (w 0x2b52076ca2d15f2 0xccc3a240ef992a 0xf72080c8550eca 0x21c2085cad30aba) (w 0x44625583e51832 0xe3a08ac3ed05dd 0x4862ba823107da 0x48e46e82bf14a1)) (q (w 0x37ac1a8812117e5 0x48c5454121901a 0x18d404c825e8247 0xc9c152839c8257) (w 0x23604680d0825b 0xa7c4d089f512ed 0x15d41c38d6e81a3 0x141451184588267))) (q (q (w 0x4e6172895a826f 0x2be2ba80af0229 0x29541e980cf07cd 0x33e25484a50876) (w 0x31a08ac9b51c7d 0x1bf2063c6c50d0e 0xd0209dcbcd18fa 0x116c1ea413d856a)) (q (w 0x5061058340827f 0xd0204ec09d0681 0xacc1a0414f8512 0x55e15b834082ab) (w 0xb220b0c27704a1 0x26c1a0416f84ee 0x5ee13b82cc8137 0x222a0bec2a90681))))) (q (q (q (q (w 0x9dc4bc417f84ee 0x61e4a583408307 0xd020cccb9f0681 0xb7c1a0419d855e) (w 0x6965c483408347 0xd020d3cb7b0681 0x33ac1a041a985fa 0x6ce67083408363)) (q (w 0xd020daccdf0681 0x9dc16541b799a6 0x6ee3eb83408373 0xd020dec2771569) (w 0x22141a041bf94ae 0x71613b87b88387 0x3a6a0e6c277090d 0x9141a041eb84ee))) (q (q (w 0x87612183408417 0xd02107c20f0681 0x30c1a042219106 0x8ae31b83408187) (w 0xd02116c5090681 0x89c1a0406d80da 0x8de1e68340844f 0xba211dc3890681)) (q (w 0x119c1a0423d84ee 0xee01d83408487 0xd0202ec05d0681 0xe41a0405580aa) (w 0x7600e83408073 0xd02104c2090681 0x1fc1a042459d46 0x806100834080ff)))) (q (q (q (w 0xd02042c0850681 0x1e41a04097812e 0x38613b80e080f3 0x65a06ac00d01a9) (w 0x91e00681950a7a 0x13e406a81790049 0x254c48f88fb1832 0x14dc2ff87110e32)) (q (w 0x12ac0288ad4804b 0x2d660280b480a3 0x2c20bcc1fd003d 0x140c26b8261147a) (w 0x140c26b80de8163 0x129401040b18162 0x101c47e80508043 0x93e07d806281bf))) (q (q (w 0x8c4128cae317e5 0xa7c2c542779b86 0xa962b8824c8513 0x60424280e705b9) (w 0x10b40bf40e789ce 0x2efc01b873282ff 0x60613980ca806f 0xa62032c0650f85)) (q (w 0x34cc7444225844a 0x9ce11481711c92 0x2bf437680d903fd 0x1954018823481b3) (w 0x12d43808c0504de 0x2b4c5308a790da6 0x1ddc71788130f6a 0x207c40887f30d36)))))) (q (q (q (q (q (w 0xffc06c881b0f2a 0x8842b7857116ba 0x10a137cd9907ae 0x374c5cb42a983fa) (w 0x7b41488527111e 0x14dc5638e8d0396 0x204440b80cd0db2 0xaa432f881b103e)) (q (w 0x9be1378d990ab2 0x1cec14882c71649 0x8240db814f11ae 0x204440b85370146) (w 0x9bc4c3820f103e 0xc45e941b79b32 0x1bdc1e98953003e 0x82629b8a6114f2))) (q (q (w 0x7c14880311145 0x132c03c8145036a 0x201400a87a704b6 0x4c2137c3931b32) (w 0x8d42138ccb0b96 0xc43268953114a 0x1dc00f868d0d22 0x1f043bf865300f2)) (q (w 0x8243fd879d10a2 0x162098c3930d36 0xc4380884f0caa 0x10ec14882070b1a) (w 0x1eac42e81b509c6 0x9bc098880900aa 0x8842b8856f07fe 0x36641eb8b5d0d36)))) (q (q (q (w 0x1da098c1b70726 0x1de3c1832b0052 0x200443a885f10aa 0x2d7434d826f0262) (w 0x6dc1c98d990ab2 0x1b7c1e981788263 0x96c03c884a82f3 0xe4c40281fd0f4e)) (q (w 0x7c2558e7c8413 0x15c40c383ff03fa 0x7a0bcc1790876 0x1e7432981fd00f2) (w 0x16203cc3930ff6 0x7b400f83d30182 0x1eac00e8ac703fa 0x8246cc81791012))) (q (q (w 0x21d442f8076803b 0x82403c801d1002 0x197c34d86d90396 0xe4c6cc855916ba) (w 0x83a00ec131036e 0x10ec32c407780d2 0x204148807710aa 0x15c46c0814f07fe)) (q (w 0xf5c11080850ade 0x84400e820f1b32 0x2564553401d803a 0x1e54408881700b2) (w 0x7fa02cc7f31036 0x69c10540778b8e 0x10ac43780810082 0x622020cd99084a))))) (q (q (q (w 0x1041e98bef078e 0xe6c346864d12a6 0x89c0a281670522 0xd841b4836b06fa) (w 0x178c00f805900ee 0x2d741ff80d90d36 0xf5c0df856f043a 0x74124801d1b32)) (q (w 0x1faa00ec01d0bca 0x334408484e71b8e 0x3342020c15b0706 0x8a02cc3830152) (w 0xd5c0754077803a 0x7403b805706ba 0x30603b81fc80f3 0xf4c5538adf05e9))) (w 0x23fc366811110ea 0x1944326825b0d7e 0x4145418da10c9e 0x1d7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,129758144053362),(2,1254504712646430900230),(5,98967590600839),(6,1761313),(8,4746383458970722347661785047441430),(9,74054676404203765445607560),(10,16107331696),(11,132503030833198),(12,7261870236191087639692204715663382),(14,72544220182543466589569070),(15,14362787926),(16,33853797202363193859080249),(17,1917043),(18,2454453846526764058290300494741538),(19,15704932439),(20,794794079396699076218723762205),(21,15839174826),(22,106393736979063258690617374),(24,14429347855),(27,391232577913118867024146456606),(28,136349039394862),(29,129202750808110),(30,8486511185785705512993),(31,129202952192046),(32,16644399261),(33,1753281),(34,8855446067260836151329),(35,13758709875),(36,58639617559786961476042867),(38,65289410679054060817121415),(39,20106906153539448682002546451022028822),(40,7140004938915411448747889822990368),(41,9187428918740993122419),(42,9150620981943056924718),(43,1917106),(44,1400989),(45,91284894117780385517895718),(46,1058472915756965934),(49,1042382087327481035551121268758),(50,69521499593425204844478585),(51,1008911880251727905),(52,8670793936604800802862),(54,100615985356846),(55,131950657454192),(57,8892393607402762928297),(58,8670933594925245292659),(59,72544035688064636639141934),(60,72544035688064637511909422),(61,12147990675),(62,12214255649),(63,1085493966248714286),(66,1058470169528295470),(68,2028401908288117789427740214116358),(70,1288059732145463303),(73,8301908637060728848417),(75,1058469619772219438),(76,166029410197518),(77,87420772114478),(78,87420772081710),(80,26296202859673312393682958),(81,9150666050926625734753),(82,123708078530713),(83,873803891430621217),(84,13624639659),(85,57128275416953138807308302),(86,105563720744993),(87,614091105937163539978153820274),(88,1121520015159574561),(89,202317723639856),(90,6937153601551558143637048504352823),(91,1080943082922696719),(92,74962293205203113708044403),(93,8486511185786645037089),(94,1892466),(95,103669853657478479409840153),(96,72544035688076183927504942),(97,132506923581486),(98,118210385412143),(99,103669853607938883508887577),(100,1013429226190348403),(101,1121528809910419486),(102,105562713768000),(103,61151628041264717849776158832480411680),(104,34155991619640422893355022),(105,299607786041985620508739362830),(106,704545),(108,106115087286387),(109,1917111),(110,119309226369078),(111,40047780603555444514679510182492823584),(112,8855450501034159759384),(113,557134680053386916845965181064),(114,2040042),(115,7896053226599632543859),(116,74962293205220157346357362),(117,2765619113909240922575080333122651295205023770),(118,8892389096104876261490),(119,871582329921244422996807303200),(120,97318121644078),(123,2398324453402820730905),(128,8486376028315639283728),(131,8670789457197181001843),(133,34156102475772741496127520),(135,1008911880117420065),(137,16624574905798597462450198),(138,129207784169611),(139,127004264259630),(140,7158160953350030549130),(141,129207717519554),(144,72846451466273501114941504),(145,15772262514),(146,9150449851754554531870),(147,19442231328228242143259605249863049250),(149,1072086299564922611997035716622),(150,11806425149669825126432),(151,2398324453952106733582),(153,9187564045423189819537),(154,299616250293804031866558930976),(155,131956496498832),(156,12013690994),(157,8855153311843775291504),(158,106114751537198),(159,103371644029684287965691991),(160,127004801294382),(161,1843359),(165,106115020177522),(166,7489814991473813487630),(167,96768433111086),(169,1008911880117485601),(170,132503030800430),(171,132504104607790),(172,1499309),(174,8892393609601316421777),(175,10588976081697312604185),(176,1053936882281431087),(177,15771885707),(181,14429708334),(182,136901815599274),(183,7084346956007787855919),(184,1008911879848075288),(185,1117009269444927603),(186,7084265876919166050368),(187,2398328957002448101393),(189,1080969475564634159),(190,106114751766574),(191,911187042372313055878980624431),(192,1121528808970534942),(193,7084382987553854324783),(194,34155733468816078933450784),(199,16624574865262352122691598),(200,716157013214765191),(201,1342132619454013450),(204,7157994304219489812526),(206,58640023505268317957013550),(207,264949393471234821048244518918),(208,299615645461891783583664103471),(209,869293696008380462),(210,1040428282355720238),(212,869293696008437806),(213,1445740148687560726),(214,15100747921),(216,103365704048686),(217,1022418831782789166),(218,873795096142897198),(220,1080963428250681391),(221,1085468126920122414),(222,70729318477791022252343343),(223,129207784005678),(225,106115489734702),(226,1053940179675463727),(228,247723820377620494),(229,194621209395299),(230,70729318477786623937232943),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(235,86871284777103),(236,24846642993039092099235815724867576661325478240270),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(240,132506319429747),(241,8892389086758758916231),(242,8670983143869679607923),(244,247603725516224686323537100806),(245,8633846428353745231919),(247,86743637538542289527496718),(251,1892545),(252,67706930294907139951525921),(253,10847144912192706764806),(254,1761394),(256,8671005642624014049326),(259,7748141471044366229518),(260,41210936229524098879525560265788997664),(262,1823976541990764550),(263,131953677172782),(264,1499250),(266,9150593972440189042721),(268,116561924391106),(271,119311374565491),(272,129758144512046),(273,12618117929805699014681),(274,2028448957264014182868043046445090),(275,873802243371130926),(276,1008911879848984609),(277,1085494515199189038),(278,15772262446),(280,132506923434153),(281,977399330331181209),(283,8892154900677513232430),(285,1085466478256726062),(286,8892389103802531315759),(287,1342130966025822218),(288,1013429227600052418),(289,71031549932690281230909486),(290,873792345753042990),(291,6715330999843625779233),(292,2039922),(293,8892389089507538174006),(294,61146921975065661993044060364001869858),(295,1042382087327481035551121268761),(296,8892389095005096312896),(299,12148170866),(301,9150666030035837517881),(302,255045873156951779398740230154),(303,8782530966035846037480816169443342),(304,1121520016837673154),(305,950359589014364275),(306,26296165943667166837727246),(307,15772000427),(310,4021867640762111950892),(312,1013429226861772953),(313,4543735175507282780123184111296545),(314,1072086299564922611997169942559),(315,1085496716772769856),(316,134702389682331),(317,11142342363015744405542),(321,10671595535),(322,873796743262683250),(323,15235440754),(324,13577312604388730609711),(325,1121526063279177922),(326,5030631862445970881631764957560864),(327,15235178610),(332,122105197422654854925770786),(333,5030631862445970836595770831593519),(336,36572035410387666330664985),(337,98968060395688),(338,61149295034321960945753504327458455586),(339,918844288166740082),(340,1581170),(341,8855256894083166822423),(344,1072086299564918101250582765585),(348,12013748338),(350,968361341395017863),(353,118208171556999),(359,6789194545579405934697),(360,819754100241612915),(363,15235260584),(366,963886882650996851),(368,20106906153538239719257918478580187158),(369,134156190376050),(373,7158048349614041513999),(374,136354542592115),(375,1085491219751665858),(376,4868347812305910135883642096189487),(377,3800466176179932749849),(379,869298094323687600),(381,1121502422503882887),(383,19647258430245742634549270),(384,100617327837352),(385,72543851175597248313688179),(387,1860030631267131423),(390,12013789298),(396,581900130225930512271197724686),(397,1013393482733314071),(398,12323433926726932578318),(409,123708078497937),(411,62480652685583583982843168605641965590),(412,98967590625448),(413,6567549832735775522847),(422,1080950779504091151),(426,9150449851753615007760),(431,4169428079252425007121),(438,14161436786),(440,1085466478256726161),(441,134704335839346),(442,1117019165787865203),(451,9187564045973952413841),(453,711654513233231905),(455,1085484072456175761),(456,918844288166781075),(464,2271889873847502041422045460684834),(474,1103499570611110003),(476,36572404390318332344270870),(479,12618036865013211652127),(480,36573252963063721120546848),(484,98967926169768),(485,92919940833326),(488,15101083805),(491,15436898419),(493,8560329705973458714759),(496,9150670557277314367603),(497,51512615428902368443526764086327394335),(498,12618117938603604238358),(500,1058446528081911922),(502,15839436914),(505,103371643899066700337438802),(507,16175161405),(510,34154552733070276901994527),(513,136355281272947),(515,96722957958226299228446752),(516,15772303499),(517,1013396787845799966),(523,279794095989347741577211330592),(525,15704678447),(528,1080969473349263407),(532,136355281313907),(538,34154552733070276230897686),(540,15168348274),(544,36574175471421786637598734),(545,31435871731103500308176927),(549,123708548259985),(554,1916979),(559,6936809037711749038195),(560,105560767258688),(567,846776797584769139),(573,851280397144834163),(583,100616723710066),(595,9150296712869919252510),(600,1103481976277581939),(601,16442933362),(611,1022573837773095336522956595222),(613,819748601005752435),(614,11142342353119804121105),(616,129207783759947),(618,4464630027627306311705),(620,1917109),(630,91277921235013572783104045),(646,4543710409148386094868209466605594),(649,15705358563),(653,124806650757288),(663,1008911880251703329),(673,129204562903086),(678,1302603),(679,299615645498780756036223762457),(699,132506923409578),(700,132506923581613),(702,58034195383254618657267743),(704,1080969475833340048),(717,36574175471421784489861134),(770,16376496321),(786,14315123789751604543522),(791,3449143),(792,34155991687204313848217632),(793,3514655),(794,3547439),(796,13577348635934797389872),(798,3481873),(804,19647110820272602343530518),(806,3383583),(809,9150593972441799458873),(810,3547423),(812,4169450593403546238990),(813,14794739135668052885538),(817,3186983),(820,3186987),(822,19647258394225192691089440),(824,3481903),(830,26844479594),(843,3547457),(844,107295856132375647535620130),(845,1008911880251736097),(857,945799904360652814),(858,3514703),(863,3449175),(867,74961887183172657987985472),(869,711649014735487006),(877,1035908187906162790),(880,3449191),(886,12953469098),(887,36572404367797585294180384),(894,1080944184179867760),(903,1116972981198831736),(910,2040035),(913,53801368229771473083162638),(923,12617859231),(967,130568453148416927244681254),(985,6715330999292930342966),(987,864771402066083904),(990,26297162157928485549760526),(993,1008886590141939808),(995,1445717610041311280),(1012,9150670557277784318166),(1045,2730433392477196206094),(1075,1035914782559297551),(1079,131956428898385),(1095,3383655),(1099,9150621011627119288416),(1100,9150621011629736509529),(1101,69518842983037269615321177),(1103,106394622792095407274688544),(1104,2941215),(1105,19647110820264355939172366),(1106,3449209),(1110,3383599),(1111,12618009843414642122777),(1113,36574175471427282584993817),(1114,36574286124865180886564896),(1116,106114751733806),(1119,16376537323),(1121,36573843430029008950460454),(1126,11142297321521979711530),(1129,11806425149669892284448),(1130,14206428078128464511811598),(1131,1008911880251637793),(1136,14508844018487257410519054),(1140,132506923581642),(1141,19647258394216945615552526),(1143,11946664090),(1149,3514721),(1151,3481935),(1153,2744623),(1155,10551929453568162258958),(1158,195),(1159,36574286084320138514333728),(1160,11843201539279130247199),(1163,16926990828142991851642902),(1165,2810143),(1166,26599578080260235488083990),(1167,3383639),(1171,819735405792378934),(1172,3247018815225808371782),(1175,9150593984536427307062),(1176,29319698144468883111936022),(1178,12953469082),(1183,10671562899),(1186,10671538318),(1191,19647258394225192422604814),(1192,14429708435),(1193,3383631),(1199,16174817453),(1201,19647110820264355939139598),(1204,14508844000472858901004302),(1205,9150670557827942449320),(1206,9150666047630171045977),(1208,3481969),(1219,1581239),(1225,8053899350),(1226,16710942806),(1227,1085462078800461854),(1232,19647258394225192691040270),(1234,1116998270905163831),(1236,1720479),(1237,13872496542762075086873),(1239,13208332681418425950255),(1245,129207784038539),(1248,132506923581610),(1250,16710811702),(1254,10671571091),(1256,279794095952431733781381193750),(1261,1933493),(1266,15906521293),(1273,1540205),(1275,1085497268072161425),(1281,299615645461891771489036132384),(1284,963870386419859479),(1294,87421510361227),(1301,1657386792527863856),(1302,15772262554),(1305,19647110851799450076315670),(1306,6715263390866586460175),(1307,596758433233301074223644999712),(1311,16926990841650492131688462),(1312,12953264273),(1320,15772434637),(1325,3579064711052293357600),(1338,1657386792527601681),(1344,1540287703315832914),(1345,10551929453568162258970),(1347,4169297444625050714129),(1353,1925293),(1354,14094516363),(1365,96718234826095207838384153),(1374,14295728282),(1379,93469629595694),(1380,12655011418502538395680),(1386,12987052816778589241376),(1387,1720347),(1391,680011),(1393,16175161525),(1402,15839092891),(1403,16376537293),(1404,132506923376816),(1405,1482931),(1406,12953403546),(1409,1925259),(1414,183632065593358),(1419,2039989),(1428,100615985512595),(1437,34156139337718097458356256),(1442,1116992773347090489),(1443,648596970684858415),(1449,14094516383),(1451,12148097178),(1452,819754099772031030),(1454,1392797),(1462,7084369463005371957271),(1473,1116998272919207993),(1478,136355885244596),(1484,873796744135131270),(1491,11031603344631304355874),(1493,34154552751084675411476494),(1497,8486511180284925698087),(1501,129207784546474),(1503,86871082655759),(1504,1504258906229702670),(1507,1080950778497736734),(1510,87421443252359),(1512,26296202859679909463449614),(1515,864777994169081871),(1522,11946770591),(1527,1035914781552861214),(1528,810742502202261534),(1535,864778550032515136),(1536,13557530771),(1537,15705194700),(1538,1035945574924869696),(1548,1585329197751664672),(1549,111225640025577860217970735),(1552,132506923630768),(1557,14429667475),(1561,968383331963191431),(1575,8892141388778314014750),(1576,12953518256),(1579,16712040629),(1584,1720477),(1587,31133049948863736691679246),(1588,13020422301),(1589,9150404799260976144438),(1590,1117015863091470423),(1591,1117015867252736089),(1593,16175161532),(1594,13208337187767973240879),(1595,131955691233424),(1597,34154552733070276633559054),(1601,15101263953),(1605,127004197142558),(1610,1080963972637270070),(1614,1288055334098952214),(1618,1761427),(1623,12322934004627232448526),(1624,100615985512601),(1628,1116991675178483832),(1632,16175161537),(1640,1654941),(1649,12148162714),(1656,98967590600851),(1659,963870386016215063),(1661,2951812344557387202574),(1662,9150620988537844391975),(1663,1504242962169978911),(1664,12322888959833321889823),(1669,1008893184392421391),(1672,11806425149670160719904),(1674,1771099121151472033814),(1682,440758341246273838331061338126),(1697,1657386792259166225),(1703,1085496718316142761),(1721,13020659871),(1723,14508844018487257410486286),(1728,129203757498414),(1732,1360122824748253201),(1733,11806461178467179749408),(1735,10551929453569168900127),(1736,7158138426005172338822),(1737,14508844000472858901004305),(1740,15771983918),(1742,7158129427602614665262),(1743,864778000343957537),(1747,436896997509955606),(1749,26296534923593984359268377),(1752,819741997224288271),(1753,10551929449170115747865),(1761,1974445),(1763,15906463915),(1769,1080969470195408960),(1776,11806208971939774726173),(1786,16376537298),(1795,113643491624268673533354039),(1803,12953493657),(1805,237499880914958),(1806,1058457524204880006),(1812,1080990361923018823),(1830,129207784521867),(1846,873798945037435014),(1848,8855473062466562695215),(1850,58034047809302028981575737),(1862,96768432914478),(1863,5387097863744825712655),(1865,16926990787607296603275286),(1868,96723215973969593341706272),(1875,8855473083357954695207),(1876,72544035498842526474166311),(1879,72542633375177580191539238),(1883,31131906138136776894832665),(1884,1121528814205796521),(1889,4665484102188652763256395961466894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24bc29b83d30215 0x201440488011006 0x12ac0124109803e 0x1e8c3d58bc7024a) (w 0x296a012c7a70f1a 0xee41ff8dd3180a 0xd94255836b09d2 0x3ac082814500aa)) (q (w 0x15c1698109004a 0x5141b24055803e 0x4141dc850d06d6 0x1e7442e88110ca6) (w 0x15c16980550ff6 0x3040218249003e 0x15603c8077003a 0x3402180410159))) (q (q (w 0x34021407980aa 0x3045ae80ac8183 0x1dc124805500f2 0x21d200ec01d01b6) (w 0x24bc25587ab077e 0x15a02ac01f07e6 0x366401140779b32 0x1dc1ae82b900f3)) (q (w 0x741eb80c280ef 0x30e16b89c08183 0xe6c3f98a830f29 0x30a075c6970caa) (w 0xd841b4822702aa 0x10241438e4c8213 0x36741e582431c3a 0x4e411d82a3029e)))) (q (q (q (w 0x1fc060810904ae 0x8c060c077003a 0x1ac1b68a948213 0x53c74683cb03b6) (w 0x95c09c823b0546 0x1dc060810900ae 0x212035c01d00fe 0x150c247823707ae)) (q (w 0x30c1b040779b32 0x1dc0da80170602 0x1de06d8d990376 0x1c3a00ec06b003a) (w 0x82440d406580ca 0x2160678c1880d7 0x6340a28081007d 0xe040d840c18312))) (q (q (w 0x5ac1ba40c399e2 0x27401f40cf803a 0x15a084c2010486 0x424085c1650572) (w 0x33e00e80cf02ca 0x90a088c0bf0445 0x215406d806907d2 0x59403b820f0146)) (q (w 0x1a6067801d00da 0x150c04e809b1cd9 0x9cc0a9406d807e 0x2d5c13184e680ef) (w 0x5946cc81090a86 0x1a200ec01d0137 0x66a00ec01d01ca 0x179400e409d8232))))) (q (q (q (q (w 0x30ac122401d80d2 0x1a461584ca80d3 0x5cc274406986ea 0x2403c84ca8147) (w 0xa1c0df406980d2 0xae42a140cf8812 0xdb403480570213 0x68a034c06909ce)) (q (w 0xbdc16841319c2e 0x95c671413988f6 0x5ae1998732829f 0x8c00e811b06e9) (w 0xbfc230891c8237 0x128c1388a091706 0x1c042c6842d0a02 0x18620b9c01f01d6))) (q (q (w 0x1eaa0bcc36104f2 0x5cc38087a30c72 0x15c40bc836b01d6 0x48c035801f0006) (w 0x51400e82a903fa 0x36640da82910236 0x3a64066400380d2 0x19340f6868d1b02)) (q (w 0x2e0c18d80c11d26 0x8842ca850480d7 0x3602060cd99036a 0x1fca017c02f0066) (w 0xce5c1806b05fe 0x1eac5f782230ea1 0x1b1450480330f26 0xdac01780eb01c6)))) (q (q (q (w 0x146c1b0803b060a 0x3040d9828f03a6 0x15dc148815702aa 0x5140b48167036a) (w 0x7c03f8d9900d2 0x46c00e800303fa 0xbe1ae80568007 0x186c1b989e51805)) (q (w 0x15c019c3590c32 0xe034811b0006 0x52c0d4800b013d 0x2b409e88b902fa) (w 0x424067815b036a 0x3664001800d06ea 0x70c098838a8017 0x56c1ad8245074e))) (q (q (w 0x6741d3403b82ce 0xec0a5805706b2 0x46c005800302ce 0x56c056400b80d2) (w 0xe00180690016 0x36645dd82610a05 0xf5c001801d0046 0x42a001c0030492)) (q (w 0xc0b2811b0212 0xee05a881e8017 0x2a001c09b0005 0x26ea001c00301ca) (w 0x150c2478e6d07ae 0xc00e8097007e 0x39d4451400b9b32 0x15f42f28cb9035a)))))) (q (q (q (q (q (w 0x1edc0cc809f0522 0xbac0ee81df03b6 0x59c0b481b50d96 0x7404b898702b6) (w 0x2c0a28d990006 0x139c23484028017 0x2c06d8002803b 0x1a61b583648017)) (q (w 0x2c001806d01b5 0x7a2001c00b02ca 0x23bc049400b811a 0x206c6c5887e80d7) (w 0x1e405e406d900a 0xf8c3fd40798006 0x69407881d680ff 0x2d5c01f80030186))) (q (q (w 0x2f401180790996 0x24441cc403f8006 0x23619580a080f3 0xbe6cc802f007d) (w 0xdac00f80d30f6d 0x7441b085ed03ee 0x1c3c17589270d96 0x5a40b3802f0006)) (q (w 0x34c4084093807e 0x21bc56a87fb0f3a 0x7c07586d7026e 0x160423785ed06d6) (w 0xa440a281f7045a 0x20402e803f036a 0xbc0a08ac70072 0xe601180930006)))) (q (q (q (w 0x27042ba802b0a35 0x8ac01f81b5002e 0x8c001802f0072 0xbe0fb8002802f) (w 0xfc017815b014d 0x17bc00180bd002e 0x45c00185e10006 0xe00180bd0006)) (q (w 0x9a40b085651801 0x3c1bc80030c36 0x5e57e893505a2 0x2eaa017c06b0d35) (w 0xe61ba80c50062 0x18bc35f805500fd 0xe4001403f803e 0xdac1ab8383005e))) (q (q (w 0xc414040398472 0x1a3403c88ad003e 0x3a9c036881b04b6 0xbc01c87a7100a) (w 0xc1b583570706 0x2a4600402f8472 0x5c017836305a2 0x1e543de87f2805f)) (q (w 0xe600f8bd7180a 0x17640883330eb1 0xa7c13e88cd10cd 0x1b6131836880d7) (w 0x19ac080819314e9 0x25c442f820d0052 0x7cc07e805f000a 0x258c451869303ea))))) (q (q (q (q (w 0x71c19588d318f6 0x16001829f025e 0xa6017806d09cd 0xbe12a8ba700b5) (w 0x41402dc5e3003d 0x1fca03cc8d500db 0x178c01c406d80da 0x193c31783170b62)) (q (w 0x1fcc0fa806d193a 0x5c0018795102e 0x363c00f406d8052 0x233433986330bc6) (w 0x2a03fc003053e 0xc8c1b781470292 0x1e0c31989a111c2 0x164339808f07fa))) (q (q (w 0x1fc3e2885f00d6 0x8e413383390426 0x1b414f80230052 0x1a44a7400b8006) (w 0xa7c047800300b3 0xdac0b6407f8006 0x23c4ca810511d6 0xa4005807f03ea)) (q (w 0x2e001806d053e 0x32bc5e08c830ff5 0x36c413a86b7138a 0x1ec43fe880101ba) (w 0x1b414f80290016 0x14c273400b8006 0x2af455582190ea2 0x2fc4456836b0d1a)))) (q (q (q (w 0x8e413388cd0cda 0xa7c0118a2d0052 0x1e4c3d181f500da 0x162029c0030016) (w 0x1e7202cc003053e 0x21410c87510896 0x1a3437b8abd1556 0x22b41b586b511f6)) (q (w 0xa7c466866d0ce6 0x26ba03fc00303ea 0x105c34685af111e 0x64a049c1f511a6) (w 0x2cea04bc259174e 0xccc3ce809700d2 0xc8c19383290ea2 0x7c5f7807f0126))) (q (q (w 0x1640188bbf0116 0x1e8c3c981f500a6 0x1b4005878d0f3e 0xc011860f145a) (w 0x8e41a680788017 0x3a9c40287a70052 0x54265800b0006 0xe0c073400b8016)) (q (w 0x2c434d852f00a7 0xa40058059801a 0x3c0b0400b802e 0xde44af82d118e6) (w 0x31200bcafd126a 0x8e430d83750156 0xc4e085750172 0x23c011802987ae))))))) (q (q (q (q (q (q (w 0xa4467d40698006 0x3ae41ff8af9085a 0x23a414582390672 0x15e400189c10aea) (w 0x1a4047802303c2 0x1a61eb8003002e 0x32c014803106e9 0x15e40018069002e)) (q (w 0x1a61eb800b0046 0x3400b805906e9 0x2e001800b00d2 0x2c5c40489f31835) (w 0x4ac380880506fa 0x15941b340178ffa 0x13a41be8afb13b6 0x125a005c0230016))) (q (q (w 0x140c44c40198032 0xa842d489ab0946 0xc62034ca410eca 0x1d1421f8a8707fe) (w 0x1e0c4c980691ce2 0x12341eb800310e2 0xc40c5864f114a 0x1bb2034c0430bc6)) (q (w 0xa0414882390272 0x7d4034406d84fe 0x19443388cc100da 0xc02180310316) (w 0x1a60b3815b028a 0x1e64e0857515e9 0xc8c1b782a50ad5 0x344414f8239000a)))) (q (q (q (w 0x205c3c1806b11a6 0x25c42ac800310e2 0x193434686510ce2 0x125c14f8e28800b) (w 0x63c13f85b10072 0xc0e4800503ea 0xf5c03c806902b6 0x19c432786bf020a)) (q (w 0x51400f8a830ca2 0x1ae001808f0016 0x1da407a82330941 0x206c12d80f71d26) (w 0xa7c062407f8006 0x178c67f83cf00fe 0x8e42b783ff09c6 0x140fa827f0502))) (q (q (w 0x194433888ff0132 0x294403580310316 0x1a40ad81450006 0x161eb800b00f2) (w 0x14dc3c783210749 0x178c3d5406986f2 0x1b43d3863500d2 0x10c018816700f2)) (q (w 0x1e8c0fa800b07ae 0x3442034c003000a 0xa7c096827b005e 0xd7c0b5879c805f) (w 0x1d4402d8003195e 0x19cc09283290d6a 0xa7c0fa827f18f6 0x1f1a035c0030f2a))))) (q (q (q (q (w 0xa7c13d802f012e 0x23ec37b8084805f 0xbc33988ad0d6a 0x1d44199879d178e) (w 0x24c19383290646 0x2efc045801f17de 0x1e43d3806b0062 0x1e8c0fa80690f2a)) (q (w 0xc002878d0f3e 0x162ac800b07ae 0x2022017c3d700f1 0xbec3ab87fb1166) (w 0x314452085030642 0x9f426682910e72 0x19c406c823904ce 0x10c018818b0ca2))) (q (q (w 0x249c00180dd028a 0x1c8a034c16902ce 0xa7c400801705a2 0x1fcc6d88003100a) (w 0xbc402816700d2 0xc00288010f26 0x1392002c0230016 0x1404241842d161a)) (q (w 0x1443ce82ef117e 0x15d41f085ed0f36 0x23ec34689530196 0x370c4cb84070d2a) (w 0x353a005c1f70f2a 0x2efc5718bf1189e 0x370c06581250016 0x1401181f70006)))) (q (q (q (w 0x128c138802c8017 0xb65e38ad4802f 0x29d4017c5710805 0xccc280873318ee) (w 0x274200bc7a7002e 0x1a63a88a0909aa 0x1e6c016879d002e 0x9f411c80470bda)) (q (w 0x1a54456897111f6 0x1eac469868d0d26 0x2c3d3829f024a 0xc00281f70f2a) (w 0x1a200bc0050bc2 0x23ec016879d0666 0x4943d588d30d2a 0xc43cd8bbf0f2a))) (q (q (w 0xc00587a703ee 0x142f08017000a 0x31cc1be8cb88017 0xfdc1cc40179a9e) (w 0xdac015846e805b 0xa4413e88eb0472 0x19c43468407002e 0x41448386510c9a)) (q (w 0x370c00185ed003e 0x353c12840178aea 0x10b413b402b83ee 0x8e42b683ff084e) (w 0x23fc015829104fa 0x7c48386510ce2 0x7dc00180170bda 0x15d46e1800b000a)))))) (q (q (q (q (q (w 0x2c001808f0046 0x1200bc0050bc2 0x12bc1d0402b8bda 0xb5443f85fd0bf6) (w 0x2f444b188d30b52 0x1a3432788a5020a 0x932018c9070c9a 0x35dc1b5825513e6)) (q (w 0xcac191829f1a22 0x25c4346803104b6 0x241c0e486510c9a 0x148c015801f020a) (w 0x5c005800503ee 0x12ac02e40318006 0x4145e8833709aa 0x241c32786bf114a))) (q (q (w 0x1766e98ad4808f 0xa5c19989a5008d 0x207c40d80030842 0x1cec21681d8808f) (w 0x1d6425183330a02 0x16a416a84d50bfa 0x193c452881317a2 0x1a648386510c7a)) (q (w 0x10fc63b802f0b19 0xccc06483550a02 0x35dc4b48069134a 0x1b3402e8811008e) (w 0x194432681ef12e2 0xac00f8105120e 0x7dc018881b103e 0xc00b800b000a)))) (q (q (q (w 0x2e001800b011e 0x2c00bc5e10009 0x7ec000823e8017 0x95431286630cd2) (w 0x23ac6bb8217065e 0x8fa000cd1512c6 0x199c33581fb03aa 0x31ec451805f041a)) (q (w 0x100a015c29f07fa 0x29d42b8850118ee 0x3bc3fd83330e72 0x17b400f800119ee) (w 0xa7c12f86d70e02 0x3742ac8523100a 0x7dc3f987fd0f62 0x1e2017c0031012))) (q (q (w 0xa4405c8c210a5a 0x156429180030002 0x11e6a7824a8063 0x139c00e83b5117d) (w 0x762ba88a3028a 0x2b5421682310495 0x22fc117801280bb 0xc8457182ef16b2)) (q (w 0x1fec14880dd003a 0x2024549801f00ba 0x11c148825f0dae 0x17b401880f519ee) (w 0xc6d8802f1526 0x1fcc3fe87b10f26 0x2024002802303ee 0x2d72002c00b002e))))) (q (q (q (q (w 0x17bc002400b8082 0x5e2f880048027 0x4d200ec5e50009 0x2044407802f8956) (w 0xc640b881b103e 0xffc30a85710cb1 0x10ec1038319171a 0x13441444041811e)) (q (w 0xf4c35b870119fe 0x215442888410256 0xcec16c8041112e 0xc14f83d7011e) (w 0x2a02020c9870062 0x1adc3628d0115be 0x17e1978de0808f 0x83402f829904e9))) (q (q (w 0x32740c580ff0292 0x6c02386970caa 0x25b4438878700de 0x1f341a6887f1096) (w 0x2c0c018804110ca 0x144c380030016 0xc600e80170026 0xffc216821f0a01)) (q (w 0x1402020cd011782 0x1d640f2833302fe 0x254c32a86f71b66 0x207c40780410d6e) (w 0x261c001881717ae 0x10a42804047800a 0xa242c78571085a 0x210c29b812b0e02)))) (q (q (q (w 0x1a614f884f108e 0x12c6a1817b059d 0x1d9408083210666 0x1c0407f80f90056) (w 0x217c43a812b0002 0x23c14f84f50f8a 0x2ca000c01b0006 0x1adc4a9812b0dee)) (q (w 0x80c03480010082 0xcec16c8e6d0546 0x5644c3830b011e 0x15640238003053e) (w 0x2c0c00e80170026 0x382000c031000a 0x1adc32a812b1b66 0x206c42588710082))) (q (q (w 0x261c0008865069a 0x5c0098003000a 0xbc3d540018062 0x142f8879b0bca) (w 0x43d380130f46 0x1d442058036802f 0x14dc3cd854f17de 0x1e8c2f287ab0be2)) (q (w 0x1e543d3829f0026 0x1e740018005130e 0x60118001002e 0xa44680890304f9) (w 0xffc11c80b9101e 0x23a44e080790be2 0xf5c01189870006 0x261c5eb8987102e)))))))) (q (q (q (q (q (q (q (w 0x4c0018001000a 0xc041b14017803a 0x2684216836b0462 0xffc11c829119f6) (w 0x23a44e080790172 0xf9200dc5790006 0x6a015cc9d1236 0xbe00183d7011e)) (q (w 0x12018c30119c5 0x4c00e8001005e 0x313a00bc023002e 0x2e45df82c50062) (w 0x261c3ca80790036 0x740018017000a 0x400983d70af2 0x1b1c40840018046))) (q (q (w 0x19c02c4005930e 0x56c02940138162 0x6e1e88d9e802f 0x4006804305da) (w 0x1a6c00b852e803b 0x4c000800d003a 0xb142d040138002 0x340218012802f)) (q (w 0x179402d40018002 0x65401a8b468027 0x2440de401d832e 0x24c2017c003032e) (w 0x1d645b68dd3095a 0xc62468811180a 0x2f9201bc0d71351 0x98c4d440419a4a)))) (q (q (q (w 0x10416d829f0082 0xa7c01b819b0102 0x12400a893f0062 0x41c2f080130006) (w 0xb744d440318002 0x13a46e3828b078a 0x28b401880090996 0x594009848d0002)) (q (w 0x2009c0010046 0x4a018c003003a 0x79c0b040138bca 0xde0e284cb05a2) (w 0x122023c1751035 0x43c0a98a1d127e 0x6540cb803518d2 0x1794009804b8002))) (q (q (w 0x8a009c00102ca 0x14e0008049020e 0x2db45c184c71169 0x2b5425586cd127e) (w 0x20443f98dd3103e 0x61202cc0130002 0x1d8202dcc6d1706 0x1a4442e87fb049e)) (q (w 0xa7c6368e9900b6 0x24fc00a801300b2 0x7a02cc0030002 0x1660298059194a) (w 0x7c6378b8305c1 0x66c07a811f021a 0x1fcc6e9881f02ea 0x19e004881b1022))))) (q (q (q (q (w 0x33ea034c2c30001 0x434437819b0102 0x19c14f805b179a 0x3d4636806280b7) (w 0x2043a1819b179a 0x1a44456827d1b12 0x194c3fd88d30d1a 0x13a41ff805b10ba)) (q (w 0xc14f8069003e 0x132c11c801300ce 0x16e00080590012 0x892031c06900b1) (w 0x13c42778e9900be 0x1da46d3804f0356 0x21fc3e688650556 0x21bc05b8cfa809f))) (q (q (w 0x1e1c0278bcd0842 0x13a44b683ff0016 0x216412d8063003e 0xc265823900b6) (w 0x4c02c80670012 0x13e00081650002 0x13c00985ef0009 0x2f94040809c800b)) (q (w 0xc0b18e6d0082 0x1bf202cc0230002 0x16414f80151606 0x1402780030046) (w 0xdac11c8736800b 0x1a5c31a8d1104fa 0x13a41ff8e1b00b3 0x108408e819b0102)))) (q (q (q (w 0x66c023819110de 0x13a202dc009023a 0x2042f8896d029a 0x64402d885910de) (w 0xc002811d0336 0x1602780130002 0x12009c5ef00c9 0x12a002c00102ca)) (q (w 0x12e000800502ca 0x2ca46588077008d 0x40b2804b032e 0xb141e44005800a) (w 0x2e645f2813319c6 0x106c0ca800f0002 0x3c01880010006 0x8c41e4404b800a))) (q (q (w 0x15d44e0838718ae 0x12c029404f8266 0x408380488097 0x28b44fb83908093) (w 0x1400080310aea 0xdd40118053001e 0x4029804b12a2 0xc027801c801f)) (q (w 0x3c00280070e3a 0x17b401440318002 0x47c000819b0102 0x8141ed40298002) (w 0x8f40b7859708ae 0xc05c837503c6 0x159c2028267000a 0xa400484cb09d2)))))) (q (q (q (q (q (w 0x8c0188005001e 0x17945948012801f 0x4740ca80008027 0x3c00081630026) (w 0x40b18012801f 0x3e00780228027 0x3a00cc3d30031 0xce2007c00102ca)) (q (w 0x1ec2288549002e 0x2d4c133856500ea 0x24fc06b8be502a6 0x58c024801d1732) (w 0x3400280030026 0x3c0ca8197006a 0x114403940138002 0xb145a980750aca))) (q (q (w 0x35c0a9807b0672 0x2e641b481cf127e 0xf5c2bc8115003a 0x3400280030026) (w 0x3c0ca8197006a 0x40b280230002 0x1244a88000800b 0x8c0028043130e)) (q (w 0xe8c0dc82d0801f 0x261c1bc893508be 0x3c0018009057a 0x1812009c0050002) (w 0x261c2ba89350962 0x261c00180370026 0x3c0048007000a 0x4e04a8196801f)))) (q (q (q (w 0x594002800f0085 0x273402440058002 0x4640ca400f8002 0x58c0078e6d06d2) (w 0x28a007c0230002 0x28b412084a108c6 0xc00380371866 0x47c2f180090996)) (q (w 0x1e00780050002 0x139a00bc30309cd 0x5c2ba8615076a 0x4c0048007002f) (w 0x8c0008005001e 0x242f88016800f 0x1400780070026 0x40b280230002))) (q (q (w 0x1d5a002c2490003 0x28fc76187fb05e6 0x3e0008210800f 0x2f2009c00103f9) (w 0x3a9c05040178002 0x6143d3834d100a 0x14bc5c1828d0536 0x4c00f8c6f017a)) (q (w 0x7600280010006 0x20443ac82f3102d 0x1a3401640238f2a 0x22ba014cc9d0c9a) (w 0x1e4c5f787ab017e 0xa4016c7510f3a 0x7c50480170046 0xc297801d0026))))) (q (q (q (q (w 0x760028b830002 0x1e543f98eb7102d 0x3aa44b140238eb2 0x129c635808f122e) (w 0x2014753808c8053 0xc621a834d10fe 0x1e9c3d18a030f55 0x2e0c01180290062)) (q (w 0x7c504801b015e 0xc00e80170026 0x410880050002 0xa61248b44803b) (w 0xc19480190ec9 0x6637086bf0c5e 0x1fec3ab82f31001 0xc64e864f0032))) (q (q (w 0x31c01d4019968a 0x2e0a018c759102e 0x5c01180358492 0x8e29780010006) (w 0x1a01bc45513a1 0x23c00c802705a6 0x4c504801f0006 0x8c297801d002e)) (q (w 0x32c05e802c800f 0x282401b87a71b86 0x1d443c98013003e 0x42978023000e) (w 0x28fa003c003003a 0x2f5c01382d3006a 0x7400080030fe6 0x660098a09003e)))) (q (q (q (w 0x23c0008029147d 0x8e001802705a6 0x1d5c0af82491011 0x40018c9d0046) (w 0x282400f801d0032 0x66003801b0026 0x1eac05e8bef0221 0x282401b87a70302)) (q (w 0xc0008013003e 0x1e5400d87930ea2 0x36c00e80070032 0x240e64007803a) (w 0x8a40a88a1d048e 0x26000800302a6 0x1440f80bd0061 0xc0008013003e))) (q (q (w 0x2ffc0cb40198fe6 0x3c00c401b808e 0x760e081708033 0x226c13684ed1011) (w 0x18c444c847907d6 0x227c21d81851456 0x25c434688ad053e 0x234c34a88fb0d26)) (q (w 0x38a4088887e8047 0x401188050ed2 0xa6c00e80030536 0x2e0c009801f017a) (w 0x640008559000a 0x3ec01b401d8006 0x8e0c287610ff6 0x219400580110f0d))))))) (q (q (q (q (q (q (w 0x21643b482ab10fe 0x246378023100a 0x145c18013003e 0x640038003003a) (w 0x425988be8017 0x4600381650016 0xdac39b807102c1 0x5940018dab09d2)) (q (w 0xf0200ec02705a6 0x743b6876503ea 0x370c01382d30006 0x2400b8c6f003e) (w 0x2c00280130022 0x37d200ec0070032 0x1a342e4891f027e 0x35ca011c399121e))) (q (q (w 0x202405e802306d6 0x2c00c8001003a 0x14637801f1706 0x1c00980110012) (w 0x1e00780070286 0x1e4c3ce80df0f55 0x415440098aea 0x25a2003c0070017)) (q (w 0x2ecc6858859053e 0x26ba008c79d1022 0x38a443889071142 0x1a6200cc7a7069a) (w 0x2844b481cb0646 0xe422d8206803b 0x72011c00317ae 0x3a9c4328019020a)))) (q (q (q (w 0x1e9c40d834d0f9a 0x345200cc0030002 0xa7c324832b19fa 0x4140088023003b) (w 0x1e72008c01f0006 0x7c00c8011004a 0x5c2ac80010026 0x110400f4011800a)) (q (w 0x20046d8829f192a 0x1fec0fe8809100a 0x400180110fe6 0x205a008c005002e) (w 0x17f2011c81f0056 0x34c7038649024e 0x369c43a832b0956 0x193c452808f0392))) (q (q (w 0x1252012c105193a 0xf4c63a89170042 0x1acc217802503ea 0x1afc370805508b6) (w 0xc0478c9d0c9e 0xc011801f020a 0x4c00f81050b0e 0x8600b80050022)) (q (w 0x843298bb3122d 0x4c00f8003020a 0x22010c017000a 0x7c0108795024a) (w 0x2600280110026 0x28dc366842d060d 0x57439c402180a2 0x960018291053a))))) (q (q (q (q (w 0x1b5c32d825300b9 0xcbc01282750cfa 0x15d41f680210662 0x1ec42ac80010006) (w 0x24bc40083d30ffa 0x1e4c3f987fb1012 0x5c009801f0012 0x41088011000a)) (q (w 0xa7c64a84408013 0x202440288011b62 0x196a008c7f30ff6 0x86c14a867d064a) (w 0x7d40418d930142 0x207c40b873b020a 0xc3da88130fe6 0x5bc4b540218002))) (q (q (w 0x4001857501d2 0x9600b80070666 0x414001801d0031 0x1ce42cd88048033) (w 0x2efc00c88091002 0x5c010802501c2 0xccc0fe801f1526 0x1c09480010006)) (q (w 0x6600280090ab2 0x7640d85371d5d 0x1e9a010c32b19f9 0x7c549835f004a) (w 0xccc0fe8733000a 0x1e8c3c980070006 0x6400480011916 0x24a2004c0010422)))) (q (q (q (w 0x116c1ff8dd3180a 0x346308cd10242 0x35440884ab11ae 0x40568005042a) (w 0x110a006c0170012 0xcac00b80bb112e 0x35403e800d035e 0x31cc0228005042a)) (q (w 0xc00480ad0706 0x49425581a0801b 0x34645879d0f46 0x1410a8c73008a) (w 0x405680030706 0x29400480d500fa 0x1c00480ad001e 0x44c0108a3e8013))) (q (q (w 0x8c408400d811e 0x32007c1050006 0x414001805705a6 0x4c00f800f001b) (w 0x3e00280170012 0x97200ccac900a9 0xa4c200868d00be 0x228c41587750c9a)) (q (w 0x1ff40a2815b0316 0x1fcc00c845b09ce 0xf4c6d8892f1006 0x20243fd802b01fe) (w 0xc00b8801000a 0x400781fd003e 0x18412e40198012 0x4ac0c5842b0526)))))) (q (q (q (q (q (w 0xfc362864f0d62 0x8600f83d300aa 0x20ac47084010111 0x67c010845b15ae) (w 0x1ec40f88019065e 0x36c440187f30ffa 0xac07f810307a6 0x200400288090ff6)) (q (w 0x7f400f8003002e 0x15c1698001001e 0xe3c2cf40198012 0x230c39c853506e2) (w 0x24bc40487f302ee 0x4421c880107a6 0x3c0fe801f000a 0x400b85130006))) (q (q (w 0x64004805709b2 0x14ac2b0842a8023 0x19bc33986e10d6a 0xcc4197819f0502) (w 0x1fcc3fe80190022 0xf4c6d880091006 0x1fec01580ff0206 0x5c40080051012)) (q (w 0x3c0fe801f0006 0x12ac1e0400f8002 0x1e8c0fa8013003e 0xc02b82d3002e) (w 0x1eac3ca80090f26 0x3e002800f0f3a 0x3e007800901b5 0x56c0fc81eb16b9)))) (q (q (q (w 0x2405680030706 0x7a007c00f11ae 0x7d4041801304ca 0xc3f988170e76) (w 0x1c199805705a6 0x46004800f002e 0x24009801f001a 0x342006c005002e)) (q (w 0xc29b8c1b0abe 0xdcc01984e68033 0x2014177827115ee 0x200415887010032) (w 0x200c39c8a351012 0x1400687b10ffa 0x15c00080030872 0x5c28980070666))) (q (q (w 0x360088009001e 0x1bbc0fa80bd0f45 0x1ccc002829d0f56 0x343ca87930666) (w 0x4001805705a6 0x360078009000e 0x1c00680a50159 0x2600480db001e)) (q (w 0x16435b854d0639 0x3d4519400d853e 0x21c4a2873906aa 0x15c169800d0102) (w 0x5409d400f853e 0x20421d8c668023 0x28740cb86db0f66 0x1c49f8bcd0006))))) (q (q (q (q (w 0x59450e87c3003e 0x4c008801b053e 0x1c0018bcd127e 0x72008c0170012) (w 0x1fcc40b881f03ea 0x3a3c1428040802b 0x1c49f81650002 0x20400640198006)) (q (w 0x58c00c810d128a 0x108400480070006 0x440018005002a 0x4c00f82f1002e) (w 0xc008842110de 0x594017400d802e 0x240038bcd127e 0x7c00782f08033))) (q (q (w 0x4437801503fa 0x6421080170012 0x160018005001a 0x43c437828318cd) (w 0x1f4008803d0842 0x24001800501aa 0xa146c84005802e 0x2f340008165143a)) (q (w 0x360048007127e 0x60c0ed810d0099 0xb8c079826b02de 0x3b40a782a70c2e) (w 0x28b40b184b307da 0x1c000800302ca 0x1fa42ba800918d2 0x3400082490026)))) (q (w 0x41864003800a 0x50c00180570012 0x2c00082110012 0x121a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h55 h59 h61 h80 h93 h95 h109 h110 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574600 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u39 Z1868 39),(R u123 Z3099 123)⟩,⟨⟨Z300,Z4165,Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3575⟩,⟨Z529,(R u82 Z1328 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3832⟩,⟨(R (R Z720 u80 80) u110 110),(R u126 (R u93 Z1535 93) 126),(R u126 Z2794 126),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z985 18),(R u98 Z1950 98),Z3318⟩,⟨(R Z349 u103 103),Z1192,(R Z2218 u111 111),Z3637⟩,⟨Z557,Z1394,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z780,(R (R Z1653 u80 80) u95 95),(R Z2911 u128 128),Z3974⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R u93 Z1051 93),Z2025,Z3399⟩,⟨(R u1 Z417 1),Z1225,Z2254,Z3721⟩,⟨(R Z616 u80 80),Z1429,Z2665,Z3907⟩,⟨Z796,(R u98 Z1731 98),(R u123 Z2952 123),Z3999⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R Z2089 u45 45),Z3496⟩,⟨Z471,(R u93 Z1274 93),Z2274,Z3787⟩,⟨(R u93 Z658 93),(R (R (R u93 Z1495 93) u95 95) u125 125),(R u61 Z2717 61),Z3931⟩,⟨(R u82 Z906 82),Z1799,(R u127 (R u123 Z3049 123) 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u109 Z1898 109),Z3111⟩,⟨(R u39 Z315 39),(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3602⟩,⟨Z541,(R u82 Z1334 82),Z2488,Z3847⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R (R Z2880 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3325⟩,⟨Z382,Z1210,Z2228,Z3661⟩,⟨Z565,Z1400,(R (R Z2619 u55 55) u59 59),Z3872⟩,⟨Z784,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u61 Z2919 61),Z3978⟩⟩,⟨⟨⟨Z174,Z4119,Z174,Z174⟩,(R u93 Z1063 93),Z2052,Z3445⟩,⟨(R u1 Z426 1),Z1229,Z2258,Z3745⟩,⟨Z620,Z1438,Z2679,Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2965,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),(R u109 Z2097 109),Z3517⟩,⟨Z489,(R u18 Z1290 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3793⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R u127 (R u123 Z3056 123) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u34 Z1911 34),(R (R u61 (R (R Z3149 u29 29) u45 45) 61) u62 62)⟩,⟨Z328,Z1182,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z545,(R (R Z1363 u31 31) u59 59),Z2539,Z3858⟩,⟨(R (R Z771 u80 80) u95 95),(R u126 Z1546 126),Z2897,Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),(R u39 Z2014 39),Z3335⟩,⟨(R Z400 u80 80),Z1214,Z2233,Z3683⟩,⟨Z594,Z1412,(R u123 Z2635 123),Z3896⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z3983⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,Z1072,Z2056,Z3464⟩,⟨(R u65 Z441 65),Z1234,Z2265,Z3761⟩,⟨(R u93 Z647 93),Z1443,Z2692,Z3919⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),(R u126 Z2992 126),Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2114,Z3540⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),Z2344,Z3813⟩,⟨Z680,(R (R Z1525 u29 29) u62 62),Z2753,Z3942⟩,⟨Z924,(R u98 Z1826 98),(R u127 (R u123 Z3063 123) 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4074,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z973 18),(R u98 Z1932 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z334,Z1187,(R u123 Z2199 123),Z3620⟩,⟨Z550,(R u123 Z1371 123),(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z3968⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4097,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u39 Z2018 39),Z3357⟩,⟨(R Z404 u80 80),Z1218,Z2247,Z3704⟩,⟨(R Z612 u80 80),Z1425,Z2654,Z3901⟩,⟨Z792,(R u98 (R u65 Z1694 65) 98),(R u123 Z2941 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),(R Z2060 u103 103),Z3489⟩,⟨(R u65 Z449 65),(R u93 Z1262 93),Z2269,Z3765⟩,⟨(R u109 Z653 109),(R u93 Z1479 93),Z2700,Z3925⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R u126 Z3004 126),Z4017⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,Z1135,(R u34 Z2128 34),Z3560⟩,⟨Z519,(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3828⟩,⟨Z705,(R u126 (R u93 Z1530 93) 126),Z2783,Z3947⟩,⟨Z940,(R u98 Z1839 98),(R (R Z3092 u59 59) u64 64),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4045,(R u1 Z12 1),(R u1 Z12 1)⟩,Z951,(R Z1877 u45 45),(R u123 Z3100 123)⟩,⟨Z308,Z1158,(R u98 Z2151 98),Z3577⟩,⟨Z530,(R u82 Z1329 82),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z3833⟩,⟨(R (R Z721 u80 80) u110 110),(R u126 (R u93 Z1536 93) 126),(R u126 Z2799 126),Z3955⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z986 18),(R u39 Z1965 39),Z3319⟩,⟨(R Z352 u103 103),Z1197,Z2223,Z3639⟩,⟨Z558,Z1395,Z2594,Z3869⟩,⟨Z781,(R (R Z1654 u95 95) u128 128),Z2912,Z3975⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4116,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1053,Z2026,Z3420⟩,⟨(R u1 Z420 1),Z1226,Z2255,Z3722⟩,⟨(R Z617 u80 80),Z1432,Z2670,Z3909⟩,⟨Z797,(R u98 Z1735 98),(R u123 Z2953 123),Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),(R u109 Z2091 109),Z3498⟩,⟨Z472,(R u93 Z1280 93),(R u109 Z2320 109),Z3789⟩,⟨(R u109 Z659 109),(R (R (R u93 Z1496 93) u95 95) u125 125),(R u61 Z2720 61),Z3933⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R u127 (R u123 Z3050 123) 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R Z1901 u103 103),Z3113⟩,⟨(R u39 Z316 39),(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3613⟩,⟨Z542,Z1341,Z2513,Z3848⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1541 126),(R (R Z2881 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3327⟩,⟨Z383,Z1211,Z2229,Z3668⟩,⟨Z588,Z1401,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z785,Z1659,Z2922,Z3979⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,(R u93 Z1064 93),Z2053,Z3452⟩,⟨(R u65 Z434 65),Z1231,Z2259,Z3756⟩,⟨(R (R Z643 u29 29) u45 45),Z1439,Z2680,Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2968,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),(R u109 Z2102 109),Z3524⟩,⟨Z491,(R u18 Z1293 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3794⟩,⟨Z671,Z1500,(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R u127 (R u123 Z3057 123) 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4071,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R u34 Z1916 34),(R u126 Z3221 126)⟩,⟨Z329,Z1184,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨Z546,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R (R Z772 u80 80) u111 111),Z1606,Z2898,Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u39 Z2015 39),Z3337⟩,⟨(R Z401 u80 80),Z1215,Z2235,Z3684⟩,⟨Z595,Z1413,(R Z2643 u119 119),Z3897⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),Z2932,Z3984⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,Z1076,Z2057,Z3465⟩,⟨(R u65 Z443 65),Z1235,Z2266,Z3762⟩,⟨(R u109 Z648 109),Z1444,Z2693,Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1763 39),(R u126 Z2997 126),Z4012⟩⟩,⟨⟨⟨Z255,Z4155,Z255,Z255⟩,(R u82 Z1120 82),Z2117,Z3542⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R (R Z2354 u45 45) u62 62),Z3817⟩,⟨Z692,(R u93 Z1527 93),(R Z2778 u62 62),Z3943⟩,⟨Z934,(R u98 Z1836 98),(R u123 Z3068 123),Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4075,Z88,Z88⟩,(R u18 Z981 18),(R u98 Z1937 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z340,Z1189,(R u123 Z2204 123),Z3632⟩,⟨Z551,Z1381,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4098,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u39 Z2019 39),Z3359⟩,⟨(R Z405 u80 80),Z1222,Z2250,Z3706⟩,⟨(R Z613 u80 80),Z1426,Z2655,Z3903⟩,⟨Z793,(R u98 (R u65 Z1695 65) 98),(R u123 Z2942 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2064,Z3491⟩,⟨(R u65 Z450 65),(R u93 Z1267 93),Z2270,Z3769⟩,⟨(R u109 (R u93 Z654 93) 109),(R u93 Z1481 93),(R u61 Z2705 61),Z3926⟩,⟨(R u82 Z901 82),Z1782,(R u126 Z3010 126),Z4019⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3561⟩,⟨Z522,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z714,(R u93 Z1532 93),(R u126 Z2787 126),Z3948⟩,⟨Z941,(R u98 Z1840 98),(R (R Z3093 u59 59) u64 64),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,(R u109 Z1886 109),(R u123 Z3101 123)⟩,⟨(R u39 Z309 39),Z1161,(R u98 Z2152 98),Z3578⟩,⟨Z531,(R u82 Z1331 82),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z3842⟩,⟨(R (R Z723 u80 80) u110 110),Z1538,Z2802,Z3956⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3321⟩,⟨Z377,Z1200,Z2224,Z3641⟩,⟨Z562,Z1398,(R (R Z2615 u55 55) u59 59),Z3870⟩,⟨Z782,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u61 Z2917 61),Z3976⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,(R u93 Z1057 93),Z2031,Z3437⟩,⟨(R u1 Z421 1),Z1227,Z2256,Z3724⟩,⟨Z618,Z1433,Z2671,Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u123 Z2954 123),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4145,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2094,Z3500⟩,⟨(R Z483 u2 2),Z1285,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3791⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R u93 Z1497 93) u95 95) u125 125),Z2736,Z3934⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),(R u127 (R u123 Z3051 123) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,Z965,Z1905,(R Z3123 u128 128)⟩,⟨(R u39 Z318 39),(R (R Z1180 u95 95) u119 119),Z2170,Z3614⟩,⟨Z543,Z1349,Z2537,Z3849⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1542 126),(R (R Z2883 u55 55) u64 64),Z3961⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),Z2011,Z3328⟩,⟨Z391,Z1212,Z2230,Z3670⟩,⟨Z590,Z1404,(R u123 Z2622 123),Z3881⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z3981⟩⟩,⟨⟨⟨Z176,Z4121,Z176,Z176⟩,Z1065,Z2054,Z3460⟩,⟨(R u65 Z437 65),Z1232,Z2261,Z3758⟩,⟨Z645,Z1440,Z2690,Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),Z2969,Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),(R u109 Z2103 109),Z3536⟩,⟨Z497,(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3799⟩,⟨Z676,Z1512,(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨Z917,(R u34 Z1814 34),(R u127 (R u123 Z3061 123) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R u34 Z1922 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z331,Z1185,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z547,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1617,Z2901,Z3966⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),(R u39 Z2016 39),Z3339⟩,⟨Z402,Z1216,Z2240,Z3686⟩,⟨Z606,Z1421,Z2647,Z3899⟩,⟨Z790,(R u98 (R u65 Z1689 65) 98),(R Z2936 u59 59),Z3987⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,(R u18 Z1081 18),(R Z2058 u103 103),Z3467⟩,⟨(R u65 Z446 65),Z1239,Z2267,Z3763⟩,⟨(R u93 Z650 93),Z1445,Z2697,Z3922⟩,⟨(R u18 Z890 18),(R u39 Z1764 39),(R u126 Z2998 126),Z4013⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3543⟩,⟨Z512,Z1311,Z2435,Z3823⟩,⟨Z702,(R u93 Z1528 93),(R u126 Z2781 126),Z3944⟩,⟨Z935,(R u98 Z1837 98),Z3071,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z343,Z1190,(R u123 Z2210 123),Z3633⟩,⟨Z555,(R u123 Z1383 123),(R u98 (R u82 Z2583 82) 98),Z3865⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u39 Z2020 39),Z3395⟩,⟨Z406,Z1223,Z2252,Z3716⟩,⟨(R Z614 u80 80),Z1427,Z2656,Z3904⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2946,Z3995⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z2067,Z3493⟩,⟨(R u65 Z452 65),(R u93 Z1268 93),Z2272,Z3773⟩,⟨(R u93 Z656 93),(R u93 Z1490 93),(R u61 Z2708 61),Z3927⟩,⟨(R u82 Z902 82),(R Z1794 u103 103),Z3015,Z4020⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4162,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3566⟩,⟨Z524,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨(R Z718 u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 Z2788 126),Z3950⟩,⟨Z948,Z1850,(R (R Z3094 u59 59) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u109 Z1887 109),(R u123 Z3106 123)⟩,⟨(R u39 Z310 39),(R Z1176 u95 95),(R u98 Z2157 98),Z3579⟩,⟨Z539,(R u82 Z1332 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3843⟩,⟨Z724,(R u126 Z1539 126),Z2859,Z3957⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3324⟩,⟨Z378,Z1202,Z2226,Z3642⟩,⟨Z564,Z1399,(R (R Z2616 u55 55) u59 59),Z3871⟩,⟨Z783,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u61 Z2918 61),Z3977⟩⟩,⟨⟨⟨Z173,Z4118,Z173,Z173⟩,(R u93 Z1058 93),Z2051,Z3439⟩,⟨(R u1 Z423 1),Z1228,Z2257,Z3726⟩,⟨Z619,Z1437,Z2673,Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R Z2963 u125 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4146,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R u109 Z2096 109),Z3505⟩,⟨Z486,Z1288,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3792⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R u93 Z1498 93) u125 125),Z2745,Z3935⟩,⟨(R u82 Z910 82),(R u34 Z1803 34),(R u127 (R u123 Z3055 123) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4068,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R u34 Z1910 34),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u39 Z320 39),(R (R Z1181 u95 95) u119 119),Z2179,Z3615⟩,⟨Z544,Z1355,Z2538,Z3854⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1545 126),(R (R Z2884 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u39 Z2013 39),Z3333⟩,⟨Z395,Z1213,Z2231,Z3680⟩,⟨Z593,Z1407,Z2624,Z3895⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3982⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u93 Z1069 93),Z2055,Z3463⟩,⟨(R u65 Z440 65),Z1233,Z2262,Z3760⟩,⟨Z646,Z1442,Z2691,Z3918⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2990 u62 62),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4153,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R u109 Z2109 109),Z3539⟩,⟨Z498,(R u18 Z1299 18),Z2342,Z3800⟩,⟨Z679,Z1514,(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨Z922,(R u34 Z1815 34),(R u127 (R u123 Z3062 123) 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),(R u34 Z1924 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z332,Z1186,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2904,Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u39 Z2017 39),Z3351⟩,⟨(R Z403 u80 80),Z1217,Z2242,Z3688⟩,⟨Z607,Z1423,Z2652,Z3900⟩,⟨Z791,(R u98 (R u65 Z1692 65) 98),(R u123 Z2940 123),Z3988⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4136,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),(R Z2059 u103 103),Z3488⟩,⟨(R u65 Z447 65),(R Z1260 u29 29),Z2268,Z3764⟩,⟨(R u93 Z652 93),(R u93 Z1478 93),Z2699,Z3923⟩,⟨(R u18 Z891 18),Z1770,(R u126 Z3003 126),Z4014⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,Z1129,(R u34 Z2125 34),Z3559⟩,⟨Z518,(R u82 Z1316 82),Z2448,Z3826⟩,⟨Z703,(R u93 Z1529 93),Z2782,Z3946⟩,⟨Z936,(R u98 Z1838 98),Z3091,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z984 18),(R u98 Z1944 98),Z3317⟩,⟨(R Z348 u103 103),Z1191,(R u123 Z2212 123),Z3635⟩,⟨Z556,(R Z1388 u95 95),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z779,Z1643,(R (R Z2910 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1048 u29 29),(R u39 Z2021 39),Z3397⟩,⟨(R u1 Z414 1),Z1224,Z2253,Z3719⟩,⟨Z615,Z1428,Z2664,Z3905⟩,⟨Z795,(R u98 Z1730 98),Z2948,Z3996⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4141,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1093 18),Z2080,Z3495⟩,⟨Z455,(R u93 Z1273 93),Z2273,Z3784⟩,⟨(R u109 Z657 109),(R (R u93 Z1494 93) u95 95),(R u61 Z2709 61),Z3929⟩,⟨(R u82 Z903 82),(R Z1795 u103 103),(R u127 (R u123 Z3045 123) 127),Z4021⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4163,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3572⟩,⟨Z525,(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨(R (R Z719 u80 80) u110 110),(R u93 Z1534 93),(R u126 Z2793 126),Z3952⟩,⟨Z949,Z1852,(R (R Z3096 u59 59) u64 64),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
