import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1346228 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 99739700883462732043010058) (lf 131407546245347)) (node (node (lf 918828892453707914) (lf 15435874334) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688745) (lf 133605092909203) (lf 134156727894226)) (node (node (lf 118209782145171) (lf 15369502784) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 136903761928345) (lf 3326211)) (node (node (lf 10551681742394114621454) (lf 133056611369066) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 106115557105825) (lf 123709958095008) (lf 3473751))) (node (node (node (lf 79187223900077411688054791) (lf 133050571571216) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637815465) (lf 6241755211) (lf 68726792478765)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14832836821) (lf 139104664576213)) (node (node (lf 84628054252200188107194376) (lf 16241942642) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288703129) (lf 122610245001371) (lf 3277083)) (node (lf 53330676293661) (lf 1646787) (lf 1876195) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 122609439695047) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 119858445107246) (lf 10134659219) (lf 10134659219)) (lf 8929043885775664726162) (lf 122609976631495) (lf 136905641238713)) (node (node (lf 10537361555) (lf 128657222615126) (lf 10537361555) (lf 10537361555)) (lf 11946770586) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 1008911880453062800) (lf 118211393167559) (lf 1071984270166999206) (lf 3285391))) (node (node (node (lf 11476787339) (lf 133051376877596) (lf 11476787339) (lf 11476787339)) (lf 3288719399) (lf 7584096329) (lf 1657386792527921200)) (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (lf 9002857885867424759956) (lf 66526963769369) (lf 139104664527037)) (node (node (lf 121506840682651) (lf 131956428636256) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472885) (lf 9298154428528259072156) (lf 3178821)) (node (lf 1482925) (lf 860233) (lf 136904835915977) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 129207314784459) (lf 130307900334251)) (node (node (lf 43432789811215) (lf 16643981342) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 8929206032956583854226) (lf 133605831098546)) (node (node (lf 963870386017198226) (lf 133053792796736) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524816023593) (lf 9150593986187708924056) (lf 3547567)) (node (node (lf 35736342749213) (lf 136355548954736) (lf 35736342749213) (lf 35736342749213)) (lf 106115490054304) (lf 63229100089443) (lf 3391835))) (node (node (node (lf 13355786375) (lf 10200793112) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 630797) (lf 132507057873101)) (node (node (lf 82208726765350394861289480) (lf 16107044899) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8855301943827363070096) (lf 14832803989) (lf 139104933028021)) (node (node (lf 119307817394325) (lf 119860592590926) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184537) (lf 999920078253801626) (lf 3408159)) (node (lf 88521223381137) (lf 1745097) (lf 1892455) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 10469228572) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 1071970524325265550) (lf 16175194319)) (node (node (lf 10403111059) (lf 126455514972206) (lf 10403111059) (lf 10403111059)) (lf 7852171285) (lf 999917878962176150) (lf 136905574121656)) (node (node (lf 14698111115) (lf 138552827412566) (lf 14698111115) (lf 14698111115)) (lf 68723570745373) (lf 123709890977949) (lf 3277107)) (node (lf 811043) (lf 127008023109831) (lf 1908841) (lf 3457393))) (node (node (node (lf 13624500363) (lf 1335326) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 50033618231379) (lf 132507124990128)) (node (node (lf 17044108140563) (lf 128655075131446) (lf 17044108140563) (lf 17044108140563)) (lf 3691405351) (lf 119311441764505) (lf 139104597409980)) (node (node (lf 6936696433977169445004) (lf 15436914790) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808193998979228) (lf 14967070935) (lf 3342661)) (node (lf 1368103) (lf 13490512009) (lf 132506789159081) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 113259361976336) (lf 1597579) (lf 1597579)) (lf 7046897705) (lf 120410416439435) (lf 1071986469458690218)) (node (node (lf 113809185431691) (lf 12214255651) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783081) (lf 5704933397) (lf 66528306159669)) (node (node (lf 48929945346069) (lf 14631329882) (lf 48929945346069) (lf 48929945346069)) (lf 101717107974297) (lf 1558296054712647754) (lf 3326221)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 614467) (lf 133606435250403) (lf 3539291))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 15772000427) (lf 15906611405) (lf 130307900154029)) (node (node (lf 720655664502898824) (lf 16644333688) (lf 720655664502898824) (lf 720655664502898824)) (lf 100617462112403) (lf 1540279456911474758) (lf 9298262528114529304756)) (node (node (lf 7969822190145161560200) (lf 128656685744206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685041835) (lf 68725987057755) (lf 3195173)) (node (lf 123708011454621) (lf 1026937276964864194) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 5033385995) (lf 105563585773596) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 7583948877) (lf 16040943791)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1777753) (lf 2072701)) (node (node (lf 15944730714125) (lf 128657491050586) (lf 15944730714125) (lf 15944730714125)) (lf 12953559197) (lf 139103322218709) (lf 3522869)) (node (lf 1859747) (lf 7896134315035445444742) (lf 66527500755017) (lf 3391859))) (node (node (node (lf 42333143965709) (lf 548894) (lf 42333143965709) (lf 42333143965709)) (lf 131403384971431) (lf 50033618214931) (lf 64329148555347)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 136903762043081) (lf 1958111)) (node (node (lf 8117414155484147122316) (lf 16644874360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 450607) (lf 1843297) (lf 3162443)) (node (lf 96218610196615) (lf 1663051) (lf 8855486620552901755048) (lf 3375485)))) (node (node (node (node (lf 1105927) (lf 15369109520) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 8634004080183119200394) (lf 1941613)) (node (node (lf 113811198697611) (lf 1597603) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607919) (lf 14564368595) (lf 112434528969722038816768052)) (node (node (lf 84626873552489231146975240) (lf 15705071722) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184567) (lf 122610379350171) (lf 3211543)) (node (lf 35736342732825) (lf 1728707) (lf 827491) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 129204361715851) (lf 1695823) (lf 139104127393965)) (node (node (lf 792721505079361672) (lf 11677491246) (lf 792721505079361672) (lf 792721505079361672)) (lf 12282388627) (lf 119311441748167) (lf 1693419988130267192)) (node (node (lf 50029725442067) (lf 138552290541646) (lf 50029725442067) (lf 50029725442067)) (lf 103366039781530) (lf 53332555767837) (lf 3211559)) (node (lf 123708011454609) (lf 56630687948871) (lf 128108608413863) (lf 3441003))) (node (node (node (lf 10403029131) (lf 123155772080156) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 6510206993) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 13087719478) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 66526426882073) (lf 1711436585663037500)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12684992669) (lf 139103322218653) (lf 3440961)) (node (lf 1482915) (lf 598087) (lf 62129453998121) (lf 3539315))) (node (node (node (lf 95118293082253) (lf 14630469662) (lf 95118293082253) (lf 95118293082253)) (lf 1071953480082866318) (lf 133605361361107) (lf 1666395090623021106)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 136903762026649) (lf 3195139)) (node (node (lf 2214846479) (lf 133056342933606) (lf 2214846479) (lf 2214846479)) (lf 4362543153) (lf 123710025179297) (lf 3457359)) (node (lf 127004935774343) (lf 58829040082955) (lf 1630362445917470794) (lf 3473789))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85771570872336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 131407546245323)) (node (node (lf 1171471) (lf 15704342558) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 133605361344659) (lf 134156727894194)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136281) (lf 9150593986187843240136) (lf 3350935)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 106115288670369) (lf 123709958062240) (lf 3490135))) (node (node (node (lf 9597689991) (lf 136349106503696) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 7315497035) (lf 68727060930637)) (node (node (lf 1140973581) (lf 1876131) (lf 1140973581) (lf 1140973581)) (lf 132504104607913) (lf 16443449557) (lf 139104664576181)) (node (node (lf 88520954929301) (lf 16644595832) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184565) (lf 120410684874907) (lf 3490077)) (node (lf 35736342700049) (lf 1679555) (lf 1908965) (lf 3539297))) (node (node (node (lf 756688309946753158) (lf 133051108442136) (lf 756688309946753158) (lf 756688309946753158)) (lf 3020251149) (lf 122609439662223) (lf 9298240007367613317292)) (node (node (lf 10403094675) (lf 123156980039726) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 122609976631447) (lf 136905641107641)) (node (node (lf 10537361547) (lf 131955757547606) (lf 10537361547) (lf 10537361547)) (lf 1548349) (lf 123709890978005) (lf 3326251)) (node (lf 319523) (lf 113812943986823) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 13624270987) (lf 136349911810076) (lf 13624270987) (lf 13624270987)) (lf 3288719375) (lf 7583899665) (lf 132507057856689)) (node (node (lf 954862087250813074) (lf 12214640694) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 66526426767385) (lf 139104664395965)) (node (node (lf 121506572230805) (lf 133055940280416) (lf 121506572230805) (lf 121506572230805)) (lf 106115557073053) (lf 15101321435) (lf 3195205)) (node (lf 1876141) (lf 7047028745) (lf 136904835915945) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 120410282221707) (lf 130307900137643)) (node (node (lf 81605370723237347941498886) (lf 16912449566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751783085) (lf 5973385299) (lf 2007157)) (node (node (lf 963870386017198214) (lf 136352327729216) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023577) (lf 1794139) (lf 3383707)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 106115489988768) (lf 106993846205060452603936802) (lf 3440987))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (lf 10994466657705893576714) (lf 14832738507) (lf 132507057873069)) (node (node (lf 88520417992845) (lf 16107462768) (lf 88520417992845) (lf 88520417992845)) (lf 1466419) (lf 16443416725) (lf 139104664330421)) (node (node (lf 7969822190145161576596) (lf 123159127523406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7084382990303170461848) (lf 990912328639266970) (lf 3440927)) (node (lf 106113677893785) (lf 1745101) (lf 57731273482311) (lf 3408231))) (node (node (node (lf 1138699) (lf 10940022812) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 1071978770998050958) (lf 16175194287)) (node (node (lf 12013723795) (lf 128654538260526) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 972895731106496662) (lf 136905573990584)) (node (node (lf 981870491076804746) (lf 123159932829786) (lf 981870491076804746) (lf 981870491076804746)) (lf 11658630518499183001628) (lf 139103053766869) (lf 3309875)) (node (lf 1368227) (lf 118211393151111) (lf 66528037642343) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 11677319198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403519221931) (lf 63227757764691) (lf 132507124957360)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 123709622509769) (lf 139104597278908)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 532535) (lf 14967070927) (lf 3162439)) (node (lf 30239321546759) (lf 15638143177) (lf 136904835670185) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 117657408552976) (lf 1335443) (lf 1335443)) (lf 89464347826477860678582280) (lf 129206509461643) (lf 1071986469458493610)) (node (node (lf 96216999387271) (lf 12215148598) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 6241853525) (lf 68727329415221)) (node (node (lf 31338296188951) (lf 15033983072) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297269) (lf 1558296054712647706) (lf 3211535)) (node (lf 53328528793617) (lf 811075) (lf 8634112179769926238370) (lf 3244381))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 14832738445) (lf 139104396091597)) (node (node (lf 792713258540826760) (lf 16912769148) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945179827) (lf 1540279456911474710) (lf 9298276040562678857908)) (node (node (lf 1269787) (lf 131955220676686) (lf 1269787) (lf 1269787)) (lf 12685041819) (lf 53332555816989) (lf 3227941)) (node (lf 106113677861009) (lf 1630279) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 5033517067) (lf 13087506460) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 7583948873) (lf 16040911055)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 66526963769431) (lf 68727329235005)) (node (node (lf 51131384569883) (lf 131956025983066) (lf 51131384569883) (lf 51131384569883)) (lf 16980123837) (lf 123709890928797) (lf 3244349)) (node (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 66527500754985) (lf 3424627))) (node (node (node (lf 9887797121270329483274) (lf 1597470) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 131403384938639) (lf 63227757748243) (lf 1666395641519816786)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 136903762043033) (lf 1949918)) (node (node (lf 8117414157133615890572) (lf 16913309820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 450591) (lf 1585320401323098144) (lf 3342667)) (node (lf 127005338443943) (lf 50033081294923) (lf 9150634525732254580904) (lf 3391869)))) (node (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 8634058123378647646346) (lf 68727060930667)) (node (node (lf 113811198697607) (lf 13825761358) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849681) (lf 14832804051) (lf 139104933028083)) (node (node (lf 84628054144109948558278664) (lf 16107044931) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107875993) (lf 121510733439131) (lf 3490073)) (node (lf 53328528777241) (lf 1859779) (lf 860261) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 15369175064) (lf 40133852274697) (lf 40133852274697)) (lf 15771984011) (lf 5302214727) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (lf 16308953267) (lf 119311441748119) (lf 1693419988130136120)) (node (node (lf 50029859659787) (lf 123159664394326) (lf 50029859659787) (lf 50029859659787)) (lf 12617924778) (lf 68725987057693) (lf 3309863)) (node (lf 864779649611399312) (lf 47834057990151) (lf 131407143526567) (lf 3457387))) (node (node (node (lf 11476770955) (lf 15369207836) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 7583948817) (lf 1974385)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 12685058197) (lf 53332287332377) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280076) (lf 15369764960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16980091053) (lf 139103053717661) (lf 3473729)) (node (lf 1417385) (lf 7047028807) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 774704907479523466) (lf 15033171998) (lf 774704907479523466) (lf 774704907479523466)) (lf 1071953480082833550) (lf 133604958691475) (lf 134706483716307)) (node (node (lf 118207768879251) (lf 119859653066816) (lf 118207768879251) (lf 118207768879251)) (lf 100617260679318) (lf 136904298930377) (lf 3227907)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (lf 11806208974138999439392) (lf 123709890961569) (lf 3359063)) (node (lf 100617059360903) (lf 58829979639883) (lf 1630362445917470762) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 9663922192) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 17043571204107) (lf 16107044894) (lf 17043571204107) (lf 17043571204107)) (lf 62125695672337) (lf 8043744303020015894674) (lf 134156727763122)) (node (node (lf 819738705199775878) (lf 128655746220096) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023605) (lf 8265118743802991411352) (lf 3449251)) (node (node (lf 18144022470681) (lf 138554169589866) (lf 18144022470681) (lf 18144022470681)) (lf 869298094524989600) (lf 123709823844512) (lf 3539287))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 15637749897) (lf 5167996941) (lf 68727060930605)) (node (node (lf 1140957193) (lf 15436374118) (lf 1140957193) (lf 1140957193)) (lf 132504104607889) (lf 14564368533) (lf 134706483601589)) (node (node (lf 119307280507029) (lf 16913031292) (lf 119307280507029) (lf 119307280507029)) (lf 106115288604825) (lf 999920078253867210) (lf 3522845)) (node (lf 53328528744465) (lf 1745091) (lf 1941733) (lf 3162467))) (node (node (node (lf 900803498022609030) (lf 136349643374616) (lf 900803498022609030) (lf 900803498022609030)) (lf 4094042157) (lf 1071978770998051014) (lf 16175194347)) (node (node (lf 12013707411) (lf 11677769774) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 122609976533143) (lf 136904835801273)) (node (node (lf 14698127515) (lf 133055269191766) (lf 14698127515) (lf 14698127515)) (lf 68723839311901) (lf 123709890977997) (lf 3522861)) (node (lf 352291) (lf 127008023060679) (lf 1071984270166769830) (lf 3408241))) (node (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (lf 3154468903) (lf 7584096273) (lf 132507124990184)) (node (node (lf 954862087519248530) (lf 15369420854) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655859) (lf 123709622509781) (lf 139104127525053)) (node (node (lf 121506572230797) (lf 136354475212896) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472877) (lf 15101321431) (lf 3227973)) (node (lf 1876149) (lf 14564270279) (lf 136905372803273) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 129206375243915) (lf 131407411962027)) (node (node (lf 81605370723245044522893318) (lf 11677319203) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 97318524526737) (lf 6241820755) (lf 68727597867123)) (node (node (lf 963870385950048390) (lf 138551351017536) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279021593) (lf 51133398278219) (lf 3408135)) (node (node (lf 18144022437905) (lf 136355683172466) (lf 18144022437905) (lf 18144022437905)) (lf 106115221553312) (lf 106994141352965631956762658) (lf 3473755))) (node (node (node (lf 11208351879) (lf 95667712540696) (lf 11208351879) (lf 11208351879)) (lf 11745468587) (lf 15906480331) (lf 139104127639757)) (node (node (lf 97316511015053) (lf 16241279011) (lf 97316511015053) (lf 97316511015053)) (lf 11289650596080848748562) (lf 1761367) (lf 9298276040563618513076)) (node (node (lf 7969822186296669536392) (lf 15369617486) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150418326558640242840) (lf 999919527894007962) (lf 3522847)) (node (lf 106113677893777) (lf 1876173) (lf 1612345848116297798) (lf 3424615))) (node (node (node (lf 1812045835) (lf 95667980976156) (lf 1812045835) (lf 1812045835)) (lf 11611234445) (lf 1071978770998018190) (lf 16040943847)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 999917878962077846) (lf 136904768684216)) (node (node (lf 1286173) (lf 15369715802) (lf 1286173) (lf 1286173)) (lf 12953559221) (lf 139103053766861) (lf 3326259)) (node (lf 1400995) (lf 127007486173319) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 15944059559947) (lf 12214255646) (lf 15944059559947) (lf 15944059559947)) (lf 131403519221927) (lf 63227623530515) (lf 132506990739632)) (node (node (lf 30238247673863) (lf 133053121708086) (lf 30238247673863) (lf 30238247673863)) (lf 101717107957911) (lf 136904298930391) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 16108003440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 532527) (lf 14967038159) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 9150666052579048063176) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 119856431841296) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 129207314768011) (lf 1062978719843958954)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 7852499029) (lf 68727597867093)) (node (node (lf 48929945329673) (lf 1876163) (lf 48929945329673) (lf 48929945329673)) (lf 106115288719529) (lf 1558296054712582170) (lf 3244303)) (node (lf 53330676293663) (lf 1630403) (lf 8929260084949279064226) (lf 3318163))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 11745452171) (lf 15906480269) (lf 139104396091565)) (node (node (lf 792721505079378060) (lf 100067235512366) (lf 792721505079378060) (lf 792721505079378060)) (lf 12148170899) (lf 1540279456911376406) (lf 2039929)) (node (node (lf 17044376608779) (lf 133054732320846) (lf 17044376608779) (lf 17044376608779)) (lf 12684976283) (lf 68725718605901) (lf 3309861)) (node (lf 123705863905425) (lf 47834058006599) (lf 128108608643239) (lf 3359083))) (node (node (node (lf 80396297311661228071944203) (lf 113260167282716) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15906250925) (lf 5302198289) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 53332287348761) (lf 68726792364093)) (node (node (lf 51131384602653) (lf 133055537627226) (lf 51131384602653) (lf 51131384602653)) (lf 12685058205) (lf 139103322218701) (lf 3350935)) (node (lf 1384611) (lf 8486466154191170060422) (lf 66528037642313) (lf 3473779))) (node (node (node (lf 9887797121271134814221) (lf 13825064990) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 792729753094504590) (lf 63228026183699) (lf 1666395641519816754)) (node (node (lf 47830836371463) (lf 13087801408) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135846) (lf 136904298930389) (lf 3162371)) (node (node (lf 2214846491) (lf 128658296356966) (lf 2214846491) (lf 2214846491)) (lf 385055) (lf 123710025212121) (lf 3408207)) (node (lf 100616656707719) (lf 58829174317131) (lf 9150666052578913616040) (lf 3416479)))) (node (node (node (node (lf 4764917767) (lf 128652524994576) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 1679437) (lf 62129722712109)) (node (node (lf 783705509597364358) (lf 14362632278) (lf 783705509597364358) (lf 783705509597364358)) (lf 106114751766673) (lf 16443416787) (lf 136905641320661)) (node (node (lf 84628054252200188107210772) (lf 16107724912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297257) (lf 121510733373595) (lf 3522841)) (node (lf 35736342732817) (lf 630857) (lf 893029) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 8633859947400709554314) (lf 43435743043599) (lf 9298240007368016167084)) (node (node (lf 3422724115) (lf 113261375242286) (lf 3422724115) (lf 3422724115)) (lf 133602945163411) (lf 122610110881943) (lf 1693419987324829752)) (node (node (lf 10404098780955983101962) (lf 15369683030) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 12617924762) (lf 68725718556701) (lf 3424553)) (node (lf 1008894837687255184) (lf 98530627489893313900199942) (lf 127008828350631) (lf 3506539))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 7584096333) (lf 62129722695729)) (node (node (lf 46731190542357) (lf 117659958689846) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 66526426865689) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16980091037) (lf 139103053652125) (lf 3522881)) (node (lf 1482921) (lf 4899528713) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 918820095555379338) (lf 827422) (lf 918820095555379338) (lf 918820095555379338)) (lf 1071952929991475342) (lf 133605361377491) (lf 134706483585203)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (lf 1515577) (lf 123709622395033) (lf 3260675)) (node (node (lf 2080595983) (lf 138553901154406) (lf 2080595983) (lf 2080595983)) (lf 106115557171377) (lf 123709958095064) (lf 3408215)) (node (lf 127005875364007) (lf 50033081278475) (lf 1630362445917274154) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 129206509478091) (lf 130307900334283)) (node (node (lf 17043571204103) (lf 16241279006) (lf 17043571204103) (lf 17043571204103)) (lf 62125695639569) (lf 8929188018558074372242) (lf 1099011914909499570)) (node (node (lf 963853893275631750) (lf 131954281152576) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279119897) (lf 9150562459341049888920) (lf 3482023)) (node (node (lf 18144022470673) (lf 133057014022256) (lf 18144022470673) (lf 18144022470673)) (lf 106115490054320) (lf 1859683) (lf 3359067))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 761933) (lf 139104396091627)) (node (node (lf 3288473609) (lf 15704809578) (lf 3288473609) (lf 3288473609)) (lf 8855234388183685070992) (lf 16443482325) (lf 139104933028053)) (node (node (lf 119307817394327) (lf 117661569302606) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184553) (lf 999920078253867162) (lf 3359007)) (node (lf 53330676293657) (lf 1679561) (lf 2007269) (lf 3342691))) (node (node (node (lf 900812294115631238) (lf 138548666662936) (lf 900812294115631238) (lf 900812294115631238)) (lf 90673421238059478307651596) (lf 999912930287337614) (lf 16175194343)) (node (node (lf 14161191059) (lf 15369355310) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 999917878962176198) (lf 136905574121688)) (node (node (lf 14698111123) (lf 136353804124246) (lf 14698111123) (lf 14698111123)) (lf 68723570810909) (lf 139103322218715) (lf 3162419)) (node (lf 417827) (lf 127007083520135) (lf 1071983720075411622) (lf 3441009))) (node (node (node (lf 13624369291) (lf 286750) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 1728595) (lf 1085498367919587504)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 3825655831) (lf 136903762043093) (lf 139104597410012)) (node (node (lf 121508719730837) (lf 138553498501216) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472861) (lf 15101321423) (lf 3293509)) (node (lf 1026919682631073954) (lf 15638012103) (lf 136905372803241) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 96216999387275) (lf 11678277678) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 7852433491) (lf 66528306159701)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 50033349713947) (lf 3490059)) (node (node (lf 35736342749209) (lf 138554706460786) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 106994141370980030466244642) (lf 3490139))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (lf 11611234443) (lf 13758980237) (lf 139104127639725)) (node (node (lf 6493974569610265067656) (lf 16241680498) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 48934106587207) (lf 9150688575524852891828)) (node (node (lf 7969822190145161576584) (lf 126457662455886) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405299277976) (lf 1810525) (lf 3178789)) (node (lf 123705863938193) (lf 1876181) (lf 1612345848116297766) (lf 3457383))) (node (node (node (lf 5033271307) (lf 100066027552796) (lf 5033271307) (lf 5033271307)) (lf 15906218155) (lf 8781650092016033906830) (lf 16040943823)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 999917328870719638) (lf 1121530463204868280)) (node (node (lf 33537319477275) (lf 126458467762266) (lf 33537319477275) (lf 33537319477275)) (lf 12953559213) (lf 139103053766813) (lf 3391797)) (node (lf 1466531) (lf 127008023044231) (lf 62129454243881) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 12885426206) (lf 24740957921293) (lf 24740957921293)) (lf 96218744414351) (lf 63228026216531) (lf 1990771)) (node (node (lf 47830433718279) (lf 136351656640566) (lf 47830433718279) (lf 47830433718279)) (lf 101717107859607) (lf 123709622509721) (lf 1139544861982818492)) (node (node (lf 8117414157133615939724) (lf 16242221170) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 532511) (lf 1008928926708973774) (lf 3342663)) (node (lf 100617059377319) (lf 1044953874296258696) (lf 9150666052579048063144) (lf 3219847)))) (node (node (node (node (lf 873787397950750854) (lf 123154966773776) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416524455) (lf 8043708269824413548682) (lf 1071985919098699946)) (node (node (lf 113811198713999) (lf 12886237248) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783057) (lf 7852433429) (lf 68727597867061)) (node (node (lf 48932092846101) (lf 15436636262) (lf 48932092846101) (lf 48932092846101)) (lf 106115288719513) (lf 1558295504352788506) (lf 3490065)) (node (lf 18143888220177) (lf 1663171) (lf 8929278099347788546210) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 15772016811) (lf 1062970472097464460) (lf 132507057627309)) (node (node (lf 792721505079378056) (lf 105564793733166) (lf 792721505079378056) (lf 792721505079378056)) (lf 16308936883) (lf 1540278906820018198) (lf 1693419988130267224)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 12013887643) (lf 68725718605853) (lf 3326245)) (node (lf 123708011454617) (lf 56630687899719) (lf 131407277777063) (lf 3391851))) (node (node (node (lf 9597722763) (lf 119857237147676) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 7584096335) (lf 16040714415)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 66526426882121) (lf 1711436585663037532)) (node (node (lf 51131384569877) (lf 136354072559706) (lf 51131384569877) (lf 51131384569877)) (lf 16980091061) (lf 123709890863261) (lf 3375425)) (node (lf 1417379) (lf 8486466157489704943750) (lf 66528037642281) (lf 3506547))) (node (node (node (lf 86321394720907) (lf 14362001438) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082866342) (lf 133605092925651) (lf 1666395641519685682)) (node (node (lf 84022336846697872777953286) (lf 113262583201856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352135830) (lf 123709622493337) (lf 3187075)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 1581121) (lf 123710025212065) (lf 3440975)) (node (lf 127005875314855) (lf 58829979623499) (lf 1925227) (lf 3441021)))) (node (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 630859) (lf 68726792478797)) (node (node (lf 927820697673220230) (lf 14631067738) (lf 927820697673220230) (lf 927820697673220230)) (lf 132504104607917) (lf 14295916693) (lf 136905641320629)) (node (node (lf 84628054252200188107210760) (lf 16241279043) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 122610245066907) (lf 3244315)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 958565) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 128653061865496) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 1504245711217672206) (lf 8855504637150434525356)) (node (node (lf 1812127763) (lf 117659421818926) (lf 1812127763) (lf 1812127763)) (lf 16308920467) (lf 119311441649815) (lf 136905641238745)) (node (node (lf 10404368998033136959498) (lf 126458199326806) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 12617859226) (lf 68725718491165) (lf 3162411)) (node (lf 1008911880453062808) (lf 98531217785703672605851654) (lf 1071984270166999238) (lf 3539307))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 3288719403) (lf 7583932433) (lf 7584161841)) (node (node (lf 117108257235091) (lf 119858981978166) (lf 117108257235091) (lf 117108257235091)) (lf 16443154581) (lf 53332287234073) (lf 139104664527069)) (node (node (lf 88521223397517) (lf 128657893703776) (lf 88521223397517) (lf 88521223397517)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3547567)) (node (lf 1876137) (lf 729161) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 918828891648401546) (lf 1875998) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 120410953375891) (lf 133605898215603)) (node (node (lf 118209782161559) (lf 12885729344) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 136904298930329) (lf 3293443)) (node (node (lf 2080563215) (lf 131957099724906) (lf 2080563215) (lf 2080563215)) (lf 106115557171361) (lf 1013431976714764448) (lf 3424599)) (node (lf 127005338427527) (lf 58829979607051) (lf 1630361895557480490) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9a3d4c7ff0f51 0x18422547278ffe 0x25742e589649327 0x25842708840932b) (w 0x18404e49979312 0x1d76384875c9333 0x266e3d687e50e55 0x1f1a4cec7e50fc5)) (q (w 0x11324cfc7e30fca 0x16442df49a18056 0xdb41b588b49347 0x269e3f2879a934b) (w 0x172c35b49a98fc6 0x1c143f186ba9357 0x26be3d487de935b 0x26c62e589ab0b5a))) (q (q (w 0x1cd24d9c4651009 0xe7c0e987670f2a 0x26de38387ae936b 0x11124dcc40f0a49) (w 0x86c2fa49bb8792 0x26fe3ff87c2937b 0x1cb24e0c05f0895 0x25422647098e12)) (q (w 0x1c5e3d08716812b 0x208a396c23704f9 0x270e4c4896508ca 0x271607e81fb05f1) (w 0xcfa4e3c02d0899 0xaec19d49c98266 0x27361d9844c9397 0x27324e7c23710d5)))) (q (q (q (w 0xdcc43749d18106 0xafc00b48d591aa 0x1fb43a349d3839e 0xf9c2dc85f28e8f) (w 0x275e16c86b293ab 0xa0614085d70cc1 0x276635e899f0cc1 0x184a4edc61b0b96)) (q (w 0x1ba24eec27900c6 0x16024efc24b049e 0x7f42e049e18ac6 0x279619081e693c7) (w 0x279e3f987f50f31 0x1e7a4f4c70b0fe1 0x1f2c3bc49eb8f42 0xca427f86ce8ef3))) (q (q (w 0x27b62d185a712e2 0x5a4f7c2a30719 0x1e1a4f8c1410286 0x27d63cb89f38ffe) (w 0x227e488889f002d 0x5a488c9f30fe1 0x5a4fbc8b3124a 0x5a44bc8f5112e)) (q (w 0xec2450c8a11226 0xe2a489c5550aa2 0x27e61b286ed04aa 0x22da4f2c32513c9) (w 0x5a4fdc8f70cae 0xe6429248a39146 0x169c37349fd872e 0x1f943bf49ff8b4a))))) (q (q (q (q (w 0x12d4395c72b1403 0x28163ff877a9407 0x1aec25a8a078fbe 0x282e39584b69413) (w 0x283646c8893002d 0xe2a507ca010eed 0x284e1b28a118516 0x23ba2a6c54d0761)) (q (w 0x285647088dd09a6 0x79a50bc7f50fe5 0xa440f34a198436 0x224c45a8a1b869a) (w 0x22fa50ec25111ca 0x94449e889d1436 0x234c14581e69437 0x279250fc9731166))) (q (q (w 0x224e4728893069e 0x234a501ca030301 0x79a50fca1f0522 0xe7a44ec93d113a) (w 0x169c374493d8ec2 0x22cc0f34a218b4a 0xdcc43548b392e6 0x21b2512c8b51447)) (q (w 0x2894513c37506e2 0x74c38187369453 0x8d404c827c8e07 0x28ae02f827c8e6f) (w 0xcec06782eb002e 0x12d2516c22d067e 0xdac4364a2f8ef6 0x28ce2b286f29463)))) (q (q (q (w 0xd3c1c382490675 0x169c34f8a18946b 0x28660e586cb0d9a 0xcea51bc5a70d05) (w 0x228251cc33d00ca 0x9da51dc8c3046a 0xe642674a3d846e 0x8dc3094a3f872a)) (q (w 0x290e32b86f29483 0x1842522c299070d 0x159c3794a478b22 0x292e3fa87889493) (w 0x293e2898a4d8efa 0x12d42d889b70f01 0xb7411081e694a3 0x294e12886cb0d9a))) (q (q (w 0x294c0e581cf05e9 0xe3435a84ff13da 0x27b618b81b70712 0xb6c254816701c9) (w 0x1114031809c82cf 0xe541ea42db889a 0x59e060816694a7 0x29560fe86550b89)) (q (w 0x5a52bc1fd04f9 0x296632b88730e6e 0x234a52dc46f1211 0x21aa52ec84d068a) (w 0x22da52fc86f06da 0x297e52f836f06ea 0x29861ca839b0b8d 0xcfa531c5cb0b61)))))) (q (q (q (q (q (w 0x28ae37882351456 0x299644788bb002d 0x30c254816301c9 0x243c44d80168187) (w 0x221c2c4888282c7 0x226e16880e48953 0x243e42c81371295 0x299e2d085a70d01)) (q (w 0x29a604c823504f1 0x19aa535c1cb0409 0xa4413d4a6d8436 0xabc19d4a6f83de) (w 0x1b22539c34d14e3 0xbda53ac5a30b4e 0x29e607c8a778572 0x1f2253dc3eb0cd5))) (q (q (w 0x184c2cb47078e0e 0x23423e4c01100ce 0x252a53ec8bf09a6 0x29fe42c89670a6e) (w 0x2a0612582590c25 0x1ed2541c68d0d75 0x2a1e3ef8a858ffe 0xcb2544c3cd0899)) (q (w 0x1f4a545c1db03c2 0x26fc3da47d38fca 0x2a363ff87ce937f 0x19aa547c6190cd1) (w 0x26fc2fd4a918446 0x2a4e04b89b2937f 0x1f3a54aca8d0f85 0x1f7c35e49e993d2)))) (q (q (q (w 0x2a662328942952f 0x1f8c36d87050fed 0x2a6e2d286408e0b 0xcf254ec0330899) (w 0x1f8254fc2cd05aa 0x1fb437a4aa1942e 0x74c001872f1547 0x2a9e34786ba954b)) (q (w 0x2222554c4e10d75 0x1fd43e84aab8d1a 0x2abe54687de955b 0x1f3c33a4ab18cea) (w 0x1fd43d54ab38e16 0x2aac44547d18fa2 0x2ad61f885f89557 0x1bd637b86f50005))) (q (q (w 0xe1a37bc9ad0fed 0x26b611e834f0492 0x1ed638587b50bf5 0x19aa55bca170f89) (w 0x1a2c36c4ab98532 0x2af601a844c9577 0x1a3436d4abf84fa 0x2aa61818aa89583)) (q (w 0x16560e885a10b29 0x185a561c53b0dad 0x185a562c06500ce 0x24ca563c06100c6) (w 0xd413d4ac988ca 0x2b36253855e9597 0x204a567c4651109 0x152c2a64a999532))))) (q (q (q (q (w 0x2b4625186ae8a9b 0x149a569c68b0dd5 0x1f2c3dd4ad5828e 0x92c128827895af) (w 0x2b6e10a827895b3 0x1bb437382dd0d5d 0x1ede3fa87b695bb 0xe1a56fc49d090d)) (q (w 0x129c3764ae1862a 0xe5c1cc852c95c7 0x1dc63f6877095cb 0x2b9e1cf84010ec2) (w 0x1baa574c68d1271 0x19ac4834aeb86a6 0x2bbe30d86dc95db 0x15f2578c2290681))) (q (q (w 0x126c2be4af38932 0xec457bc49915eb 0x2bee22d890695f3 0x1eb257ec47d0a59) (w 0xf2422747ad8fca 0x194c4dd4aff8ca6 0x2c062a2857c9377 0x15f2581c5450761)) (q (w 0x1492582c4e50a86 0x12841d84b078a8a 0x1a34363890a9613 0x116c4064b0b8d16) (w 0x17ca587c907161b 0x2c4633286690442 0x2c4e27284eb0761 0x133a58ac6490de5)))) (q (q (q (w 0x13ec1d84b178796 0x2c6e0ed832e9633 0x2c7635d8aaf0ced 0x1f3e38587cf0ce5) (w 0x1ac258fc9af0b5d 0x2c8636386cd05b2 0x2412591c7f50ef9 0x1b2c4854b258b12)) (q (w 0x2ca622588f6964f 0x1b1c36582230be1 0x2cb611086cc9657 0x29aa597c02b088d) (w 0xbec598c2f7042e 0x20cc41580169667 0xe3416a838a9057 0x1c2c3f886dc9067))) (q (q (w 0xc55187608e17 0xec01b8aa3873e 0x47408f80dd01b2 0x19442c94197832e) (w 0xb743594b358caa 0x75400b4b378dc6 0x2ce615d82fa83ab 0xd0259dc45f032d)) (q (w 0x81417a4b3d8576 0xcfa59fc1dd061e 0x9441c44b41869e 0x16842c94b43871a) (w 0x2d161f283d08b27 0xb54118821703cd 0xcf41a082f705f6 0x129c3404b478576))))))) (q (q (q (q (q (q (w 0x193c20784449693 0x2d362a386ea9697 0x2d3e36382230d95 0x291a5a8c6eb11a5) (w 0x40c00b4a478c9a 0x10ac2934b538202 0xaec3444b558a5a 0x2d662de859496af)) (q (w 0x16025adc7f50e51 0xc3408f4b5d8372 0xff45514b5f8072 0x16443404b6187e6) (w 0x1494033841896c7 0x9640f34b658a4e 0x1b2c5a786e705aa 0xb4c33e86ae96cf))) (q (q (w 0x1906218864096d3 0x17e2385c70b0f0d 0xfa40244b6b8c36 0x176c33540298052) (w 0x6ac1c44b6d8de2 0x1e265ad878896df 0x2a8a5adc6f10b01 0x12c4079846988d2)) (q (w 0x11c42344b71896a 0x16b42e781ec88d3 0x5ec28944718b66 0x11c43d787cb0f1a) (w 0x1bfc24987950e76 0x11a45b8800316c2 0xfcc1fe83b901ea 0xfce27a8b1881eb)))) (q (q (q (w 0xff61fd81370a29 0x19ac33282550c81 0x1eec3e5878c88d3 0x1cee2ff851108e3) (w 0x1eee16982dd0675 0x2e405a80230091 0x15b41e484ce816b 0x2d8629885149633)) (q (w 0x2b6e32b8adb04f9 0x15ca4e0c0671381 0x1f5a5b8c51313ea 0x2dce3c786730f42) (w 0x100c38087550ee5 0x11944044b758006 0x2de615d868296ef 0xcfc33586e10c85))) (q (q (w 0x1bc410181db042a 0x2df631786b296f7 0x7dc17581e70d9a 0x1a0434482d316f6) (w 0xea41f384850b82 0x1bc430883d1168a 0x18ac2fa4b7b8b22 0x1a9434e81e716ff)) (q (w 0x79c3658b7e9703 0x1a0c24c82b305d6 0x86c1d88b810d02 0x2e0e22b88c296ff) (w 0x2e1645d84850aca 0x1a241698b7d03cd 0x17844668b850d02 0x80c5bf83a90bba))))) (q (q (q (q (w 0x223c2df85c70436 0x164437888bb118e 0x2df61a88a5e8bbb 0x2d8409b884d067e) (w 0x1b5c3f887ff0f0e 0x1a2c35088d30a62 0x21ac34088c30762 0x2dec2608565078a)) (q (w 0x186445e88c10bba 0x104c20a840d00ce 0x223c30b861107e2 0x164437888bb118e) (w 0xdcc45a45dd801a 0x2dfe22c880896f7 0x1bc422d866b1199 0x2e1e31581e6970b))) (q (q (w 0x1b2c5a78b2b059a 0x1dfc4d385729713 0x15b41ea8448934f 0x139c5c486849717) (w 0x115c4664b8d8d3a 0x2e464698627171f 0x2e325c9c19110d5 0x2cf25b1c69d16c6)) (q (w 0x13a42654b8d8476 0x2892274c82d01fe 0x177c2e04b95971a 0x79c32181f7172f) (w 0x1a0411986a50d42 0x231c44785910bba 0x1a12119c6f10756 0x13842b94b998576)))) (q (q (q (w 0x1fec3d0882d0f3e 0x132c46986db01fe 0x1a2c25186a10686 0x2134342833b0a66) (w 0x22ec44789f10576 0x159446185691182 0x1e7c5c984e88f3f 0x23441e98b9500ca)) (q (w 0x15b42b288c316c6 0x8cc45d88c7111e 0x14c45c844e9944a 0x2d8e10a8a6a8f3f) (w 0x11225c8c18b1099 0x2e6e02f8b938de2 0x2e762b881490add 0xe3417b81b7020d))) (q (q (w 0x190c0f382a3062a 0x1a943508a8106d2 0x27c415d86850676 0x2e7446186f10756) (w 0x3445d88c7111e 0xf545ca8b9b00ca 0x289411988bb09d2 0xd0c0b8884c8467)) (q (w 0x13a636b86d90a6e 0x8ce11980671729 0x274c34486090681 0x2e564e9868893e3) (w 0x2cca4f8c8bb13e1 0x22d415e89f10192 0x5c5ca85911446 0x8ce44788bb0466)))))) (q (q (q (q (q (w 0x14cc469835d1099 0x1ffc51742bd8a62 0x14c415e8b5093e3 0x21ac15d8b7a945f) (w 0x2e565cc8a2496a3 0x2df40a54b9b8d3a 0xaec304833b0682 0x2df6003800516ae)) (q (w 0x2e760fa831b05f1 0x2dba517c52f145d 0x2df45bd4b9f86a2 0x8ca5d0c56b10d6) (w 0x21ac5bd856916fa 0x1a9454081e696fb 0x182434281f50676 0x2e8e5ab82bb1672))) (q (q (w 0x20b23b4c769073d 0xbf408981830256 0x1df435d8573096a 0x1fcc3fa87e10f32) (w 0x12ac46985310dae 0x44e34584a30d42 0x12d23cfc79f0ae5 0x1b5c07387f31646)) (q (w 0x1a8446985310226 0x2e442b941138d16 0x2e461b38b6e9647 0x1dec3ff87f10db1) (w 0x1a8425a834311a6 0x1a14073833b0d16 0x2d5c15d8ba30c12 0x2e9630c88c7111e)))) (q (q (q (w 0x136441680fd1745 0x2dec463888f174a 0x2df445f83b910d6 0x2e6c4688ba1117a) (w 0x2df646482330de2 0x2e864358b5716f5 0x2e8e29d83511099 0x2df65be86071741)) (q (w 0x79c32181f9172d 0x2e9e01a85c0974b 0x2e940ed8b810b7e 0x164434086a50d42) (w 0x1bc41198b7d0756 0x230a119c8c7111e 0x193c37946a58afa 0x2e0611986f296fb))) (q (q (w 0x2e1c5954ba98c9e 0x2eae15b8b87969e 0x172c2d689af0d79 0x2ebe46488cd175b) (w 0x1a045d8c6010de5 0x131c5dac4a31767 0x8cc34e8bb2976f 0x2eee3d087829773)) (q (w 0x18641dc81131765 0x2efe11d89d2977b 0x234445f8a7d1779 0x2f0e29b884c9783) (w 0x128c5e2c4a70af9 0x230c1198bb3178f 0xf4c5db8bb91782 0x23045d488bd1176))))) (q (q (q (q (w 0x2eca5d4c2331192 0xe325dbc4d1178a 0x52400b49e593ca 0x1a1444788bb019e) (w 0x2ea42968525094e 0x180c3794ba98466 0x2ea65d482331773 0x21aa5e0c4571179)) (q (w 0x4dc4354bc58316 0xcc2644bc9909a 0x2ed65da8bcb898e 0x22f41d9864f0889) (w 0x234430c8bbd0226 0x128c2be41138d3a 0x44c5e388c2977b 0x1a22089c8c90466))) (q (q (w 0x44c5d94bb19762 0x8cc5d48bb5117e 0xee445e41139182 0x112c0178444979b) (w 0x231c4478baa979f 0x29f434e86850d3a 0x13441198ba9176a 0x230c1198bb68d3b)) (q (w 0x22f2089c1130d3a 0x2ee4089469d9706 0x129c5d941138466 0x2ee408982330a4a) (w 0x1f2c3c041138466 0x6dc1c44233896a 0x1f8c3f2878a9753 0x2ece1a1833a9757)))) (q (q (q (w 0xe1a5dac4d10af9 0x19345c04bb78546 0x193c5e041138226 0x131a5dcc6f31703) (w 0xf525e8cbcb07a6 0x2f041eac445179e 0x5c0488b7697a7 0x223c2258bcf0123)) (q (w 0x2ee44664bd59176 0x2e2e3788b8a97af 0x62c50c84d10ae5 0xd4418a884d05ea) (w 0x29cc19d81e70d66 0x21ac1b98a5f116a 0x1fd43cc88c7111e 0x1a2c30486d70fe6))) (q (q (w 0x14c45a886850d12 0x18b446986310c32 0x231c45d81130762 0x2f6e2768b2a97b3) (w 0x29aa5eec4ed0af9 0xbd417b8bdf8062 0x2ec65a88bb097c3 0x1eba5f1c2bb1169)) (q (w 0x39c2d984d10466 0xbd417b81e91432 0x8ce34f81e7063a 0xbd417b81dd17bd) (w 0x22d411989d70d66 0x1a14344858706e6 0x21ac45f83b916a2 0x2ec42b38565117a)))))))) (q (q (q (q (q (q (q (w 0x18c44478bd91186 0x44c1d888c90c5a 0x1a725d8c8c71176 0x14945ecc5630ad6) (w 0x10c42168bb11182 0x44c1d88629119a 0x2efa5d8c8c71176 0x178c2df85c1006a)) (q (w 0x185c16981e70d66 0x164432686810d12 0x10b431686311762 0x231c44781130762) (w 0x120404841139176 0x193c2258bcf07aa 0x2332048c8bb111e 0x2440894b819702))) (q (q (w 0x24646688c31782 0xc4c4d2c9a5116d 0x223c3658b870646 0x5b44264bb1918e) (w 0x60c1a18133029e 0x1e7c36e8513029f 0x1f943cb87f10f16 0x12c43bd877f0ffe)) (q (w 0x29f41ea88bd0772 0x127424d88bf1762 0x14c423b849f0932 0x189c31488d30762) (w 0x22ec46380910c8a 0x232408984670c32 0x2d4434140919186 0xec4303849d0eff)))) (q (q (q (w 0x44c46388bb085a 0x2e045e940918122 0x10b431488cd08fa 0x24446084790762) (w 0x230c46388bb0226 0x181e218857c8123 0x11dc276879f8762 0x1a0c5d98aba9703)) (q (w 0x1ffc3f88a250576 0x15f426884b10ef6 0x1864316843111a6 0x181430088bf08ce) (w 0xfcc24e8b2a9577 0x2f3455d4bb18762 0x2ec437988bf0c9e 0x22ec08980911702))) (q (q (w 0x2bd255dc8c9118e 0x2aec31483b107e6 0x24408988bb118e 0x231c3dd86b29577) (w 0x202257ac3ab0efe 0x181457a4b8188b6 0x1d82300c62d0c02 0x1d861cf87a50fda)) (q (w 0x16b422986950b1e 0x1e843ef87b11356 0x12c43bd87830ffe 0x1bca229c3b90b96) (w 0x2be2300cabb0c02 0x24430088c71176 0x15b45e040918226 0x2aee46680910c03))))) (q (q (q (q (w 0x223c1b98b471169 0x213257cc86b118e 0x5ae0c1818b02d6 0x121406680d115f1) (w 0x44c45d856b168f 0x2f041d58abb0122 0xe2c45b4bcd919a 0x2dc25e9c183032a)) (q (w 0x93c12c8bd31392 0x1b44298864304aa 0x297a4e4c86b118e 0x2f9e3758be586a6) (w 0x29f44e48be991a6 0x127424d88c11656 0x2f341d884790932 0x119c45d88c71576))) (q (q (w 0x172c2d649c98226 0x22ec1d58b469577 0x230c2b285630226 0x114a5e6c0911392) (w 0x6d4404445188a2 0x159c45e8b850b0a 0x95422884d9105a 0x223445c86d10c86)) (q (w 0x22f42fb88c7118a 0x23342b288bf0ace 0x114610e82f8836b 0x23442f681b517d1) (w 0x2ec424c849d0936 0x22ec4638bcd0762 0x230c08984670cde 0x6d646480911392)))) (q (q (q (w 0xb5434186090675 0x223c3658b871712 0x18a41d8849d0932 0x44c46388bb036a) (w 0x20b415289e488a7 0x64c0c888b71012 0x231c4478183032a 0x272650084b2854b)) (q (w 0x15cc0bd89e58f36 0x21ac152c2a516e2 0x119c298845314fa 0x234c23c88c10c56) (w 0xec423b88bf0c4e 0x231c45d81b50c52 0xc8c52f44538226 0xbd25c2c6cb170e))) (q (q (w 0x7a40f38b87862a 0x161c30485b314e6 0x1ec452f82bb0d06 0x12c445a87830f42) (w 0x21ac463888f06e6 0x297c0db85849713 0x2e245e6c4d9105a 0x22f41dc8b8511a2)) (q (w 0x223c22988c30ace 0x1264315809108ce 0x11dc45f849b093a 0x22ec0da86290762) (w 0x2464648113118e 0x1bca0dac9bb1781 0x2e1604884538c9a 0x178c2e082170d99)))))) (q (q (q (q (q (w 0xec431881e69713 0x1b2c5f5c49d0d3e 0x2fb632685911712 0x1baa5f7c1f70b81) (w 0xec424c849b16ce 0x20225b3c62d0d36 0x15cc23281830172 0x1b5c3f987f50f32)) (q (w 0xcdc2944bf18a62 0xec421684310c2e 0x2fce326859108f2 0x2faa3b2c765073d) (w 0x24432685911712 0x231c45d811309a2 0x8545f84bf5911e 0x178c21a85c10432))) (q (q (w 0x1a2c24e8beb0762 0x24432685910c32 0x22ec0898b6711a6 0x21aa5f8c88f118e) (w 0x1ffc3cb857317a6 0x185c1f885110f0e 0x190c12a824f04b2 0x34c30084850756)) (q (w 0x16442338bf10d06 0x2e1446680910c9a 0x2d9c46985310a16 0x223c46388bb0226) (w 0xc7c19489a48c03 0x11dc45f84d5105a 0xb340f386310762 0x2fd45c48bed0d06)))) (q (q (q (w 0x19342c8860109a2 0x231c45d81130122 0x178c5f54601911e 0x34c1e886830b7e) (w 0x26963268591000e 0x185c20b80050bb9 0x12141d58643049e 0x230c2b38565134a)) (q (w 0x19342c8850b0c02 0x22ec0898b670122 0x17765c2888f118e 0x1774300cbd91181) (w 0x21aa2eec8cd170a 0x15cc289813302d6 0x1fd43ff87990f0e 0xb7c36b87f30fe2))) (q (q (w 0x14c4463868b0d66 0x6d4242416b91a6 0x22ec0b5868301a6 0x5ae2c8850b08ce) (w 0x10d40b581b514f9 0xec4216862d0862 0x44c30c88bb118e 0x5ae2ee88cd0122)) (q (w 0xd400b841307a1 0x17d430b85bf0b82 0x6d632681db049e 0x170415983cd0405) (w 0xb7e2fa81e70b7e 0x1e1e3268bd51199 0x16fc2e0803507a1 0x171a4d2c5c90fe7))))) (q (q (q (q (w 0x104c00b81f9079a 0x19345e082df0f0e 0x6d424e8683119a 0x44c0b5847b08ee) (w 0x22ec04885910bba 0x171a0b5c88f118e 0x13a20fcc5bf137a 0x31c46986830d16)) (q (w 0x10c421a80d101a6 0x231c1d884850c5a 0x164408986191176 0x190a16fc50b0122) (w 0x127424d81b517ce 0x1fc416f83ab08f6 0x29f4258877b0ffe 0x223c0b584c1117e))) (q (q (w 0xecc08984671176 0x164432685dd03f2 0x26920b5c8c70122 0x1a2c00b86b7179e) (w 0x2fcc294868300ca 0x185c218848308fa 0x193423c83b1085a 0x15ac5e041b58b22)) (q (w 0x1dec3ff87df036a 0x11f445f8a7d0962 0x22ec447816b1182 0x2344466811308ce) (w 0x19342ee81f90766 0x5ae46380910b22 0x130423b84b90f3d 0x6d608988bb118e)))) (q (q (q (w 0x1acc16fc2dd0679 0x18b406880d30d06 0x44c45d83b1090a 0x5ac46181b50a16) (w 0x231c2c8864d03f2 0x44c57b85dd0122 0x1baa260c16b1186 0x2e9434186170662)) (q (w 0xeac24e849b082e 0x1c0ee81db090a 0x1fcc1e885f5000a 0x142c0da84c10ace) (w 0x7e408988bb111e 0x2442c8864d0bba 0x6d60b588c3118e 0x77400b85f5174d))) (q (q (w 0x185c29486b300ca 0x10b431684310d06 0x120c2b183b117e6 0x230c0da88c108f2) (w 0x223c2ee81f902d6 0x164408988bb118e 0x1b1a0b5c0910c9a 0x2efc30b41b58bb6)) (q (w 0x19342c880170826 0xf344e385c68983 0x130632685910982 0x1fcc2ef82b703cd) (w 0x1302274c64d0b22 0xa92260c8bb111e 0x21ac461853114fa 0x6d427484c10ace))))))) (q (q (q (q (q (q (w 0x127446088bf0d06 0x11ec23c84770932 0x18ac31488d30762 0x231c447816b0c4e) (w 0x164408984671176 0x2f0446640918122 0x13b45be8bd08227 0x5ae45d8bd71186)) (q (w 0xbd451a84bd1431 0x297c15d831905ee 0x15942b6869c836b 0x5ae466816b054b) (w 0xec4327840707a9 0x13062048b0688f7 0x161c3428a350465 0x297c5ab82bb0632))) (q (q (w 0x13a610d85f08467 0x20222eec68b0db5 0xacc34241af835e 0x223c119469d8d3e) (w 0x11ec45e83b9144a 0x5ac45f88c71176 0x29e4282447b9192 0xbd40188a19002e)) (q (w 0x8c411d831905ee 0xdcc45a8a5f0576 0x159c203886b0c26 0x231c45d83b1111e) (w 0x23323c3c6f10122 0x16123cfc8bd1706 0x6be426845b035e 0x21ac1b982331169)))) (q (q (q (w 0x223c3c388bd0772 0x23240b588bf118e 0x1d9c1cf416b88f6 0x23345dc88c28467) (w 0x1d9e185882c88f7 0x1a0434482d30d65 0x1a1453986b28f0f 0x22d437982bb0c1a)) (q (w 0x1e1c4358a5f06e6 0x26960b586d1118e 0x26f64898be50dd9 0x231c45d809108f6) (w 0x233223dc9a511a6 0xc410242a5854a 0x1acc17a82f703ba 0x22d415d868513ae))) (q (q (w 0x223c368886b06e6 0xcc437449a5918e 0x157459149c78d0a 0xaf45914b078a5e) (w 0x1e6c58386ed06ba 0x1a2c35b87e30fca 0x101c4358613138e 0x234c08986f10b96)) (q (w 0x23344648a7d134a 0x234a152c2a511a2 0xa9446189a5137a 0x22ec1d8816b08f6) (w 0x11ec3008091118e 0x1914379416b919a 0x2dea15ec16b054b 0x179c12481e70d3a))))) (q (q (q (q (w 0x184c23dc6650cd2 0x5ac322840710d6 0x231c04888bb0762 0x6d45bd4601911e) (w 0x18042b782bd10d6 0xe220dac2bd0a16 0x1a1436582cf0af2 0xa7c0f3869f0646)) (q (w 0x199433485e714be 0x231c048888f036a 0x2c4415e816b0c8a 0x5ac32288c70122) (w 0x231c447847a836b 0x1914204861310d6 0x19140da88c11622 0x22ec46383b102d6))) (q (q (w 0x1e843c7416b8122 0xaf60a4852c836b 0x2c4223dcb9b02d5 0x22f422b88cd0c8a) (w 0x244463860196fa 0x129c25186a508f6 0x19145c7469d82d6 0x115c58888cc8d4b)) (q (w 0x139430088c2934b 0x2440b5847b118e 0x20b41818be28c03 0x1a945d788c309ee) (w 0x193c32288bd0772 0x1a042c386851192 0x180445f86f309a2 0x1a7423d88d102d6)))) (q (q (q (w 0x12d41738be28c03 0x1ebc3e58781175e 0x232446685cb0b5a 0x1a960db8a5e85cf) (w 0xb9c26c882d0b06 0xee446684571186 0x1a1446888c9117e 0x22f432286810b0e)) (q (w 0x22ec3278bd10c9e 0x1bcc300869d08f6 0x183c034841685cf 0x53c36d46018c22) (w 0x1e2c3fb857316c2 0x23320a7c5310f36 0x26c234ec8c91576 0x22f41dc88cd179a))) (q (q (w 0x18042c38b111192 0x22ec46385630ace 0x22f24dec6f111a2 0x1bc44d2c8c7134a) (w 0x128c25389bd1186 0xb9c45f8b950d16 0x11ec048816b0756 0xe2c0568172938f)) (q (w 0xd0c2248809109a 0xecc23281830316 0x26c42b986db07e2 0x161c3cd87f7029e) (w 0x2d443f186890fca 0x232446689ab14be 0x2304588853110d6 0x230c53e89c70ad6)))))) (q (q (q (q (q (w 0x12ac25388d3137a 0x2e5434584a30d42 0x1bc41d588c7117e 0x5ac23d88d105ce) (w 0xd0c1c340ad8122 0x15b44d288c2829f 0xb9c37880ad0aca 0x160a056c09108f6)) (q (w 0xd4419e416b89a2 0x112648986e685cf 0x15f223dc5630af9 0x16445d044ab8ace) (w 0xf2426340ad815a 0x26c60dc8a5e934b 0x26f605686f115ed 0xd024e3c8bb168d))) (q (q (w 0x271c24085570296 0x22ec4de83b10a8a 0x2b433f860d118e 0x2c8e0f485ae960f) (w 0xdfc3d082f50f62 0x144c52f81050f1e 0x1a9419d83410266 0x1bc42c184cd000a)) (q (w 0x2d1e18a82f68f1f 0xd3c1a688b503ce 0x21ac52f83730676 0x2d8625d88c7111e) (w 0x2c1c00283d30f1e 0x151446089c70902 0x161c32784670a5e 0x172c056860d0cfe)))) (q (q (q (w 0xec44648645119a 0x1e3e46388bb137a 0x271c5b086f10af9 0x26f4056860d0cfe) (w 0x2ed4258467f8f1e 0x1a743d787cb0f02 0x19fc23e88bf0772 0x1bc446484670f1e)) (q (w 0x2b42c3864f117a 0xc6452f467f8c8a 0x1b243c7ca23116a 0x1e843d885ad0b92) (w 0x22fc1dc84b10f06 0x23445958bdb09a2 0x231c2c3867b0cfe 0x22f446480ad08ce))) (q (q (w 0x81233dc6450c9e 0x289417b82fb042e 0x121400380cd01a6 0x2b445d888f137a) (w 0x19fe3688af4840b 0x1e2c28b81330681 0x19f44d587e30fca 0x19fc46984490d16)) (q (w 0x2f742be88d109a2 0x24430a83f10856 0x233437888c908ce 0xec4460867b0c8a) (w 0x22ec056820508ee 0x2d4c5124449918e 0x223c11d814b15f2 0xec422485570902))))) (q (q (q (q (w 0x22ec056820508ee 0x6e4404467f918e 0x52c5a98af88f07 0x297c1b981b1116a) (w 0x8ec45d888f10d6 0x1204224867f16b6 0xbd2102c0ad040a 0x1b0c224c2f70062)) (q (w 0x1ffc3ef89ab11a2 0x2c0426884b10ef6 0x1a2c1dc8a23116a 0x19400b83370d06) (w 0x10242a286150a52 0x11e424188bf0762 0x231c447820508fa 0x2b423380911176))) (q (q (w 0x193c45e86f11192 0x81633d8645119a 0x5ec07980f50a2d 0x1e3425884b709ae) (w 0x1a743d787cb0f02 0x22e44668bb111a2 0x22ec46388c5111a 0xdcc46483b908ce)) (q (w 0xd04033841681e7 0xc6436540f58c26 0x22d40798b1109af 0x22f44358a5f06e6) (w 0x1a0c2c386f30ace 0x2304102809116a2 0x22ec1d8849d0932 0x3ce45f80ad118e)))) (q (q (q (w 0x226a2cac39b0b29 0xe545ac467b818a 0x164e0e885928cff 0x1212101c1cb0405) (w 0x169c35744858732 0x1ac62d386b08d5f 0xf5a2cbc1d10b2d 0xe541e843d7872a)) (q (w 0xb060e782c087a3 0x8f2244c3990911 0xe5c20b423d839a 0x121e1cc8486882f) (w 0x2752103c1cb040d 0xe541e9477b8b46 0x1ab62d386ac87a7 0x1aca3d7c5a713ad))) (q (q (w 0xe5c20d46b38b4e 0x18fe2d2863e8837 0x17ba20cc3970831 0x168c2f645ef8b46) (w 0x17c62d185f08bdb 0x190a2fac5a30be9 0x169431d46438b4a 0x18f62d2863c8c77)) (q (w 0x2bf22f9c5a30be5 0x15b44dd47cb8ad2 0x1ffe1cc8ade8fc7 0x2cd2447c5a715a1) (w 0xe545a2489b83a2 0x26ee2d38b68872b 0x297a4dec4a7166d 0x15945ee49d586ee))))))))) (q (q (q (q (q (q (q (q (w 0x100e1c8840293af 0x1a62200c3910801 0x71c15646998b3e 0x70e0e181ec838f) (w 0xefa0f6c1c50455 0xe3c1de422b871e 0xef60e4858c855b 0x163a1dfc1c90b15)) (q (w 0xc5c44941c98392 0x163632b8a688b17 0x2f3a2c7c56d162d 0x3f45ce48938ace) (w 0x26e62b589b89447 0x26b2534c5651609 0x76459f49ad839a 0x2b461c88b7483b3))) (q (q (w 0x1f2252cc86914b1 0x75c51647c983a2 0x1bfe37f8002945b 0xa380c7010005) (w 0x1bec00146f98df2 0xe37e80028df7 0x152010c70d0041 0x1cbc0e940558e1e)) (q (w 0x1c3639881d28dfb 0x74a387c73303a5 0x1cf410941d38e6a 0x91e3a282468427) (w 0xb2a397c74f0595 0x1d8c1cf42cb8ea2 0x1cbe3fa872e873f 0x1c6a109c7e50425)))) (q (q (q (w 0x1e84391471b8f42 0x1563d080548e47 0x1c9238ec75f0e39 0x1d7c12347258ebe) (w 0xb2e3af82ca848f 0x1daa398c7ed0f49 0x1fb439f47338fda 0x1be63f786f88e6b)) (q (w 0xe7a386c7ef0e19 0x1f7437d439f8fde 0x1c3e3ee870e8df7 0xa39ec7dd0ec9) (w 0x1e5437f40038f82 0x8ce3ca82328dff 0x1d0a388c7550e21 0x1d543a6473f8eaa))) (q (q (w 0x1c063aa87008e87 0x5a0e5c1cb002d 0x73400b41d183a2 0x73e0e78016839b) (w 0x5a0ebc1d7002d 0x229400b474590d2 0x1d3e45780168e9b 0x5a3a8c8ab002d)) (q (w 0x22c400b47559096 0x1d8e45380168ebf 0x79a00bc807002d 0x3c0f340098012) (w 0x4e00981e6801f 0xef20f3c89903cd 0xe4c1df43bd8726 0x7261c981c8877f))))) (q (q (q (q (w 0xefa1c9c5990779 0x16640e443bd8b32 0xefe48a88a28393 0x165a2ccc39b0b25) (w 0x86c3bd45978b42 0x1dae2d0889a8ecb 0x26f23bdc49d1375 0xe6c0e847958b4e)) (q (w 0x79e48a81e683a3 0x1d323a2c8730e89 0x24843a7474d922e 0x1d4648e87508e9f) (w 0x1d7a3aac8530ea9 0x24643b1475f9246 0x5e40780168ec7 0x3ca3d0c0650f91))) (q (q (w 0x2b41d8847708f2 0x271a079c8c71176 0x1bca23bc6f30aca 0xeac23b84798ac6) (w 0x3ce05680f3040a 0x92c009420588a6 0x1b043d782d90dda 0x171c10d820305ee)) (q (w 0x33406983d10d06 0xeac2158485000e 0x159c2b187f3082e 0x183c03482050aca) (w 0x3cc2c88a470c9a 0x231c45d8091015a 0x76c2f9866a81e7 0x2c44101ca9b04aa)))) (q (q (q (w 0x22ec2c98680840b 0x231c1d88bc701e6 0x231c1d88af71176 0x164c3bf44779176) (w 0x73a3bfc0f31176 0x16023d2c00f0012 0xf7c4da47c18a5e 0x22ec2c98ba087bf)) (q (w 0x26d23eec0f30f93 0x8f22e8c5d10ba6 0xcec0f085d380ca 0x244c3ca86b3067a) (w 0x1c0668b328f2b 0xcf4032814a8fcb 0x1b6c1a18bb30fdb 0x2f2428989f30fe2))) (q (q (w 0x155c48988d30fca 0x22ec512857d0a5e 0x119c34588c1118e 0x11dc3bf87dd0cfa) (w 0x231c45d87948fdf 0x201e0a5833c8feb 0x29ac1bf81b1000a 0xbec16c8217065e)) (q (w 0x1f9428384bb05ee 0x1fd42c08a250d4a 0xcf4125823c8feb 0x344425c341101f) (w 0x21a62428853801a 0x3cc3f787f509da 0x1f7433e84770756 0x1bfc3a5467d8efe)))))) (q (q (q (q (q (w 0xbdc01881068e97 0x1a9428386c305ea 0x1a0c2c0857d144a 0x3cc45d859316a2) (w 0x11f423b85450756 0x12ca23bc67d0906 0x2d3233ec6bb140e 0x11dc3e4477f86a6)) (q (w 0x10141ea447781e6 0x1f2657588d287ab 0x2d223eeca0f087d 0x127434447ef8936) (w 0x22665a887f58d06 0x14bc2ab83fd1099 0x23044358567117a 0x21a4344489b8ac6))) (q (q (w 0x164c44c886996a2 0x11dc2b185651176 0x191c379447781e6 0x1bca451c8cd1133) (w 0x229e45e88a58ca6 0x2e52455c9a51179 0x1a12457c49b094e 0xec44578b51177a)) (q (w 0x2a6a458c8bb118e 0x1996332866b04aa 0xec44578af31161 0x1452458c8bb118e) (w 0x17544da49179222 0x11c45b549198bae 0x2134490c58707fa 0xfec29785530fde)))) (q (q (q (w 0x116c3c185849377 0x233443589bb14be 0x22f445d88c70762 0x22c42b188c10ace) (w 0x14523c1c0f31196 0xcec09983511786 0x1edc2ff82290682 0x2240c049bb9496)) (q (w 0x202407389bd826e 0x6c40dc82fb109a 0x19942c285b50306 0x22d42c389bb0e52) (w 0x2d4452f83730fea 0x1b4446583fb10d6 0x281e29b83fc938f 0x11dc3c188af138d))) (q (q (w 0x1bc445d88c70762 0x158c4608567117a 0x2f9a3c1c0f31162 0x1e0c46989130d42) (w 0x1a8645d88c70762 0x1a8424c84a31729 0x1a8646388bb0762 0x142c435892110d1)) (q (w 0x2e023c1c8cb07f6 0x160c52f88af8372 0x194c32388bd119a 0x6ba458c4770de6) (w 0x1ef40da889b140e 0xeac434858716d6 0xfec43585650a16 0x1a844658567117a))))) (q (q (q (q (w 0x12120d7c0f31162 0x1e5417d8685019a 0x11a623485db0b6a 0x213440480eb1379) (w 0x1a940d881b9105a 0x1ca423485850306 0xdcc2c388b51376 0x22ec5a8886914be)) (q (w 0x1b442858477118e 0x232c1fd886b117e 0x22f40d788cd01e6 0x22c437885650ace) (w 0x2daa0d7c6a10756 0x1e5456b86830b0e 0x1e0c1fe84ed0f1a 0x231c45d886b16a2))) (q (q (w 0x14bc07988cb07f6 0x1a841d58557109a 0x194c45e88cd035e 0x2e02234c4770de6) (w 0x1a123c1ca5f16ba 0x11a43c147958d66 0x11dc3798653117a 0xa742e94469919a)) (q (w 0x202419d833d0716 0x281c426845b06a2 0xfec5b587bd036a 0x21ac5a88a5f0b0e) (w 0x159c2bc8869117a 0x1a841d584690aca 0x23340d788cb0a16 0x2adc36c446981e6)))) (q (q (q (w 0xd3424287948f07 0x141c18b838914f2 0x4c004810690d3 0xa8c14f82f70d3e) (w 0x2db427f83190d92 0xdcc45a88690bb6 0x15e44358b5114be 0x191c46386f30aca)) (q (w 0x24532486988ee 0x1a1244dc00f0026 0x21a423448b188ce 0x1a841d586d1035e) (w 0x116c45e41af8a16 0x1bcc434c65308d3 0xcec31c85d29243 0x2f942aa86ed067a))) (q (q (w 0x228a079c0f316a2 0x202445288bd08b6 0x4cc28b48a396ba 0x6bc07988d29377) (w 0x228c45b40f38d42 0x11dc2b1854513aa 0x11de1a986ec835f 0x228e080810314c9)) (q (w 0xbd24dec3cf14c9 0x203c59e49c7842a 0x6bc460480f8576 0x1b5a079c6a101e6) (w 0x162430d867313d2 0x285c36d41af8d1a 0x283e18b882c8d43 0x13642898bab1355))))))) (q (q (q (q (q (q (w 0x285c3d54ab788de 0x186c34e86d715bf 0x1bcc32788cb0b12 0x22fc5e884c70766) (w 0x21ac4168137156e 0x126c250852f036e 0x150c4608553109a 0x234c07988cf0d1a)) (q (w 0x22ec46383b10aa2 0x1ae234ec8cd1192 0x1fdc4ce86a50ece 0x1a7445b8a5d0db6) (w 0x154c250852f0b06 0x234c07988cf0d1a 0x22ec46383b10aa2 0x1a7646488cd0b96))) (q (q (w 0x1fc43b3c6190dad 0x144c46589f30c02 0x21ac2378137035e 0x1bc42b28567117e) (w 0x154c426852f0d3a 0x233c34685431182 0x231c1d8855111a6 0x233407985951176)) (q (w 0x244428941af9192 0x11bc09b86d70d3b 0x2c4445f886b0c32 0x1a3446386f10aca) (w 0x297607988cf11a2 0x2ade2898a4d0965 0x2bce23784d901d6 0x2bcc45f8b1517a1)))) (q (q (q (w 0x6dc435882d026e 0x160c07988cf0936 0x234c2a9884d14ba 0x14bc2a188c10aa2) (w 0xec425088d1035e 0x22da0d7c8bb118e 0x6be0d78a5d93aa 0xfec36b89110a21)) (q (w 0x194c46588bd0c36 0x22fa57ac6f30c9a 0x2024237845b1156 0x160c52e81b915ea) (w 0x234429788d30d1a 0x22ae46680f3119e 0x186430d86011195 0x1fc433986d70b0e))) (q (q (w 0x144c3c589f30fa6 0x22fc435846f026e 0x22ac37885650ace 0x213424d84a10a5e) (w 0x1a342a188c10aa6 0x234c07988cf11a2 0x22ec46383b10aa2 0x1802455c8cd035e)) (q (w 0x19cc36b85870c32 0x1e2c4f987d30fe2 0x1a8439446018a26 0x19f6078867c8d43) (w 0xd0c52f82fd0711 0x1fc42e486db0d72 0x1e2c4f98665133a 0x11bc09b85130c02))))) (q (q (q (q (w 0x159c2bb88bf10d6 0x22ac32388990aca 0x14bc468868d035e 0x154c426855111a6) (w 0x231c1d885431182 0x6be07988cf1176 0x1b2a2a1c3191449 0xec425384a10f1e)) (q (w 0x6be0d788bb118e 0x16b428881b50f61 0x226a2a8c3fb0772 0x154e4638323064e) (w 0x10fa332ca8f0db9 0x1d741bd478f8ef2 0x18ac33448ab8ffa 0x2bd60d7857c94bb))) (q (q (w 0x2bca57bc1b114bd 0x87444d4af9826e 0xe241c586eb05b2 0x231c52f8be513f2) (w 0x1cae395818095fb 0x3ac0448b018966 0x6e4416880909b2 0x213409b8a5f0d4a)) (q (w 0x21ac2c2818315ee 0x6bc57a8567117a 0x3cc467846f11a2 0x2c1e24e86ea960b) (w 0x2c1445f856515e9 0x2c5e2eb89b4960b 0x185c599c24f0c85 0x6bc2c24b358c1e)))) (q (q (q (w 0x2cfe3f988c8966f 0x2cfa5a2c0f10965 0x1adc4d585870b92 0x281455687df0ce6) (w 0x234c259868d0efa 0x159c4358afd01d6 0x3cc46788bb0de2 0xb40e54b3f917e)) (q (w 0x6bc59f85809693 0x13dc41684d1119a 0xec427288bf08de 0x3cc46788bb118e) (w 0x19f259fcb0511a2 0x14dc3e4467d8606 0x1f26435813715e6 0xd14382c7050d75))) (q (q (w 0x297a5a9c68d0a6e 0x2cfc57b884d0f92 0x13dc25188bf105a 0x231c1d88b0509ca) (w 0x233c46881af1176 0xa8c5ef47c981e6 0xe3417b82f50fe6 0xaac2c382fd0b92)) (q (w 0x19dc33986bb0d6e 0x1df45028aad0fbe 0x234c25988b50d1a 0x21ac57e80eb06e6) (w 0x22ec2c086f10ace 0x233c45f846f09a2 0x13dc41681af01e6 0x22ec46383b109ca)))))) (q (q (q (q (q (w 0x1f244688b3714be 0x2be629b8af88f93 0x297c0d8884d10d6 0x2c0257ec6a5105a) (w 0x20240758089026e 0x6c40dc884d10d6 0x20b426c8a5f0306 0x11bc25588bd0d4a)) (q (w 0x2c162c488ca9603 0x2c0445f85650af9 0x2c0607988cf035e 0x12c42fc8ad70f01) (w 0x11bc1fd83b90b12 0x6bc57e8be8967f 0x22fc25180f3119e 0x231c1d88b0109ca))) (q (q (w 0x1f2646887c91176 0x2bd257ec06314c9 0x6bc4f04af58ac6 0x26ac5438b6a9603) (w 0x7e25acc68d0b12 0x2d644648653079a 0x11a44dc88cb0b2e 0x234446788c71176)) (q (w 0x2d6629283f1119a 0x29945ac877f11a5 0x2c044d881471012 0x149c4ea8067116e) (w 0x134424c84a30a4a 0x231c1d880f315ea 0x23042b181af1176 0x224501477f8f92)))) (q (q (q (w 0x274425a48b78772 0x1ee43848a010302 0x18642c485f90f7e 0x19244dc8b111196) (w 0x21ac07588b7117a 0x27840c189b11012 0x149c41683f10266 0x126427b88bf0a4a)) (q (w 0x232423d84d109ca 0x231c1d8877f1132 0x3cc46781af1176 0x13963e488c10ac6) (w 0x234a27bc0c914c9 0x188c4da477f8d1a 0x94415347c98c4a 0xe2a4dcc38d0712))) (q (q (w 0x275614f89d1869e 0xec427284f5166d 0x1802501c8bb118e 0x1b2c29b81370d16) (w 0x297c0d88319109a 0x289445d86f110d6 0x11bc45f46019182 0x233c2be85650c02)) (q (w 0xec427a81af01e6 0x139450188bb118e 0x159c5be46019182 0x297c35384d695eb) (w 0x13d457a860111a6 0x289445d88c70762 0x13d42be460189ca 0x2c0645d88c70762))))) (q (q (q (q (w 0x281c3c4c7890301 0x2240d8884d026e 0x22fc4358a5f01d6 0x60c45e8b010aca) (w 0x26c440486a5105a 0xec427a81af0956 0x280c27288bb118e 0x12ae30088cb1182)) (q (w 0x12ac46986a717cd 0x22ec46383b1035e 0x13d40d7847b09ca 0x22ec46383b109ca) (w 0x12ae2078b34835f 0x16b2272c68b0d95 0x14dc28946018772 0x1f92580c1371407))) (q (q (w 0x1f4c3c547e581a6 0x2d665b98510966f 0x133a5aec31716dd 0xbc2674b618766) (w 0x226e463889a96cf 0x193411d89bd03f1 0x2444638a470b22 0xec2048c0ad0902)) (q (w 0x14422adc55b0aba 0x1934233860f07e2 0x1b5a4dec0ad0b22 0x3342444a478c36) (w 0x268a5b4c4cd098e 0x16443c349a38c9a 0x2dce2c8860e96db 0x226a5bac6a30d05)))) (q (q (q (w 0x6b41c54b7b842a 0x1cf43c98540970b 0x1b6c4f385728a83 0x2db41d480ac8e7b) (w 0x15a43794793918e 0x291e3468a4696db 0x2e260a484150a51 0x2e3e0a484150a55)) (q (w 0x17025caca050965 0xcfa5cdc5c707ce 0x27942b94b9d86a6 0x2e861e784cc93cb) (w 0x8ec5d2c143067d 0x14a40688486974f 0x151420484c11757 0x12c2260c5630756))) (q (q (w 0x34c4294baf8772 0x4bc0b3813090a7 0x8c419f41678712 0x2da25dac34f1763) (w 0x160a1e2c3a9078a 0x10642944bbd8aca 0x121c00680d1177f 0xaec17a4bc396ca)) (q (w 0x4c406080e4978f 0x10c459940c1825e 0x24f2599c60f0c2e 0xc641c347718ee2) (w 0x2f364f386dc9793 0xec25e7c4d10d95 0x2e82273c4f109ce 0xf943f94ba18206)))))))) (q (q (q (q (q (q (q (w 0x13e41d847f38b7e 0xca41c644f98a02 0x2f4e2538b208653 0x14925eac6b10d95) (w 0xc4c3644bab9756 0xd6c3764bd78d52 0xd5c3754bd98c5e 0x2040594bdd8d52)) (q (w 0xcfc06782c097bf 0x19342ca4be38676 0x1bf439a81ec97cf 0x2fae15c82fa97d3) (w 0x2fb61aa82af0679 0x1b325f8c2dd0d61 0x2fd62f18bf3863a 0x2fde1d483ab035d))) (q (q (w 0x1ac25fcc5950c1d 0x2a8a5fdc5f103ba 0xae4532404d809a 0x7dc157889a97fb) (w 0x8c445182f905ee 0x27d428a4bff8476 0x11bc5d74c018ae6 0x1fcc25c80ac975f)) (q (w 0x268c2c8864d07ca 0x8c419d44b99176 0x10b429247f38576 0x27ac3de4c038862) (w 0x301e15d833c980b 0x1ba20e4c7610391 0x147430a47618c6a 0x302e2c386149813)))) (q (q (q (w 0x2f82606c34f070d 0xeac5d54c0f8576 0x17c2255c4ab1666 0x1a2c3644b338442) (w 0x194c1e485be9823 0x30562028baa9827 0x2b443b7839d0455 0x7402880bf0e02)) (q (w 0x12cc25885110a26 0x17761a185dc873b 0x1dbe1e589a10999 0x26861d486a71655) (w 0x2b462f385db14d5 0x2d1260bc62f0dd1 0x2bf42264b4589aa 0x2bf61e487e30ede))) (q (q (w 0x8aa255c40f0955 0x8ae25984b1003a 0xf2457e80cd0999 0x11bc1ce4afd934a) (w 0xea41e08b68873b 0x104c4c986168783 0x16a45fc49938c9e 0x1dbc5324bf987e2)) (q (w 0x15ca3b7c64f1326 0xe7c3b649939352 0x1db61d4855e873f 0x1ada4d4c3530675) (w 0x2fe42884c199542 0x28142fb846f073a 0xc641c44bf993e6 0x8cc3ed86989837))))) (q (q (q (q (w 0x1f6e3298afc8d33 0x226a056c4990159 0x2b42814c1d8546 0x2c442168202815b) (w 0x140e34586848407 0xbda60fc2bf0681 0x308615d86850f5e 0x71a611c6270cd1)) (q (w 0x177434247498e92 0x2fe43cb45dd867a 0x15ac3794bf98ae6 0x2692613c649184b) (w 0xf242b684cd019a 0x3440648b189853 0x2bf62b68afc9857 0x16fe2df83eb03f1))) (q (q (w 0x8ae49e87330455 0x19da399cbbb0fad 0xeac31f4c2d8d16 0x30c61e1844c985f) (w 0x12c2619c46f0965 0x11bc33e4c3588de 0x15145d54c378d1a 0x30e61f984ed1757)) (q (w 0x1da261dc2ab05e9 0x1aa436447438e86 0xa7c15185531136 0x307614f8c1c987b) (w 0x1ba261fc0d3090d 0xd3444d4c4184aa 0xe2411082511887 0x311e3628c45871a)))) (q (q (q (w 0x15ca624c1ad1099 0x21345e6c53b179a 0x186c1c3834306a2 0x193c2f888cb0442) (w 0x2f040c188cd0ca6 0x234c4668c470de6 0x1b141f584d11186 0x312e6068c42988f)) (q (w 0x232c1ce89bd119d 0x17c430c861b0b52 0x22e413f82210cc2 0xe762e488cd111a) (w 0x11bc4decb51119d 0x213410d8b0105ea 0xe741c383511896 0x1e7450289f30e0e))) (q (q (w 0x28bc45a85730f2e 0x22fc43588c106e6 0x2f0421c856d0ad6 0x1afc6238c450306) (w 0x230c46988cd0d8a 0x2b21cec3eb09a2 0x1a3446588cf0122 0x285c36e86db0c36)) (q (w 0x213429d85730f32 0xe1c0c1834306a2 0x17d41108223071a 0x234c46688d10bda) (w 0xe741f584d11186 0x2b625186b08123 0x2d4451a439d8d92 0xdcc17a88b48bdb)))))) (q (q (q (q (q (w 0xe725e0c86b16a2 0xe1c0d682a703c2 0x304436b4c458712 0x285c5be88cb0c36) (w 0x213429d85730f32 0x134446988cd188a 0x2dda622c3890306 0x23346228c478542)) (q (w 0xa7444d4c45870e 0x1a7c23288090542 0xe1c4668c450d92 0x44e04888c30226) (w 0x1b6a622c2dd0d91 0x15cc3cc8a171822 0x60c1a8884d0a76 0x226a626c34311a6))) (q (q (w 0xe341288c47988e 0x13444668c4d189f 0x14ec39e4c4d988a 0x60c1a8884d18a3) (w 0x67c39e4c538686 0x314c627473d8a76 0x230c6268112989f 0xa745bb41138122)) (q (w 0x44e2a18112989b 0x2dee5e085ed16f5 0x12f401880c9020d 0xdcc45a82f505ee) (w 0xa9c19e81b310d6 0x31560ee81e105a6 0xe2462a8b7b0d61 0x2dee36484a3070e)))) (q (q (q (w 0x23345bd8c45189d 0x1b2434584d111a6 0x24446181130a86 0x2dee0d68b768227) (w 0x1a54622c3491369 0x1b7422e84610bae 0x1c1c50b86610dae 0xb0c2b9879d0f32)) (q (w 0xa74426889b0a76 0x119440482a1035a 0x9fc44688b9118a 0x2ee44654c4f8306) (w 0xe246278c558c36 0x234426888c3070e 0x9441af8c4698af 0x2f165e2857298b3))) (q (q (w 0x1b743fd8c5b93d6 0x3164426853b18bb 0xe345dc88cb0c36 0x1b725dcc34309a2) (w 0x15cc3cc8a1718aa 0x60c1a8884d0a76 0x230c62b83431772 0xb940e34bb989a2)) (q (w 0xef4339867508da 0x1c0c37e87a70e8e 0xd1c2eb82e58f92 0x1b6c35b89ab0d76) (w 0x1e6c5468a17133a 0x14ec2b987970f32 0x1a342308b7b109a 0x60c44688b9118a))))) (q (q (q (q (w 0xa9a1dec6250c36 0x17b45e0846d842a 0x11045b945ed835a 0x110637889a30972) (w 0x202418681b31059 0x1a5423084650f92 0x172c4d586bd0d2e 0x1e6c4ce84411192)) (q (w 0x17b4426853b0ae6 0x186c46583bd119e 0xe240c18c4f0c32 0x223445c88c5070e) (w 0x311a25cc4d1119a 0x230c2f6c251069a 0x232c30d8c5c8e8f 0x7a42c385ae8f4f))) (q (q (w 0x268e5a88bc10d06 0x232c22088c90b96 0x285c36e86190c36 0x15cc3cb87990f52) (w 0x1a2c346853b119e 0x60c1a88c53109a 0x12e41a18747071a 0x134446188cd1772)) (q (w 0xa74404444191a2 0x22d418784651136 0x12e6435821d06e6 0x115c45347478716) (w 0x1fa2453c9db1192 0xbf426886bd18b6 0x2ee6346870496e7 0x1e9a5b9c53b16e5)))) (q (q (q (w 0x2dcc2e588c908a6 0xd0c1a8884d0a76 0x2dec3d3c4d10e8e 0x17ec1fc81ec96e7) (w 0x1cd43b4839316d6 0xd2437e87030e62 0x1f2422986dd1196 0x1a3434b86951192)) (q (w 0x1aec2e585d70baa 0x2a1450b899d0d7a 0x15cc3cb87990f36 0x60c5b9884d0a76) (w 0x223445c88c50f4e 0x23321c9c2fd09a2 0x8aa1fcc38b0972 0x15b445f8b511162))) (q (q (w 0x1a5422b845d117a 0x1aec2e585d50d16 0x1e6c502899d0d7a 0x8ae45c88c50f2e) (w 0x8ac4ce8a83119d 0x213429d8bc50f36 0x1b7432e86bc88bb 0x2ee411588ce8973)) (q (w 0xd44426853b178a 0x117232ec2fd0686 0xe4c32e83f916f6 0x44c468844105fa) (w 0x230c46988cd0122 0x1a543e4409189a2 0x10bc03f41138d2e 0x175c2ea82e48727))))))) (q (q (q (q (q (w 0x1adc4d58349068e 0x1b6c52386d70d76 0x285c3cb8a8d0d1a 0xb963cd899d0f32) (w 0xfe634683bd0dad 0x11062eb830d0d79 0x119429d8c491011 0x64450788b488bb)) (q (w 0x17b41c6465d86e6 0x233a2f6c8cd0712 0x1a7c45f88c117f2 0x1bcc44d856d0ad6) (w 0x22f4404864f053a 0x186c22b84651196 0x172411086610c32 0x223445c86cd0d96))) (q (q (w 0x60c2b9879d0e0e 0x8ec27b469f84fe 0xcec19e82f70062 0x186c5a88bc11196) (w 0x23441fc8c4f119e 0x21ac1b988b50d3e 0x60c2b98799142e 0x2442f688cd070e)) (q (w 0x232227bc8d31186 0x2f042ea81f71346 0x312c45a82090226 0x22e4462886b06e6) (w 0xfe4467868b111a 0x1b7434586cb11a2 0x13dc1a1838118a6 0x1e5c3cc87a9142e)))) (q (q (q (w 0x17b40c188cd0ae6 0xfe646988c30122 0x15b408187db14d5 0xabc45f82f705ea) (w 0xa74416889b09aa 0x119445e88090366 0x22d4366822108ae 0x2dda27bc86b06e6)) (q (w 0x2344270882d0366 0x13de1c384f70d3f 0x19d2272c4e50db5 0x404155876f160a) (w 0xbe417a88cf0b2a 0x1a2c464821b1782 0x2d3c5fa856d0d9a 0xdcc62588bf116a))) (q (q (w 0x6cc416886b09aa 0x115c23288bd1012 0xd0c27287f1151a 0xfe434f84f70702) (w 0x230c04885ed119a 0xef462743f991a6 0x88436688d109c2 0x2d4412488cf054e)) (q (w 0xe1c0a2833d067e 0x6b40d58351105a 0x14c429d88c1109a 0x234c46685ed07f2) (w 0x154a048c0911186 0x229c46543bd989a 0x2324467822b08a6 0x1af435d85cb0d1a))))) (q (w 0x154a115c79b133a 0x267425c43f9869e 0x1e643cd822b142e 0x15cc32e886a8973) (w 0xd0c1fc88d10972 0x25cc2fd0e8e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,125730867955240634914242567),(20,109412682498185),(38,16617053857906804222867419894030376966),(42,129660024460957366941220875),(72,76171182081789450343792686),(74,8781650092015765037191),(86,1135041812513890484),(90,60452784991338113027678348),(96,534854176828936409132123234440),(97,121508115734677),(121,1094498417932353582),(122,4827797864400075871018486016131242),(137,20771641895413477735266988153133924386),(167,106115221553213),(177,927821796849270862),(179,66801121396443998319747208),(181,123709957603417),(203,3122240455364105195389349438561857214248787978),(215,1013422079767593006),(218,3514715),(225,10846928735012546469894),(227,1378131176279400466),(228,282282369181081207639739269186),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,69520355895311878990446726),(243,107214464712872),(246,1342097980676988938),(252,614090803816416130059610947782),(257,5111781311226268831380322756681928),(258,5111781311226268831380322756690120),(259,1035927981128999046),(265,127243279689435022388150280),(277,58655714762802032279323722818393604142),(281,14942313105852063088706),(286,1053937981860438154),(291,130870204740245898366631948),(320,13577348635934796931113),(338,16175161566),(342,12027664488512367419398),(350,999919527894007947),(352,1089971177462849682),(357,130870499888155476302905364),(365,71939277553793149130899590),(367,134702322565274),(370,480499473734255572127530993747382554083357),(371,106114818744474),(404,1121502421899804825),(457,914325292021031050),(458,977398780709625990),(462,76171514204269013099806900),(463,12064621030353373036610),(478,616552477061008322829117825070),(479,125903880405126),(480,73148203422957272563310793),(482,73148535482366097423524041),(488,963883583378350214),(489,1035941177416278150),(490,4827783005190632462226236852732098),(491,1035945575865442438),(495,2028461339082406254356239355281442),(505,9187505493132019597506),(508,9187347847351704600622),(510,104576031414278396255133725),(512,12175256455500821782538),(513,12175328513094859710474),(523,981897982156300426),(524,1053955576194228362),(525,1053962173263995018),(544,13872496541112807530521),(548,101167352135815),(552,824256049930616982),(553,15772475614),(558,477897449377724626296975892526),(564,927837188333617169),(566,8855234388183685062800),(568,2974043),(571,139104060408001),(572,15973753051),(573,123709823869144),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(596,1089999759597133854),(597,41875590804632092314949770240880984271),(604,32071378074939266309124674920404156462),(608,8929282601297611768013),(619,1121530462130938039),(627,9187505488733838868674),(628,8855486620552901755047),(636,9187505488733100589209),(641,133604757094517),(672,2515266406971510306941989988876316),(673,1121502422503899182),(678,9335079443522806939842),(680,2170475350252355925755882562535503),(685,9335079443521531822237),(709,869298644347723830),(710,113811266068619),(711,968389382498336903),(713,128658297348290),(714,16242229475),(715,133056612294850),(716,15705358563),(735,614090803816416130059611087046),(744,20106703344301110340738612848971055138),(745,1053937981860438171),(750,114856918926863383057637468),(759,1117024664621465768),(760,1080992019110232232),(761,1117020816129196200),(762,1117024664621220008),(768,13208337187768711700559),(771,1067476821644869837),(797,1135039063399416012),(798,1135039063399415980),(799,1080994218401956012),(800,9298226494919463903404),(801,1135039063399170220),(818,114856845265986776327749692),(829,116560246309013),(830,36574286084332234618626073),(831,133056142303399),(844,2434178864865468816033824912195636),(846,1715922041670615066),(848,1292601820317450300),(850,123706736386201),(854,1135043461982863540),(855,1117027414004367540),(856,1135041812513849524),(857,1135043461982617780),(890,14351864145614343323654),(891,1715937986266988600),(892,14499438098204019736582),(893,14647012050793696149510),(894,14315123789751604543522),(895,14942159955973048975366),(896,15089733908562725388294),(897,15089887040847405711394),(898,37783396497491139636985912),(899,3481969),(900,3547423),(901,1562817797422809148),(902,14499591230488700059682),(903,14647165183078376472610),(904,3350797),(907,3514641),(909,3514649),(910,3547417),(913,3514653),(914,3547421),(915,3383583),(917,12654610566797003505678),(918,1071985915675852942),(919,126034796609696959604080660),(921,3039575),(923,1071970522513064075),(925,32342381650910976496189482),(926,37783211944479808718872593),(927,3350827),(929,11326751267404990971970),(930,80273610948638),(931,477901681503757695258484023342),(932,1801469541252227090),(933,11326598117525976858630),(934,1035908187906162790),(935,1089951383434608754),(936,1080944184179867760),(938,702641815480746012),(942,3547457),(943,1116972981198831736),(944,1139544862318100653),(945,1053922586415644778),(946,136355079839911),(947,1711498158918238300),(948,15052993570294320398402),(949,131406874820783),(950,8265136760399987286172),(952,12212194982943049449538),(956,3481935),(957,136355885244595),(959,9297942706013082640430),(961,1661896989761962044),(963,76171477315282266889027794),(964,12802184519386679918606),(967,1914073277308387342),(969,623996742166823858300951838766),(970,76171477315273469722001586),(975,1080987069697081390),(976,73148793799839022436278411),(978,68915929865480813025755282),(980,3383655),(982,3449191),(983,1135043461982617785),(986,1860046026913366058),(987,3416427),(989,16443154602),(992,123709957603421),(996,20771479616325677961960456857401491490),(997,1094495120404332698),(999,1860050425496748114),(1000,3039591),(1001,3449203),(1006,1544778107864006670),(1009,127008023109834),(1010,1035943925054292115),(1014,8043627190735321923730),(1015,133605831188693),(1017,1094503914685259949),(1018,133605831123122),(1023,1103514963975757970),(1027,8043627190734315208842),(1031,8966171562752638926986),(1045,684627416971264024),(1049,106115020226720),(1061,1053940181017772170),(1065,128657021845651),(1076,8818584094412183552017),(1095,1117027414004408500),(1097,1071980420265492615),(1099,864771402066083904),(1100,16175128798),(1101,810743601982406702),(1102,963869287847886934),(1103,981864992377716826),(1104,1008886590141939808),(1105,7932924206094562181166),(1106,15503966415),(1109,14056711751131564736544),(1111,68009198580250196396597294),(1112,134156727500883),(1113,1135006073687965820),(1115,2089306092920087586909012038434833),(1130,12886392896),(1159,8265123215508995563547),(1160,3121499),(1161,9335079445721964413122),(1163,1715922041670549530),(1164,20106865608529699711243525526577840162),(1168,8523395656836184391697),(1182,14315123807345938333762),(1225,1697910392007360544),(1226,9150621011627119288416),(1227,9150666047626010296409),(1228,783720353071489158),(1229,2941215),(1230,3449209),(1231,3088753),(1232,76473745650164372365574357),(1234,8523395679932775022799),(1235,1544788004676763680),(1236,139101174382762),(1237,13872496542763753201752),(1238,8633945522390900760714),(1239,3088743),(1240,123706736386193),(1241,79172421296158),(1242,2028448957264014187371642338213922),(1243,3481959),(1244,72542670448848202592682128),(1245,1558330689328922698),(1246,98417968562222),(1247,1661887643309064234),(1248,1071978770997665931),(1249,1117024664016781432),(1250,828762948495417479),(1251,828762948696940713),(1252,1896063827473743894),(1253,133603280740522),(1254,1071978770997559367),(1255,129204092256286),(1256,106114684657824),(1257,1094481374092542086),(1258,132504104575136),(1259,136904298954967),(1260,36574175493949131160223792),(1261,309521583996834513706558095408),(1262,71939794188715908004135051),(1263,139104596893867),(1264,123709823869088),(1265,8781695141208057634991),(1266,29319845722928921511723030),(1267,3121505),(1268,3121523),(1269,3514721),(1270,1121520015226888345),(1271,1085473625417785504),(1272,1860035030454681622),(1273,3383643),(1274,2892123),(1275,1134987379708313724),(1276,1139531664957218976),(1277,1076465869292830766),(1278,122060556427459),(1279,16980418780),(1280,3449175),(1281,12765709898993713258522),(1282,3383639),(1283,104576695564619044209549341),(1284,36574286084332233813327894),(1285,1292580927314640918),(1286,819735405792378934),(1288,869298093920985248),(1289,1139516820342284448),(1290,9150593984536427307062),(1291,3416445),(1292,9187573042176412975271),(1293,7896075762191498395694),(1294,7121294492848896786478),(1295,9298028306845622304814),(1296,16980418748),(1297,100616656593031),(1298,12215238702),(1299,1490991),(1300,1491118),(1301,1004406082742042763),(1302,589318098538901358629870739590),(1303,9002794787637979471918),(1304,12214345758),(1305,15973753047),(1306,106115221569709),(1307,133606032556210),(1308,12617924747),(1309,8264911540831501680686),(1310,1071985915743035558),(1311,122060220686486),(1312,1071986469458493615),(1313,14899863727),(1314,1085473625686343855),(1315,114852565094406983399596124),(1316,15973753039),(1317,3416411),(1318,2842967),(1319,1544785255830536218),(1320,31435871735624143372337174),(1321,1035945575462789254),(1322,1044962120432017583),(1323,8781690611216728539278),(1324,7637740267719808303134),(1325,8929088872837496332352),(1326,1085498367852019885),(1327,1573038),(1328,130857387450534),(1329,13208413754460270542886),(1330,783706608773414958),(1331,16309330130),(1332,123709756727509),(1333,1035923583082487942),(1334,1085498363892539559),(1335,8781519474430888452238),(1336,103366375415978),(1337,106115154485418),(1338,16711983288),(1339,101167351906451),(1340,101167351931027),(1341,1085498366644265136),(1342,9150548926544216793134),(1343,9298167939323382202461),(1344,1071985917487980717),(1346,3383659),(1347,3088747),(1348,8781690632659352535175),(1349,1116994424628682904),(1350,3383667),(1351,132507124498541),(1352,1085498364496576681),(1353,7637740255073209688094),(1354,3039601),(1355,1855549573910167608),(1356,1080981567977562198),(1357,1135037413930401964),(1358,8781650092012610896007),(1359,12416622746),(1360,3121529),(1361,2028448957264014187361744988487686),(1362,2028404384168011861222355525255174),(1363,13872496542212319518776),(1364,13872496542762679066649),(1365,1135043453391888414),(1366,3416435),(1367,3088755),(1368,1697920838911410226),(1369,1860050425496748082),(1370,1630414672786972770),(1371,27808651554922487624187926),(1372,1085498367650832559),(1373,13208413754460270772294),(1374,8781650092013684637831),(1375,71939277553780504478728327),(1376,14020088512500852293692),(1377,14020088509751603503133),(1378,1071985919098314891),(1379,1071985919098216587),(1380,1080977166776778769),(1381,8781546492180361756807),(1382,9039913523944877555868),(1383,131947905138705),(1384,9187564044322335940742),(1385,139102986403957),(1386,999920078253867155),(1387,3481963),(1388,1071960626908471438),(1389,932341341543014542),(1390,76473708765686722736128212),(1391,3121511),(1392,869298094457880745),(1393,1139545411738575036),(1394,122060489121946),(1395,2028463814962558657141726528421898),(1396,9298086821201158496334),(1397,139104597278913),(1398,8781695119764224868416),(1399,14020088508102268911676),(1400,11946639403),(1401,299616249518986732073845473305),(1402,15772426447),(1403,123706736386205),(1404,309521584070549423607439925273),(1405,1080969468987310097),(1406,71939609635728220612837422),(1407,8523395679382482272398),(1408,12765709898993713274909),(1409,68917073748282960657318082),(1411,1139531666299707580),(1412,8412710712439907877058),(1413,70125667395848190443806784),(1414,864770300876283968),(1415,1080969473349509184),(1416,74962293218737005958824136),(1417,8412728726839155589314),(1418,16175055055),(1419,164715443065075300034506988143020549177378),(1420,1040449725517127830),(1421,9150449853405299318936),(1422,36574286205929974313451570),(1423,1697914241036337190),(1424,76171514204269013838266580),(1425,1612380482799722594),(1426,8633940980853356912704),(1427,9002983991055238496320),(1428,71939277531271850311139392),(1429,75264635363109006095352008),(1430,1121515066820534441),(1431,8191286724913869807751),(1432,69519986937908557633470598),(1433,1080992019110232241),(1434,76171182144862937689981130),(1435,3039579),(1436,133602945056918),(1437,3122258152041270466782067163442241623631732746),(1438,133602945089690),(1439,284758853980834210783664201807),(1440,106114483306650),(1441,106115221528736),(1442,12618009843415447429145),(1443,869295345343209622),(1444,873790146729861258),(1445,1058467972921286854),(1446,1139544861244612796),(1447,136905573990569),(1449,309521584070549424159477661725),(1450,999919527894032538),(1451,133605831098551),(1452,35063091961364546388115530),(1453,131406740816032),(1454,869298094457725081),(1455,693282995252667918627511648273),(1456,999917328870326343),(1457,1035925232752582790),(1458,579423041886100376785130193090),(1459,8191322758105713991815),(1460,73148203422957272563351750),(1461,13356005721448725102666),(1462,15973703895),(1463,869298094524833945),(1464,29319845736440270149648410),(1466,1139544311555596466),(1467,783705507583762478),(1468,134156727894199),(1470,15772401871),(1471,783705506509873198),(1472,783705507583615022),(1473,1008901981626556462),(1474,869298093987963025),(1475,869295345343209638),(1476,1058467972988493963),(1477,569519823323580325634753282182),(1478,1094503914349478027),(1479,1058466873409683595),(1480,1139516820946133145),(1481,1004416529914708110),(1482,1860035030454779926),(1483,8892402627248079052966),(1484,134156727763127),(1485,1071983720075436198),(1486,139101174317210),(1487,106115221397657),(1488,8523395679932774801543),(1489,58337644449360781039607854),(1490,103365502804107),(1491,129205234016395),(1492,1013416031648415897),(1493,599230989282818150649661333706),(1494,36574175471427834488602680),(1495,103367400792108542938767439),(1496,129205234147482),(1497,11946770493),(1498,129205569691802),(1499,1085473625686343849),(1500,37783396492987540009615416),(1501,3514711),(1502,123709555400864),(1503,579423041886100374585972310154),(1504,1094475876199088174),(1505,40213893506052836089644805057200881858),(1507,133603012305062),(1508,1121502422705299632),(1509,999917878962176135),(1510,37782916796574629366071325),(1511,136905573728345),(1512,569519521424225367597751271618),(1513,623997044472097264001439473880),(1514,76171514204260216671240372),(1515,1139547610493149365),(1516,139103993299117),(1517,616567892894588977933727752392),(1518,139104932823221),(1519,505132735110880798464608911496),(1520,8486331036855090659496),(1521,1089974476131958954),(1522,16980091054),(1523,133056947904739),(1524,247603725590029681966163705866),(1525,100616455241875),(1526,100617461932186),(1527,8781695141208057634985),(1528,1135041812513849533),(1529,1121523865061089449),(1530,1121523315305275561),(1531,123709353738286),(1533,623995835435588178280642674888),(1534,6752314570977768947758),(1535,581901641863140188680963317806),(1536,29319845736440269612777498),(1537,1067475172176052429),(1538,2974049),(1539,133603280740506),(1540,71335294344912791315759259),(1541,1062978718233084003),(1542,106115221553325),(1543,8966153548904489402536),(1544,136904768422005),(1545,1044962122311327951),(1546,599230082514666463382942113997),(1547,1139544861915447469),(1548,1715937986267119704),(1549,1121502422705299616),(1550,8892199937224012578862),(1551,133602072543379),(1552,76171477315273469722026134),(1553,1139543212849717424),(1554,15973703887),(1555,16175030479),(1556,1040450275608486035),(1557,1040449725315375251),(1558,1666466560019677234),(1559,1080994218402029740),(1560,8781650092015966339207),(1561,12618090910408166268950),(1562,12618090910408166268998),(1563,309521584070549424160954048537),(1564,41377130276498258431201094587790213314),(1565,101167352037427),(1566,626472924403049014521387925550),(1567,1089988771796639923),(1568,1139544858761240749),(1569,7121294488450515664942),(1570,170157800514327138535910292746713447022621),(1576,37783211944479808718897181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1346228,get4 s1346228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1346228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233425c8ba30e8d 0x139618b8a248973 0x13de46884e1105a 0x13dc1fc83bd0715) (w 0x1af21dec8cd0972 0x1e6c115899d0cbe 0xbf446988cd0ae6 0xef42a188d10306)) (q (w 0x117446988c30122 0x230c04883bd119a 0x150c468422b91a6 0x1394416822b09c2) (w 0x72a048c8c30122 0x164a115c031019a 0xef611b827b03fe 0x202a1fcc45911b5))) (q (q (w 0x8d419f445d88ca 0x13de22b88da8973 0x202a2a1c4ef0999 0x17b646d855388b6) (w 0x23b232ec45911c1 0x1164405465f8d0a 0x1cc611b83408d3f 0x23aa39ac4e111dd)) (q (w 0x175c3e444f789ee 0x1a3432f47478baa 0x135446e465f8d16 0x1e7604c844a8edf) (w 0x28323d3c09704f1 0x1f6e4728013001e 0x1172453c145067d 0x14cc5b849a3812e)))) (q (q (q (w 0x1f6e00487da941f 0x2896335821b04ed 0x9e2541c09304f5 0xb3c3754b05851e) (w 0x30d42378a4e96a3 0x2dce2b686f2949f 0x2c0a5bdcbab0761 0x1a344764b038942)) (q (w 0x197632e880a9747 0x172454bca05152d 0x1bac4784bab8966 0xee43ee8bae978b) (w 0x145c52684b097f3 0x14bc29b8bc4949b 0x18442168416978b 0x11c428a4c478c2e))) (q (q (w 0x23943ed44718bfe 0xa84192838c8fb7 0x312e15f833c9893 0x16c2626c35f0711) (w 0x81a4d7c6bd135e 0x26744d54c4f8436 0x31560f9827698a7 0x315e1a7834d0fb5)) (q (w 0x316619f80cf0675 0x1f6a2a9c55311d5 0x184a62dc321064a 0xa643344c5d8862) (w 0x31860cf884898bf 0x163a631c46510f5 0x2522c7c3cb165e 0x153429340958796))))) (q (q (q (q (w 0x1b1e5e986c68797 0x2c865908bfb1655 0x2cbe4028acf10f5 0x13325e9c7d10ce5) (w 0x19a25fdc4c70456 0x1f4433a4c65851e 0x26ac55786728fa3 0x9441678368955f)) (q (w 0x31a6178834098cf 0xf4a635c0cb039d 0x133c2648c6d87ca 0x31c64ce86b898df) (w 0x1a22639c45b102d 0xa140e94c7588fa 0x31e62ed8c4e98ef 0x9f263dc1fd05f1))) (q (q (w 0x2a2263ec1cd0396 0xf242e34a898ca6 0x1ba4218855e98ff 0x1e0c3304c818dd6) (w 0x1b3436585c90d16 0x321653a89709907 0xab61c7839f0559 0x16842d18c1312d1)) (q (w 0x321e16986e8873f 0x1332644c29f1819 0x1eaa645c3eb07ce 0x32362d985ff0f6e) (w 0x2d3c16a837f0655 0x1b8c5f8432b8d96 0x13240178c6c969f 0x9643214c6d899e)))) (q (q (q (w 0xb401785c6991f 0x324e24085969923 0x325600b84650ea1 0xf2458c8c930b8d) (w 0x324e28484c89633 0x14a264bc6b10d91 0x326615e84870936 0x18fa64dc52f0a51)) (q (w 0x2a8436c4c9d84aa 0x30c63248c309543 0xea42a58b070795 0x16242fd43cb95ca) (w 0x1bde37b8a46960f 0x2a96036806f1549 0x327e09c80d902b1 0x18fa650c5890ce9))) (q (q (w 0x1bac19d824f0aaa 0x10b430b45558dd2 0x197446d4ca38c22 0x329e22b887a994b) (w 0x15142944ca990ea 0x1852655c5630812 0xdcc4424cad8462 0x32a66548884995f)) (q (w 0x15f42c181610ac1 0x32ce22b88749963 0x328c3088c8f067d 0x26f61ba89bc991f) (w 0xdbc52f89fb04ed 0x1bfc3a04cb586ea 0x243a746ff83da 0xcf23a0c96f001e)))))) (q (q (q (q (q (w 0x2d5c15d84671376 0xa4414580089377 0xa4414587a4996f 0x316c0db8a109973) (w 0xc5c1b9858b11c2 0x284643f80128b17 0x21fc00780090e89 0x1f6c1b98a119422)) (q (w 0xc94190831718b7 0x116c33488ea9977 0x27460db89d0997b 0x240e681cb04ed) (w 0x32ea65fc1e7001e 0x134c5b849d193a2 0x17c62c87449977 0x330613c8277005a))) (q (q (w 0x32a2661cca71109 0xcfc66086570c96 0x195c5b24cc5845a 0x17c5a44cc78de2) (w 0x13da5a4c27904ee 0x8b45a486570c96 0x8b462c837311b2 0x8b4662858b067e)) (q (w 0xc8418b8c5b069e 0x139227bc9d1064a 0x139627b8317144e 0x32dc00780130e89) (w 0xa2c3ed837310fe 0x13941928321062e 0x14dc37688f08643 0xc8451444e58a5e)))) (q (q (q (w 0x31645a44321862e 0x162e0098cbe89ef 0x8b427bc4f7067d 0x21cc43f858b13a3) (w 0x23541b78a30997f 0x28c622d887491ab 0x126c2444cc58136 0x331413e4cc98a36)) (q (w 0x14dc4558aee998b 0x3312455c345033a 0x129c3574cc583f6 0x33363768ccb8dd2) (w 0x22144398cc51459 0x944146828f100a 0x722662ca110492 0x2aac34a845f0c36))) (q (q (w 0x16bc35c866107b2 0x1ea44ce87070b62 0xdec3ab87590eb6 0xd0c1ac8849033a) (w 0x21f443886d1197e 0x7f444085cb03d2 0x2224508822d04ee 0xd6c516419d8512)) (q (w 0xfec48b8aee8393 0x16541d58c208eaf 0x1d5c441861101ea 0x51c06888790a6e) (w 0x96442483410266 0x1d1465f834306b2 0x201404b808f10ea 0x7ec13c8873033a))))) (q (q (q (q (w 0x2844116827703fa 0x96465f40f59116 0x72407a88850cd2 0x9dc17782eb03f6) (w 0x8b443982fd198a 0x2ac435c40f59422 0x221c2548aab033b 0x1d6644482ab0576)) (q (w 0x221a3adcaa10d71 0x1d6c3458aab0d06 0x186c3ac833b0686 0x22242e588831116) (w 0x308622d88049563 0x17c662c7450126 0x21d4374825504ea 0x3346345819c999f))) (q (q (w 0xbac44384a9199e 0x316419f82ab0576 0x172c558835b0676 0x192c3b58881110a) (w 0x3d432886570caa 0x22244378a11045a 0xc4452f82fd10e6 0xc8446a831b063e)) (q (w 0xbec07f88f881eb 0x19d40f483b90556 0x333e2c485af0b5a 0x8d40688009112d) (w 0xaec19d833d045a 0x2414667890916ae 0x974328876b13f6 0x225a667c8f51202)))) (q (q (q (w 0x8d40048cd38026 0x2c9266ac901045a 0x165412a86750c22 0x1ea45468ccf1692) (w 0x16a42e586b90fbe 0x31643d282ab067e 0xaec48488f51202 0x23da592ccd50676)) (q (w 0xa3404d880d08b6 0x2d2413e81c9199f 0xbf459289030caa 0xbac19f831f1216) (w 0x23d44808c590f4a 0xc4418d8cd50676 0x3d41b788d514be 0x24c58641c98642))) (q (q (w 0x9d465a805f112e 0x1e940e4868b1882 0xcec62c833f05d6 0xc6c66a88f51202) (w 0xdbc52f88d50622 0x334a0e4c32101ea 0x32d64808009001e 0x334e325828f1691)) (q (w 0x72462c833f120e 0x297c66a88f506b6 0xc6c07a836f196a 0x72619088d50622) (w 0x2d2413e8ccf1459 0x241c59289030caa 0xbac484868d19a6 0xbf419d833f0576))))))) (q (q (q (q (q (q (w 0x335418f890b11ea 0xc4418d8cb514be 0xc840e4890d11aa 0xbea592c0f506de) (w 0xce2667c1fb01fa 0x2c9266bc27705d6 0xc6c52f8cd518b2 0xdbc19088d50622)) (q (w 0x172c3ad4b2581ea 0x192c6324cd98c36 0x1a3466c890718cb 0x336e1b789031216) (w 0x337634187f50f5d 0x17dc2cc8cdb1212 0x336e1b7890d05fa 0x14dc34589170db5))) (q (q (w 0x34447d8685122f 0x2d241f88595028e 0x24143288a410c22 0xbac1a0813319b6) (w 0xdbc48688f503fa 0x1a345bc890899b7 0x240c4838cd90d16 0x1954325876b120a)) (q (w 0x214466d82770ca2 0xd0c128835904b2 0x32d40e4890d164a 0xdbc47a890b19aa) (w 0xc4418f831b01ea 0xc8417e8a5f11aa 0x726325827681eb 0x145218fc64b0cd5)))) (q (q (q (w 0x1aea190c675166e 0x11644064b259326 0xd04125833c99b7 0x3386069852c99bf) (w 0x338e48183b911f1 0xcea672c465120d 0x85c13b4ce785aa 0x332c5ec4ce9843a)) (q (w 0x16ba665c35b0c5e 0x11bc65d4ceb8f52 0x2b8e57186ae9977 0x8f4218864b0c7d) (w 0x33b64ef86eb0dd2 0x3192677c68d19b1 0x2b6419f4cf18c6a 0x11644614cf3845a))) (q (q (w 0x2dfc45e4cf59012 0xb346734b7f9186 0x87410b827499cf 0x2b8e57186ac99ef) (w 0x200a564c4591591 0x219267cc85f08ca 0x20b267dc5310a66 0x17ca67ec84d0336)) (q (w 0x19243354cff9916 0x340e32a8c6e9a03 0x207a63bc23318ed 0x30142ff4d0588ae) (w 0x301629983fb0ae6 0x341e2968b550831 0xbea3c7c78f0f19 0xc9c0044d0983f6))))) (q (q (q (q (w 0x19446234d0b8646 0x343e32685c49a1b 0xcf2360c6c10cd9 0x12246494d118582) (w 0x3442649c3a70756 0x18342cc4d11953e 0x1bcc19d8cdd0402 0x2562689c2bb1672)) (q (w 0x215e67d88570a76 0x20824accae91269 0x2552574c8250d1a 0x1a3459249558d1a) (w 0x134458e4cfb89c2 0x1f4c33b4b1d88ce 0x191c2cc4d158f16 0x14dc5dc4d178c8a))) (q (q (w 0x213446988d1119e 0x30de26c8c369a33 0x346e29b846f156d 0x19aa68ec69b0dd1) (w 0x269c6194d1f8c8a 0x34863c78514934f 0x164a691c4691011 0x1bcc57a86890ca6)) (q (w 0x349e1a683889a4b 0x18fa694c26b19cd 0x1ba411b8d2b8862 0xb64696cce70dd6) (w 0xe2450e838c9a5f 0x34c614b845c943b 0x34ce41780f51439 0x34d607a838d11a9)))) (q (q (q (w 0xa2c69bcd271421 0x20a407a8d350522 0x34ca69ac8d51452 0x97446a8d3506e6) (w 0xdcc3a24d339452 0x10cc03f4d35941a 0x203203fc16902da 0xa4c14a816999ca)) (q (w 0x10ce11b8d0c82db 0x22c2396c6510e59 0x31cc4b048b18d16 0x34144084c739256) (w 0x2b2663988119592 0x31ce1d383a90ac1 0x29fa682c6191481 0xdcc470485790ae))) (q (q (w 0x343622b8a7f90f6 0x2c92657ccaf11d5 0x221c270819b1556 0x235269cc8891092) (w 0x2c0446f4d3b8716 0x34f61b984670906 0x23b434589d30d0a 0x27cc50b8ac10db6)) (q (w 0x13842b987970f32 0xd0c0068015000e 0x23c429d8d33030a 0xd441b9884f06a6) (w 0xe3269fc8d51a76 0x2e8c35d4d41864e 0x281452587df1a7a 0xdcc23384b30efa)))))) (q (q (q (q (q (w 0x237c2b18ad49747 0x23b269ec52f0a6e 0x1c145dc865f057e 0x3ac26c8ba31a7a) (w 0x274c66e465f86e6 0x2e8e0068015000e 0x19444768cef11d1 0x1dac65788e71746)) (q (w 0x1594379864b0caa 0xe3417e865f11ba 0x213c4778d3f11c2 0x34cc514837311e2) (w 0xd4c1a88343002a 0xd3c1a68c5b1a82 0x220a32fc8d51a76 0x1944657888119b2))) (q (q (w 0x2202677c64b0caa 0x19ac6578cd90b82 0x33a411b88830b2e 0x222c4438aab19de) (w 0x85c43688890606 0x161c2fd4cef8446 0x22043f88a850b82 0x34f630d8cd90db2)) (q (w 0xe542b78c730b09 0x110c240848307a2 0x1c37985c50d0a 0x12042c98ba28903) (w 0x19ac6578d3d0d16 0x9ec11482371106 0xc0c445835119d2 0x88c10b886d1112)))) (q (q (q (w 0x350432f8cef13a6 0xd3c1a9834d18b6 0x34cc69d834311aa 0x5400680071452) (w 0x12043b58ba28903 0x546998a2919de 0x316c6a083530686 0x235469d834f069a)) (q (w 0x120646a838d0cbe 0x120e62580d10d09 0x1fe006814100fd 0x1b5c1f88d051105) (w 0x21e429b8515148e 0x1f7c4f98133028e 0x164e54f87e1142e 0x134426c8bbd10ed))) (q (q (w 0x164c55486bb10f6 0x221c555807f1092 0xb6416b88890906 0xa5c17e83231a52) (w 0x222c15a834d0516 0x197e2328a7e8b27 0x32bc69985930711 0xa4462d834d0532)) (q (w 0x2354240886d0516 0x34ac37545939452 0x312e16c8ba38dd2 0xd3462c8389046e) (w 0x2a1458388e698e7 0x237446d87f11856 0x1394579845b0dae 0x23a431e88df0c36))))) (q (q (q (q (w 0x8a411b8133028e 0x23c43468c59067a 0x1fc476884f06e6 0xb6416b88ef0906) (w 0xd346578d330646 0x164c1b9880b056a 0xa641488c5b18e6 0x235424082970516)) (q (w 0x164c1b98a1d1452 0xa641488c5b18e6 0x28a412e84810516 0x97450e407f91aa) (w 0xad61b988d51452 0x116c46d85671511 0x2372240c9db11ce 0x120426884d9177a))) (q (q (w 0x734474846511c2 0x339c11b823504d2 0xbf446c807f1a66 0x202c13f832311de) (w 0x235414c8caf052e 0x14bc37b44819452 0x1a342c1858109a2 0x120469688f089cb)) (q (w 0x7841b98a290532 0x23541a682b505b2 0xad646a834d0716 0x1d1c475864b0ccd) (w 0x267436e86bd0c32 0x1a5c3cc879b142e 0x14ec59285730d2a 0x238c44888d709c2)))) (q (q (q (w 0x14dc4f088de8903 0x24c2f645938a5e 0x9ec11a81cd0136 0x32bc46c807f19d2) (w 0x315c10b8223063e 0x1bde51488d50716 0x1fdc4ce816b0d79 0x23a42e5859315de)) (q (w 0x1bc432a865111ce 0x213c1a182fd0dee 0x32bc6a088ef06a2 0xe2c62b8223063e) (w 0x12044708a2911aa 0x3504111818511de 0xd0c1a88c57109e 0x34cc51482fd0716))) (q (q (w 0x97450e837311aa 0x12061b988d51452 0x120447883530715 0x316a240c37311aa) (w 0xad4240828b0522 0xe2215ac8d51452 0x21d2240c34d1a5e 0x119422d887b1126)) (q (w 0x1fc454285fd07e2 0x158c2b284848b27 0x159c2988a7e8def 0x116c0da88750a26) (w 0x147c2fd88790f7a 0x3374342858708ce 0x1d1e099888b0c36 0x21dc449c56510f5)))))))) (q (q (q (q (q (q (q (w 0x2122475cc370a62 0x158c0a28a7f0a76 0x221c52388eb10f2 0x222c43686f30e8e) (w 0xb641668a9f1112 0x7342c98d330646 0x8a411a887300fe 0x220c240888b0c36)) (q (w 0x316c1a683891a52 0xa64657828b0522 0x28a446a8297100a 0x2f2c0824481856a) (w 0x120419d45938992 0x316c1a68389059a 0x2354514828b0522 0x12044e7833a8903))) (q (q (w 0xad412e8389059a 0xa2c1488c5b069a 0x2a0a240c8d51452 0x8d40e68a1103e2) (w 0x72a3a3c873045a 0x9e413b8093011e 0x21e23a3c8730e8e 0x23ae297853713c2)) (q (w 0x2a142fd858719b9 0x186c4758aef0fe2 0x8a411b83311106 0x28c24e7c88b0686) (w 0x273c13b8a1d8cae 0x273e10b846510f6 0x2a0e049808f0e89 0x1dac66e833119ee)))) (q (q (q (w 0x32bc4e788050e8e 0x35041118cef063e 0xd4c1a68a111092 0xe341a1834f06a2) (w 0xad443984810716 0x28a469988d500fe 0x1641b4833e80ff 0x9d410c80af00ee)) (q (w 0xa4c0ed81dd011e 0x7c4049827480ef 0xe3403b40af8526 0x1de05782930e8a) (w 0x1206015803104f5 0xbe417a8c6b0de2 0xa541478a10939f 0x76c0f08cbe960f))) (q (q (w 0x30ae12c82550ca2 0x51c342891710f1 0x2d2406888491116 0x9441ac835b0266) (w 0xaec19d83410686 0xfac274491790e6 0x1b3261bc6c90d96 0x1ac425183a909d2)) (q (w 0x109c1ef4c73986e 0x1b5c122820f058e 0x1f22107c6610db2 0x916186830709c6) (w 0xbd21efc5af1101 0x2c1c16987bb04ce 0x33be1bb88d514be 0xb743dd80650679))))) (q (q (q (q (w 0x7f45154d0585a6 0x93c12a82769a53 0x172c3304d2b8de2 0x229e1ae88a69a5b) (w 0x150a699c353070d 0x191c2f945438aca 0x1ba269dc6690cda 0x235269ec6a906ae)) (q (w 0x128436583230626 0x5342b8850b0abe 0x339c2e98a9e9a7f 0x350e335864b0d92) (w 0x212469f891310f5 0x17942a6855b10f2 0x1aa443f88731a86 0x34f43138bdd0862))) (q (q (w 0x2f5c19188d497bb 0x2f7433186a90d92 0xc7446a4bd79a7a 0x11644024bdd864e) (w 0xc9c6994d3d90ea 0x350e2f3866a9a7f 0x35162f38bdd0d91 0x297c32582950cd5)) (q (w 0x34ca6a3c3770bce 0x1b0c6a3886f0546 0x131c43b4d459a8a 0x35145ee86cc9a8f) (w 0x2f5e5eb8a110bce 0x52a5eec5671629 0xcec19e80650906 0x33b455c4d45856e)))) (q (q (q (w 0xcec19e8065047a 0x28a255cc6e90c4e 0xb3615782cd148a 0x221a6a4c3571572) (w 0x32ec2338d4b8d0e 0x12a44404d4d96e2 0x21e428c86f29a9f 0x2a142fd85871a9a)) (q (w 0x13640d385730f2e 0x353609988830a5e 0x52c13380c905f5 0x21ec5a685590cd6) (w 0xcf411482351a9a 0x235432582af0676 0x189c6a4886f14be 0xd5c37586e90c32))) (q (q (w 0x20a45eb888910ee 0xa6c0dd85829a93 0x156433585651572 0x1bac43f88731626) (w 0x194676823d0c66 0x1ba4313833b067a 0x35461fd85149a9b 0x14644f9887510f2)) (q (w 0x15cc37987970ada 0x4cc297886f034e 0x353443d84e11572 0xcec19e806519da) (w 0x1bac4148bd71112 0xd5c37486271106 0x5142934ab99a92 0x2f4e5e985ac9a93)))))) (q (q (q (q (q (w 0x35361a281451091 0x1b1411183eb0be9 0x19f626c867c8d8b 0x28a26a9c2bb1451) (w 0x30526aac6f30caa 0x275c1f984f50576 0xc34436888905ee 0x48407382fd0602)) (q (w 0x19843e6871d0236 0xd1c3818039050e 0x21fc43981570692 0x60c2be84d110ce) (w 0x14dc43c81b71052 0x212429e84630ed2 0x21f421388710362 0x6e4402845b10ea))) (q (q (w 0xfca6abc52f0b02 0x7f44eb84fb07aa 0xc1c436888905f2 0x48407382fd05fe) (w 0x1c0c32b80db0236 0xa1414380a710d6 0x1c7438386610506 0x355c36c87fd0ff2)) (q (w 0x116c43c876910ea 0x201429b853d08c6 0x6dc0dc88491052 0x160426881830362) (w 0x21fc43984270afa 0x14bc43e887110ce 0x1da401d8120814f 0xa1c1c3870305fa)))) (q (q (q (w 0xe44da411b84fe 0x48410880a687ab 0x55436a86d30e3a 0x14dc43c856302ae) (w 0x229444040a78072 0x116c43a86610b9e 0x1b5444280a70f9a 0x29e29b88790ac6)) (q (w 0x1da20aac1b70b01 0x29c108c70308c6 0x21e42b181551052 0x14fc29e8349068e) (w 0x21f443888670a6e 0x29e268852f110a 0x22220aacb93088d 0x111e26884d30d9a))) (q (q (w 0x2cc0d6805b0101 0x2de1d383e9016e 0x173e14e82211421 0xbd2439c3191819) (w 0x194c2f849b58632 0x29f44614b938c92 0x23bc26c882e94fb 0x356618c86cc9aaf)) (q (w 0x356e26984d91071 0x356c42284d512c9 0x24ec27088369ab7 0x357618a838c906f) (w 0x13644854d5f8522 0x356c41b89469ac3 0x358e5188884906f 0xf9c1d84d658cae))))) (q (q (q (q (w 0x29a428d8545098e 0x295a534c5630afa 0x116c4424a578caa 0x35a625485ae9acf) (w 0x1b626b5c1010e89 0xf9c5e84d6d93d2 0x2b7c2d74bd1898e 0x35be3d585ae95bf)) (q (w 0xe1a6b8c5990d11 0x21d26b9c28b06ca 0x9da5b9c45716e6 0x1d5c4424d7580c2) (w 0x194432588751106 0x19443794d778cae 0x35ee22c88749af3 0x21da6bec1b31365))) (q (q (w 0xd7c5084d7f81fe 0x8e44ee4d8186c6 0x27766ba827a8473 0x35d6151829f1421) (w 0x360e19383231421 0x11bc61987330cf1 0x88410d827a9b0b 0xe9c20d844a9b0f)) (q (w 0x172c3e4875a9b13 0x36361b988829b17 0xc3c2c5822d19ad 0x20da66bc387062a) (w 0x162a6c7c4d10d9a 0x36462d0859903e6 0xcf419f823518d5 0x365632a86f29b27)))) (q (q (q (w 0x365e297852710ad 0x1daa2cbc39b0b2d 0xe64115476b8736 0x2d3e2538b4e8457) (w 0xe4a664c0d11991 0x1694320405d80ba 0x13a62d184e88727 0x2bfa320c6511481)) (q (w 0x6cc6244a418ada 0x26962b689a495ff 0x1e9204ac56d0129 0x15ac5be47a58026) (w 0x315632a8c549893 0x342263fc65318fd 0x16843d04d098206 0xf062b683c08f43))) (q (q (w 0x340a2c7c56d0b1d 0x7846654d038de2 0x8e632882389997 0x1e1a5b2c9fd16c9) (w 0xebc4d0478794ce 0x1a662cf86989343 0xf2a37fc1c50dfd 0x29d461b43cb875e)) (q (w 0x30de3288cc694cf 0xef23e4c59d0f91 0x193c25543bd8ed6 0x44e2ce81128957) (w 0x17422cec0151631 0x192c37945d18b36 0x2f0e4fe8bc29633 0x30e25bdc56316f5))))))) (q (q (q (q (q (q (w 0x1c0854c3989ea 0x1a420b41098212 0x2d2a085c60f0c22 0x79c3d24b4b8ad6) (w 0xf0627883c08f4b 0x120a663c6571a05 0x191452e4483857e 0xb3616782cc94bb)) (q (w 0xef261ec2991879 0x15ac25543bd8016 0xa2614488aa8957 0x30e2455c23717fd) (w 0x93c31f4bff8ac6 0x71c028874a9873 0x144405f80ef058a 0x30cc33c86730a26))) (q (q (w 0x22a077c58908de 0x60400d86fb0e2a 0x135407580a1096a 0x224446b882f037a) (w 0x281439385710306 0x1aca00dca2710da 0x3032045c353069a 0x147420d42c59516)) (q (w 0x1acc34146fb80ce 0xac5b346b38fea 0x1c9e14d866a8e2b 0x154a3a5c46f141d) (w 0x226a2a9c2970532 0x19a42d182590b16 0x19245bf4b678cd6 0x27ac2b94d038c96)))) (q (q (q (w 0xc3c1b083869b33 0x2a8655086b69b37 0x162c6cec30f070d 0xc54187858a9b3f) (w 0x368e1f984d69b43 0x36962b2810705ed 0x42a6d3c3a71535 0x2a8a085c3ad0b4a)) (q (w 0xc3c44d4da988e6 0x16943334dab862a 0xf4c2664dad8b46 0x36c612c8c649b5f) (w 0xbe26d9c64b0cd1 0x369c2f94db58056 0x36d406587449b4f 0x299a6dbc2f905ea))) (q (q (w 0x348c4664db983fa 0x36ee0fb8a669a47 0x30826dec4bb020d 0x21d43a28dbf811e) (w 0x21ec0dc8c209b83 0x37160328b489b87 0x2e6e2e08b9b0be9 0x9ea6b1cd631009)) (q (w 0x116c4974db79b6e 0x116c4114dc79036 0x11944ae4dc9926e 0x2a5c25a481b9036) (w 0x372e1dc85cb152f 0x41a6e1c4571b85 0x172c4c84dcd8056 0x370c43a4dcf92fa))))) (q (q (q (q (w 0x374e29388789ba3 0x44c330845f18ed 0x1f0c3ef89ab0d2a 0x159c5214c778b96) (w 0x375e2b588789bab 0x5720e1c7390385 0x14cc6004739954a 0x29362378a4c9803)) (q (w 0x376604d80990e89 0x2a7632b809b1539 0x376e36482d305ed 0xecc1dc8a551101) (w 0x172c36488889bbb 0x328c3214ddf8b92 0x172c4c64ca38c22 0x4c63e4de192f2))) (q (q (w 0x79c65b800f18fb 0x1d326f1c28b0522 0xa2c65b800f0026 0x240c1878de58522) (w 0x4c3af4de792d2 0x37a64b88009001e 0x874145830f0632 0x37b61fd85169bd7)) (q (w 0x37be4a2868d1291 0x32fa6f8c3fb0bfd 0xa64187837f062a 0xcc41794df38c96) (w 0xd342c581ef0392 0x36b46f98a45181a 0x27a6fac64b0532 0x37de00381b917ba)))) (q (q (q (w 0x31c2fd86870951 0x13443f8812d150a 0xeac5e686dd0116 0xd0c33482050c32) (w 0x17a42f383310452 0x8dc2cc8883044a 0xc7c2ef88810392 0x36b41a68c0d0b16)) (q (w 0x34cc445853b0c96 0x29141a888490532 0xd440c18097037a 0x27745228df714fe) (w 0x37d414c864b04f6 0x138430c8bcc8d0f 0x27c0d988290cd2 0x1c6fb8a7f0d0e))) (q (q (w 0x222c1a18df50306 0x277413d83511092 0x34cc18f85e71112 0x29141a68c0d0b16) (w 0x1a1e32582991b5a 0x1d6c55586b3110d 0x6dc4148303151e 0x201443a845914fe)) (q (w 0x222434387471bb2 0x17242f385df0b32 0x9ec18f82370662 0xd0c6fa886d0392) (w 0x30342c58d331116 0xa646d68a45069a 0xd342c58a6d0c96 0xa646d68a45181a)))))) (q (q (q (q (q (w 0x330419f46878c96 0x215c69c4cc1846e 0x2a7c2418141028e 0x19ac1118cbf05b2) (w 0xbf462c822d1b06 0xa6432580f51052 0x4411a84f69bf3 0x192c14c8df90e8a)) (q (w 0x16340478d3c9bf3 0x2a2c63c81c89bf7 0x13845924c79845a 0x31e663c866a9bfb) (w 0x37e653f837f1bf1 0x1c1168cd3067d 0x51443c4dff8016 0x15cc29d85311092))) (q (q (w 0x1af454f87e913d6 0x172411184e1197e 0x37fc6c1866b1112 0xbf40c1888b1bf2) (w 0x192c1bf80f51052 0x1af26fcca7f0532 0x172429789939326 0xbf416c8ab90dd6)) (q (w 0x380607a882909c2 0x3802701c64b1521 0x22247018cbf059a 0x60c32582991b06) (w 0x38066fc8a7f06fe 0x3804701c6350cd1 0x37e632582991bf2 0x31e2700c49d0991)))) (q (q (q (w 0x317a63cc64b1bfe 0x11e443c4c5f8c96 0x2a142fe83fb1c0b 0x221c55586b90fbe) (w 0x3652703c6191112 0x21d26a2cd450ac6 0x17cc6a28e0717ba 0x8a462f8a9b074e)) (q (w 0x88c2c582d919ce 0xbf46d6866b0b92 0x6c43258cc11106 0xdfc6fc8c791b06) (w 0x1a1c14c8df501ea 0x1bac2bb86f297bb 0x36b4111858b05b2 0x317e1bf864b0532))) (q (q (w 0x37e463c864b0cd6 0xa646fa80f506fe 0x3682343cbdd0d0e 0x36b403f838d13aa) (w 0x52a5eec64b0532 0x28cc0844c798192 0x37e432580f50d0e 0x2892660cbdd1be6)) (q (w 0x1acc69c4a258c96 0x37dc1818a7f0a76 0x361c2ef88890b32 0x289411b866b1a86) (w 0x222c325800d0196 0x30341a68a111a66 0x29141a888490532 0x1a1c414886d1982))))) (q (q (q (q (w 0x35ec53f4d4597ba 0x1d1c0db858d100a 0x29141a681051a6a 0x2f7434384811982) (w 0x352a6f9c2990c96 0x134c628868b1556 0x350c2ef88890b32 0x8dc53f88770cd6)) (q (w 0x351451281b701f6 0x192c6f980cb019a 0xd0c5ee86870306 0xd345088d331116) (w 0xd444248299181a 0xbd2343ccc1148a 0x1a1c0f781c90662 0x2914606834d1422))) (q (q (w 0xbd2343c2991982 0xd3c1a6801303de 0xa646d68cd706fe 0x289606580c90c96) (w 0x291462b8df71b0d 0xcf25eec00d0c96 0x19ac5ee8cc186fe 0x1a1c1b9864b0532)) (q (w 0x335e51280cb0192 0x23c42f38a151799 0x2914699834318ae 0x238414c80f501f6) (w 0x179c39a8bcc81f7 0x34cc1a18c5711e2 0x330439ac299148a 0x19a430c80fb105e)))) (q (q (q (w 0x213c66b88e10cd6 0xa64325868706e6 0x28940c180cb0192 0x3ee06580c905ce) (w 0xe2c15a8db11b41 0x192c14c8dad071a 0xbbc11681c8856b 0xa643258dad1b42)) (q (w 0xb9c6d88a4485cf 0x1261f68048944b 0x179c2ef83a30409 0xc7c11b81d50bd2) (w 0x162c0f781c913ba 0x29145128d33069a 0x192c2408dad05ce 0x1a1c15a80fb0532))) (q (q (w 0x6cc0db8ca4840b 0x81450681050b1a 0x192c14c848101f6 0x3ee34382b506e6) (w 0x1992082c58d07f1 0x6ac427853b0c96 0x29141a18d3311e2 0xad40db88e101ea)) (q (w 0x81614c868706e6 0xec4601813711bd 0x31c06f856d02b2 0x179c0968a1501ae) (w 0x19a446d82250bd2 0x15cc26884590cd6 0x1ff43fd872513d6 0x36b469a8015040a))))))))) (q (q (q (q (q (q (q (q (w 0x14ec08280fb0c96 0x34cc47881ab109e 0x3d4522834318ae 0x6cc40581b711c2) (w 0x1a1c1b982b50306 0x26c1fc40c78532 0x315c06381f104f6 0x6dc522880b11c2)) (q (w 0x192c14c80f50366 0x31e3438373056a 0x237c06bc5630a51 0x80c3f889f307fa) (w 0x23a430c83930dba 0x36b4334837311e2 0x14a206fc37311b6 0x14dc46f85630406))) (q (q (w 0x17a42ef80df0a5e 0x23c46a1884f037a 0xd4c1a88335044e 0xad46d6834306fe) (w 0x72411b81db018e 0x1a1c1b982990c96 0x4165488a4481bf 0x26c011809301be)) (q (w 0x192c14c81f104f6 0x2d343038a9a8047 0x159454f814b0cd2 0x142688d5711ba) (w 0x37e19682d9000e 0x23a41fd847911bd 0x17f430c8cbc8407 0x1af43ef8a850406)))) (q (q (q (w 0x116453f81b101be 0x23a4405831f0b92 0x9ec11482370126 0x23bc17e82b50392) (w 0xa646d68dff1a16 0x315c52280c70c96 0x37e34383730046 0x17cc1d38c5f1535)) (q (w 0x80e32582990cd2 0x291432582990cd6 0x17cc1d38bde840b 0x1a7a112c1bd0cd6) (w 0x8144708225035a 0xb40138279046e 0x1415a80df03fe 0xa646d68dff1a16))) (q (q (w 0x315c52280c70c96 0x9e34383730046 0x30c40aa856b0835 0x19ac00285f3074e) (w 0x9e40ff8035046e 0x9c46d809b04f6 0x315c5228dff1a16 0x192c14c8dad0046)) (q (w 0x202011c68706e6 0x25c0594027886a 0x9ec3b2844c8103 0x4cc23380d481bf) (w 0x1c2450281810966 0x3ac35e87eb0fbe 0x9bc2ce88dd1aae 0x80c2b380df0106))))) (q (q (q (q (w 0x1240138081037a 0x60c33586690b92 0x31c41780fb056a 0x23bc17e82d7059a) (w 0xa646d680130646 0x8c11a8d350c96 0xdcc62b8a45045a 0x50419e40278d0e)) (q (w 0x4c16680270093 0x192c14c8dad18ae 0x34d4116868706e6 0x412013c023046a) (w 0x206325829906a2 0x186439a8bdd14fd 0x213c33586690446 0x192c14c80270102))) (q (q (w 0x31c41782b50306 0x8d469a868706e6 0x2f1457940278046 0x51c2b288df11ba) (w 0x23b454f86f30266 0x291416c88ef0906 0x81c62b80130bb6 0x6e404f827b1b0e)) (q (w 0xad432582991b5a 0x8c69a80c7105e 0xff2040c68706e6 0x51c4f988df178a) (w 0x138435e8a9f0fbe 0x4c16c832311de 0xdcc17e837f0446 0x2a3c39a40d58b92)))) (q (q (q (w 0x36b404088e101aa 0xad40c1864b0532 0x8c69a80c7105e 0x1a1c1b9884f11b6) (w 0x192c14c866b0103 0x9c11a822d11d2 0x197206ac68706e6 0x236c06a81ad0362)) (q (w 0x1a1c1b982b5004e 0x35602f833e804f 0xd4406a8c591a69 0xa6432582790046) (w 0x25c52481bc81bf 0x29b462b41058c96 0x1a1c101c37301aa 0x192c01382790392))) (q (q (w 0x176c16242058532 0x8143358081189e 0x72413c80df020a 0x192c14c88e9004e) (w 0x31c34382b506e6 0x86c62b40278046 0x20669a866b18b2 0x192c13c82030391)) (q (w 0x1a1c01382370532 0x9c11b81c90102 0xdcc32582990046 0xd345b340238d0e) (w 0x192c14c802784ba 0x36841d08a2c8103 0x2045e48a450be6 0x7bc32582991b5a)))))) (q (q (q (q (q (w 0x72433581fd03f6 0x20614c864b0046 0x31e1a7834d0b15 0xbca06fc2eb0675) (w 0x291419880c703de 0x36b4040822d1b42 0x8c07d864b0532 0x3ee14f88728103)) (q (w 0x356436484a317e1 0xa8c69f85e71792 0x29d416682bb0f4a 0x20451480fb0632) (w 0x2d5c4298dbc820b 0x1ac43358d170c8a 0x356436484a3024e 0xd3418c8d33071a))) (q (q (w 0xdd444d42039792 0xa8c07d82059aea 0xbd40188ad10406 0x28a418c810505ee) (w 0x32419e42258102 0x41c25e86f2856b 0xe2409382b5058b 0x29ac3238225069a)) (q (w 0x2b446ac82030546 0x41417b82f50062 0x4160408a290632 0x22ac101c3750e89) (w 0x28a41878a730476 0x29cc2e9833c844b 0x299216bc34d03c2 0x89416b42038406)))) (q (q (q (w 0xc40ee8a6b020e 0xc3c17b82b505ea 0x204166834d1452 0x22fc09b8cba844b) (w 0x2344460884d1186 0xb82173c375119e 0x80c11281231a0a 0xbdc17a82b50062)) (q (w 0xc3c1a68389059a 0x21ea091c0811452 0x2dfc1ba88051af6 0xbf460e8386844b) (w 0x28bc270868d164a 0x234446088c311a6 0xb3635688cf105a 0x138429882fd1649))) (q (q (w 0x21e443d83871556 0x221c44588291112 0x20416683751aea 0x3332166c123020a) (w 0x48c08282cd0c4e 0xe4e3138476863f 0x241d0c2a315c1 0x80c1c986b30b42)) (q (w 0xcf411881610282 0x2e9c18f82bb0676 0x41451483510356 0xc7e0c180810246) (w 0x52c0648b470025 0x303a1c9c2310476 0xe041bf82f514da 0x16842c883930676))))) (q (q (q (q (w 0x41451482bb0d66 0xc7c32280810246 0xfe607f82f68727 0x20414f82a30409) (w 0x4c10142058246 0xbe220dc009001e 0x2f0417344359146 0x16465148375086a)) (q (w 0x31442708a231051 0x21ec5e388871556 0x164444588891092 0x215c514820303ea) (w 0x134c6bf88288b23 0x221c5558c5109c2 0x222c444884910f6 0x174e2708c508b3b))) (q (q (w 0x234c07f868d105a 0x26f4468884d1186 0xbd42ce837505ce 0x177e42b8a2905f2) (w 0x2e322f9c64514da 0x41451485f30726 0xe1c1a1831f0306 0x8146d68c0d0836)) (q (w 0x17ce04081230c8a 0x307c10d86090ccd 0xae43598393178e 0x303420d85f30b22) (w 0xd0c09186451b5a 0x60c18f8205070e 0x18260408a29020a 0x28a408082e70b39)))) (q (q (q (w 0xae430482f710ae 0xd0c20d85f30b22 0x2045148387181a 0x8146d68123020a) (w 0xb9e18f81830c8a 0xb3420d83931769 0xb9c07a837f062a 0x36b404081231452)) (q (w 0x308c0c18645040a 0x52a173c645040a 0x297420d431f8f42 0x2040918a29062a) (w 0xe4e32282051b5a 0x30622c8c6450cd1 0x14dc5558ac109b2 0x2124443882910ee))) (q (q (w 0xdd4445888910f2 0x19ac2e485e9035e 0x6c408285910c52 0xe1c1a18d330d4a) (w 0x36b41c98c0d0836 0xb9c5198123040a 0x2f1a173c0810c8a 0x303420d82e714da)) (q (w 0x48c0408a290726 0xb9e32282051b5a 0xe344ea83150835 0x28a43228dad05ce) (w 0xb9e10281230102 0x36ac1c9c3751421 0xe344ea83150b23 0x81409180811452))))))) (q (q (q (q (q (q (w 0x2042c88a288be7 0x2bcc4de45918246 0x15f42b2833b117e 0x15840d7853714f6) (w 0x93c31a863711a6 0x2fdc42681370cd2 0x18261ba88c10362 0x234c3f485311b31)) (q (w 0x19a42e486350d7a 0x26f419d46278cd6 0x230c27086268c53 0xdfc17e81830c12) (w 0xdd441688c111a2 0x2b74166460981ea 0x27cc0d689bb0abe 0x1af422c87df1012))) (q (q (w 0x34ec2e483a70752 0xbf40c18a290cda 0x138468b81e306fe 0xfec46180f5105a) (w 0xb9c4658649117a 0x8142f985910c12 0x2041ba88d11182 0xaec1664627820a)) (q (w 0x189c12786350676 0xdfc07a81831452 0x189e04085f30b22 0x2c4c32ecaf3117d) (w 0x234c65889bd0a6e 0x18d431b8b410676 0x22ec5fb86f1049e 0xdd4460813703c6)))) (q (q (q (w 0x1e2c3458c708ccb 0x14bc2b083fd0dd2 0x17241d383eb0afa 0x2134332866d1a76) (w 0x22f431381b117ee 0x20b430486f10c92 0xdd446888cb1182 0xb9c10281050102)) (q (w 0x17cc1bf80f505fa 0x8bc0a546098b22 0x189e19e833b10a6 0x2b8c68b82bb16ae) (w 0x3372332c6e91c06 0x8a423846878576 0x11c619e833b0266 0x11c41768cff0cd9))) (q (q (w 0x2aac5ac846f10ee 0xfec34384a9110e 0x192432388751102 0x19a444186f11a2e) (w 0x28a4332888b0a6e 0x21d2238c84910f2 0x1ae41fd85c91a02 0x1fdc4f9899d0a2a)) (q (w 0x221c55586d70fe2 0x2d0419d81330576 0x93c31a888b0a6e 0x6c442484710c32) (w 0xbf410281231452 0x2042c885f306fe 0x41444482e71106 0x1a12238c60910f2))))) (q (q (q (q (w 0x2dc2313c2bb0c4e 0x1a1419e84670266 0x1a2c3b082cd0576 0x60c0408a29164a) (w 0x18d437642cd8be6 0xb3429785311116 0x222443d84e110f2 0x18242388829020a)) (q (w 0xbf407a837f0b22 0xe4c44d42cd8be6 0x2041668c0d0727 0x2c52166c2050246) (w 0x22f423788bf0ada 0x1fc44f98a071602 0x14dc1ba868d0db6 0x1acc0fb859888e3))) (q (q (w 0x26f4332cbc70c13 0x234c4268471119e 0xdd446888cb1182 0xaec3324471862a) (w 0x17fc0998af08ccb 0x19d41fd82ab0a2a 0x220432484a910ea 0x220c10d81f70cd6)) (q (w 0x159444c4649910e 0x11bc25488771102 0xbd415586770cea 0x1fc45468a290bbe) (w 0x14dc4438aab0db6 0x1924445884910f2 0x1fc44f98a85151a 0x19944438aab0db6)))) (q (q (q (w 0x21e444588490a6e 0x34cc1a1835108e2 0xb9c1668315070e 0x48c08280811452) (w 0xb362f98183040a 0x2a34173cc3b0ce9 0x221c5558a290fe2 0xc1c06d82ca88e3)) (q (w 0x21d422a823303a6 0x1f6417a8b150556 0x158c414880505ce 0x14f443d86a50372) (w 0x1b6c310861f0a76 0x2aac25484710db2 0x222c42488871102 0x219c43e88831112))) (q (q (w 0xb340828a2910e2 0xe1c1a883431a66 0xb2e04085f3040a 0x149c2be84bb090d) (w 0x14ec461856317ee 0x2a343f886db0a5e 0xaac15c83330cea 0x233c1a182f505f2)) (q (w 0x233c464868d0b12 0x234446588d3109a 0x41451482cb06ea 0xe1c1a88d33059a) (w 0xb2e1048081040a 0x165c1658647172d 0x119c3e787f08597 0x186454d8c030db2)))))) (q (q (q (q (q (w 0x1a342c482e78cda 0x232c46988cf1192 0x11c633586f111a2 0x220455584a905cd) (w 0x11c41ba888b110e 0x86c0fb866b0de2 0xb340828a290596 0xe1c1a18c0d1a66)) (q (w 0x2322165c081040a 0x234a173c88106ea 0x21ea238c88b06ea 0x136426988290d4a) (w 0x172430c8aa08bbf 0x2aac2ef866b0cd2 0xdd4444888710ee 0x17cc1c38343020a))) (q (q (w 0x2db41028d3308e2 0x20416682cb0c8a 0x6bc2f4866a8c3f 0x3142260c6450982) (w 0x1a3426088c314fa 0x187c468884d119e 0x414165864516da 0xd441a182cd0306)) (q (w 0x34cc23885f3070e 0x347a165c081040a 0xb2c5e386650436 0x34cc09181051452) (w 0x30341c98081040a 0xb2e10281230102 0x1a1c5ab851b0dd9 0xcec12786691a2e)))) (q (q (q (w 0x2122260c2bb067a 0x116429d8805035a 0xbf42388aab164a 0x3d4414888909c2) (w 0xc542c884c1110e 0x60c16682cb06fe 0x28a408282050be6 0x2b8c3b045e98102)) (q (w 0x309c43a461f8c6a 0x48c260861f0bd2 0x17cc1bf82cd040a 0x20451483150b22) (w 0xcea091c2cb020a 0xd1c2e844c1849e 0x1aec36c83f509ba 0x2b5c3ef87f10bf2))) (q (q (w 0x2aac33a87d5151a 0xaec3ac88870952 0x1864127833b0556 0x22244338871047e) (w 0x172433643f59106 0xfd419d85d18eb2 0xb9c58a887508e2 0x8142b1889914ba)) (q (w 0x48c43d81b11092 0xc542c880f51052 0xb2c17e85f306fe 0x2045148105059a) (w 0x21dc3d486008bd3 0xfac35c8a690fbe 0x2c3368d3b0b92 0x174419e81470406))))) (q (q (q (q (w 0x12a455585e9045e 0x11c41fa8687110e 0x20a444481e305fa 0x16640d8884901ea) (w 0x2264173810514ba 0x16442b18b1510ea 0xb34165837f062a 0x21ec0408a29040a)) (q (w 0xfd62f983750246 0xfd431a85470dd9 0xb341ba812310f6 0xc542c885f306fe) (w 0x48e0408a290596 0xee42338bd1117d 0x1ea454685ad0ce6 0x162434686b90fbe))) (q (q (w 0x151c2388687119e 0x232c2e483eb0afa 0xb9c45e866d1a76 0x226458a8a5d0b32) (w 0xbf416682050ac6 0x28a416583150b22 0x20409188d11176 0x140c59243f5820a)) (q (w 0x226429d851f0a07 0x5141188599109a 0xaec19e833b19ba 0x20b446884e105fa) (w 0x6b468145d181ea 0x2c9429d8669109a 0x11c42e888cf0d1a 0xbf41668183040a)))) (q (q (q (w 0xc542c885f306fe 0xfd446184e11452 0x48c416810511a2 0x81616580f50102) (w 0x1746297868b1649 0x138410286ed0ec2 0xbf40c183f51186 0xc542c885f306fe)) (q (w 0x20b408288d11452 0xb2c07a80810246 0x138429d8b24840b 0x3a402986fe87eb) (w 0x2b5c0c085fb0bf2 0x19d43ec87d50e12 0xb9c45e85890112 0x158c4048899162a))) (q (q (w 0x641fa88c30372 0x26f4101884d0d1a 0x4cc0a281490556 0xcec62c88cb08e2) (w 0x93c31586351682 0x234441682050c32 0x8fc091886b1172 0x3d41bf83150b22)) (q (w 0x60c16682cb05fa 0x20451481050be6 0x181c58e8c028103 0x193c23440e98ac6) (w 0x158c37980e90c76 0x134435d4105919a 0x1fdc2b284c9133a 0x14dc57986d7117e)))))))) (q (q (q (q (q (q (w 0xbb408288c10912 0xcec62c81330556 0x21ac23880811682 0x6c4426834f17ee) (w 0x186433781b91012 0x4165148dab049e 0x291c1f88cad1195 0x1f844f98a170a2a)) (q (w 0xb9c2e586b90fbe 0x159437988690b2a 0x14dc09b8af3117e 0x1852091c86b0cde) (w 0x193403e85950812 0x2ed4379825b0292 0x2322102c34f0462 0x1ae42e586f310d2))) (q (q (w 0x2c5a165c7f7133a 0x102635d86b909c6 0x48433083e307a9 0x1c1c2be84d10236) (w 0x10243f587e70e3a 0x14f429f834702ae 0xb2c36b86d90a5e 0x158c10288cb0c36)) (q (w 0x19bc08281231182 0x22342388081119a 0xd3c11f88b9118a 0x21341c18a291b56) (w 0x4160dc88090362 0x17ec26c89c90f71 0x11f430d80e7117e 0x189c4658a651a26)))) (q (q (q (w 0x8c411785870dee 0x337423380d10452 0x26f4342833d0676 0x6c4082811b919e) (w 0x21ac2388081119a 0xd3c35a8bf70f5e 0x2d6a082ca291b56 0x139446586150a3a)) (q (w 0x2c4a090c5630de6 0x5cc2b284c90aae 0x48c237884d117e 0x119c2c381211182) (w 0x26f407186770cea 0xcec62c82ab05da 0x21ac04088cd1682 0x43c5fb88bb118e))) (q (q (w 0x9541298249061e 0xd3c1c5829d1012 0x1f7c5468a291b56 0x13645de88be8243) (w 0x41409086bb09a2 0x2784460410588e2 0x4865dc8d190a5e 0x8545e388cf02d6)) (q (w 0x9441a683511136 0x28a41c683890686 0xbda091c6b508e2 0x10d445181f517fa) (w 0x21409a818082e7 0x5cc45f80eb032e 0x186c46088cb1712 0x226c29785370a7e))))) (q (q (q (q (w 0xd0c1a687050db2 0x1c2445c88c5111a 0x1f8450b87eb0e3a 0x55c36c41358d76) (w 0xf7406d87c90dae 0x12cc08f811d08d6 0x2cea102c0eb096a 0x10d417c804b01ce)) (q (w 0x2f1c4678205117e 0xe1c1538209042a 0x231444688cd026a 0x1fac38e88091172) (w 0x1f8450b87df140a 0xd1c48c41358d76 0x1b64330853d0a7e 0x2bd423442058dae))) (q (q (w 0xb2e30d88cb04a7 0x8fc606827f040a 0x1f9c50b8707026a 0x233451486bb0fc2) (w 0x2314446886b0102 0x2bf209ac8091172 0x172c45e88c90ca6 0x186c33083d588b6)) (q (w 0x1ae2129c2531196 0x94c3e3899d07aa 0xfa40224253917e 0x1d6c2e482270b86) (w 0x193446585970c36 0xd0c0fb8bc70de6 0x14dc0a488c0808b 0x285c15586db0682)))) (q (q (q (w 0x36c3f0823b0e5e 0x33646c586b91196 0x1402282e70b96 0xd0c1a6889b02e6) (w 0x9fc1438387181a 0x138c26e88bf04a6 0x202409a84d109b2 0x48c0d881b9109a)) (q (w 0x22342388081119a 0x43c51488b9118a 0xb5c3ca4045820a 0x233c4de84670f26) (w 0x1f7c5028c330966 0x3ac6e586bb1192 0x22fc46088bd09b2 0x1142b285630ace))) (q (q (w 0x21ac04088cd1452 0x482022c6b517ee 0x2f1c06088cf09a2 0xd4444d8215043e) (w 0xe241a18251069a 0x2fdc07a86a5071a 0xa746d541058d6a 0x21341a883890716)) (q (w 0x60c0c681851012 0x28a4082882d008a 0x17c2022c86b08e2 0x135c1d385791242) (w 0xaec35886c91b46 0x22ec46388cd146a 0xe240ed81e117ee 0x2024082c319069e)))))) (q (q (w 0x2f1c64b4121853a 0x48e0ee82150442 0xa9c1a681b90711 0x2fdc09081231136) (w 0x4dc68d41218632 0x121c09acb551182 0x22fc15c833301ce 0x13b42bc82f505f2)) (q (w 0x368c26b821b09a2 0x231c35888cf0d92 0xd3418c8bf71176 0x2862129c351109a) (w 0x94c5e380f309f6 0x21cc1c6834d1136 0x3ce18c81211792 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,4605351635813569969361220366757387449361645578),(16,125730867955240634914242567),(17,132504104648879),(19,72846562151259137266540712),(20,109412682498185),(34,623989788998411886755523788846),(36,103366039675027),(38,16617053857906804222867419894030376966),(42,129660024460957366941220875),(46,111611974123661),(59,5111622834951455229097265597653022),(63,1491104),(64,1974465),(69,1117027411990945981),(72,9298240000218438680622),(74,1071974922706886791),(83,326708461183243142313704913591571707043857),(86,1135041812513890484),(87,788223404620783751),(90,60452784991338113027678348),(91,497712046973484638866670493838),(96,534854176828936409132123234440),(97,121508115734677),(99,71939498851666691194478760),(106,103365502689419),(107,1013430877135913114),(111,846778447053537447),(116,4807488215279376645569705696231474),(119,276898478962457506218146157910980581873304172648218649),(121,41875732781495387318008806956654247967),(122,1515673),(125,1121528811319910573),(130,41875732781495387318008806959875473425),(132,117659959230615),(133,8781708650907428405454),(137,2535600817311215543840439949131810),(141,849340353552081060422613164062631322053257886308151019825731266142233),(145,76171514069134633717866665),(154,20280677075272578413384448996602813945916785139734),(167,106115221553213),(170,113813011087502),(177,927821796849270862),(179,66801121396443998319747208),(180,1080969473349656640),(181,123709957603417),(182,7084346957657122021440),(185,64986552030359843918397486),(203,3122240455364105195389349438561857214248787978),(206,36574286205938771480215602),(215,1013422079767593006),(218,3514715),(225,14462490573459618586630),(227,1378131176279400466),(228,1085464278964977830),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,69520355895311878990446726),(243,107214464712872),(246,1342097980676988938),(252,614090803816416130059610947782),(257,95667310641286),(258,34714767393886764328940357050597903606720961462301),(259,1035927981128999046),(263,34714767393885933500583382057903757640672481845282),(264,18777373889419200497529662691185278993),(265,127243279689435022388150280),(274,123159128162448),(277,116009685147786),(281,14942313105852063088706),(284,1062978716488294539),(286,1053937981860438154),(290,170161290326087664951897333753144326504473),(291,130870204740245898366631948),(297,23021427560169657656112090858077182917633580056607),(320,13577348635934796931113),(324,309519165923762277076787503121),(338,16175161566),(342,247614002861602096447494873094),(346,103366039625875),(350,999919527894007947),(352,1089971177462849682),(354,8781627543777904312454),(357,68008497383272625144709137),(358,16175022273),(363,8633945521841614766254),(365,71939277553793149130899590),(367,134702322565274),(370,480499473734255572127530993747382554083357),(371,15436464230),(399,599234918808276763250630287506),(400,287236849347498364010905354266),(404,1121502421899804825),(405,75264635255000071962632344),(457,98967724851368),(458,977398780709625990),(462,76171514204269013099806900),(463,125908511481958),(464,1085473625686335657),(478,8375614539217297850503),(479,125903880405126),(480,9187568539678377894089),(482,73148535482366097423524041),(485,9335052420825128337562),(488,963883583378350214),(489,1035941177416278150),(491,1035945575865442438),(495,13208904641871515795486),(505,9187505493132019597506),(506,309521584107469916310260129817),(508,968375087236792473),(510,104576031414278396255133725),(512,12175256455500821782538),(513,12175328513094859710474),(516,34346637830270525305691522727291511717613986398233),(523,981897982156300426),(524,1053955576194228362),(525,1026919682765324456),(537,8670987648019868278922),(544,13872496541112807530521),(547,8560117965864955469854),(548,101167352135815),(552,824256049930616982),(553,15772475614),(558,819734304602726454),(564,927837188333617169),(566,8855234388183685062800),(568,16912859260),(571,139104060408001),(572,15973753051),(573,123709823869144),(576,1071953480082710663),(577,134156727582867),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(596,1089999759597133854),(597,623994928667413969166757707983),(604,103365838323851),(608,130304745816237),(619,1121530462130938039),(626,4564091854560713569832565541265464),(627,9187505488733838868674),(628,1080992019110232231),(635,8781523980779362050218),(636,9187505488733100589209),(641,4929145522305519294551222976446496),(672,2515266406971510306941989988876316),(673,1013428126947156118),(678,9335079443522806939842),(680,2170475350252355925755882562535503),(681,7121262964902592110646),(682,76473561182725834091757746),(685,9335079443521531822237),(709,71939498793112749145948328),(710,113811266068619),(711,968389382498762887),(713,67103352950441142543122578),(714,16242229475),(715,16242262243),(716,15705358563),(718,41875712504037241222968509138829836318),(735,614090803816416130059611087046),(743,8597052032044659515422),(744,74054860457265503704383520),(745,309521584107469918509283385369),(750,114856918926863383057637468),(751,6420192083717357494302),(758,927841588461051958),(759,1117024664621465768),(760,1080992019110232232),(761,16174817440),(762,1117024664621220008),(768,13208337187768711700559),(771,1067476821644869837),(772,5111781311830583937523975525310631),(783,76473708765689468830515373),(788,846772398866710559),(797,1135039063399416012),(798,1135039063399415980),(799,1080994218401956012),(800,129758144315567),(801,1135039063399170220),(814,35560378326133784509817315218080088089),(815,123157517049873),(818,623996742166819328860989325481),(829,116560246309013),(830,4464634531228745654297),(831,133056142303399),(835,9298276039463032791223),(844,297140974714950986839901093940),(846,1715922041670615066),(848,1292601820317450300),(850,123706736386201),(854,1135043461982863540),(855,1117027414004367540),(856,1135041812513849524),(857,9298276039463032750258),(864,9187582063123052830896),(866,131957033476281),(867,76171514204269013838307544),(890,14351864145614343323654),(892,14499438098204019736582),(893,1053963822531436699),(894,14315123789751604543522),(896,15089733908562725388294),(897,15089887040847405711394),(899,3481969),(900,3547423),(901,1562817797422809148),(902,14499591230488700059682),(903,14647165183078376472610),(904,3350797),(906,999917328870269063),(907,3514641),(909,3514649),(910,3547417),(913,3514653),(914,3547421),(915,1085498367650685073),(917,12654610566797003505678),(918,129204361674894),(920,129204563075226),(921,3039575),(923,1071970522513064075),(924,212523165492169373320940722182550256189169956884193286),(925,32342381650910976496189482),(926,37783211944479808718872593),(927,3350827),(928,8929034874177625145458),(929,11326751267404990971970),(930,80273610948638),(931,71937727887666722817318942),(932,1801469541252227090),(933,284755528844466903997535723546),(934,1035908187906162790),(935,1089951383434608754),(936,1080944184179867760),(938,702641815480746012),(939,309519165923766794971609792538),(940,5111781309108619257439356522528798),(941,37783396497499936803749944),(942,3547457),(943,1116972981198831736),(945,1053922586415644778),(947,1711498158918238300),(948,15052993570294320398402),(949,16040878255),(950,8265136760399987286172),(951,7896026172012156600345),(952,12212194982943049449538),(956,3481935),(957,136355885244595),(959,9297942706013082640430),(961,1661896989761962044),(963,9298276039463033012434),(964,12802184519386679918606),(967,1562792506373488654),(974,8781650092016033718411),(975,1080987069697081390),(976,8929296118144344219787),(978,1026919683100868776),(979,8781582520977380950161),(980,3383655),(982,3449191),(983,1135043461982617785),(986,1860046026913366058),(987,3416427),(989,16443154602),(992,123709957603421),(996,2535581007851665260734022372622370),(997,1094495120404332698),(1000,1616856045618741298),(1001,3449203),(1005,819754099772031030),(1006,1544778107864006670),(1009,127008023109834),(1010,1035943925054292115),(1014,8043627190735321923730),(1015,133605831188693),(1017,1094503914685259949),(1018,133605831123122),(1023,1103514963975757970),(1027,8043627190734315208842),(1031,8966171562752638926986),(1032,131955220938849),(1037,1035951069262127206),(1045,684627416971264024),(1049,106115020226720),(1051,1117015867252736089),(1061,1053940181017772170),(1065,128657021845651),(1067,1135030266030686301),(1076,8818584094412183552017),(1081,1121502422369697965),(1095,1117027414004408500),(1097,122609975689246),(1099,864771402066083904),(1100,16175128798),(1101,810743601982406702),(1102,963869287847886934),(1103,981864992377716826),(1104,1008886590141939808),(1105,7932924206094562181166),(1106,15503966415),(1107,139102919147677),(1111,68009198580250196396597294),(1112,133602609111123),(1113,1135006073687965820),(1115,2089306092920087586909012038434833),(1130,1573046),(1141,8301755477835395612701),(1159,8265123215508995563547),(1160,3121499),(1161,9335079445721964413122),(1163,601710796931258440068520034334),(1168,8523395656836184391697),(1182,14315123807345938333762),(1194,8929205985121787617370),(1196,9298248997517256466510),(1225,36573843403009611417452576),(1226,9150621011627119288416),(1227,9150666047626010296409),(1228,783720353071489158),(1229,2941215),(1230,3449209),(1231,3088753),(1232,9335174029561080512725),(1233,62568626568108447523151926),(1234,1040450275608510671),(1235,284755528881373903497283764246),(1236,139101174382762),(1237,13872496542763753201752),(1238,8633945522390900760714),(1239,36573843430029008950460454),(1240,123706736386193),(1241,79172421296158),(1242,1121502422369714342),(1243,3481959),(1244,72542670448848202592682128),(1246,98417968562207),(1247,1661887643309064234),(1248,1071978770997665931),(1249,1117024664016781432),(1250,828762948495417479),(1251,828762948696940713),(1253,133603280740522),(1254,1071978770997559367),(1255,552179897212756986745675104394),(1256,8781523980779362050221),(1257,1094481374092542086),(1258,132504104575136),(1259,136904298954967),(1260,36574175493949131160223792),(1261,309521583996834513706558095408),(1262,1071953480082833547),(1263,139104596893867),(1265,8781695141208057634991),(1266,29319845722928921511723030),(1267,3121505),(1268,3121523),(1269,3514721),(1270,1121520015226888345),(1271,1085473625417785504),(1272,1860035030454681622),(1273,3383643),(1274,2892123),(1275,1134987379708313724),(1276,1139531664957218976),(1277,1076465869292830766),(1278,122060556427459),(1279,16980418780),(1280,3449175),(1281,12765709898993713258522),(1282,3383639),(1283,104576695564619044209549341),(1284,36574286084332233813327894),(1285,1292580927314640918),(1287,29319808829438021958082586),(1288,98967590600734),(1289,1139516820342284448),(1291,3416445),(1292,9187573042176412975271),(1293,7896075762191498395694),(1294,1076456525792526353),(1295,9298028306845622304814),(1296,16980418748),(1297,100616656593031),(1299,1490991),(1300,1491118),(1301,1004406082742042763),(1304,113257281208337),(1305,15973753047),(1306,106115221569709),(1307,133606032556210),(1308,12617924747),(1309,8264911540831501680686),(1310,1071985915743035558),(1311,122060220686486),(1312,1040449725315760270),(1313,14899863727),(1315,114852565094406983399596124),(1316,15973753039),(1317,3416411),(1318,34759975017706604842237978),(1319,34760011924706101771681818),(1320,31435871735624143372337174),(1321,1035945575462789254),(1322,1044962120432017583),(1323,1040432130981970062),(1324,7637740267719808303134),(1325,8929088872837496332352),(1327,1573038),(1328,130857387450534),(1329,13208413754460270542886),(1330,783706608773414958),(1331,9187577558973266985127),(1333,1035923583082487942),(1335,8781519474430888452238),(1336,103366375415978),(1337,106115154485418),(1338,16711983288),(1339,101167351906451),(1340,101167351931027),(1342,9150593984535890436142),(1343,15033876576),(1344,1071985917487980717),(1345,788210208870621214),(1346,3383659),(1347,3088747),(1348,1040453573605965959),(1349,1116994424628682904),(1350,3383667),(1353,7637740255073209688094),(1354,3039601),(1355,36573843362474464784089110),(1356,1080981567977562198),(1358,999912928475013255),(1359,12416622746),(1361,2028448957264014187361744988487686),(1362,16616688715103144019930474951534026758),(1363,13872496542212319518776),(1364,13872496542762679066649),(1365,1135043453391888414),(1366,3416435),(1367,299616552599090951114170499154),(1368,41875712484230805057375261561979338782),(1369,1860050425496748082),(1370,1630414672786972770),(1371,27808651554922487624187926),(1372,5132053817309384619113814988881950),(1373,13208413754460270772294),(1374,8781650092013684637831),(1375,71939277553780504478728327),(1376,14020088512500852293692),(1377,14020088509751603503133),(1378,1071985919098314891),(1379,1071985919098216587),(1380,131956429406352),(1381,8781546492180361756807),(1382,9039913523944877555868),(1383,131947905138705),(1385,139102986403957),(1386,999920078253867155),(1387,3481963),(1388,1071960626908471438),(1389,932341341543014542),(1391,1715928639545819174),(1393,9150688575525389566132),(1394,122060489121946),(1395,2028463814962558657141726528421898),(1396,9298248963432396005392),(1397,139104597278913),(1398,8781695119764224868416),(1399,14020088508102268911676),(1401,299616249518986732073845473305),(1402,15772426447),(1403,123706736386205),(1404,309521584070549423607439925273),(1405,1080969468987310097),(1407,106114214731921),(1408,12765709898993713274909),(1409,68917073748282960992862402),(1410,8892402596458196713614),(1411,1085466478122491934),(1412,8412710712439907877058),(1413,70125667395848190443806784),(1414,864770300876283968),(1415,1080969473349509184),(1416,74962293218737005958824136),(1417,8412728726839155589314),(1420,16175055023),(1421,9150449853405299318936),(1422,65592010785092072462811186),(1423,1697914241036337190),(1424,5111783787408652626005325860470984),(1425,1612380482799722594),(1426,36574286124867380446691360),(1427,9002983991055238496320),(1428,71939277531271850311139392),(1429,75264635363109006095352008),(1430,1121515066820534441),(1431,131956428898334),(1432,69519986937908557633470598),(1433,1080992019110232241),(1434,76171182144862937689981130),(1435,3039579),(1436,133602945056918),(1438,133602945089690),(1439,284758853980834210783664201807),(1440,106114483306650),(1441,106115221528736),(1442,12618009843415447429145),(1444,71938244396500788295458962),(1445,129207314800838),(1446,1139544861244612796),(1447,134706416558269),(1448,1139544860908757171),(1449,309521584070549424159477661725),(1451,133605831098551),(1454,869298094457725081),(1455,693282995252667918627511648273),(1456,999917328870326343),(1457,1035925232752582790),(1458,70730351792736862400528588),(1459,72846562133239790954676270),(1460,73148203422957272563351750),(1461,13356005721448725102666),(1463,869298094524833945),(1464,29319845736440270149648410),(1465,1071974916398260254),(1466,1139544311555596466),(1467,783705507583762478),(1468,134156727894199),(1469,4908907692751776367114646720151746),(1470,15772401871),(1472,783705507583615022),(1473,1008901981626556462),(1474,869298093987963025),(1475,869295345343209638),(1477,569519823323580325634753282182),(1478,1094503914349478027),(1479,1058466873409683595),(1480,1139516820946133145),(1481,1076488417939357864),(1482,1860035030454779926),(1484,134156727763127),(1485,74962256325246109491724454),(1486,139101174317210),(1487,106115221397657),(1488,8523395679932774801543),(1489,9335151511563211866284),(1490,103365502804107),(1491,129205234016395),(1492,1013416031648415897),(1493,70424393500982588605923350),(1494,36574175471427834488602680),(1495,103367400792108542938767439),(1496,129205234147482),(1497,11946770493),(1498,129205569691802),(1499,1085473625686343849),(1501,3514711),(1503,579423041886100374585972310154),(1505,4908922547125590342974219367334092),(1507,133603012305062),(1508,1121502422705299632),(1509,999917878962176135),(1510,37782916796574629366071325),(1511,136905573728345),(1512,576949579732942313738684973250),(1513,35063091988392191936053318),(1514,76171514204260216671240372),(1515,1139547611097038878),(1516,139103993299117),(1517,616567892894588977933727752392),(1520,8486331036855090659496),(1521,1089974476131958954),(1522,16980091054),(1523,133056947904739),(1524,247603725590029681966163705866),(1525,100616455241875),(1526,100617461932186),(1527,8781695141208057634985),(1529,1121523865061089449),(1530,1121523315305275561),(1531,123709353738286),(1532,284757342233196325944452268046),(1533,67103352950434546278785162),(1535,616567287988934789903635005634),(1536,29319808829433623911571482),(1537,1067475172176052429),(1538,2170460493158237499332609477705757),(1539,133603280740506),(1540,71335294344912791315759259),(1541,1062978718233084003),(1542,106115221553325),(1543,8966153548904489402536),(1544,136904768422005),(1545,1044962122311327951),(1546,599230082514666463382942113997),(1547,1139544861915447469),(1549,1121502422705299616),(1551,133602072543379),(1552,79172421148702),(1554,15973703887),(1556,1040450275608486035),(1557,1067482316048539678),(1558,1666466560019677234),(1559,1080994218402029740),(1561,12618090910408166268950),(1562,12618090910408166268998),(1563,72241435275770306198257839),(1564,1080994218401956011),(1565,101167352037427),(1566,76473745654669069155442734),(1567,1089988771796639923),(1568,1139544858761240749),(1569,7121294488450515664942),(1570,170157800514327138535910292746713447022621),(1571,71939757254718455763255434),(1572,15772377295),(1573,76473413581726355199271084),(1574,869295895300276381),(1576,37783211944479808718897181),(1577,15532703509397612847192),(1578,1040428282691272873),(1580,12617859219),(1581,100067639132328),(1582,8781708646507972477098),(1584,702614870398582801),(1585,123152885858321),(1586,132506990272685),(1587,9298023808193931911324),(1588,824252201505603735),(1589,873796744135131270),(1590,69521425950599287017750671),(1591,69521425950599287017750662),(1593,5111783787408652626005323712725159),(1594,1094498968963571890),(1595,37635061122561101332201712460818194206604780650513),(1596,981870491076845706),(1597,1040432681274695830),(1598,39549157744366023161490262293113553030),(1599,1040455773166624934),(1600,76473561110659443088392348),(1601,616559428347343398083389521968),(1602,15369437304),(1603,1139540460714762419),(1604,132504104665261),(1605,1049460773398061206),(1606,32342566145363964701524006),(1607,76171182144862937689702554),(1608,1071983720074961031),(1609,41210976767120716790848391944898527378),(1610,8855094760100280189025),(1612,599230082477750450636423577739),(1613,999919527356743773),(1614,1080994218401956017),(1615,703177750965524787600633831443),(1616,13651113095330943262770),(1617,76171182144862937689718954),(1619,123152886259742),(1620,131956429406238),(1621,1058469622188712090),(1623,16107618416),(1625,113257281757214),(1626,864790096045736000),(1627,8412584591307564245127),(1628,564559297937638673671957897362),(1629,299616249703458678613349761050),(1631,71938023053586852381786142),(1633,131956428365854),(1634,52895891701500170182713374),(1635,8818512056613516525702),(1636,133055739748507),(1637,1139547061408850093),(1638,9335169527061367193780),(1639,824256600088977543),(1640,74051171081433012991623218),(1641,72844938756707061037490322),(1642,7084360468456138932288),(1644,309521584107542001946609549368),(1645,864770299802542144),(1646,9298276039463032791218),(1647,11946795162),(1648,8191340768108123209875),(1649,8486466149785069477952),(1650,1080969470195269649),(1651,12416622762),(1652,1071958427885191337),(1653,1860043827621675046),(1654,76473561178222231981219978),(1655,9039990064794825138206),(1656,139104395583661),(1657,1071952930192703630),(1658,1008901983706931246),(1659,833262149740863630),(1660,1080949682140356636),(1661,309521584070576447955660963865),(1662,6420169582762187407393),(1663,74961998034795331998515350),(1664,132506722099376),(1666,16443154571),(1667,70730351788228314701971594),(1668,968374537145409671),(1669,9187505475537685807239),(1670,123157517049935),(1671,1058473471284658342),(1672,8929070910122409279634),(1674,1562812850090164274),(1678,1139547611231781052),(1680,27808651514382943346966542),(1681,1080977171944701998),(1682,73450545576336471551918258),(1683,106115221594272),(1684,8523400168137091833995),(1685,1067475718978773158),(1686,13577348635934797389872),(1687,76473413374559122804301996),(1688,58337386208482036852465718),(1689,139101174431920),(1690,100065357152390),(1691,7121271969352598683678),(1692,5111781311525474403186864887676953),(1694,113259362131998),(1695,1139547607875846313),(1696,1121502421899878560),(1699,8191327261708562120734),(1700,999920078253867165),(1702,8080372030950865346590),(1703,1089999768119959582),(1704,12765628834750780792858),(1705,16308920494),(1706,15503966390),(1708,1121523865061171383),(1709,1117015863091470423),(1710,869295345208991904),(1711,869295345141883040),(1712,9150449800622499168281),(1713,131955220938782),(1714,1080995313952735249),(1715,131946697179153),(1716,108207790133540480881049630),(1717,7932924193449306013726),(1718,1670904189016703036),(1719,1873554626503786534),(1720,1094503367748239538),(1721,1139516820946280621),(1723,591788233895120311053086605338),(1724,15772401839),(1726,7121168376112117194782),(1728,869298643206905886),(1729,1121502422503882782),(1730,34760233285634986286137366),(1731,1071984816164249742),(1732,589330189051624733917454647434),(1734,15704342583),(1735,8560298174177856389209),(1736,589330189235921020824535269543),(1737,7158183473546855112838),(1738,15503966383),(1739,76170591776981236353024093),(1741,1139516820879220912),(1742,869298094457921712),(1743,4827778044664619290737872855204008),(1744,589328374592835523715018383532),(1745,616567892451844588970341572791),(1746,557140422082090715004756181126),(1747,623996741945458426917663637672),(1748,156546505898356639173873874174679359504390),(1749,7121276478999942758446),(1750,132507124932784),(1751,569519521424225365398324953222),(1753,132506990280879),(1754,828762947891355783),(1755,589315076039844344524541345822),(1756,75264635363083714307678375),(1757,75264635363083714307629223),(1759,6457004516968699125790),(1760,62266136728183370511425566),(1761,869283246352490526),(1762,71938244396500787288752267),(1763,1035941173657477222),(1764,1117005966950203505),(1765,299615645461891783585207615510),(1766,963853893275631759),(1767,9298276032309361516649),(1768,927847636915855390),(1769,8191345276104118845470),(1770,15101190319),(1771,122609438769182),(1772,932341339932188702),(1773,9187523484988258820246),(1774,70124449834157238676676638),(1775,9002839832431151603742),(1776,9150675058121249792105),(1777,71939498851661743459262606),(1778,69521647212432485109850214),(1779,69520060747404500412448832),(1780,1116991675178483832),(1781,7121276479000144109688),(1782,12765628834200420999194),(1783,9298249001915302977622),(1784,13355924648408021327914),(1789,6494042122504962318366),(1790,36574286124867378299011097),(1792,9039904513996642492566),(1794,130856983937054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1346228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc2d7899b0301 0x22f45c685cb0112 0x2bd411580e705ce 0xbdc0f481f70b0e) (w 0x2f1c35986650d0a 0x23444358a290576 0x327c0438aa48243 0x1c24392818102b6)) (q (w 0x230429b86db0ffa 0x4cc0648a650292 0x39c45c88c5111a 0x162456f86d8810f) (w 0xee452843d58c36 0x5cc45f83dd89b2 0x39c04383410476 0x1852043c20905ee))) (q (q (w 0xf8e20a8cab0c86 0x4dc29b8c6f0cb9 0x1bc41f188c10912 0xcc41788a65191e) (w 0x22f404382b90666 0x16540fa8bf715ea 0x172c1ea88cb03ee 0x23341a188cf03d2)) (q (w 0x21ac23881f705ce 0x20240c188d11452 0x14dc3508180810f 0x39c1f188c1026e) (w 0xbd417c823b0666 0x31da0b9c34302e6 0x136407583b913e2 0x22422a8173117e)))) (q (q (q (w 0x22344668af5117a 0x60c46888b9118a 0x137415641738412 0x107c22d846309b2) (w 0x16b42fc89ab003e 0x1fdc3d48a85133a 0x16241ea86d90fe2 0x172c0b988cb0c36)) (q (w 0x233451482e70b2a 0x2344462886b08e2 0x23020b9c8cf0686 0x15942b188bf15f2) (w 0x5cc43486f3055b 0xc1c09088cf010e 0x213444d8809105a 0x22c0c181b9036e))) (q (q (w 0x30341c68351069a 0xbf45fb88cd070e 0x21ac07988d1008a 0x21e0408a2908e2) (w 0x17142b28033020d 0x22e15c88690de6 0x88417a82f91012 0xd3444d82150542)) (q (w 0x28a404088cd04a2 0xbd404582f882e7 0x22e51482150442 0x1bcc5cd8563063d) (w 0x22fa18fc8cd10d2 0x14dc57988691466 0x80410181491182 0xaec4de8133063e))))) (q (q (q (q (w 0x233451a8b4118b2 0x28a4468886b0102 0x6e440481b1109a 0xa9c12482550712) (w 0xe240dc88090116 0x204466810f02e6 0x17142b383948117 0x202427788690de6)) (q (w 0x87c1108a230262 0x226c07282150542 0xe24128834d06a2 0x22c41686a514f2) (w 0x2fdc04088cd1452 0x22f42b385808117 0x285c36d845b0a5e 0x30426889ab0fc2))) (q (q (w 0x1a941c4834306a2 0x1f0436d40c197ee 0x5ac4d587e1142e 0xe041a8884d055a) (w 0x21c04582e70686 0x3cc468804505fa 0x2334514847110d6 0x118c3e440e58102)) (q (w 0x311436c41318cc2 0x26744d5824509c6 0x4c43e287c7142e 0xc1c2e5853d0a7e) (w 0x26ac26e82448263 0x1f1c50b899d0dae 0xb2c330416b8f8a 0x6c4426813102d6)))) (q (q (q (w 0x30441680e50712 0x22340ee8209043e 0x172c13f88b9118a 0x22c46788cd05ce) (w 0x234402282fd010e 0x204514886b01e6 0x193c30840c188e2 0x116c30d88bd1196)) (q (w 0xc34098816b0cc2 0x6c40db884d105a 0xa9c4dc824904aa 0x231444685950182) (w 0xb9c2e5827f1172 0x11417e80870116 0x11c443580f311a2 0x28404088cd1452))) (q (q (w 0x303c10a8bc68183 0x19cc2868a4681cb 0xa7462183888263 0x30440481b90542) (w 0xbf4043808b01ca 0x28a407988d1008a 0x11643584710102 0x21e44d8dab1a4d)) (q (w 0x36aa045c2a1053a 0x3061c6838b069e 0x18a2045c1b90116 0xdf446882490d1a) (w 0x233a079c3191b56 0x48c5e388d10d1a 0x30407989b9042a 0x48c08282a68183)))))) (q (q (q (q (q (w 0xe0c404868d11a2 0x3ce5fb808b0182 0xcec19e80650455 0x26f45e3868505ee) (w 0xe0c1c080f3119e 0x2fdc04580c10d16 0x2f1c6dd812081e7 0x2342082c8cd1452)) (q (w 0x41446782530d1a 0xe1c606834d1136 0x3040c188090d16 0x1140798bf70116) (w 0x204514847110d6 0x2344346811a81e7 0x3cc18c8dab06fe 0x3040d881b7105a))) (q (q (w 0x2fdc022868b0116 0x28a4466847110d6 0x27446d040458102 0x378a045c38306fe) (w 0x3061c5833b04d2 0x22c060837d018d 0x1a1c1cd85a10ed6 0xc5418c830f0576)) (q (w 0x16843b58da08117 0x25bc34689728183 0x1a343a040f392e2 0x3c009875f13ee) (w 0x24da082c0f30012 0x9dc32b811b88b6 0x486116828b03f6 0x1f631d807d04b5)))) (q (q (q (w 0x48e1168c590ebd 0x9d20b5c22d1681 0x91602f817381be 0x4864c481211045) (w 0x94e18c80810d1a 0xab6410845b1269 0x27c12982cb930e 0x8b40b980810cae)) (q (w 0xc54082828b069e 0x1f1a129c30f0632 0xa1c01c86610426 0x84e23182328073) (w 0x1a5430d80390421 0x20844c088430d2e 0x247c456898d1bc2 0x48a01cc59f130e))) (q (q (w 0x1f420e80390d1a 0x7f404f856716fa 0x94c13b81e903f6 0x8fc07a82fd0102) (w 0x9141c581b90362 0xd3c116817302d6 0xc5404581050516 0xe6022830f0632)) (q (w 0x3ac26884c91bdd 0x1c243ef81810d7a 0x16242d787b30f52 0x373c4be8b7d130a) (w 0x7a40fe82ef01a2 0x26c2b3827713ee 0x20c09982fd0cae 0x3d4423898f1322))))) (q (q (q (q (w 0x84622d89388247 0x222c4c588250246 0x5ac12281730072 0x8b41c581830372) (w 0x204082828b069e 0x22c18a8319061e 0x2c742924039808a 0x3a412d842f0afa)) (q (w 0x20409085450ac6 0xaac145838b0372 0xb2c1a7822d0676 0x52c5a4865100fa) (w 0x20404f80070016 0xe4045831905fa 0x8b40b5824502e6 0xa2c1c581b90362))) (q (q (w 0x1146ea834f008a 0x25c46f58da080fb 0x4c45b540e98632 0x1f845428a8d142e) (w 0x172c2c486b90fbe 0x25cc4a6896912d6 0x1d8a090c96d12de 0x287c3a0875109ca)) (q (w 0x2400780130706 0x2045be81211b42 0xc3c01c808b05fa 0x195c0748567062a) (w 0x1842091c04500fa 0x16542d28121046e 0xa5c04f8de28263 0x4c46d08009001e)))) (q (q (q (w 0xc3c17e808101d2 0xd0c66c40e9862a 0x1d440e687630676 0x4c4fb875f0e9a) (w 0x79c00487a5001e 0x4c409089708263 0x20409180e90ca2 0xc5418c830f05fa)) (q (w 0x1f401c80450116 0x3c00981d081d3 0x3a2090c5a10012 0x7f45cd40e988f2) (w 0xc64022808101d2 0xc3c18a807d0242 0x16b421d8b6a81d3 0x1ae43ef87a9150a))) (q (q (w 0x25cc4b485890b96 0x24b44b6897112de 0x194432b813112d6 0xe403e80e90caa) (w 0xc3c18c83150116 0xe6022808105fa 0x72a022c2af0f49 0x1f60f3800f0026)) (q (w 0x1ac2045c28b1819 0x27a433b40e9893a 0x262c34689868247 0x218c29b89568263) (w 0x94e0f780c682d7 0x1ff2165c38704ee 0x1bc577815b0e4a 0x99c1c342e78692))))))) (q (q (q (q (q (q (w 0xc361a68a73060f 0xa441c383310595 0x363447442cb83be 0x19d454a8660863f) (w 0x2fa21f1c5890b96 0x1d4c1a542418482 0x1fc436c82050e1e 0x1c1c33085d7151a)) (q (w 0xdcc427434b8faa 0x26cc65743e99092 0x6c453f81ad0102 0x117220fc07f11aa) (w 0x29fc20f843586e6 0xfa40d684558362 0x32bc03f834909bb 0x1fa1a4c8d50102))) (q (q (w 0x23540408caf09ba 0x30dc6ec827a89bb 0xeac24f81f10832 0x3140718a11039a) (w 0xe5c02e817105a2 0x21e41b988de80bb 0x116c52188da818b 0x222224fc3731016)) (q (w 0x21dc1c383270cfa 0xadc23e8cb918b6 0x21fc414886d110e 0x1ee43e98677093e) (w 0xfc423380d30bfa 0x149c114822d0556 0x28a419f833d01ae 0x6dc0dc8081195e)))) (q (q (q (w 0x158c4fe807f11aa 0x28a450e86f281af 0x20142b18081195e 0x31403f88d50372) (w 0x137429d8a7f0a6e 0x13be2e486ce893f 0x10bc3d7825b1a15 0x106434083ab085a)) (q (w 0x282c0c044198a46 0x11f446e80eb0772 0x22420c852508ce 0x339c47388db0582) (w 0xe1c32a86570ed6 0x27f403f818309ee 0xdcc47281470292 0x2ffc27744198676))) (q (q (w 0xd2c38388ef0cc2 0x149423386770faa 0x224446b856313fa 0xd2e47688e511c6) (w 0x162404d8a8911cd 0x2b5c22d8b6b11b6 0x239a217c3730faa 0x10bc33a85891b2a)) (q (w 0xb4c476834b07e2 0x9fc1c18cb9056e 0x1b4419d82ab0832 0x158c4fe831f06ee) (w 0x20bc0dc880b028e 0xdcc472807f036e 0x158c13586f28697 0x26c565844e8833))))) (q (q (q (q (w 0x17f446d83f10cae 0x10243ef8a8508b6 0xe1c17e8d0b11de 0xd2c114822d0832) (w 0x238c405882f11ca 0x127c1b988d71122 0x35c0a481471a6a 0xd0c0408caf1452)) (q (w 0x14fc29783470692 0x1b5436981530a7a 0x158c46a81b70372 0x1fc18f8537018a) (w 0x35e26e853b14fe 0x17b20a9ca311009 0x35a1a4c15306e6 0x29fc06285631af2))) (q (q (w 0x1374514853b0a6e 0x2041a48cae81af 0x1a34477434991aa 0x2aac443434b91da) (w 0x236a1a5c34b06e6 0xdcc6e844098aa6 0x32bc03f8a290812 0xd2a204c8d50102)) (q (w 0xa441c3434b8da2 0x52a217c3270833 0x127e62c833f00ce 0x13be46d837310e9) (w 0x17c2286c4a71641 0x1b242bc84fb1aaa 0x10bc040807f0d96 0x1802291c8d51452)))) (q (q (q (w 0x154e43b88810952 0x28a462d822d17c5 0x22041b988e68aaf 0x51c670833c8b23) (w 0x175e26c8dca8b3f 0x222443b830301e2 0x204657882910da 0x37541a445e991aa)) (q (w 0x235403f8a290372 0x20422b8cae8693 0x17b61a48a7f11aa 0x7c462d82b70d05) (w 0x9e413d83bd045a 0x16342418dd91a6a 0x1e9a1deca290cae 0x3d46c181bd045a))) (q (q (w 0x195c03f88d5070e 0xef41a546019452 0x17b427786010d16 0xd0c26e814d0692) (w 0x35f45548828877b 0xef436b87f7133a 0x32bc03f86011112 0x5341a188d50102)) (q (w 0xd2453f80d709ba 0xef643685ed09de 0xef414b8d7d0379 0x204657807f1452) (w 0x29fc26e814d11aa 0x29fc21a83bd8692 0x23540408caf0692 0xffc05d801a886b)))))) (q (q (q (q (q (w 0x31446e8d35026e 0x5542b5856d006a 0x23a42fe83f10896 0x9e413d8229046e) (w 0x2a1421a80970366 0x195c26e814d0f2e 0xef41b98d310b1a 0x204657834914fe)) (q (w 0x13bc51488d500fe 0x30a4103401b8bda 0x23bc04a842f1a6a 0x20bc26a84e111ba) (w 0x202c04b81b304f6 0x6c2b984d108ca 0xef41b98d310b1a 0x204657807f0306))) (q (q (w 0x29fc06b834311aa 0x17b427786570692 0x103c24f401b9452 0x186c18f82370c82) (w 0x17b4277801b0c32 0x28a41a184dd029a 0x6e46a8081195e 0xadc13e81ff0b29)) (q (w 0x13dc69a8cb90136 0x28a446a833b18b2 0x172c34c40958b42 0xb2424b838f07b6) (w 0x5642d985af0db6 0x27cc39289b70fe2 0x4cc28a87910f1a 0x165469a866f183e)))) (q (q (q (w 0x7c429b81e90b22 0x316c1f4827718aa 0xd3c1a683510702 0x104c20780c5012a) (w 0x188c00d807f0306 0x161c320839707e2 0x194430c82370c22 0x204657861b063e)) (q (w 0x343206bca2911aa 0x8e40f8809f0372 0xe0462d827904ee 0x32bc03f834f069a) (w 0x194411b88d50102 0x13da0f8c4ef1452 0xe5c06b81f10812 0xc7c11b86510c82))) (q (q (w 0x32bc51486190c36 0x2cd206bc8d50102 0x7c61cd83970746 0x5520ffc5ed09dd) (w 0x2642ca827d0b7a 0xcec04a82b70826 0xa441c08ca318b6 0x19440f8807f0516)) (q (w 0xb2646a80811452 0x12442cd85cd0ee1 0x109402783910806 0x56428a85130b5e) (w 0x1c944f987a902b6 0x14dc36e87fd0fe2 0x307c0998147018a 0x161c62a85910b2a))))) (q (q (q (q (w 0x328c62d83e91a6a 0xd341a8809b03d2 0x13dc13c8277069e 0x7fc21c82c90b1a) (w 0x1b442fb865103e2 0x32bc03f81831452 0x35c00d88d50102 0xd2606886888593)) (q (w 0x34d400a89d3183e 0x36442c682790136 0xd34164865704ee 0xe3e51488d5069e) (w 0x12a42c4837311d9 0x1cfc3b44397863e 0x7b42cd85cd077b 0x12442fd82430b5e))) (q (q (w 0x144c212804f0722 0x2a140ad81590a2a 0x1fc439289f30f52 0x31429b8aef0ffa) (w 0x60c5138133028e 0x23540408caf00fe 0x7b2027c0d70036 0x144c1218491077a)) (q (w 0x14c1c8815b02b2 0x143c33c888683db 0x7b61fb81ed026e 0x7b2121c56b0a59) (w 0x2a342d7859b0b9a 0x1fc439289f30f52 0x31429b8aef0ffa 0x60c51383f10486)))) (q (q (q (w 0x23540408caf00fe 0x159c56a41ed8036 0x14ec29b8a7f018a 0x7b45b542438a5e) (w 0x2bbc3f88a850bf6 0xd0415580d30486 0x32bc1c78397009e 0xc7c06b801b0102)) (q (w 0x34d413b81e90592 0x163432b82790136 0x31542c8835107d2 0x23541a7834d18b6) (w 0x26c69a8c591452 0x28a42c6865704f2 0x20422a8cae809f 0x235403f8a29052e))) (q (q (w 0x37400c8aa281a7 0x56469a806d01b2 0xcfc09989c102b6 0x19841f0845f18b2) (w 0x1ff43fc87250e0e 0xb2418f801b15de 0x235c1c0827f0cae 0xa5c40588e31122)) (q (w 0x29fc0db882f0ace 0x13c06983e91a62 0x60c0408caf01ae 0xdcc03f88d51452) (w 0x34d404d8abe83db 0x31462c833f0292 0x29fc2b381ed0a6e 0x20465783731a62)))))))) (q (q (q (q (q (q (q (w 0x235403f83810cae 0x13c06983e91452 0x9f455e8d3483db 0x316419f8dd91382) (w 0x29fc2b38a290cae 0xe040f6880508ca 0x1fc514804f052e 0x7fc46a8081195e)) (q (w 0x36406d8aa4809f 0x1c820f6c15b02b2 0x1a02121c13f0006 0xc0c3ad42c988fa) (w 0x32bc1a588890b96 0x35c00d88d50102 0x15b43b7434b90da 0x25c0d9844b105e))) (q (q (w 0x13bc23286571016 0x17f422b857307e2 0x1fc43fd8a8513d6 0x32bc03f818315de) (w 0x35c00d88d50102 0x13c11b831f0452 0x6b422e438f9452 0x1fc1c7853b07d2)) (q (w 0xe3e46a8081195e 0xe462778dd51451 0x1fc0dc880b08b6 0x29fc46a8081195e) (w 0x17419e438f871e 0x3142b481450a52 0x29fc078853110ee 0x6ac0d880d31052)))) (q (q (q (w 0x8d403f88d506a2 0x28a4027822d046e 0x176297838f06e6 0x13b46c1832b0a45) (w 0x16442cc82c90696 0x20a407888771b2a 0x29fc06281b70ac6 0x1741f4853b0a6e)) (q (w 0x1fc57786d90d16 0x6c46a8081195e 0x8dc18f822d01ae 0xe3c1b98a29009e) (w 0x13bc6ea8a7e80bb 0x32bc03f8dc308ca 0xdcc51488d50102 0x1c940ac40d3871e))) (q (q (w 0x2f3457781110ffa 0x29fc1f488290a76 0x20140dc81ad0366 0x32bc03f818301a6) (w 0x35c00d88d50102 0x28a40278237063e 0x132069c38f06e6 0x1ff4392815d0852)) (q (w 0x2bbc26f84db0222 0x20a429d8bcd01da 0x6b40d98a7f07d2 0x32bc03f81830372) (w 0x35c00d88d50102 0x28a40278237063e 0xdcc43e886710e2 0x13606980bf071e))))) (q (q (q (q (w 0xfec2778a431451 0x6f443b82430aca 0x1fc08780f101da 0xdcc05f886710e2) (w 0x2a142fe8051071e 0x8a4026805d0fe2 0x13c11b831f01ae 0x3c60a680d31452)) (q (w 0x1fc0db8d7d14fd 0xdcc46a8081195e 0x3c409e4111871e 0x20a407680030e42) (w 0x2a142fe80510222 0x2fc026805d0fe2 0xc7c11480d701a6 0x21c4514804f046e))) (q (q (w 0x1361c7837310ce 0x1bf427682851905 0xbfc18183011112 0x12cc0cb887705fa) (w 0x35c00d8081195e 0x13443e886710e2 0xdcc4028bbb0e36 0x53408781bd071e)) (q (w 0x1ce202ec8d500fe 0x2fe17f8301022e 0x1bf45528285048d 0x464052815c81a7) (w 0x34a052c7230e36 0x36c08a80a9050e 0x17405f80a502a2 0x21f403f81830a1e)))) (q (q (q (w 0x1ff43918717009a 0x2341fb86f5100a 0x1fc454285fd07f6 0x204657801b15de) (w 0xc7c06b822911aa 0x1c4c514804f046e 0x289c43388710df2 0x198202ec38f06e6)) (q (w 0x37414387690bb2 0xfdc02e815903da 0x1c8c43e807f0306 0x2a142fe87f90e0e) (w 0x32bc00d8aef0fe2 0x35c11488d50102 0x28a40278237063e 0x21c44338701100a))) (q (q (w 0x100202ec38f06e6 0x56c038808d8bda 0x1c043b9805d0486 0x219c438807f0306) (w 0x1fc454285fd0e46 0x204657801b15de 0xc7c06b822911aa 0x2014514804f046e)) (q (w 0x23202ec38f06e6 0xbfc18087030ee6 0x574052806f00e2 0x60c02e80d9193e) (w 0x1c8c026887d10ce 0x2bbc3f88a850bfa 0x23540408caf0036 0x8dc18f80d70452)))))) (q (q (q (q (q (w 0xdcc4028a29009e 0x56a02ec07f071e 0x82036c05100da 0x111438183b303d6) (w 0x13bc3b486570ace 0x36c6e184630146 0x564173807101ba 0x21f4433887102b6)) (q (w 0x6f41f88a17009a 0x17401b814d021e 0x1fc454285fd00da 0x23540408caf15de) (w 0x8dc18f80d70452 0x6c3918a29009e 0xdcc402807f0306 0xfec1c84021871e))) (q (q (w 0xc04387871f027e 0x54403780a505fe 0xdcc43e8867063e 0x1fc0c1872300da) (w 0xfdc109406f8002 0x1c3c0e9871f027e 0x2046578287050a 0x21f4433887111aa)) (q (w 0x2362b3844a80e3 0x370c04184ef0cae 0x37406d80710152 0xdc010806f02ba) (w 0x6f4036805d0002 0xdcc03f8183100a 0x1c5c087804d071e 0x2a142fe83f10e46)))) (q (q (q (w 0x32bc00d8aef0fe2 0x35c11488d50102 0x28a40278237063e 0x15b42254001829a) (w 0x13bc43b8657012e 0x29fc2b9845709aa 0x1fc0c18a290372 0x8646a8081195e)) (q (w 0x41f481b10cbd 0x17f41f88021100a 0x1fc57787f1150a 0x6c46a8081195e) (w 0x8dc18f822901ae 0xe3c1b98a29009e 0xe3c1b9841e8003 0x176268847a8043))) (q (q (w 0xa144ed8d951101 0x36c01d823303a6 0xc0c5af811d023e 0x204657807f0306) (w 0x13c11b831f11aa 0x21f443388711452 0x136026838f06e6 0xfcc21b840503fd)) (q (w 0x174026888908f6 0x158c4fe880500f6 0x14f453f80c50372 0x14bc29d853f0a6e) (w 0x8d403f871b0002 0x13c11b822d0c7a 0x1b4446a80811452 0xfa41c7837310fe))))) (q (q (q (q (w 0x360c29140018042 0xdcc514822d11aa 0x158c2948335071e 0x172c2c8406d809e) (w 0x222418186bd1b2a 0x3142b1805d00da 0x14ec29b868b14fe 0x2bbc36c83f10a5e)) (q (w 0x1fa43de87fb0bfa 0x32bc01083e90002 0x35c00d88d50102 0x13c11b831f0452) (w 0x61c783731452 0x174036804d1111 0x201429b80c50ac6 0x1fc0d881b907d2))) (q (q (w 0x1e8c38e838f06e6 0x2a142fe842107e2 0x1a2c29782290f2e 0x2bbc06b86d9092a) (w 0xc7c0008799142e 0x6c514804f046e 0x8646a8081195e 0x119c2b48b4510ed)) (q (w 0xfa40a2852b0a52 0x29fc298853b018a 0x2bbc1f8852f0042 0x28145428a170bfa) (w 0x32bc00087970f32 0x35c00d88d50102 0x13c11b831f0452 0x61c783731452)))) (q (q (q (w 0xdcc00081111051 0x11416b4001871e 0xa5c150829d1422 0x20140d983888037) (w 0xd0c1a2886f08ca 0x3d43cc8a1715de 0x6e43f801a8043 0x10443b80ff025d)) (q (w 0xd344448a1109a6 0x13441c28329069e 0xa8414e8d368083 0xa8450840418082) (w 0xe241c6834f069a 0x684027c86f009b 0x35f4020405d8306 0x2842020c0f50002))) (q (q (w 0x7bc036c747051a 0x1be17b82f9055e 0x3fc2e4844710ed 0x1d142c6827f0cc2) (w 0x1fe4383806f01fa 0x297c1a2865715de 0x15cc53c804110de 0x201422b887500ba)) (q (w 0x430d802108ca 0x286433f402181ea 0xd04540805f02aa 0x104c30b82f50676) (w 0x21ca020c64f0476 0x297c5fa804504aa 0xaec178859514b2 0x184c30b88890082))))))) (q (q (q (q (q (q (w 0x21dc11d841309a6 0x21fc07e80ff0e8a 0x3d40008a7909a2 0x104c30b40418c9e) (w 0x8042da82310406 0x86c639804503fa 0x21dc26984471112 0x21fc36886f30ada)) (q (w 0x415782bb0c9e 0x29e402082f705f2 0x1842020c0f50002 0x297c61581fd0b2a) (w 0x328c0fb859480bb 0x183a038c2bb008a 0x2ed412a80670f42 0x1b44038805d181a))) (q (q (w 0x8ec00082bb10fe 0xee45dd84b680bb 0x114c33b88810fae 0x2e3c43c856f08de) (w 0x1a2c35887ff094e 0x21dc44388750d96 0x220c0208cb280e3 0x21ec414865b0042)) (q (w 0x68402788048083 0x13e628873d0306 0x67c03dc04d1009 0x1a1444340a38306) (w 0x21ba052c46708de 0x3da051c1a10146 0x4e400e86f90e32 0x2794258851100a2)))) (q (q (q (w 0x1e5c4f98a05141e 0x8ec19d401d8ae6 0x29e42ee83430296 0x294443868b18a2) (w 0x142c00e846708de 0x534433887105c6 0x20a407a83f910ee 0x15cc3cc8a170002)) (q (w 0xa9c0fa82f2803b 0xe1c10181b301fa 0x8c403281470712 0xcec19e886f046e) (w 0x3d40008343068a 0x1a146d4888680a3 0x219c4388467091e 0x12c4f2868b10fa))) (q (q (w 0x12d43a283b50776 0x312407380fd10ea 0x2f343118a7905ee 0x7443c8051009e) (w 0x28c2b98797140a 0x21dc01088830cb6 0x441480f507f2 0x14620a82bc803b)) (q (w 0x3f417c820118e5 0x31cc326805c8153 0xabc15d887f0da2 0x317427c405d8002) (w 0x2e3c02880710de2 0x21e42338c49082a 0x3fc43b8c3313ca 0x8ec02e82f901ce))))) (q (q (q (q (w 0x222405487450022 0x15cc3cb82e5140a 0xabc15c88870146 0x10400e82ab0576) (w 0x1b4432d80211106 0x219c438887f0002 0x20a407a887b10fa 0x13cc3208552803b)) (q (w 0x7f443a80630b92 0x163413c86670d96 0x221c5838aab0392 0x192c07a82bb055e) (w 0x1a2c0408a5f046a 0x21e2010c6d10002 0x27941a080a50292 0xfe417b887701ce))) (q (q (w 0x186434587a90042 0x15cc5e68c510f2e 0xd140d080f50002 0x20452f823510de) (w 0x21d4677858c8043 0x1fc43d485b10772 0x1724365868b0db6 0x134c22388811112)) (q (w 0xbd443b81e903fa 0x297c43780f507f2 0x10600084d10102 0x4ac02383a90cf5) (w 0xbc40f781c1025e 0xabc58381c90e8e 0x8d401084d10082 0x3d40008005001a)))) (q (q (q (w 0x21bc1a2887b029a 0x860408a5f0c96 0x10653c89c50e89 0x22140408a5f0042) (w 0x20a407a8001003a 0x8d46fd8278803b 0x192c14d8278808f 0x17600d89b280a3)) (q (w 0x1652038c0f5173d 0xd6402240a594ae 0x1dc054c341067e 0x8d40a1800d10fe) (w 0xd54157833880ef 0x192c5838046817f 0x8d405f887b165e 0x11e000814314be))) (q (q (w 0x297c02381a900ed 0x3d400086d100e2 0x11e00e88491052 0x20a407a80410001) (w 0x2e7c52f4047808e 0x3d400e8849008e 0x2f9c30a401d9052 0x20456740478c26)) (q (w 0xa84022407194be 0x6b41c28077853a 0x21fc1a88071100a 0x12d2069c00114be) (w 0x1e5c3e48a05076e 0x15cc5e6846b0d26 0x220426a89e5009e 0x40c2ce85e310ee)))))) (q (q (q (q (q (w 0xf417c822701ce 0xd3c022820903ea 0x1b4403b83870686 0x2214433887110fe) (w 0x415d88870102 0x7443d88490336 0x221443d80d31366 0x96a01eca5f0102)) (q (w 0x1dc03c8a170ece 0x138435d88050fc2 0x2aac6c0804500e2 0xc6418a8d391112) (w 0xaec443803d05fa 0x21ec43f80010da2 0x201201eca5f003a 0xd441c58071035a))) (q (q (w 0xc540fa82f480e3 0xcec1a6834f0012 0xf43a2887f0002 0x26ca01eca5f0e8a) (w 0x21fc000807980ee 0x2cba069c081110a 0x34c19d40d78102 0x26ca069c87b14be)) (q (w 0x34c1be8381009a 0x297c040888510f6 0x3144230811281a7 0x35e06b8a5e81bb) (w 0x219c43884e101b9 0x2844104819b0686 0x204442834f069a 0x103427340dd94be)))) (q (q (q (w 0xbe42ca81070c2a 0x1b2410d85e3178e 0x3b600880050d96 0x36c388807302b9) (w 0x1ff43e487690e4a 0x13c36d84df09b6 0x37444480ed0d16 0x186c31186251106)) (q (w 0x219c438887f0c32 0x12c040888510fa 0xd3450883150412 0x66c1a18001069e) (w 0x35a2025c10f14be 0x9844408bc70c9e 0x21d42e4821b16e6 0x115c6ac8c8317ea))) (q (q (w 0x13843d488771112 0x2f343f884d109aa 0x35c050804b0dba 0xd341a78a11062a) (w 0x221443580010686 0x66c01e8a5f0102 0xf600e887b1092 0x15cc17289cb110d)) (q (w 0xf45e4888909c2 0x21c400088490336 0x7443d887d10ce 0x34c52f8081110a) (w 0x297c43d80d300e2 0x12e0a08338807b 0x3241a0407186a2 0xc54050c2f700e7))))) (q (q (q (q (w 0x31641a6834f1422 0x297c000803d0572 0x22243428c72807b 0x2f3462880dd0d16) (w 0x3340fb887709aa 0xc5417b82f50202 0xd3c4248a110336 0x1b441a18351069a)) (q (w 0xae452f808110fe 0x138428140d38002 0xbf418c88891a72 0x66c00086d105ee) (w 0x50406880c91092 0xae400e887b067a 0x7443d80d30002 0x1a1c44340d394be))) (q (q (w 0x285c2fd8a470b0e 0x1b443cb8799150a 0x36e30d88890002 0x1d1405c803f0169) (w 0x28441178249049a 0x43c000830f062a 0xe240d288050306 0x60c0cd884906a2)) (q (w 0x2cc06b403f94be 0x85410c806100b6 0xb5c51a8a11047a 0xf452f800105ea) (w 0xcc402e83868167 0x2cc04088850002 0x17643d803d14be 0xbda059c03305f1)))) (q (q (q (w 0x2d615d8bc70062 0xc40fa804505ed 0xe1c15089b281af 0x35c17a8331008a) (w 0x17411d82310e8a 0xf4069887f0002 0x21ec52f8081110a 0x15cc06d888280bb)) (q (w 0x222450884e10462 0x1741878319062a 0xf411480d3007e 0x452f8081110a) (w 0x1d1200ec01d10f6 0x18c3a2403d83f6 0x165463d8a570056 0x190430883f1122e))) (q (q (w 0xfe32882371856 0x2844022831305e9 0x370c03d405d90fe 0x20418c888508b6) (w 0xae42f1806c80f7 0x195417a86c9055e 0x8b413b406d83fa 0x1b418e805d051a)) (q (w 0x7f432a845b100a 0x1b241898b0680db 0x1b444285db0cd6 0x1b603d8a5f0caa) (w 0xae45f580c90671 0x9dc13e82511bb2 0x54c069c22d0cae 0x3840d682a681b7))))))))) (q (q (q (q (q (q (q (w 0xe1c15a84a5024a 0x28441a682e10712 0x13b408340dd8102 0xce423280c910f6) (w 0xe241248805024e 0x7841a788730b9e 0x135c44282f701ba 0x299c10086c90436)) (q (w 0x1ec43a40dd8102 0x119443d857905b6 0x21cc1c4829d100a 0x80406e8045069e) (w 0x299c2db85b90436 0x135c040888510fe 0x2ad45bd407b8d92 0x12cc00588790ce2))) (q (q (w 0x13d443b81071866 0x21ec5028a8509da 0x186c33084650f86 0x1344073888710fe) (w 0x114c2bc8c6281bb 0x37609380dd1106 0x17c406e86e91115 0x221434586cb07d6)) (q (w 0x361443c40dd8b92 0x184c2c388770a42 0x114c3268611097a 0x2122070c4d101ce) (w 0x9fc1458af7014e 0x29c32a8a5e814f 0x15e436b86d90de6 0x11943e2887b142e)))) (q (q (q (w 0x384441861b0cc2 0xfac2e4865b0be2 0xcfc12a822104fe 0x297a053c24904a2) (w 0x221a070c081160e 0x34c43a40a7814e 0x29c402406d80da 0x1b452f80770712)) (q (w 0x222c07088850be2 0x17412882550dd2 0xaac5e3887f0442 0x1b2c1f582f9055e) (w 0xae406e880480db 0x9fc036825500ee 0x2f1c17a82f90712 0x297c1a78319070e))) (q (q (w 0x3082036c1db10fe 0x34c43a80a7851a 0x116c541880481bb 0x17c3a240ed8572) (w 0xd0401580c901e3 0x9d407680f785f6 0x34c43a80dd01db 0x1b6442806d045a)) (q (w 0x34c43a822d01d9 0x34c43a8885014e 0x7840708d64814f 0x359a06ec28d100a) (w 0x21ea076ca5f052a 0x3b443a84651baa 0x3b652f8295110a 0x1ae4339848b041d))))) (q (q (q (q (w 0x1f4c3e187f10d6e 0x17ec3dc8a85133a 0x219c43884a90b96 0x221c441861b10fa) (w 0x44615c82f4821f 0x2984648822303aa 0xecc50441138b82 0x88c4448a5509b2)) (q (w 0x1a2c2cc8a11063a 0x21dc3428689153e 0x1d1408080cd0192 0xaec59c80e70902) (w 0x8d4116823711aa 0x3d441482fd14be 0x21dc26c8a96822b 0x2fac080888901ce))) (q (q (w 0x17243a283b300ba 0x170464885c70226 0x44e07a882905fa 0x12043a280c9153d) (w 0x21fc508804505f6 0x297c46a822d046a 0x172c3338884822f 0x1f7c2fd86bd0c32)) (q (w 0x22243c08a0515ae 0x21e461288748233 0x46425a8c331bba 0x404073887709b2) (w 0xbf4441822917d6 0x12a444380f51052 0x9ec2cb81131102 0x8dc46a822d046a)))) (q (q (q (w 0x88c444811514be 0x158c6834125822e 0x116443c846710f6 0x23546ee8baf0962) (w 0x21d452f8235046e 0x4be22c887a8257 0x4e623384cf0aca 0x186434586e91555)) (q (w 0x2b5c3ef85fb0d76 0x4e433c87d5151a 0xbc0498875100a 0x9ec15583311bb2) (w 0x1d1424081fb1a12 0x8dc44182350452 0x235444482fd14be 0x21e42b4859e8273))) (q (q (w 0x221209ec3f107f6 0x1af455585cb1572 0x222407a82fd0d76 0x1a3c3a1413f85b2) (w 0x54633c8673038e 0x4f443a856d089d 0x16cc2ff83b307e2 0x4fc3ef87a9150a)) (q (w 0x7bc1378a1105aa 0x4e415c812503d2 0x8dc441822d0452 0x220209ec8d514be) (w 0x165c46a813d13c6 0x4f652f82370cde 0x7a40fe87a907bd 0x88c35e81170fbe)))))) (q (q (q (q (q (w 0xbf452f88d50b92 0xb6434141599112 0x7bc0fe8a110b32 0x8dc46a82bb022a) (w 0x4f208aca5f045a 0x7bc508831302b2 0x7f444084a9045a 0x19bc52f823711aa)) (q (w 0xfdc5568150827b 0x16cc64688790f56 0x13241d9846708fe 0x138443d8565099a) (w 0x222409e84d109c6 0x2ec16183130952 0xbbc3a28a111102 0x7a40fd81ef03fa))) (q (q (w 0x21bc1b5887d10e2 0x220c11a822d0452 0x3d44148a5f046e 0x133205dc8d50cde) (w 0xbc26884e11126 0x4943a281390902 0x12a407a88291112 0x165c13d81131102)) (q (w 0x235411682350176 0x4e63378a5f046e 0x4e409ec31d00b9 0x297c11688d50176) (w 0xbec19b812a8177 0x1d1c08c8481100a 0x77411187451bb2 0x222408b812509b2)))) (q (q (q (w 0x44c44084a9027a 0x8b411488d504f6 0x20a417e8883046a 0x8dc337859701ea) (w 0x44e05d887714be 0x172c30c8db31109 0x1ea454285af0bf6 0x13640ac813f0fbe)) (q (w 0x220418984a91112 0x7bc0fe82eb1422 0x8a446a811303d2 0x297c11b8883045a) (w 0x21dc33780f51052 0x33a452f40bb8176 0x13844c94113862a 0x1bac297857710f6))) (q (q (w 0xe2c0c1819d0d16 0x12a43798ccd04aa 0x2e6c44085cb1562 0x3d441482fd0b2e) (w 0xc644448081110a 0xbac15589cb110e 0xc3c508834f0676 0x21e423a86f4822f)) (q (w 0x212403a814500aa 0x1da43888703068e 0x109c2d883d9127a 0xa0c130825f04c6) (w 0x1b5c1408661091a 0x2a3450b87070cee 0x1f843f387e90f52 0x1d6c35c80190fbe))))) (q (q (q (q (w 0x19c4458aab0e8a 0x185c30c862f07e2 0x16a42e585950c22 0x222443e886710e2) (w 0x1560998887047e 0x138443b8a3310f5 0x21aa03ac82909b2 0x18444408c2b00aa)) (q (w 0x2a3433a85871736 0x2aac03a86bb0fbe 0xaac17581171996 0xbf419d833f18b2) (w 0x2224040888501ea 0xd3c4e588870632 0x139202ac30f1422 0x14c4424887b0362))) (q (q (w 0x1f8450b8a470a6e 0x1cea08bc081110a 0x147c43c853507ee 0x1da419e858708ce) (w 0x1c0c15d8b790d0a 0x2aac34a8697110e 0x21c437989df1116 0x8fc444887d10ce)) (q (w 0x1a2c11888830452 0x1aec35e84410baa 0x204442882905fa 0xc64444834f00ea) (w 0x14dc424411981ea 0x1d140a3814110f2 0x2e6c1758201067a 0x221c2548a471102)))) (q (q (q (w 0x186c2fd85870d0e 0x222404088851116 0x8c4441822f0452 0x1f7c5428319069e) (w 0x15408c87e1142e 0x21ea092c30f1422 0x14bc2bb812b8ae6 0xe2c0c1812508ee)) (q (w 0x4643f489eb0de6 0x154124824f00ea 0xd3c18c888901ea 0x196202ac30f1422) (w 0x349417d86890b76 0x52c00a80c910a6 0x5846fe887b0a8e 0x1a2c0c182bb101e))) (q (q (w 0x33b41c58477199a 0x8b4124822f049e 0x20407a882905fa 0xd3c18c8889061e) (w 0x332437541198de2 0xf9458441258ef6 0x4e626484cf147e 0x17c1d981551461)) (q (w 0x201443c814b149e 0x20444281b9169a 0x584099888718b2 0x2224414887709b2) (w 0x18e45a081250272 0x21fc378833b05da 0x333412a838b0dd6 0xc3c508834f1396))))))) (q (q (q (q (q (q (w 0x54607a831900aa 0x22041d883c70b85 0x1d142e485cb0016 0x26740a4854b0d7a) (w 0x15cc65d879b10f2 0x21dc26c815110f6 0x21fc37586fb0272 0x221407a882905fa)) (q (w 0x316437888890102 0xbac0998597110e 0xe2c0c1863905da 0xcec0928ccd04aa) (w 0x15408c89cb1682 0xc641878a11069e 0x37f42be887a82a3 0x54434586df111e))) (q (q (w 0x333412a838b0306 0x20a417e81191396 0xd3c18c888901ea 0x154378830f1422) (w 0x8c44e58cca8233 0x194c5b24151869e 0x11bc25488791102 0x1f7c54686770cea)) (q (w 0x132443b84d90d76 0x223c15582ed024a 0x272c5a0833b110e 0x1bac31c824f0d16) (w 0x54408c852f08ee 0x222407a882905fa 0xc3c508834f0632 0xe2a08cc0550de2)))) (q (q (q (w 0x20444282551b86 0x97c2fe4159869e 0x2124292820507e2 0x21e433b814508ce) (w 0x2a145468a170e0e 0x1f7c3f087e7022e 0x186c43e886710e2 0x96a08bc081110a)) (q (w 0x15fc3a2838300b2 0x13441a781591742 0x1364270887710f6 0x21ac43a81170d76) (w 0x2ac444086550ca6 0x20a417e88830b2e 0x2224040888501ea 0x2d0444586f1047e))) (q (q (w 0x2aac19d82ab18b2 0xc641a789cb110e 0x22146e1858080b3 0x221465381178102) (w 0x193c43a852f0102 0x566378852f00b2 0x193c00e811710e9 0x222c37880590ca2)) (q (w 0x302443c405982b2 0x11bc2c386191106 0x19dc33a86d7148e 0x1f7c3f08a8d142e) (w 0x20a417e84d90d76 0x302c441411781ea 0x15ec54684e50cea 0x10ac35d85090fbe))))) (q (q (q (q (w 0x134425083e50862 0x21dc26484cf0272 0x56402c8cc9022e 0x221c15582ed1556) (w 0x21fc4e58b410676 0x20444280f505fa 0x1bc41a783191112 0x98433040599116)) (q (w 0x21d208bc5cb0b5e 0x5664408dc30ca6 0x2a143d687c3022e 0x221430d85fb0f72) (w 0x12a40ac41178102 0x220c08b85870d0e 0x924118886b0716 0x222c02c8229045a))) (q (q (w 0x28441a780550232 0xc6418788851112 0x2aac08740558102 0x4f466e8889110e) (w 0x8a41168271008a 0x1dac32886d110fe 0x1954440864b110a 0x2eca02cc05514be)) (q (w 0x1fc433a86d90556 0x17ec3dc8a850fa6 0x3dc13a41178b12 0x524501887881ef) (w 0x27cc07b81fb0e8a 0x34436c88490fe2 0xd64128813308ce 0x272c59e8b570686)))) (q (q (q (w 0x220c30d876b0576 0x46632588850ca2 0x9d40adc2451989 0xcfc62c82eb01ba) (w 0x21d432588850676 0x29a0aeca5f0cae 0x1d5a053ca5f05d6 0x51c3a241978a6e)) (q (w 0x7ec0cb88790292 0x29c1a080f70266 0xd0c1ac82511092 0x1646738a1102ba) (w 0x195c442888310ea 0x15452f864b0ca2 0x1d140a3887880b3 0xd04099805f032e))) (q (q (w 0x29e1ac88490686 0xa2443c81470681 0x21d46ec8097100a 0x297c116886f014e) (w 0x1652053c3591092 0x2a0430883f1122e 0x94413b81fd04b2 0x2d9c442415d845a)) (q (w 0xbac0ae8883014e 0x94456c8277005a 0xbf416a8a11045a 0x154437836d14be) (w 0x36c44240a780b2 0xcec070828d05d6 0x297c0f0822d197e 0x576053805900aa)))))) (q (q (q (q (q (w 0xdec6198d4d10f1 0x1fac3ef875d140a 0x68c43b84d90d76 0xa6c3a288051a12) (w 0xbec44280e70192 0x2aac13f8267021e 0x166434388870176 0x3d441482fd1102)) (q (w 0x8a444486d110de 0x67e52f8237046a 0x6a63ef84671729 0x17242cb86bd0d0a) (w 0x21dc52a85c709b2 0x3243a28d090066 0x67c0fe82fb01ce 0xcec19e8235046e))) (q (q (w 0x297c07a882905fa 0x1364619419f9112 0xc4c16c819e8383 0x29c0ae80451422) (w 0x16602a887f00b2 0x29e08a80bb110d 0xcec17d826704e2 0x358a05dc05514be)) (q (w 0xabc65f80e1051a 0x297c43f804501a6 0x5761ad8a10822b 0x56c0b9419f85aa) (w 0x45432580dd110a 0x34c1168875067e 0x21fc15c82eb008a 0x222c0cf805514be)))) (q (q (q (w 0x198c37440d380b2 0x12442a041159572 0x12cc2b9842702ae 0x27ac1bd811d1866) (w 0x1fa43ae871d140a 0x4fc1db87eb0fbe 0x220425485ef175a 0x21c444385970b8e)) (q (w 0x222426c82fd10fa 0x155443d81a7110a 0x222c0cf8a1105b2 0x295209fc0f51052) (w 0x1a142cc84671756 0x9fc08a813f16ea 0x33b443b827b09b2 0x342401580331112))) (q (q (w 0x28443a2813d05b2 0x8dc06480e705de 0xcf405d822d046a 0x222c0cf80d30676) (w 0x1544378a5f00b2 0x15607a882905fa 0x87410b80a704ed 0x16602a831514be)) (q (w 0x3424053c5d710ed 0xbec06480e70e8a 0x3d441482fd067a 0x221418e8889042e) (w 0x21d432a88810c96 0xc5452f80590cae 0x334467640bb80aa 0xaec3ac88870952))))) (q (w 0xbf411a80bb0556 0x195444085cb0ca2 0x192c442831d1112 0x15418a8a5f00b2) (w 0x177 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,8633945521841346060318),(14,1008901982431969310),(16,596754804426781467364139712541),(17,132504104648879),(19,72846562151259137266540712),(20,109412682498185),(28,9298172429181061095470),(30,6752296552731505672222),(31,71031181128433539816243230),(32,6789226074074460012574),(34,1026921332368310440),(35,1090000867967975594),(36,103366039675027),(37,846774597890318483),(38,869295893890867230),(39,455599717668964420971596595229),(40,1085463728873414798),(42,101717107867678),(44,130854300344350),(46,9187302802008441143326),(54,616567892894602463990108176414),(55,589315076039839827179676508190),(56,869292596027170963),(57,97867944616083),(58,1071940282318790686),(59,8412584592956965920913),(60,564558995337244383837038583838),(61,616567891160387844679736287262),(62,8412526040113757872262),(63,1491104),(64,1974465),(67,58337423088457739813519406),(69,106115221545133),(70,1071980420265492622),(72,9298240000218438680622),(74,589328072877929989267420168330),(80,828762948696883347),(81,828715659964956701),(82,8929246549407895470222),(83,4340735270826919321958854617669654),(84,8412539549813128274074),(86,1135041812513890484),(87,788223404620783751),(89,896317493198766215),(90,133603012305031),(91,497712046973484638866670493838),(93,846778447053545502),(95,824258249020907674),(96,68613661539609205741576364),(97,121508115734677),(98,14631223386),(99,71939498851666691194478760),(106,103365502689419),(107,8412544060559849742471),(109,55314813387009087750676510),(110,1076457629466075166),(111,846778447053537447),(112,132503232192542),(114,8966153548904489427118),(116,1135041812513841332),(118,864788446575837201),(119,276898478962457506218146157910980581873304172648218649),(120,698138216188919838),(121,1135043461781430389),(122,1515673),(123,55314924080989278437687326),(125,1121528811319910573),(130,76171477310752275358351477),(132,117659959230615),(133,8781708650907428405454),(135,4908922517805486298066573116915742),(136,101167352037523),(137,1071958428422062249),(139,420937396569054849065984778282),(140,4929217324340947711801869342769182),(141,1117005965339533329),(144,124806650757288),(145,1715935237420761138),(146,76473708765672976156090523),(149,12987516684791496048670),(151,123150604156945),(152,9298249016208954138736),(154,20280677075272578413384448996602813945916785139734),(156,68916963067816319242567830),(167,106115221553213),(168,9335169523210190774445),(169,113259362263070),(170,113813011087502),(172,8818412950479518351390),(174,1139514621654532126),(177,927821796849270862),(179,66801121396443998319747208),(180,1080969473349656640),(181,9150566931049000927325),(182,7084346957657122021440),(185,56826339641450344322777230),(203,309519165923762284773637333018),(206,36574286205938771480215602),(212,1697973063901700118),(215,1013422079767593006),(218,3514715),(224,103367622207080622914215958),(225,14462490573459618586630),(228,1085464278964977830),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(235,873793445264703622),(236,69520355895311878990446726),(243,107214464712872),(248,1135039063466533059),(252,614090803816416130059610947782),(255,1687734),(257,95667310641286),(259,1035927981128999046),(263,34714767393885933500583382057903757640672481845282),(264,1135020364117450769),(274,123159128162448),(277,116009685147786),(284,1062978716488294539),(286,1053937981860438154),(288,247606445894493750965576155146),(297,589328374592853538113527865511),(338,16175161566),(342,1089984369185931377),(346,103366039625875),(350,999919527894007947),(352,1089971177462849682),(354,8781627543777904312454),(356,1099011914909573335),(357,71938207539045836545974441),(358,16175022273),(363,8633945521841614766254),(367,134702322565274),(387,7121289990348647784615),(390,7121271975400785174695),(400,287236849347498364010905354266),(420,1094498966211616915),(457,98967724851368),(458,977398780709625990),(462,76171514204269013099806900),(463,125908511481958),(464,1085473625686335657),(479,125903880405126),(480,9187568539678377894089),(482,73148535482366097423524041),(485,9335052420825128337562),(488,963883583378350214),(489,1035941177416278150),(490,2535588437306359771240771785031718),(491,1035945575865442438),(494,299612925378793142669138927638),(497,2454458798891753094050231674617904),(500,12215091228),(505,9187505493132019597506),(506,309521584107469916310260129817),(508,968375087236792473),(510,104576031414278396255133725),(516,13825917105),(523,981897982156300426),(524,869298094524981417),(525,1026919682765324456),(527,12215099422),(535,1121502422705234089),(537,8670987648019868278922),(548,101167352135815),(552,824256049930616982),(553,15772475614),(564,927837188333617169),(566,8855234388183685062800),(568,16912859260),(571,139104060408001),(572,15973753051),(576,1071953480082710663),(577,134156727582867),(578,981902380739747986),(579,1089988771796639890),(580,1089990970819895442),(591,981896331814846620),(596,1089999759597133854),(597,623994928667413969166757707983),(604,103365838323851),(608,130304745816237),(619,1121530462130938039),(627,9187505488733838868674),(628,1080992019110232231),(631,13825917006),(635,8781523980779362050218),(636,9187505488733100589209),(646,41875732793879927379801613684080050376),(673,1013428126947156118),(678,9335079443522806939842),(680,2170475350252355925755882562535503),(681,886438216774531133957932179486),(683,1089974476131958952),(685,9335079443521531822237),(709,71939498793112749145948328),(710,113811266068619),(711,968389382498762887),(712,15436529766),(713,67103352950441142543122578),(714,16242229475),(715,16242262243),(716,15705358563),(718,41875712504037241222968509138829836318),(735,614090803816416130059611087046),(744,74054860457265503704383520),(745,309521584107469918509283385369),(751,6420192083717357494302),(756,74961296842309258497875998),(758,1491023),(759,1117024664621465768),(760,1080992019110232232),(761,16174817440),(762,1117024664621220008),(771,1067476821644869837),(772,5111781311830583937523975525310631),(783,76473708765689468830515373),(797,1135039063399416012),(799,1080994218401956012),(800,129758144315567),(815,123157517049873),(818,623996742166819328860989325481),(835,9298276039463032791223),(846,1715922041670615066),(850,123706736386201),(854,1135043461982863540),(855,1117027414004367540),(856,1135041812513849524),(857,9298276039463032750258),(864,9187582063123052830896),(866,131957033476281),(867,76171514204269013838307544),(893,1053963822531436699),(899,3481969),(900,3547423),(901,1562817797422809148),(902,14499591230488700059682),(906,999917328870269063),(910,3547417),(915,1085498367650685073),(917,12654610566797003505678),(918,129204361674894),(920,129204563075226),(921,3039575),(923,1071970522513064075),(928,8929034874177625145458),(930,80273610948638),(931,71937727887666722817318942),(932,1801469541252227090),(933,284755528844466903997535723546),(934,1035908187906162790),(935,1089951383434608754),(936,1080944184179867760),(938,702641815480746012),(940,5111781309108619257439356522528798),(942,3547457),(943,1116972981198831736),(945,1053922586415644778),(949,16040878255),(950,8265136760399987286172),(956,3481935),(957,136355885244595),(959,9297942706013082640430),(961,1661896989761962044),(963,9298276039463033012434),(964,12802184519386679918606),(967,1562792506373488654),(974,8781650092016033718411),(975,1080987069697081390),(976,8929296118144344219787),(978,1026919683100868776),(980,3383655),(986,1860046026913366058),(987,3416427),(989,16443154602),(997,1094495120404332698),(1000,1616856045618741298),(1001,3449203),(1005,819754099772031030),(1006,1544778107864006670),(1009,127008023109834),(1010,1035943925054292115),(1014,8043627190735321923730),(1015,133605831188693),(1017,1094503914685259949),(1018,133605831123122),(1023,1103514963975757970),(1027,8043627190734315208842),(1031,8966171562752638926986),(1032,131955220938849),(1037,1035951069262127206),(1045,684627416971264024),(1049,106115020226720),(1051,1117015867252736089),(1061,1053940181017772170),(1067,1135030266030686301),(1081,1121502422369697965),(1095,1117027414004408500),(1099,864771402066083904),(1100,16175128798),(1101,810743601982406702),(1102,963869287847886934),(1103,981864992377716826),(1104,1008886590141939808),(1105,7932924206094562181166),(1106,15503966415),(1107,139102919147677),(1111,68009198580250196396597294),(1112,133602609111123),(1113,1135006073687965820),(1115,2089306092920087586909012038434833),(1130,1573046),(1141,8301755477835395612701),(1159,8265123215508995563547),(1160,3121499),(1161,9335079445721964413122),(1168,8523395656836184391697),(1194,8929205985121787617370),(1196,9298248997517256466510),(1226,9150621011627119288416),(1227,9150666047626010296409),(1228,783720353071489158),(1230,3449209),(1231,3088753),(1232,9335174029561080512725),(1233,62568626568108447523151926),(1234,1040450275608510671),(1235,284755528881373903497283764246),(1236,139101174382762),(1237,13872496542763753201752),(1238,8633945522390900760714),(1239,36573843430029008950460454),(1240,123706736386193),(1241,79172421296158),(1242,1121502422369714342),(1243,3481959),(1244,72542670448848202592682128),(1246,98417968562207),(1247,1661887643309064234),(1249,1117024664016781432),(1250,828762948495417479),(1251,828762948696940713),(1253,133603280740522),(1254,1071978770997559367),(1255,552179897212756986745675104394),(1258,132504104575136),(1259,136904298954967),(1260,36574175493949131160223792),(1261,309521583996834513706558095408),(1262,1071953480082833547),(1263,139104596893867),(1265,8781695141208057634991),(1266,29319845722928921511723030),(1267,3121505),(1269,3514721),(1270,1121520015226888345),(1271,1085473625417785504),(1273,3383643),(1274,2892123),(1275,1134987379708313724),(1276,1139531664957218976),(1277,1076465869292830766),(1278,122060556427459),(1279,16980418780),(1280,3449175),(1282,3383639),(1283,104576695564619044209549341),(1287,29319808829438021958082586),(1288,98967590600734),(1289,1139516820342284448),(1291,3416445),(1292,9187573042176412975271),(1293,7896075762191498395694),(1295,9298028306845622304814),(1296,16980418748),(1297,100616656593031),(1300,1491118),(1301,1004406082742042763),(1304,113257281208337),(1306,106115221569709),(1307,133606032556210),(1308,12617924747),(1309,8264911540831501680686),(1310,1071985915743035558),(1312,1040449725315760270),(1313,14899863727),(1315,114852565094406983399596124),(1316,15973753039),(1317,3416411),(1318,34759975017706604842237978),(1319,34760011924706101771681818),(1320,31435871735624143372337174),(1321,1035945575462789254),(1322,1044962120432017583),(1323,1040432130981970062),(1324,7637740267719808303134),(1325,8929088872837496332352),(1327,1573038),(1328,130857387450534),(1329,13208413754460270542886),(1330,783706608773414958),(1331,9187577558973266985127),(1333,1035923583082487942),(1335,8781519474430888452238),(1336,103366375415978),(1337,106115154485418),(1338,16711983288),(1339,101167351906451),(1340,101167351931027),(1342,9150593984535890436142),(1343,15033876576),(1344,1071985917487980717),(1346,3383659),(1347,3088747),(1349,1116994424628682904),(1350,3383667),(1353,7637740255073209688094),(1356,1080981567977562198),(1358,999912928475013255),(1359,12416622746),(1361,2028448957264014187361744988487686),(1363,13872496542212319518776),(1365,1135043453391888414),(1367,299616552599090951114170499154),(1368,41875712484230805057375261561979338782),(1369,1860050425496748082),(1371,27808651554922487624187926),(1373,13208413754460270772294),(1376,14020088512500852293692),(1377,14020088509751603503133),(1378,1071985919098314891),(1379,1071985919098216587),(1380,131956429406352),(1382,9039913523944877555868),(1385,139102986403957),(1387,3481963),(1388,1071960626908471438),(1389,932341341543014542),(1393,9150688575525389566132),(1394,122060489121946),(1395,2028463814962558657141726528421898),(1396,9298248963432396005392),(1397,139104597278913),(1398,8781695119764224868416),(1399,14020088508102268911676),(1402,15772426447),(1404,309521584070549423607439925273),(1405,1080969468987310097),(1407,106114214731921),(1408,12765709898993713274909),(1409,68917073748282960992862402),(1410,8892402596458196713614),(1411,1085466478122491934),(1413,70125667395848190443806784),(1414,864770300876283968),(1415,1080969473349509184),(1416,74962293218737005958824136),(1417,8412728726839155589314),(1420,16175055023),(1421,9150449853405299318936),(1423,1697914241036337190),(1424,5111783787408652626005325860470984),(1425,1612380482799722594),(1426,36574286124867380446691360),(1427,9002983991055238496320),(1428,71939277531271850311139392),(1429,75264635363109006095352008),(1430,1121515066820534441),(1432,69519986937908557633470598),(1433,1080992019110232241),(1435,3039579),(1436,133602945056918),(1438,133602945089690),(1439,284758853980834210783664201807),(1440,106114483306650),(1441,106115221528736),(1444,71938244396500788295458962),(1445,129207314800838),(1446,1139544861244612796),(1447,134706416558269),(1448,1139544860908757171),(1449,309521584070549424159477661725),(1451,133605831098551),(1454,869298094457725081),(1456,999917328870326343),(1457,1035925232752582790),(1458,70730351792736862400528588),(1459,72846562133239790954676270),(1460,73148203422957272563351750),(1461,13356005721448725102666),(1463,869298094524833945),(1464,29319845736440270149648410),(1466,1139544311555596466),(1467,783705507583762478),(1468,134156727894199),(1470,15772401871),(1472,783705507583615022),(1473,1008901981626556462),(1474,869298093987963025),(1475,869295345343209638),(1477,569519823323580325634753282182),(1478,1094503914349478027),(1480,1139516820946133145),(1481,1076488417939357864),(1484,134156727763127),(1485,74962256325246109491724454),(1486,139101174317210),(1489,9335151511563211866284),(1490,103365502804107),(1491,129205234016395),(1492,1013416031648415897),(1494,36574175471427834488602680),(1495,103367400792108542938767439),(1496,129205234147482),(1498,129205569691802),(1499,1085473625686343849),(1501,3514711),(1503,579423041886100374585972310154),(1505,4908922547125590342974219367334092),(1507,133603012305062),(1508,1121502422705299632),(1509,999917878962176135),(1510,37782916796574629366071325),(1511,136905573728345),(1512,576949579732942313738684973250),(1513,35063091988392191936053318),(1514,76171514204260216671240372),(1515,1139547611097038878),(1516,139103993299117),(1517,616567892894588977933727752392),(1520,8486331036855090659496),(1522,16980091054),(1524,247603725590029681966163705866),(1525,100616455241875),(1526,100617461932186),(1527,8781695141208057634985),(1529,1121523865061089449),(1530,1121523315305275561),(1531,123709353738286),(1532,284757342233196325944452268046),(1533,67103352950434546278785162),(1535,616567287988934789903635005634),(1536,29319808829433623911571482),(1537,1067475172176052429),(1538,2170460493158237499332609477705757),(1539,133603280740506),(1542,106115221553325),(1544,136904768422005),(1545,1044962122311327951),(1546,599230082514666463382942113997),(1547,1139544861915447469),(1549,1121502422705299616),(1551,133602072543379),(1552,79172421148702),(1558,1666466560019677234),(1559,1080994218402029740),(1561,12618090910408166268950),(1562,12618090910408166268998),(1563,72241435275770306198257839),(1564,1080994218401956011),(1565,101167352037427),(1566,76473745654669069155442734),(1567,1089988771796639923),(1568,1139544858761240749),(1571,71939757254718455763255434),(1573,76473413581726355199271084),(1574,869295895300276381),(1576,37783211944479808718897181),(1577,15532703509397612847192),(1578,1040428282691272873),(1580,12617859219),(1581,100067639132328),(1584,702614870398582801),(1585,123152885858321),(1586,132506990272685),(1587,9298023808193931911324),(1588,824252201505603735),(1589,873796744135131270),(1590,69521425950599287017750671),(1591,69521425950599287017750662),(1593,5111783787408652626005323712725159),(1594,1094498968963571890),(1596,981870491076845706),(1597,1040432681274695830),(1598,39549157744366023161490262293113553030),(1599,1040455773166624934),(1600,76473561110659443088392348),(1602,15369437304),(1603,1139540460714762419),(1604,132504104665261),(1605,1049460773398061206),(1607,76171182144862937689702554),(1609,41210976767120716790848391944898527378),(1610,8855094760100280189025),(1612,599230082477750450636423577739),(1613,999919527356743773),(1614,1080994218401956017),(1616,13651113095330943262770),(1617,76171182144862937689718954),(1619,123152886259742),(1620,131956429406238),(1623,16107618416),(1625,113257281757214),(1626,864790096045736000),(1627,8412584591307564245127),(1628,564559297937638673671957897362),(1629,299616249703458678613349761050),(1631,71938023053586852381786142),(1633,131956428365854),(1635,8818512056613516525702),(1636,133055739748507),(1637,1139547061408850093),(1638,9335169527061367193780),(1639,824256600088977543),(1641,72844938756707061037490322),(1642,7084360468456138932288),(1645,864770299802542144),(1647,11946795162),(1649,8486466149785069477952),(1650,1080969470195269649),(1651,12416622762),(1652,1071958427885191337),(1653,1860043827621675046),(1654,76473561178222231981219978),(1655,9039990064794825138206),(1656,139104395583661),(1657,1071952930192703630),(1658,1008901983706931246),(1659,833262149740863630),(1660,1080949682140356636),(1661,309521584070576447955660963865),(1662,6420169582762187407393),(1663,74961998034795331998515350),(1664,132506722099376),(1666,16443154571),(1667,70730351788228314701971594),(1668,968374537145409671),(1671,1058473471284658342),(1672,8929070910122409279634),(1674,1562812850090164274),(1678,1139547611231781052),(1680,27808651514382943346966542),(1681,1080977171944701998),(1683,106115221594272),(1684,8523400168137091833995),(1685,1067475718978773158),(1686,13577348635934797389872),(1687,76473413374559122804301996),(1688,58337386208482036852465718),(1689,139101174431920),(1690,100065357152390),(1694,113259362131998),(1695,1139547607875846313),(1696,1121502421899878560),(1699,8191327261708562120734),(1700,999920078253867165),(1703,1089999768119959582),(1704,12765628834750780792858),(1705,16308920494),(1708,1121523865061171383),(1709,1117015863091470423),(1710,869295345208991904),(1711,869295345141883040),(1712,9150449800622499168281),(1717,7932924193449306013726),(1718,1670904189016703036),(1719,1873554626503786534),(1720,1094503367748239538),(1721,1139516820946280621),(1723,591788233895120311053086605338),(1724,15772401839),(1729,1121502422503882782),(1730,34760233285634986286137366),(1731,1071984816164249742),(1732,589330189051624733917454647434),(1735,8560298174177856389209),(1737,7158183473546855112838),(1738,15503966383),(1739,76170591776981236353024093),(1741,1139516820879220912),(1742,869298094457921712),(1743,4827778044664619290737872855204008),(1745,616567892451844588970341572791),(1746,557140422082090715004756181126),(1747,623996741945458426917663637672),(1749,7121276478999942758446),(1750,132507124932784),(1751,569519521424225365398324953222),(1754,828762947891355783),(1755,589315076039844344524541345822),(1756,75264635363083714307678375),(1759,6457004516968699125790),(1760,62266136728183370511425566),(1761,869283246352490526),(1762,71938244396500787288752267),(1763,1035941173657477222),(1764,1117005966950203505),(1765,299615645461891783585207615510),(1766,963853893275631759),(1768,927847636915855390),(1769,8191345276104118845470),(1770,15101190319),(1771,122609438769182),(1772,932341339932188702),(1773,9187523484988258820246),(1775,9002839832431151603742),(1777,71939498851661743459262606),(1778,69521647212432485109850214),(1779,69520060747404500412448832),(1780,1116991675178483832),(1781,7121276479000144109688),(1782,12765628834200420999194),(1783,9298249001915302977622),(1784,13355924648408021327914),(1790,36574286124867378299011097),(1792,9039904513996642492566),(1794,130856983937054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1346228 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc0ce843115a5 0x333444384a90556 0x2ec55889cb0676 0x19440ed81dd05fa) (w 0x195444085cb0ed6 0x192c442831d1112 0x15418a8a5f00b2 0x32a4283857c8177)) (q (w 0x10b4294848918da 0x18fc37283a70756 0x13641dc8bac81a7 0x12242a38ca6822b) (w 0x45443b8c6d0936 0x67434580d30dce 0xbb419988870952 0x9d415582bb0572))) (q (q (w 0x20a417e8ab101ee 0x87410b81db01ea 0x21d43b586510de2 0x195444085cb0cae) (w 0x192c442831d1112 0x15418a8a5f00b2 0x34246b540d38176 0xcc417d80e7014e)) (q (w 0x21d405d80d3046a 0x195432b88851102 0x297c44480590c96 0x15410b8315063a) (w 0x15607a882905fa 0x375413d8a9314fd 0x3d42f484ef0cae 0xe0c5148023195e)))) (q (q (q (w 0x16602a88d500fe 0xe9c16c8c390dd1 0x29e11185f5065a 0x1bcc13d844303fd) (w 0x16444086550b8a 0x8b46c180a70706 0xdfc000888b046e 0x2354514802300fe)) (q (w 0xcb205dc0f500aa 0x360c05d82171896 0x8c07a822d046e 0x235403f837f1452) (w 0x2ee02a80011116 0x1a043f7851b0909 0x32fc34d876b0dd6 0x1642c840d3865a))) (q (q (w 0x34c10b832718aa 0xcfc19d8c590582 0x28a407a80bb19ce 0x235403f837f0706) (w 0x16602a80011116 0x7fa05dc5590295 0xe0c51482770cae 0x164a069c8d500fe)) (q (w 0x37f453f85650af6 0x2f2a07bc1830a5e 0x1aec26880750de2 0xfec2fe87b9133a) (w 0x1f2c2c784ef018a 0x11dc30c863f085a 0xbf46888d3501ee 0x220c02c80f51052))))) (q (q (q (q (w 0x44458ba30d16 0x28a4011807f06fe 0x1aba07bc05511aa 0x4f65d18ccd185e) (w 0xcdc3bd82bf01ed 0x2e8c11a82291112 0x222c07a8a8b046e 0x8c03f837f0002)) (q (w 0x3de02a88d51452 0x16643b583cf0b89 0x55e02a841e827f 0x34d40a5813f18e9) (w 0x3014277413f9452 0x161c2b2856d14fe 0x31434486f300ea 0x3240a380d1198e))) (q (q (w 0x3dc19e813f000e 0x220c11a82290306 0x8dc0ab83e9014e 0x222c07a805901a6) (w 0x8c03f837f0002 0x15444488d51452 0x29c16c813c814f 0x2a2c06982371746)) (q (w 0xdfc514802301ea 0x444588d500fe 0x5840a540a780aa 0x9d437582c900be) (w 0x2d0434d876b18b2 0x360c2ab8cbf045a 0x28a405383270646 0x235403f837f0706)))) (q (q (q (w 0x16402a80011116 0x584002814a814f 0x316437582c9040e 0x2d0434d876b0caa) (w 0x360c2ab8cbf045a 0xdfc1c18a290646 0x444588d500fe 0x29c10b805900aa)) (q (w 0x2a2c697832c80b3 0x222c053821700b2 0x1fc000802306fe 0x3d402a88d51452) (w 0x1f7c1748cea80ab 0x172c25486b9033a 0x221c3458caf10da 0x8c1a98ba30d46))) (q (q (w 0x34cc1488d7318b6 0x28a402a80011116 0x2e6c440405991aa 0x2224436830300b2) (w 0x1a8c2cb826b04ce 0x316c01183531746 0x222c69982911ae6 0x8dc46a80550002)) (q (w 0x6dc32f40599452 0x32bc03f80591052 0x34cc14b88050046 0x235402a80011116) (w 0x147424f40599452 0x2542b3879c814f 0x32bc232840914fe 0xe6c46a8a290046)))))) (q (q (q (q (q (w 0x29c30b8297100a 0xcfc375807f02c2 0x8c3dd8ba30ca2 0xa446b98c5b06a6) (w 0x154000888b1a66 0x16404ac8d51452 0x2e8c11b809480b3 0xa4462d80590d52)) (q (w 0x222c1a98d331ae6 0x235451480010046 0x443a2402380aa 0x128436540598016) (w 0x12bc6a340958d4e 0x16b428985730766 0x1f5c4db81b513d6 0x221c25486750faa))) (q (q (w 0x2f2414e89b2818b 0x176c52f8045110a 0x1b3443f8a5717ea 0x21d2069c02300aa) (w 0x16b428a8b8b0876 0x1f5c4db81b5018a 0x220425486750faa 0x221c36685c901a6)) (q (w 0x28c15580231396 0x353c33a40c580aa 0x21dc43a8a8d0fc6 0x15cc23783fb0f2e) (w 0x3142688a0f1802 0x1ba434580471106 0x10c4051800500be 0x212405388790296)))) (q (q (q (w 0x21fc2ad854d0762 0x4cc19d82ab110e 0x33242978c5900b2 0x8c04a833f1396) (w 0x12a455940c580aa 0x29c2b980470f2e 0xcfc02a814d0146 0xaac01189cb110e)) (q (w 0x2dc2069c52f0676 0xe24237886f034e 0x21242a7816110f2 0x20a434586df01a6) (w 0x13c428086c910ee 0x221c02a84d107d6 0xcfc09980231396 0x36a07bc0c50a5e))) (q (q (w 0x96c52f828d03f6 0x5840b287450712 0x36e01180550286 0x135441480fd0259) (w 0x14643a284c710ee 0x21242af80d30292 0x1b7c442804501b6 0x17ac1f383ed0d16)) (q (w 0x3dc36686cb0bca 0x332462c887f1102 0xcec15780c31396 0x1540118095067e) (w 0x30e06283a70ae2 0x584069c0770379 0x295452f83891792 0x178436683e50a02))))) (q (q (q (q (w 0x21fc2b880c50186 0xcfc19d802300aa 0x12a41fd83208187 0x55402388751106) (w 0xf9c34586df1102 0x17c36686cb0bc2 0x21e424f814b09f6 0x21ec2a389130ab2)) (q (w 0x15443f852f0186 0xaac01189cb110e 0x16419f81330676 0x13dc52f404798b2) (w 0x114378825510e6 0x1bb419d85eb0afa 0x28ac6998a5e8187 0x114274814b0442))) (q (q (w 0x181c31c86330ac6 0xcfc19d80c30762 0x1bac35386ed18b2 0x195c65940c58d9a) (w 0x34cc06dca5f1692 0x18cc02288850442 0x8c02a887f0c72 0x21cc06d40f780b2)) (q (w 0x17ac442804504aa 0x21ec07b83b10bca 0x15443f86cd018a 0x16419d8023067e) (w 0x1bb437586a718b2 0x185c31f40c5808e 0x13dc677852104aa 0x21bc52f8c370de6)))) (q (q (q (w 0x316402c833f00aa 0xe240698bc881b7 0x1ffc3a5887901b6 0xe9c278850110ee) (w 0x221c62c833b10fe 0xcfc09980231396 0x134402386ed0dd6 0x212402a80a30ae2)) (q (w 0x14cc29c8ae681a7 0x17ec2b9805308ae 0x2b5c4f584610bf2 0x12a433a87d50fae) (w 0x18cc31688851106 0x28c06983b1083a 0x15443e887110fe 0x16419d82ab110e))) (q (q (w 0x1bac353868b18b2 0x220402386ed0c32 0x212401189cb0b2a 0x552069c0c509a2) (w 0x1402f887514a6 0x220c43c814b167e 0x10b4316887717fe 0x21ec1f984ed09f6)) (q (w 0x21fc06284d101a6 0x8c4e58887067e 0x1bb430c8c5900b2 0x12da062c881008e) (w 0x2eec23788750772 0xcc3eb887702aa 0x19d4073802b0206 0x18b406b84a905f2))))))) (q (q (q (q (q (q (w 0x15443f842d0c72 0x36d2069c8870046 0xf0c0aa402d805a 0x17940618cc281b7) (w 0x1d1406983b10d9a 0x229c43c833f0286 0x1bb43458881018a 0x21fc4e5833b0556)) (q (w 0x1bac3538c5900b2 0x30e02a8023008e 0x2ebc07bc7330ced 0x1344273887708de) (w 0x164443887f0186 0xcfc0a1874501a6 0x314453887918b2 0x1bb4375868b1102))) (q (q (w 0x272c19d82ab008e 0x345428b40c38046 0x36c43b83f108de 0xb406188750782) (w 0x21e43a280d30762 0x220406288a70286 0x272c443805510fe 0x4cc19d82ab0046)) (q (w 0x1bb462c8059067e 0x11c37586a70d16 0xb41e681548187 0x14cc42481430e8a) (w 0x6d428b851307e2 0x21e423786770fae 0x15b42b5887b10ee 0x15432986f30ace)))) (q (q (q (w 0x2212062c1330046 0x297c0408bc900f2 0xfcc1f2887b14aa 0x21fc1d885e10d9a) (w 0xf4203cc02300aa 0xbe42e18033097e 0x165c2f18bf503ee 0xe9c31c862d008a)) (q (w 0x1a9c06180c500f2 0x11c37586ed0d16 0x316444382ab00b2 0x21fc4e5833b067e) (w 0xe52023c02300aa 0xac37985c5097a 0x19542f18bf51bb2 0xbd417c80cb14ae))) (q (q (w 0xd6c5088be503de 0x154011804706ae 0x18c02b843680f3 0xec413a802b0e8a) (w 0x17ac11086e10dc6 0x21fc36686cb1342 0xbe4065805917ae 0x28445f281ef05ea)) (q (w 0x8c023835706b6 0x370202bc07900aa 0x9dc13a86570056 0x32c5eb88850442) (w 0x2f940f782f505f2 0x11c1ab835b1422 0x41a061c0550046 0x21ec062c4ed09fe))))) (q (q (q (q (w 0x9d4149880508ca 0x2f5c44287451b7e 0x7bc17a82f90196 0xd5c1ad8a1117ca) (w 0x11c011805500ae 0x12a46c28dd281a7 0x1cb443b87ff0de2 0x221c016810304fa)) (q (w 0xbe406580e7178e 0x15401182f50556 0x2964069887481b7 0x30c36486e301b6) (w 0x1e4440805709a2 0xbe417a80cb0666 0xd6c5f28a1103de 0x8c02a804706ae))) (q (q (w 0xbd4157839c808f 0x11c0118055178e 0x21241a88ba480af 0x297c43d801d0a76) (w 0x376c15d80ac80f3 0x13fc061c10705ee 0x154364807909da 0x1d14023888b0046)) (q (w 0x13fc06186c881a7 0xabc35840c389da 0x17c56c40db8576 0x272c08c812d8682) (w 0x1a2c44580ad1422 0x8c02384a301b6 0x7bc3a286c90f76 0x154011805701a6)))) (q (q (q (w 0x34e0fd827c80af 0x36c0f080d705e9 0x2d436484a3015a 0x8c02a887f00ae) (w 0x20452f4057808e 0x4fe0fd820114ce 0x361443a864f0951 0x149c402887908b6)) (q (w 0x15ec2bc89b10de6 0x221c26884870a0a 0x297c040888510ee 0x21ec29d801c829b) (w 0xd44424814d09ea 0x22041c38d410666 0x1b450885e30442 0x2d41f58a5f0102))) (q (q (w 0xbe407e810301ce 0x4fc17a82af0556 0x53601180550d7e 0x295c13a80e11665) (w 0x4fc17a82af029a 0x222c0118055005a 0x15c1f586bf008e 0x53658381c8827f)) (q (w 0x17c41108dbf04e9 0x28420abc88507d6 0x53403681570bc6 0x15c35f8a5910ea) (w 0xbd4157813f0e8a 0x1e2036c02300aa 0x15417c806d018a 0x1d14023888b0046)))))) (q (q (q (q (q (w 0x1ec52f406d827e 0x1b435f802300aa 0x18dc334407b80ae 0x163443a812f07e6) (w 0xabc0228805160e 0x15443f82f700de 0x1be32580590046 0x2c1c2c687471a79)) (q (w 0x50c05f412f8c96 0x14ec01082c4817f 0x21ec09780bf1092 0x1bc32580471116) (w 0x1ec35f80551b72 0x15c09f87450436 0x1bc062806d0046 0x1b410d807b1b72))) (q (q (w 0x15c35f813f0e8a 0xce2010c02300aa 0xbc40a6405796ce 0x28445838cd300ae) (w 0x8c325825d00b2 0x843dd86ca80af 0x1f442d7406d80aa 0xaec44384a900df)) (q (w 0xfc0f482f70556 0x1b4508814d00ae 0x2204365868b0b92 0x15401086cd0bb6) (w 0xb406940578046 0x17406e827c80db 0x15401681fb04ea 0x464358407b8046)))) (q (q (q (w 0x1a2c3dd83a91422 0x195436686cb0be2 0x11c445802300aa 0x466096833a81bb) (w 0x34a4096c25113b9 0x36c1d485f103fa 0x54a097c6f30232 0x4ba09fcdd9011e)) (q (w 0x37403d8745008e 0x1b34011802100ae 0x8436580550042 0x154365405780aa) (w 0x8402b8a110f76 0x3764149815280af 0x221413e827700f7 0x77401181ef029a))) (q (q (w 0x26dc2a940dd80ae 0x127433a8bd10faa 0x172434586b10952 0x1b34365888110ea) (w 0x1bc432a86570ca2 0xbd444382ab01ba 0x15c0ee81ef178e 0x164023802300aa)) (q (w 0x15f400e40578042 0x7629388790a6e 0x186c1ea8265022d 0x743788ca31106) (w 0xd445a7849d1092 0x1ac42ca83430666 0x2f1c17a8bc9110e 0x2fd410d82211102))))) (q (q (q (q (w 0x222c02a81dd03b6 0x204442886b008e 0x35642e484d70d16 0x84011805714be) (w 0x41c4f68078803b 0x8c01984c50e8a 0x15c52f80471116 0x21dc237851681bb)) (q (w 0x148408181b510f2 0x184c3a287d707e2 0x161c2cb87a10cea 0x2d0409980dd0b8e) (w 0x2f1c44382f90d16 0x17460682550556 0xbd406d83a90be2 0x356402384d700aa))) (q (q (w 0x297c04080210046 0x176379801d00ae 0x1d1403c85671461 0x272c4028c730402) (w 0x2844606834f053a 0x21fc02e86f314e6 0x8c023888b00aa 0x15c52f8081110a)) (q (w 0x2e4c518405d803a 0xa7406d88050752 0x29cc5088c0d146a 0x3564442801d00ba) (w 0x15c52f808109ae 0x11c01180550042 0x31cc0fb8a10803b 0x21fc040834f069a)))) (q (q (q (w 0x282010c02300aa 0x15400e80478572 0x1a74560401d8046 0xd5c0ae40578a6e) (w 0x154050405d9116 0xcea050c0230572 0x11bc02b40dd8572 0x50c01e8a5e80af)) (q (w 0x3c201ec02306a2 0x186433040f18056 0x1fe444187070c2a 0x2aac56083d50b2a) (w 0x22042e5888b0cde 0x28c208bc01d1112 0x221c332812f8c9e 0x20143798283022e))) (q (q (w 0xe3435289b11b4a 0x14dc03c821503ee 0xd3444588851422 0x21ac5f28081069e) (w 0x7a41a1801d14be 0x21e4033803d1092 0xbdc01887450292 0x28402a802305ea)) (q (w 0x186438541178682 0x166423386410a26 0xdea0abc6830d0a 0x1d74414830b0332) (w 0x2b0443b87fd07f2 0x21bc0ab888700ae 0x284413f834d0f76 0x14dc6bb81191692)))))))) (q (q (q (q (q (q (q (w 0xd0c02c801d1112 0x19c01e88490266 0xc43a2814910f2 0x7bc1a080a105ee) (w 0x8c17a811703fa 0x45c0f7805d00aa 0xf6011805505ea 0x2b1a02ec6510c2d)) (q (w 0x55e39681178ca2 0x36fc13a82931841 0x2840028a5910ea 0x4520adc02303de) (w 0x21dc18588750952 0x40c4148adb0e5a 0x56c3a28041005a 0x28400e88891102))) (q (q (w 0x15417c8b9d10de 0x315208ac02303de 0x28408a8a5700f6 0x7bc0a688850046) (w 0xaec43f835b008a 0xf41998023055e 0x456050813e80f7 0x45409fc02d0e89)) (q (w 0x53444280a100aa 0x456011803d055e 0x220c0adc61b07c5 0x9d4396888104fe) (w 0x534442811514ae 0x222c15782ab1112 0xaec443807b1556 0x45600e8023007a)))) (q (q (q (w 0x16bc2e58c651109 0x12a433a87d5136e 0x114440803f04b2 0x4540f481ef03fa) (w 0x15443f807b1556 0xaac050801d1112 0x8c01e82bb110e 0x328c327815280f7)) (q (w 0xf541c688831362 0x22042ca80790b96 0x7d410a81f70e8a 0x2224011805503d2) (w 0x221c555888b0142 0x297c0408885003a 0x13446e18582822b 0x172c3fb899d0d6e))) (q (q (w 0x23aa0a9c081110a 0x22240a98ac11b86 0x2044428887003a 0x16720a9c87514be) (w 0xbe40a9887b0146 0x165465186f10c9e 0x20401180551102 0x221c555888b14be)) (q (w 0x21ea051c849003a 0x2b0429d85371c0a 0x161c33a8a8d0fe2 0x2224051864d191e) (w 0x2aac4458a5f0102 0x28e424801d110e 0x1d403c86a50719 0x88401986b70e8a))))) (q (q (q (q (w 0x22242e085c70b92 0xbe452f80a1003a 0x308203cc0550046 0x2044428055009a) (w 0x297c04088851b86 0x220403c865310ea 0x2a344ce86750952 0x186c36c87f10fee)) (q (w 0x45405188830b2e 0x222c5558885008a 0x2f940408351069e 0xccc443807b14be) (w 0x21fc01e82ab0576 0xf61a1801d0046 0x220403cc5cb07a9 0xd344428a1103ee))) (q (q (w 0xd0c0118081069e 0x1e203dc68d03d2 0x2c1c27b40798d1a 0x297c325803d00b2) (w 0x8a051c0a10102 0x28c08ac03d14e2 0x22242e588850147 0xf419d4153803a)) (q (w 0x291c249820e82bb 0x954666419f8c36 0x222c69981c7827a 0x1f7c3f889ab033e) (w 0x6743ea8a8d0e0e 0x21c444184a90cea 0x222402a887d10ce 0xf44e58887003a)))) (q (q (q (w 0x57415581150046 0x67e0a980a3110a 0x1d40e9c64f1ba1 0x177c43b82f901fe) (w 0x19843e3899d1356 0xe240228619042a 0x332c13f8cb9199a 0x222402a887f1a66)) (q (w 0x272c0508059003a 0x57408a8023007a 0x67c0a980a3110a 0x954308411590de) (w 0x74c1c441d59946 0x221401e805503aa 0x16a42ca8055070e 0x28c011803d1396))) (q (q (w 0x45608a886f033e 0xf40cfc055070d 0xa4c076880483d7 0xfc32880451692) (w 0x164011805510fe 0x297c01e833f0142 0x7c38681c2807f 0xf8c2d78abb0c3a)) (q (w 0xde41828309136e 0x12a433a819d0faa 0xddc1b6803f1106 0x22140ae82ab022a) (w 0x21f443381530146 0x221c00e888905c6 0x7e011803d1396 0x15452b80f118f5)))))) (q (q (q (q (q (w 0x4fa051c0a10046 0x3b6011805500be 0x171c3298dd10711 0x15410082f90066) (w 0x8c00f8881007a 0x186c666888a81e3 0x7ac52f41158c32 0x21dc6098874827f)) (q (w 0x198423783fb0b92 0x27cc38385130a2a 0x14dc52387f10ff2 0x4fc13f81c71116) (w 0x5244248879022a 0x297c07887450286 0xcfc15781330146 0x28400e88890676))) (q (q (w 0x220c00f8881110e 0x8c01e89cb0b2e 0xabc17a40f18cb6 0x20452f81fd029a) (w 0x21ea08ac02300aa 0x116c23288750ace 0x8c43f8077100a 0x297c32686f3027e)) (q (w 0x3c419d833f0146 0x7c4408115110a 0x32ec43b401f807a 0x15dc262887910f6) (w 0x1bcc17c8d0f0a32 0x222402a86170b2a 0x29c29781830266 0xcfc34586eb02c2)))) (q (q (q (w 0x272c443801f1556 0x74c00e8023007a 0x332c02282150442 0x21fc69981c70712) (w 0x2aac19d82af00aa 0x744e58887003e 0x29e32d8023007a 0x21dc43c846f0aa1)) (q (w 0xbc43a28c6f0292 0x21d413a852f03f6 0x3b40e386eb024a 0x1a2c05086f10cae) (w 0x22242e5865b055e 0xcec01f84a91106 0x29c52f80a31102 0x221c00f8aab067e))) (q (q (w 0xf400e80231396 0x28c0e38b488147 0x196c0538a5f007e 0xabc19f80a100b2) (w 0x221c00f8aab0676 0x8c01e801d1396 0x297c3258b48803b 0x74442808101c2)) (q (w 0xf419d833f055e 0x7601180a100b2 0xbdc01880c90e89 0x154032833705ea) (w 0x222200fc01d0046 0x222c443802100f6 0xfe027887a807b 0x286434584d10186))))) (q (q (q (q (w 0x166401e86650d06 0xc43a2823b1106 0x2f94445834305ee 0x86c0fb83511092) (w 0x9c452f834d1422 0x7400f833d0496 0xf602a802305ea 0x1ab44448ddf07b9)) (q (w 0x193c5ab88750042 0x8f441488770c1a 0x3453c8101019a 0x28440fb8881007a) (w 0x2f94040834d110a 0x9c4073824b14be 0xbd417b833d03d2 0x7c00e802300aa))) (q (q (w 0x92403b846c807b 0x9c452f8081070e 0x4bc442404f8662 0xe1c03b88050102) (w 0xf400e833100aa 0x562050c02310fe 0x8a44458aab021e 0x2044428389110e)) (q (w 0x28400e833100aa 0x8c01e82bb1112 0xabc15d80a1027a 0xe1c12480810046) (w 0x7401e833100aa 0x6f42ae81708143 0x16c08384ed09ce 0x8f2051c127000a)))) (q (q (q (w 0x2b407180a3025e 0x1b3436484a3024e 0xa9c40282210142 0x22141248cb900ee) (w 0x7c04083870712 0x16419882af0576 0xf402782f90572 0x154011887f003a)) (q (w 0xfc429688788143 0x12dc2ff846708de 0x1ec43d58bbb0f6e 0x89c1dc85c90b5a) (w 0x40c01284a910ee 0x114441888110ea 0x9ac32a86571b26 0x28452f822d046e))) (q (q (w 0x16402782f901ce 0xaec15c8331110e 0x21fc378801f007a 0x74114802300aa) (w 0xbd46c38044807b 0xcf2027c1fb005a 0x13c3a280a18572 0xf4011805510fe)) (q (w 0x7452f8235045a 0x284011404f803e 0x134409540a1803e 0x1bcc366852f0aea) (w 0x186430d888b0dda 0x1f5c56b89eb0bf6 0x7411480550faa 0x304433a40a3807a))))))) (q (q (q (q (q (q (w 0x8dc44180550146 0x1d62051c885003a 0x22242e5830b038e 0x221440281a30146) (w 0xabc02280e10526 0xb417a827b0556 0x12a4050874503f6 0x20a402789e31102)) (q (w 0x8c02a887f0082 0x8d4116886f007a 0x297c11b8597110e 0x7ec17a404f803a) (w 0xcc452f802300aa 0x19aa050c01d009e 0xf437940a39b4e 0x21d46198dd6814f))) (q (q (w 0x29443d883b91776 0x1b2c2e484d10b5e 0x21e2061c0550d92 0xc2c26c8b530ac6) (w 0x29c06188890b3a 0xd5444588490332 0x39c508835705ba 0xbdc41481e903de)) (q (w 0x8c02a804105ea 0x221c11a822d10de 0x12a402783310686 0x10600e8a5f046e) (w 0xbd2053c10105ed 0x10444080c383fa 0x2843a280a710ee 0x8c02a804f0662)))) (q (q (q (w 0x10600e8a5f046a 0xbdc0fe822b1ae1 0x8dc02082bb178e 0x8c02a8a5f046a) (w 0x2c7c4d54041803a 0x221401e80750b96 0xfa027c0410102 0xe3450c84d10af2)) (q (w 0x8c02a8bc70082 0x220402788890de6 0x222c508821503ee 0xd342c3868b1092) (w 0xd0c125835106a6 0xcf407c86890d0a 0xbdc0f4822b0e8a 0x1545e380b5003e))) (q (q (w 0x10401e801d0046 0x1041a98020807f 0x8601f801f067a 0x21e200fc01f0679) (w 0xee429b88750956 0x1ea450b8a631582 0x177c4d587df0fc2 0x1d140538877071a)) (q (w 0x7d444188810b2a 0x1ec0f7821503ee 0x21244458aab1422 0x92c1a88353069a) (w 0x84444801f0686 0x74011805503d2 0x221c0208081110a 0x8c02a82f5007e))))) (q (q (q (q (w 0x8b45da89ac803f 0x10402a887f008a 0x8c00f801d066e 0x21fc65c8db68043) (w 0xabc020803d00aa 0x1d1401081f500b2 0xfe011801f0572 0x7c198819f0081)) (q (w 0x2bd4631404f803a 0x204442845b10ea 0x76c00e803f047a 0x21fc0208077100a) (w 0x840278023003e 0x21d4046887a803f 0x221401e845b08ca 0x18403480410102))) (q (q (w 0x2da010c01d003e 0x112c0aa8b8b0036 0x14020803d0046 0x1a4117823b0022) (w 0x201400e801f00c2 0x7dc022401b8042 0x13201ec2f705f2 0x20444280551b86)) (q (w 0xfe01088050082 0xf402681b3020d 0x201401f88750036 0x8c02a887f0042) (w 0x8bc00680050082 0xe1a010c01d003e 0x12b401040418662 0x1a4520801a8043)))) (q (q (q (w 0x21dc00e801f00c2 0xfc43a401b8042 0x22c436d401b8036 0xe746ac401d8a26) (w 0x1b32010c5e7003f 0x59a01fc6c9015a 0x6dc1c6857f043e 0xc940db838c809b)) (q (w 0x1563298a48809f 0xcf202ccd6d0ce9 0xb7c5bc406186ae 0x3c009882a80eb) (w 0x1ee41d80091076 0x4c00780090ec5 0x8b462c408d92d6 0x4c00481cc8143))) (q (q (w 0xc5409086b2816f 0x240b140e18632 0x3b64968013001e 0x3c637486630d91) (w 0xe1a087c2b105e9 0x73419d40f181e2 0x79c009800f0012 0x3c42d386a90f4a)) (q (w 0xd4c1c3829f176e 0x24ac1fd894a81e3 0x7341bf833a822b 0x3c009800903ce) (w 0xc8c31a85a50f4a 0x198c1c580f1064e 0x30f40e4412b86a6 0x240e681cb1136)))))) (q (q (q (q (q (w 0x18d400981e7001e 0x3c419383230b4a 0x18d43ed83710256 0x3c419383190646) (w 0xc641b887da8257 0x4be0788323064e 0x162a09fc3530dd1 0xa64325814d9b5a)) (q (w 0xc9c191812f1136 0x2cdc33c412f81e2 0x3c436086e882a7 0x4ac0978365053e) (w 0x4c00488a081e3 0x64440b412b801e 0x3c00b412f831a 0x4ae4ad812a82b3))) (q (q (w 0x3c00980090e99 0xd841c4415d92d2 0x67e009874082cf 0x6a0d1c36f0035) (w 0xc3417a41c386ea 0x22c14880ed008a 0xbd20e9c92d070e 0x3b401c81ef0596)) (q (w 0x1bc41a6834f06a6 0x22f40d188f709de 0xbac13b41eb8386 0x8b414581ed8676) (w 0x74c18a830f01da 0x13bc47b88bd03d6 0x74e37881a30386 0xe6c1cc83a50f0d)))) (q (q (q (w 0xd3c11789ca83d7 0x1dac306823c83eb 0x8060f08b1a83ff 0x462102c1fd1a55) (w 0x1ed43ef4119846a 0x826208822a840f 0x3142107cce7065d 0x66c5e642138336)) (q (w 0x87e2ed86c88433 0x1212113c4ff0d95 0x72119c6890fea 0x305200eca171496) (w 0x8ee2b183ab0a8a 0x2e12121c1b10711 0x1dac3794245852e 0x343c2cb85c2848f))) (q (q (w 0x92412a8612849b 0x27742408c6a84bf 0x9860fe8c7b05ea 0x98e53382d318e5) (w 0x19e2132c9dd139d 0x88c5f742818b12 0xa161598b748507 0xa1e16782d505e9)) (q (w 0xa265a6888f0af9 0x97a14fc0e705f1 0x1a3443242b180c6 0x8b402242b390c2) (w 0x2c0fd8264857f 0xb2611a8ba4858b 0xbea165c1430151 0x4c004800f0396))))) (q (q (q (q (w 0x262a167c04503ce 0x92c1b442db88ca 0xcfa16fc33d0682 0xb9612c82e1849e) (w 0x1a3423781231581 0x48e15582bb12c6 0x184a173c09915b5 0x1f4c61642e98c62)) (q (w 0x144c268878b0d96 0xbfe09b846f16e2 0x9f2174c23105d1 0xdcc47843018136) (w 0x2d02011c0010046 0x3a181cc0d0492 0x70c46143059a0a 0xc2e2f185c48613))) (q (q (w 0x9e218fcb4f0d95 0x24e2190c22d051a 0x7bc13d432388ae 0x114413d43298526) (w 0x3c05b432b83de 0x3c0a540b783ce 0xd6c007432d8026 0xc4416743459472)) (q (w 0xd6c26043118636 0xc4618882f68637 0x2ec20cfc96f033d 0xd6c170434786b6) (w 0x1a4305823c85c3 0x1bb43bd82e10a56 0xd740a286eb067a 0xbd2170c8a70a9e)))) (q (q (q (w 0x24007834b8396 0xebc2af89fe86d7 0x14c44a9436d875a 0x14c440a436f9316) (w 0x4dc4a94371904a 0xcb41a0437990be 0x114188437b816e 0xe3e2ed86cc8623)) (q (w 0x2d41198a3903a1 0x8bc19f41d18576 0x2f821cbc35b0723 0x1c0a5439b808a) (w 0x114030439d800a 0x1e941bd43ad801e 0xe461ac839086f7 0x566004801302b1))) (q (q (w 0xd2a1b5c7a506d5 0xae4024434b839e 0x28e422481cc8093 0x50445043af8676) (w 0x36c36543b18286 0xede3788c46876b 0x1d521ddcc871999 0xef600780090026)) (q (w 0x3c00480130ea1 0x261429889508787 0x58e22b8162878f 0x225a1e6c35b1969) (w 0x62c42843cf8282 0xf560a4834087a3 0x4ee09d83ff0a2d 0x225a1ecc9110dad))))))))) (q (q (q (q (q (q (q (q (w 0x92405b43db8286 0x4f415187a487bb 0x187a151c3531442 0x64c40143df86ca) (w 0x4c1b543e18316 0x784153436b83ce 0x318440243e583ba 0x20404843e187c2)) (q (w 0xfa60e1809087cf 0x3d41c483530be6 0xfb40d9822487db 0x116c412422594be) (w 0x1bc4085837a87db 0x42c05b43f38242 0x42e09086f1076e 0xbd422480f90395))) (q (q (w 0x101c56643b785ee 0x95412f86ed0dd2 0xe241c381b3054e 0xdaa1ffc56b0de2) (w 0xb32200c36506c2 0xb361128a5f0ad6 0x71c46782ab05fd 0x213446089cb1352)) (q (w 0xf940c181c310d6 0x1bb429783ff0492 0xb341c382a704aa 0xdb420083890366) (w 0xc5c112856b1722 0x6cc54c8a5f1452 0x15b42008389059a 0x28a418b8b9106da)))) (q (q (q (w 0xdb6112856b14be 0x26f43a582ff14f9 0xebc09b85330556 0x21344608be514f2) (w 0x15b40e188bb10d6 0xdb457f83e10ad6 0x297c51483171722 0x2bfc1668a99044a)) (q (w 0x297c112856d06da 0x70c1f342258612 0x89652f8225059b 0xbfe0ca81911061) (w 0x69e0ca81a71051 0x4c0078009113d 0xdb64b683c28613 0x115c41a84e1126d))) (q (q (w 0x253418443c3932e 0xf8622b8aec8613 0x2dc4d443ff8de2 0x562200ca21008a) (w 0x14ec43141599032 0xdc4232836e8807 0xdc6201899086df 0x8541108bc7003d)) (q (w 0x15ca201c31503ba 0x20a21e1c5710786 0x20020c9c193034a 0x64e0c988050322) (w 0x24d20d2c31513dd 0x249c42a89290e96 0x101e64287a4880b 0x12d21c2c29d0709))))) (q (q (q (q (w 0x18344074409939a 0x1f940648c1f16ae 0xbdc0fb8107001a 0xaec5e380b50de6) (w 0xf7e0f083de881b 0x2f82207c34f0fe5 0xf2c61f441180ee 0x5142a78d49067a)) (q (w 0x133c01a8c6e8797 0x1e94070441585f2 0x16fc266441d861e 0x7743048b86883f) (w 0x38618780e08843 0x1a1c212c5bb0b31 0xaec17b8b390632 0xf241cf841e884f))) (q (q (w 0xf1410487e2883f 0xe7c2df81f9134a 0x7e65cd85a90792 0xe6a104c5a9083d) (w 0xe7e18c8a7501f6 0x18ea16bc2af05ad 0xfac5ea43c59926 0xabc00f85f10752)) (q (w 0x25a21e4c31917c2 0x37a402281051356 0x8220fc2af06da 0xe72010c31503ba) (w 0x2e8a214c1610a36 0xd9460b44359882 0x2f8410a8386886f 0x12745b2443b85ea)))) (q (q (q (w 0x1bac37686af0c72 0x18bc57184368883 0x3804357443786ca 0x2d40e64443911e) (w 0x2dc1cc87e5062a 0x103c306828516ae 0xcf40328a210cb2 0xa161a989cb0576)) (q (w 0x11dc1c584290399 0x110c09c86ea8853 0x104615084108273 0xbdc17c82150089) (w 0x11161a98a211a66 0x92412780d10851 0x7d44e58b57067a 0x26d2214c3530576))) (q (q (w 0xe52223c0130396 0xa9a1cac033097e 0x119440c444b84aa 0x115601a8a6a88a3) (w 0x261c4bf81311941 0x117e0d9882288bb 0x1bcc16b85bb0d65 0x118622982bb178e)) (q (w 0x118e0fb82210b81 0x1d543b1853b148d 0x11ae4fb87510e9e 0x7521dec85b0779) (w 0xe120eacc0d0462 0x32241cd4231869e 0x11121c2c3531442 0xd4c1c48d59024e)))))) (q (q (q (q (q (w 0xb6c412439b862e 0x11b6226881085b7 0xc640f581d70839 0x37f220ec3bf062a) (w 0x11d603d8de9020a 0x20ac3af8cfb13ed 0x10ac37d447b8e9e 0x74e2b381d288fb)) (q (w 0x37921c8c1430721 0x19544f1447f92d2 0xc162d38304890b 0xcaa180c6570601) (w 0x1bc4162432b8de2 0xf7e07883de858b 0xad221bc1e1086d 0xc9402642b58196))) (q (q (w 0x1d61578074809b 0x992130c65504c1 0x3c401042658de2 0xe60e180388043) (w 0x2fa2192c1e10c3d 0x714120448b838a 0x66e0cd83f4838b 0xf2a00fc319003d)) (q (w 0x15b4104424186ba 0xf2e53a8c728413 0x98a1fac1dd0cc9 0x15b40fc426394ea) (w 0xc36187830c83f3 0x1e92246c0631931 0x29cc308833b0b4a 0xef430d8ac2891f)))) (q (q (q (w 0x2341b688b3020a 0x24bc4ac89aa8923 0x11744bb44939266 0xeac5df44959312) (w 0x125e68384870936 0x2da24ec45106d9 0x32ec41144a1849e 0x128e4108813102a)) (q (w 0x254c4a1874b10bd 0xf946ce44a9930e 0x92411e436186c2 0x12be1508d5c87cb) (w 0x2fe20b3c30f02cd 0x456495894b022a 0x30d435b85ab0ce5 0x1fdc5028a8d133a))) (q (q (w 0x34ca258c46f0fe2 0x10345f044c1862a 0x193415d840f01c2 0xa8c260440d8de6) (w 0x2e7419e84a1049e 0xa8e1a98ccd1442 0xb5c1a985470511 0x10a421282fa8513)) (q (w 0x151c0a580150192 0x19411e824f08ee 0xd4c15d89cb067a 0x8ec64e8476884b) (w 0xc3c693423b8a8e 0x13163838d2c8983 0x37a2038c2b900e1 0x37a21afc35f06c6))))) (q (q (q (q (w 0x67a1b1c34f069a 0x1602263c34f069a 0x3c22344db9606 0x100c0f384070012) (w 0xc6453a86b5069a 0x88400f440384a2 0x1144d4401f83ba 0x33340e3862f0942)) (q (w 0x92407044479442 0x39226ec2bb1396 0xd3c07044df88c2 0x136441f44e38576) (w 0x92420044e59282 0x59c1a989cb0716 0xcc2e188c889d3 0xae4155810707c6))) (q (q (w 0x186c17a82f90d4a 0x24446888cb0d1a 0x85411088cf119a 0x77413f8291143e) (w 0x252a277c597062a 0x25944b3893b0246 0x27c24688571022 0x9d401681070366)) (q (w 0xd4419883330cae 0xbd417c86f30572 0xe1c1a1809103de 0x48e18a81c309de) (w 0x7a40d9cc3b00b1 0x1e4346861b0b12 0x234446588d31192 0x41a278c8cf119a)))) (q (q (q (w 0xcc40658275005a 0x13c40f782f505f2 0xe1c1a18123009e 0x13e18a81c309de) (w 0x341c50281c11181 0x20b436c80050fe2 0x1a3430d8107090e 0x234c45f8bf70d4a)) (q (w 0x233404888d11196 0x32c0738655119e 0xbe437988a50666 0xd0c02781f705ea) (w 0xc540e184ef070e 0x34b44cf89aa809f 0x257c08a895c8247 0x1caa08ac93b12c6))) (q (q (w 0x4dc02b44ef826e 0xecc5a588bc89e7 0x70425a845b1182 0x3ac4d587df140a) (w 0x20b4464886b09b2 0x202434686a508a6 0x233404888d1117e 0xa4450f82a1119e)) (q (w 0x13d602781dd0386 0x13ee0f786511479 0x13cc46044ff8122 0x13ce46788d3109a) (w 0x21ac27984ab08d1 0x233446888bf1012 0x13fc0d881b909f6 0xd0c02781c30b2a))))))) (q (q (q (q (q (q (w 0x114c18a84f5070e 0x11d4095404f809e 0x12c2255c2fd08eb 0x67c184849109a6) (w 0xa2c23f889d020a 0xbcc07c88068963 0xabc258895a89eb 0x13d2258c28b008a)) (q (w 0x12c419d8267046a 0xe0c0de82971386 0x113424944b1852e 0x60408380890066) (w 0xcf409980c90946 0x9ac13482f301ce 0xcec00d883704ce 0x1e6c384899d083e))) (q (q (w 0x128e41b85730f46 0x25bc4b6815b12d1 0xaac02280f312e6 0x41c019846c82b7) (w 0x9a4179833d0192 0x56c19d826704d6 0xf1e13f84a3078e 0x257430d868d0245)) (q (w 0x259c4b1896112be 0x270c13f8837078e 0xe0c14b84b10356 0x12a21e3c1830516) (w 0x4cc08a840508ae 0xe8c0eb82b90672 0x23c049825b0c76 0x5cc04180970156)))) (q (q (q (w 0x12ac41b8183045a 0xc5c0c18857037a 0x2ba42328130880b 0x11941b6446d964a) (w 0xdbe1b7846c8947 0x1a342378589155d 0x25844af895d1296 0xdbc4b3893b12c6)) (q (w 0x3ac29889e486df 0x2224422895708de 0x26344b289471322 0x20dc20281ad06de) (w 0x36741c382fd062e 0x2440278183078e 0x56c4b5436f8386 0x51419e815b808a))) (q (q (w 0xa5c145827f037a 0x51c07e846a878f 0x29cc19e82f3046a 0x2674248841f061a) (w 0xa2c3cc879b142e 0xb6a202cb6f070e 0x10142b98cf90a76 0xb6e5b78387052e)) (q (w 0xa5c16d84d31531 0x3f417942db870e 0xcec18681471476 0x256c0958045067a) (w 0x2441c3828b05b6 0xdbc0278183078e 0x270c0e18091070e 0x70c0488387052e))))) (q (q (q (q (w 0x128c40c80b685b7 0xf1e0a2833f045a 0x24c23d4405837a 0x8b40508173011e) (w 0xc5c18782fd0956 0x1ec0cd83bc883f 0x75a235c1051166 0x2840b9808f0126)) (q (w 0x14bc4fe846b045a 0xc5c18782fd083e 0xc3c0c18405035a 0xcea202c3170706) (w 0x16240ce82ab045a 0x257c4ae868d132a 0x4ac4b3896312c2 0x101618782fd080a))) (q (q (w 0x5140eb80930379 0x2840b9833f0292 0x248c6f4841f845a 0xc3c1c18317080a) (w 0x244027836f05b6 0x19545cd42db8386 0x165c16d836f83fa 0xb6e0e18091009e)) (q (w 0x10163288237091d 0x194411b81f109ed 0x2446bc82da83e3 0x9fc26242db8386) (w 0x13644d583870fce 0x20b434680390c36 0x232c46988bf1192 0x11b646788cd11a2)))) (q (q (q (w 0x8d40a580c905e5 0x11ee19d833d04ce 0x12d42fe843d0925 0x2814542899d0302) (w 0x1f343e187c70e12 0x22dc412443d9a5a 0x371c21e861b1272 0x81a21ec0e7153a)) (q (w 0x24fc4d5861b0b12 0x10f46f78949128a 0x11cc0018748840f 0x604259845d010a) (w 0x1ee43848a010fa6 0x113c1f885ff0f7e 0x162416188b71266 0x246c4a1836d103e))) (q (q (w 0x81c4bb89871152 0xe019801901ce 0x25d445b8a9d1261 0x39c0018941103a) (w 0x186c4df8d2c8007 0x210c42382078b12 0x81c49f42c3907a 0xb0c26c8949128a)) (q (w 0x250c26c8840840f 0x41c00184e5040e 0x9a4099814705e6 0xcf4114826704d6) (w 0x9fc0ad847b0676 0xe400d83870116 0x60c0e1846d05c6 0x6dc0dc81b1009e)))))) (q (q (q (q (q (w 0x113449b400385b6 0xcc38481810112 0x51c2fd81070f7e 0x9ac13482f30266) (w 0xcec186833d0452 0x22c6f4804508f6 0x3ac30d8971070e 0xe44a38889108a)) (q (w 0x260c4bd88230b12 0xc4c689911312 0x13c0c181c308da 0xb6c0dc81b70362) (w 0x193c45b88bc8007 0x3ac5da81d50266 0x2024464882d054e 0x22c20241d5917e))) (q (q (w 0x20b426c81d4840f 0x6c1c38207117e 0xa2c0f841d58072 0x75446841f1880a) (w 0x70c2ca800303e2 0x6e40db804f0306 0x2484404400385b6 0x114c2cb836f119a)) (q (w 0x70c16d81b90006 0x134c6284003809e 0xef444e81051166 0xd441a6834f0256) (w 0x356a0eac1830686 0x218c5e6846508be 0xd7c4c889650306 0x26444c489830c36)))) (q (q (q (w 0x7561a181d5128e 0x328a103c68d18a1 0xb0e328834f046e 0x2446ca859503aa) (w 0x756001804f0386 0x1fdc4ce89ab02b9 0x1ec30d84d90db2 0x227408288b306da)) (q (w 0xd0c1a6834f011a 0x226a1afc36305b7 0xd7c1a6834f0586 0xd3c44d443d8b2a) (w 0x2984130445d869a 0x10f422e81fd0caa 0xdfc1c081d5036e 0xe0e1804f0006))) (q (q (w 0xa027c0a30cd1 0x14dc15940038102 0x1b644aa86dd0db2 0x756235812a8147) (w 0xe2417e830f1bd6 0xd7a159c28b0522 0xa44159835f8586 0x11ac6f442b38b2a)) (q (w 0xd3c17e83150256 0xacc419838b071a 0x1fdc2698c528567 0x12446f4810508fe) (w 0xb0c50d836d0256 0xe240458291069a 0x16541598317071a 0x276c04642b38122))))) (q (q (q (q (w 0x20dc50f81f106da 0x37ac13f828b1bce 0x2d7417e830f043a 0xacc1a883890716) (w 0xc1bb8d950b2a 0x1842159c1c30122 0xd0c560437f8ca2 0x1f8401c8a170712)) (q (w 0x13642c089ab0a5e 0x22fc464882d0d1a 0x233c46688d111a6 0x10f600182b30386) (w 0xdb444e84d913b5 0x379c0468a1f00f6 0x7c417e830f1bd6 0xa4413f83770712))) (q (q (w 0x10f4148835f0516 0x7c600181c30b2a 0x116c20d84af1011 0xb5c01c88bd1686) (w 0x365446688c7114a 0xc0e181f108a6 0x136c27941f18566 0x117402684fd10d6)) (q (w 0x70c45d88c711a2 0xc5c1c483430566 0x1e0c696404d8006 0x11fc161808d0c36) (w 0xdb41a1827f0b2a 0xd7e128834d0522 0xa441b181051b2a 0xd3450d8a1f009a)))) (q (q (q (w 0x7c418b838904a2 0xe22026c0030386 0xc02683510072 0xb0c16d404d8566) (w 0x36ac0608de91b2a 0xe341a78317062a 0x70c02688330716 0x20cc0a6404d8006)) (q (w 0x69404382990c96 0x70c001804d13aa 0xfd42308be08007 0xaec352840d0072) (w 0xe2426e838a809b 0x138c26f838c810f 0x136048804d010e 0x1a1c359830d178d))) (q (q (w 0x1bcc15d804d0ed6 0x2f82026c0030386 0xaec343864b0842 0x13415285990de6) (w 0xe02688990006 0xaac3d48b2305e9 0x186c33083e30f86 0x232c2e5868d0b12)) (q (w 0x234446988c9119e 0x9fc1c181c3119a 0x14c16381c4809b 0x17ec36c86b9041a) (w 0x285c4ce85af0bf2 0x1f143e387a9150a 0x162434686610f86 0x233c46585cb0c36)))))))) (q (q (q (q (w 0x231446888d31192 0x21e13f81c3119a 0xe4060c14f09e1 0x21e04381c30122) (w 0xe2422e84af1701 0xe44668091115e 0x2df40e18091117a 0xb5c3594087810e)) (q (w 0x35ba0a6c2bb0b32 0x232429b85cb003a 0x230446688d111a6 0x4cc0a481c3109a) (w 0x2e340a183430b0e 0x72c0f483870d66 0x2f1c26f80a703b2 0x53420780e1016a))) (q (q (w 0xc04382bb03d6 0xcec0ad8de8810f 0xa4413f826b14e6 0xce440883b081c3) (w 0x56c68482f504ce 0x37244c4414d84fe 0xa5c1c081bd029a 0x536521808b0522)) (q (w 0x53e30d84e10431 0x23c3aa87631056 0x6960f780af04ea 0x23403d814f0779) (w 0xae419881a4829f 0xd0c0a781ef05ea 0x53e1a8834d0646 0x210442f89970425)))) (q (q (q (w 0xd0c0a7898b0262 0x7bc0d9414f86a2 0x4ac34685890c36 0x25844ae896712be) (w 0xd341a1814f12c6 0x2bbc4f383c2829f 0x26444c4898306e2 0xd440de814f12ca)) (q (w 0x290c0a683870686 0x60c043808b0006 0x24c422d881c829b 0xe0407086f2829f) (w 0x28a070c0870116 0x28e30d8aef1936 0xd2c03c8969001d 0x7bc0f3808d033e))) (q (q (w 0x342405382f503d2 0x1a342c48058834b 0x6ce30d82ad00b3 0x19dc4a784670579) (w 0x24bc42e868d140e 0x27cc54681b312f2 0x53c051c0a30fe2 0x9d4081809f00c6)) (q (w 0x25a20a7c01b05f2 0x2340cf804500f2 0xcc40a781e903de 0x37540d282ab0666) (w 0x14f8686 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491069),(1,9298276027917355458743),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,30),(14,1032515441575152628765896966170),(15,76171514204247570341306537),(16,9187568552321285021865),(17,2064566),(19,72846562151259137266540712),(20,109412682498185),(22,101167351849095),(28,1135030814109016247),(30,8523422683936205406358),(31,9298280542513306992820),(32,869295895166189739),(34,1026921332368310440),(35,101167352070291),(36,103366375219347),(37,846774597890318483),(38,343045836833112709596349666462335828869281),(39,5111781311226268831380319266767016),(40,1085463728873414798),(42,15503990991),(43,309521584070549423609386082330),(44,309521584070625995801053593650),(46,1058470170803429546),(48,139100369076378),(54,8781478942034242125959),(55,35063091988392191935791142),(56,869295344806240403),(57,97867944616083),(58,1094498966547374234),(59,8412584592956965920913),(60,309521584070648513799190446118),(61,810742502202212376),(62,8412526040113757872262),(63,1491104),(64,1974465),(67,623996742056120870911614574766),(69,106115221545133),(70,1053941280395296874),(72,9298240000218438680622),(74,1139547609755197624),(80,103365838479507),(81,103678940990257725807531342290624563872570446842637617414608928799),(82,8929246549407895470222),(83,968375087236792467),(84,8412539549813128274074),(86,1135041812513890484),(87,788223404620783751),(89,896317493198766215),(90,133603012305031),(91,1026919682631098536),(93,76472860120873839417770122),(95,824258249020907659),(96,2810231495336859317013296467663962008393728046),(97,1040432681274720431),(98,9187491977930661314694),(99,71939498851666691194478760),(105,8781474434036232470663),(106,103365502689419),(107,8412544060559849742471),(109,1135041810500346035),(110,103366375325843),(111,846778447053537447),(112,2810231495336859317013297537615651230419656865),(114,8966153548904489427118),(116,1135041812513841332),(118,927840490828922958),(119,276898478962457506218146157910980581873304172648218649),(120,139104932995265),(121,1135043461781430389),(122,1515673),(123,1544798451580682290),(125,1121528811319910573),(130,76171477310752275358351477),(132,117659959230615),(133,581899224122280501407271682186),(135,828762948898177171),(136,101167352037523),(137,1071958428422062249),(138,40213893525861085607137012631424663566),(139,1058470168991228043),(140,1071954579594518667),(141,1117005965339533329),(144,124806650757288),(145,36574286196933771584536624),(146,76473708765672976156090523),(149,1008905284121591904),(150,8781501455634198216843),(151,1008885483583037465),(152,9298249016208954138736),(154,20280677075272578413384448996602813945916785139734),(156,344406966300766749261929531172105787703446),(157,12765628834200420605963),(158,626472622208523650349258932396),(159,139104597409985),(166,23021416409799551524972934033680276376134375186584),(167,6957775952225137454483814087494253837350232816081909441839907954528034929),(168,9335169523210190774445),(169,1562812299193499698),(170,113813011087502),(171,1058470168991416459),(172,810742502202146832),(173,2810231495336859317013296098706556488214585392),(174,1035926881885814886),(177,7600716159789227188321),(179,1139516820879220896),(180,1080969473349656640),(181,9150566931049000927325),(182,7084346957657122021440),(185,56826339641450344322777230),(201,83572548182049),(203,309519165923762284773637333018),(205,37783396497493886268317721),(206,36574286205938771480215602),(207,1089970077414260850),(209,65),(211,83569393803297),(212,1697973063901700118),(215,1013422079767593006),(218,3514715),(224,103367622207080622914215958),(225,47),(227,626472622208523650349258932401),(228,1085464278964977830),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,73450287285878546427732114),(233,15101321294),(234,343045836833073079192454034578659120980024),(235,873793445264703622),(246,71938023076108698876502186),(250,1094480824605450379),(252,41210976806739634230923910271968018583),(255,1076485117055426698),(256,1116998273120706712),(257,95667310641286),(258,8744797145060078903469),(259,309521584070576445756906143773),(260,614090803816416128959361179798),(263,9150449853404628189336),(264,1135020364117450769),(271,1121530463808970936),(274,123160269013145),(275,1121530462734844057),(277,116009685147786),(280,869295894763405457),(281,8966135553199758000274),(284,1062978716488294539),(285,42041744304103997504276720423806705841),(286,1053937981860438154),(288,9335142494467346055325),(289,1013416031648415901),(290,869298093920854161),(291,15235530927),(294,1089998668676251814),(297,589328374592853538113527865511),(303,1071985917487882413),(304,8523269561548874842287),(305,623997044361407791257462661287),(306,67404772608979124358602918),(320,13651108587333000773682),(321,8781690634856899731625),(322,5132051341127333068558416144162990),(323,103916131229862),(324,42041866003513379571454298753632493742),(335,101167352037399),(337,626472622208496606211170795674),(338,16175161566),(344,8781708622316568699019),(346,12617703571),(350,999919527894007947),(351,8412539554761400475816),(352,1089971177462849682),(354,8228076619823022727303),(356,103365838348427),(357,8412539549813128274059),(358,138553499066542),(359,8412539555310954938518),(363,1053948427959181486),(367,9298023803246062305434),(368,1139547059864846493),(370,15906218138),(371,932341341543014539),(372,1071985917689413805),(383,864774697848676383),(384,932341341542989959),(385,106115221528730),(386,134701718503563),(387,7121289990348647784615),(388,981883686357368922),(389,9187550532425552830630),(390,869295345544585383),(392,8412539550912639869078),(397,139104127172781),(399,9187568541327712297144),(400,1071952930192629902),(402,9335169527061702738093),(404,8781474434036165386382),(405,8228072111824878878862),(406,68916815309192502525001883),(418,9335079420980066844811),(419,139103992914074),(420,1094498966211616915),(431,343044839871526280508353584027659335049332),(432,76473413397076021429518480),(433,1116998823144915064),(437,8412544060560386654376),(438,1080962878159519856),(439,74962256293718160435437736),(444,8855419025868774957083),(445,8412697181297912905884),(447,1062978719843737770),(450,626470506145405770308561256616),(455,1121528813870317752),(456,11611119755),(457,98967724851368),(458,119310837670039),(459,139099832008843),(461,76473745614115231361237145),(462,119857237680263),(463,75264524637588223578980520),(464,1085473625686335657),(470,76472970630176207940042891),(471,7158183478496603816082),(474,76171514087164425457295539),(475,7158165463548002771082),(477,9335169527061367193779),(478,810742502202245148),(479,125903880405126),(480,9187568539678377894089),(481,871584749913088801011032358944),(482,23021416409799551585830066364949683297206356066450),(483,4868320579439763036284157078667361),(484,5111783787408652625986082192081064),(485,623997044361407791257462669479),(486,9334917296341418049600),(487,7084256874667378262080),(488,7084252339176946802719),(489,1035941177416278150),(490,120408470012043),(491,1035945575865442438),(492,1562817797959811164),(493,7084256874667915132992),(494,1026919682966642856),(495,1139543762806513837),(496,71939646421108529115553856),(498,1053939631262097546),(499,1135030264353112110),(500,1135039062526664878),(502,1134986279256989775),(505,581899224122280501407271682204),(508,968375087236792473),(510,104576031414278396255133725),(511,70125925650293258581565504),(512,76471679380615094527688872),(513,9298280515572386422961),(514,581900129894226945549851263144),(515,6789212565475876470904),(516,846822926148753870388034461718),(520,569521333964264935717072126097),(522,569519521387309359251695526038),(523,981897982156300426),(524,869298094524981417),(526,623995229164649726269585440902),(527,304929392312798459817971213443598633935000),(528,623996742166819333808791634089),(530,5132051340824917123688876121374876),(531,76171292829830427604082838),(532,76473524226165299509387437),(535,1121502422705234089),(537,8670987648019868278922),(538,9335151511563211866289),(539,9335169527061300125869),(541,69520355917831526730317998),(544,344406966300781604542585463709637830672557),(545,74962440810696296556298390),(546,9334921797192467710102),(547,42041866003515191779438957800570888360),(548,101167352135815),(549,8855504605810728960144),(552,125903745982561),(553,15772475614),(554,1035937327380496551),(558,869298643609649198),(560,5111781311830473432707065963798702),(561,8781690634856765464745),(564,927837188333617169),(565,343045836832964138050997653887223339950136),(568,16912859260),(570,343045836833073079192454034576456070660128),(571,139104060408001),(572,15973753051),(573,539798683431173763152567722140),(574,128657693171867),(576,1071953480082710663),(577,134156727582867),(578,1044962122311065775),(579,1089988771796639890),(580,1089990970819895442),(581,30225064158939170161885194),(582,599230082477750424247607615627),(586,7505115550093248009750285254524978),(587,4908922547125553426963671872061578),(590,72543998596406011659157601),(591,981896331814846620),(592,1067478468093370536),(593,8855247897882786537489),(604,103365838323851),(608,106115154485408),(611,1089977225380692082),(619,1121530462130938039),(627,9187505488733838868674),(628,9335146982121638527136),(631,103668746483508099321872398),(635,8781523980779362050218),(636,9187505488733100589209),(637,1058446529558601897),(646,41875732793879927379801613684080050376),(673,1013428126947156118),(709,71939498793112749145948328),(710,113811266068619),(714,16242229475),(715,16242262243),(716,15705358563),(744,74054860457265503704383520),(745,309521584107469918509283385369),(758,1491023),(759,1117024664621465768),(760,1080992019110232232),(797,1135039063399416012),(799,1080994218401956012),(800,129758144315567),(835,9298276039463032791223),(855,1117027414004367540),(857,9298276039463032750258),(866,131957033476281),(867,76171514204269013838307544),(900,3547423),(906,999917328870269063),(910,3547417),(915,1085498367650685073),(918,129204361674894),(920,129204563075226),(923,1071970522513064075),(930,80273610948638),(936,1080944184179867760),(949,16040878255),(950,8265136760399987286172),(956,3481935),(959,9297942706013082640430),(964,12802184519386679918606),(967,1562792506373488654),(975,1080987069697081390),(978,1026919683100868776),(980,3383655),(989,16443154602),(1006,1544778107864006670),(1009,127008023109834),(1014,8043627190735321923730),(1023,1103514963975757970),(1032,131955220938849),(1037,1035951069262127206),(1051,1117015867252736089),(1061,1053940181017772170),(1067,1135030266030686301),(1081,1121502422369697965),(1099,864771402066083904),(1100,16175128798),(1101,810743601982406702),(1104,1008886590141939808),(1105,7932924206094562181166),(1106,15503966415),(1111,68009198580250196396597294),(1113,1135006073687965820),(1115,2089306092920087586909012038434833),(1130,1573046),(1159,8265123215508995563547),(1161,9335079445721964413122),(1228,783720353071489158),(1233,62568626568108447523151926),(1235,284755528881373903497283764246),(1236,139101174382762),(1239,36573843430029008950460454),(1240,123706736386193),(1242,1121502422369714342),(1244,72542670448848202592682128),(1250,828762948495417479),(1251,828762948696940713),(1253,133603280740522),(1259,136904298954967),(1260,36574175493949131160223792),(1261,309521583996834513706558095408),(1262,1071953480082833547),(1263,139104596893867),(1270,1121520015226888345),(1273,3383643),(1274,2892123),(1276,1139531664957218976),(1277,1076465869292830766),(1280,3449175),(1282,3383639),(1283,104576695564619044209549341),(1287,29319808829438021958082586),(1289,1139516820342284448),(1295,9298028306845622304814),(1296,16980418748),(1297,100616656593031),(1300,1491118),(1301,1004406082742042763),(1306,106115221569709),(1307,133606032556210),(1308,12617924747),(1309,8264911540831501680686),(1312,1040449725315760270),(1313,14899863727),(1317,3416411),(1318,34759975017706604842237978),(1319,34760011924706101771681818),(1320,31435871735624143372337174),(1321,1035945575462789254),(1322,1044962120432017583),(1323,1040432130981970062),(1325,8929088872837496332352),(1327,1573038),(1328,130857387450534),(1329,13208413754460270542886),(1330,783706608773414958),(1331,9187577558973266985127),(1333,1035923583082487942),(1335,8781519474430888452238),(1337,106115154485418),(1338,16711983288),(1339,101167351906451),(1340,101167351931027),(1342,9150593984535890436142),(1344,1071985917487980717),(1346,3383659),(1347,3088747),(1350,3383667),(1358,999912928475013255),(1359,12416622746),(1361,2028448957264014187361744988487686),(1363,13872496542212319518776),(1371,27808651554922487624187926),(1378,1071985919098314891),(1380,131956429406352),(1387,3481963),(1388,1071960626908471438),(1394,122060489121946),(1397,139104597278913),(1402,15772426447),(1404,309521584070549423607439925273),(1405,1080969468987310097),(1408,12765709898993713274909),(1410,8892402596458196713614),(1413,70125667395848190443806784),(1414,864770300876283968),(1415,1080969473349509184),(1416,74962293218737005958824136),(1417,8412728726839155589314),(1420,16175055023),(1424,5111783787408652626005325860470984),(1427,9002983991055238496320),(1428,71939277531271850311139392),(1429,75264635363109006095352008),(1430,1121515066820534441),(1432,69519986937908557633470598),(1435,3039579),(1436,133602945056918),(1438,133602945089690),(1439,284758853980834210783664201807),(1440,106114483306650),(1444,71938244396500788295458962),(1447,134706416558269),(1448,1139544860908757171),(1451,133605831098551),(1456,999917328870326343),(1457,1035925232752582790),(1458,70730351792736862400528588),(1460,73148203422957272563351750),(1461,13356005721448725102666),(1466,1139544311555596466),(1467,783705507583762478),(1468,134156727894199),(1470,15772401871),(1472,783705507583615022),(1473,1008901981626556462),(1475,869295345343209638),(1481,1076488417939357864),(1484,134156727763127),(1485,74962256325246109491724454),(1486,139101174317210),(1489,9335151511563211866284),(1491,129205234016395),(1492,1013416031648415897),(1505,4908922547125590342974219367334092),(1507,133603012305062),(1508,1121502422705299632),(1511,136905573728345),(1513,35063091988392191936053318),(1516,139103993299117),(1517,616567892894588977933727752392),(1520,8486331036855090659496),(1525,100616455241875),(1526,100617461932186),(1529,1121523865061089449),(1530,1121523315305275561),(1531,123709353738286),(1533,67103352950434546278785162),(1536,29319808829433623911571482),(1537,1067475172176052429),(1539,133603280740506),(1542,106115221553325),(1545,1044962122311327951),(1549,1121502422705299616),(1561,12618090910408166268950),(1574,869295895300276381),(1580,12617859219),(1581,100067639132328),(1587,9298023808193931911324),(1588,824252201505603735),(1589,873796744135131270),(1590,69521425950599287017750671),(1591,69521425950599287017750662),(1594,1094498968963571890),(1596,981870491076845706),(1597,1040432681274695830),(1598,39549157744366023161490262293113553030),(1599,1040455773166624934),(1600,76473561110659443088392348),(1602,15369437304),(1605,1049460773398061206),(1610,8855094760100280189025),(1612,599230082477750450636423577739),(1613,999919527356743773),(1617,76171182144862937689718954),(1623,16107618416),(1626,864790096045736000),(1627,8412584591307564245127),(1628,564559297937638673671957897362),(1629,299616249703458678613349761050),(1635,8818512056613516525702),(1637,1139547061408850093),(1638,9335169527061367193780),(1639,824256600088977543),(1641,72844938756707061037490322),(1642,7084360468456138932288),(1645,864770299802542144),(1647,11946795162),(1649,8486466149785069477952),(1650,1080969470195269649),(1651,12416622762),(1652,1071958427885191337),(1654,76473561178222231981219978),(1656,139104395583661),(1657,1071952930192703630),(1658,1008901983706931246),(1659,833262149740863630),(1662,6420169582762187407393),(1663,74961998034795331998515350),(1664,132506722099376),(1666,16443154571),(1667,70730351788228314701971594),(1668,968374537145409671),(1678,1139547611231781052),(1680,27808651514382943346966542),(1681,1080977171944701998),(1688,58337386208482036852465718),(1689,139101174431920),(1695,1139547607875846313),(1696,1121502421899878560),(1704,12765628834750780792858),(1705,16308920494),(1708,1121523865061171383),(1711,869295345141883040),(1712,9150449800622499168281),(1721,1139516820946280621),(1724,15772401839),(1730,34760233285634986286137366),(1731,1071984816164249742),(1732,589330189051624733917454647434),(1735,8560298174177856389209),(1737,7158183473546855112838),(1738,15503966383),(1739,76170591776981236353024093),(1741,1139516820879220912),(1742,869298094457921712),(1743,4827778044664619290737872855204008),(1745,616567892451844588970341572791),(1749,7121276478999942758446),(1750,132507124932784),(1751,569519521424225365398324953222),(1756,75264635363083714307678375),(1762,71938244396500787288752267),(1764,1117005966950203505),(1765,299615645461891783585207615510),(1766,963853893275631759),(1770,15101190319),(1777,71939498851661743459262606),(1779,69520060747404500412448832),(1780,1116991675178483832),(1781,7121276479000144109688),(1782,12765628834200420999194),(1784,13355924648408021327914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1346228 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c4128dd50421 0x1b6c64d8378829f 0x18c38487f10302 0x1d4404487d9151a) (w 0x40c499849504ea 0xae4199833101ce 0xbd417c8dd50556 0x4c440f836d03de)) (q (w 0xd0c00d814f1316 0x208c6ea811a8263 0xe1c1a681311312 0x5340dc81b101c2) (w 0x21c04580030306 0xd8c082835e81c3 0xe341a68291143e 0x97404580e10712))) (q (q (w 0x13844ed40e1810e 0x2341b6807b0256 0xa2c6f38deb143e 0xbf412e837704fe) (w 0x205208dc315061e 0x128c29881ad078e 0x60c095847508d6 0xbb41e2825a8263)) (q (w 0x2d0419d815f028a 0x8b41c581bd00e2 0x142420f8b6880e3 0xe9c1d583a307a6) (w 0x2ac049825b0c76 0x8b40b98071012e 0xc3c17e838b0262 0x2ae01c811b062a)))) (q (q (q (w 0x4c61a7835103a9 0x115c0b980971271 0x262c459822d00e2 0xbf409880ab12ce) (w 0xe408d8315061e 0xf0c4fa83fc8157 0x5ac4ab8863126e 0x107c0b981ad012e)) (q (w 0x6441c5822d00e2 0x21141b189831bd2 0x2ac4b289231322 0xc3c18a80390236) (w 0x21c001801b01c2 0x9c453986b280e3 0x1a1c37982bb178e 0x21c6bc859900e2))) (q (q (w 0x56c11889b880e3 0xaec13f804d042a 0x2ae0e180c0810f 0x8541c4808706c5) (w 0x3fc17c80ab009a 0x1c418b83f90576 0x1624037404d8006 0x41402289690b96)) (q (w 0x37a4046819f06da 0xaac026808b03de 0x3fc17c81e9055e 0x1c418b83f90576) (w 0x150c1f4404d8006 0xbe410a8a6b006a 0xfa201ac31701fe 0x35e401a838d036e))))) (q (q (q (q (w 0xc0388317009a 0x82c029848a806b 0x6b40d8881a809b 0x82410d81f880a7) (w 0x1be3298c1318fe 0x70c04888af1179 0xd4229859700de 0xe4048406f8006)) (q (w 0x70c46640718386 0x118c130406f80de 0xdbc32a8a61062a 0x114c2cb806f03fa) (w 0x7d420e406f806a 0x40c08086b30242 0x109c21082d708c2 0x114c37982bb0caa))) (q (q (w 0xc01a806f010f 0x170c25f858280df 0x77c0fb8221007a 0xe241c682511372) (w 0xe24048845d0542 0x114c2cb81c3071a 0x1c40378003006a 0x365401a8003010e)) (q (w 0x3132001c081006a 0x1342fd4035861e 0x1ea454285af0bf2 0x1af44ec86910fbe) (w 0x20b415584d9033a 0x128417e83171352 0x76c11f8c0d0c32 0x4f466681c70b12)))) (q (q (q (w 0xd4c51082d71196 0x23342e588cf118a 0x22bc5c1404d91a2 0x1344668b7d117a) (w 0x232400181c3117e 0x49409c404d8386 0x18e425089a905da 0x33340e381db181a)) (q (w 0x288416b82a3027a 0x70c691406f86a6 0xd4c51083830822 0x134379806f0c9e) (w 0xc5420040718006 0x10dc0388d331b3a 0xc1a9804d00de 0xe2418a8446809b))) (q (q (w 0xd4c026838b0982 0xe64214404d8006 0x166411e8b5700e3 0xa1419e806516fa) (w 0x13437982bb1396 0xe12026c00306a6 0xe841928401061e 0x1c411e408786a6)) (q (w 0x166419e868900ca 0x21c15282bb1396 0x1360018353009a 0xd4c0e3826b14e5) (w 0x24cc59f895280e3 0x3722043c94312fe 0x21c4c340ab8246 0x14c4bb40878156)))))) (q (q (q (q (q (w 0x1bb430c8a9d010e 0x20dc0de824102c2 0x1a2c14b827f020e 0x14e0648353086a) (w 0x14c07e8c951475 0x29cc11a829704ba 0xe0c18682f30192 0xa2c02281c700c2)) (q (w 0xd4c510804d0522 0x300c37640538006 0x11ec11d85471786 0x3243ff80530362) (w 0x18418686ab05e6 0xa440e38435008a 0xd4c51083830516 0x2282029c003009a))) (q (q (w 0x2ae3a8808782c6 0x24c20f88110229 0x28441b80ab0016 0x1102055c05f0106) (w 0x2ac0d8814b0a8e 0x5cc379805f0cae 0x100415184a10142 0x367418b8315199a)) (q (w 0xd4c51080531a66 0x13ea029c04d0006 0xd4c21b84050522 0xbb40928c6c8157) (w 0xa8c25089a902e6 0x34cc6ce8315199a 0x2884379865700e2 0x1c62ca80ab06a6)))) (q (q (q (w 0x14c1c584c1038d 0x1654055835300e2 0x367a029c003009a 0xe8414c864b19e2) (w 0x8b45c3840080e3 0x272c2cc8b7504e2 0x14c6bc86f30576 0xd4c510804d00e2)) (q (w 0x271c5f0404d8006 0x1c6228812a80a7 0x162a055c4ef0381 0x277c5d140c1862a) (w 0x22940e1879e81c3 0xc542744115809a 0xd4c1c58389038e 0x224055411b82ce))) (q (q (w 0x21ac40488c101d6 0x22f4467884d105a 0x70c45f828911a2 0x1bcc21288a500de) (w 0x60c001804d08a6 0x4540dc81b70362 0xc02684530236 0x13444c804d1b2a)) (q (w 0x29e15c80a680df 0x41c00a80c91b25 0xbd4133833a8157 0x49624080aa822b) (w 0xefc098c22d016d 0xae417589dd04ee 0x53602281148273 0x24220a7c1ef13b9))))) (q (q (q (q (w 0x1bc52f415b934e 0xbfc0d3886e82bf 0x5ae1ac833882c7 0x5ce15d8b311671) (w 0xeb20c8c1a3120d 0x269a0d2c33f06b6 0x18466a41a78a66 0x12444b41ad8682)) (q (w 0x1bca024c35d0592 0x68c12e845713f6 0x20c407a83f88367 0x70626984e111f2) (w 0x64403781b302bd 0x8bc1d641b380de 0x5041ed41a5834a 0x62e437818b10a2))) (q (q (w 0xcfc19e82b90399 0x71e1e8886e838b 0x2faa0eac657089d 0xae41a041d98202) (w 0x21220f5c23703cf 0x6860e381a1032a 0x23da0cac1950e89 0x71e48288fb1bda)) (q (w 0x6840c581410329 0xea424c8dae8317 0x23c02841958912 0x6cc58c815e80a3) (w 0x6560ca8c6e82bf 0x9da0a7c295029d 0x192c14a81b383de 0x1a40068c9883e3)))) (q (q (q (w 0x7d625c81c480d3 0x2b940e28069067d 0x7161698b5080d3 0xd220fbcce311ed) (w 0x50c0c540cf819e 0x874098418b8342 0xfba098c27b04fa 0x102c29240438086)) (q (w 0x1f8c58841f996ca 0x2caa104c42b0862 0x1dfc467420b8a1a 0xbc01584cc841b) (w 0x20e4097887a805f 0xa6c406412f8326 0x20c40c2886e8327 0x63c413418590a2))) (q (q (w 0x186c1ec8d508423 0xc9c5968d408427 0x8460c482108433 0x1c9a117c3fb16d5) (w 0x62443d42318c96 0x6260d088fd10b2 0x21220d0c3a70ed9 0x61410888290332)) (q (w 0x66658788f6830b 0x50c0a081cd1691 0x1e3456b822e8423 0x19540f9830a8477) (w 0x8fe006884a83e7 0x1902120c391001d 0x90a12dc4310856 0x129c5cc424386a2))))))) (q (q (q (q (q (q (w 0xfdc551425d8936 0xd4c3f689a8850b 0xa8e14887a48513 0xbec68481010399) (w 0x11467382f6854b 0x33a417c42ad859e 0xab637882ad03de 0xbc40e7802b04f9)) (q (w 0xac06942b38572 0x1bc40968a2a81a7 0x10e1eb8042825b 0xad2161c31f0af9) (w 0x35c0838013069a 0x29d402282f7136a 0x3ee18c80fb0042 0xb1e11b849f00b9))) (q (q (w 0x165a167c3530805 0x11410e828309f6 0x195463d82fb0402 0xc7415f428383fa) (w 0x7ec68482f904ea 0x31a413a42bf8206 0x17c216dc2350292 0xae402542ff9916)) (q (w 0xc2e3258b048097 0x41a18fc1450151 0x2c2191c005001a 0x356403740b182ca) (w 0xc960068dc482cb 0x1294168812901c5 0xcf402d817102de 0x16e0a1800d067e)))) (q (q (q (w 0x2ea2001c9ed0005 0x1e3c0e340e3862e 0x4a621c817b02fe 0x292c21f817d038d) (w 0x12dc3c0877d0ef2 0x21bc094c4390252 0x142c1dc85f707f6 0x119c5cc890882df)) (q (w 0x1dac16c813082e3 0x5ee05a8b571732 0x22da0bfc64b15f5 0x171c23c8903106e) (w 0x4c418980f50066 0x297c47c886f02fe 0x235417d88d51202 0x186423e86ee838f))) (q (q (w 0x24344ec856b03aa 0x372c4ed85cb11ee 0x6a45cc41d5920a 0x6a62e485970d7a) (w 0x7544818a550b8e 0x225c07582fb0066 0x242c0a388f909b2 0x2a7c16a8907054a)) (q (w 0xa6c022831305b2 0xca4098823504fe 0x240413e832104f6 0x1cb446a886f11ea) (w 0x3d441882fd14be 0x75461988fa83ab 0x9ec3ef82a9140a 0x372c2e589fb0d7a))))) (q (q (q (q (w 0xbf452f81c3120e 0x21bc07a883101d6 0xdc05e82848553 0x17fc09d8aa70076) (w 0x292c3ef811f023a 0x1df4502871d15ae 0x30cc6c287850f02 0xde0c680eb08de)) (q (w 0xec06c84231545 0x17fc2fd8aa7010a 0x1f7c0c0811f023a 0x2814384871d15ae) (w 0x10240c687850f02 0x225c47b80190ad6 0x5140a388b710a2 0xdc47d8a9f0266))) (q (q (w 0x8d414d880d031a 0x192c13e827b0452 0x2de448485890552 0x78418982d91216) (w 0x23cc44a88ff03ba 0x240c17e890511aa 0x3ac52f872d0b32 0x6643780f51062)) (q (w 0x2034099818d116d 0x9d4128828d067e 0x242c18e8cb519aa 0x192c4fd89071b96) (w 0x70c48080190262 0x240c17e88d514be 0x21bc07a883101d6 0xde1468b0c8033)))) (q (q (q (w 0x27ec13a803b920e 0x4c465a8cd50c96 0x13644858313063a 0x297c0e189010032) (w 0x6607a883111aa 0x15b4050809f15b1 0xd02042c4c9198e 0x32d415c808501a2)) (q (w 0x72c053831319aa 0x297c0f788f503f6 0x33540f3408591aa 0x7ec0e580a70626) (w 0x235452f81ef11ea 0x6fc12b80b8817b 0x331c014856509ee 0x50406884cb0992))) (q (q (w 0x3354042828d017a 0x3d40f78313196a 0x297c0fd81cb014e 0x2f4a014c8d511ea) (w 0x1a342c489070b96 0x99c48689050cd6 0xce40d6823704e2 0x33fc1d9846701a2)) (q (w 0x15944848bfb0992 0xb6416a88fd0906 0xa4485832f0382 0x7f448181ef09a2) (w 0x72c05380f50572 0x235447a8a5f03f6 0x2a7c66a8340810b 0x72c05382b903de)))))) (q (q (q (q (q (w 0x235447a8a5f03f6 0x16cc2b68b608173 0x24141fe858911ee 0x1e5c17489f30f52) (w 0x14cc600857307e2 0x13b45cc88fd1212 0x80401486c309ce 0x240c0f4886f1202)) (q (w 0x23ec099808503fa 0x5040c28851028e 0x34466380a701ea 0x7ec47a81cb0172) (w 0x23da014ca5f11aa 0x57c600856d07f6 0x8c40dd8580817b 0x24042758b130412))) (q (q (w 0x241c264856511ea 0x133c1d989af0b96 0x7a42b28cff18de 0x50404281fd1206) (w 0x34466380f505fa 0x32d4189890b0172 0x72c05381ef0052 0x235447a8a5f03f6)) (q (w 0x2f4163890481b3 0x2e642ca80d911fa 0x32d418982d905aa 0x23ec42881850052) (w 0x51c0a080d101ea 0x21405c80a70266 0x7f40fd88f50396 0xa646a8a5f03de)))) (q (q (q (w 0x96410289cb0b29 0x8dc32082ad0c2e 0x24041f883fb120a 0x4dc60040858de2) (w 0x75c0fd83008173 0x8b41c883590142 0xabc04d8130817b 0x2fac17d82f9039a)) (q (w 0x2fb206cc2350de2 0x7bc1338cb50422 0x2f415680d903f6 0x235452f88f51202) (w 0x404014411d8de2 0x7ec47a8235039a 0x81a08fca5f11aa 0x2424428890d09c2))) (q (q (w 0xd5c0c588311216 0x1b2c5cc834306aa 0xd0425e84c301fe 0xab467387bb0676) (w 0x7bc65a8045023e 0x235452f890103f6 0x32d40a78ce4823f 0x28ac0478287101a)) (q (w 0xab413e802b112e 0x7643788a5f1202 0x336a09dc8d5023e 0xbe409881458126) (w 0x7341528103055e 0x47c0ec813b046a 0x235452f88f51202 0x47e2b688f70de2))))) (q (q (q (q (w 0x4b413e8145112d 0x23dc37888d503b2 0x297c08f822d0ada 0x53e04783208277) (w 0x297c0148459101a 0x47c2b688f70de2 0x4640eb418b8276 0x7ec0c5810105e2)) (q (w 0x297c47a811f0276 0xd02080c6f111aa 0x8b405e811918f2 0x2e640ad40bd8de2) (w 0x2fb426a82dd10ae 0x20c40b180ab00c2 0x72c11583b70192 0xbbc07381fb11f2))) (q (q (w 0x15bc17880bd196a 0x23d447e88fb0202 0x18646a8a5f03de 0x47e0d38171141d) (w 0x47c26884d3164d 0xd0442881890266 0x18411a83050596 0x39c17782f1017a)) (q (w 0x15bc47c88f51202 0x7bc47e88fb0202 0x5a2030c8d514be 0x264156830b0642) (w 0x235452f8901046a 0x2a04050413b8de2 0xb645ab8cb50b32 0x47c48483f108ce)))) (q (q (q (w 0x13540d380b9141e 0xbdc07a883101d6 0x4dc09d81cb0572 0x18408e88510312) (w 0x23d40fd81fd03de 0x1bc446a8a5f10de 0x23ec080856f11f2 0x2640e7406191fa)) (q (w 0x36415781310602 0x1bc417d82f917d6 0x9940b68cd48173 0x23d417682af0566) (w 0x36637888d514be 0x29542e381a91215 0x4c400c831305b2 0xc040158033046e))) (q (q (w 0x235405c80e70de2 0xbf448088f514be 0x20346808ce4823b 0x4c4111821d012e) (w 0x225c05582870026 0x3d441884d5023a 0x1bc406c82f5017a 0x235405c810111f2)) (q (w 0x1cdc48088f514be 0x297c080856f00c2 0x165a030c8fd0de2 0x4cc28f81c702f6) (w 0x20341438a9f0156 0x3d40ea813102c6 0x23f446a890105ea 0x1842b588f70ad2)))))))) (q (q (q (q (q (q (q (w 0x39c52f86f10e5a 0x1e941948cda812f 0x23544808097055e 0x1842b588f711fa) (w 0x297c378827d045a 0xbec1958044812f 0x240413e822d012e 0x25e37888d514be)) (q (w 0x23d411a81450399 0xa3c40840b991ee 0x2e41568277051a 0x235452f890117d6) (w 0x1842b588fd0de2 0xd6c16f40b9812e 0xc7c62c82b30192 0x76c116812d03ae))) (q (q (w 0x297c47a890103c2 0x1ca05ec6f111aa 0x295467140738572 0x23c66d40d98766) (w 0x235452f8073112e 0xac2b588f711fa 0x40603080b9012e 0x2a7c009822307c1)) (q (w 0x9a40e682650192 0xac05e8101046a 0x23d448080970172 0x23f437888d514be) (w 0x4e030856b11ee 0x25e406814f112d 0x116407a8a790622 0x240407380eb1062)))) (q (q (q (w 0x23e447e86f110de 0x4c0f781fb11ee 0x15ac2b488d514be 0x64c1ff40b980c2) (w 0x115c2e4890708b2 0x23e447e80b914a2 0x7dc48181e911ee 0x235452f801303fa)) (q (w 0x2e6030856b0ad2 0x2d3c03180e90a55 0x7d467983970576 0x8d40a483050682) (w 0x29e436588971a0a 0x134c418890b01ea 0x1bc447a84d109aa 0x1842b488f911fa))) (q (q (w 0x297c00981ef03f6 0x335418f401391aa 0x4e00980b880c3 0x2a7c5f68a790309) (w 0x32418881848173 0x73466a80b90282 0x23d4480822d046a 0x242205cc8d514be)) (q (w 0x1df4527801d803a 0x214448684b50a6e 0xd0c1aa835703ee 0xabc673833b0186) (w 0x23e42b388d514be 0x4c2b188fb0aca 0x2f6437817702ea 0x61c07a8a79012d))))) (q (q (q (q (w 0x297c4378851030a 0x2a204bc6f111aa 0x32d404b82cb079e 0x235448080b9017a) (w 0x20340c68830812f 0x9f417c809301ea 0x7ec378886f01a6 0x161205eca5f11aa)) (q (w 0x295414d86c50162 0x940c68019101a 0x614092802b0066 0x333c17d833d1062) (w 0x335402282870892 0x25c0fd80bd045a 0x235452f886f1202 0x4c2b288f90de2))) (q (q (w 0x24c19440978306 0x288c418818d101a 0x1f7425a40b18de2 0x88c1fd80d9017b) (w 0x23d427d8265120a 0x23ec2b288f903a6 0x5dc0bc80130ac6 0x297c04b81ef10de)) (q (w 0xa4c587410191aa 0x40408fc295023b 0x4c0e98a5f012e 0x11bc07b84b6812f) (w 0x8844848b0b01b2 0x9945e3890d0556 0x214407a804905ea 0x23d40c681871062)))) (q (q (q (w 0x23ec2b288f903a6 0x13440bb80130ac6 0x235405881ef012e 0x20c2024c86f14be) (w 0x3d418e80b19ac2 0x124406829304ca 0x235452f88f503de 0x25c009856511f2)) (q (w 0x33541ac84f68093 0x13644858313196a 0x23d407a8831030a 0x23e437888d514be) (w 0x12404b80130aca 0x23c023889681ef 0x3dc16280b904f2 0x12437888d514be))) (q (q (w 0x96c12e856081ef 0x241402b85851212 0x89c48681971216 0xb741ab810710a2) (w 0x2e4039834306aa 0x74c22482f7022a 0x158c47d856511f2 0x21bc0ba81830026)) (q (w 0x2354022809709a2 0x1241468cb51202 0x297c07b829b120e 0x3d418980b08203) (w 0x3dc1468cb50202 0x159447c88d514be 0x25e02480970026 0x271444b80b90595)))))) (q (q (q (q (q (w 0x20c442880f514f2 0x25c406818d030e 0x297c43789010092 0x292c28b404991aa) (w 0x242421f846f0eea 0xbc415d81f7010a 0x297c096811903fa 0x159c0e986f111aa)) (q (w 0x158c47d856511f2 0x15c00e40978026 0x242c48687290a6e 0x89c1a183570302) (w 0xc4418283af01ce 0x4dc04b8045196a 0x225c11a82cb10a2 0x23d44808a79138a))) (q (q (w 0x23e446a8a5f10de 0x4c2b188fb0aca 0xfec69040498092 0x8dc09b8537120a) (w 0xd5c0398851121a 0x7dc055810706aa 0xabc06182f70892 0x159446a8a5f10de)) (q (w 0x158c47d856703a6 0x4dc42840b18026 0x21bc4808241012e 0x32d4009856311f6) (w 0x25c0368896812f 0x1240588cd5008e 0x12637888d514be 0x298c02b801d0f55)))) (q (q (q (w 0x2434483890b0a6e 0x8d40288851044e 0xd0c1aa82dd06ae 0x23d41d781cb020e) (w 0xbdc2b188fb11f2 0x240c17a81e90892 0x297c46a80c303ee 0x7600985670aca)) (q (w 0x16640b7807514b5 0x1cc0648237120a 0x30c17b8903003a 0x20341908045196a) (w 0x124041808902fa 0x235452f886f1202 0x159447c81d30de2 0x76009856311f6))) (q (q (w 0xa0c48481f71499 0x297c48080c90906 0x158c47d856711aa 0x23e448584d90266) (w 0x12641880130aca 0x161c35e8a871be1 0x6452a85c70b92 0x7ec17d802b0066)) (q (w 0x13641fd8049112e 0x8dc11a890b120a 0xc4c16c8a9f0452 0x297c1578ce705aa) (w 0x23e40e986f111aa 0x4c2b188fb0aca 0x12607a883105fa 0x1bc409682eb0231))))) (q (q (q (q (w 0x1b61478b0e80af 0x225c0fd8277051a 0x335400981d30de2 0x740248cb500ae) (w 0x348202bca5f11aa 0x214448681f70a6e 0x21409981fd0106 0xbec56c835906b6)) (q (w 0xae405080730682 0x12465a8cd500ae 0x1bc446a8a5f003a 0x23ec2b381d30aca) (w 0x2f200ec0130ac6 0x3ac48284d907f6 0x8dc06c890b0106 0x88c18e81311062))) (q (q (w 0x21bc48080f50226 0x159447c81d30de2 0x774009856311f6 0x235452f801d03de) (w 0x12408f82648093 0x4c0e9801d03de 0x4e46a8a5f11ea 0x8dc27d81f10239)) (q (w 0x297c21f83fb120a 0xa7c25b401d91aa 0x11bc00e87771402 0x297c0f78bc71212) (w 0x884130401d91aa 0x12647a8ce301b2 0x1cb448283fb0251 0x21bc024801d0106)))) (q (q (q (w 0x242447c846f0a16 0x235452f81ef178e 0x26c0888896803b 0xae403982f28093) (w 0x7bc18082e7112e 0x235202bc8d514be 0x12652f82350092 0x113424280b314a5)) (q (w 0x165c0248d871b12 0x27ec02b8235046e 0x70c285801d11ee 0x297c0f78bc70026) (w 0x31ac17a401d91aa 0x32c54e81ce8093 0x4c47a82f505f2 0x235452f81ef046a))) (q (q (w 0xae419b849680eb 0x51c0668d06810b 0x1d404282f4812f 0x7bc5e38013046a) (w 0x7447d88d514be 0x241c0578b0c80eb 0x235402b88f703e2 0x5fc40640af94be)) (q (w 0x9f413a82930163 0x2bc44b8149091a 0x7bc5e3801300e6 0x15c47b801d11f6) (w 0x7652f88d500ea 0xbe203ac2931619 0x235452f81ef003a 0x15c1498198803b))))))) (q (q (q (q (q (q (w 0x7411b84fb03e2 0x2c3200ec8d514be 0x1d447b4057811e 0x8d40f8890705ce) (w 0x9d203aca5f11aa 0x23dc483807500ae 0x225c11a82e703e2 0x7405382f90206)) (q (w 0x7646a8a5f03de 0x4dc0e48197120d 0x24344288c670686 0x69405481f505e2) (w 0x21bc47a89010682 0x297c11a800511aa 0x604044880c80af 0x1e44483870900a2))) (q (q (w 0x8d44378a07032e 0xd5c1e6407594be 0xd0c03a890d015f 0x9d4669803a80eb) (w 0x1d419d82f1008a 0x17c0a18851030a 0x23d448080570266 0x297c11a800d11aa)) (q (w 0x12ec593403b81ce 0x14a415e80a3169e 0x9d44838063011e 0x319c1a182610392) (w 0x6940fa82f1121a 0x23ec0a4831f0682 0x23d448080ff0076 0x7400988d510de)))) (q (q (q (w 0x297c11a80050872 0x123463382da80eb 0x1a418f8341034a 0x8d400680050292) (w 0x17c52b890280d3 0x23ec237805702de 0x240403a88f900d2 0x8d400e801311aa)) (q (w 0x1e2202bc90914be 0x1a609b8a07030e 0x2fc0a1816b1969 0x2034044806880eb) (w 0x2b5c117890700a2 0xcea028ca070f1a 0xf5447d4069815e 0x2144034890d00a2))) (q (q (w 0x21bc02b82ab00ea 0x297c11a801d11aa 0x1b4022405181ce 0x98452b82f5011e) (w 0x1442c4890303fa 0x7446a88f51202 0x1464848a5f046a 0x11413b82b104f9)) (q (w 0x15e328823505e2 0xd0402f80a51589 0x144482865100ae 0x8d400e88d51202) (w 0x8ec503405194be 0x11bc20a88f880af 0x2cdc28b406d88ce 0x16241fd806d0cf2))))) (q (q (q (q (w 0x19c47d805d120a 0x10e400981330292 0xaac63d85951206 0x8d4484805105ee) (w 0x281a02ec8d514be 0x4c437806d02a6 0x31ec48185890872 0x1bca036c8d514be)) (q (w 0x4c03582f904e6 0x23d40fa804504ae 0x235411a82f7000a 0x1ae52f801d1202) (w 0x18c5b5830b120d 0x1f5456b806b07e2 0x8e44828589121a 0x7d4633804504b2))) (q (q (w 0x2a417b800511ea 0x7448081a5046a 0x235452f8c7b1206 0x36e413a406b9212) (w 0x1054485848d0616 0x19d4233868b0d1a 0x1b447d806b0cf2 0x96411c89050b12)) (q (w 0x7d4486885118ce 0x23d402e81a50152 0x3400284390026 0x1141558c7b1206) (w 0x8d4484805105ee 0x7448088d514be 0x166407f823280a3 0x23ec00685f70076)))) (q (q (q (w 0x235415d83410292 0x241202eca5f046a 0xbdc0fe805d1af2 0x297c02882bb178e) (w 0x14600e801311aa 0x3245ab81eb0b31 0x2f1c44b81fd0456 0x11bc0b7405d816a)) (q (w 0x10cc47c890500d7 0x225c4818595014e 0x235452f81fb03fa 0x242428580510872) (w 0x29c081889680db 0x240c32a85c68113 0x1cb4482859700d6 0x242452f802b0066))) (q (q (w 0x1b404488f90092 0x235452f88f500ba 0xbdc46a404980a2 0x1ac47c40a38092) (w 0xaec03682f880d7 0x12646a80490146 0x225a036c2f911a9 0x14403681fb14ee)) (q (w 0x25a036c8d514be 0x2c204bc14703d6 0x2140698275051a 0xac3968901008a) (w 0x10e404b889703f6 0xbd452f88d50026 0x22404b889703f6 0x12447d806d00ba)))))) (q (q (q (q (q (w 0x235452f843900a2 0x2ada00ec01d0026 0x4c3794049979e 0x70c00e89fb00a3) (w 0x7ec15c81ca803b 0x14202ec2f905ee 0x83a036ca5f04e2 0x21600e80f50d6a)) (q (w 0x7da025c3590095 0x280447e84b71baa 0x2c0455b878b09aa 0x20c447c80eb14be) (w 0x14dc437801d01ea 0x242412386888113 0x34447d808908de 0x21441a08133028e))) (q (q (w 0x242c1898cb50096 0x1b4034890d010a 0x7bc01481cb11f2 0x23d417d81fb03fa) (w 0x7400988d514be 0x1c2404181808053 0x2243c88cd514ae 0x11bc4858b01063a)) (q (w 0xabc52f8af9026e 0x12b446a82bb1212 0x2144437883101d6 0x12e00e80f5030a) (w 0x4c52f817f0de5 0x5bc219890480db 0x21647b850b08de 0x24c47b806d1019)))) (q (q (q (w 0xbac52f80190136 0xae447a81cf003a 0x4c0148d9511aa 0x2c64483406d94be) (w 0x4c52f86bd0b96 0x182044c01d05fa 0x1a3448640619202 0x33dc0ce833119da)) (q (w 0x242c221832f0b96 0x1b447c82ab05fa 0x1624098864b120e 0x3654481872d120a) (w 0x7407a82af05d6 0x24244808a5f0026 0x28e46a80290576 0xc7415f80370011))) (q (q (w 0x192c4fd89070146 0x23d40e781c30262 0xa415782eb0572 0x240452f88d5003a) (w 0x23f201bc06d11f2 0x297c2768b1919ca 0xa0448240a38026 0x8743ef84fb151a)) (q (w 0x28c485832f0112 0x1c54268880d08ce 0x23e401b802f0126 0x24246ca890300da) (w 0xaec15782b9039e 0x297c47a80290556 0x7407a801311aa 0x151c2a483688053))))) (q (q (q (q (w 0xbe2948a9f03ea 0xbc47d819500d5 0xa0c481815f11fa 0x4c46a88f51202) (w 0x18c02f800d000a 0xa452f809911ee 0x242400e80f50402 0x24142ca8116805f)) (q (w 0x3d4480802f0506 0x235400e8a5f0052 0xbfc05186c6805f 0x15c47d848d0a52) (w 0x241c48289030b12 0x27740e482390caa 0xbac633825910a2 0x23d41a081f50152))) (q (q (w 0x34002801310de 0x203404c88f700c6 0xc4c65a8909011e 0xbc18e81a5121a) (w 0x7452f8235167a 0xa402f890111aa 0x162402b8b28805f 0x272c19c890900ce)) (q (w 0x21bc1858ad9120e 0x214452b89030026 0xbac034890d00ea 0xbc67b88d504fa) (w 0x297c0148235003a 0xdc673800e806f 0xbc67b890111f6 0x297c0148235003a)))) (q (q (q (w 0x235413e82eb07aa 0x297c0148235003a 0x319c13a4037805e 0x6941a081f505d6) (w 0x23d4480814900c2 0xbc67b800511aa 0x297c014823519ce 0x12c47c4057803a)) (q (w 0xd040548195121a 0x4c4808b3d034a 0x235452b800d000a 0x8d400e802f19ee) (w 0x23ec52f86570052 0x6447c404b80ae 0x4c15d82eb032a 0x295c0068005003a))) (q (q (w 0xa411a88d5005e 0x18602b8a5f0cae 0xcec4868343032d 0x50c428806100d2) (w 0x15c47d804b0266 0xdc32589fb120e 0x740178cf70386 0xde52f8029046a)) (q (w 0x339c17581191969 0xdc48286510e5a 0xa411a802f19ee 0xa600e88d514be) (w 0x1cc1a0805f112d 0x7446a802905da 0x12b46e68018805f 0x235401482ef01ea))))))))) (q (q (q (q (q (q (q (q (w 0x297c0288655003a 0xec0178cf68033 0x31d444b88fb046a 0x33400c88f90206) (w 0xa417680f516ae 0x27ec3b5801d11aa 0x14432889050386 0xec47d403794be)) (q (w 0xd04017814919ee 0x7640818897046a 0xa417682ef01ea 0x70c4fd801d11aa) (w 0x297c0288651120a 0x6404b88fa805f 0xbc47c8323010a 0x1dac48180371212))) (q (q (w 0xa402886570caa 0x2354009801d01ea 0x193c23e401394be 0x105a00cc44d02aa) (w 0x2463e401d8856 0x63c47e4009801e 0x68c009400f82c6 0xa60f782648027)) (q (w 0x72017c1b90719 0x97c5ec834700ce 0x378c13d401d8de2 0xa8401740378de2) (w 0xee1a78012805f 0x34742bb811b0025 0x12e1ad831b0dda 0x28d2028c03b0675)))) (q (q (q (w 0x12c02bc0130072 0xc64009404b8576 0xbdc1ad831b199a 0x4a030ccdf0192) (w 0x32417b80610072 0x2ec376406199be 0x15c1ad83450636 0x12c0f1856300c2)) (q (w 0x6c44fc405799be 0x306c08d40618ab2 0x18e40e181ae80cf 0x15e42b385ef0086) (w 0x1bc42cb88731736 0x159412a838705d6 0x1bb4172839d0372 0x1842b180670aee))) (q (q (w 0xe7409c835b01c6 0x1bb412a82e5070e 0x1bc403080670aee 0xd6c02b804b0ac6) (w 0x1e9419687308087 0x284c0338d5f02ce 0x1062025c3531442 0xc340874057862a)) (q (w 0x1141bd8289061e 0x10a034c3531442 0x1bb403481e10c5e 0x2042b1804b0aee) (w 0x42a025c35300ae 0x1841648067006a 0x159c02b804b0362 0x17b41a980810ac6))))) (q (q (q (q (w 0x5341c3403583a6 0xa2025c08b00ae 0xd441a6837b143e 0x25cc492808b0096) (w 0x158c01a80230072 0x8845f940298386 0xd8415381d10d5e 0x15e40dc82b515d6)) (q (w 0x34cc1c484450aee 0x2042b285631b56 0x234c1a98bf71452 0x2f2201ac1c30052) (w 0x76c0218151003a 0x28a41a9803503c2 0x158c2b3802911a6 0xe2200ec0810386))) (q (q (w 0x1b4401c81d3115e 0x204466801d0002 0xbc5c040298386 0x70c466802908ba) (w 0x1b4401c808103a6 0x27a014c01d0002 0xb1453781ef13ba 0x159c3788291005e)) (q (w 0x7400086d10072 0xe4121402f8052 0xd600e80010da2 0x10e0f2834d0095) (w 0x4dc1098b7901e5 0x14dc04685a714ea 0xfcc1bd8121077a 0xd4021836d0612)))) (q (q (q (w 0xe4014808b005e 0x20400e86d10002 0x158c2b3801b03a6 0x761a882448003) (w 0x8b41a7828b09ed 0xbe0db82248053 0xb4c09e842f016d 0xe3a01ac22d1746)) (q (w 0x31aa01cc21f015a 0x18639687310062 0xe2c1c4821d07b9 0x244c2bd83ee80cf) (w 0xdb416a82f680d3 0xec0f7896d008a 0x7ec48e81f48077 0xc1c06e406b8076))) (q (q (w 0xc3c050836c80db 0x12a03ac1ef00da 0x1d43a8806501be 0x7ec01d806b0026) (w 0x19617c803b92da 0x9dc674825106d9 0xc64037406b85aa 0x21651580758026)) (q (w 0x21403586f100e9 0x19601d823500ca 0xb5418a834f06d9 0x19448e805d0026) (w 0x15c014858a80bb 0x32e45e4806f0de2 0x4c17d82b9055e 0xec4b6891d00ba)))))) (q (q (q (q (q (w 0x99401480c08077 0xc54009405d8de2 0xc3c009406586da 0x8b4028406580ca) (w 0x14601d82ed00ca 0x28d41b6406585ea 0x1940f78013069a 0x134009406580a2)) (q (w 0x1ae3788655009b 0x1ac13b8cb90321 0x247403282af05e2 0x19601d807312da) (w 0x9d4035ccb90025 0xcec4b6891d00be 0x32dc0094075867e 0x1d4635802b04ea))) (q (q (w 0x19419d82af05e2 0xec4b6891d00e6 0x8ac2cc8b5680cb 0x8d411b8bc703fa) (w 0xd345378008810b 0x8b44b6891d0026 0x984026400980ca 0x24137826904ca)) (q (w 0x260328051123a 0x1d4415280f90155 0x8d4137802b18d6 0x1aa026c03b123a) (w 0x9ec17a82b9055e 0x134028891d12da 0x4a026c0650012 0x1340fd875100da)))) (q (q (q (w 0x19402882350012 0x1361c380128013 0x9c413582f50662 0x2602880650012) (w 0x36e403682dd06d9 0x31ac3a882f503de 0x24045803b123a 0xcc413a406580a2)) (q (w 0xabc0228cb9085e 0x1c018802b05ea 0x25b448e808b00ca 0x4c00480510076) (w 0x7e4503895280cb 0x262c074826510be 0x4c5ce8cb906a2 0x162433a87d7036a))) (q (q (w 0x25dc2ca815712fe 0x8d4006896d123a 0xaac4c3888500ca 0x24cc17a8333055e) (w 0x1445e38b4f0d16 0x2fd41ca81f280d7 0xc8c5ed81bc80db 0x4c1a88d41024e)) (q (w 0xfac1108275011e 0x1b403586cb0d92 0x8d401d896d05ce 0xee028800900ca) (w 0xec022808b0025 0xee02882f512da 0xec11a800d00e9 0x14417a82af00ca))))) (q (q (q (q (w 0x36e43dd836c8077 0xec0f780130116 0x1440048065046a 0x306c201838c8077) (w 0x94c27b40518632 0x1bc4008823513ba 0x1bc40638d9e80cb 0x7740f7805c80d7)) (q (w 0x5c00a802900d6 0x56378881900ca 0x7b200bc30f0085 0x22c145822d069e) (w 0xb400a40438de2 0x564148831514de 0x5637880170086 0xf9411e88730581))) (q (q (w 0xfb2032c33f067a 0x24940158c6b011e 0x9d432b89391316 0xaec01f822104ee) (w 0x1e940f782f903e2 0x89c083406d94ea 0x23c043407589da 0xd440938075037a)) (q (w 0xec05680131abe 0x86c17c802b0bce 0x20444874087807e 0x1b6c3fe87090302) (w 0x16342be801b1b2e 0xd0c041805d011e 0x18c29583a506a2 0x6dc4eb810680bb)))) (q (q (q (w 0x1b2031c3e90056 0xe94635806300ba 0x2c8407483310666 0x60c69983870416) (w 0x2fd410c82210bd6 0xae415d81db0042 0xac17880e7055e 0x1a2c6ac82ed14ea)) (q (w 0x35404e405d89ae 0x22c1a7824900ee 0x174031c7a5181a 0xbb453a802b055e) (w 0xac157806280bb 0x2e72031c2ed14ea 0x1dc4cc809d00be 0x1d41f4405f9a7e))) (q (q (w 0x29d4157805f015a 0x174031802105da 0xae15d82b90056 0xcc413b8657010d) (w 0xac148842f1a66 0xae415d805d00c6 0xae17882ed055e 0xfac1da405d8026)) (q (w 0xaec01f85f10752 0xa3c3d2405f855e 0x18e15781f10392 0x4a036c2b90405) (w 0xabc0368075806e 0x17415c83bf05e2 0xcc4135804c8107 0x4c04582a2809b))))))) (q (q (q (q (q (q (w 0x1b4379804d04ea 0xefc17882ed055e 0x136041805d0572 0x1d2010c021073d) (w 0x13401682f1055e 0x1bb2036c2ed14ea 0x26e422581bd02c2 0xd6c07883031a66)) (q (w 0x20e000801280eb 0x21ea043c0770719 0x21c0b18839001e 0x2dda007c183025e) (w 0x24469988cd00ee 0x230c52f80fb010f 0x1b408182bb0386 0x13407e8a750106))) (q (q (w 0x10413a406d85da 0x21c46140419972 0x3ec53a80410386 0xabc15c82bb0026) (w 0xbb4016800b05e2 0x20e026810301fa 0xf74376822100d1 0x1bcc5ce80650c0a)) (q (w 0x36c29b804880cb 0x11bc09b806508e2 0x9407388c10296 0x2fdc00d806d0066) (w 0x40c45f82bb119e 0xb3c60d81b1109a 0x20c53a80410386 0xbc4026800b005a)))) (q (q (q (w 0x9615c82af05da 0x7c02f805508d1 0x1dc40488cd0576 0x18fa024c1c314ea) (w 0x149421682550c06 0x1bcc02485470dda 0x3ec03682cf004a 0x70c5fb848701fa)) (q (w 0xb40418a750082 0xabc17682f10016 0xae402681030576 0x21342688134804b) (w 0xccc1a886cb1b46 0x34cc1c3847101b6 0x233c45f8487004a 0xaec0e1801b17ee))) (q (q (w 0x104036810301ce 0x2c016808314ea 0xabc17682f1009a 0x4a005c0130572) (w 0x8d4031402581e2 0x139c27c81068093 0xe40108012809b 0x12415d82af004a)) (q (w 0xbc400582ed14ea 0x29d402080128043 0xae415782ed0022 0x9602e82f10016) (w 0xe606d8bf70121 0x29d469980771701 0x22f401088cd05da 0x13b4365404994be))))) (q (q (q (q (w 0x8417680910072 0x14083804914be 0x9601282b90016 0xac4f680410f3d) (w 0x4417882af0572 0xbb453a80210016 0x16a012c013004a 0x70c01240398aba)) (q (w 0x159c06282c2804b 0x94010800507d2 0x4453a802b0082 0xaec15c82f10016) (w 0x165a024c2af05da 0x15663f8a410826 0x154083802f1149 0x1241c3822100be))) (q (q (w 0x1415d803f00a2 0xac02080250042 0xbc4005801114ea 0x12615c82af05da) (w 0x6843668b930de5 0x6f43768127005e 0xf74165844b0292 0xe246998a75034a)) (q (w 0xe40de402f86a6 0x8846ac839b009a 0x44002802f03b6 0xd4c1c48d3314ea) (w 0x244c2a383c0805f 0x3144f6857d020e 0x34cc03b802f0ace 0xaec01580410092)))) (q (q (q (w 0x1417882af0572 0x94010800b0022 0x4c005c2ed14ea 0xc742f3803e8023) (w 0xbe401e82628043 0xaec3d2831d0042 0x230a010c011055e 0x10c166402599fa)) (q (w 0x22fc29780ee8057 0x27cc5468aeb1182 0x1a2c2b5856d140a 0x1af40ce88bd0fbe) (w 0x13842c485cb08ae 0x20b446688cb1192 0x230c44688cf1172 0x2e6c0e1822511a2))) (q (q (w 0xbac18c8ccb0b2e 0xaac37882e305fa 0xaec1ef804303b6 0x1dc03a8ccc805f) (w 0xaec0178c0d04aa 0xd3c0f181db055e 0xae0158043044a 0x234446681231191)) (q (w 0xcc6c7824d0386 0x1abc1d28c6b0206 0x269a017c2250d16 0x228c46088bf14fa) (w 0x14bc0e188c3119e 0x18645d3802f15d6 0x6f41dd813d05c2 0x88403b80e70016)))))) (q (q (q (q (q (w 0xe1c222827f042a 0xe84112800f0712 0x28843d28057062a 0xac15782bb06a6) (w 0xa4403880088017 0x70c048804b052e 0xe1c005802b055e 0xe8414c8392801f)) (q (w 0xac1578387001e 0x234410685d2801f 0x230c4168025109a 0xaec11281c311a6) (w 0x961a883430016 0x9414c81f1004d 0x162012c3310de2 0x328c4b4808d0c36))) (q (q (w 0x67c090840706de 0xaac37887a51166 0x9c14881b2804f 0xabc15d86f10012) (w 0xd0c198802507d2 0x26005802b001e 0x16244b5823706fd 0x1aec3ef8a8d0cea)) (q (w 0x70c27089691b56 0x1ec2d185a50b82 0x4840958de9020a 0xc5c18a87a5033e) (w 0x1bc400482fd05d6 0xac15782bb0556 0x321401040098016 0x2c00486b50632)))) (q (q (q (w 0x7bc1b540098056 0x28d4166800b802e 0x244da86b5190a 0xad4101400f8632) (w 0x3c1a980179472 0x28d417b84490016 0x1ad418c89b5190a 0x5c17b400f8012)) (q (w 0xb3200bc0090892 0x28d4005801706a6 0x25b2005c00905ea 0x99c027808d00f2) (w 0x1bc4064804703d6 0x2de40cf897303d2 0x77c0f285a70b42 0x127200bc96912e2))) (q (q (w 0xd041928299052e 0xd0c00b81cb046a 0x112417b82f50de2 0x77c51a81e5122a) (w 0x30c2d385a5027e 0xe1a00bc1c3118e 0x70c4638017022a 0x3c004800b12b6)) (q (w 0x1bc414c8dac8017 0x66c00e885a802f 0x5c4b68465002a 0x70c08289731b56) (w 0x256c41d8b79027e 0x169c0f185a512e2 0xc5c17e800f0b42 0x560058315061e))))) (q (q (q (q (w 0x1ac05b837d0675 0x5e18a830f0086 0x1bb200ec1c31b55 0x234427086e90ba2) (w 0x70c461882d07ce 0xcec12780670306 0x5400b801d069e 0x2c17e8317061e)) (q (w 0xdaa004c009001e 0x2e35a8319190a 0x3e10b8a9f016d 0x5660d835300a1) (w 0x7bc045830d01d9 0x6c0098375117a 0x765398012802f 0x86c03784ed02c9))) (q (q (w 0x226c0e980030646 0x2041ba809114ca 0xe018801b0026 0x195c6ea80090de5) (w 0xcec1a78003004b 0x4c4d480c9003a 0xd0417882ef002e 0x2bd411f401785e2)) (q (w 0xdd445e80910006 0xcd41a982f10102 0x4c1a68017069e 0x1e41b140038036) (w 0x22cc0ae84c7011a 0x7bc39880850796 0xd34001803b03fa 0xd0c1a98335069e)))) (q (q (q (w 0xbc40f480130102 0xeba001c01705de 0xe1c13388bb056a 0xbc417780170006) (w 0xe00d801306ea 0x1bc00bc1d30011 0x9e00989b5003b 0xae00980110039)) (q (w 0xe0158003004d 0x18401b82b70069 0x26c01883010512 0x4340d58005073a) (w 0xad42b5856d0212 0x1fc32b86f306a6 0x8c47288d911b6 0xdd41b98003116a))) (q (q (w 0xe00d80130102 0xdcc1ba8a431169 0x2384698827a800b 0x85c16c8c5a804f) (w 0x268c0138267070e 0x204657823701c2 0x4c011802906a6 0x9e47088d90cae)) (q (w 0x320465d809511dd 0x1eec476852f02c2 0xadc0e281330706 0x2e7462c84f71972) (w 0x237c46e80271352 0x74c2b5856d11c2 0xd4c32b8183000a 0x239446c88db00fe)))))))) (q (q (w 0xdd41b988b50046 0x112002c01b0026 0xbe417b808b03de 0x1bc02180ec8047) (w 0x8c1878319062a 0x140018025125a 0x7400240258026 0x5c009401d8026)) (q (w 0xb400c4017800a 0x665b1845508ee 0x2294181821504aa 0xbe41f38d33088a) (w 0x278632 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15101321409),(1,1237070),(2,1491022),(4,123160269168823),(5,9187347844052834156712),(7,8412548558112096051354),(8,136901480046743),(9,192),(10,136902151168160),(11,1826894),(12,23112626441324996850709573862260059618031315509403),(13,30),(14,2031694),(15,76171514204247570341306537),(16,9298280534813437223084),(17,8412584593506990153878),(18,1433678),(19,5050874655549886595879800403050542),(41,8486331036855090684078),(47,623997044287575753677516202152),(55,136354341593271),(57,100616723685523),(62,8412526040113757872262),(64,1974465),(69,106115221545133),(98,9187491977930661314694),(103,133605830647955),(107,8412544060559849742471),(114,8966153548904489427118),(144,124806650757288),(185,8966153548354129412230),(225,47),(255,1076485117055426698),(346,12617703571),(363,1053948427959181486),(390,869295345544585383),(462,119857237680263),(484,5111783787408652625986082192081064),(485,623997044361407791257462669479),(494,1026919682966642856),(500,1135039062526664878),(541,69520355917831526730317998),(546,9334921797192467710102),(549,8855504605810728960144),(553,15772475614),(758,1491023),(949,16040878255),(1081,1121502422369697965),(1106,15503966415),(1240,123706736386193),(1307,133606032556210),(1331,9187577558973266985127),(1338,16711983288),(1380,131956429406352),(1438,133602945089690),(1440,106114483306650),(1451,133605831098551),(1457,1035925232752582790),(1486,139101174317210),(1508,1121502422705299632),(1529,1121523865061089449),(1539,133603280740506),(1542,106115221553325),(1549,1121502422705299616),(1602,15369437304),(1658,1008901983706931246),(1689,139101174431920),(1705,16308920494),(1721,1139516820946280621),(1741,1139516820879220912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1346228 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x22945a080190791 0xf7418c8c0d03b6 0xc640ed8c0d0896 0x6422280208033) (w 0xabc00b80271362 0x5417c82f71aa6 0x22f4463801d0632 0xc0408375004a)) (q (w 0xe00d8013000a 0x160d883671835 0x5e1b2829d1791 0x2416b845300a5) (w 0x666cd82af061e 0x10ec072801f00bd 0x1f200dc3191792 0xbd40f781fb061a))) (q (q (w 0x29d404580230022 0x4417c401d8632 0x1cc12582b48023 0x3c0908a36803f) (w 0x85c15d8b3d0496 0x7fc5ab400f85aa 0x3403980cd003e 0xbec0078c06801b)) (q (w 0x5ca007c2bb05ee 0x3c067876b0b76 0xaec003800d05f6 0x3600882f4800f) (w 0xa007c0810025 0x116c00140118bda 0x8e2a3839c803f 0x1ba012c00900dd)))) (q (q (q (w 0x2c000c0250002 0x9600a80008017 0x940dc81c31011 0x418c800d03fa) (w 0x2f241a6800a804f 0x2332014c00110e6 0x7f401381c3003e 0x7e0008319001a)) (q (w 0x7c000801d0035 0x31400386f28037 0x86c5f982f70af2 0xa406b80210796) (w 0x6c1c0834f069a 0x3214012800d003e 0x1e00083190d6a 0x6e00083191a66))) (q (q (w 0x2e745b180230dd9 0x2c1ee8d7304aa 0xd4c53382150d52 0x1ad4642801b001a) (w 0x400380050632 0x1bcc2db86cc800b 0x112c37685770af6 0xd4c10a81fd0372)) (q (w 0x418c800d002a 0x1c6998005000e 0x34ca002c0010632 0x33d2003c0010632) (w 0x2c00b80030386 0x24379826d0032 0xc640068215000a 0x141f48001000e))))) (q (w 0x10e40028ac8800f 0xa5c01440038006 0xc64006800703de 0x4400780030002) (w 0x26 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h79 h93 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1346228 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,Z963,Z1874,Z2727⟩,⟨⟨(R Z298 u66 66),(R Z3975 u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1189,Z2106,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,Z1402,Z2269,Z3327⟩,⟨⟨(R Z746 u47 47),Z4159,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1646,(R (R Z2485 u104 104) u128 128),Z3721⟩⟩,⟨⟨⟨Z113,Z3915,Z113,Z113⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z2762⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,Z1225,(R u98 Z2154 98),Z2997⟩,⟨⟨Z591,Z4098,Z591,Z591⟩,Z1432,Z2317,Z3446⟩,⟨Z793,(R u98 Z1730 98),(R u98 (R u82 Z2577 82) 98),Z3763⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,(R u18 Z1081 18),Z1995,Z2804⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1285,Z2207,Z3112⟩,⟨⟨(R u93 Z650 93),Z4119,(R u93 Z650 93),(R u93 Z650 93)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2354,Z3524⟩,⟨(R Z827 u79 79),Z1777,(R Z2642 u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3958,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u31 Z1134 31),(R u40 Z2028 40),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z507 u66 66),Z4041,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1337,Z2242,Z3221⟩,⟨⟨Z701,Z4137,Z701,Z701⟩,Z1539,Z2380,Z3632⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),Z2681,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1886,Z2733⟩,⟨⟨Z309,(R Z3979 u79 79),Z309,Z309⟩,Z1202,Z2115,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z561 u79 79),Z4076,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1412,Z2275,Z3339⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,(R (R Z1655 u95 95) u128 128),Z2499,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3919 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u40 (R u34 Z1918 34) 40),Z2782⟩,⟨⟨Z374,Z4009,Z374,Z374⟩,Z1234,(R u98 Z2161 98),Z3004⟩,⟨⟨Z604,Z4104,Z604,Z604⟩,Z1439,(R Z2326 u125 125),Z3462⟩,⟨Z814,(R u98 Z1736 98),Z2594,Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3940 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),(R Z2007 u104 104),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1308 18),(R Z2219 u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u93 Z664 93),Z4123,(R u93 Z664 93),(R u93 Z664 93)⟩,Z1520,Z2359,Z3559⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2647,Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3962 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2065,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z513,Z4045,Z513,Z513⟩,(R u31 Z1352 31),Z2253,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,Z1552,(R u127 Z2420 127),Z3641⟩,⟨Z917,(R u98 Z1829 98),Z2692,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3906,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z985 18),Z1893,(R Z2748 u125 125)⟩,⟨⟨Z330,Z3983,Z330,Z330⟩,Z1213,(R u34 Z2126 34),Z2969⟩,⟨⟨Z569,Z4084,Z569,Z569⟩,Z1423,(R (R Z2297 u47 47) u61 61),Z3380⟩,⟨⟨Z784,Z4167,Z784,Z784⟩,(R u34 (R u1 Z1666 1) 34),Z2525,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1058 93),(R u98 Z1948 98),Z2789⟩,⟨⟨(R Z401 u104 104),Z4014,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1264,(R (R Z2191 u47 47) u59 59),Z3016⟩,⟨⟨Z617,Z4109,Z617,Z617⟩,(R u93 Z1478 93),Z2332,Z3489⟩,⟨Z819,(R u98 (R Z1745 u66 66) 98),(R (R Z2619 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),(R u40 Z2014 40),(R u127 Z2847 127)⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),Z2223,Z3177⟩,⟨⟨Z676,Z4128,Z676,Z676⟩,(R u93 Z1529 93),Z2367,Z3570⟩,⟨(R u82 (R u65 Z866 65) 82),Z1794,Z2655,Z3835⟩⟩,⟨⟨⟨Z262,(R Z3967 u79 79),Z262,Z262⟩,Z1168,Z2077,Z2920⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1381,Z2257,(R u127 Z3260 127)⟩,⟨⟨Z722,Z4150,Z722,Z722⟩,(R u63 (R u31 Z1571 31) 63),Z2435,Z3661⟩,⟨Z949,Z1852,Z2696,Z3873⟩⟩⟩,⟨⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u82 Z999 82),Z1901,Z2753⟩,⟨⟨Z342,Z3992,Z342,Z342⟩,Z1217,(R u98 Z2145 98),Z2989⟩,⟨⟨Z586,Z4094,Z586,Z586⟩,Z1427,Z2306,Z3424⟩,⟨Z789,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,Z1065,Z1958,Z2799⟩,⟨⟨(R Z405 u104 104),Z4020,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u93 Z1273 93),Z2198,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z625,Z4113,Z625,Z625⟩,(R (R u93 Z1494 93) u95 95),Z2342,Z3500⟩,⟨Z823,Z1763,Z2630,Z3805⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3952,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u40 Z2020 40),Z2855⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,(R u82 Z1329 82),Z2233,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z694,Z4132,Z694,Z694⟩,(R u93 Z1534 93),Z2371,Z3616⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1800 34) 40),Z2666,Z3841⟩⟩,⟨⟨⟨Z287,(R Z3971 u79 79),Z287,Z287⟩,(R Z1179 u95 95),Z2096,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,(R (R Z1392 u95 95) u123 123),Z2265,Z3319⟩,⟨⟨(R u31 Z732 31),Z4155,(R u31 Z732 31),(R u31 Z732 31)⟩,(R u31 Z1611 31),Z2468,Z3684⟩,⟨Z953,Z1862,(R (R Z2721 u55 55) u61 61),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3896,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,Z1875,Z2729⟩,⟨⟨Z300,(R Z3976 u79 79),Z300,Z300⟩,Z1192,Z2109,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,Z1404,Z2270,Z3328⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1649,(R (R Z2486 u104 104) u128 128),Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),Z2767⟩,⟨⟨(R u40 Z357 40),Z4004,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1226,(R u98 Z2157 98),Z2998⟩,⟨⟨Z592,Z4100,Z592,Z592⟩,Z1433,Z2320,Z3456⟩,⟨Z794,(R u98 Z1731 98),(R u98 (R u82 Z2583 82) 98),Z3764⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1082 18),Z2002,Z2805⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2209,Z3113⟩,⟨⟨(R u93 Z652 93),Z4120,(R u93 Z652 93),(R u93 Z652 93)⟩,Z1500,Z2356,Z3525⟩,⟨(R u18 (R u1 Z833 1) 18),Z1779,(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3959,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u31 Z1137 31),(R u40 Z2030 40),Z2898⟩,⟨⟨(R Z509 u66 66),Z4042,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2243,Z3222⟩,⟨⟨Z704,Z4138,Z704,Z704⟩,Z1540,(R u127 Z2411 127),Z3633⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),Z2682,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),Z1887,Z2736⟩,⟨⟨Z323,(R Z3980 u79 79),Z323,Z323⟩,Z1210,(R u34 Z2119 34),Z2965⟩,⟨⟨(R Z563 u79 79),Z4077,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1413,Z2276,Z3341⟩,⟨⟨Z781,Z4164,Z781,Z781⟩,(R (R Z1656 u95 95) u128 128),Z2511,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3921,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1044 u29 29),(R u98 Z1936 98),Z2783⟩,⟨⟨Z381,Z4010,Z381,Z381⟩,Z1235,(R u98 Z2163 98),Z3010⟩,⟨⟨Z614,Z4105,Z614,Z614⟩,Z1441,(R Z2327 u125 125),Z3463⟩,⟨Z815,(R u98 Z1739 98),Z2597,Z3786⟩⟩,⟨⟨⟨Z194,Z3942,Z194,Z194⟩,(R u82 Z1107 82),(R Z2008 u104 104),(R u127 Z2841 127)⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1311,(R Z2220 u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z666 u79 79),Z4124,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1521 u29 29),Z2361,Z3560⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2652,Z3830⟩⟩,⟨⟨⟨Z244,(R Z3963 u79 79),Z244,Z244⟩,Z1159,Z2067,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z519,Z4046,Z519,Z519⟩,Z1369,Z2254,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,(R u63 (R u31 Z1560 31) 63),(R u127 Z2422 127),Z3642⟩,⟨Z925,(R u98 Z1839 98),Z2693,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,Z1894,(R Z2750 u125 125)⟩,⟨⟨Z332,Z3984,Z332,Z332⟩,Z1214,(R u34 Z2128 34),Z2972⟩,⟨⟨Z571,Z4086,Z571,Z571⟩,Z1424,(R (R Z2299 u47 47) u61 61),Z3384⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2537,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R u98 Z1949 98),Z2793⟩,⟨⟨(R Z402 u104 104),Z4016,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1265,(R (R Z2193 u47 47) u59 59),Z3017⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,(R u93 Z1479 93),Z2333,Z3491⟩,⟨Z820,Z1746,(R (R Z2620 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3948,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),(R u40 Z2017 40),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2229,Z3196⟩,⟨⟨Z681,Z4129,Z681,Z681⟩,(R u93 Z1530 93),Z2368,Z3601⟩,⟨(R u18 (R Z900 u2 2) 18),Z1795,Z2656,Z3837⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3968 u79 79),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1174,Z2080,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,(R Z1388 u95 95),Z2259,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,(R u63 (R u31 Z1572 31) 63),(R (R Z2458 u47 47) u64 64),Z3670⟩,⟨Z950,Z1854,Z2697,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3912,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z1903,Z2755⟩,⟨⟨Z345,Z3994,Z345,Z345⟩,Z1218,(R u98 Z2148 98),Z2992⟩,⟨⟨Z587,Z4095,Z587,Z587⟩,Z1428,Z2309,Z3437⟩,⟨Z790,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2557 18) 34),Z3760⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,(R u93 Z1069 93),(R u40 Z1959 40),Z2800⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,(R u93 Z1274 93),Z2200,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2345,Z3505⟩,⟨(R Z824 u79 79),Z1764,Z2633,Z3806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3954,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,(R u40 Z2021 40),Z2859⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,(R u82 Z1331 82),Z2236,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z695,Z4134,Z695,Z695⟩,(R u93 Z1535 93),Z2374,Z3617⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2678,Z3848⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z3972 u79 79),(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1180 u95 95),Z2100,Z2946⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,(R (R Z1393 u95 95) u123 123),Z2266,Z3321⟩,⟨⟨(R u31 Z736 31),Z4156,(R u31 Z736 31),(R u31 Z736 31)⟩,(R Z1632 u64 64),Z2474,Z3716⟩,⟨Z960,Z1866,(R (R Z2722 u55 55) u61 61),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3897 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,Z1880,Z2730⟩,⟨⟨Z302,(R Z3977 u79 79),Z302,Z302⟩,Z1198,Z2112,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z559 u79 79),Z4074,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1407,Z2271,Z3333⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,(R Z1653 u95 95),(R (R Z2487 u104 104) u128 128),Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1012 82),(R u34 Z1912 34),Z2768⟩,⟨⟨(R u40 Z366 40),Z4006,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1228,(R u98 Z2158 98),Z3001⟩,⟨⟨Z595,Z4102,Z595,Z595⟩,Z1437,(R Z2323 u125 125),Z3458⟩,⟨Z795,(R u98 Z1732 98),(R u98 (R u82 Z2586 82) 98),Z3765⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3938,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1087 18),(R Z2005 u104 104),(R u127 Z2834 127)⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2214,Z3117⟩,⟨⟨(R u93 Z654 93),Z4121,(R u93 Z654 93),(R u93 Z654 93)⟩,Z1516,Z2357,Z3534⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R Z2645 u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3960,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u31 Z1140 31),(R u40 Z2031 40),(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4043,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u31 Z1342 31),Z2250,Z3223⟩,⟨⟨Z706,Z4139,Z706,Z706⟩,Z1541,(R u127 Z2414 127),Z3635⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2690,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1888,Z2739⟩,⟨⟨Z326,Z3981,Z326,Z326⟩,Z1211,(R u34 Z2122 34),Z2966⟩,⟨⟨(R Z564 u79 79),Z4078,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1414,Z2281,Z3342⟩,⟨⟨Z782,Z4165,Z782,Z782⟩,(R (R Z1657 u95 95) u128 128),Z2512,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1051 93),(R u98 Z1937 98),Z2787⟩,⟨⟨Z382,Z4011,Z382,Z382⟩,(R Z1256 u29 29),Z2170,Z3013⟩,⟨⟨Z615,Z4107,Z615,Z615⟩,Z1444,(R Z2328 u125 125),Z3467⟩,⟨Z817,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3943,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1108 82),(R Z2009 u104 104),(R u127 Z2843 127)⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R Z2221 u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,(R u93 Z1527 93),Z2363,Z3561⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2653,Z3832⟩⟩,⟨⟨⟨Z249,(R Z3964 u79 79),Z249,Z249⟩,Z1162,Z2074,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z520,Z4047,Z520,Z520⟩,Z1370,Z2255,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z720,Z4146,Z720,Z720⟩,(R u63 (R u31 Z1562 31) 63),(R u127 Z2425 127),Z3644⟩,⟨Z938,(R u98 Z1841 98),Z2694,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z997 82),Z1898,(R Z2751 u125 125)⟩,⟨⟨Z333,Z3987,Z333,Z333⟩,Z1215,(R u34 Z2134 34),Z2977⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,Z1425,(R (R Z2300 u47 47) u61 61),Z3385⟩,⟨Z787,(R u98 (R u65 Z1689 65) 98),Z2538,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1063 93),(R u98 Z1950 98),Z2794⟩,⟨⟨(R Z403 u104 104),Z4017,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u93 Z1267 93),(R (R Z2195 u47 47) u59 59),Z3071⟩,⟨⟨Z620,Z4111,Z620,Z620⟩,(R u93 Z1481 93),Z2337,Z3495⟩,⟨Z821,Z1751,Z2624,Z3801⟩⟩,⟨⟨⟨Z218,Z3949,Z218,Z218⟩,(R u82 Z1115 82),(R u40 Z2018 40),(R u127 Z2850 127)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,(R u82 Z1325 82),Z2230,Z3197⟩,⟨⟨Z687,Z4130,Z687,Z687⟩,(R u93 Z1532 93),Z2369,Z3613⟩,⟨(R u82 Z901 82),Z1796,Z2664,Z3839⟩⟩,⟨⟨⟨(R Z273 u2 2),(R Z3969 u79 79),(R Z273 u2 2),(R Z273 u2 2)⟩,(R Z1176 u95 95),Z2083,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z530,Z4066,Z530,Z530⟩,(R (R Z1389 u95 95) u123 123),Z2261,Z3317⟩,⟨⟨(R u31 Z727 31),Z4153,(R u31 Z727 31),(R u31 Z727 31)⟩,(R u63 (R u31 Z1573 31) 63),Z2462,Z3682⟩,⟨Z951,Z1855,Z2699,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z1905,Z2757⟩,⟨⟨(R Z347 u79 79),Z3996,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1222,(R u98 Z2151 98),Z2994⟩,⟨⟨Z588,Z4096,Z588,Z588⟩,Z1429,Z2311,Z3439⟩,⟨Z791,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3761⟩⟩,⟨⟨⟨Z173,Z3934,Z173,Z173⟩,Z1072,Z1971,Z2801⟩,⟨⟨(R u1 Z414 1),Z4022,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1277,Z2203,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z639 u29 29),Z4117,(R Z639 u29 29),(R Z639 u29 29)⟩,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2348,Z3510⟩,⟨(R Z825 u79 79),Z1768,Z2636,Z3808⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R u40 Z2025 40),Z2872⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R u82 Z1332 82),Z2239,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,(R u93 Z1536 93),Z2375,Z3619⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),Z2679,Z3854⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3973 u79 79),(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1181 u95 95),Z2102,Z2948⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,Z1394,Z2267,Z3323⟩,⟨⟨(R u31 Z738 31),Z4157,(R u31 Z738 31),(R u31 Z738 31)⟩,Z1643,(R (R Z2482 u104 104) u128 128),Z3718⟩,⟨Z961,Z1867,(R (R Z2724 u55 55) u61 61),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,Z1881,Z2732⟩,⟨⟨Z305,(R Z3978 u79 79),Z305,Z305⟩,Z1201,Z2114,(R Z2963 u125 125)⟩,⟨⟨(R Z560 u79 79),Z4075,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1410,Z2273,Z3335⟩,⟨⟨Z779,Z4162,Z779,Z779⟩,(R (R Z1654 u95 95) u128 128),Z2488,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,(R u40 (R u34 Z1916 34) 40),Z2781⟩,⟨⟨(R u40 Z372 40),Z4008,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1231,(R u98 Z2160 98),Z3003⟩,⟨⟨Z598,Z4103,Z598,Z598⟩,Z1438,(R Z2325 u125 125),Z3460⟩,⟨Z796,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3774⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1100,(R Z2006 u104 104),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R Z2217 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u93 Z663 93),Z4122,(R u93 Z663 93),(R u93 Z663 93)⟩,Z1519,Z2358,Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,(R Z2646 u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3961 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2064,(R Z2907 u128 128)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R u31 Z1347 31),Z2252,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z716,Z4140,Z716,Z716⟩,Z1542,(R u127 Z2416 127),Z3639⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2691,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3905,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1892,(R Z2747 u125 125)⟩,⟨⟨Z329,Z3982,Z329,Z329⟩,Z1212,(R u34 Z2125 34),Z2968⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1421,Z2294,Z3368⟩,⟨⟨Z783,Z4166,Z783,Z783⟩,(R u34 (R u1 Z1663 1) 34),Z2513,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1057 93),(R u98 Z1938 98),Z2788⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R u93 Z1262 93),Z2172,Z3015⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,Z1446,Z2329,Z3488⟩,⟨Z818,(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3944,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1109 82),Z2010,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R Z2222 u123 123),(R Z3123 u128 128)⟩,⟨⟨Z674,Z4127,Z674,Z674⟩,(R u93 Z1528 93),Z2365,Z3564⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2654,Z3833⟩⟩,⟨⟨⟨Z261,(R Z3966 u79 79),Z261,Z261⟩,Z1167,Z2076,Z2912⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,Z1375,Z2256,(R Z3228 u125 125)⟩,⟨⟨Z721,Z4148,Z721,Z721⟩,(R u63 (R u31 Z1563 31) 63),(R Z2430 u79 79),Z3651⟩,⟨Z948,(R Z1850 u104 104),Z2695,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3909,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z998 82),Z1900,(R Z2752 u125 125)⟩,⟨⟨Z336,Z3988,Z336,Z336⟩,Z1216,(R u34 Z2137 34),Z2978⟩,⟨⟨Z581,Z4092,Z581,Z581⟩,Z1426,(R (R Z2302 u47 47) u61 61),Z3397⟩,⟨Z788,(R u98 (R u65 Z1692 65) 98),Z2539,Z3758⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,(R u93 Z1064 93),(R Z1955 u104 104),Z2795⟩,⟨⟨(R Z404 u104 104),Z4019,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u93 Z1268 93),(R (R Z2196 u47 47) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,(R u93 Z1490 93),Z2339,Z3496⟩,⟨Z822,Z1754,Z2627,Z3803⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3951,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),(R u40 Z2019 40),(R u127 Z2852 127)⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,(R u82 Z1328 82),Z2231,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z690,Z4131,Z690,Z690⟩,(R u93 Z1533 93),Z2370,Z3614⟩,⟨(R u82 Z902 82),Z1798,Z2665,Z3840⟩⟩,⟨⟨⟨Z275,(R Z3970 u79 79),Z275,Z275⟩,(R Z1177 u95 95),Z2093,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z533,Z4067,Z533,Z533⟩,(R (R Z1390 u95 95) u123 123),Z2262,Z3318⟩,⟨⟨(R u31 Z730 31),Z4154,(R u31 Z730 31),(R u31 Z730 31)⟩,Z1606,Z2465,Z3683⟩,⟨Z952,Z1860,Z2700,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R u40 (R u34 Z1906 34) 40),Z2761⟩,⟨⟨(R Z348 u79 79),Z3998,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1223,(R u98 Z2152 98),Z2995⟩,⟨⟨Z590,Z4097,Z590,Z590⟩,Z1430,Z2315,Z3445⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3762⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,Z1076,(R (R Z1984 u47 47) u55 55),Z2802⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u93 Z1280 93),Z2205,Z3111⟩,⟨⟨(R Z644 u29 29),Z4118,(R Z644 u29 29),(R Z644 u29 29)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2349,Z3517⟩,⟨(R Z826 u79 79),Z1769,(R Z2641 u123 123),Z3809⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u31 Z1131 31),(R u40 Z2027 40),(R u40 Z2878 40)⟩,⟨⟨Z489,Z4040,Z489,Z489⟩,(R u82 Z1334 82),Z2241,Z3220⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,Z1538,Z2377,Z3620⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1810 34) 40),Z2680,Z3858⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3974 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,Z2103,Z2958⟩,⟨⟨Z548,Z4071,Z548,Z548⟩,Z1397,Z2268,Z3325⟩,⟨⟨(R u31 Z741 31),Z4158,(R u31 Z741 31),(R u31 Z741 31)⟩,Z1644,(R Z2484 u128 128),Z3719⟩,⟨Z962,Z1872,(R (R Z2726 u55 55) u61 61),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
