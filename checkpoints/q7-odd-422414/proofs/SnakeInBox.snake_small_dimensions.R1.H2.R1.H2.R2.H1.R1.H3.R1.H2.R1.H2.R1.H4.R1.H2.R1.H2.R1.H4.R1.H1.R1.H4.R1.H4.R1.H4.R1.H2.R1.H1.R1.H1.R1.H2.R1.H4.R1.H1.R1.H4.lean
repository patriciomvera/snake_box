import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2075881 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133057014022256) (lf 90119) (lf 90119)) (lf 12550791339) (lf 14832836821) (lf 3506491)) (node (lf 112160656171146) (lf 133602945163411) (lf 1585320401323098144) (lf 3162479)) (node (lf 47830836387863) (lf 68723839311931) (lf 925745) (lf 10469228572)) (node (lf 1288047087694594070) (lf 860233) (lf 1139544861982818492) (lf 126456051843126))) (node (node (lf 1543626759) (lf 3288719375) (lf 53332287348809) (lf 3293509)) (node (lf 1187857) (lf 1396146674501828646) (lf 128108608643271) (lf 3408249)) (node (lf 84628054252200188107210772) (lf 139101174472861) (lf 134156727894194) (lf 286750)) (node (lf 53328528777241) (lf 6241755211) (lf 3244301) (lf 12885450816))) (node (node (lf 22541666230281) (lf 35737416622097) (lf 6241804315) (lf 3359063)) (node (lf 1812127763) (lf 35737953443865) (lf 132506789404873) (lf 9663963152)) (node (lf 32437673631771) (lf 106115489988768) (lf 16443662549) (lf 12214255651)) (node (lf 352291) (lf 1630351) (lf 3473695) (lf 15435874371))) (node (node (lf 5033385995) (lf 131954281685136) (lf 53332555767837) (lf 3440993)) (node (lf 1220629) (lf 33539064422427) (lf 68727060930605) (lf 10200793112)) (node (lf 85837127663781805736280076) (lf 1679555) (lf 136905574121656) (lf 13087653934)) (node (lf 126455515504774) (lf 116562394103954) (lf 3506479) (lf 16912449622)))) (node (node (node (node (lf 9518817198302440800262) (lf 138554706460786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 14832803989) (lf 3350935)) (node (lf 25840603766799) (lf 1466517) (lf 133056343859394) (lf 3309935)) (node (lf 47830836371475) (lf 68723839311917) (lf 132506990739632) (lf 102265050841116)) (node (lf 1318945) (lf 14564270279) (lf 3227907) (lf 138550679928886))) (node (node (lf 4764917767) (lf 11142049619144025096206) (lf 48934106505241) (lf 3293511)) (node (lf 97316511015053) (lf 100617327796375) (lf 127558852821190) (lf 3539321)) (node (lf 119307817394327) (lf 35738222010417) (lf 68727597867123) (lf 12885426206)) (node (lf 53328528744465) (lf 893005) (lf 3178773) (lf 12885729344))) (node (node (lf 9740205152083657170950) (lf 62126769446957) (lf 190221686292506) (lf 3539287)) (node (lf 5570256915) (lf 12953526455) (lf 136355080093896) (lf 105562780467216)) (node (lf 32437673615379) (lf 614467) (lf 16980549845) (lf 1597475)) (node (lf 1368103) (lf 7584096329) (lf 3195173) (lf 16241279043))) (node (node (lf 13624254603) (lf 63225610002451) (lf 68725718556701) (lf 3162467)) (node (lf 1243039678521843730) (lf 1414162721943142426) (lf 16980484301) (lf 102264782405656)) (node (lf 121506840682651) (lf 1745101) (lf 2072701) (lf 126455514972206)) (node (lf 7046766631) (lf 6241820755) (lf 3277107) (lf 16241279072)))) (node (node (node (lf 1204363) (lf 3288702989) (lf 1540279456911474758) (lf 3473729)) (node (lf 96216999387275) (lf 2007229) (lf 958565) (lf 3424627)) (node (lf 100615582834835) (lf 12953559227) (lf 64329148424243) (lf 10469687324)) (node (lf 53328528793629) (lf 15638012041) (lf 3350935) (lf 12482953274))) (node (node (lf 13355786375) (lf 96218744414351) (lf 66526963769417) (lf 3244363)) (node (lf 792713258540826760) (lf 100617260679318) (lf 127008761233574) (lf 3391869)) (node (lf 6789122479188201341064) (lf 1441187618913452064) (lf 13724918087124272316500) (lf 786462)) (node (lf 106113677893785) (lf 14832738507) (lf 3490073) (lf 136352327729216))) (node (node (lf 109960827576454) (lf 91882494582086001678942224) (lf 6510321749) (lf 3440987)) (node (lf 14161191059) (lf 136902151184567) (lf 15906463915) (lf 9664462864)) (node (lf 3959676955) (lf 1663171) (lf 1693419988130267224) (lf 16107044899)) (node (lf 56628540203047) (lf 1728595) (lf 3326245) (lf 16912449603))) (node (node (lf 11476885643) (lf 12550856883) (lf 139103053652125) (lf 3342691)) (node (lf 117108525703317) (lf 102816351084699) (lf 925743) (lf 10201251864)) (node (lf 121506840682645) (lf 15503794375) (lf 1711436585662906428) (lf 138550143057966)) (node (lf 7046897705) (lf 7852466261) (lf 3408183) (lf 16107044965)))) (node (node (node (lf 1105927) (lf 7315234829) (lf 1777753) (lf 3178821)) (node (lf 11745239183) (lf 31339772796967) (lf 7047274535) (lf 3309941)) (node (lf 100065759912070) (lf 16980091067) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 35736342749201) (lf 1679563) (lf 3547567) (lf 131953878499386))) (node (node (lf 11208417415) (lf 96218677297294) (lf 136903762026649) (lf 3244369)) (node (lf 1543675923) (lf 66524816023607) (lf 66528037642313) (lf 3383707)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 136905641320661) (lf 16241279006)) (node (lf 105563922071704) (lf 14832738445) (lf 3522845) (lf 786499))) (node (node (lf 2885787659) (lf 132504104607889) (lf 8389369941) (lf 3277149)) (node (lf 12013756563) (lf 16711622809) (lf 15839346858) (lf 133050571571216)) (node (lf 85772310036618) (lf 630851) (lf 136905641238745) (lf 100067235512366)) (node (lf 127005875364007) (lf 5839151123) (lf 3244331) (lf 15435874390))) (node (node (lf 9887797121270329483274) (lf 16308986035) (lf 138553297830044) (lf 3342697)) (node (lf 17044108140563) (lf 102816283967642) (lf 925805) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 1646665) (lf 139104597410012) (lf 13087719478)) (node (lf 32438747504683) (lf 14564368595) (lf 3359035) (lf 131956831289446))))) (node (node (node (node (node (lf 548871) (lf 136355548954736) (lf 548871) (lf 548871)) (lf 11745452171) (lf 16443449557) (lf 3522875)) (node (lf 1171471) (lf 133603213598867) (lf 1859683) (lf 3211631)) (node (lf 47830433718279) (lf 68723570860077) (lf 7584161841) (lf 10469269532)) (node (lf 1288047087694594062) (lf 598025) (lf 3162371) (lf 131953610063926))) (node (node (lf 2617368583) (lf 3154468903) (lf 66526963769431) (lf 3342661)) (node (lf 1140973581) (lf 1396146674501828630) (lf 128108608643239) (lf 3424633)) (node (lf 84628054252200188107210760) (lf 16980091037) (lf 134156727763122) (lf 11677319198)) (node (lf 35736342732817) (lf 7315497035) (lf 3211535) (lf 13087801408))) (node (node (lf 40133852274697) (lf 62126769446959) (lf 6241738779) (lf 3408215)) (node (lf 3422740499) (lf 66524816023593) (lf 136904835915977) (lf 95667175669776)) (node (lf 2080612379) (lf 106115221553312) (lf 139104933028053) (lf 12482723875)) (node (lf 417827) (lf 13557612686) (lf 3490079) (lf 15436636262))) (node (node (lf 5033517067) (lf 1466419) (lf 68725987057741) (lf 3490145)) (node (lf 15944596496403) (lf 1414163272303001642) (lf 13429734148748914294828) (lf 10200834072)) (node (lf 85837127663781805736230924) (lf 1745091) (lf 136905573990584) (lf 11677646894)) (node (lf 126456052375686) (lf 133055068520594) (lf 3522863) (lf 827488)))) (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 16443416725) (lf 3375425)) (node (lf 25840603750411) (lf 2007219) (lf 827491) (lf 3482023)) (node (lf 30238650327047) (lf 68723839311901) (lf 16175169712) (lf 105563585773596)) (node (lf 18144022470681) (lf 15638012103) (lf 3260675) (lf 105565599039546))) (node (node (lf 4765048839) (lf 97318524510375) (lf 66526426882073) (lf 3342663)) (node (lf 97317584773263) (lf 101167352135846) (lf 127558852821158) (lf 3187075)) (node (lf 119307280507017) (lf 35738221944865) (lf 66528306159701) (lf 548894)) (node (lf 53330676293657) (lf 630797) (lf 3277077) (lf 126456722931776))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 190221686226970) (lf 3293529)) (node (lf 5570453523) (lf 12416639129) (lf 136355549880520) (lf 9664225296)) (node (lf 2080595987) (lf 680003) (lf 1135043461982863572) (lf 704547)) (node (lf 30239724216359) (lf 6510157841) (lf 3227941) (lf 16241942642))) (node (node (lf 10403045515) (lf 11289668611578869858322) (lf 68725718491165) (lf 3195235)) (node (lf 86321931657363) (lf 103916399648939) (lf 139104396091597) (lf 105563317338136)) (node (lf 121506572230805) (lf 116561924391106) (lf 68727329235005) (lf 131953073193006)) (node (lf 3825606697) (lf 7852433491) (lf 3309875) (lf 16643981408)))) (node (node (node (lf 1597579) (lf 7315267629) (lf 1540279456911474710) (lf 3506497)) (node (lf 9731956875) (lf 2007189) (lf 1892455) (lf 3506547)) (node (lf 100615582834823) (lf 106115557187741) (lf 1666395641519816786) (lf 10469769244)) (node (lf 18144022437905) (lf 1663051) (lf 3449251) (lf 12483035194))) (node (node (lf 10134610055) (lf 96768768688294) (lf 53332287234073) (lf 3260747)) (node (lf 792721505079378060) (lf 1515577) (lf 1908841) (lf 3416479)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 13724936101522781798484) (lf 827422)) (node (lf 106113677893777) (lf 15906480331) (lf 3522841) (lf 138551351017536))) (node (node (lf 109961364447366) (lf 106114751783057) (lf 6510321741) (lf 3490139)) (node (lf 10403111059) (lf 136901614297241) (lf 15235375275) (lf 9664503824)) (node (lf 3959644171) (lf 1728707) (lf 1693419988130267192) (lf 16241279011)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 3162407) (lf 16913031292))) (node (node (lf 13624369291) (lf 12282388627) (lf 138553297895628) (lf 3178857)) (node (lf 14295441557) (lf 103366643826858) (lf 843823) (lf 10201333784)) (node (lf 121508719763613) (lf 13490512007) (lf 1711436585126035516) (lf 102266795671606)) (node (lf 7046766601) (lf 5973385237) (lf 3424567) (lf 16241279077)))) (node (node (node (lf 1006706695) (lf 1433647) (lf 53332287348821) (lf 3195205)) (node (lf 11745222795) (lf 31339772796951) (lf 6913024071) (lf 3342709)) (node (lf 100065692762246) (lf 139100906021021) (lf 134706483716307) (lf 133051376877596)) (node (lf 53328528793617) (lf 1663115) (lf 3383707) (lf 133053390143546))) (node (node (lf 13355901063) (lf 1450033) (lf 136903761928345) (lf 3293521)) (node (lf 1812111379) (lf 31339772715033) (lf 66528037642281) (lf 83572547584016)) (node (lf 1269787) (lf 869298094524989600) (lf 16712114419) (lf 16643981342)) (node (lf 105563922071696) (lf 15906480269) (lf 3359007) (lf 1597536))) (node (node (lf 1812062219) (lf 105564995960976) (lf 8389369933) (lf 3318163)) (node (lf 14161240211) (lf 136902151184537) (lf 15168258218) (lf 136349106503696)) (node (lf 102264984453258) (lf 630857) (lf 136905641238713) (lf 102266258800686)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 3326251) (lf 16107044950))) (node (node (lf 86321394720907) (lf 16308920467) (lf 6510321753) (lf 3244397)) (node (lf 47830433718291) (lf 1548349) (lf 7584194609) (lf 133051108442136)) (node (lf 8117414155484147122316) (lf 598087) (lf 139104597409980) (lf 12214517814)) (node (lf 32438747488267) (lf 14832804051) (lf 3391803) (lf 133056342933606))))) (node (node (node (node (node (lf 155659) (lf 138554572243056) (lf 155659) (lf 155659)) (lf 12550758539) (lf 14564368533) (lf 3277117)) (node (lf 17043571204107) (lf 1515699) (lf 13060754226330580041762) (lf 3244399)) (node (lf 47832447000599) (lf 68723570860061) (lf 132507057856689) (lf 95667980976156)) (node (lf 1288047087694561294) (lf 7047159881) (lf 3187075) (lf 133053121708086))) (node (node (lf 4764852231) (lf 3154468879) (lf 53332287348761) (lf 3162439)) (node (lf 82208726765350394861289480) (lf 1396146674501730326) (lf 128108608413863) (lf 3449251)) (node (lf 84628054252200188107194376) (lf 1135012671898730652) (lf 133605831098546) (lf 12214255646)) (node (lf 53328528777233) (lf 5167996941) (lf 3244303) (lf 12885606464))) (node (node (lf 40134926016521) (lf 62125695688721) (lf 190221686292554) (lf 3424599)) (node (lf 5570224147) (lf 66524816023577) (lf 136905372803273) (lf 100065222246416)) (node (lf 1946378259) (lf 1597507) (lf 16980582645) (lf 12885426211)) (node (lf 811043) (lf 7584096333) (lf 3522847) (lf 16107044931))) (node (node (lf 10403029131) (lf 32439284424723) (lf 53332555702301) (lf 3514795)) (node (lf 46731190542357) (lf 1414163272303001626) (lf 16980517101) (lf 95667712540696)) (node (lf 88521223397525) (lf 1679561) (lf 136904768684216) (lf 11677728814)) (node (lf 3288670247) (lf 1744981) (lf 3244337) (lf 15435874400)))) (node (node (node (lf 1204359) (lf 7315234859) (lf 9003002018649834406036) (lf 3408193)) (node (lf 25840603750407) (lf 1548473) (lf 860261) (lf 3359091)) (node (lf 47830836371463) (lf 68723570745373) (lf 16175136944) (lf 10469531676)) (node (lf 18144022470673) (lf 15638143177) (lf 3293443) (lf 12482797626))) (node (node (lf 10134560903) (lf 97318524510351) (lf 66526963769429) (lf 3162443)) (node (lf 97316510998665) (lf 101167352135830) (lf 1044962122311188646) (lf 3219847)) (node (lf 119309428072601) (lf 35737953509409) (lf 68727329415253) (lf 1597470)) (node (lf 53330676293649) (lf 7315628109) (lf 3375385) (lf 131954281152576))) (node (node (lf 110511187370119) (lf 62126769446953) (lf 190221015138330) (lf 3359067)) (node (lf 10134659219) (lf 16711622839) (lf 15906660555) (lf 13087408144)) (node (lf 32437673615371) (lf 811075) (lf 2039929) (lf 786467)) (node (lf 56628540153895) (lf 7584096273) (lf 3260709) (lf 16643981379))) (node (node (lf 11476787339) (lf 11289920813158002606098) (lf 105181121531399715324264476) (lf 3228003)) (node (lf 10537312403) (lf 103916399648923) (lf 138554573168844) (lf 10201096216)) (node (lf 103914386186381) (lf 1630279) (lf 1711436585663037532) (lf 133052584837166)) (node (lf 3288670217) (lf 5704933397) (lf 3326259) (lf 16912449632)))) (node (node (node (lf 1597587) (lf 4094009357) (lf 1540279456911376406) (lf 3522881)) (node (lf 96216999387271) (lf 1098981675520901268) (lf 7047274595) (lf 3539315)) (node (lf 83573018345606) (lf 139101174472891) (lf 1666395641519816754) (lf 10469810204)) (node (lf 35736342749209) (lf 5167996939) (lf 3482023) (lf 12483076154))) (node (node (lf 11208351879) (lf 96768768688270) (lf 66526963769369) (lf 3342667)) (node (lf 792721505079378056) (lf 35737953558569) (lf 66527500755017) (lf 3506557)) (node (lf 7969822190145161576596) (lf 1441187618644951072) (lf 13724936103172250566740) (lf 15435874334)) (node (lf 106113677861009) (lf 13758980237) (lf 3391773) (lf 704579))) (node (node (lf 1138699) (lf 132504104607919) (lf 8389402717) (lf 3539291)) (node (lf 12013723795) (lf 12953526425) (lf 15839543498) (lf 126453501706256)) (node (lf 102814874558611) (lf 1859779) (lf 1693419988130136120) (lf 16643981347)) (node (lf 88859811120682653817520134) (lf 7718215763) (lf 3309863) (lf 786518))) (node (node (lf 13624500363) (lf 16308953267) (lf 121510263619740) (lf 3211625)) (node (lf 954848893111279762) (lf 103366643826842) (lf 201218144911406) (lf 10201374744)) (node (lf 6936696433977169445004) (lf 15503777927) (lf 139104664527069) (lf 105565330604086)) (node (lf 89464347826477860678582280) (lf 6241820693) (lf 3506487) (lf 16643981413)))) (node (node (node (lf 2617319431) (lf 3288719403) (lf 66526426882133) (lf 3227973)) (node (lf 11745222791) (lf 31339772698647) (lf 6913024039) (lf 3252619)) (node (lf 1253401) (lf 12953559197) (lf 134706483716275) (lf 136349911810076)) (node (lf 53330676293663) (lf 1679437) (lf 3178761) (lf 136351925076026))) (node (node (lf 13356032135) (lf 35737416622125) (lf 136354006204616) (lf 3162451)) (node (lf 3422724115) (lf 66524279136297) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 17044376608787) (lf 106115490054320) (lf 139104664576213) (lf 16912449566)) (node (lf 105563922038928) (lf 1663175) (lf 3408159) (lf 827459))) (node (node (lf 2885804043) (lf 131954281685166) (lf 8389369885) (lf 3375457)) (node (lf 14161436819) (lf 1531963) (lf 1941613) (lf 138548129792016)) (node (lf 1286173) (lf 11953940565911115726914) (lf 136904835801273) (lf 105564793733166)) (node (lf 127005875298439) (lf 133604958691475) (lf 3440943) (lf 16241279062))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 53332555800609) (lf 3309933)) (node (lf 17044108140551) (lf 35738222026797) (lf 925801) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 139104597278908) (lf 12214599734)) (node (lf 10994466657705893576714) (lf 16443416787) (lf 3440955) (lf 136354877866086))))) (node (node (node (node (node (lf 548875) (lf 136355683172466) (lf 548875) (lf 548875)) (lf 102266259726474) (lf 16443482325) (lf 3309885)) (node (lf 17043571204103) (lf 1548467) (lf 16309346531) (lf 3285391)) (node (lf 30238650327059) (lf 35738221912093) (lf 16175169768) (lf 100066027552796)) (node (lf 1288046537603203086) (lf 7047028745) (lf 3195139) (lf 136351656640566))) (node (node (lf 2617434119) (lf 3154436111) (lf 66526426882121) (lf 3211591)) (node (lf 79724190736521) (lf 1396146124410372118) (lf 127008828350631) (lf 3506553)) (node (lf 88520954929301) (lf 1581121) (lf 2007157) (lf 12482723870)) (node (lf 53330676293661) (lf 761933) (lf 3457297) (lf 12885688384))) (node (node (lf 9740205152083120300038) (lf 35737416605713) (lf 1558296054108602394) (lf 3490135)) (node (lf 3422773267) (lf 66524279021593) (lf 131957033582792) (lf 102264245534736)) (node (lf 3959660571) (lf 581699) (lf 16712114389) (lf 548899)) (node (lf 1315106069726691362) (lf 6510190609) (lf 3178789) (lf 16107724912))) (node (node (lf 11476770955) (lf 63225878470707) (lf 68725987057693) (lf 3539297)) (node (lf 1243039678253408274) (lf 1414163272302936090) (lf 16175177933) (lf 100065759117336)) (node (lf 103914654638235) (lf 1745097) (lf 1121530463204868280) (lf 11677769774)) (node (lf 3825541159) (lf 5973385299) (lf 3162419) (lf 16107044960)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 48934106587159) (lf 3440961)) (node (lf 9961448974183116652550) (lf 2007225) (lf 893029) (lf 3391859)) (node (lf 47832447049751) (lf 11658900734477227884572) (lf 1990771) (lf 13087506460)) (node (lf 35736342749213) (lf 14564270217) (lf 3326211) (lf 13087752250))) (node (node (lf 11208302727) (lf 97318524477583) (lf 53332287332377) (lf 3195211)) (node (lf 720655664502898824) (lf 101167352037526) (lf 127558852591782) (lf 3375485)) (node (lf 119309428007049) (lf 1441187618913452080) (lf 68727597867093) (lf 704542)) (node (lf 88521223381137) (lf 7315496973) (lf 3424537) (lf 133053792796736))) (node (node (lf 110511187435657) (lf 62126769446929) (lf 1810525) (lf 3391835)) (node (lf 10403094675) (lf 106115288719513) (lf 15906660523) (lf 9664380944)) (node (lf 2080595979) (lf 1630403) (lf 66528305946681) (lf 15435874339)) (node (lf 30239724199943) (lf 1513271052548505616) (lf 3309861) (lf 16644595832))) (node (node (lf 13624270987) (lf 11289920815357025861650) (lf 139103053717661) (lf 3309923)) (node (lf 10537345173) (lf 103916399583387) (lf 925799) (lf 13087473688)) (node (lf 121506572230797) (lf 12027736542807803314182) (lf 1711436585663037500) (lf 136351119769646)) (node (lf 7046832169) (lf 6241853525) (lf 3359031) (lf 15435874405)))) (node (node (node (lf 106662426919046) (lf 7315365933) (lf 1540278906820018198) (lf 3547567)) (node (lf 9731956871) (lf 1499191) (lf 7047274567) (lf 3277173)) (node (lf 100065759912082) (lf 12685107357) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 53328528793625) (lf 1486229663507824650) (lf 3514795) (lf 126456320278586))) (node (node (lf 13355835527) (lf 96768768655502) (lf 103972048106303450790821912) (lf 3211601)) (node (lf 1204243) (lf 35737953558553) (lf 66527500754985) (lf 3539325)) (node (lf 7969822186296669536392) (lf 106115557171377) (lf 139104933028083) (lf 16107044894)) (node (lf 88521156264080) (lf 15906611405) (lf 3490077) (lf 1597526))) (node (node (lf 1006739467) (lf 132503030849681) (lf 6510321693) (lf 3244381)) (node (lf 14161207443) (lf 16711688377) (lf 15839543466) (lf 131951059927056)) (node (lf 102814874558603) (lf 598083) (lf 1693419987324829752) (lf 16912449571)) (node (lf 100617059360903) (lf 7718232147) (lf 3457321) (lf 827478))) (node (node (lf 42333143965709) (lf 12550824083) (lf 138553297895580) (lf 3309929)) (node (lf 1237015) (lf 103366643761306) (lf 1974385) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 1035937878814244998) (lf 139104664527037) (lf 12214362166)) (node (lf 1400875) (lf 7852433429) (lf 3522871) (lf 16912449637)))) (node (node (node (lf 4764803079) (lf 3288719399) (lf 48934106603545) (lf 3260741)) (node (lf 783705509597364358) (lf 11437233557518980268054) (lf 6912794663) (lf 3375481)) (node (lf 48929945346069) (lf 16980123837) (lf 134156727894226) (lf 138548935098396)) (node (lf 35736342732825) (lf 630859) (lf 3260681) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 119311240331416) (lf 3342675)) (node (lf 5570207763) (lf 66524279136281) (lf 136905372803303) (lf 9663922192)) (node (lf 17044376608779) (lf 106115490054304) (lf 16980549875) (lf 11677319203)) (node (lf 319523) (lf 1663119) (lf 3440927) (lf 1597541))) (node (node (lf 5033287691) (lf 131953275027600) (lf 68725987057749) (lf 3408225)) (node (lf 7748434236364146507923) (lf 33539064487979) (lf 68727060930637) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 1646787) (lf 136905574121688) (lf 11677491246)) (node (lf 100067236438150) (lf 133055135768770) (lf 3457327) (lf 16643981398))) (node (node (lf 112159850864778) (lf 133603213631667) (lf 6510321697) (lf 3342701)) (node (lf 30238650343447) (lf 35738222026781) (lf 7584161841) (lf 138548666662936)) (node (lf 17044242358287) (lf 729161) (lf 139104060407996) (lf 12214640694)) (node (lf 102816082649227) (lf 14295916693) (lf 3473723) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x916122824f0eb9 0x91436182430d91 0x1fe42788768848b 0x13bc279876a901b) (w 0x1ae42dd480d901a 0x604408c60b101f 0x177635285dc9027 0x60440ac8110665)) (q (w 0x1f9c21a86f8902f 0x5440c048199006 0x1cec3ce819d1037 0x18562cc8614903b) (w 0x170c19a85970c25 0x208609d82f4903f 0x183c411c6a50d45 0xcd4413c553104b))) (q (q (w 0x20ae0a887929053 0x1982416c4870951 0x1a8e351882f8d4a 0x1a7a418c80f0cb9) (w 0x1ae432e48338d72 0x17e635c85f8906b 0x1fe63fc83cd0da9 0x1cdc41bc3cd0d7d)) (q (w 0x188432d85ce9073 0x17ba41dc35d038e 0xd5426a48339066 0xacc156483d86a2) (w 0x21062cb86a6907f 0x8e22e2c5990b89 0x9fc15648438402 0x44c0eb82ae908b)))) (q (q (q (w 0x21261218334908f 0x1702425c5010669 0x206a426c5df0d16 0x21460ce884f821e) (w 0x214e39182010e4d 0xab242ac1110559 0x5440c1485781ee 0x1b4242dc19d10b3)) (q (w 0x5a42ec19d0332 0x1aac2f342838506 0x71c13685c70bcf 0x218615c82a090bf) (w 0x218e1c584a50991 0x2082432c301065d 0x3fc0c2482185f6 0x17e43054867832e))) (q (q (w 0xcc4435c2e310d3 0x612436c19d0602 0x1394283486f8b7e 0x21ce29b852290e3) (w 0x61243ac4e509a9 0x197a43bc3331022 0xbd243cc6b10d66 0x1edc00b487b8636)) (q (w 0x21fe2cd86ae90fb 0x184c440c6650cc5 0x164e2c985f29107 0x21fc2dd4885854a) (w 0x1ac4359860c910f 0x193635c864c9113 0x165c300488b8cba 0x223e35985fa911b))))) (q (q (q (q (w 0x223432948918b7a 0x224e32686ae911b 0x5a44ac7d3002d 0x1eec00b48978f46) (w 0x226e3c780169133 0x17ba2cac5950bbd 0x21042aa45df8d72 0x227641285549083)) (q (w 0xa9444fc5df0c15 0x228e13182e49143 0xa94452c5970be9 0x1a9432248a78b86) (w 0x1054455c5bf1153 0x22be35c8640915b 0x164c2df48b18d3e 0x170c45282a69167))) (q (q (w 0x22de069811a916b 0x178a45cc779002d 0x210432345e38b32 0x1dec15c87de9083) (w 0x76415848bb8f4a 0x1dec2118786917b 0x22bc32e48bf8efa 0x230e35986b09183)) (q (w 0x1faa2cbc5970b85 0x170e3be87a70572 0xd72462c3110f21 0x13cc25e48c78c32) (w 0x16442e848c989e2 0x26c11c4591838e 0x1ac11c45d183fe 0x233632084149197)))) (q (q (q (w 0xbca467c5370ac5 0x234e17a88d180e2 0x136246ac8830665 0x95419e48d78402) (w 0x236e44785f091b3 0x135a46ec5370a41 0x1acc32748df890e 0x1124471c64311c3)) (q (w 0x239e243852491cb 0x23a63ff84bf1009 0x2012475c3d70891 0x1f62476c77104aa) (w 0x21ba477c7db097e 0x17ca437c5f30d4a 0xd3c1bb45dd8bba 0x23c614382aa8be7))) (q (q (w 0x1f1a479c8ad0309 0x23c247ac7c309de 0x76411c48f183b2 0x23e61eb87fa91ef) (w 0x23ee18082ff0e3d 0x23f63cb82ff0e2d 0x23fe38d82ff0f35 0x24061a783550961)) (q (w 0xbda40fc81f0309 0x5a465c1ff1196 0x50c38949038ec2 0x26c0ff8234920b) (w 0x242613882f2920f 0x242e088827d0559 0x24363b184230edd 0x243e389845d0fd9)))))) (q (q (q (q (q (w 0x1e4a488c4b30a19 0x90419a491385ea 0x1a463528690922b 0x1ae434649178bfa) (w 0x246e26e850a9233 0x15c448ec8890661 0x248635985f0923f 0x98c17949238d1e)) (q (w 0x21fe43f868c924b 0xbd2493c3cd0fb5 0x1a82494c285051a 0x21a4172492b9186) (w 0x17762ee82a0925b 0x171c497c6ab0b05 0x154a498c1c70012 0x14ac2aa49338966))) (q (q (w 0x24d621a85548a57 0xbd249bc5290e75 0x1acc347493985f6 0x24ee11d850a8d1f) (w 0x166e2cd868d0a29 0x141a346c60b04c6 0x24dc39e493d89ba 0x16142c18008926f)) (q (w 0x161612a850c8b07 0x24fe15288330aad 0xbd430582fb0661 0xadc15c86fc9283) (w 0x21a643482e69287 0x25163f388d90ec9 0x180a4a3c26705d1 0x13742b945998b32)))) (q (q (q (w 0x252629485708c07 0x1aba49ac2bf1269 0x1bc26d494b8bf2 0xae419a406f80da) (w 0x253e27284d6929b 0x15f24a8c2010469 0x15e24a9c52705f6 0xf3437c495589ca)) (q (w 0x25661e6873692af 0x1b3a4adc2b90e51 0xae43e74927924e 0x149c2be495d8f46) (w 0x236c171495f889e 0x15fc148857891b7 0x258e13382e492c3 0x20024b2c4c10a0d))) (q (q (w 0x8ec2864967879a 0x18f6355863c92d3 0x12cc2ab496b8c32 0x25be18a857c92db) (w 0x1b5a4b8c50d0e6d 0x90c4b9c76b0482 0x9144b949758436 0x25de0e482a492e7)) (q (w 0x12a24bcc2bf0f61 0xc14385497b86e2 0x25fe264850692fb 0x24ea490c9210c9d) (w 0xa3c2b2498189ba 0x1acc32149838abe 0x10ac2aa45fb8bf6 0x261e263855e930b))))) (q (q (q (q (w 0x5a4c4c2030471 0xa341a0498b8dde 0x263e12f898d8686 0xd74004892f0c31) (w 0x264613f82f8925f 0xb924c9c4030af1 0x51c38849958b32 0x235646a8480932f)) (q (w 0x11de23b836908f1 0xab223cc27f0561 0x9fc17a8999851a 0x2676203851e9337) (w 0x1b124cfc89f0669 0x1dc24d0c7590112 0x22ac20949a38afa 0x269e4188480934b))) (q (q (w 0x4040c049a98302 0x26b618282e69357 0x12224d7c27f0a49 0x9cc15649b1894e) (w 0x26d635985bc9367 0x10602082c70245 0xb9a4dbc4870a3d 0x21bc15149b99122)) (q (w 0x26f614685629377 0xcc24dfc30b0661 0x12fc286489d913a 0x270e0d8833e9383) (w 0x206c327c9b50c9d 0xe5a4dac1510896 0xd7430c86ab0c5a 0x27161cf805f0c5b)))) (q (q (q (w 0x271e1ec83d3125d 0xcd42ab823b1221 0xa4417949c9858a 0x5040c049cb8516) (w 0x40421288ac939b 0x115422549cf9356 0x274e445848093a3 0x199434949d58892)) (q (w 0x18d24ebc6530a26 0x241cb858f0c12 0x276e13f852093b3 0x147a4eec39b09b5) (w 0x278624389df8a82 0xd0c12c831f09d9 0x229432349e3867e 0x22ce45982a2914b))) (q (q (w 0x13943b849e58302 0x27a6142856293cf 0x1916322882f0901 0xa9a417c0830785) (w 0x198c33285f5093e 0x22ac0c24663821e 0xf0a4f6c41313d7 0x22b40c0437786ee)) (q (w 0x26424f7c10f115b 0x10d424049f1840a 0xbec0bd870493e7 0x27d62b6856f08ba) (w 0x120422a89e71019 0x206c2dd86b90cba 0x1d7416a89e28b77 0x66c0ce86e50d86))))))) (q (q (q (q (q (q (w 0x24342dd8189032e 0x1d8c3918765021e 0x1c8c2dd875a93c7 0x279e18d87048b77) (w 0x27de22a84570ee2 0x197433186b91199 0x11544fb89a28cc7 0x1d643318481119b)) (q (w 0x4040cb85bb04fe 0x1b943b482630e46 0x106421c84010eca 0x14e4291876313d2) (w 0x1b9407b81349347 0x125c0c48197082a 0x15442aa84810566 0x1acc350865f0c86))) (q (q (w 0x1dc422a856d0d62 0x149c201853d0816 0x14f613a85228817 0x1c8c3b484dd0816) (w 0x233622788cc93f3 0x198e08786630901 0x27ee16a83131385 0x644372875d0e0a)) (q (w 0x23343318197033a 0x1d6c205852304c6 0x24344fc875913c6 0x13743b187230eca) (w 0x102e3b7876906d2 0x270a311c62306b9 0x268c20548cd8642 0x65c2dd440b93c2)))) (q (q (q (w 0x20d42f745bb8e46 0x15ca2f7c2a30902 0x21e42b648359112 0x278633286469347) (w 0xd0a4f1c2050505 0x18544df49f985aa 0x185c2fb49fd8cce 0x27fe16985628bef)) (q (w 0xb92500c1511329 0x1ac42b94a03860a 0x17dc15346b18d66 0x281e4188182940b) (w 0xaac156803903c1 0xdac273880c9413 0x1492205c7610816 0x121c505c51f0516))) (q (q (w 0x602205c40b141b 0x1aac30c4a0f821e 0x1d6230cc35d0cd2 0x196c34c4a119336) (w 0x284e1ae85330c42 0x1b0c372825913f1 0x6740cd81970eba 0x22a42094a158312)) (q (w 0x16ea50cc661142f 0x133c212810105e6 0xa3416c85210dca 0xff41fc856313d2) (w 0x2034273836b0ec6 0x1d94391840b0ec2 0x3dc0878a108b77 0x1d6c35c86410826))))) (q (q (q (q (w 0x120409d81510cba 0x11542dd890d13aa 0xf443918765142a 0x20343b184e50ee2) (w 0x35c15645bb8816 0x286e29d85629423 0x287629d82750a41 0xfec4dec9bd0af9)) (q (w 0x13a429b836b07f2 0x187630e835c943f 0x3741f0836909d9 0x16ec243853b0a42) (w 0x287e3b0840b143e 0x286c510c2850a41 0x28961ba84b09447 0x27d2513c4cb0951))) (q (q (w 0x3443b885210a4e 0xedc1dd80db01ba 0x1d841b583e109d2 0x16ec243840b09ba) (w 0x1d6c0a882e693eb 0x1c8c26d89e303ee 0x121c3b083bd06ea 0x1484276857d05f6)) (q (w 0x27d41b483fd07f6 0x1ae433286af0c02 0x243420886410c8e 0xdb420583d10ec6) (w 0x16ec2438a1f144e 0x27d614882f48c8f 0x157a323c6470ec9 0xa40044a1f897e)))) (q (q (q (w 0x19042c484110826 0x52c34286b90d3a 0x275427a865d029e 0x11544868a150902) (w 0x1d8c50f87230eca 0x1dc41b583f907fa 0x191c27b84e509ce 0xf443b0873f0ebe)) (q (w 0x102e2dd84930816 0x13622ddc5370af1 0x15c2320c1f70726 0x14ec29e46478a4e) (w 0x1a160a8844a8a7b 0x15ea310c62106b9 0x1ae629b8523050e 0x98c331841913d1))) (q (q (w 0x14ec29e85230eb2 0x1da43b18723142a 0x203435c877108aa 0xb4c42246b98816) (w 0x1ae635c87649453 0x5440a189e70eb5 0x102c35c897e93cf 0x25ac1ae46b9901a)) (q (w 0x28ae199875c92d7 0x1202329c6650ca5 0xbec19e49fd93fa 0x28be18982f4945b) (w 0xdaa518c4b30a11 0x12cc2a84a338732 0x1ae650686b8946b 0xaaa51bc4bf0a0d)))))) (q (q (q (q (q (w 0x158a51cc2ad0072 0xd542444a3b85a2 0x26c61a789b08913 0xf7a1f0c35307c1) (w 0xd4c1f143df86a6 0x25ce193897287c7 0x12f20fec1c103f9 0x124429944bd891a)) (q (w 0xe5e1a483968a67 0x14c229ac4910a69 0x70c13745318922 0x9b60e1826c84df) (w 0x138a135c1c304d5 0xd2c1ed44e3891e 0x7560df81d487b7 0xdba0e9c1bf03a5))) (q (q (w 0x714242436f868e 0x121624688c8838b 0x23c242fc1c310bd 0xd244ec4337866e) (w 0x23c61a589c69193 0x224e3c1931035 0x163c004458d8b1a 0x161e2c380088b1f)) (q (w 0x222c4c5890011 0x171c0e340098b16 0x171e2e481c68b17 0x71a2e4c5cb038d) (w 0x173c0e345cb8b9a 0x7d62eb81f4838f 0xd722e6c61b06b9 0x1a0c27a435d8c3e)))) (q (q (q (w 0x175e34484f48b9f 0x16d227ac68109e9 0x1a942d745b58d66 0x169e34585a68b5f) (w 0x16c20fac68b03e9 0x19942db45b18cca 0x16ce30b85b28b6f 0x19a22dcc6170b71)) (q (w 0x1aac31246178d56 0x174e35585d28c37 0x19aa27ac6ab09e9 0x1ab4317461f8d5a) (w 0x161e35685868c4b 0x17322e3c6ad0b8d 0x1a7433645cd8d5a 0x162634e85888c5f))) (q (q (w 0x18722e4c69d0b91 0x1a1c2cf461d8d3a 0x18ce34386328b3f 0x172a004c6870011) (w 0x1a1c1ae45cb8d0e 0x18a632d862886bb 0x192a31dc65b0c75 0x196c2c6464b8cb6)) (q (w 0x188632d86208b1b 0x17b22edc6090bb5 0x18242c745ed8c12 0x122c1a681c48b1f) (w 0x122e1aa8016838b 0x5a304c749002d 0x1efc00b465b868a 0x19a639680168ccb))))) (q (q (q (q (w 0x5a335c7c3002d 0x1f1c00b466d8f96 0x1a0e38780168d03 0x5a343c7cf002d) (w 0x65c4e746898d9a 0x109c20e86208d17 0x1a9644782e48d3b 0x26aa355c1471405)) (q (w 0xbfc19846ad82a2 0x12d425b883a8d67 0x12de3278182896b 0x104a2f5c58d0bd5) (w 0x71a366c5551162 0x1a942de469d8d3a 0x1c3e41185568d4b 0x26723a4c143141d))) (q (q (w 0xff429247bf87f6 0xc242c8499d8a42 0x15cc449844a939f 0xc1422e814713b3) (w 0x28f641a83329407 0xf8251fc0d707c1 0x163c3384a4181ba 0x15cc44381829487)) (q (w 0x291611d8332910f 0x291e19a88250aad 0x142c283823b0966 0x292e1e885229493) (w 0x20fa526c2c31261 0x8ec51e483f84c6 0x12fc283850d09ba 0x16fc2158a16947b)))) (q (q (q (w 0x293e18a857e942f 0x207a516c2b31459 0x21fc2b64a51821e 0x13742b64a538a26) (w 0x295e449844894ab 0x238c2094a598ada 0xf5c21581010892 0x1b3608286cc94b7)) (q (w 0x112252ec2b3067d 0x246c2b94a5f8c9e 0x295e52b85709237 0x1aac530c5110891) (w 0x20441984a638ae2 0x299e18d857c94cb 0x104a50bc101142d 0xd400b4a69820a))) (q (q (w 0x29b6131885694d7 0x144a366c2bf0d99 0x64c4f64a6f8a4e 0x104a538c42b0202) (w 0x254c2aa4a738202 0x22bc30a869f0662 0x188433e4a758c92 0x19d425e4a7789c6)) (q (w 0x290c0e245c78b8e 0x104424d851294f3 0xa8c288855494f7 0x29fe0c989aa94fb) (w 0x203c411860b1391 0xe8c4644a818b7e 0x138426f883a9507 0x1386131851489bf)))))))) (q (q (q (q (q (q (q (w 0x283a542c13b0301 0x149c2b14a878276 0x298a545c2b31513 0x1122531c45d028e) (w 0x15fa546c14308ba 0x275c2224a8f8522 0x2a4e1d884d49523 0x235254ac48712fd)) (q (w 0x25ac1ed4a97834e 0x113c4fb857e92d7 0x2a660f884bc93ef 0x2a6e237847106d5) (w 0x12842834a9d8afe 0x11141c984d5153f 0x279c54e87049543 0x1112551c7610286))) (q (q (w 0xe4c2224aa587a2 0x1ae424383d109aa 0x264e2008992954f 0x15b42b8821709c5) (w 0x19ee33d84e29553 0x15442b684b31279 0x2aae14582f4927b 0xd02556c6190389)) (q (w 0x71428a4aaf84b2 0x2ace190875c9563 0x1d7255ac309038d 0x8ec19a4ab7866a) (w 0x2aee12c850c9573 0x154255ec48709a9 0x14fc29045338a66 0x1b940808722957f)))) (q (q (q (w 0xb0c0e34ac19386 0x154454c85549587 0xa6e14d826a9533 0xcca562c1b30681) (w 0x2b1e184856f0426 0x1202564c2590685 0x120243cc57110f2 0x2b361988acb9106)) (q (w 0x2aa6310867d1551 0x13b2567c5d503a5 0x2b4655e840b06ca 0xe2e258838b0955) (w 0x2b3a569c31505ed 0x28642404acf8b1a 0x2a5e17f8a969433 0xbda56ac2b312d9))) (q (q (w 0x21c256bc2f9050e 0x55c17b4ad9871a 0xcd256ec20515b7 0xe4c5524adf8c16) (w 0x141a552cad1141a 0x13b426a4a5594aa 0x230c411893c95c3 0x2b8e0e28512927b)) (q (w 0x2112572c27f0555 0x139452448458566 0x13541db84ec95cf 0x17662ec81fc95d3) (w 0x77a575c4e5146d 0x13ac2bc4aed807a 0x12ac57684a895df 0xac414282ae95db))))) (q (q (q (q (w 0x2bce20c856295e3 0xdaa57ac4e709a9 0x130c2544af7898a 0x10ec21c836a95f3) (w 0x2bf618e89c295f7 0xb6c1a14aff85b6 0x2c0e25f89829603 0xdaa582c4c51305)) (q (w 0x1592583c57f09d2 0xc041984b0985b6 0x2c3618083329617 0x2c3e2a282cd0ac1) (w 0x1514588c3190af9 0x2c5616685629627 0x9c417a4b178a8e 0x29ba58dc3171633))) (q (q (w 0x12cc4384a6f838a 0x2c7e18088d4963b 0x2c861c9864d0889 0x28f2591c53b1629) (w 0x3fc0c04b258602 0x2ca613f82f4964f 0x2cae29d82790a45 0x295622a86af14a9)) (q (w 0x1482596c53b0abd 0x2822520c51f1482 0xc145314b2f84fe 0x18ac1ad836e94c7) (w 0xd6e060858f1192 0x1114224802900c2 0x20ea598c4130822 0x151c2b14b3383ca)))) (q (q (q (w 0x2cde24484d4966b 0x144a0f0c4bf03c1 0x150c1b54b398a6a 0x18742968a529677) (w 0x173c0e284f90792 0xe5c31886250c5e 0x1114224839f00c2 0x2ada296c75f0ece)) (q (w 0x158c312c2b305b6 0x13e4280856d0a4e 0x287c30f8a6e8c5f 0x18c6249876b0b9e) (w 0x19bc529c1c51671 0x29be1ae86210d2e 0x1044209802906b5 0x92c2c8435b80c2))) (q (q (w 0x1d7419883350612 0x158c1e782b305b6 0x188c2e685270c6e 0x1cfc3af87671552) (w 0x2ce616c8562956f 0x2adc1d4856d0a4e 0x29a62128a68956f 0x2cf62b282d315d9)) (q (w 0x27d259fc0610c59 0xc409b4b418516 0xdba018c5f30076 0x2d0e20984110052) (w 0xdac5a2c4e912c1 0x2cc61eb8b30968f 0x198251aca3514a9 0x2aa249ec65f127a)))))) (q (q (q (q (q (w 0x10f252ac56d0752 0x2aa62728ad91326 0x29ea51ac69f1469 0x14a451a88af1232) (w 0x187c5714b4987ae 0x2d2451a85cf1232 0x173e1eb84f70a52 0x187e1c98493166d)) (q (w 0x24c251ac39915e9 0x1202571c21100ae 0x173431346a38d46 0x2d261b3847495eb) (w 0x926124824d0b21 0x13f42b6892b0aa1 0xa8a126c52909f2 0x43c0c24b4b8a22))) (q (q (w 0x2cde1c98b36969b 0xf5c598861f0889 0x1c1230fc64d115e 0x102c5534ab39566) (w 0x2d3e0d9833e954f 0x2d4631086990a61 0x2a9a5a9c2db1385 0x2d56259882d06e2)) (q (w 0x1ae25abc4b3095d 0x111441683d10986 0x15b41f88b5096b3 0x2d764d3885896b7) (w 0x139456c899306d5 0xd941b4843c96bf 0x2d8e148833e96c3 0x121c4bdc4c112f5)))) (q (q (q (w 0x2d9e272850a96cb 0x2cc25b4c36d0829 0x120432e88af0c9a 0x1854357862e9663) (w 0x2dae22286550c9a 0x12945b6c28b0555 0x12de25b844896df 0x20c1e2862d00c2)) (q (w 0x158c2b28b6f0786 0x1084391876705a6 0x1b945b583930836 0x2cc420c890d084a) (w 0xf5c3af873f0926 0x230c3174b6f8ec6 0x18be32486430c2a 0x6142de88e10a59))) (q (q (w 0x105c1b683c30106 0x2dbc3ac810f0c5e 0x10943728b6b0726 0x124c5988419121a) (w 0xf5c391873f0ebe 0x53c316452d8ec6 0x1d94296880c8c5f 0x14b63b5876d0ee2)) (q (w 0x2dbe3b7890d0499 0x1b943ae8aff0e09 0x14b40cb819d0322 0x1c8c3b2876b16de) (w 0x9aa296c76d0ee2 0x43c00485190bd2 0x104420980290936 0x54432e88af1232))))) (q (q (q (q (w 0x1204598814b029e 0x23225b7c3d713aa 0x4240a78b71873e 0x6140c18445021a) (w 0x2ada5b9c80f0c9a 0x2ade27b860b0d5e 0x19345b989c50889 0x1b943b38ab7138b)) (q (w 0x1064210841b084a 0xf5c3af873f16de 0x1c8c3b8876d0ec6 0x2cf255bc52d0eca) (w 0x24342e74b73897e 0x1dc43b28ab70ede 0x285429687630eda 0x14b639187650a5a))) (q (q (w 0x2b441c983bd16b1 0x120432e864d101a 0x2dac1e886b88b9f 0x2b4459e83930986) (w 0x20343b58771090e 0x173c20c84250dca 0x193455245cf8ec6 0x120432e8ab7901a)) (q (w 0x2a9a2e7c5cf121a 0x9e43ad4aa796ca 0x404293881b0a46 0x10ec26e86e50ada) (w 0x1ae42628b2d0a0e 0x197c46186670b8a 0x1d6451486e495a3 0x3dc08781010eb6)))) (q (q (q (w 0xf444ea841302a2 0x120432e88af15a2 0x121c5b94a298ee2 0x11241cf862e95a3) (w 0x28d41b5462f888a 0x158c29c851b167b 0x8ec4e2860b0c4a 0x1ae420583d10a16)) (q (w 0x10943728b2d098a 0x28a420c84210836 0x1cfc3af87670ec2 0x14b42e787230ec6) (w 0x16242ec451b8eca 0xb94086805f0416 0x54440d844b05d2 0x1d6413f875b10b2))) (q (q (w 0x149c29182630cc6 0x1d7c1e883d9127a 0x199c2cc85c50e7e 0x19743268aa70ed2) (w 0x21142ab45d98902 0x43c24b875b0eb2 0x104c208815101ee 0x2a9c3b485d913aa)) (q (w 0x208c32e864d115e 0x1dbc48684810cc2 0x1d8c3b285cf0a36 0x146e29687710e46) (w 0x20322e7caa51019 0x173a2ecc3d1141a 0x15ca2e7c64311c2 0x2b0417d866389f2))))))) (q (q (q (q (q (q (w 0x104c0878759059e 0x2adc35785d90b9e 0x1d740cb86e50ee2 0x1dac0c88705033a) (w 0x176616a833e8b9f 0x1d740cb86e50312 0x28542e7475b833a 0x1d743828aff121a)) (q (w 0x65c0ce81910dca 0x1d8c3b2852d0a36 0x13bc598451b8e46 0x1a442778a6e8a5b) (w 0x106c1e2862f0ca2 0x1d7c3b3852d0842 0x1dac1eb85690e7e 0x243429645cf8a9a))) (q (q (w 0x1cfc3af876b0b9e 0x187c32e45cf8ec6 0x18c459b461f8902 0x1db43268919088a) (w 0x28d459d85628c5f 0x131411d84890c4a 0x182c438850b097e 0x139427b87610c5e)) (q (w 0x106421286e5121a 0x1cfc3af84e50c3e 0x18be3b1876d07ae 0x173a318c6210d31) (w 0x173e391876d0c5e 0xf444ea835b0889 0x203427784870a3e 0x120432e864d115e)))) (q (q (q (w 0x1cfc3af853706b7 0x2d542a8462f8ed6 0x1d7c1ad880d0a4e 0x1974326876b0e7e) (w 0x1dbc24086611046 0xd6e2e787630c5e 0x109429b8b390dc9 0x1d8c1ad8419121a)) (q (w 0xd6e3b2851b0b9e 0x264c14083e10d71 0xb4c2b182ad15b2 0x6043ac86e501ee) (w 0x15ec4f38a0f1356 0xa0627287630a6e 0x25542bd832308e9 0x21c425985510a4e))) (q (q (w 0x18be272836506ce 0x111c1c98a9509a9 0x18bc35c8aa307a2 0x193441182810ede) (w 0x199c32e86610b8a 0xd6c27287230902 0x111e28d87650b9e 0x203c11d860b0c49)) (q (w 0xa04372850b0ac6 0x106448684250a6e 0x1c8c3b184e5088e 0xd6c3b2851b0b9e) (w 0x644559875a8503 0x1c8c28d8281033a 0x1d9422a82818eca 0x774512435b8ee2))))) (q (q (q (q (w 0x7741ba84ae888f 0x173e1cd82068a37 0x27dc312c4d509ae 0x18be244880d09ca) (w 0x1ae6140847b0ec9 0x1cfe463861b1685 0x15f417d83211455 0x2784349475b8a4e)) (q (w 0x1da629385168ec3 0x1a3c28985010eb5 0x192432181c50c2a 0xf24463873f0c2e) (w 0x113c3af87670ed6 0x115c382845108a6 0x1d8c1eb87650502 0x1d6e249835b0eda))) (q (q (w 0x24f627283230afd 0x115c382844f0eb6 0x18bc1ad87650502 0x18be3b2828106b6) (w 0x18ba3adc4eb12c1 0x18be140876508f6 0x102c4e2c37115f1 0x14ca205c4870b76)) (q (w 0x22bc34c869f09fa 0x24f234cc73f0c42 0x1cfe22b8705089e 0xf443b783c90d31) (w 0x1d9c2498a0d0816 0x143c2b4844f0ebe 0x1cfc3b5845108a6 0x1d94140835b0c5e)))) (q (q (q (w 0xd6c39f8763101a 0x25fa1adc7650502 0x102e1b584eb0b76 0xa0423f86b906b5) (w 0xf5c20942818eca 0x11fe1eb841086b7 0x27b22ddc5291139 0x105a317c10107ae)) (q (w 0xb9a34cc44511c6 0x15142b146b9911a 0x1d9e2a2857c8e7f 0x15f23b5c0ff1375) (w 0x14fc2bd476f8a7e 0x279e25f84a8927b 0x13ac2bc85590a0d 0x285652f8a0e93ef))) (q (q (w 0x69443c4a2987ae 0x121c2904a2b88ce 0x2a561da807e94df 0x289a551c1470891) (w 0x35c00b4aa5890e 0xf343be4aa78072 0xc6c3834ab38d8a 0x2ade22a84570f12)) (q (w 0x2c7a560c3cd0d89 0x80c26c4af988aa 0x2c7e0ff82f695ff 0x8441d583f31075) (w 0x2cb60b0815f03d6 0x27f259bc3cd0f05 0x148c3c249fd88ce 0xc2c23388d49677)))))) (q (q (q (q (q (w 0x2d66162878696ab 0x5a5b2c20105f1 0x121c26d4b6b80e2 0x2dde182857296eb) (w 0x39a5bcc1f70469 0x137a5bdc5830b52 0x2c3225dc4b90976 0x14a459d4835906a)) (q (w 0x2b043c14b3b8a4e 0x81417c4b7d8efa 0x10d41628acc96ff 0x5240a6858e9703) (w 0x8f411f858a8293 0xc044348b0c829b 0x2e1604c82349707 0x2e1e0a5814f0b19))) (q (q (w 0x71a5c4c457152d 0x2b025c5c23d047e 0x2e3627887590132 0x2e341e184cd12c1) (w 0x1e042548789089e 0x1e2456c878309de 0x25861c4838d08aa 0x2b6601a822f03bd)) (q (w 0x2b642868b8d0f05 0x2d25c7c781095e 0x1b143ba875904a6 0x6240cd819d09e2) (w 0x1dec283861f0f06 0x2e3c1e184cd0e4a 0x1d043bb882d0f0a 0x12a44b0838f0832)))) (q (q (q (w 0x187e3c08389071a 0x27440c18393105d 0x193410082f70276 0x199c32e87730b8a) (w 0x235424082fb0602 0x8ec12a8775033a 0x21c43c4850d0e4a 0x13bc27987830eb2)) (q (w 0xe3420c89610c3e 0x275230fc77d0712 0xc741a0496188ae 0x1b143ba870704b2) (w 0x6240cd819d0322 0x1c943bd8b6f171f 0x1d043bb877d08aa 0x25525c8c7850832))) (q (q (w 0x12fc2ac84891526 0x21c42728b5f1552 0x2a4e3bc8b910f12 0x2e4620183f90a3d) (w 0x193434282790ee5 0x148c22a84810cba 0x2d7c20183f90f12 0x1de41c9839906d6)) (q (w 0x1df45c7861f0832 0x2d743b94b938e4a 0x148c3c4828308aa 0xda420183f916be) (w 0x13625aec4190ef2 0xdac273850b045a 0x20c04d809d16ba 0x1df45c78b930786))))) (q (q (q (q (w 0x1e0427987590e4a 0x2d76549861f0ef2 0x2e4e2438b911679 0x187c3bc8a9316ba) (w 0x2e442ac8a409527 0x2a964168487154a 0xe641e180991565 0x1df2559c4f10eb2)) (q (w 0xc8c2be4b5d971a 0x115422b87890e0e 0xd0a5c6c4030802 0x1b9c12980b5025e) (w 0x66c0cb87750d8a 0x2e342968189033a 0x1c943be877b16ba 0x13c43ac87410eee))) (q (q (w 0x2a943c28ab306d6 0x187c20c84ef0f02 0x4be54987830ef2 0x2e42296c20105ed) (w 0x13c43ac4a93890e 0x2ace1fc83e0954b 0x136a5aec1e30471 0x4bc5c6c239094e)) (q (w 0x2c30f83770406 0x15f25cac09b0ef2 0xe6c5ca4b97850e 0x1e243ad8b5e972b) (w 0x1e14598844f08aa 0x10643a087770ef2 0x1c943be8b8f1726 0x13c43c1861f0ef2)))) (q (q (q (w 0x1d6427987810ef6 0x8b4285475b972a 0x1e24238840a9727 0x5445c48b830e0e) (w 0x95c3ba877d10ba 0x1dcc0fb823b04aa 0x235c26c850b0e4a 0x1d6451a84e70912)) (q (w 0x1e0427784f30f06 0x102e1cc83690ef2 0x2a7e51a84e7153d 0x115429385810f11) (w 0x112428982fb089e 0x1664470868f05ce 0x11fc1eb86490c86 0x7dc3b9877d02a2))) (q (q (w 0x136446b84830f0a 0x1dec1b684d5157a 0xf0411c45818e4a 0x23925cac4cf094e) (w 0x2902472c47f07ae 0x115447287850a76 0x10643be8b6102a2 0x4bc3bd836906da)) (q (w 0x2e5426d82010ee6 0x1c942c084e90f12 0x1e0c27887590732 0x106430f840b153e) (w 0xe4c2c0440b825e 0xf5c3be8455088a 0x106423f864311c2 0x264c3c4812f06da))))))))) (q (q (q (q (q (q (q (q (w 0x1de430f840b06d6 0x1df422a8aa08b03 0x16043ac84f10f06 0x11fc32188e107ae) (w 0x1e24097836d0832 0x187c205836b1326 0xef426a45818ef2 0x4bc3c285810912)) (q (w 0x2e3c22a8b6e8b03 0x10643a087770efa 0x15a4276877b0f0a 0x16063bd85810816) (w 0x196440d819d08d9 0xe5c4648633021a 0x113417383a100c6 0x1dcc3ba815111ca))) (q (q (w 0x1d040ae831b0642 0x19242cc85c507ae 0x1e2423f864311c2 0x115c3be463385f6) (w 0x18cc383814311ca 0x1e041ba88b9016e 0x2d7c2be878309de 0x10643bd85810f12)) (q (w 0xf943ad812f06da 0x102c1b584030802 0x1c943c287790c3e 0x11545c7848087cb) (w 0x84c065885e8b03 0x27542b9833103d6 0x5441808b0d05ca 0x2604199463388aa)))) (q (q (q (w 0x155c3c346598ae6 0xbec19e82b30aba 0x142c25984dd0ae6 0x157620c82550a1a) (w 0xa0c01b803d0471 0x1dcc17d820105e6 0x15743ba86330cb2 0x4bc3bf8779171e)) (q (w 0x166430a84550a1e 0x208c32f88c30cce 0x1d6c20c85810cc2 0x13bc3c18b5f0f12) (w 0x2a4c3c084f30eb2 0x1de430f836b07ca 0xde3be87250816 0x15b2097c10111e5))) (q (q (w 0x139c285428388aa 0x102e227848087cb 0x11122aec3f9147d 0x10422c0c4811116) (w 0xbca30fc44d11c6 0x18c4299463384f2 0x18c618e85d88a67 0x196618d815502f1)) (q (w 0x2af23adc31d067d 0x14ec290485f89da 0x364179488b84f2 0x12fc25748e585ee) (w 0x26060a1818291e7 0x1c024c9c2fb0665 0x99c28a41a5834a 0x1afc4ac8730953f))))) (q (q (q (q (w 0x144c49182a49543 0x157c2b285270566 0x12cc0e4893e8abf 0xcca5b0c4a90962) (w 0x228419a486990d2 0x2e3e06a801696df 0x2b5a5cac8230aa5 0x12fc2c24b9983fe)) (q (w 0x2e6e0ec82ae8b0b 0x12c25b7c2b716dd 0x81c26d4b9d83be 0x2e861c684ae973f) (w 0x15ec5d1c3b708e9 0xa2c2b04ba58afa 0x2ea61338516974f 0xa825d5c4dd09b1))) (q (q (w 0x177c1504bad84ce 0x168403c4baf8c16 0x2a2c2b840798b12 0x2a2e0fb8baa8b43) (w 0x1fa2495c92b0add 0xdc45d04bb18a46 0x2ece184883a9743 0x38e0a280e302bd)) (q (w 0x29020a2c4c50a0d 0x14844f48b910a6e 0xecc26d49e98a6e 0x43c20943b389ae) (w 0x1ca40cd86c8976b 0x2e445204bb78f4e 0x2eee23384809773 0x288a5dec4f10f59)))) (q (q (q (w 0x43c4dd4bbf9772 0x2f0e0d387009783 0x2f1636c82530f5d 0x8d4119806b14d5) (w 0x2f1e1eb89d494d7 0x2f2617b88e514d5 0xac2495c92b0aa5 0xa3c2904bcb8226)) (q (w 0x2f3e3518554979b 0x12c201fc375007d 0xf343d64bd1890e 0x2f5614682f297a7) (w 0xf825ebc36d0961 0xa145ea4bd987f6 0x115422b871e97ab 0x1e641e686c697b7))) (q (q (w 0x1e4c22b870897bb 0x1426272850897bf 0x1b625f0c4550f11 0x2f964008be3879a) (w 0xd6a5f3c06d05ed 0x230c30146458c8a 0x2fa6188833e8c07 0x1fa5f5c20117a9)) (q (w 0x2fb60ba81790772 0xbda5e9cbd30d91 0x80426d4bef845a 0x292e2938a4a97e3) (w 0x243a5f9c5230f5d 0x2fac19f490f97b6 0x76c11b4bf58622 0x2ebe5d7832e97ef)))))) (q (q (q (q (q (w 0x2fe60198039046d 0xabc1558bfb971e 0x1cd4279872297fb 0x131a5ffc1dd03ae) (w 0x15842b18c01871a 0x272c03882f49807 0x19a2602c28b0522 0xa6a603c093012e)) (q (w 0xc5419e429b8186 0x139454789549813 0x302e18c857a951f 0x303e2728c0d8a8a) (w 0xa34608c4e50af5 0x25aa2b3c5450ace 0xeac072837f084a 0x5840af848104ce))) (q (q (w 0x22041728aa301c6 0x184c2fc864d0b6a 0x51c198860b0c1a 0x113c54d870105fe) (w 0x1c9439881ab12aa 0xb6416687290dc2 0x1cac39682b305ae 0x158c26285450e66)) (q (w 0x303c39385450ace 0x3962ac895481c7 0xc7c394893b1711 0x1c041b584eb0af6) (w 0x1cc40728a9b0802 0x1c9c39684c50ab2 0x21c40718419181e 0x39625f873481c7)))) (q (q (q (w 0x20b22b3c4550901 0x10f21c4c38d0712 0x19a413d85210a76 0x1cdc27887230406) (w 0x1cb4549836b0766 0x1564255803d090e 0x2a4c1b58a351772 0x15661b884870e5a)) (q (w 0x24ee24383691481 0xe6c49d89e910bd 0x148450f80dd0cd2 0xdd424385590a76) (w 0x156429d851e8ab3 0x109c59f4559890e 0x10442228449083a 0x15b435788af0c9a))) (q (q (w 0x36c0bd870108ba 0xf4439787330e56 0x34452085270522 0x13a439e8a0b07c2) (w 0x2af426e83b70776 0x121c1b4839d0732 0x6240bb40d18e76 0x197435584810e02)) (q (w 0x104432488af0b32 0x1cf439884550846 0x2cfe27887369277 0x1c8c49d8bb989ca) (w 0x80c03880670e4e 0xe6c55e84db13c6 0xf441ff83dd0cd2 0x98c3df872f0e5a))))) (q (q (q (q (w 0xdac4ef8487133a 0xdc42ac873b01a2 0xdb4243872d06ea 0x156621586cc81a3) (w 0x139c366c4c106d5 0x132c1b2885e9277 0x14ec42fc53f1276 0x2e7413a8521133a)) (q (w 0x2c03a8203157a 0x34441684870e5a 0x3740ed866880eb 0x222c28f8521040e) (w 0x76c103488b8a76 0x148406e82790cd2 0x150442f49df8a3e 0x1cb4268888b13be))) (q (q (w 0x34441684870962 0x1154398485f80ea 0x108c39849e3888a 0x278c32888230aa2) (w 0x282c39e83d10e5e 0x277c39d85270a7e 0x12cc24384b11116 0xe4c03a80d1105a)) (q (w 0x15fa03ac85f157a 0xe6c334485f889e 0x1cdc278872303b6 0x136c06884b109ca) (w 0x222e243807509ae 0x277e1d984ed09ad 0x278e445848700ea 0x108c15f810516c1)))) (q (q (q (w 0xbc09b87310dc2 0x1c942588b9d0072 0x1cc0bd4c0f8e5e 0x303c0ed866900d2) (w 0xa243938a030e02 0x9d413c8287050a 0x1cec3df8a93133a 0x1cf44f184bf1276)) (q (w 0x20b4258872d1116 0x137426d839301a2 0x222e243807509ae 0x1cb449d827b1339) (w 0x1d426b80d1105a 0x222a068c88b090e 0x14fc276488b84f6 0xecc068888b0a42))) (q (q (w 0x1d6243807509ae 0x3406b82ad03c5 0x222e039815a81a3 0x106421185650e75) (w 0x280e1eb869893c7 0x1b9a486c90d0ec9 0x1592607c7870856 0x10ac3794c1385a2)) (q (w 0x10943f54c158846 0x1bc260bcc150dfa 0x1f7c60cc7d5086a 0x21fc2b74c17982e) (w 0x1bec21287e89837 0x1cdc1298836983b 0x8ca41bc8d9067a 0x1fa60fc23700da))))))) (q (q (q (q (q (q (w 0x15fc0328c218776 0x1ce2611c17902fa 0x309e39a8c2580ea 0xf5c1ad87610a31) (w 0x2c9e0c58b268ec3 0x12024abc9570d75 0x7fc5c74c29917e 0x18d2615c2f505ee)) (q (w 0x6b439845db8bb6 0x155a0d6c85d0d7e 0x151c1b54635857a 0x30b6077813890bb) (w 0x38413185270529 0x230c0af82e50ae2 0x38618285b5111e 0x30b2617c54906d5))) (q (q (w 0x10fa618cafb05b2 0x2a9a619c36506d2 0x1a454a4aa786a6 0x2a560d68bb680d3) (w 0x3062318c1b10c61 0xd2c4b54bb7982a 0x2d462488b5092d7 0x2d52316c3490c59)) (q (w 0x123c26f4b55834e 0x12ee24684ba89bf 0x46225ac48d0969 0x2e0208bc117001a) (w 0x169404741198356 0x64438f45898b12 0x75c57845a58fda 0x3056185891e9703)))) (q (q (q (w 0x210623f85291081 0xcf260cc8810901 0xcf261ac2c9063e 0x72411b4c378592) (w 0xa1c1564c398106 0x12ac1c584ca9877 0x1efe3df8a40987b 0x2af261fc5cf09a9)) (q (w 0x15822e7c8df0b9e 0x26c33448df8522 0xa2c1564c41813a 0x9d41554c438ac2) (w 0x311e1ad87d4988b 0x14a43f04c498fd2 0x1eca626c7dd1897 0x3c3344c4f951e))) (q (q (w 0x2f24472823500d6 0x155a628c20105ee 0x34c0ac46a38d46 0x2a34449857098a7) (w 0x2c604c80b09127 0x293a62ac0d305e9 0x149c5ca4c5789ca 0x316e1eb851298b3)) (q (w 0x1c6a43fc87f0a2d 0x8ac19e4c5d88ba 0x18162e5860498bf 0x239417b807302b1) (w 0x318e080835a98c3 0x1222632c2011791 0x129c1e14c6783b6 0x4fc09e858e98d3))))) (q (q (q (q (w 0x31ae24484d6827f 0x31b648588470cd1 0x230c637c6470ac5 0x31ce12b823498e3) (w 0x8e263ac27105f1 0x9fc1794c77812a 0x31ee20c8c1298f3 0xab263ec03b055d)) (q (w 0x31fe13f8ae50072 0xe4640c2710559 0x3216215835a9907 0x321e01a8033055d) (w 0x8e21b9c3730785 0x9f41794c8983ae 0x323613882aa9917 0x1cc2647c1d90555))) (q (q (w 0x292c2b84c9188ce 0x13bc39a4a4b8892 0x12ec21385509927 0x41449f44bb89be) (w 0xa8a49fc2bf0856 0x306c28a4c9584ce 0x325e18c82f49837 0x2bb264cc9f513b5)) (q (w 0x22244a44c9b897e 0x9cc1554c9d8666 0xc7c2a28c10993f 0x328e29b85609943) (w 0x19aa652c31505e5 0xc542bd4ca789e6 0x1bc43b5877a9953 0x43c07f86f09957)))) (q (q (q (w 0x32be27987fc995b 0x32c634184571131 0x32ce0a381510e01 0x1e4265ac1430e11) (w 0x32de37487270202 0x32b437381010ef5 0x64c0cb86d0995b 0x32ee18f833e9973)) (q (w 0x32f6009801502b5 0x1b4454a82410665 0x43c1524cbf8f4e 0x330e0a08b269983) (w 0xcc2662c279157d 0xaba663c2b7032a 0xeec2764cc99906 0x1eec54d8b469997))) (q (q (w 0x1df42e18cc0968f 0x23dc39887d50392 0x13c43f287650472 0x259454d4ccd89de) (w 0x136424483b108ea 0x1eec272894f151e 0x1f542418c5a999f 0x1f9c66683bf09b6)) (q (w 0x15142a48527199e 0x135262dc53f0fd2 0x81c283839b0946 0x28241558c5b09ca) (w 0x1a4c2fa828f0516 0x316e3b284f10fce 0x137426b84a30a0d 0xc04173856f03ee)))))) (q (q (q (q (q (w 0x1cc40a88c5b0fda 0x1d9429384f10fce 0xa3c1458a090556 0x1e4c3d386b50c02) (w 0x301462a801698b7 0xaac15680390522 0x316c666c28b051e 0x31ec6244c5b8f76)) (q (w 0x18b263dc53b097e 0x1074224844d0742 0x1fa462483d7084e 0x2832667c7d50fc6) (w 0x1fac6678541147e 0x22411481fb18f6 0x13c43f382590da2 0x16f42df88e11152))) (q (q (w 0x8ec39881511036 0x316c19f833d0312 0x28243b282910bc2 0xab407b82ab0392) (w 0x33343c9828f0516 0x31a429245e18f76 0x11241f083d70fd2 0x5d4227840700e6)) (q (w 0x44444c807b02fa 0x6540c786f30e26 0x22419f86d10f4e 0x206c0c381890106) (w 0xa4439887d502a2 0xab401c80f70526 0x194c145828f0556 0x33343c985e10b2e)))) (q (q (q (w 0xa3c14587bb1412 0x120c4eb45e18eca 0xdac4828a350892 0x2a3c4b2844f168e) (w 0x13cc3f387e509ca 0x1cc43b287bb09e2 0x15243ea87e907ae 0x2a324ebc5270a7e)) (q (w 0x24140c08b478c9e 0xcfc4e181890e26 0x243c185889298b7 0x290a63dc7ed0e26) (w 0x23404581c504d2 0x61c289851709e6 0x195432885c50d22 0x4e4201854a9487))) (q (q (w 0x22dc03e802d1862 0x62454a817902fa 0x45c14782930522 0xdf61be8618999f) (w 0x144c6248417038a 0x16fc279868f1152 0x116c66781810b7a 0x290c224844f08b2)) (q (w 0x1eec3a687e30f72 0x31ec3f680f70efa 0x1f543f483d70f4e 0x244a30cc5270e62) (w 0x244e398813b02a2 0x164c17382230549 0x333e2de85bf111e 0x5e40ba807d08e5))))) (q (q (q (q (w 0x11cc0c7871288e7 0x333c5078189152a 0x1cc417a87930602 0x1f92668c7a70fda) (w 0x33565068cd389e6 0x170c66880d307c2 0xa4c30c853b0a82 0x3dc2f0877d0eca)) (q (w 0xa4448989d70faa 0x33543f446198516 0x186462d83d107ae 0x1f5408b89d70fda) (w 0xa3c14880f70e62 0x1b3230cc5e10eca 0x1f942438aed146a 0x1eec27884f30fce))) (q (q (w 0x17842a0c5410eca 0x7141f7837c8d9b 0xe842898c49082e 0x1124226868f1152) (w 0xf5c2de85bf1486 0x13cc3ea810f141e 0x1ee436687e91226 0xa2c293874d0fc6)) (q (w 0x6242f0877d0eca 0x1cc4148828f067e 0x28dc2738afa86fb 0x12fc4ebc5650d9b) (w 0xadc2e186f319a3 0x17843be828f0f76 0x13c43f3837d0f4e 0x33563b284f30fca)))) (q (q (q (w 0x106434989e11891 0x12fc24185650a26 0x1f543f483d71936 0x904044881e99af) (w 0x6240d786d119b3 0x156420186f3026a 0x31ec66b87eb0a96 0x290c224844f151e)) (q (w 0x1d343dc87e907ae 0x1df414782930a4e 0xdf43d386190bc2 0x13cc3f284f10fce) (w 0x1cc414582911226 0x150466a87650faa 0x43c3ea437d8bc2 0x1cc42f0877d06fa))) (q (q (w 0x15061eb8ba886fb 0x178627784f31289 0xdaa30cc8710a95 0x11042b84913938a) (w 0x1a3c46182e50a2e 0x17b434d4945911e 0x2bca521c26d0a62 0x15c42408ba98a4e)) (q (w 0x25d412287ac98f7 0x97612e80b2848b 0x282a4bac2530681 0x224a505c35506a6) (w 0x148a449c30b08ba 0x1ae42254cd584fe 0xe0c07481248d73 0x163c2c186230b52)))))))) (q (q (q (q (q (q (q (w 0x16bc0c182e700ba 0x114c228880f0bf2 0x464305860f08ae 0x3f407c81950662) (w 0x336e147857c99af 0x22042408cdd889e 0x92c0474cdf8c26 0x161c2c5814d0b46)) (q (w 0x3e407e805f0b06 0x19340c081830d0a 0x1204333865d0b8a 0x337c19a8cdd032a) (w 0xbec18082fd0fc2 0x1f5c3da81950566 0x335c4094cdd8e96 0x1d2c3ea8cdd0662))) (q (q (w 0x2edc0ca87b50fae 0x335e1598151023a 0xd7402383c70e99 0x3a42d5859f0b96) (w 0x2fc1a582ff05fa 0x7bc1fb8387003e 0x10541988335091a 0x155409181210826)) (q (w 0x16bc454860b0aae 0x26ac2df880f1046 0x2edc0a88cd70202 0x11e0ca811d0566) (w 0x54405fc0890305 0x335e33e84e28b3f 0x117e231845f0c45 0x2e3a66ec1f713bd)))) (q (q (q (w 0xea42b64cdf8406 0x338e08982ae99c3 0x76c5124ce583ba 0x339e13b82f4944b) (w 0x21f2674c2bd0b21 0x55417a4ceb82aa 0x1f746268a9e99db 0x33be444832e953f)) (q (w 0x74a678c1130269 0x9c2c585d38ba6 0x1bc101823499e7 0xcac196892a80df) (w 0xcb60d887108657 0xbca495c09b0469 0x21f2270c91909c2 0x245c1714cf58136))) (q (q (w 0x92c1e749178a2a 0x33e622a891e99ef 0xe7c1bf821314ed 0x1124240857307ce) (w 0x17e432988810d5e 0x2e0c17386b90c02 0x674180845502a2 0x12041f383da99f7)) (q (w 0x2e0c124863f0892 0x194c0ce845519f6 0x54417386011102 0x13bc3ec463f8602) (w 0x158267fc48719fb 0xf943ed4d01897e 0x8ec2b18afb0a02 0x67443683331176))))) (q (q (q (q (w 0x182c66386f10f6e 0x1e9418082e30bf2 0x99431f43e58ef6 0x1f5c3da886d04cb) (w 0xf9231fc1f70e96 0x1ed431f82b304ca 0x7dc3bd874b0fae 0x612132c50f0f4a)) (q (w 0x52408582a50046 0x203c2ef85f905ce 0x247c218860b08be 0x1f7c45d889d0662) (w 0x1dec3a587d70f6a 0x14ec3d2819d0602 0x9960fb82650a4e 0x118c31fc5c90cf5))) (q (q (w 0x15bc2b8821309f6 0x1abc1f283330a4e 0x17e415982b50c16 0x1f7413382e310da) (w 0x1d2c3eb819d04ca 0x7dc3d283010ef6 0x1432132c72f0faa 0x124c1f2c7db11de)) (q (w 0x99613287908cf7 0x21b61c9815113a1 0x1374681c4550ae5 0x1934461886d09b2) (w 0x674198860b0c1a 0x1cbc682c7d50602 0x1362683c7a51176 0x342e2738d098732)))) (q (q (q (w 0x158c2b2853915ed 0xadc3788d0b15f6 0x13bc3ed8d050566 0x14e639787d90f6e) (w 0x121c1d9899d1225 0x1dec3db8d070a72 0xd40f143b38f4a 0x1f5229cc233046a)) (q (w 0xb94300865310da 0xc0424484db02a2 0x19c2489c7dd04ce 0x2a7c01381c50292) (w 0x24644308c9505ca 0x1d2c3da85df0bf2 0x1f7413383010ad2 0xeb427d8a76804f))) (q (q (w 0x15bc10983ef070a 0x21942aa85531292 0x9c305869f0d5e 0x1ed43ef88bb189a) (w 0x1e9418085690fae 0x28f2013c77b0fba 0x544172414988aa 0xcca1f7c5f9070b)) (q (w 0x1f6c1f7860b0a02 0x1f54180819d0292 0x1e944898493004e 0x1cbc3bd87dd04ce) (w 0x137451b43b38766 0x1e4413283b290cb 0x14944ce83e084cb 0x244e0e482a68767)))))) (q (q (q (q (q (w 0x216428586030b79 0x17c5b846038106 0x216457bc1070216 0x1ae430085971036) (w 0x180c11a81f705ce 0x1f6c3ea825508aa 0x5443a587d909de 0x25ae1bf896a8c07)) (q (w 0x14841e8852714ad 0x128c2864a578a4a 0x11542438a569a0b 0x1cbc30187d502a2) (w 0x341e10184da8c07 0x9943bd86030f21 0x11544d389c68c07 0x230c53b8b5a9a1b))) (q (q (w 0x2edc219842f078e 0x32b44e38d0d0b7a 0x6cc0d886cf0de2 0x1f5412a84550682) (w 0x1ed43ec84ef0fb6 0xf9c4b544338fae 0x27442248481073e 0x203c05b88e10cba)) (q (w 0x27442c887d0b7a 0x5443eb80830136 0x2f344e1496b88aa 0x19542e2881b195a) (w 0x54429283d10892 0x10cc3ea8455090e 0xc0c388872f0a1e 0x1e4430182fb060a)))) (q (q (q (w 0x18c4656460384ca 0x230c4708a4a9387 0x270e4e1881a938f 0x954525c253124d) (w 0xb9c0418b789a1f 0x20c11b4b798306 0x17142cc8b789a23 0x216457b89d09a27)) (q (w 0x18042cb86531036 0x18b257bc15105ca 0x18c1cf83d506fe 0xba44e884490902) (w 0x203c44788e10cba 0xc1438889c30b7a 0x1d2c3eb845515ee 0x1f540a8877b04ce))) (q (q (w 0x343c3ea49c38f22 0x1cbc4e187dc9a1f 0x180e13286031387 0x94c367819b0fa9) (w 0x1c4431886f09a2b 0x263268bc191032e 0x22440c34d198312 0x345468c4d1b85ce)) (q (w 0x99613286030e5e 0x180e29d82d70ac5 0xfbe19983ef0c15 0x1f5268ac2b70545) (w 0x1d2c57b4d1d833a 0x994131877b1a3f 0x1f543c887a50602 0x348e68e87a49a43))))) (q (q (q (q (w 0x4d4616802d0235 0x30b613d8289050a 0x34863978d231a41 0x24ba691c10b0b05) (w 0xfdc05c802106fe 0x12042b883ab00ae 0x5840af81830302 0x16dc2cb88810d5e)) (q (w 0x119c17286010bf2 0x1dea692c3050282 0x2bde3a58d1715ee 0x124c1e686210bad) (w 0x10cc1cf837f085e 0x1ed422a89b51a1a 0x1bc468b821b0fae 0x10be3978631195a))) (q (q (w 0x1b3c219c2531589 0x2bdc17d8303085e 0x1d2c68b8d250e22 0x143c39787b50fae) (w 0x34843c8826504c6 0x1cbc6908d171386 0x10be142833e84cb 0x2362132c2650fa9)) (q (w 0x2de24e1c287050a 0x544562c80f0bf2 0x99427287e095ef 0x1f642438abe96f3) (w 0x15ec5bc87db09de 0x9943f083230a7e 0x86c050808e96f3 0x16d40518160811f)))) (q (q (q (w 0x28e17f83330c1a 0x119423083cb0c45 0x23c36787d50146 0x1742c785870b46) (w 0x60c17381070216 0x182c40785f9139a 0x1d2c3eb87b50666 0x1dec11d814105fe)) (q (w 0x1cbc5bc87110f4a 0x2d9c3f0408f8f22 0x237445d40a384ca 0x182c3ec8331090e) (w 0x1f6c3d28ac509de 0xbfc13287e10146 0x1e4438881410f4a 0x23e3978b79011e))) (q (q (w 0x1b3c0d7804f0169 0x1a7c0f785528147 0x1196191876e88c3 0x1e922c3c4571545) (w 0x1dec3ee826707de 0x14d21f7c72f0476 0x15f43f0453587d6 0x7a467945a385f6)) (q (w 0x154c4308c950932 0x1d2c3eb87df1176 0xbf43bd87dd04ce 0x149c2a281e98f4a) (w 0x183c2ef88230b46 0x22ea2d1c7e10c16 0x86c2d183350ece 0x1e9417d823b0fc2))))))) (q (q (q (q (q (q (w 0x2d9c3ed43ef87de 0x2bdc30583330a02 0x1e9413287e10f22 0x237607782948b47) (w 0x13bc3ec89c5160d 0x120c5b385430fb6 0x15f4293851503d2 0x183c2ef89191046)) (q (w 0x1f8410d87b70c16 0x1dec3ee826704ca 0x166a0f4c2fb0f22 0x154c338869f038a) (w 0x22ec19a84ff0492 0x1e943a587d70fbe 0x13943ed854509de 0x1f7413382650fc2))) (q (q (w 0x15fc29387910ef6 0x9943f081e90afa 0x15920f4c5a305f6 0xfbc0f444ff95f6) (w 0x23c39782650f22 0x1c4423283ee83d3 0x182c2fc82e50282 0x1e943f0823b0666)) (q (w 0x9943c885a30e5e 0xfbe0f482630e5e 0xbec2a1c28b0af9 0x9943f081e907de) (w 0x99c04787dc83d3 0x23e3bd879104c6 0xfbe1f3839f125d 0x1204083810b00be)))) (q (q (q (w 0x206c42c86850892 0x18042cb86531102 0xde43ea815105ca 0x1d2c3eb87b51536) (w 0x166e227872f0f6e 0x160a2d1c1411259 0x60c083810b00ae 0x162c496c141139a)) (q (w 0x16dc2cb81610422 0xcc415a82e50c02 0x1d2c3eb87b50666 0x50422787a50ef6) (w 0x1dec2cd87110b46 0x1741f7459b8e5e 0x112424081070216 0x6040c182e90d0a))) (q (q (w 0x203c2fc864d1102 0xfbe0a8860b0c26 0x17c174888d0d09 0x41c085858300ba) (w 0x1760a881810306 0x112424083d5086d 0x16f440788e10cba 0x192c46787dd00ba)) (q (w 0xad421d858b038e 0x1ed415988bb0572 0x4743bd874b0fae 0xf563d2815106f2) (w 0x20c2c5824b0145 0x1f5c3da818300ba 0x17611d81510e96 0x71c124863719ed))))) (q (q (q (q (w 0xe7c31086230b9a 0x1a14224848107ce 0x16f440788e10cba 0xfbc1ea833500ba) (w 0x2a6c1bc87d502a2 0x166c17e82ff0e22 0x1edc3a587d70f6a 0x113c39787a50ef6)) (q (w 0xbf41f38b3280bb 0xe7c224829f0902 0x164c32e8cc7066a 0x16fc40783ef11c2) (w 0x54440d89b50b7a 0x1ed454d83790faa 0x113c3db874b0fae 0x1a9466140a3856e))) (q (q (w 0x28c38882ff0282 0x7a402e86f1195a 0x1f843bd8791011e 0x347439787a504ca) (w 0x15f202ec7a50e5e 0x336c19e408f8a6e 0x17413287e1063e 0x199c2e2881a8147)) (q (w 0x113c6568c170902 0x99c3ee41e98faa 0x17468780a28493 0xc7c16a833c8147) (w 0x28c6878d1703d2 0x1e4413287e100ba 0x292a051c72f0faa 0x231a0f4c7d51942)))) (q (q (q (w 0xfcc49683ab06fe 0x22040af81610902 0xa7e0a085b70b2e 0x9943f0831f00b9) (w 0xde416b833c86f3 0x1f8402e80a303d2 0x7dc67d405d84ca 0x9c436848709b6)) (q (w 0x13c4279864d0fb2 0x1ed445d83310c16 0x1e940ce83010fae 0x28e2438c9a804f) (w 0x1f6c3ec84551649 0x15ba0f4c4f109e6 0x1f6c680852710ca 0x106450f42658fb2))) (q (q (w 0x7a401343798a4e 0x1e943b187d5033a 0x1743c8872f0fc2 0x7a62738a36804f) (w 0x1edc3ed88ef13ad 0xa7c30043d58926 0x50423382e7053f 0xa94044886e87df)) (q (w 0x6c40d98cad0d9e 0x1ed40c483ef0e22 0x1f543bd874b0fae 0x10de46d82a087e7) (w 0x121c2908bcd16c5 0x98c13387dd0b37 0x1f843bd83f3086e 0x1b3a1f9c4f30fb2)))))) (q (q (q (q (w 0x1bc460b8cad1a1a 0x1c442d1c1b10366 0x1f5c3da818907de 0x1f543f0877b0e96) (w 0x163c22f85728b6f 0x10c408384dd00aa 0x155c1518abd173e 0x208c2c986af10da)) (q (w 0x18042fe85f90ca6 0x12ac13184b305c6 0x1f5c3da84870b36 0x9c3c8877b0e96) (w 0x1d8c27987d90fc2 0x24ca325c7df00ba 0x17f425586a59046 0x99c48b82e30906))) (q (q (w 0x16dc32587dd189a 0x1f5401387910ef6 0x1743b184f30fb2 0x10c424244ab8fbe) (w 0x7240e784aa8c97 0x9c3c8877b07e6 0x21621f9c05d0ec6 0x12ae43686550b8a)) (q (w 0x99c692832d1955 0x6242558b750fba 0x1dec3a587d70f6a 0x2484150432d8faa) (w 0x166c5ba826310da 0x25142f848658fc2 0x1f746268267175a 0xcb43ef87e110ca)))) (q (q (q (w 0xfcc0fb82250446 0x1f5401387910ef6 0x1d8c27987d90fc2 0xfbc388432d80ba) (w 0x1f5c3da81890362 0x2ca1f7c7d50e96 0x2e7c367806704b2 0x21b4041808916ea)) (q (w 0x18042ca86530452 0x166c13182e30bfe 0x1f6c3c887e1090e 0x1d8c27987d909e2) (w 0x234083858c87e7 0x164c11482a70116 0x17fc2fe866f0b2a 0x99c48b82e3038a))) (w 0x1ed41f987dd189a 0x9c3c8877b0e96 0x1f7c02e876309e6 0x5c7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(19,1135012671697371222),(24,69521204522110359302250644),(27,14564114486),(31,8523143442064859005063),(32,693282995252667918627511648273),(35,6825840278565533507609),(46,102266796630102),(52,13624279181),(55,124256626532491),(58,16309346334),(60,1541626551262151097847801211600902),(71,1139547611231649980),(81,9187573055923462521006),(88,792729751416569992),(95,10551749296938616569873),(104,8486452634594785419411),(112,8458230325792717672424338740191258),(113,139104932995102),(114,1121528814003601438),(139,12215058583),(140,4464548965583463874585),(151,26599578080260235488075790),(159,123615100178952994481725446),(162,136905372827849),(164,616566985867709923645450584096),(166,14315123796898765725730),(210,702614870398582801),(214,9664208929),(226,23757373539),(227,1819509227992186914),(233,10847144907794660253702),(234,10847144912192706764806),(240,9187564044322335940742),(244,136905372786893),(250,128452205509049651562856456),(254,1342097980676988938),(290,8855301942176215605295),(292,1089918392783527987),(294,4612231017211802386520),(302,72542633510316360774828172),(306,940909692278124850247493140540),(309,1378133375436873746),(310,1378164161762451474),(311,1378164162030886930),(320,1425454),(321,1711436585663037537),(333,1378133375638200343),(335,3512503497834097114179123140350686492876857373),(369,2810231486031086783506547014552504187060797471),(405,309521584107519482296655028257),(406,623996740063656263393152008223),(411,8523265060698026549423),(429,1540294300385599510),(430,14794739153262386675778),(439,1468229558448218118),(441,111064164450439),(443,8486412110995305644166),(444,1121528813869506649),(446,16443097184),(450,1414163272303001631),(452,133606166700233),(453,127008761258150),(459,181424519471114),(473,133605830836370),(490,9187518981386617618518),(493,12470512451469814947858),(495,16242082003),(496,14228807826),(497,16242073746),(498,1121493071755526230),(503,32070891245104717479042151212531400735),(517,1585388571379564576),(535,106115490013344),(537,869298093920854161),(539,18136064262251954405982246),(547,127008761110663),(559,123315045737123898500644930),(560,15200662116067015270441),(562,139104530170013),(569,623985859804967667872587481233),(571,16913244316),(572,1094477526070509718),(575,1540294300385599558),(578,1621353595046060072),(580,16242229475),(581,124804368777350),(597,61357597468342459599937550),(602,299613227610234533880162254882),(603,3394570222326268510222),(605,511805451490984386646572047264784639655970),(606,13282160193960348811304),(623,309519165997517732023195992098),(624,124828527693248773672034402),(625,1639371844329504812),(634,213862528630830),(639,9187523495984113320089),(644,139104396050608),(653,127558852468871),(661,13872496542212319518776),(662,103366643802266),(664,1675405039932162132),(665,511805285337479959051515661745160391819330),(666,1675407239156768851),(668,1035927981665935530),(670,136905506832567),(672,13651113095329600725047),(673,139102986404019),(684,4464634531228745654297),(686,14564352151),(687,5050894460773731803735194545209366),(691,1585335794821431328),(704,3579082729849386254368),(705,14351864145614343323654),(706,1121528813870129327),(707,1558298802887548957),(708,163421989087055435124835434502),(709,1747451633954258978),(710,14942159955973048975366),(711,15089733908562725388294),(712,1842027226129039394),(713,3449143),(714,3481903),(715,3514655),(716,3547451),(717,1094501715997507744),(719,10551803348380549373969),(720,114857140314784724117061689),(721,337592179302766478863305867313629890871327),(722,1134992876326101023),(723,3481873),(727,3449113),(728,3514649),(729,3547417),(730,3416349),(731,41875712382706422839923247347398950943),(732,3547421),(733,309521584070535900715876286496),(737,1116998272918749241),(738,3547423),(739,277330306866276256178097160226),(740,1787984030600593442),(741,1805998429110075426),(742,14499591248083033849922),(743,1094504467326779566),(744,102816082608267),(745,14352026281799475060742),(747,222108865839150),(748,106115489857689),(749,2711851),(750,1364621477110235174),(751,3383607),(752,869298094524391520),(753,3547439),(755,3186995),(757,11326598117525976858630),(758,3350835),(759,240188176162094098593387642902),(761,126457260597382),(763,3547447),(764,3383611),(765,2810171),(769,136905506881729),(770,1427696060410953762),(772,80273610948643),(778,3547457),(779,3187043),(780,9150688575525725470932),(781,3187015),(782,14647165200672710262850),(783,3247018815225405685786),(784,14942313105852063088706),(785,15052993570294320398402),(786,129757540204718),(788,3318087),(790,3689727158897085054986),(791,34759864332708323501744142),(792,12953297049),(793,133603280773290),(794,13872496536165005320233),(797,3318097),(798,3187027),(799,33853944789819432706048034),(800,15838306347),(802,34760196396650438494257174),(803,1711502556964552764),(805,108807788350313756595970088),(806,3383643),(807,2842911),(809,3514715),(812,76472675500278829288685715),(813,80273610948675),(817,1711436585461579836),(818,80273610948709),(820,80273610948638),(821,1035908187906162790),(822,1089951383434608754),(829,1121523312620339286),(832,1080944184179867760),(833,702641815480746012),(834,1558296053571608607),(835,1116972981198831736),(836,657604719695413264),(837,3579060201952221806617),(838,1445753894462185570),(839,3416435),(840,3449203),(844,3394592767815082098710),(846,2454419176951518759556780346638370),(849,36573843403009611417452576),(850,1896143544348737592),(853,1414199006430904349),(854,10551929455767185514521),(856,1878069771338743868),(857,11806208973589243494429),(860,3394534208924291514394),(870,9187564043225710215321),(903,1896081970556502072),(927,139104932790456),(932,10551929453568162258973),(941,106115221422237),(944,4243192538101029683222),(947,139104932823228),(948,1666466560019677234),(949,16926990841650492131713038),(951,139104530170044),(991,134156727894237),(1020,1080990364070625377),(1030,16108011694),(1031,3383583),(1032,2629919),(1033,1445673074652561430),(1034,1292568831210160160),(1035,19647258394216945615585302),(1036,1117024659184681049),(1037,1288061931168718870),(1038,86447346525242053827764246),(1039,19647110820264355939139598),(1040,102816283074587),(1041,3449209),(1042,3088705),(1043,1445722008624889912),(1044,36574286156377732283760672),(1045,102261024088091),(1046,133606233923782),(1047,13557612559),(1048,2892063),(1049,3088695),(1050,309517654212968340240143351840),(1051,7121289990348647178270),(1052,131951059804190),(1053,247613398103517356856353030178),(1054,1933507),(1055,100615380738099),(1056,37783396492985340919332920),(1057,102816082608270),(1058,1094477526070378553),(1059,828762948495417479),(1060,11806425149669892284448),(1061,1441214007528063008),(1062,2482463),(1063,10551929455768729026591),(1064,86441775162645191313514527),(1065,94012136865822),(1066,828762948696744083),(1067,101167352135703),(1068,1288061931168718862),(1069,10551974495063806042126),(1070,1121531011081502914),(1071,139104060145757),(1072,11437526296992653131814),(1073,136355079839911),(1074,23021360642956320541170986793623051085391004483615),(1075,10551974489564368805902),(1076,19647258443765338347929626),(1077,1445688469694595114),(1078,12766061198457352708127),(1080,16980517096),(1081,1139547611231568050),(1082,139104396001482),(1083,19647258394216945615552526),(1084,37783211944482009621430304),(1085,1139513522008596634),(1086,80273610948694),(1087,1715935237420761138),(1088,3514721),(1089,2892097),(1090,1896046233139855382),(1091,309517654212945806846964482062),(1092,3121473),(1093,111612913737874),(1094,2842939),(1095,3416379),(1096,2580767),(1097,4612208481068501950493),(1098,1134987379708313724),(1099,864771402066083904),(1100,80273610948704),(1101,837749804301860922),(1102,36574286084320138514333728),(1103,2629943),(1104,1445686270402805782),(1105,1414228693312036890),(1106,2810167),(1107,1292563883072208918),(1108,3449175),(1109,2810143),(1110,26599578080260235488083990),(1111,3383639),(1112,3088727),(1113,1292563883072307222),(1114,1292563332980850710),(1115,100065961238662),(1116,819735405792378934),(1117,1116998272918667321),(1118,1040432131183337622),(1119,136351656386614),(1120,2892119),(1121,3416445),(1122,106115556360250),(1123,14315123807345938333762),(1124,2804242887868810346502),(1125,846779546028261515),(1126,1139516820946133145),(1127,1139547611231617208),(1128,846779546229497995),(1129,103366643826827),(1130,29319845722916825407553568),(1131,129755929600175),(1132,1085473625686343855),(1134,9002857885867223261337),(1135,136904768463032),(1136,3416411),(1137,2842967),(1138,103366643761299),(1139,133606166642866),(1140,9298280537558256320614),(1141,1558308699163516954),(1142,9298028305192797995054),(1143,1121524407836917846),(1144,247614305056154502556540813318),(1145,1121528813870170278),(1146,16108011715),(1147,1040432130981970062),(1148,1089997560506671187),(1149,1134992872366907451),(1150,8486340029205837258813),(1151,8929061886975671803965),(1152,15503745190),(1153,783706608773414958),(1154,85768349671451),(1155,102816149790859),(1156,103366643867818),(1157,842274297670213779),(1158,136351119515694),(1159,16912711773),(1160,16174678121),(1161,1396207697397170198),(1162,11806208971939372072977),(1164,3383667),(1165,14020610960294868123708),(1166,1715907196183052320),(1167,37783211921949166198521888),(1169,3039543),(1170,103366643761203),(1171,131951059804246),(1172,12550873242),(1173,96768768688267),(1175,2028448957264014187361744988487686),(1176,247607956756593337525648572422),(1178,13872496542762679066649),(1179,1135043453391888414),(1180,102816283836477),(1181,8892398124748299206850),(1182,139104530301116),(1183,4464580488031405129753),(1184,124526259304315772796862496),(1185,1116976274834137143),(1187,11585073224686030372890),(1188,14020088512500852293692),(1189,3121467),(1190,11806461178466844147744),(1191,139104396001450),(1192,102816149790862),(1193,139102985822269),(1194,139104597450972),(1195,1080947483117101080),(1196,131947905138705),(1197,864757652734271518),(1198,1116999922856960055),(1199,139100838338653),(1200,3579064712148986077210),(1201,11585073225236054728730),(1202,132506990731465),(1203,1090003058870198289),(1204,16175136817),(1205,3549775769273416100451804426534943),(1206,1693481561116835896),(1207,1139544860908855483),(1208,127555160899614),(1209,1080959577744744497),(1210,869298093920878737),(1211,1396207697464320022),(1212,9150449786876590481433),(1213,132506655146185),(1214,7084252354570109820987),(1215,1117025214578606280),(1216,1288047087694618638),(1217,16712007896),(1218,13872496542762007986201),(1219,9187577558973267247304),(1220,96218408665227),(1221,684627416971264024),(1222,12953452704),(1223,1080970025119252624),(1224,1094477526070542490),(1225,1441255788969852960),(1226,1950091627960090650),(1227,85767678812187),(1228,103916131205270),(1229,1094477526070411414),(1230,133605831123122),(1231,1400655221998616608),(1232,6715398548333900587023),(1233,1589839395724034140),(1234,1292581477406097430),(1235,1292586425544015904),(1236,29319845722898681519357974),(1237,10551929440923711389721),(1238,11585118260681431556122),(1239,1094498968359362743),(1240,133056142303399),(1241,101167351906451),(1242,3394534208372723671062),(1243,134156727935186),(1244,1292566082363932698),(1245,16926990841650492131688462),(1246,1139547611298758872),(1247,11806479192865420607517),(1248,136905372786864),(1249,132504104624303),(1250,136904701657289),(1251,126039482614154373628395546),(1252,931027632500050764523907579929),(1253,16443203754),(1254,10551803340134145040406),(1255,123617277192009961460531234),(1256,1558314197057093658),(1257,1562802403186245664),(1258,3579082729849385910298),(1260,4612172457769645342746),(1261,1099011914909311159),(1262,15167996043),(1263,138554573078698),(1264,3514711),(1265,8560117965864955469854),(1266,16926990841650492131721238),(1267,1121528813870399686),(1268,139104933011682),(1269,1544752266454679566),(1270,26599578134303431016497166),(1271,26599578080272879938953242),(1272,1094477526070411403),(1273,12987052816778924392473),(1274,134702725218458),(1275,9335174030110165246157),(1276,106114684551321),(1277,106115422724249),(1278,37782510927659966457446429),(1279,1121530462130856089),(1280,1950091627960090655),(1281,4243165515952637394966),(1282,1950088878576943126),(1283,1589788262728417294),(1284,1035929081647349934),(1285,1990851),(1286,16309346514),(1287,10551929453568162258970),(1288,950360688727310483),(1289,307044495029306091031447011394),(1290,27808503953930704642105370),(1291,10588976081698453446681),(1292,29319845722928921511723030),(1293,136905506881720),(1294,136905506963639),(1295,1121530463808970968),(1296,134156727894201),(1297,1121530463943147736),(1298,127008761045127),(1299,9150666051479267770566),(1300,34760011906673557629034522),(1301,37783211944479808718872593),(1302,106114683740217),(1303,869297544366366874),(1304,132506990280809),(1305,116561857282242),(1306,16175087821),(1307,136905372827879),(1308,101167352135815),(1309,1121530462130938039),(1310,616566985867709920896671514656),(1311,14228807831),(1312,134156727894228),(1313,36272091640008663909163026),(1314,1441249191900184608),(1315,36573843362462369216593952),(1316,72846488039968136470396960),(1318,20106601840634950078078412002041085958),(1319,1139540462862344379),(1320,215421213946507966181938552846),(1321,7545972555182002948031948809470034),(1322,7707625169460437396075983185444930),(1323,73450582271619498403921946),(1324,4612208495363965468698),(1325,36574249208858482286215193),(1326,106115489857593),(1327,157786093273114),(1328,12765673883391505096730),(1329,114860719424487788795879453),(1330,1292568831210225696),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1334,101167351095319),(1335,134156727935154),(1336,36573216146123571549315086),(1337,12617969311018800898073),(1338,849303339624973870246088081440),(1339,277331515718236839119298248748),(1340,30831261152755906758393862),(1341,916178996508921049908308009042),(1342,7626953570371634206016490371997718),(1343,10551929440373620023313),(1344,86749319432977109074837529),(1345,4021727996733640753158),(1346,1288114707726852118),(1347,10552235715936553009183),(1348,136903694680181),(1349,13556883499),(1350,1558314196050108445),(1351,16980517084),(1352,4280162592940008030282),(1353,133606166700245),(1354,12886081569),(1355,29319845722916825340444701),(1356,931039717331005828323848421448),(1357,1139532215182966941),(1358,9335115460773275992221),(1359,916151800326586246175534833719),(1360,16107307038),(1361,1558296054108479517),(1362,100067235995702),(1363,116009685147786),(1364,139104865886425),(1365,134702792401050),(1366,30831298194890333564239938),(1367,1085473625686147217),(1368,13652184952592550117426),(1369,14564352146),(1370,122106119917491674992148514),(1371,6973711533054597242934),(1372,1441249191900151840),(1373,132506721984657),(1374,133606502359242),(1375,139104530219186),(1376,819734304602726454),(1377,122105972343539085047332898),(1379,114859759342610675168288800),(1380,1085473625417711761),(1381,1445708812874612768),(1382,29319845722916825407619104),(1383,2068969201561778894192116961984518),(1384,75264598474125007253782681),(1385,1139516821147566234),(1386,1693481565412073560),(1387,12550750362),(1388,100067437764751),(1389,846779545692643467),(1390,103366643654795),(1391,1855518784363036704),(1392,1135039062660972746),(1393,2028404383261169895528399909265414),(1394,1094477526137757862),(1395,76473449966252761090031648),(1396,1135039062661112010),(1397,139104932995303),(1398,1044962122311057582),(1399,1139544862318362829),(1400,12282282134),(1401,136905573728345),(1402,12064621030353373036610),(1404,37782510927659966658904096),(1405,1121515617918664857),(1406,106115221397657),(1407,129755929501835),(1408,1121502421899804825),(1409,136905372786904),(1410,136905372664009),(1412,1121523865061171353),(1413,11806479192865622130720),(1414,11806479192865622065184),(1415,139104932921527),(1416,139104597278907),(1417,139104932823227),(1418,136905573990583),(1419,136903694917815),(1420,103366643867802),(1421,102816619405466),(1422,16980516969),(1423,846779546028163211),(1424,227062774988882),(1425,136905506881719),(1427,10551785325185745502233),(1428,1094478076094898330),(1429,136905506832571),(1430,25942769225122153478127861994331950864809295323162),(1431,8966153550553824026798),(1432,2332729673507802039258933757231136),(1434,136903694917816),(1435,1080963972637048849),(1436,136905573990553),(1437,63475320946320323218677814),(1438,1085491769238945986),(1439,16106512414),(1440,16443203738),(1441,103375185313602399407587400),(1442,16980345037),(1443,1292601818035249181),(1444,121509726724252),(1445,93696068076206599713513494),(1446,10551929453568162258958),(1447,869298094524833937),(1448,36272091640008665385730114),(1449,1121502422705086617),(1450,4612122915974116933661),(1451,127006881923177),(1452,9150404751430072582169),(1453,517249969341432039186687935647780430217282),(1454,8486322025257252274310),(1455,1139543211440177346),(1456,571996609764109550677930729494),(1458,102816284008602),(1459,16980517040),(1460,1540340479873966102),(1461,873792346357121158),(1462,134702523932838),(1463,19647073926779507122053142),(1464,337788664958500870),(1465,75264524642109967362801817),(1466,133606166577322),(1467,14020088505352482938909),(1469,207993875130454222513822056454),(1470,131953610326070),(1471,102816283836555),(1472,100617059221639),(1473,37781330205425513064038426),(1474,96768768688273),(1475,14942159955973921529862),(1476,3579064702804949336093),(1477,14905419607257471377442),(1478,8523305598591694094478),(1479,873796744135131270),(1480,133605831155925),(1481,1085497264313819279),(1482,1896081971361939512),(1483,139104597278899),(1484,102816082509963),(1485,1040432681274695830),(1486,8523413684433464967302),(1487,1017924578943811722),(1488,127008157278374),(1489,130306960687260),(1490,1139544860371943580),(1491,136904768422067),(1492,136901546647641),(1493,13557383277),(1494,11437499272096421175334),(1495,19647258430258388293517350),(1496,1098993769745629280),(1497,20771215883096574528309364107185029154),(1498,12617969311018801094687),(1499,10201538649),(1500,139104126099486),(1501,12987070831177165439005),(1502,131954280759343),(1503,136905574211810),(1504,26296202859679909463449614),(1505,702614872546091038),(1506,8929021365024385925136),(1507,34760196396650438494257178),(1508,7158183480145401471146),(1509,824256599484997767),(1510,133605830893746),(1511,36574286124867380446691360),(1512,133606166544550),(1513,1080969473349656640),(1514,12550873258),(1515,127008760971335),(1516,14832787602),(1517,138548934877277),(1518,1080966174814773306),(1519,102265051127866),(1520,1135007168165814326),(1521,1089950282312196193),(1522,1090003060883603553),(1523,846779544618786955),(1524,106115422945440),(1525,12550873263),(1526,56825417187140972093505674),(1527,6936818042163634061455),(1528,124258371461295),(1529,9002956969457071571008),(1530,106115422871712),(1531,1040428282691043463),(1532,96768768532615),(1533,7158142941701373878410),(1534,58639691477384140665700490),(1535,100616522227742),(1536,131957033582809),(1537,1121530463741853880),(1538,16443203723),(1539,80274080784414),(1540,1139516821147680944),(1541,139104597409979),(1542,139104932954299),(1543,9150404799260976144438),(1544,139104597450940),(1545,1121523865061171383),(1546,37783211921949165929889821),(1547,16644243545),(1548,1932097572630626336),(1549,37783212025555599678210098),(1550,1089954680358510679),(1551,96768768655499),(1552,130301792723082),(1553,76472675504782428916056208),(1554,15503081502),(1555,7651246110),(1556,106394622530856391981580320),(1557,58639839069350577686372486),(1558,73450213354782114100519065),(1559,1139545409590984898),(1560,75263159416379038799962248),(1561,14564303000),(1562,139101174423728),(1563,106115490046128),(1564,96768767614991),(1565,103916198355094),(1566,1117024664487215270),(1567,1062973769357050027),(1568,96217066496030),(1569,1121523862913605782),(1570,133603012305062),(1571,1540294300922478614),(1572,1540364119910842390),(1573,1134973634403524694),(1574,1135040155125456982),(1575,1085488469361262656),(1576,846779546095443998),(1577,85772310077578),(1578,846779546229465235),(1579,1139543211641413819),(1580,1896150141418405944),(1581,3914970574575776663767414210813974),(1582,1089956880120168541),(1583,7121289990348647784615),(1584,914334090999971996),(1585,12618090908758831259673),(1586,873801694353686703),(1587,1089995916138832007),(1588,1040456322049695886),(1589,133056746537130),(1590,56524071293057988377526302),(1591,114857140314817161924935740),(1592,126039704146252481790967868),(1593,1085463728873414798),(1594,102816619511962),(1595,788223404419457159),(1596,1094478076094898346),(1597,7708187234437712904646561622360096),(1598,896317493198766215),(1599,1094477526137757831),(1600,102816686727318),(1601,842274297670328455),(1602,12618117945200002408470),(1603,101167351849095),(1604,824254950485901447),(1605,846779546565165203),(1606,102816686727334),(1607,1040432681274720431),(1608,68725718106141),(1609,15435964446),(1610,11437499272096421175318),(1611,139100771729562),(1612,8966135536155247394970),(1613,9187564043226314096814),(1614,309521584070553915114385702944),(1615,101167352037523),(1616,139104932995265),(1617,1139547611231748280),(1618,1139516821147631786),(1619,1035908187906162735),(1620,1139544861982597307),(1621,450656116654115985719034109966),(1622,100065758928919),(1623,136354877866031),(1624,702641815480746077),(1625,10469466139),(1626,837755296490446875),(1627,102264782405655),(1628,79167052046361),(1629,139101174431904),(1630,13087752347),(1631,11806780977473848311855),(1632,11437373169657520111647),(1634,139104530219195),(1636,842274297670189191),(1637,138554573168781),(1638,134703195054263),(1639,710595718614070529746301829142),(1640,9187564043224166629529),(1641,15435825199),(1642,1099011913835569335),(1643,1819515829424324652),(1644,19647110815760756311769105),(1646,138554573078571),(1647,7158142941151349629062),(1648,1711436585662906445),(1649,828762947891437703),(1650,1040432681274515591),(1651,103366643630227),(1652,123617129618052973334986786),(1653,6899789433930282745942),(1654,846779546229514387),(1655,1715907196183052336),(1656,65288783485255803557019783),(1658,788210208736329814),(1660,37783211944467164335374368),(1661,2535578529251983184164326329368607),(1662,15435964502),(1663,133605897412694),(1664,1121530463808970936),(1665,1711436585126076476),(1666,1085494519024451751),(1667,124258371362955),(1668,15839371434),(1669,16174915754),(1672,96768768655375),(1673,1072109273213833035960054702106),(1674,11437274089915626496022),(1676,12953452577),(1677,18136064199188363872485390),(1679,2535541386818199163512727183556639),(1681,963137299869344482792256454666),(1682,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075881,get4 s2075881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c14e81511a35 0x1e443f083ef05c6 0x1743b187d5004e 0x1cbc19682bf0de2) (w 0x349214ec77b0fbe 0x12ac3888b750492 0x1f5c3da81890362 0x280432a42498e96)) (q (w 0x166c5ba826310da 0x118c2b842e38fc2 0x306c48c84e30d5e 0x1f746268a9f04ce) (w 0x19fc0e2824905c6 0x8940fc8ce90ce2 0xafc378829d03ee 0x1dec3a587d7065a))) (q (q (w 0x1f5439780270f22 0x13cc3ec84f10fc2 0x7e63ef805d0ec6 0x1f543f081890b45) (w 0xa762ee82288493 0x1bc465681971375 0xe2c1b58a93185a 0x1dec3db829d0392)) (q (w 0x121c51a87d50e5e 0x13c43ed84f30fb2 0x19c10342e384c6 0x1b3c43282590166) (w 0xb8c0418089044e 0x1f6c3ea877b0b36 0x92427987d909e2 0x1f840fc83050e22)))) (q (q (q (w 0x1743b180270e5e 0x192c2a9432d8f22 0x2a7c48c869f0aaa 0x16443388679038a) (w 0xc0c279874b0fae 0x24421c5cc4d0fc2 0x1a7c367855304b2 0xa8414e85df0112)) (q (w 0x3134133838b0396 0x1dec3c8832d0fba 0x1f6c3ea872f004e 0x1f7c02e876309e2) (w 0x141457641cb83f2 0x72a14ec4870b9e 0x1c4412482fb14ba 0x1cbc3f081f9060a))) (q (q (w 0x1b3a0e5c791004e 0xacc0cd833b04b2 0x1f845ba88650956 0x41c0858a78865b) (w 0x165c3478187153e 0x1d2c3da85f50be2 0x42c15e893087e7 0xfcc1538bad020e)) (q (w 0xb8416f832d0fba 0x7dc112822303f6 0xc0c38882490396 0x1ed40fc82fb060a) (w 0x1dec3c8874b0fae 0x1f5439780270fc2 0x13cc3ec84f10fb6 0x72e3ef805d0ec6))))) (q (q (q (q (w 0x16dc0fcc3050e21 0xcea15ec7e10492 0x98c21b82fb050a 0x1e443bd82bd0b36) (w 0x1d8c27987d9004e 0x7e41f742bd80ba 0x7e63f0877b0492 0x7e42cd82870675)) (q (w 0xaf415982bf0de2 0x1f64013877b0f22 0x1f7c02e876309e6 0x177c230838a8493) (w 0x87c10e8bad086e 0xaf63ee8267189a 0xafc37881f90685 0x87c12482bd0566))) (q (q (w 0x1f7c0e5823b043a 0x1cbc01387910ef6 0x72e02e87630faa 0x1f741338d1f0fc1) (w 0x66c3bd87d90146 0x13cc4778abb0d9e 0x7e63b184f10fb6 0x1a3c33885271561)) (q (w 0xacc2de85911a02 0x1bc465588670576 0x22417d830316a6 0x66c69287110ec6) (w 0x99c3ea8abb0d9e 0x1dec3ec80a30fba 0x1ed43eb874b0fc2 0x1f6c0e588ef03f2)))) (q (q (q (w 0x1d8c3c884f109e6 0x1f54397802700ba 0x72e0838d22804f 0x15c20fcc2d7067d) (w 0x13cc3ec424988aa 0xaf627887da8577 0xb7e2c586170389 0xb8602e84f30ec5)) (q (w 0x1f6c196c4e50b9d 0x9c02e876309e2 0x2ebc10e84368677 0x1e4419d87dd04ce) (w 0xe2e02e87630ef6 0xcba1f7c33b0fb1 0x99c10f822310d6 0x1e441c583ef0fba))) (q (q (w 0x1f6402e87630ef6 0xe2e17087a51176 0x1f642788aeb0fb5 0x145429a851887e7) (w 0x164430b869b038a 0x1d8a21bc2b50b16 0x1186013805d07e6 0xe2a231c48713d1)) (q (w 0xfba1c5c2e108c2 0xfbe02e876309e6 0x11bc54d84c10c31 0x1f6c272857f0af6) (w 0xfbc230c7b709e2 0x1743b184f30fb2 0xbfc38882fb004e 0xe2e3d287910716)))))) (q (q (q (q (q (w 0xe2c1f7c4f307e5 0xe2e013805d0ec6 0x258a237c32108c1 0x1cbc4cb8189053e) (w 0x15ec227828f067e 0x11bc388831f0afe 0xcec3ed87dd09ca 0x1d2c3eb87b509e2)) (q (w 0x1743b1877b0f22 0x1f643ea838b004e 0xa7e02e876309e6 0x174237c4f10ec5) (w 0x9c14f8ca10fb6 0x22c2c6429f8716 0x12841e1438b811a 0xe64036c20700da))) (q (q (w 0x186423a8d0b146a 0x13942bf857b080e 0x13c419d84610fb6 0xbec013805d0ec6) (w 0xa7e17087d9053e 0x1743b182e107e5 0x1cba013c027053e 0x5444e3405d995a)) (q (w 0xb863c8829f88aa 0x183417082630709 0x674198860b0bf2 0x1cbc3c887d50602) (w 0x2f3415642e18fc2 0x1cbc0ce8cf88677 0xc043ea82e1189a 0xb863ef87910fc2)))) (q (q (q (w 0xccc3068275053d 0x33ec0fb82350476 0x1e4418087d70f6a 0xe1601387d5033a) (w 0x2e6c47b811319bd 0x33fc2778a570fb2 0x9c18087b7070a 0x143c4b5815108aa)) (q (w 0x1cbc3c887d5033a 0x1f7c16286f10566 0x8942558b74870b 0x33ec27987d903ee) (w 0x1e443eb87b509e2 0x1cbc1c28763033a 0xb8617087e10faa 0x327435b823b1a25))) (q (q (w 0xc0422a81511292 0x1f743c887d5033a 0x87464e43858fbe 0x674180845519f6) (w 0x1ed41c2876309e2 0x1f7c3c887d50fae 0x1f84170872f0fba 0x544451829e85c3)) (q (w 0xea41f88b50870b 0xdfc46185730ae2 0xc041998af90c1a 0x230c48d43f188aa) (w 0x12ae13a8a0887e7 0x18c04380c31191 0x1a142b982e50752 0x54467d88591036))))) (q (q (q (q (w 0x17e432688c308aa 0x1b3c305860d101e 0x1ed411d82570666 0xc043ea874b0fae) (w 0x30e27b87910fc2 0x1adc4368bab0ae5 0x33ec68981f70caa 0x1f5c3da845502a2)) (q (w 0x1f8406183010faa 0x1cbc27b87630f22 0x9c16682e08187 0x2e6c07b881a8a6b) (w 0x9c3c884ef0fb2 0x182c2d1c80f0b37 0x1e443f083010666 0x1abc27d8d028b6f))) (q (q (w 0x1f5429a85b70b46 0x1d8c3c887e10602 0x30e39780c30fb6 0x2e6c1558c1f17f5) (w 0xb3401344fb83b2 0x14d629a87a48b47 0x230c29a84f304c9 0xc0411d83330c1a)) (q (w 0x30c17087910fc2 0x13cc1f242658f4a 0x1e9406182e104ca 0x30e3d280c309e2) (w 0x1cba132c28b1805 0x1e9406182e1833a 0xb2c37840c38faa 0x1f7c0138791008e)))) (q (q (q (w 0x29b417240478e5e 0x182c40785f91036 0x24f21f2c1510666 0x1e441f284e505f6) (w 0xf943c84535804e 0x8ac4a745b7804e 0xa2c64782ab0912 0x14d42db82fb0af6)) (q (w 0x9c272850b0476 0x15ea29ac72f008e 0x28fa2dbc28f051a 0x14fc29182ad07f6) (w 0x2b0c19a45dd84ea 0x192e60f8bfc8bff 0x30c3d285350fb5 0x106454b87108a6b))) (q (q (w 0x13142b1844f1536 0x8ec5878545151e 0x2d9c01387910f6e 0x1f5429a87db0b46) (w 0x21f229ac0c30f4a 0x11c3d246718222 0x23dc6438cf4808f 0x16f444782e903ee)) (q (w 0x98c06a859b02a2 0x1f645cd8c8f0e5e 0x166e013879109de 0x1d8c29a80470ec6) (w 0x23c1c68a9a808f 0x166a047c8cf1946 0x1d8c29a80470b46 0x14d627285b6808f))))))) (q (q (q (q (q (q (w 0x12ac013459b857a 0x122461f894e8957 0x13942cd821b0956 0x2afa255c0470186) (w 0x112a2cdc48704ea 0x17e432682e70c82 0x1c4417f83330c16 0x113c3db8a9b132e)) (q (w 0x13943d2823b12ca 0x30c3c88a8f16ce 0x11e02382bd0956 0x2d9a255c40b0afd) (w 0x259454e45a38476 0xb8617087d48c83 0xaaa023c7a5008e 0x1d8a33cc287051a))) (q (q (w 0x269c2cf467f87de 0x86403c486588aa 0x3e407e83af00b2 0x27340b082e70ae6) (w 0x17142dc85991186 0x50418286670cbe 0x12fc12a8a0880b3 0x21843c2407985a2)) (q (w 0xae43c140fd8f5e 0x185446a8331049e 0x2352435c4810cce 0xae4383486d8482) (w 0x17ae2f5826e90df 0xd6c02d814b010e 0x43c5078b4d054e 0x1d143d087290eea)))) (q (q (q (w 0x22bc33385f70b8a 0x115440548a38cba 0x230c48d886a91b7 0x339a435c4810cbe) (w 0x21ae45c886b05f6 0x2d3419882fb18a1 0x241c041886b0572 0x199c2e28615013a)) (q (w 0x2d343ba486b8902 0x199c2e2886b0e52 0x2502435c0830902 0x2d345e0880f04c6) (w 0x115443549118572 0x245e259897090d7 0xae419a8557049e 0x1e24488873c849f))) (q (q (w 0x21ae041886b0f66 0x203c488c65d0acd 0x1cec490cb4d1237 0x22e2496c80b0f0e) (w 0x27462088951242 0x24b4435815702aa 0x30840bd486b8106 0x13742b982fb1267)) (q (w 0x1a1c40180eb0a16 0x241c04e8455079a 0x25040aa86869283 0x16f44618907013a) (w 0x22fc405873b169a 0x2544041886b0846 0x1e12435c1bb0312 0x2cc417a894184f2))))) (q (q (q (q (w 0x115443684f305f6 0x25163a087770eea 0x25ae30988810acd 0x1ca24a6c2411299) (w 0x25c64b5894d1242 0x115409d8a070901 0x2244b88725128a 0x2b2c4a649458e4a)) (q (w 0x25c4044872908aa 0x29424a2c94512e3 0x265e12082b90112 0x25143d987890e7a) (w 0x1cec044892c928b 0xad45d94945928a 0x43c40f8877078e 0x1cec120808913af))) (q (q (w 0x1fd43aa87b11016 0x108420d88bf0f9a 0x21ac14089450846 0xf5c28b486b8312) (w 0x235417d852c93d3 0x24c2500c23b08aa 0xcd40c182c3010a 0xc241ec86150b8a)) (q (w 0x120446a89d50cce 0x55445c801908aa 0x1c94500813b02ae 0x1dfc3a087770eea) (w 0x25ac19a4a018476 0x12cc31a496b8572 0x1eac2ea84af03a6 0x52c1b6849f0b1a)))) (q (q (q (w 0x283c20a8085010e 0x22bc41181c9169a 0x197433088a30b8a 0x43c22a84810cce) (w 0x25ac3a287a10e52 0x86c11d82dd1402 0x2ed4220848083a7 0x203c4578881141e)) (q (w 0xae419a860b0c26 0x18d63d987890e7a 0x53c0a5810d1261 0xcd40c181850586) (w 0x199c18486150b8a 0x22422a848110da 0x1ddc3ba872510db 0xa044b8877f0e82))) (q (q (w 0x74e11d863503a6 0xad4451cb87038d 0x171419a896b941e 0x235433383090c2a) (w 0x24b404384550902 0x1ec440587870e76 0x74c3e687f50eaa 0x52c50a41d38476)) (q (w 0xf1c31188f10b1e 0x275c042808708aa 0x1d543d8880b0e76 0x106c45f87cd0fea) (w 0x8ec0e984230842 0x21ae0dd818910d6 0x246c0c280f71901 0x28060e482289237)))))) (q (q (q (q (q (w 0x3dc17b82af03ee 0x60c0c282fb0276 0x18542f185c50666 0x241e4838c6c940f) (w 0x28562798b31184d 0x1cac22a89070502 0x25441404a3f8e42 0x28fc48d80830112)) (q (w 0x3c0eb864a9237 0x7fc0ab8c748c97 0x192c525c895147f 0x2d0c24d851894a3) (w 0xf5c1ad847f0536 0x231c299861b0bce 0x1434259855708a2 0xf3440283cb074e))) (q (q (w 0x199c34a86a90902 0x2241208a070c92 0x202c39e8a510502 0x246c3e887f70f66) (w 0x2b6a14dc90b05ba 0xd6c336491b83fe 0x8ac15780f70226 0x242c17a82f704fe)) (q (w 0x9fc0eb866c94a3 0x3dc1eb82ad055e 0x294409d81810892 0x246c636890b08aa) (w 0x1714457864d062e 0x292c2b386670cba 0x2ad2525c90b108e 0x2cc46124a518586)))) (q (q (q (w 0x1c8422a8a1494af 0x292c12d4a158e56 0x28fc343429b8536 0x18b252ec64b1497) (w 0xf5c222844900c2 0xf1c28584dd16b6 0x108422a83cd1006 0x108c3fa87cd0836)) (q (w 0x281c53cc6b70caa 0x297414082410112 0x292a52ec4230e76 0x297412d890b108e) (w 0xa6c21187b11016 0x6240dd886b1216 0x29762b584809497 0x197454bc5550662))) (q (q (w 0x16fc40788230c16 0x182c34f8a96953b 0x2a5e2fa85df1102 0x2a7e5a68c391981) (w 0xbec2f485bb04dd 0x98c06382f50012 0xa8c09d805b0046 0x43c5a68a0f1982)) (q (w 0xae454e8a970d7e 0x1b2c0c482dd0d8a 0x108c36486dd0d82 0x28fe51f86889563) (w 0x1b6413f84870765 0x115427986d51662 0x1b0c55ac6c10d96 0x242c4238a3e8d87))))) (q (q (q (q (w 0x242c0c481bb0d86 0x1b7436d84231562 0x92c41d46c39496 0x1f344eb83c7048e) (w 0x28fe3aa89d78fea 0x182c494880f150d 0x292e159823b066a 0x21ac558cab10db5)) (q (w 0x2b0e04e823890d7 0x1b0e36182cb10d5 0x148c435c3d11519 0x197432682f50522) (w 0x2b1613c84670902 0x584086810915c5 0x2b1409d81830302 0x16e446189490f0a))) (q (q (w 0x1204333865f0b8a 0x1c94233830b16aa 0x1dfc3a087770e0e 0x2b2e21182b90586) (w 0xc2c56285bb0f09 0x7244214ac58e0e 0x2d34660808315b7 0x108c54b8a9d158a)) (q (w 0x27f43808707150e 0x2a1e2118acb153a 0x140c11d850d1009 0x182c2ab83350966) (w 0x6042df880f1046 0xae408781430a07 0x2b163c4871f0e7a 0x1d22543c423150e)))) (q (q (q (w 0x2b2e24086670b8a 0x2b8e40584670f0e 0x1ac257bc09912a1 0xccc401860d09be) (w 0x1d543e6823b04ae 0x137c57b86c289bf 0xc2c2338787056a 0x2b8c20d84211016)) (q (w 0x6bc543871d0e76 0x1d2226fc1890d86 0x137c4df860b101e 0x202c38e87870e76) (w 0x1b0c0d78189150e 0x108c2338aca89bf 0x1ecc3d8870b0eea 0xfcc3c146b18e52))) (q (q (w 0x120411d82430cbe 0x1c1c233830b16aa 0x89c0c243f38846 0x43c54e8a971982) (w 0xfce21183f30572 0x1c9438082b913f9 0x2b141f9c42307e6 0x4f41c54a878846)) (q (w 0x2e2c2e28b4d141e 0x119c5aa84810cce 0x18841d48572958b 0x182c1998ae39716) (w 0x1d242de880f1186 0xc2c56284210836 0x1c743c3873b08ce 0x1f343fa87551016)))))))) (q (q (q (q (q (q (q (w 0x1ac426f8281150e 0x137e36181af0312 0x31cc38b84ef0e31 0x1a0c0ff809111ee) (w 0x2bde1388b64958b 0x20c15682f10469 0x4ec0c0818301ee 0x199c2e28af7120e)) (q (w 0x119c5aa84810476 0x241e423890b158a 0xbcc17d890f11a9 0x24411a823b04e2) (w 0x108c483889503fe 0x2a12483c8471216 0xbe44078ac581ee 0xccc138860b055a))) (q (q (w 0x7fc04882350476 0x1c7439d86870616 0x242c42389071016 0x2cbc6828c98920f) (w 0x1c6c38c827f15ca 0xa0446a89490486 0x2b9417d8b1895cb 0x243c240865f1186)) (q (w 0x9fc5e3871a95cb 0x17140c080f7055a 0x243c57bc4810cce 0x24c2583c4230276) (w 0x5fc20982c30192 0x22bc19a808b011a 0x19741848615140e 0x120457b88d50cce)))) (q (q (q (w 0x1c0c38a870d0846 0x2c1c572823b121e 0x108c48382810e02 0x1d4c3f9893095cb) (w 0x4f41e8834b0a46 0x604209808b011a 0xbd407b8291030a 0x8143344af7855a)) (q (w 0xab417c8af70226 0x2e2a57bc90b04e2 0x1fcc3e48b078b1a 0x424156827f0ea6) (w 0x604045808d01ee 0x2bdc09d8a150306 0x171445788c31292 0x8f4333865d0cbe))) (q (q (w 0xc2c5aa8481047e 0x241c1408ae508ce 0xf4466a4ae58846 0x23409e8b0695ef) (w 0x6140c088d50116 0xab417a80f705f6 0x120433385c504e2 0x1d5c3fb87d10502)) (q (w 0x241c487873d0e3e 0x2022583cae50846 0x3dc156827f178e 0x120433385c50302) (w 0x2c1c09d890f164b 0x2b962118ae50e7a 0xbe40898205002d 0x1f3c4858b07855a))))) (q (q (q (q (w 0x6240d78ae504e2 0x6044e385bc965f 0x4ec13f82ad01ee 0x2d4e11081829667) (w 0x195430a85c50666 0x2ccc40383d7151a 0x119c1858b2f0276 0x2b94405871d0e76)) (q (w 0x6bc0c489070502 0x25241e88bf2920f 0x3dc14882fb0826 0x2cbe3d982ad05ea) (w 0xc340f8849505bd 0x25242aa85150aa2 0x98c13f87af0a52 0x197448c87450f52))) (q (q (w 0x1984411865f1186 0x2cba16fc4670902 0x171416f82ad158a 0x230c32e88af0cce) (w 0x119c21184810cbe 0x1ca43d887b30e16 0x6bc0c484df120e 0x292c54f42df8d86)) (q (w 0x2a5c1f987070e0a 0x108c4fe8701153a 0x33521f9c2cb0566 0x149c29487af10d6) (w 0x198432688230aaa 0x1ac423384810cba 0xacc1f987290e16 0x4ec49443f38846)))) (q (q (q (w 0xacc0878503092b 0x1e2226fc7b30846 0xfcc39e84df0596 0xb2c3a4878687e7) (w 0x1cec4df860b101e 0xfcc3d8880b0e3a 0x1b0c0d782df0566 0xf445da42df8312)) (q (w 0x182c29388af0a46 0x16ec198889d0fd2 0xfce39882f505f6 0x324184824b1261) (w 0x283c5da8331066a 0x21c2cb89e10c16 0x2f042fa85df010a 0x1f8c1f982630546))) (q (q (w 0x1cc408787b90e9a 0x724421890c89bf 0x2d3466080830112 0xcc4305880f0bbe) (w 0x228a358c2f505f6 0xcc419a83090496 0x21c2cb860b141e 0xa8c5e085f50bbe)) (q (w 0x43c3dc874d0fc6 0x1ac426f46c38e62 0x1fb436182630e62 0x27411b44df8fd6) (w 0xcd40e482810476 0x164c3058cc1129a 0x283c44c85bf101e 0x137c09d815702aa)))))) (q (q (q (q (q (w 0x1cc43f5877d0b86 0xc5c17a44df8f4e 0x1b0e48c89e88d63 0xccc1d682130d39) (w 0xeb630586af0ade 0x22428b8a070d29 0x1d9429483d70482 0x31fc42382630fd2)) (q (w 0x22641658113055a 0x137c58d815702aa 0x1fac3d381890e62 0x1a7616f86d10fda) (w 0x14a41eb887f1291 0x1c16131827f0fd2 0x252234ec69d0375 0x109c137862308d6))) (q (q (w 0x241f985e9083a 0x4ec09e813f04c6 0x3304151805b0046 0x177c4618b4d141e) (w 0x26fc305860d101e 0xb743be85c3021e 0x1fac3dc874d0fc6 0x1e9c389830b0e62)) (q (w 0x1eec58340098fda 0x28c42a8413d9216 0x137425d83ad0fce 0x15bc161823b08d2) (w 0x1abc4df83330ae2 0x14a4361860b0d3e 0x4fe131827f0fd2 0x1ee43a687e3027a)))) (q (q (q (w 0x1fb43d387130616 0x271c3f4413d8596 0x230c4878949075b 0xab407b81810b7a) (w 0x4fc1f9c13b0fda 0xc2c3dc874d0fc6 0x2dea09fc7ed0e26 0x5840af852f00ae)) (q (w 0x18342da830b123e 0x1d3408e890f137e 0x1c4c3f6813b0f72 0x6040c1810d0212) (w 0xacc4df860b101e 0x2409e813b027e 0x1a740d787130e62 0xb7c3d387eb0fda))) (q (q (w 0x230c63d40578312 0xb7e407865d0b7a 0x10761a3834b082d 0x31e0e180c70bd5) (w 0xf0a213c2010501 0x20c234c8af16d2 0x11ae19988770c16 0x131c2f4c09d17ed)) (q (w 0x17ae11d850b12e6 0x17ac235810f006d 0x10ec1b083bb002e 0x1a4033807f0832) (w 0xbdc0bd85630ac2 0xc5c077828b04ee 0x62402b81af0d62 0x11ae1b683c280cf))))) (q (q (q (q (w 0xdb420a88af1221 0x106449080830786 0xa2c0bd856300d2 0x6bc02b818901de) (w 0x19c358810f05f6 0x1a6145856280cf 0x1ac403385eb806e 0xf1c311406780ae)) (q (w 0xa0234ec4210836 0x72411d821f0466 0x117c67086228d87 0x159a22fc4210836) (w 0xa2c2b1886b8832 0x4ec507880f0cba 0x92c19a487f8312 0x13e453b424b856a))) (q (q (w 0x108420d848f113b 0x2744240856d073e 0x149c451cac708aa 0x59443f8295120f) (w 0x16f446188e102ce 0x1074407865d0c16 0x4ec50785bf1152 0x29da43fc10f0312)) (q (w 0x230c224856d07a6 0xf1c1e583cd11c2 0x243622a81810b7a 0x1e04488c4f30501) (w 0x243418482de9243 0x145a486c4550302 0x188c34885ed04d6 0x1124210841b0ca2)))) (q (q (q (w 0xdac1eb839d13aa 0x13429d85470f0a 0x243407b8109026e 0x115401b85630a4e) (w 0x1ddc36288b9001e 0x5540b2887f0efe 0xb74033813b02ae 0x13602b81af0312)) (q (w 0x19e39b80751925 0x9ae20c8a1510a5 0x158c1eb841913a9 0x17b613c828b0e72) (w 0x92c2b889cf08bd 0x195432686150d5e 0x1ce41eb89d50892 0x17b414a85270a76))) (q (q (w 0x4ec0b2816708aa 0x1ccc39587210312 0x17b639281af0d7e 0xbd4145826b0ac5) (w 0xb742f6831705ee 0x13602680570312 0x9ae08788b3141d 0x10741eb8b511145)) (q (w 0x22a4305865d0892 0x203c1e388e11186 0x43c50785bd0b7e 0x17b622a841b0842) (w 0x13602b82d90099 0xc3a43fc41911a9 0x2bd41b746058c0a 0xf2c228849f1147))))))) (q (q (q (q (q (q (w 0x2bec2408415073a 0x3c03488b38832 0x1f4413182a70032 0x22a42c9810f0fee) (w 0x283c407865d0b7e 0x2ab2518c7890276 0x108420d84530936 0xd6c2248513082e)) (q (w 0x149c29d880907ae 0x1fdc3e88a31052a 0x16f434788e1021e 0x4ec50785bf1152) (w 0x91c3024a318f12 0x28c415983350662 0x2254407860b0496 0x5540b28167141e))) (q (q (w 0x62416e813b02ae 0x1b743ab87f702ba 0x5963c4873d035e 0x182c15386c30665) (w 0x91e2df880f0b26 0xa9c20a802b1165 0x203c2c988a90cba 0xae20c810f0b7e)) (q (w 0xa9c1e6849d11d1 0x2ed43b086490bee 0x158c2b083d70832 0x98c13c828b1012) (w 0x1cf408781af0dba 0x1340b287890d62 0x13602b82d900ae 0xf1c3f98b511219)))) (q (q (q (w 0xf4c1eb840f0842 0x274422484810692 0x16f440788e10cba 0x24320b2c4550a9a) (w 0x1a2432d86650a4e 0x3dc09481130ac6 0x4ec0ab8271055a 0xb4c48581af0312)) (q (w 0x127602680571636 0x19a40898bff055d 0x127458d890b02ae 0x127602b804d05a6) (w 0x774332c4f30ffd 0x44c42382af0502 0xb4c4858157112a 0x22ce04488768d87))) (q (q (w 0x13424e86c31635 0x43c383404d80ae 0x243618582de893b 0x277a518c0d902b1) (w 0xddc1e18d010942 0xa2c2b185610876 0x2c009806b00e6 0x15c02682f11462)) (q (w 0x224c5d489d48943 0x283c383878507ae 0x28a438d4a3185be 0x28a6518830b0e0e) (w 0x2cac525c0db1565 0x272c17d85631462 0x28a2518c13b05e6 0x1c40ac80db1656))))) (q (q (q (q (w 0x128409d890f1462 0x128602680570312 0x1dc43ff820116e9 0x18dc1e784f109de) (w 0x112c1c9839f0b9a 0x4ec31bc7f70fa2 0x23ac40447718142 0x108420d87711463)) (q (w 0x16f4470890f0902 0x1e24507880f0cba 0x23a42b247718276 0x6242508770952f) (w 0x2a32250c04d0376 0x203c3268181081e 0x1c1c4fe89bf0c16 0x15c16c84a08ee3))) (q (q (w 0x2644298c728943 0x28f439a84f30502 0x31ba54fc30b00ce 0x275432684190d5e) (w 0x2a7c39c83d70892 0x4ec16e830b1922 0x2ab639e8a9f8e02 0x6240dd84a105b2)) (q (w 0x117a250c04d00ae 0x15b4184848f0b22 0x149c2de88c305be 0x197424084190ac6) (w 0x106450d4ac5901e 0x28a4407865d0902 0x2862514c90f141e 0x2cac2b183d10832)))) (q (q (q (w 0x2b1e0878a198a76 0x28f438c4af5921e 0x2c1e27984f10e2e 0x15c422f82b5139d) (w 0x24642fb86af0546 0x27d222fc5170d2a 0x158c293845f04c6 0x1c6c1eb86450832)) (q (w 0x50c38687150e06 0x243c5148af5021e 0x28a61008c7693eb 0x134250818913e9) (w 0x103c60c4af580ae 0x149c2b888930d6a 0x50c0c080370ac6 0x1c1c233830b05be))) (q (q (w 0x15c0c48af5081f 0x1ad602b82d9009a 0x159429384191455 0x28f439b4a2b8ac2) (w 0x2bd627984f10e6a 0x2cbe5b282870a59 0x1c041858af50502 0x2bec2b14b338312)) (q (w 0x134599805696a3 0x1c025b1c6b50942 0x1ad45b18b6988ce 0x238451846b5809a) (w 0x50c3a485bd04f2 0x2022518c2fb05ea 0xfb41eb84210c6e 0x19740af84490902)))))) (q (q (q (q (q (w 0x16f440785b511c2 0x28451881430e92 0x1cf438f81890376 0x269c5a64637921e) (w 0x1ad431b87889463 0x1da2250c04d0942 0x106432885630d22 0x18de1eb89d50892)) (q (w 0xbcc63c82630e36 0x162235ac2fb0616 0x16263868703160e 0x9960ec8c7304c9) (w 0xccc20c8c710c19 0x16262c4822116aa 0xab415782650502 0x60c07b810d0212))) (q (q (w 0x1c435a82df0302 0x243c0ac805500d6 0xb4c48580a10276 0x6240dd8a9f0d6b) (w 0x4a4591476985a6 0x2a7e169827f055a 0xab414881290ac5 0x9c45b1c2d305ea)) (q (w 0x99411c47698ed2 0x2862048c09103fe 0x13c4474426581ee 0xa0420c856509e6) (w 0x5641eb809113aa 0x242c13f88090276 0x1c444a4a1985a6 0x242c15682f30226)))) (q (q (q (w 0x28664878a1896f3 0xbbc5bdc9cb0ac5 0xb4c1568b790252 0x6240dd8a190ed2) (w 0x50c31b42ef8ed2 0x243c131871f0c6f 0x2d8c16981890e7a 0x1da41778a9f1012)) (q (w 0x13602b804d0942 0xf441eb8b2b0f5d 0x16f422a88e10892 0x1dd2177c13b0302) (w 0x106403444a1958e 0x1ebc50cc6450ed3 0x1dd4394810f0942 0x1ac43d9845505b2))) (q (q (w 0x1ca43ba810f05de 0x6ec177c1890f66 0x79c210883a8943 0x120418683d3073e) (w 0xb7c546844b054e 0xacc47085930cba 0x9ac2de85bf101e 0x43c23381430e92)) (q (w 0x1d143d4818904c6 0x79e3d9870b0f42 0x2d6c4e382171139 0xf5c1cf84210f5e) (w 0x2a34225848107a6 0x203c47088c30cba 0x1ea40a187490b7a 0x6240f384670f42))))) (q (q (q (q (w 0x1ca43d9870b0a9a 0x13402b877505de 0x158c602889683cf 0x242c15681290226) (w 0x79c02b827105a6 0x13e431f404d809a 0x160c29883950ada 0x112c1ec83d307ae)) (q (w 0x2f420f3c58b0892 0x1d9427987e506ea 0xbbc4f487e885df 0x7240f3856b1586) (w 0x273c18482a70d36 0x238434788c30b26 0x16fc15a82470032 0x60413588990b7a))) (q (q (w 0x4ec0ab815505e2 0x43c3dc874d0fc6 0x244a0f3c2630e62 0x149c68042ef8b26) (w 0x1a3c3f287e70a2e 0x16f415984f309e2 0x43c0448b4d1376 0xe5618b852c861b)) (q (w 0x119e3f38a370fc9 0xf5c18683950501 0x1b440c482790fd2 0x79c131877d0e62) (w 0x79e3be854d0312 0x1f9c0e4837511e5 0x13cc27882290fca 0x165421382410112)))) (q (q (q (w 0x226417985c103ee 0x55c0aa81670302 0x22ca186c1890276 0xbec213856b8482) (w 0x62418682f905ea 0x6ec08781e70e62 0x1fb43d380570e62 0x79e02686d10efa)) (q (w 0x1f943f386471a01 0x13cc27882b31186 0x24143a4826b0b7a 0xc3638987ed121e) (w 0x2a3444ec3d70fd1 0x22ce2de88e1138e 0x2414186874904c6 0xc3638987ed121e))) (q (q (w 0xc2c3a48201048d 0xa0408787ed0e26 0x1fb4389830b061a 0x22cc3a442478312) (w 0x1c4c3f6890f120a 0x624123826311e7 0x91e3f687130616 0x1df40f381af0e62)) (q (w 0x79e02687a700ae 0x149c3f28d010fcd 0xf5c28b84f309e2 0x1a54131827f0fd2) (w 0x26ee08988988a2f 0x242c35882ad02ae 0x2245038516953f 0x9c454f4ac78482))))))))) (q (q (q (q (q (q (q (q (w 0x79c02b82d3009a 0x8844c04b798376 0x2ea630a85c50666 0x226228bc30b0a2e) (w 0x145c14088470122 0x246169890b0fda 0x149c461890f0ae1 0x4ec0c085630b7a)) (q (w 0xab45b180f70252 0x1cc416981890122 0x1e9c0d787130616 0x15c0268b790fda) (w 0xa2c680404d83ce 0x158428284d880af 0xcf4630828b04be 0x79e16d82f105da))) (q (q (w 0x1fea178c31105ed 0x158c68084190c8a 0xbac19e828b04be 0xa0427982db05e2) (w 0x1c1c31b878485d7 0x79c13c82eb021e 0x79e48782db04c6 0x60446582ef0b7d)) (q (w 0x4ec06c82ed02b2 0xce411a42eb84c6 0xcf2177c20105ee 0x2d3416f82fb17de) (w 0x43c17582ef0106 0xb6c0d885eb0312 0x18dc13c880885e3 0x243c17882630e3e)))) (q (q (q (w 0x6240d881b503ce 0x2cc439c41e785b6 0x1cdc03384ef05e3 0x1da450a828111b2) (w 0x2da439587210622 0x62416d81e70e7a 0x108c56541e78362 0x17ae40187190a2f)) (q (w 0x9e431bc3d7100d 0x1204211871d151a 0x16f440788e10cba 0x2d3404486bc8ed3) (w 0x1da44054acb8e92 0x203c32e84810846 0x2d8e4878acb0ed3 0x268424088311301))) (q (q (w 0x2d8c5bcc8bf0e0e 0xbba5b1c90f0502 0xbbe0c48b4d0106 0xbba5d5c4230901) (w 0x43c175890f0ed2 0x2502175c1b10312 0x1c1c0a189d507ae 0x243c5b182eb117e)) (q (w 0x79c0da81b10312 0x19c126873885d7 0x2854391424d8e6e 0x2da4211824d1386) (w 0x79c175873d0e76 0xdda0f3c1b10312 0xe4c0068015013e 0x27440ac84bf098a))))) (q (q (q (q (w 0xcf409d807104be 0xb7c17d82f505e6 0x2c242de88e105b6 0x203c32e84810832) (w 0x106458488e9013f 0x197424084f309e2 0xbae1408acb101e 0x268404fc09f1301)) (q (w 0x243c17587070f12 0xbbe18882f485d7 0x1da650787238276 0xbec4a0c20105e5) (w 0x6243b482db05be 0x201418888d88ed3 0x6d43b486dd079a 0x236459b476985b6))) (q (q (w 0x6d43b486c50622 0x79c175890f05b6 0xbae0c481b1036a 0x1da63c084bf0f05) (w 0x33c09b839100a1 0x10644f1800d01a6 0x256259bca1502b2 0x1c459b828111b2)) (q (w 0xc4435f82f505e6 0x62416d82eb0e7a 0xbae0f381b50362 0xf441eb88e7100d) (w 0x1ff4405871d151a 0x197424084f30846 0x2b2c2de880f11c2 0x2566140890f16f2)))) (q (q (q (w 0x2d6c4e3821714ed 0xf341e383d7100e 0x1c7436d8143151a 0x108c210841b0fea) (w 0x22a432e841d0902 0x16fc40788e11186 0x4ec5b24b378b7a 0x6240878b37141e)) (q (w 0x85c1d1863e975f 0x15b42b881f10976 0x274459d85550aa2 0x230c41183d107a6) (w 0x197c33089d50c9a 0x1e1c24081430cba 0x1d043bb88bf0e0e 0x243c0c48baf0efe))) (q (q (w 0x1c7c28b878883e3 0x62448781f11016 0x14320f8c18912b2 0xa0446c825515aa) (w 0x9343308823142a 0x1cec5b484230902 0xbac0f8873d0622 0x6d40d8818903ce)) (q (w 0x30140ac82ee83cf 0x6c415681291476 0x7c613882cf1216 0x2f1a175c04d03ce) (w 0x1b6421182ef8286 0xbba25dc6db0d7a 0xbbe404871f121e 0x1c740a18b370301)))))) (q (q (q (q (q (w 0x1c8c0c045178846 0x145c24086670b8a 0x9c448782ad01ee 0x1c8e0a189a88a2f) (w 0x145c38f880b0846 0x9c415680f7121e 0x6d40d8818905d6 0xbae02681e7059e)) (q (w 0xbd4179811316d5 0xc443968271055a 0x79c167890b05d6 0x9e43f442eb809a) (w 0x16f44708a8d07ae 0x1df438987ed0e92 0x239c3f245178e62 0xbec62d85e107a2))) (q (q (w 0x178608787ed11e6 0x23cc1eb82fb18b5 0x17843f487ed021e 0xbac28b87310efa) (w 0xb540c4804d0362 0x301451d4517809a 0xbec1f98b7e8bc3 0xab4089889911a6)) (q (w 0x17843f582cf1216 0xab409481131132 0x145c167890b04e2 0x1340d882eb0e62) (w 0x28c401b404d8312 0xa2c2b182eb8832 0x127c56743f38112 0x21c04280c9037e)))) (q (q (q (w 0xa9c5da841d082a 0x22bc1258b4d141e 0x197430a85c50bee 0xdc240810f0cce) (w 0x98c1f980690832 0x2a2422f4069889e 0x1b6432283d70832 0x1b04365826304f2)) (q (w 0x113c362810f0da6 0x2864404406980d2 0x1e240878279089e 0x1340c484a100d2) (w 0x3261e3892e80d3 0x1fd43aa85ed0296 0x108c210841b0f9a 0x21c042895103a6))) (q (q (w 0x2160c481bb0106 0x24b4210841b147d 0x6240428bc10572 0x1ebc2118644810b) (w 0x273c34e40878f62 0x1f343fa8755125a 0x15ac5e082b9056a 0x21c04282810112)) (q (w 0x1342278189021e 0x22fc4a28426810b 0x98c0c48279010a 0x6ec0b9816905ee) (w 0x17ba042c069009a 0x202c08784230572 0x1a404287b30f12 0x624026844f04c6))))) (q (q (q (q (w 0x11da034c0691562 0x1a60268069035e 0x1cdc25f89e31429 0x214c27984f10e6a) (w 0x5a417b873d05ba 0x2160c481bb02e6 0x2140d78aad1665 0x1cf4026844f0312)) (q (w 0x93a042c0690e52 0x6bc19a86bf0476 0x198438086151046 0xae424089fd0cce) (w 0x1c94042873b0846 0x624034873d0e52 0xbd2034c04d089e 0x11dc042c17302d2))) (q (q (w 0x1a6026806903a7 0x134034828503a5 0x108c14d406984e2 0x74a127c6dd1016) (w 0x11da034c04d00d2 0x134034829b8362 0x1f9402b87e680d3 0x164c15381d109e2)) (q (w 0x1d940448b4d0b7e 0x1b44100810f04c6 0x5cc0d7816905ee 0x13403487310312) (w 0x1cc412387a682e7 0x24a40b9424780d2 0x5ce026824702d2 0x1a40b982710ef9)))) (q (q (q (w 0x137c0d786d082e7 0x9c403481890012 0xa6c02681d302e6 0xe3421f404d809a) (w 0x1a62b185610802 0x24020b9c4550c89 0x1b9a0e9c00f03be 0x1baa123c94316b2)) (q (w 0x1a8a14dc94312f2 0x41437043f388aa 0x8840c24427995a 0x199c30a85c5066a) (w 0x88419a445f8902 0x12862a28b3888ef 0xd3c5ce84e5098d 0x2a6c2b08355001e))) (q (q (w 0x4b45898c0d0a8a 0x303226fc4a10876 0x128421c8b131746 0x13a62748d088a2f) (w 0x145a2f0c4f10e31 0x269a26fc04d09be 0x28ca28bc74908ae 0x1a8e26a85ef86a2)) (q (w 0x2cfa3b2c4190941 0x39439b48e781c6 0x1b42072c4f109e6 0x137a496c7a7158e) (w 0x3942b2494384e2 0xab409484a081cb 0x13426f82d31286 0x1f6c02b87d889bf))))))) (q (q (q (q (q (q (w 0x246428a87dc80af 0x182c241851d0a4e 0x4b448a8b73143e 0x13cc3ec80570566) (w 0x98c0c483cd0fb6 0x4b60d786cf0502 0x23404581070b11 0x115c16f89810302)) (q (w 0x1c4418581430faa 0xeae1d588c88a3b 0x584046808b020e 0x16d44c0818113a2) (w 0x182c306880f0c9a 0x1d2c28e82b30662 0xc2c0a187d508ae 0x5243ec451d8e22))) (q (q (w 0x1f5427884f30fb6 0x1e943f087110616 0xa0409683ef0312 0x4b626f87d50f4a) (w 0x170425785951401 0x7dc00b818306ea 0xbcc469813b02aa 0x1f6451e82fb05ea)) (q (w 0xf3427987db11de 0x6bc36782410112 0x115439787b70312 0x6ec050851c8b13) (w 0x1e943ea81890b12 0x33342b1451d8e5e 0xb4c15681290b13 0xa043f0851d0ef6)))) (q (q (q (w 0x19fc09684df0f6e 0x2245e0412d89be 0x137e3fe86d50572 0x1b5c21182b915cd) (w 0x1394320451d8db6 0x207c15c895d1006 0x137c28e82410112 0x137e08784f109e6)) (q (w 0x191428ec4e510bd 0x1b6c36c86d70846 0x250e18d84de90bf 0x2516272828b0af5) (w 0x250c18d84f10f06 0x25e613182810312 0x228a313c62706dd 0x7441e983c70796))) (q (q (w 0xa9c2098415039e 0x2d342df85931152 0x1dd42118089021e 0x1ea43d087b10d92) (w 0x98c140818912f2 0x15544af84809147 0x184c411888112bf 0xae44a689798c1e)) (q (w 0x1c9439d86bf0846 0x6bc18d88a30e52 0xa04096804d0312 0xcd415c871c9147) (w 0x177c2cb860b0e92 0x88411382a70bea 0x2af440349a9821e 0x112422583d70726))))) (q (q (q (q (w 0x139422b81431403 0x1c7440187fd11c2 0x2f045a682b90b7a 0x286627884f31352) (w 0x139455e4a3184c6 0xe4c3c1878101fa 0x13c4279822707ae 0x199c2fb84490896)) (q (w 0x3f6240865d0c9a 0xccc1618307038d 0x171407e89809467 0x115c0a184810cce) (w 0x28c445f87870e0e 0x108c28b40fd84c6 0x1ec438587751463 0x8ec48b40fd81fa))) (q (q (w 0x208c19a88490aae 0x120433386610c2a 0x1c0421182b908ae 0x3f439487250e76) (w 0x4b414081891146 0xacc48a48a3809a 0x245e1208615140e 0x13c4503c4e51005)) (q (w 0x2ab627286d6947f 0x186c2e6834b1685 0x2a6424686730cea 0xf2c2be85270aa2) (w 0x1204227845308a2 0x245c32486670d52 0x13c42798aad0112 0x13943d646738846)))) (q (q (q (w 0xe6c26c4a9989e2 0x2ac622b8b3089b3 0x1c6440087510f8a 0x2b1e503842309ca) (w 0x2d82451c2711145 0x43c21182b906ea 0x20343c188030d02 0x2b3e2788a991772)) (q (w 0x2b3a56ac3cd140d 0x234c0aa84e5099e 0xc6c2bf82f505e6 0x2922567c281010a) (w 0x23845004b338572 0x1d2422b81430b7a 0x1cec38e8a070ffa 0x115c2f54a018f0e))) (q (q (w 0x13942f5c7190f06 0x203259bc4f11772 0x2e72599c7811666 0x2af41d983bd001a) (w 0x2ac438343bd890e 0x2ac63a087770f0a 0x2ac255ec5eb0e6d 0x292459982b9077a)) (q (w 0x13cc5008423166e 0x2ac614084f1157a 0x43c22b83bd010d 0x1c2c3ba8a990f56) (w 0xa042798ab10e52 0x2cce1b68b56810f 0xad431183070b21 0x90c42483c50666)))))) (q (q (q (q (q (w 0x62456780869093 0x2b3e451804d025a 0x2ee226cc20509b1 0x2f4c51f86738ce6) (w 0x21418d857f09ca 0x2161408189035e 0x56406d84cf0a49 0x2cde17a82f311a6)) (q (w 0x15ea59cca3f0501 0x2ce459dc319199a 0x15dc5374b398f9e 0x2b1c2728b37101a) (w 0x15de14084f109e6 0x1c8a59bc2cb0559 0x444341472388ae 0x2cda5abcb370226))) (q (q (w 0x13645ab872301ee 0x149c2278bce96af 0x2d5a5acc57b0afe 0x1cb459d4b578846) (w 0x62459c857716ae 0x4b44518acf010a 0x87c19a4085809a 0x164c30585779982)) (q (w 0x1c4c3a485bf101e 0x43c66c86d1035e 0x1e9c0c4877d0b86 0x13c427287e69147) (w 0x2a7e1658a9e959f 0x2cec59ccacf0501 0x1eec39888a316af 0x4b4140804d010a)))) (q (q (q (w 0x10b421880c8810b 0x22040c18481029e 0x184c0858107101e 0x2244a68cd90c16) (w 0x313413c89c68193 0xc2c4df891f0c1a 0x1b3c0d787110286 0x6243bd88bb0192)) (q (w 0x1e943a587d70f6a 0x42e3f084550fbe 0x149c626848713b5 0x15b41848a7693b7) (w 0x13cc3ec89db0ae2 0xf1c3f087d70f6a 0xf34240842d0862 0x22448b86670d6e))) (q (q (w 0x1ada5b4c7e108aa 0x276e4ed85711752 0x1c4418584f30fb2 0x42c5b486cf035e) (w 0x1e940c487e108aa 0x31642bd410b8fbe 0x8ec19a83190c1e 0x13944388b670966)) (q (w 0x22ec5b5c4f10fb6 0x42c3ef87a50312 0x4b404287d50e5e 0x139459d4b7f8502) (w 0x1edc27887db1747 0x1cbc0858b7f1753 0xa0409680850faa 0x42e2118a48810b))))) (q (q (q (q (w 0x1a02096c4190ac9 0x3322176c2ed1472 0x1b725bfc2d30226 0x115439e4baf88aa) (w 0x1c6418588049767 0x2f4e0358158979b 0x2aaa5f7c1430e31 0xae40644aab862e)) (q (w 0xcea5f9c4550193 0x2cda19dc27f090e 0x33ec36e4bf784e2 0x1b2c36986c717f7) (w 0x2ff62788089044a 0x3016180810f0ad5 0x91440287c507e1 0x28c3cb4c198f32))) (q (q (w 0x1fbc1aa802a9837 0x158c36a87810f82 0xb641458d01177e 0xa042798c1b10b2) (w 0x14ec291402b84c6 0x16f4470844907a2 0x306c015815110b2 0x1ffa015c28109e6)) (q (w 0x306401584550146 0x13cc278854d0a1e 0x219260cc28117fa 0x202460dc1510bda) (w 0x307e3cd86d90f0a 0x1b5c3c18c1b1009 0x159260dc4f10f32 0x43c25f8cd90566)))) (q (q (q (w 0x30863b987970d8e 0x30840a88a5f10b1 0x10da613c4f305d6 0x30b6347843785fa) (w 0x99c2de8cd90ad6 0x1d5c3c48859021e 0x2ebc22a87f70f3e 0x307c1eb8c1b184e)) (q (w 0x13cc2a68bfd1832 0x30143c94c198502 0x30163f6877d0da2 0x21414081891832) (w 0x1b6444789469837 0x206c0a884630b7a 0x89408786c70daa 0x251e27989a10112))) (q (q (w 0x1e6c60fc8a906b5 0x308423185bf0832 0x1e643cb810f169a 0x118c4064c218ee6) (w 0xa044a3802a984f 0x113c4aa402b984e 0xae29b8c270056 0xccc19a8267086d)) (q (w 0x20043c187510fe2 0x2bac3fd4245848a 0xa9c11182e8886f 0x30e608782670447) (w 0x10dc61c80370941 0x164c305802b048a 0x16fc407888f0d1e 0x30840a888590b7a)))))))) (q (q (q (q (w 0xa0427884f3128e 0xae02385690a9a 0x13cc2788acf08cd 0xa040c4802b048b) (w 0x119e04280471836 0x1cf45d9830115e9 0x1cc4393894791ce 0x214140818908ce)) (q (w 0x1e5c1858a3c88cf 0x306e3cf87090f32 0x182c173821d0665 0x30862de880f111e) (w 0x1ddc3c4822519f5 0x308450781830efe 0x13cc60d88fb02a2 0xc3261fc28109e2))) (q (q (w 0x1fb43be87130616 0x11c140890f187e 0x1e645758796987f 0x30e423188fe9883) (w 0x3084447859311fa 0x13cc42785bd0b7e 0x2bac3c14c5182a2 0x13cc6208c510f02)) (q (w 0x11c61f828109e2 0x2bd4473873c987f 0x1c0439382ff08ae 0x119c0d78c3f0e62) (w 0x119e04282810312 0x2bd608782fb0ad5 0x25c2628c811137d 0x1e74363879f0846)))) (q (q (q (w 0x25344054c598ee6 0x182c61083010dba 0x43c40d8151101e 0x1cf42118a1498db) (w 0x22fc4324c6f8e76 0x31bc63686c50f12 0x1cc262cc04718b2 0x30160238c59180a)) (q (w 0x1c9c3ce89970d8d 0x98c26f49978ee6 0x28fc3fe8807077a 0xae42bb44df89e6) (w 0x308417d8c3909be 0x164c2de888f02a2 0x213c407860b0b7e 0x2ee4524873689bf))) (q (q (w 0x1cec21182b909e2 0xf2c41d44df89be 0xbf4161845308a2 0x197419989150902) (w 0x9042cf880f0c16 0x1c943628787117e 0x137c3bf87410eee 0x137c451873089bf)) (q (w 0x6240dd8c05132e 0x21402384670502 0x1e74518870889bf 0x286413180868aef) (w 0x5444278c2111f6 0x43c2810aee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,5111781296415045738977725579452448),(19,12483739734),(21,2821383220756821959800906261373158071633969183),(24,69521204522110359302250644),(27,14564114486),(31,8523143442064859005063),(32,693282995252667918627511648273),(35,12886425686),(38,1135009921240342615),(43,9187307309452600590422),(44,480499473145944359174848778923432426545168),(46,100065759379479),(51,16309420062),(52,1121530462466408600),(54,70428452410742381810663595),(55,124256626532491),(58,16309346334),(60,75264524651099022461124785),(66,864793944470593689),(67,2765553772383835281687812943875082383742205983),(71,76473745663655377353769117),(72,23021427485300558202484880466176743218095753256989),(79,1526509995531505182917726362783511102966019032235662090254),(81,9187573055923462521006),(88,792729751416569992),(95,10551749296938616569873),(97,138551351525462),(99,34456821090471478885957638),(100,1349331213576626669451669477568332326569762833),(104,8486452634594785419411),(112,8458230325792717672424338740191258),(113,139104932995102),(114,1121515066819469342),(126,344406965286532365597601969360402362138655),(133,596758430023459518457370312736),(139,12215058583),(140,4464548965583463874585),(150,136904768421977),(151,26599578080260235488075790),(158,343036531121468538243061365381928395137056),(159,2810148456801271348098847036128369129912795167),(162,136905372827849),(164,616566985867709923645450584096),(166,14315123796898765725730),(178,3200495897439476820895091638429155662739226641),(185,37783175050991663111733270),(210,702614870398582801),(214,9664208929),(226,23757373539),(227,1819509227992186914),(229,117570471175457090184601610),(233,127006680727726),(234,10847144912192706764806),(240,9187564044322335940742),(243,623980117370530091627346403415),(244,136905372786893),(248,9187347846252058648729),(250,128452205509049651562856456),(252,136902151209120),(254,1342097980676988938),(273,777520038599202472565867233302),(290,139104931807279),(291,1116992773347090489),(292,1711436585662947388),(293,11806208971389213605905),(294,8855000171860634304542),(295,23021416341734270991076299475017670288219837227040),(302,72542633510316360774828172),(306,5050921686692429779276381798719520),(309,26296202859679909463449626),(310,1378164161762451474),(311,1378164162030886930),(320,1425454),(321,1711436585663037537),(333,1116998270905163831),(334,73451135912666031086510254),(335,1032515441575152631512595652639),(349,15435743279),(350,16106831919),(367,710652844971044110869247524896),(368,5771894817),(369,330784704215003800642240519691669495693326),(373,537320986753730234229943689230),(374,4868246302735322068538244969087088),(375,5111766430251917265286124487835679),(376,40211215918461453787957122421187936286),(390,41875732573482468949118597175949131807),(405,309521584107519482296655028257),(406,9335147008513138966702),(411,8523265060698026549423),(413,1094501715594895510),(429,1540294300385599510),(430,14794739153262386675778),(439,1468229558448218118),(441,111064164450439),(443,8486412110995305644166),(444,1121528813869506649),(446,16443097184),(450,1032536902406527520762688397343),(452,133606166700233),(453,122406174417886809864421391),(458,102816082534554),(459,181424519471114),(469,2767164743340240486406),(470,1032495794575179481831784808474),(473,133605830836370),(478,8966180596340709802158),(490,9187518981386617618518),(493,12470512451469814947858),(495,16242082003),(496,14228807826),(497,16242073746),(498,455617245211614288446318968863),(503,139104931725359),(504,2535598340523852118899926826876960),(505,37783396443450692887576608),(517,1585388571379564576),(519,338951813388942585613969875524962543206431),(526,188022327369750),(531,819738700904062999),(535,106115490013344),(537,869298093920854161),(539,9335174030661329502310),(547,127008761110663),(559,1967621539120206901572308702584854),(560,626472622208483092661764014127),(561,139104933011687),(562,139104530170013),(563,75262716640485771092107329),(564,15237920410080050339862),(565,13557153863),(567,11677868118),(569,623985859804967667872587481233),(571,11806208971939372072975),(572,1094477526070509718),(575,1540294300385599558),(578,1621353595046060072),(580,16242229475),(581,124804368777350),(586,12550873115),(590,6715317452202982998039),(592,139104932790425),(597,106394807241541537069989920),(602,299613227610234533880162254882),(603,3394570222326268510222),(605,41210976598737292929888115818592722960),(606,13282160193960348811304),(620,15839223947),(623,58035154740059886780022849),(624,124828527693248773672034402),(625,1639371844329504812),(628,16980222122),(634,213862528630830),(637,8523269561548874842287),(639,9187523495984113320089),(641,41873197185623791077024988981063008278),(644,139104396050608),(651,29319698144455136666443805),(653,127558852468871),(654,139104395690077),(661,13872496542212319518776),(662,103366643802266),(664,1675405039932162132),(665,511805285337479959051515661745160391819330),(666,16980517049),(668,1035927981665935530),(670,136905506832567),(672,13651113095329600725047),(673,139102986404019),(684,4464634531228745654297),(686,14564352151),(687,5050894460773731803735194545209366),(691,1585335794821431328),(693,19647258389713345988182033),(699,5030498142551914451767075369386015),(704,3579082729849386254368),(705,14351864145614343323654),(706,1121528813870129327),(707,1558298802887548957),(708,9187451432892047491255),(709,1747451633954258978),(710,14942159955973048975366),(711,15089733908562725388294),(712,1842027226129039394),(713,3449143),(714,3481903),(715,3514655),(716,3547451),(717,139104530260151),(719,10551803348380549373969),(720,114857140314784724117061689),(721,16980516913),(722,1134992876326101023),(723,3481873),(727,3449113),(728,3514649),(729,3547417),(730,3416349),(731,16980476089),(732,3547421),(733,309521584070535900715876286496),(737,1116998272918749241),(738,3547423),(739,277330306866276256178097160226),(740,1787984030600593442),(741,1805998429110075426),(742,14499591248083033849922),(743,1094504467326779566),(744,102816082608267),(745,14352026281799475060742),(747,222108865839150),(748,106115489857689),(749,2711851),(750,1139544311220076727),(751,3383607),(752,131951864700956),(753,3547439),(755,3186995),(756,127005405601927),(757,5030631847936351928743985145970719),(758,170161123848020116647520590696944293330961),(759,14228742344),(761,126457260597382),(763,3547447),(764,3383611),(765,2810171),(767,8194885798074113179568266415456288),(769,136905506881729),(770,307039355139028683867243692060),(772,80273610948643),(778,3547457),(779,3187043),(780,9150688575525725470932),(781,3187015),(782,14647165200672710262850),(783,3247018815225405685786),(784,14942313105852063088706),(785,15052993570294320398402),(786,129757540204718),(787,1765467133854670854),(788,3318087),(790,3689727158897085054986),(791,34759864332708323501744142),(792,12953297049),(793,133603280773290),(794,41874576540516406582026757224691793952),(795,1117025756548620371),(797,3318097),(798,3187027),(799,33853944789819432706048034),(800,76473450484245341977149597),(802,34760196396650438494257174),(803,1711502556964552764),(805,828762948562706567),(806,3383643),(807,2842911),(809,3514715),(812,76472675500278829288685715),(813,80273610948675),(817,1711436585461579836),(818,138553901154351),(820,80273610948638),(821,1035908187906162790),(822,1089951383434608754),(824,6752197464743073595478),(825,2821366886538616041738617688730877197403152416),(828,12685074598),(829,1121523312620339286),(831,139104932446294),(832,1080944184179867760),(833,702641815480746012),(834,1558296053571608607),(835,1116972981198831736),(836,657604719695413264),(837,3579060201952221806617),(838,1445753894462185570),(839,3416435),(840,3449203),(844,3394592767815082098710),(846,123314123386405015691739153),(849,129757540417736),(850,1896143544348737592),(853,1414199006430904349),(854,10551929455767185514521),(856,102816283861146),(857,11806208973589243494429),(858,188591533959582168973266237538345421138101641507242015),(860,3394534208924291514394),(865,623997042332009197836531081340),(870,9187564043225710215321),(898,3793263736041283477220169670647868),(903,1896081970556502072),(913,3579064684661128273942),(927,139104932790456),(932,10551929453568162258973),(941,106115221422237),(944,4243192538101029683222),(946,139104932274265),(947,139104932823228),(948,9187527987483609186358),(949,16926990841650492131713038),(951,139104530170044),(952,247751485599902394381473410793774451515418),(991,134156727894237),(1020,1080990364070625377),(1030,16108011694),(1031,3383583),(1032,2629919),(1033,1445673074652561430),(1034,1292568831210160160),(1035,19647258394216945615585302),(1036,1117024659184681049),(1037,1288061931168718870),(1038,86447346525242053827764246),(1039,19647110820264355939139598),(1040,102816283074587),(1041,3449209),(1042,3088705),(1043,1445722008624889912),(1044,36574286156377732283760672),(1045,102261024088091),(1046,133606233923782),(1047,13557612559),(1048,2892063),(1049,3088695),(1050,309517654212968340240143351840),(1051,7121289990348647178270),(1052,131951059804190),(1053,247613398103517356856353030178),(1054,1933507),(1055,100615380738099),(1056,37783396492985340919332920),(1057,102816082608270),(1058,1094477526070378553),(1059,828762948495417479),(1060,29231292874850840706006160934788625124795439382557),(1061,1441214007528063008),(1062,2482463),(1063,10551929455768729026591),(1064,86441775162645191313514527),(1065,94012136865822),(1066,828762948696744083),(1067,101167352135703),(1068,1288061931168718862),(1069,10551974495063806042126),(1070,1121531011081502914),(1071,344406966300667690480932680014570989994000),(1072,11437526296992653131814),(1073,136355079839911),(1074,309514329519363418673834614801),(1075,10551974489564368805902),(1076,19647258443765338347929626),(1077,1585386374235430944),(1078,93547158510479405826523912558323531735231469273210897),(1079,6715317470896962609180),(1080,16980517096),(1081,1139547611231568050),(1082,139104396001482),(1083,19647258394216945615552526),(1084,37783211944482009621430304),(1085,1139513522008596634),(1086,80273610948694),(1087,65587804796810836253736992),(1088,3514721),(1089,2892097),(1090,1896046233139855382),(1091,309517654212945806846964482062),(1092,3121473),(1093,111612913737874),(1094,2842939),(1095,3416379),(1096,2580767),(1097,4612208481068501950493),(1098,1134987379708313724),(1099,864771402066083904),(1100,80273610948704),(1101,837749804301860922),(1102,133047350124627),(1103,2629943),(1104,1445686270402805782),(1106,2810167),(1107,1292563883072208918),(1108,3449175),(1109,2810143),(1110,26599578080260235488083990),(1111,3383639),(1112,3088727),(1113,47689664927207334373368116440828452890),(1114,1292563332980850710),(1115,100065961238662),(1116,819735405792378934),(1117,1116998272918667321),(1118,1040432131183337622),(1119,136351656386614),(1120,2892119),(1121,3416445),(1122,106115556360250),(1123,14315123807345938333762),(1124,2804242887868810346502),(1125,846779546028261515),(1126,1139516820946133145),(1127,1139547611231617208),(1128,846779546229497995),(1129,103366643826827),(1130,29319845722916825407553568),(1131,129755929600175),(1132,1085473625686343855),(1133,1135043453593067613),(1134,9002857885867223261337),(1135,136904768463032),(1136,3416411),(1137,2842967),(1138,103366643761299),(1139,139104931405854),(1140,9298280537558256320614),(1141,1558308699163516954),(1142,9298028305192797995054),(1143,1121524407836917846),(1144,247614305056154502556540813318),(1145,5111607973925855673891418081067039),(1146,16108011715),(1147,1040432130981970062),(1148,1089997560506671187),(1149,1134992872366907451),(1150,8486340029205837258813),(1151,8929061886975671803965),(1152,15503745190),(1153,783706608773414958),(1154,85768349671451),(1155,4237620762789044873647524701635262711075176474),(1156,103366643867818),(1157,842274297670213779),(1158,5821668106002793356240876059492381),(1159,16912711773),(1160,1425511),(1161,1396207697397170198),(1162,11806208971939372072977),(1163,8782746403266620561577615816794126),(1164,3383667),(1165,846779546028187787),(1166,1715907196183052320),(1167,37783211921949166198521888),(1168,126456052432950),(1169,3039543),(1170,103366643761203),(1171,131951059804246),(1172,12550873242),(1173,96768768688267),(1174,2776704145149294679840776355099346826906828831),(1175,2028448957264014187361744988487686),(1176,247607956756593337525648572422),(1177,586850076478031976435410927754),(1178,13872496542762679066649),(1179,1135043453391888414),(1180,102816283836477),(1181,8892398124748299206850),(1182,139104530301116),(1183,4464580488031405129753),(1184,103366643826863),(1185,189339731509800565766081683612307100544665741896712223),(1186,139104395690163),(1187,75259211232127380304953374),(1188,14020088512500852293692),(1189,3121467),(1190,96718529974000387191210001),(1191,139104396001450),(1192,102816149790862),(1193,139102985822269),(1194,139104597450972),(1195,1080947483117101080),(1196,343045835616014610675760420805399843962911),(1197,864757652734271518),(1198,1116999922856960055),(1199,7627057597232179598503592690384928),(1200,3579064712148986077210),(1201,11585073225236054728730),(1202,132506990731465),(1203,1090003058870198289),(1204,16175136817),(1205,3189142690793340738769228520277540089899507718),(1206,1693481561116835896),(1207,1139544860908855483),(1208,31904007499649246613700844516400168977),(1209,1080959577744744497),(1210,869298093920878737),(1211,1396207697464320022),(1212,794833976715825522382461141024),(1213,132506655146185),(1214,7084252354570109820987),(1215,1117025214578606280),(1216,1288047087694618638),(1217,16712007896),(1218,13872496542762007986201),(1219,9187577558973267247304),(1220,96218408665227),(1221,684627416971264024),(1222,12953452704),(1223,1080970025119252624),(1224,1094477526070542490),(1225,1441255788969852960),(1226,1950091627960090650),(1228,103916131205270),(1229,1094477526070411414),(1230,133605831123122),(1231,1400655221998616608),(1232,6715398548333900587023),(1233,1589839395724034140),(1234,1292581477406097430),(1235,1292586425544015904),(1236,41209232140651775630196114126518083599),(1237,10551929440923711389721),(1238,11585118260681431556122),(1239,1094498968359362743),(1240,133056142303399),(1241,101167351906451),(1242,3394534208372723671062),(1243,134156727935186),(1244,1292566082363932698),(1245,6752197464743610499168),(1246,1139547611298758872),(1247,11806479192865420607517),(1248,136905372786864),(1249,132504104624303),(1250,136904701657289),(1251,126039482614154373628395546),(1252,931027632500050764523907579929),(1253,16443203754),(1254,10551803340134145040406),(1255,123617277192009961460531234),(1256,1558314197057093658),(1257,1562802403186245664),(1258,3579082729849385910298),(1259,185587051221447132548140619073384823474506717842251790),(1260,4612172457769645342746),(1261,188589889770240166556035021753316788591384621626941469),(1262,15167996043),(1263,138554573078698),(1264,3514711),(1265,8560117965864955469854),(1266,16926990841650492131721238),(1267,1121528813870399686),(1268,1666395641519726642),(1269,1544752266454679566),(1270,26599578134303431016497166),(1271,26599578080272879938953242),(1272,1094477526070411403),(1273,12987052816778924392473),(1274,188591533959583534422745192472613929654299446359621663),(1275,9335174030110165246157),(1276,106114684551321),(1277,106115422724249),(1278,37782510927659966457446429),(1279,1121530462130856089),(1280,42041865854936996929414464730940760096),(1281,4243165515952637394966),(1282,1950088878576943126),(1283,1139547061072363632),(1284,1035929081647349934),(1285,1990851),(1286,16309346514),(1287,10551929453568162258970),(1288,950360688727310483),(1289,307044495029306091031447011394),(1290,37782510927672060481372190),(1291,10588976081698453446681),(1293,136905506881720),(1294,136905506963639),(1295,1121530463808970968),(1296,134156727894201),(1297,1121530463943147736),(1298,127008761045127),(1299,9150666051479267770566),(1300,842269348726972551),(1301,616564264050621847800773845009),(1302,106114683740217),(1303,869297544366366874),(1304,36573585103536238486609949),(1305,67132504457823135167063773071087501341),(1306,16175087821),(1307,136905372827879),(1308,101167352135815),(1309,1121530462130938039),(1310,616566985867709920896671514656),(1311,1139547061072363567),(1312,134156727894228),(1313,36272091640008663909163026),(1314,1441249191900184608),(1315,36573843362462369216593952),(1317,14564352155),(1318,20106601840634950078078412002041085958),(1319,1139540462862344379),(1320,1000293335139012680818872492066),(1321,7545972555182002948031948809470034),(1322,7707625169460437396075983185444930),(1323,38383527424257194462714387713302462494),(1324,4612208495363965468698),(1325,36574249208858482286215193),(1326,106390084339080283384422432),(1327,157786093273114),(1328,12765673883391505096730),(1329,114860719424487788795879453),(1330,1292568831210225696),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1334,101167351095319),(1335,134156727935154),(1336,36573216146123571549315086),(1337,12617969311018800898073),(1338,849303339624973870246088081440),(1339,277331515718236839119298248748),(1340,1069655153837201581753145942033),(1341,916178996508921049908308009042),(1342,7626953570371634206016490371997718),(1343,10551929440373620023313),(1344,86749319432977109074837529),(1345,4021727996733640753158),(1346,1288114707726852118),(1347,5111617877447092339188143103533088),(1348,136903694680181),(1349,13556883499),(1350,1558314196050108445),(1351,16980517084),(1352,4280162592940008030282),(1353,133606166700245),(1354,12886081569),(1355,76171514087149028267393126),(1356,1139541010738053167),(1357,1139532215182966941),(1358,710615365946220198338247458848),(1359,6899906540166253322336),(1360,16107307038),(1361,1558296054108479517),(1362,100067235995702),(1363,116009685147786),(1364,139104865886425),(1365,134702725046426),(1366,1139541007517220880),(1367,1085473625686147217),(1368,42041865854943648013868860786187182112),(1369,14564352146),(1370,254561619508853917268165880032996651958288),(1371,6973711533054597242934),(1372,1441249191900151840),(1373,132506721984657),(1374,614090801750042960051755999264),(1375,139104530219186),(1376,819734304602726454),(1377,96218677297287),(1378,3200495887801377119961682754070249649234788384),(1379,42041866003514283719672867266711183392),(1380,1085473625417711761),(1381,708148855891256624415768838175),(1382,29319845722916825407619104),(1383,139104126500911),(1384,75264598474125007253782681),(1385,1139516821147566234),(1386,9335169524304802750481),(1387,12550750362),(1388,100067437764751),(1389,102816082411559),(1390,103366643654795),(1391,1855518784363036704),(1392,1135039062660972746),(1393,4237311745521495003114192224043430173139656738),(1394,23021416334928125171809851287303687135701028577312),(1395,76473449966252761090031648),(1396,1135039062661112010),(1397,139104932995303),(1398,1044962122311057582),(1399,1139544862318362829),(1400,12282282134),(1401,136905573728345),(1402,467967631384774815498836893713),(1403,1099011912292032595),(1404,37782510927659966658904096),(1405,1121515617918664857),(1406,106115221397657),(1407,129755929501835),(1408,1121502421899804825),(1409,136905372786904),(1410,136905372664009),(1411,5050706266383849330842322646335516),(1412,1121523865061171353),(1413,11806479192865622130720),(1414,11806479192865622065184),(1415,139104932921527),(1416,139104597278907),(1417,139104932823227),(1418,136905573990583),(1419,136903694917815),(1420,103366643867802),(1421,102816619405466),(1422,16980516969),(1423,846779546028163211),(1424,227062774988882),(1425,136905506881719),(1426,2810148456801271268853154027532434338948046874),(1427,10551785325185745502233),(1428,1094478076094898330),(1429,136905506832571),(1430,25942769225122153478127861994331950864809295323162),(1431,12550791322),(1432,2332729673507802039258933757231136),(1433,127004733939783),(1434,136903694917816),(1435,100617260572822),(1436,139104127139936),(1437,1139540461117464759),(1438,1085491769238945986),(1439,16106512414),(1440,16443203738),(1441,103375185313602399407587400),(1442,16980345037),(1443,1292601818035249181),(1444,121509726724252),(1445,93696068076206599713513494),(1446,10551929453568162258958),(1447,869298094524833937),(1448,9187577539179641766041),(1449,10551758312384275669018),(1450,4612122915974116933661),(1451,9334926302441362538592),(1452,626468993438280442822187745312),(1453,517249969341432039186687935647780430217282),(1454,8486322025257252274310),(1455,1139543211440177346),(1456,571996609764109550677930729494),(1457,2810231486197240330044657396460011756466733087),(1458,102816284008602),(1459,16980517040),(1460,343035700272688011856997738785380963180561),(1461,626454181624968814156426108960),(1462,134702523932838),(1463,19647073926779507122053142),(1464,337788664958500870),(1465,75264524642109967362801817),(1466,133606166577322),(1467,14020088505352482938909),(1468,41209759698730543755411676444498329631),(1469,1121515067021918378),(1470,131953610326070),(1471,1121499123834626183),(1472,100617059221639),(1473,37781330205425513064038426),(1474,96768768688273),(1475,14942159955973921529862),(1476,3579064702804949336093),(1477,14905419607257471377442),(1478,8523305598591694094478),(1479,873796744135131270),(1480,133605831155925),(1481,1085497264313819279),(1482,1896081971361939512),(1483,139104597278899),(1484,102816082509963),(1485,1040432681274695830),(1486,8523413684433464967302),(1487,1017924578943811722),(1488,127008157278374),(1489,1139543209896534199),(1490,1139544860371943580),(1491,136904768422067),(1492,1139513522343559215),(1493,12987052816778924843040),(1494,11437499272096421175334),(1495,1134986277444886544),(1496,1098993769745629280),(1497,138544975421470),(1498,12617969311018801094687),(1499,10201538649),(1500,139104126099486),(1501,12987070831177165439005),(1502,131954280759343),(1503,136905574211810),(1504,26296202859679909463449614),(1505,702614872546091038),(1506,8929021365024385925136),(1507,34760196396650438494257178),(1508,7158183480145401471146),(1509,824256599484997767),(1510,9298239962829606625341),(1511,36574286124867380446691360),(1512,133606166544550),(1513,85772310036623),(1514,12550873258),(1515,127008760971335),(1516,14832787602),(1517,138548934877277),(1518,1080966174814773306),(1519,102265051127866),(1520,1135007168165814326),(1521,1089950282312196193),(1522,1090003060883603553),(1523,846779544618786955),(1524,106115422945440),(1525,12550873263),(1526,56825417187140972093505674),(1527,1080949679992332315),(1528,124258371461295),(1529,1393961288191071185033033548271700701973045265),(1530,106115422871712),(1531,102816619372694),(1532,96768768532615),(1533,343028554232107592592524424994280710594576),(1534,623978000163542916935270522895),(1535,100616522227742),(1536,131957033582809),(1537,1121530463741853880),(1539,80274080784414),(1540,1139516821147680944),(1541,139104597409979),(1542,139104932954299),(1543,9150404799260976144438),(1544,139104597450940),(1545,1121523865061171383),(1546,37783211921949165929889821),(1547,16644243545),(1548,23021427492106704062301293791124143246193822269471),(1549,41875732647777006116062008319517605920),(1550,1089954680358510679),(1551,1896078670947868694),(1552,86742825904327641916506138),(1553,76472675504782428916056208),(1554,15503081502),(1555,1139547611231813806),(1556,106394622530856391981580320),(1557,58639839069350577686372486),(1558,38091769232493612047861569022916630747970282078242),(1559,1139545409590984898),(1560,75263159416379038799962248),(1561,14564303000),(1562,139101174423728),(1563,106115490046128),(1564,6369444173130808762021906334605338),(1565,103916198355094),(1566,1117024664487215270),(1567,5050795416506117532223615166316575),(1568,9335173999866346782778),(1569,1121523862913605782),(1570,133603012305062),(1571,1540294300922478614),(1572,1540364119910842390),(1573,1134973634403524694),(1574,1135040155125456982),(1575,1085488469361262656),(1576,10588994084000590200861),(1577,85772310077578),(1578,846779546229465235),(1579,1139543211641413819),(1581,3914970574575776663767414210813974),(1582,1089956880120168541),(1583,7121289990348647784615),(1584,914334090999971996),(1585,12618090908758831259673),(1586,873801694353686703),(1587,1089995916138832007),(1588,1040456322049695886),(1589,133056746537130),(1591,76171476657679193709215774),(1593,1085463728873414798),(1594,102816619511962),(1596,1094478076094898346),(1598,896317493198766215),(1599,1094477526137757831),(1600,102816686727318),(1601,842274297670328455),(1602,12618117945200002408470),(1603,101167351849095),(1604,824254950485901447),(1605,846779546565165203),(1606,102816686727334),(1607,1040432681274720431),(1609,15435964446),(1610,11437499272096421175318),(1611,139100771729562),(1613,9187564043226314096814),(1615,101167352037523),(1616,139104932995265),(1618,1139516821147631786),(1619,1035908187906162735),(1620,1139544861982597307),(1622,100065758928919),(1623,136354877866031),(1624,702641815480746077),(1625,10469466139),(1626,837755296490446875),(1627,102264782405655),(1628,79167052046361),(1629,139101174431904),(1630,13087752347),(1631,11806780977473848311855),(1632,11437373169657520111647),(1634,139104530219195),(1637,138554573168781),(1638,134703195054263),(1639,710595718614070529746301829142),(1640,9187564043224166629529),(1641,15435825199),(1642,1099011913835569335),(1643,1819515829424324652),(1644,19647110815760756311769105),(1646,138554573078571),(1649,828762947891437703),(1650,1040432681274515591),(1651,103366643630227),(1652,123617129618052973334986786),(1653,6899789433930282745942),(1654,846779546229514387),(1655,1715907196183052336),(1656,65288783485255803557019783),(1661,2535578529251983184164326329368607),(1662,15435964502),(1664,1121530463808970936),(1666,1085494519024451751),(1667,124258371362955),(1669,16174915754),(1672,96768768655375),(1674,11437274089915626496022),(1676,12953452577),(1682,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241442782ff199d 0x21c2e187930e26 0x2d4a043c281021e 0x2e2417f88a39842) (w 0x1dcc45f870702a2 0x11c14080870efa 0x108c15c8acc810f 0x1c9439382ff08ae)) (q (w 0x21c380873b0e62 0x137c0d78087808e 0x119e042818908ce 0x137e3d580a30f5d) (w 0x13c42798c390f5a 0x16f42df888f0b26 0x1dd43948151109e 0x173c3d749978312))) (q (q (w 0x13cc54c8c390f56 0x16f42df888f0b26 0x1ca40a8884f0f66 0x108c3c5828112e2) (w 0xa040c489970f62 0x11c364878b0eea 0x173e04284670f4e 0x1eb43d58ad10f5d)) (q (w 0x13c42798c390832 0x164c2de888f0a2e 0x1dd40a08a0f0b7e 0x28c43d849718e52) (w 0x1ca43ba870b12e2 0x1e9c3c585cf035e 0x11c140818908ce 0x4a46214467810a)))) (q (q (q (w 0x1e5c25f85cf8aca 0xb4c27884f30f32 0x13c42798c4092e3 0x119c4b88280932f) (w 0x13cc60d4971810a 0x308442c4a1989e2 0x23a418081511493 0x2ff42e784f309e2)) (q (w 0x173e14082d30312 0x1b5c36a8aad146d 0x1204227876696a7 0xf9440782fb0cba) (w 0x13942bf4c0590b2 0x316628e84809837 0x22425084191809 0x13cc2e78b530482))) (q (q (w 0xb4c140818909e2 0x10e41aa8a408b9f 0x23e4678537011e 0x25c423380850b9d) (w 0x173e0a888a28873 0x233e14088fb07ca 0xbfc47e8aeb0e31 0x301445183e4980b)) (q (w 0x13c427988cf02a2 0x215c4e648a38502 0x228a602c2df04c6 0x2140c48439035e) (w 0x10e64b8846705a6 0x25c421c8189128d 0x270466944398502 0xf9411d82430fce))))) (q (q (q (q (w 0xb4c0c487ed0602 0x1e4c2338281048a 0x10e439880850872 0x108c120886c8873) (w 0x26041108b5490db 0x21b436381af0e12 0x115424086670b8a 0x1e543c687430312)) (q (w 0x113c54749718846 0x1e6c638cb3118db 0x25c43cf8c77865a 0x13c427987990f2e) (w 0x1e343a182810312 0x214023879d0846 0x114441d49718872 0xf1c48a84810586))) (q (q (w 0x203c305865d0796 0x1b742118c7b90b2 0x1f443fb87571016 0x2fea648c30105fa) (w 0x90410e86cb0da6 0x203c42d421d89e2 0x87464883330c16 0x230c531421d97fa)) (q (w 0xfc438e85f90c9a 0x182c30687cd1016 0x2f6c46a83330846 0x23ec2e783f191f6) (w 0x173e0c4821d035e 0x96c15584a30a11 0xc8c2bd828b0c4a 0x108c0448c7a8a13)))) (q (q (q (w 0x1b5c3a887f10f8a 0x1b525fdc2fd1006 0x1ff25fecaad0a12 0x31ee2798a3f0a12) (w 0x197463d842318b1 0x2fec5fe859f101e 0x13cc27883e505f6 0x42c36b4bfb8502)) (q (w 0x203c2cf86db155a 0x2fec15983350c16 0x142a085c28109e2 0x8ec1208973155a) (w 0x119c0c481bb0216 0x11c21c89710b9e 0x25ce042828109e2 0x200c38c84231711))) (q (q (w 0x15fc2278b309713 0xcb421184e511fe 0x23f438687030e3a 0xb9a47ec2fb05fe) (w 0x182c42d85f9044a 0x23f45fdc3331842 0x13c40a88b8917fb 0x1c625c4c28109e6)) (q (w 0x54461082ff11fa 0x6bc5c4822110b2 0x62427884f312e6 0x11c21c89710b9e) (w 0x2e0a2e7c0850502 0x308442c8221044a 0x2b7a47ec30102a2 0x167c284880f0566)))))) (q (q (q (q (q (w 0xa040c486d10376 0xb2c1f241bb8f26 0x6ec0d7871305fe 0x1f9456787930312) (w 0xa0427887e709e6 0x13c43f385a3010a 0x1e4c47e87ed0502 0x21414081890b9e)) (q (w 0x12342a841bb88ce 0x31c439c44918922 0x13cc39b873500ea 0x108c395872109e2) (w 0x62463785098e76 0x10e404280470502 0x6ee0dd87310376 0x28e409481e10ac9))) (q (q (w 0x10e616982ad0556 0xba457d81f71a15 0x10e425f82630aca 0x13c427987ad0f56) (w 0x223c0a882d30f46 0x1b240c4859f0b7a 0x21c469287b28aa3 0x1eac21c84bf04c6)) (q (w 0x1c2c27884f30f5a 0x1ea40c48551035e 0x119c14087a10e8a 0x2140dd878b0f4e) (w 0x113c54787ac8873 0x1ecc32e8481079a 0x1b242cf8865101e 0x1eca233c7a70312)))) (q (q (q (w 0x21641968225135a 0x1eac2e285990f5e 0x13cc33383d70f5a 0x115c24089d509e2) (w 0x54423381af0e16 0x108c3c582810312 0x21402384390f62 0x1eb2042c1bb0f4e)) (q (w 0x2143944439963a 0x241c36e40858376 0x33041598b531a02 0x230c2c9860b0cba) (w 0x16f42df880f11c2 0x1b5c365819d141e 0x98c49c41bb8daa 0x164c30582a70666))) (q (q (w 0x2fb2233c5bf101e 0x28f22a8cadd01de 0xbec18d86dd175e 0x6ec09d85cf8aa2) (w 0x89c36786d70daa 0x13c40ce89a10112 0x2b120ddc28109e6 0x11ec224490788aa)) (q (w 0x118c40083d706b6 0x1f140878907100a 0x13c43ed880d0ea2 0x16fc45485bd11c2) (w 0x92c14089150566 0x6740c1880f0c16 0xbac2f68a9688f7 0x203c32e854d0902))))) (q (q (q (q (w 0x202249cc19d0306 0x27bc1ad836d105a 0x1ffc47485650832 0x22a4087893908aa) (w 0x25c60ce81830b7e 0x23bc3f0886b0ac9 0x60c407865d12e2 0x1474224486b833a)) (q (w 0x23c21bc43707ae 0x13c423d886b07de 0xacc2de88e109e6 0x60c407860b122a) (w 0x1592047c19d0502 0xdc3c1847b897e 0x2454159808f0f02 0x182c14084f309e2))) (q (q (w 0xbec0ce8183101e 0xd6c20c855e811f 0x1b6424181c907ae 0xdd405184a9095e) (w 0x2b742a881550d12 0x1b54362810f097e 0xbec04786cf0dae 0x22a414084f309e2)) (q (w 0x6740dd81830b7e 0x2d4c48386dc811f 0xacc36786cb0d82 0xccc1988241047e) (w 0x60c407860b011e 0xa0427984f1033a 0xf2c024408f8376 0x16741878215014a)))) (q (q (q (w 0x2e1c2c189070c0e 0x169c0df81cf083a 0x16fc2e084671152 0x4ec16e810f169a) (w 0x92c120814b029e 0x15c0ce89150566 0x13c40ce89150566 0xbec17a828109e6)) (q (w 0xb6402b40498276 0x124305880f169a 0x67408e82fb05ea 0x4ec14084f309e2) (w 0x1f640a487e08093 0x21dc08783ef0fb6 0x13cc278819d0092 0x1592024c2810482))) (q (q (w 0x1e0c052c4bf05b2 0x13cc2788781006e 0x173c36a41498502 0x4ec0a480490dae) (w 0x5740ce81bb011e 0x12614084f309e2 0x1b742b284191569 0x1b5c36a8b53097e)) (q (w 0x234c245408f8d9e 0x52613f8c7f0766 0xccc17d86c31631 0x2240c1880f0c16) (w 0x6ee1408241033a 0x203456e8ce50d01 0x10dc0dd41cf9216 0x245c32a84f302ca))))))) (q (q (q (q (q (q (w 0x182c19982fb039e 0x6740448183101e 0xa0427882d30482 0x23bc666856082cb) (w 0xbec0a481650f6e 0x60c407860b0666 0x242c27984f1033a 0xa04044824105a6)) (q (w 0x59409d8b1a82cb 0x124169890b011e 0xa0404284f109e6 0x17b445f4049833a) (w 0x67422a84810846 0x202c211863482cb 0x60c41881648377 0x106c4eb4165833a))) (q (q (w 0x6fc21188bf0842 0x165432e82290902 0x9040ce85c1101e 0x1e1a0dfc4550112) (w 0x1dfc3a0877710da 0xbdc0fb81bf169a 0x2240ce81650276 0x22fc62c878282cb)) (q (w 0xa641058228837f 0x250c3fa87550c0a 0xccc0df894d0496 0x1654305865d122a) (w 0x57416e85c1101e 0x5940dd808909e2 0x8a210ac19d0482 0x7dc2ea82c303aa)))) (q (q (q (w 0xbdc5c38b590bc6 0x4ec08684e50cce 0x22fc3c38783037e 0x60c0c287410eee) (w 0x5940dd8215169a 0x90427984f1033a 0x306c3f041658112 0x1f6c064844f08aa)) (q (w 0x1f5c3a5877b0fbe 0x13c40ce81650f6a 0x43c22a8c2882cb 0x2fcc3f041bb8376) (w 0x1f5c3a5877b0fbe 0x184c44081bb0f6a 0xbec18d856b0666 0x5960ce824102ca))) (q (q (w 0x2ebc18d8aad0afd 0x108c15c845f089e 0x1b3c36286db021e 0x596278819d02ca) (w 0x1154240825b14f1 0xa0404489170cce 0xb2c12741bb833a 0x1ff20ddc19d0376)) (q (w 0x1f3c4018a070c82 0x19cc25541bf8636 0x6ec18d81bf0846 0x245c33384f309e2) (w 0x6ee0ce82810112 0x1f7c3ed8ba316d1 0x13c40ce81bb0f6e 0x6ee140804902ca))))) (q (q (q (q (w 0x2cc4088833b0db1 0x1b2c36e8baf156a 0x1b6c21186d50d82 0x242c0a486d8837f) (w 0x2d6422782b31662 0x6fc18d8aad0afe 0x1b2c36086db0846 0x13cc0b281bb0d9e)) (q (w 0x1240ce828109e2 0x24e409d89f48093 0xbac2b288e9081e 0x1dc20b2c19d17b6) (w 0x43c38387890286 0x6740b282b319b2 0x59627984f10112 0x145c2278c1b0e31))) (q (q (w 0x6ee20c803705d6 0x182c383880f1301 0x67466c8915021e 0x2bd40dd41bf8112) (w 0x13c40b284a1006e 0x1241408089033a 0xf5c56886d882cb 0x1b5c27984490daa)) (q (w 0x106c470860b1092 0x16f440784190842 0x2b2c0a184570a2e 0x1b0436986c50d7a) (w 0x67414081650d96 0x19fc3f041658092 0x203c30583330616 0x1c4412080891302)))) (q (q (q (w 0x67414081650d9e 0x115c5bc41658092 0x164434e41bb8e0e 0x1d5438e83070a2e) (w 0xad42b587cd0fea 0x6740df810f0572 0x1c4422b80c8837f 0x1ed43eb874b0fbe)) (q (w 0x1af2064c19d037e 0x32436786db1462 0x67414081650376 0x1c3453b40c98092) (w 0x15c424782170616 0x158c47485270ada 0x108420d83c70aca 0x5965ed84810832))) (q (q (w 0x115c38c8aeb0e2d 0x59425084190902 0x67414084f109e6 0x245c35b866705a6) (w 0x5960ce82810112 0x243420c84a10fc1 0x1c4422b89810902 0x245c33382d302ca)) (q (w 0x5960ce82810112 0x21b42408c6d0e3d 0x1c0c38e87190846 0x13c40ce870d0e2a) (w 0x1ff424389ae8377 0xf441eb8423100e 0x50c22b84490902 0x199c32a84f30376)))))) (q (q (q (q (q (w 0xa040ce8089122e 0x188451989148377 0x10c421683c70c16 0x115c4c08481101e) (w 0x1f5c3a587df0e22 0x199c0b281bb0f6a 0xa041208089122e 0x13cc0474165833a)) (q (w 0x23e169890b09e2 0x88425d88450669 0x260435e8457033a 0x199c07b86150b8a) (w 0x1b6c21184810e46 0x1b3c35e8457011e 0x3240ce828102ca 0x18ec33e40498092))) (q (q (w 0x15b41d484e3079e 0x16f416f88c30612 0xa9c50180c6811f 0x188c2fb836f073e) (w 0x29542c786b70c56 0xd241a586988193 0x70c5024165868e 0x59452a80c90d6e)) (q (w 0x1fbc25f87f08193 0x43c507814b0192 0x23a4293808f0ed2 0x108420c85650ac6) (w 0xb640ce84810836 0x23427984f10142 0x6ee14082270116 0x5940e1848f12d5)))) (q (q (q (w 0xc2408782a70ada 0x158c47487690a4e 0x6fe159819d0aca 0xa9c1a583d7018d) (w 0xdc5da810f141e 0xcd40df81d58832 0x17dc45788c30666 0x197432f86150b8a)) (q (w 0x13c40ce81bb0cce 0x884045808d09e6 0x23c20ddc281044e 0x112422581c3073e) (w 0x23842c9813b054e 0x6fe2de85bf08ce 0x8560ce87650901 0x17dc45781d50941))) (q (q (w 0x854333865d0b8a 0x23416e819d0376 0x6ee14082270116 0x133c57d8bd50ac9) (w 0x326c28384e706aa 0x75640288e90ffe 0xd5410ac34f0951 0x115458981d48497)) (q (w 0x23c5a6424f889e 0x15942b187690a4e 0x164c660408f833a 0x2d3440f85bf043e) (w 0x75214cc19d021e 0x1204210808f0942 0x1da45a6880f0cba 0x6ec17582d90aca))))) (q (q (q (q (w 0xa0427884f3049e 0x3302047c0a1033a 0x2aac2b141bb913e 0x13cc1ea87d883ab) (w 0x158c1dc8afa849f 0xc5c555817902ea 0x2ba183c0ef05b2 0xb64127430f80fa)) (q (w 0xa04047824f89e2 0xcee20c8516811f 0x201a047c08f0091 0x1a6450183d1136e) (w 0x231c315839f06de 0x3242c1858f0a4e 0x1ff40df8a0f0296 0x108420d87f50eaa))) (q (q (w 0x59416e819d0846 0x25aa064c10f08aa 0xc243fa87550b8a 0x120446a82b90cce) (w 0x11540b280c908be 0x22c046810f033a 0x6740dd83348193 0x139418d864082cb)) (q (w 0x257440187fd1016 0x89c06481650572 0xa0427884f30442 0x67457188768377) (w 0xe7c1eb8444837f 0x273c34d86230a62 0x43c22a8a55037e 0x2d342de88c311c2)))) (q (q (q (w 0x108415a82b9033a 0x28fc32041bf8836 0x1ff427888030636 0x6fc24042b589e6) (w 0x1d5415a880b08aa 0xa6415c895d0fea 0x2d34407865d09e2 0x16fc454841d033a)) (q (w 0xa0408781bb169a 0x2e1c0c041bb833a 0x199c18485c5038e 0x117c24088d50586) (w 0x190215ac19d08aa 0x74e18d84e503a6 0xc241c586150bfd 0x120446a81090cce))) (q (q (w 0x74c3c48455056a 0x13cc11087830f02 0x1d043bf819d09e2 0xea6140808d0eee) (w 0x53446a8a510669 0x52c08685830b1a 0x17140c18185029e 0x115424086670c2a)) (q (w 0x74c3c043d5833a 0x1e2427884f30f06 0x22fc3c383a907aa 0x6ec3bf87410eee) (w 0x231a0ddc08f0502 0x72c21689d1073e 0xa94240837f02fe 0x11542ef864d1102)))))))) (q (q (q (q (q (q (q (w 0xcd43f0860b0c26 0x674110822716d6 0x22c3a587d70f6a 0x16fc10f888482ff) (w 0xea60ce8185103e 0xbd462681f705c5 0x60c09d8a5505ee 0x182c306880f1186)) (q (w 0x1f5c3da819d066a 0x10b421887e109e2 0x1d2c3eb814c85c7 0xb8e18b82e2829b) (w 0x4d40258ceb1251 0x24ec02a80f10266 0x534286850b0396 0x1ed420c82e30476))) (q (q (w 0x1f643bd87b70e96 0x115427887db09e6 0xcd2171c0f70fc2 0x53c30a81cb029a) (w 0x2a7424081830cce 0x1f8422a83a905c6 0x1d2c3da819d16d6 0x1f7c45d877b02fe)) (q (w 0x12414080850376 0x2ac4405414d811e 0x59406482630572 0x13cc11082271352) (w 0x3260ce828109e2 0x280428b81bf1015 0x1f343fa87550e3a 0x13cc06482990572)))) (q (q (q (w 0x3260ce828109e2 0x1e1c54380fd1561 0x3260ce82810192 0x2dac4c08c510fc1) (w 0x22ec388819d02fe 0x534064877b0fbe 0x73a047c281011e 0x3260ab890b05da)) (q (w 0x122c00b81e10429 0x9c45bf82ab1412 0xb4c48581570192 0x3f614084f11636) (w 0x19ac340848b13cd 0x5360498c870782 0x9fc63f848b0765 0x23a40968b2482ff))) (q (q (w 0xb4c0ce813b0d6a 0x9fc13282ac8377 0x158c32388e8837f 0x183420c88c30aca) (w 0x2c6417d833311aa 0x13cc278819d0442 0xb7c4c041cb97b6 0xbba0e7c19d160e)) (q (w 0xbec0e788e9025a 0x6ec0df81cb1632 0x13c4169819d17b6 0x4ac250412d89e6) (w 0x56403280af17ee 0x13c4279814d010a 0x4ae169890b0502 0x325a0a6c20518e9))))) (q (q (q (q (w 0x93c096812b04e2 0x12404780fd0502 0x4ae11d80b281fb 0x55c0aa82cb02fd) (w 0x6ee13f86b1025b 0x1f040dfc4231661 0x72e3fe87fb0e9e 0x19b432d8609037d)) (q (w 0x6fe0e58ce50d0e 0x11543ff8ce51129 0x77401f41cb837e 0xfe0258113012e) (w 0x55c0aa82cb0395 0x9c450441cf89e6 0x6ec0e78b1a840b 0x8560ab8cea839f))) (q (q (w 0x73c3ec803f1636 0x14740df41cf89e6 0x5540ab831b0192 0x13cc278812d0596) (w 0xa040e78ba91636 0x26c464640c9833a 0x1cc5ba84db0786 0x5643fe809300e2)) (q (w 0x562039c90b15ca 0x1ca096c00b001a 0xa04279819d0596 0x1f6418589da80e7) (w 0x1cc3ef87110fc2 0x3f4064819d17b6 0xa042798049011e 0x9c418c88d280e7)))) (q (q (q (w 0x44459b41cf82b2 0x1cc0e7824f84fa 0x12404780fd0192 0x1a1c572887c80e7) (w 0xfc10241cf9216 0x3f4064819d039e 0x23c0a6808f0092 0x53604782cb00e6)) (q (w 0x28e40e7c2890261 0x6fa102c04b0226 0x5fe485817f1962 0x5fc4f88ac709b1) (w 0x81427884f31752 0xb2c064819d0502 0x21407e8073029a 0x2f02024c08f0092))) (q (q (w 0xbc0e740738572 0x23e0898a39055e 0x56a064c19d1831 0x203207ec00b001a) (w 0xe641e1414d890e 0x2bec4f7836d02ff 0x3bc09a8419006e 0x6fe65e813b0106)) (q (w 0x1e640e7c8fd1009 0x1872102c4f1033a 0xbec31c8c210f2a 0xfa41bd817d079e) (w 0x113c1ce807d068e 0xbac57d89ef176a 0x3bc09a8419006e 0x6fc0c185bf1152)))))) (q (q (q (q (q (w 0x21465e80fd116e 0x284278813b033a 0xa0402480470192 0xc3c61841bf85b2) (w 0x136a132c0170096 0x994171c35506a2 0x113c43f4265840e 0x5d40bb813505f6)) (q (w 0x994005807b0236 0x2352176c0ef033a 0xbec148844f15e6 0x158a177c17502ee) (w 0x2bec027830f90ba 0xbbc03e83a99862 0x20c11082ed002a 0xbbe0778281033a))) (q (q (w 0x994176807b0255 0x19ac24584b08257 0x24c04b83c103be 0x342c1d4412b8256) (w 0x54008820703bf 0xa0427982050256 0x11c04280c905b2 0x2252064c1bf0092)) (q (w 0x4ae0ce889b11fa 0x11cc03e83630751 0x6fe07782d902ea 0x16f46108c2d04d5) (w 0x1d44400884f04ce 0x67461387830fe2 0x13cc27885690a9a 0x11c44fb426582a2)))) (q (q (q (w 0x32f416c84a10752 0x5e422782ea85db 0x3bc250832305de 0x310413282ed05b2) (w 0x13c4023819d0056 0x124042828109e6 0x11c42be402b8192 0xb642a283230752)) (q (w 0xdac26285648193 0x3bc0bb426595f6 0xbb6102828085d7 0xd9c07880510271) (w 0xb4c177cafb04ca 0x10de12d89c0881f 0xdda233c0d910a9 0xbb42078365086e))) (q (q (w 0x1ac44580fd197a 0xdde169846702b6 0x1ac1bb81df04b9 0x119c0ad807100ca) (w 0xb4c0248085197a 0x3c467840658056 0xb4c57d826505de 0x4c00a812a81e3)) (q (w 0x96c285412b801e 0xedc1dd82ea83bf 0x4ac17680f103be 0xb4c1d440f18502) (w 0x282414381be85df 0xbac1db82ed146e 0x4ac07882ef00fa 0x124140808500ca))))) (q (q (q (q (w 0x2e7a015c02b05a6 0x1961aa801306a2 0x308a078cafb0941 0x3c423880ef0646) (w 0x19406440f180ca 0x124042802b01e2 0xac0ce8c3e8057 0x67450c40c98092)) (q (w 0x67414088cf17b6 0x228c4cb40f185a6 0x3c4169819d0502 0xae024802b0192) (w 0x115421182b908bd 0x1dcc3cf879d021e 0x23f440540c9833a 0x594095c2b901e3))) (q (q (w 0x1e220dfc19d0502 0x6fc3bf877719f6 0xa042788227044a 0xae4180880a837f) (w 0x674087829910ee 0x67447e878885d7 0xbb40df82ea85db 0x4ac14c41bf8502)) (q (w 0x32417681bf0442 0x326023819d0502 0xae42788ae70f31 0x6743b9879d0846) (w 0x1ff432088028257 0x13c415c895d147e 0x11dc14c41bf89e6 0x308430582fb037e)))) (q (q (q (w 0x5440ce884f101e 0xcb46388784837f 0x1ddc45f87830f02 0x13c427981bf0e82) (w 0xa0406480470256 0x67404340c9833a 0xc2452640878192 0xad446a83350212)) (q (w 0x23404582210c2a 0x108c24083d50cce 0x1e543cf879d08aa 0x3260ce87430f1a) (w 0xf3a078c19d01e1 0x120431c837b08a6 0x197417e85c9082a 0x203c61082c31152))) (q (q (w 0x1d5c3fb85030b7e 0x6740a888fd1036 0x4ae21180a109e2 0x72c200807b02f9) (w 0x9d4139804f087a 0xab4098813505f6 0x67416580ef07ca 0x6741f8812b01ee)) (q (w 0x2922095c0f109e6 0xca438741bf833a 0x54442d81bf0b7e 0x8ec110850d0966) (w 0x87407884230256 0x67414082050192 0x1e5c2118c768193 0x1d0c3c6879d0f32))))))) (q (q (q (q (q (q (w 0x4ae191864081e3 0x13c44018a3f0f9e 0x2ff414084f30ffa 0x13c40ce880302a2) (w 0x42a0e5c28109e6 0x25e419a410b833a 0x216c4268228840b 0x7242c1838b03f6)) (q (w 0xb0c157858b038e 0xbec17e82050566 0x6745fd421d833a 0x187431c83ce8453) (w 0x12041f4837b08a6 0x124420e8413082a 0x203c41188a90cba 0xa66211881b0b7e))) (q (q (w 0x2204240844f0a85 0x98c11282e90c02 0x12441a5821c844b 0x7ec22988c9089a) (w 0x197417484810382 0x203c44788e11046 0x89442d85bd0b7e 0x43408482ad04c6)) (q (w 0x814159829901ee 0x2840a8822905f6 0xa04278819d0216 0x3c40e58b890846) (w 0x13c427980850192 0x11c01580870502 0x1c72084c19d0092 0x28fc40187fd0c82)))) (q (q (q (w 0x42e27984f10f9e 0x1974085842312bd 0xbec17f83291046 0x216c0df85bf101e) (w 0x3c4084822102a2 0x21427884f30192 0x21c023819d0502 0x4d2015c0490056)) (q (w 0xb641d4404981de 0x1eec51b808789ce 0x3c61be8d008193 0x3243688cd90566) (w 0xa043f6830b0e26 0x13cc3f387e5048a 0x43c3f5828109e2 0xac3ea80850efa))) (q (q (w 0x1f9c07887e48213 0x245a078c4f109e6 0xb4c078410b8112 0x1fac08482810056) (w 0x3243f240f18056 0x32627884f30fce 0x3c40c781ad0e26 0xac3f58281010a)) (q (w 0xc345678a3681e3 0x13cc06487e70fca 0xa042b586d109e2 0x3c43f58085021e) (w 0x42601587d50efa 0x1b4449688570ad5 0x6fe0648280821b 0xab407b88b30301))))) (q (q (q (q (w 0xb4c3f6890f0122 0x6fc12289050e26 0x1f541408085021a 0xac3f582d301e2) (w 0x9e446e40918212 0x1faa078c31706fa 0x63c38981ad037e 0x2460158091010a)) (q (w 0x1cc1518221133d 0x182c55c4073821e 0x25c025880f016a 0x4ec0aa8017141e) (w 0x2b74039826305ea 0x43c66c86d10f76 0x15ea039c3170502 0x2b3c18c810986fa))) (q (q (w 0x1df42e180730012 0x15340158281010a 0x27a41318a9e8013 0x1fb40dd87e90a52) (w 0x1ce3ea810b0d2a 0x1eec0398acf1675 0x136444c40738502 0x1fb4485808f159e)) (q (w 0x32fc48a830b0566 0x1c4c4c0880f0c16 0x214368808900e6 0x1f5404880090502) (w 0x9f467640738056 0xfc18b8add1132 0x23e14084f30fca 0x1832085c7bb16ad)))) (q (q (q (w 0x247c1988529075a 0x4fc18587050566 0x1c4c09e87ed121e 0x1cc047810b120a) (w 0xac3ea80910012 0xa8c49189e88013 0xa543f482630a52 0x1ce077837d01e2)) (q (w 0xdac1f184190819 0x134c4b283bd16c2 0xf0c03e816f09a2 0x25c0258375015e) (w 0x2f541428155002e 0x1eec56e80731252 0x74c3f6877d0faa 0x1f9418b80ef06fa))) (q (q (w 0xa0427884f30fce 0x43c0c78713035a 0x2142e187d50efa 0xac00480910a9a) (w 0x55c0aa889880e7 0x1c4c04781ac8123 0x1cc0158009031e 0x1f9419687e88013)) (q (w 0x13c42798c390fce 0x1fb4039c79302a2 0x16fc447859311fa 0x5441408a0f0b7a) (w 0x1f543be80090f26 0x2284197408f8056 0x333c0c38221044e 0x21418080c90b86)))))) (q (q (q (q (q (w 0xac3be81510502 0x1f9c32087e48193 0x1eec27884f3159e 0x6b406480f18fda) (w 0xa043be810f011e 0xac00487930faa 0x42656781088217 0xa04086c8fd0fda)) (q (w 0x4f601580090f26 0x4fe15681110765 0x17f4294869113d1 0x98c13a82e50fd2) (w 0xb2c1be80ef052a 0x1f5418081bf0fd6 0x4f40d680f102a2 0x1e4c14080850216))) (q (q (w 0x1ca078c02b0012 0x432039c88f0b26 0xa040788713031e 0x3c601580090f26) (w 0x324085c3230fd9 0x243c9808f035a 0x1f543be810f01e2 0x1cc2df408f8056)) (q (w 0xc940c787490b7a 0xa043be808f0e26 0x3c401580090faa 0xa0447e810a80e7) (w 0x3c401580090f26 0xb9c2fd8416811f 0x136c3f481f707ae 0xf0c1b684a7027e)))) (q (q (q (w 0x44444c839b0126 0xa1c33c82ad01ee 0x13cc3f2803f0596 0x24e17d87d50502) (w 0x3c4039808f035a 0xac004879302a2 0x30842cf86d0811f 0xbec0a882810126)) (q (w 0x1cc0478713031e 0xac004879301e2 0xb644e58b508013 0x326c51b84cf09ce) (w 0x13c427987370e6a 0xae004872d0502 0xdb434f8b210785 0xf5c29488410aaa))) (q (q (w 0x13cc39a80750e72 0x55467340738846 0x69c3808073180e 0x1cec63782b9035a) (w 0xa0439787250056 0x2439e84550012 0x1cd2039c0090e4e 0x24e03a808f89e6)) (q (w 0x2ee439b86410e69 0x1c0439684f109e6 0xae410280c9834e 0x1cbc473873b0846) (w 0x15f426787be81e3 0x3c4140410b8af6 0x1cc00487250012 0x2dfc56e866880e7))))) (q (q (q (q (w 0x39420c8b550e02 0x39639e82d31216 0x1cd401f824f0cd1 0x1cf450a81ad09e6) (w 0x2b74397873b0846 0x1cec2118b550e02 0x396072872f0e7a 0x3c608981110cd1)) (q (w 0x3943968bb91675 0x1cc39380090502 0x2bec59a40738012 0x1314273836b05b2) (w 0x396396850d0a16 0xcaa086c2d91435 0x12cc39c84dd126e 0x31bc28680750a16))) (q (q (w 0x1cdc11d84f30e6a 0x4f639d873d0486 0xa0439781bb8056 0x1c9c39b8b670012) (w 0xa0403982430476 0x11543ff41bf8012 0xae421185568383 0x8ec072813c8397)) (q (w 0x1cc12187370e5e 0x1cda072c0090502 0x90c393872d1746 0xa0403981bf01ca) (w 0x24c39c40738012 0x208c2aa89370127 0xae4211832f0c1e 0xbec140802b0e76)))) (q (q (q (w 0x6ec004872f0e4a 0x24140872f0e4e 0x21bc38e402b80e6 0x4f621188d481cb) (w 0x1c9a0ddc4231599 0xac03980090632 0x6fe18b80728057 0x1c045aa8ccd15e5)) (q (w 0xb4c39e872d037e 0xaaa0dfc0090056 0x1cdc286827103c2 0x2dfc0df823b0486) (w 0xac16980090502 0x2d5418b8700837f 0x1cbc39d84230e7a 0x27f41598ae483c3))) (q (q (w 0x108c39e8701034e 0x90435f83170e76 0xa040df872f03c2 0xc6401580730012) (w 0xae004872700e6 0x12fc0d680870a0d 0x13cc39b8735128e 0x1462039c72d09e2)) (q (w 0x20ea043c26707ae 0x6fe3a887f10f8a 0xa044a380731785 0x1ce01580850012) (w 0xa4060815316e1 0x11fc1ad8449088a 0xf5c35788af0c9a 0x115403a87391292))))))))) (q (q (q (q (q (q (q (q (w 0x108c39084f30e6a 0x1cc39e873b0602 0xb7402380090502 0x32428440298056) (w 0x11c004828111ce 0x1ce014802b05ba 0x14240d383230e01 0x11c004828111ce)) (q (w 0xa4039802b05ba 0xae48785728053 0x2600480290e61 0x120c24380870f5d) (w 0x1eac279875c8053 0x30651a826480e7 0x1582039c00900e5 0x130457640c98a76))) (q (q (w 0x78613c899c82a7 0x157a0fdc1c917ad 0x141c24184e715f6 0x89c3d684bf1936) (w 0x1e8c3ae83d709e2 0x2ef2102c7a50eea 0x81410ec7af0146 0x2a6460542058eba)) (q (w 0x144c29385290f66 0x16343c5866f038a 0x89c153826904ce 0x192432185f70d1e) (w 0x1e843a283d706b6 0x46a112c7a50926 0xa1409c81350096 0x2a4c4ce80f304f6)))) (q (q (q (w 0x1eb451a815306d6 0x8943d7848709e2 0x1e8c10287b10846 0x2343ba87a5021e) (w 0x1ca404486c90116 0x28d457d42058eba 0x1d7427887ad16e6 0x17140c342258f46)) (q (w 0xa40a886950453 0xc1c3854029821e 0x2d340c381910276 0x1e9408787a30f4e) (w 0xde420942438e52 0x16fc34788a90a26 0xa43c582430b7a 0x89424184f10f5a))) (q (q (w 0x1e94087875d07ae 0x1cc39482050eea 0x87404280090f4e 0xa600480730eba) (w 0x14a414a826313d1 0x2aac07783171252 0x1c2c3c581d30f66 0x64409d81510f5a)) (q (w 0x1a3c5a6818709e2 0xd6c32486430b8a 0x8143ba810f0eba 0x108c04280730e52) (w 0x1e9c3d280290f62 0x33a45b041d38012 0xc0c1e9836d0c46 0x112420a839f06f6))))) (q (q (q (q (w 0x23844548685070a 0x16f42df8455111e 0x54419681870f66 0x1e843a287a905ba) (w 0x121c3d28423021e 0x54c0f0836a843b 0x1e2c2438a350f46 0x1ebc27887ad043a)) (q (w 0x81401487b103a6 0x1dd43ae87a7010a 0xa603980090e52 0x3342042c1910e15) (w 0x1d745de815385a6 0x1cc01480090f46 0x225c485862483a7 0x1d7454c84d50736))) (q (q (w 0x29b428c41e199ca 0xf5c454869106b6 0x5446368448840b 0x1e941eb87290f16) (w 0x136444b421d8f5e 0x2a643d6821d1216 0x120c102865109e2 0x108c3ae8ce503c2)) (q (w 0xb2c3d787b10f4a 0x54426e8a5883c3 0x225a10ec78b0c4a 0x242c58d822582ae) (w 0x112410286508487 0x1e2c10e81510906 0x1e941eb87290486 0x2a5438582cb007e)))) (q (q (q (w 0x14a422a8b310322 0x1d143d781e10f66 0x108c39484930f42 0x1ec401480730f4a) (w 0x2600487a703a6 0xb2c2438275027d 0x2601480730012 0xa60c8819b0d79)) (q (w 0x1ce14382910a41 0x17620e9c5a50e79 0x17742be41e18622 0x6d456442058a7e) (w 0xa40d286be843b 0x6960da81e08053 0xf6a121c1911399 0x231c00285290c7a))) (q (q (w 0x12041f3862d14aa 0x9160c68712800b 0xab451c8111002d 0xad60da898c849f) (w 0xb0e140895918dd 0x12241cc806d1a15 0x1894318853f08ea 0x15fc2bd840710e2)) (q (w 0xad2036c4e5063e 0x12fc4f142b584b2 0x31bc50a873505b6 0xcec3c042eb8e7a) (w 0xbb668085630e2e 0xa3414882870586 0x13cc318802905d6 0x1b415a80270502)))))) (q (q (q (q (q (w 0x63447942c38012 0x1cc431882870e26 0xad416186d10efa 0x24036802705f6) (w 0xbbe31880088587 0x30413281e90911 0x30617685470a76 0x16fc44785930445)) (q (w 0x15dc0a8884f0b7a 0x25645bc8263021e 0x87401482eb0182 0xbbc279890f004e) (w 0x24140806500da 0x7a60c885168183 0x30600482d50181 0xcf462d829d1139))) (q (q (w 0x1f9416a877d021e 0x30439887ed09e6 0x24140806d0586 0x13c434040c1804e) (w 0x99618f80088447 0xcfc19e81b504bd 0x1cdc0c88abc853b 0xb6c27881090e32)) (q (w 0xa0413282ef053a 0x42606080270012 0x90c2f582db05bd 0x20140878191060a) (w 0x1e643c187190e6e 0xbbc48784f10fce 0xa0401380c10212 0xd9402840c18012)))) (q (q (q (w 0x4b445b8475026e 0xb5417a85490526 0x139455489450af6 0x328418a81a518ae) (w 0x146060800913f6 0x14418a82d50539 0x249a028c0c10012 0x2562084c1b5009a)) (q (w 0x3041408c6f16c6 0x27a132c02900a2 0x1f8436780570112 0x78402687110e5e) (w 0xa448784f705b6 0x14414084f30c62 0x15e00480c1034a 0x197454680050895))) (q (q (w 0x16f440788e11186 0x2244c083c70796 0x1f5c3ef86cf0286 0x1c4439787e10f6a) (w 0x243c014805704ca 0xa0427b81a50c62 0x1602880c10012 0x13c43ed81e703c1)) (q (w 0x3040048281000a 0x13c43f3400580a2 0x13602681e080af 0x30402880050faa) (w 0x115c38040058012 0xbd4469815880a3 0xc7c03689451216 0x2400282cf119a))))) (q (q (q (q (w 0x14167831f053a 0x1d6c014406d8012 0x31bc397409f8312 0x28ac25f808e8183) (w 0x13439383050182 0x1cbc10e86bf013e 0x2bf4380806d0e7a 0x2cfc0048005059e)) (q (w 0x167c18282de813f 0x1c443f086cf0f22 0x1960328152834b 0x19438b41538daa) (w 0x149c3f78a5480cb 0x2c242b184bf11d2 0x12041a483d30832 0x230c32e844b0892))) (q (q (w 0xf2c2de880f11c2 0x22403281431302 0x13dc0d284f302a6 0x196167821d0052) (w 0x18c403281f103c1 0x121c131813e80cb 0x12ec36386d51a4a 0x1b7436586d30d82)) (q (w 0x108c432413f8d7a 0x54e38f87090e3a 0x202c3ce83050709 0x12041eb8423100e) (w 0x223c470865d0892 0x50c4c085bd101e 0x13cc09f808902a6 0x6966268a54827f)))) (q (q (q (w 0x10b4218829f1186 0x167c43282630b7a 0x1e443ef8d25060a 0x1d2c3da87d70d9e) (w 0xa409f87110fc2 0x52417d89c683cf 0x12041f381a504fe 0x2384461865d0892)) (q (w 0x60c2de880f0796 0x1ed43f087110286 0x1b3c04487df0fae 0x1940f3890b009a) (w 0xb3c27b821d0052 0x14318890f013e 0x1782032c06d0012 0x18c404f81498322))) (q (q (w 0x30120d2c00900ca 0x1c643cc8d25060a 0x20143a887f10f8a 0xb3c0d284f103cf) (w 0x14318890f013e 0x696032806d0012 0x694084c10903c1 0x696032800900da)) (q (w 0x200c14c80f71875 0x6d4278833f0f32 0x18c4167813f0142 0x243c04f8149057a) (w 0x1b400480050c62 0x19408481a500ca 0x2192032c06d0012 0x98c1d6409f8336))))))) (q (q (q (q (q (q (w 0x238446186ab14c6 0x167a084c305111e 0x1f9c10e86d1031a 0x42608485bd09e2) (w 0xb3c084804d0f25 0x1c4c482890f0faa 0x1439887ed0c62 0x24036828100ca)) (q (w 0x26034857c800b 0x1baa026c3230a8a 0x1b82032c19d032e 0x1bda036c19d0356) (w 0x305c52b410995d6 0x14447387350e5e 0x14627987210e56 0x1eb2084c1090df1))) (q (q (w 0x13c454c87ab0256 0x1094391870b09e6 0x1e943d180650202 0x86c00287290dd6) (w 0x4fe391871c8257 0xbd44698c530559 0x64436f414984e2 0x684380418d832e)) (q (w 0x1c8a0c6c18d0dc2 0x1be43ed87190202 0x686278821b000a 0xcfc19e8259036d) (w 0xc7c0d082c9034b 0x86c0028051182e 0x42421281a083c3 0x1440f08ca107de)))) (q (q (q (w 0x13c4279821b000a 0x14610d8005031a 0x102a084c21b04bd 0x6144078a8f0cba) (w 0x814080885f0112 0x78610d8005182e 0x1b8c3768c710df5 0x86c0028c1703c2)) (q (w 0x11843ec41e1840a 0x6cc084820503c2 0x13c4279833f067a 0x42602882c90642) (w 0xbc2026c2d10099 0x1cd42bf8075089e 0x1cbc3958bb90e42 0x140268c170212))) (q (q (w 0x14419084f30436 0x624164833e809b 0x4ac0288321009a 0x146166873e809b) (w 0x1b3a03ac52713d1 0x4ae06081098b3e 0x197424084550fc1 0x4ae3c8812b101e)) (q (w 0x7860c280890d8d 0x7c637f84351015 0x1ed4388859f00b1 0x1e4437887e10e96) (w 0x243c10d80050182 0x305a02cc6670b8a 0x1aea102c21b000a 0x8760a8859f1356))))) (q (q (q (q (w 0x78610e8cb703c1 0x14cc02086750909 0xf2c08085cd190a 0x1bfc3e887f71016) (w 0xe9c2288455175e 0x16bc454865d0902 0x7842df880f1046 0x86c002812b0182)) (q (w 0x10610d8005182e 0x4263c881090e5d 0x1cf437084251429 0x199c2e2810903c2) (w 0x1e2084c21b000a 0x1e651d8c130516 0x27c1e684190fb6 0x1e4439787e10d9e))) (q (q (w 0x9d42438a088257 0x18bc40481e1943a 0x2ecc5d786ff0112 0x87610d848108aa) (w 0x1064212807912ad 0x104084812b043a 0x6240d9821b000a 0x106164833d067e)) (q (w 0x129426185ef0785 0xa2c2a382ab1412 0x10641028c131476 0x1e65ed821b0902) (w 0x13c40d081e71031 0x4265ed821b000a 0x1c9c3808cb301c1 0x1e432f81090e7a)))) (q (q (q (w 0x6940db80ab17b6 0xcfc19e81890082 0x10610d80050592 0x1e637f84250fc1) (w 0x452084c1b30291 0x9c40aa82ad1472 0x2fc397412b9636 0x4ac0db41498d9e)) (q (w 0xcfc084821b000a 0x277a020c0410592 0x4262b08d010946 0x1c8c0a982990e11) (w 0x4fc24084f100b2 0x81c08480c1182e 0x28e407b81150022 0x19e448782ad1412))) (q (q (w 0x1418e82870522 0x10418880410436 0xc740c640598592 0x10410d800500b2) (w 0x66c0d486e08083 0x1afc0cb86ba80b3 0x109437b405980b2 0x1f7c62685708183)) (q (w 0x269c4d541098fc2 0x1ecc061815108aa 0x1ca4032878b0dd6 0x86c002804d0082) (w 0x30c21287a48187 0x1402680410dd6 0x2a1458d40c38436 0x1c8c333870b0b8a)))))) (q (q (q (q (q (w 0x1e9421281010902 0x19437587b308aa 0x1402680410e52 0x10fa020c0c30436) (w 0xf345d7404d8a8e 0x4ae0d98aae8187 0x10209fc321169d 0x2243174153864e)) (q (w 0x69627286248343 0xd6c0f3c8ab1035 0x8760198478840b 0x1c7212fc1510f3d) (w 0x1d543fa880b1a4a 0x32d2132c79d0f9a 0x26ca149c18310b2 0x13cc37b42998222))) (q (q (w 0x1c740c88264853b 0xd441cd8016853f 0x1be421287da857b 0x1ba421287908587) (w 0x1b7c212871085a3 0xbae261843e85bf 0x310a176c297084d 0x35462a42ef859a)) (q (w 0xc1e2478a7685e3 0x3492184c48f0c7d 0x1244299430d8322 0x34606e80d0864b) (w 0x27f2194c1910e45 0x11fc3da432b834e 0x2582196c3470f92 0xb2465d433b828e)))) (q (q (q (w 0xde627787e486ef 0x147a1c5c1011399 0x13bc3f343a986a6 0x15e0a98056875b) (w 0x1ed21dec4f11001 0x13bc3fe43cf883a 0xf6e13e801687ab 0x1e4a1f4c3790fcd)) (q (w 0x4521f7c7910846 0x26c34340d581aa 0x102e431850c87e3 0xa436882450e61) (w 0x103612a898c848b 0x108c3f0440f8502 0x62c38944278fda 0x8d40fb82e6886f))) (q (q (w 0x99613287ea887b 0x117e3cb84ef0f31 0xb92230c4f10501 0x11c618284678282) (w 0x121637d818b0e35 0xcf2247c2c90eb5 0x108c3f344a584a6 0x1e72253c8030fb6)) (q (w 0x8ac17944ab87de 0x1c3a25dc2710556 0x138e2df84d9892e 0x140e44b82c51315) (w 0x1426032806d0e51 0x144e3d584ef0f59 0x145e34084ef0cd5 0x191228ec4550231))))) (q (q (q (q (w 0x554112451f88ae 0x89639481910e16 0x1ca21edc3db05e9 0x9f417c4085810a) (w 0x13f452345318402 0x67438045338a02 0x1cd2042c085034e 0x19a22a1c7ab033a)) (q (w 0x8940aa8551833a 0x154444b4225810a 0x10f62cc843c8aa3 0x5a2afc28902f5) (w 0x14c410084db06a2 0x15ae540881a8acb 0xf6a0dec1bd02f1 0x13cc3fd4571963e))) (q (q (w 0x37606e8a108aef 0x14922c7c28b172d 0x8922cac0d901b6 0xa02112c08502ae) (w 0x26405a459d994e 0xcc441f82e48b3f 0x15ba2d2c6130c02 0xbb402e456f923a)) (q (w 0xbb663084da80bb 0x1dd22d3c1ff16b9 0x544224429b8536 0x173e40d864f0b83) (w 0x1cc22eac3010231 0x176602c86f31972 0x1ca22eec31d03f1 0x62e38586eb0316)))) (q (q (q (w 0x1ae22f0c1950dbd 0x1e8a2f1c147060a 0x14ec50f45eb832a 0x17be12c898c8bdb) (w 0x16f41c2c88f0709 0x17860c785e08bf7 0x1e9c389818f0e61 0x95c11b4085810a)) (q (w 0x181e45381808bff 0x199a304c3651691 0x29944e6462b932a 0x32cc172463585fe) (w 0x18ee12383348c73 0x1784370819f0e01 0x50c593418b8316 0x1c40aa80168bc3))) (q (q (w 0x122a31ecc791652 0x894048463f82aa 0x18fe0ab863e844b 0xcc411d82fb1791) (w 0x191e5ca85be8c83 0x1cea320c6410669 0x1c9232dc7eb033a 0x31e2335c77d033a)) (q (w 0x2522038cb2900e2 0x1cea339c2e51296 0x2f54156426584ca 0xcc11c467584e2) (w 0x19f613e82a9002e 0x202233fc0331911 0xd541d446899942 0x32b402e87248753)))))))) (q (q (q (q (q (w 0x178e22e85e280bb 0x105a34dc03d18f9 0xa1c504469d9156 0x1ad64468aa28d63) (w 0x1ae60c0881b1969 0x164235ec20105d9 0x2db42b146bf8582 0x2645f146c1859a)) (q (w 0x1b2e26983c28d87 0x2a6c0be46d38962 0x2c008811482fb 0xfd405d892e8dbb) (w 0x1c0e1e687e887eb 0x3e409080bb0301 0x3e60b780ae8177 0x1db20b7c2590779))) (q (q (w 0x14a382c80109e2 0x8ac369438f871e 0x1284403470f845a 0x1fa420c8c1d0846) (w 0x1a2634488068e2b 0x210a38bc4550889 0x22bc209472383ae 0x2b0c04d80168eb7)) (q (w 0x9f406982f88ecb 0x1dc613e82ad0ed3 0x261240cc67f0229 0x207e64285291162) (w 0x12c241dc52715ed 0x1043d3483f83b2 0xa9c0fd84168083 0x2ec20fdc5931152)))) (q (q (q (w 0x1132420c3d107ae 0x15144de484587ae 0x2136071873a9093 0x15ea327c64f0899) (w 0x156e5b385050ab6 0x92a42ac26305d1 0x8341734857897e 0x91c14d420d842e)) (q (w 0xa6e13382a6842f 0x15142b1828d0ab5 0x139441e455b90e2 0x3fc0ca8b6e90bf) (w 0x21965ea856290c7 0x804320486b8a8a 0x21be1e98b4290db 0x7f243fc42b14e5))) (q (q (w 0x18c1d083970bb6 0xb942e0844d0416 0x1a4c2cc865305d2 0x18e0a885190d2a) (w 0x20840fec1951355 0x65430a85c50662 0xa4414385228417 0xc4425d833c872f)) (q (w 0x28a413c8c668977 0x22ec67781088bb7 0x12240ec84a30ac2 0xe4c4ec41098f4a) (w 0x42426b84db09ba 0xbe43f0813b08ba 0x2f544e582870632 0x231411d820105f6))))) (q (q (q (q (w 0x63c397410985ba 0x203c4c0872e9043 0x20c41083330c16 0x80417d81090472) (w 0xb7446287a50476 0x208622e8c148213 0x7d2442c45d0fc1 0xc1c25a81cd008a)) (q (w 0x58403b82190612 0x208429788850ae6 0x230c08484870fb2 0x183430881a30b6a) (w 0xc6419787110fc2 0xbcc09d82fb062e 0x1ed43a5820116ca 0x9543d2823b09ee))) (q (q (w 0x1163ef82570d9e 0x1de04a804b0169 0x25643e821519cd 0x1e9205ac1890bdd) (w 0x2d605a810985c2 0x1f6c4c6825308dd 0x2d60848189016a 0x1b3c3ea819b0e5d)) (q (w 0x14343ed40b5816a 0x68e01c8a288213 0x85461541cd804e 0x9c18b87b7039a) (w 0x11546268bce839b 0x1f7c55987e10a46 0xa1416c80f90afa 0x10641598929051e)))) (q (q (q (w 0x3402581330262 0x246c07781cd012a 0xc5c0d787d5016a 0x9420e6c005004e) (w 0x17941e281f5843e 0x7940e385c90c42 0xcd419882a5041e 0x22ec2408431085a)) (q (w 0xd0461887a50fbe 0x113c1dc80a9014e 0x182c32e817902ea 0x16fc40780eb0b26) (w 0xcc0c282150236 0x1d2c3eb87b701ee 0x1dec05080b50f6a 0xc5c39787d5035e))) (w 0x2a60e68083004e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(4,9335174031757284933784),(19,12483739734),(20,85771571437601),(21,14020660488895653052476),(24,69521204522110359302250644),(27,14564114486),(31,1040432129505370247),(32,105565397712943),(34,41210956492128173798057942462054727735),(35,12886425686),(36,7969822190145430036630),(38,1121531011953918104),(40,139104932790455),(43,131954348843055),(44,83572548182049),(46,12215058455),(49,34760233245086644238139423),(50,864774697848676383),(51,16309420062),(52,1121530462466408600),(54,83569393803297),(55,124256626532491),(56,1094478076094898315),(57,16309305533),(58,1666466560019718194),(59,6494042131851751071879),(60,1134990677303369817),(66,12886179873),(67,13651108582384124518455),(71,15435423774),(72,842259452384034912),(73,7650795550),(74,6936818031166034591830),(79,37782510927656667318575121),(81,9187573055923462521006),(82,1121528813870317721),(84,6715321992094548107350),(88,792729751416569992),(90,704545),(93,708186330525489717430808944659),(95,10551749296938616569873),(96,8486186877131357364311),(97,1134986278518661213),(99,34456821090471478885957638),(100,136905507012792),(104,1035943925121343635),(106,98416492470406),(110,116010826260627),(112,8458230325792717672424338740191258),(113,139104932995102),(114,9150404801458388541468),(120,824242854582894622),(124,66799055198962212339302536),(126,12483518599),(132,127555160899670),(133,1139544862452318379),(134,136905506881689),(139,12215058583),(140,4464548965583463874585),(149,1085473625686122641),(150,10470252679),(151,26599578080260235488075790),(158,299610809352780439751368245280),(159,1139516820946133137),(162,136905372827849),(164,10552186175790359248922),(166,133606770761902),(169,106115153797167),(178,240186664156269352916145717279),(183,8929093423720016265263),(185,37783175050991663111733270),(190,626458113327566615858411372684),(191,13758939278),(197,105563586494497),(198,85772108308513),(208,284752808613614140670857125905),(209,842269347720339591),(210,1139543212044009646),(214,9664208929),(221,299610809352780439751368310816),(222,544751652661591744684886229136),(223,72539681625894416395108392),(224,1135033556780458077),(226,23757373539),(229,113643491624268673533354039),(230,6715321992094145429590),(231,623994319481371975225107021855),(233,138548935098401),(234,9187451429043555246234),(239,1085497265454694544),(240,1121529910227558574),(243,1544767109928837142),(244,3579064714899308666909),(248,9298275989428407902297),(250,91882494582084901898870800),(252,136902151209120),(253,1042415336882693115867868577814),(254,10551929459065653248025),(258,34759864332723166975877142),(261,1072112597870639041122626953241),(262,1414190210337841178),(266,842259452384034902),(267,1116998272919207993),(270,8965959893569615552647),(273,1080944184179867695),(274,7084391983756851855393),(276,1950075682826665998),(289,10551974491763392094230),(290,10470162465),(291,1116992773347090489),(292,1711436585662947388),(293,15571148995),(294,8855000171860634304542),(295,7158165463548002771082),(302,72542633510316360774828172),(303,1135009369000501275),(306,76171477058537498595442720),(309,26296202859679909463449626),(310,1378164161762451474),(311,1378164162030886930),(320,1425454),(321,1711436585663037537),(329,10552375365456609140750),(332,101167351931027),(333,11437499272096353927190),(334,126454038126616),(335,623996740063539188497021026335),(346,132504104411281),(349,15435743279),(350,13624295558),(353,1080947480969617497),(360,837753100084912186),(367,702645111263797276),(369,1597610),(373,9187528014428691398808),(374,1017916882429493404),(375,136904768413846),(376,103366643605651),(387,33853944717761840547381292),(388,4132561606654717919266),(390,2535548817783202240660741470543901),(391,9187451438390478127288),(402,62476231120297846563851675032787419202),(404,436897544447172630),(405,4612122915974116999197),(406,188032729415747),(411,8523265060698026549423),(413,3579064712150798041117),(429,1540294300385599510),(430,14794739153262386675778),(439,1468229558448218118),(441,111064164450439),(443,139101174423712),(444,15435964512),(446,16443097184),(450,126039482375448198067478559),(452,133606166700233),(453,86441406101644783734988825),(455,119307213283462),(458,102816082534554),(459,16309174461),(468,16376553667),(469,2767164743340240486406),(470,16106971232),(473,133605830836370),(478,133057014022191),(487,22951780374),(490,136354877866097),(493,58639839069354975732777094),(495,16242082003),(496,14228807826),(497,16242073746),(498,455617245211614288446318968863),(500,16108011616),(503,102262702284858),(504,9150373270768673931384),(505,37783396443450692887576608),(506,16617236399593237087901235419493253126),(517,1117025212095135911),(518,132504104591520),(519,132504104468526),(526,188022327369750),(531,138546787590233),(535,106115490013344),(537,869298093920854161),(539,702614320642777113),(540,1139516266358054976),(542,130872714015405558066536474),(547,127008761110663),(559,131956831895610),(560,1425521),(561,139104933011687),(562,139104530170013),(563,11584825526706189361181),(564,15237920410080050339862),(565,13557153863),(567,11677868118),(568,11585118260681968443421),(569,623985859804967667872587481233),(571,11806208971939372072975),(572,1094477526070509718),(573,1121528813870317752),(575,1540294300385599558),(578,8928926776787827171359),(580,16242229475),(581,124804368777350),(583,106115154313373),(584,206716307021912),(586,12550873115),(590,6715317452202982998039),(592,139104932790425),(594,869298094524981393),(595,136355548889177),(597,136351924822074),(603,3394570222326268510222),(605,869297544769233071),(606,13282160193960348811304),(620,15532703502249109282872),(623,616566984429120633409352024128),(624,124828527693248773672034402),(625,10588976090494949449784),(628,16980222122),(634,213862528630830),(637,8523269561548874842287),(639,9187523495984113320089),(641,58034047809302028981575737),(644,105563317608481),(649,131956831944768),(651,1080990364205138054),(653,127558852468871),(654,4612231007312976248857),(655,34760196378635486537949206),(661,13872496542212319518776),(662,103366643802266),(664,842273747377537171),(665,4464621020978478514208),(666,16980517049),(668,1035927981665935530),(670,136905506832567),(672,13651113095329600725047),(673,1035933474257379361),(680,7084207325725359611937),(684,4464634531228745654297),(685,139104932995288),(686,14564352151),(687,8117414167578976403596),(690,68311208714765065155330182),(691,1585335794821431328),(693,4888360322568326008179209514721302),(695,37783211994006760236449824),(696,58639839069354977142194310),(699,133056342933551),(704,3579082729849386254368),(705,14351864145614343323654),(706,1121528813870129327),(707,1558298802887548957),(708,9187451432892047491255),(709,1747451633954258978),(710,14942159955973048975366),(711,16980345011),(712,1842027226129039394),(713,3449143),(714,133605830647955),(715,3514655),(716,3547451),(717,139104530260151),(718,1035923581605855366),(719,792729752423243912),(720,114857140314784724117061689),(721,16980516913),(722,1059731987518848873676346228762),(723,69520134529876093897367686),(727,3449113),(728,3514649),(729,3547417),(730,3416349),(731,16980476089),(732,3547421),(733,309521584070535900715876286496),(736,1558296054108479519),(737,1116998272918749241),(738,3547423),(739,277330306866276256178097160226),(740,1787984030600593442),(741,1805998429110075426),(742,14499591248083033849922),(743,3394570237169742635030),(744,102816082608267),(745,14352026281799475060742),(746,37783396411922745173434393),(747,222108865839150),(748,10201727009),(749,8375664081012490641543),(750,136902150979741),(751,3383607),(752,1288059732078338073),(753,562990639311306781),(755,3186995),(756,127005405601927),(757,878307482668359705),(758,1121529914053157080),(759,132504104468625),(761,126457260597382),(763,3547447),(764,3383611),(765,86749393237972749889527839),(767,1085463728604979342),(769,136905506881729),(770,307039355139028683867243692060),(771,16926990787607296603275286),(772,14832705692),(778,3547457),(779,3187043),(780,9150688575525725470932),(781,3187015),(782,14647165200672710262850),(783,3247018815225405685786),(784,14942313105852063088706),(785,15052993570294320398402),(786,129757540204718),(787,1765467133854670854),(788,3318087),(789,1589803657770450970),(790,3689727158897085054986),(791,34759864332708323501744142),(792,12953297049),(793,133603280773290),(794,19647221536757595215470614),(795,1117025756548620371),(796,1414216048928317490),(797,96723215973969593341706272),(798,73449401725068868234485894),(799,1022419930287661190),(800,792340264944765192415425789984),(802,34760196396650438494257174),(803,1292599621294293048),(805,828762948562706567),(806,3383643),(807,157785422118938),(809,3514715),(812,76472675500278829288685715),(813,136347495440417),(817,1711436585461579836),(818,138553901154351),(820,80273610948638),(821,100059920646177),(822,1089951383434608754),(824,6752197464743073595478),(825,309521584070553912365539541018),(826,102816619511958),(828,12685074598),(829,1121523312620339286),(830,480377259277109102104450097290),(831,824254950485975175),(832,1080944184179867760),(833,702641815480746012),(834,1558296053571608607),(835,1116972981198831736),(836,8929309605296813834354),(837,3579060201952221806617),(838,1445753894462185570),(839,3416435),(840,3449203),(844,3394592767815082098710),(845,109413756493959),(846,1292580927314640918),(849,129757540417736),(850,1896143544348737592),(853,1414199006430904349),(854,10551929455767185514521),(856,1035931830493569198),(857,11806208973589243494429),(858,1418684465659994141),(860,10552375365456609140758),(862,1017916882429534364),(863,123616354697175889837572121),(864,136903694672038),(865,8929012340232945541217),(869,124807858708622),(870,9187564043225710215321),(873,1040440377050710158),(878,10201784459),(897,133048558297105),(898,133057014513778),(903,1040440377453437099),(906,1139543754282836055),(907,1558314197057159242),(913,842273747377438855),(927,139104932790456),(932,10551929453568162258973),(941,1860035030454779926),(944,4243192538101029683222),(946,7158124924003725492367),(947,139104932823228),(948,842273747041968275),(949,16926990841650492131713038),(951,139104530170044),(952,842274297670353043),(991,134156727894237),(1020,1080990364070625377),(1030,16108011694),(1031,3383583),(1032,2629919),(1033,1445673074652561430),(1034,1292568831210160160),(1035,19647258394216945615585302),(1036,6752296554381175873682),(1037,1288061931168718870),(1038,86447346525242053827764246),(1039,37783396492984789082775574),(1040,4612208471722049142813),(1041,3449209),(1042,3088705),(1043,1445722008624889912),(1044,36574286156377732283760672),(1045,102261024088091),(1046,133606233923782),(1047,13557612559),(1048,2892063),(1049,3088695),(1050,309517654212968340240143351840),(1051,7121289990348647178270),(1052,131951059804190),(1053,1094477526070108243),(1054,1933507),(1055,1040455772025577647),(1056,1098976172056436819),(1057,102816082608270),(1058,1558308698827866138),(1059,828762948495417479),(1060,139104932823256),(1061,1441214007528063008),(1062,139104395132958),(1063,10551929455768729026591),(1064,86441775162645191313514527),(1065,94012136865822),(1066,1414228693244788762),(1067,136905372786883),(1068,1288061931168718862),(1069,10551974495063806042126),(1070,1121531011081502914),(1071,16980517059),(1072,11437526296992653131814),(1073,2398324453952576544793),(1074,1121530462130888874),(1075,10551974489564368805902),(1076,19647258443765338347929626),(1077,1139547609419440298),(1078,96721223748140275230769184),(1079,103375185313602399407611976),(1080,16980517096),(1081,1139547611231568050),(1082,139104396001482),(1083,19647258394216945615552526),(1084,37783211944482009621430304),(1085,1139513522008596634),(1086,80273610948694),(1087,12618117929806504124441),(1088,3514721),(1089,2892097),(1091,309517654212945806846964482062),(1092,3121473),(1094,2842939),(1095,3416379),(1096,2580767),(1097,4612208481068501950493),(1098,1134987379708313724),(1099,864771402066083904),(1100,80273610948704),(1101,837749804301860922),(1106,2810167),(1108,3449175),(1110,26599578080260235488083990),(1111,3383639),(1112,3088727),(1114,1292563332980850710),(1116,819735405792378934),(1117,1116998272918667321),(1118,1040432131183337622),(1119,136351656386614),(1120,2892119),(1121,3416445),(1122,106115556360250),(1123,14315123807345938333762),(1125,846779546028261515),(1128,846779546229497995),(1129,103366643826827),(1130,29319845722916825407553568),(1131,129755929600175),(1132,1085473625686343855),(1133,1135043453593067613),(1135,136904768463032),(1136,3416411),(1137,2842967),(1138,103366643761299),(1140,9298280537558256320614),(1141,1558308699163516954),(1142,9298028305192797995054),(1144,247614305056154502556540813318),(1146,16108011715),(1147,1040432130981970062),(1148,1089997560506671187),(1149,1134992872366907451),(1150,4611978784841914384415),(1151,8929061886975671803965),(1152,15503745190),(1153,783706608773414958),(1154,85768349671451),(1156,103366643867818),(1159,16912711773),(1160,1425511),(1161,1396207697397170198),(1164,3383667),(1165,846779546028187787),(1167,37783211921949166198521888),(1168,126456052432950),(1169,3039543),(1170,103366643761203),(1172,12550873242),(1173,96768768688267),(1176,247607956756593337525648572422),(1177,586850076478031976435410927754),(1178,13872496542762679066649),(1179,1135043453391888414),(1181,8892398124748299206850),(1182,139104530301116),(1183,4464580488031405129753),(1184,103366643826863),(1190,96718529974000387191210001),(1191,139104396001450),(1192,102816149790862),(1193,139102985822269),(1194,139104597450972),(1197,864757652734271518),(1201,11585073225236054728730),(1202,132506990731465),(1203,1090003058870198289),(1204,16175136817),(1206,1693481561116835896),(1207,1139544860908855483),(1210,869298093920878737),(1211,1396207697464320022),(1213,132506655146185),(1214,7084252354570109820987),(1215,1117025214578606280),(1217,16712007896),(1218,13872496542762007986201),(1219,9187577558973267247304),(1220,96218408665227),(1221,684627416971264024),(1222,12953452704),(1223,1080970025119252624),(1224,1094477526070542490),(1225,1441255788969852960),(1228,103916131205270),(1229,1094477526070411414),(1230,133605831123122),(1232,6715398548333900587023),(1233,1589839395724034140),(1234,1292581477406097430),(1237,10551929440923711389721),(1239,1094498968359362743),(1242,3394534208372723671062),(1243,134156727935186),(1244,1292566082363932698),(1245,6752197464743610499168),(1247,11806479192865420607517),(1248,136905372786864),(1249,132504104624303),(1250,136904701657289),(1251,126039482614154373628395546),(1252,931027632500050764523907579929),(1253,16443203754),(1254,10551803340134145040406),(1256,1558314197057093658),(1257,1562802403186245664),(1258,3579082729849385910298),(1262,15167996043),(1263,138554573078698),(1264,3514711),(1266,16926990841650492131721238),(1269,1544752266454679566),(1270,26599578134303431016497166),(1271,26599578080272879938953242),(1273,12987052816778924392473),(1276,106114684551321),(1279,1121530462130856089),(1281,4243165515952637394966),(1284,1035929081647349934),(1285,1990851),(1286,16309346514),(1287,10551929453568162258970),(1289,307044495029306091031447011394),(1291,10588976081698453446681),(1294,136905506963639),(1295,1121530463808970968),(1296,134156727894201),(1297,1121530463943147736),(1298,127008761045127),(1299,9150666051479267770566),(1300,842269348726972551),(1302,106114683740217),(1303,869297544366366874),(1306,16175087821),(1307,136905372827879),(1308,101167352135815),(1309,1121530462130938039),(1312,134156727894228),(1313,36272091640008663909163026),(1314,1441249191900184608),(1317,14564352155),(1319,1139540462862344379),(1321,7545972555182002948031948809470034),(1325,36574249208858482286215193),(1326,106390084339080283384422432),(1327,157786093273114),(1328,12765673883391505096730),(1329,114860719424487788795879453),(1331,1139544860908806301),(1332,12618009843415447429145),(1333,7158129430352400441490),(1335,134156727935154),(1336,36573216146123571549315086),(1338,849303339624973870246088081440),(1341,916178996508921049908308009042),(1342,7626953570371634206016490371997718),(1343,10551929440373620023313),(1344,86749319432977109074837529),(1345,4021727996733640753158),(1348,136903694680181),(1349,13556883499),(1350,1558314196050108445),(1351,16980517084),(1352,4280162592940008030282),(1353,133606166700245),(1354,12886081569),(1357,1139532215182966941),(1360,16107307038),(1362,100067235995702),(1363,116009685147786),(1365,134702725046426),(1366,1139541007517220880),(1367,1085473625686147217),(1369,14564352146),(1371,6973711533054597242934),(1373,132506721984657),(1375,139104530219186),(1376,819734304602726454),(1377,96218677297287),(1385,1139516821147566234),(1386,9335169524304802750481),(1387,12550750362),(1388,100067437764751),(1389,102816082411559),(1390,103366643654795),(1392,1135039062660972746),(1395,76473449966252761090031648),(1396,1135039062661112010),(1397,139104932995303),(1398,1044962122311057582),(1399,1139544862318362829),(1400,12282282134),(1404,37782510927659966658904096),(1405,1121515617918664857),(1407,129755929501835),(1408,1121502421899804825),(1409,136905372786904),(1410,136905372664009),(1413,11806479192865622130720),(1414,11806479192865622065184),(1415,139104932921527),(1416,139104597278907),(1417,139104932823227),(1418,136905573990583),(1419,136903694917815),(1425,136905506881719),(1429,136905506832571),(1430,25942769225122153478127861994331950864809295323162),(1431,12550791322),(1432,2332729673507802039258933757231136),(1433,127004733939783),(1435,100617260572822),(1436,139104127139936),(1438,1085491769238945986),(1440,16443203738),(1441,103375185313602399407587400),(1442,16980345037),(1443,1292601818035249181),(1445,93696068076206599713513494),(1446,10551929453568162258958),(1453,517249969341432039186687935647780430217282),(1454,8486322025257252274310),(1455,1139543211440177346),(1456,571996609764109550677930729494),(1458,102816284008602),(1459,16980517040),(1467,14020088505352482938909),(1469,1121515067021918378),(1470,131953610326070),(1472,100617059221639),(1473,37781330205425513064038426),(1474,96768768688273),(1475,14942159955973921529862),(1477,14905419607257471377442),(1478,8523305598591694094478),(1479,873796744135131270),(1480,133605831155925),(1481,1085497264313819279),(1484,102816082509963),(1485,1040432681274695830),(1486,8523413684433464967302),(1487,1017924578943811722),(1488,127008157278374),(1490,1139544860371943580),(1491,136904768422067),(1493,12987052816778924843040),(1494,11437499272096421175334),(1497,138544975421470),(1498,12617969311018801094687),(1499,10201538649),(1500,139104126099486),(1501,12987070831177165439005),(1503,136905574211810),(1506,8929021365024385925136),(1507,34760196396650438494257178),(1508,7158183480145401471146),(1509,824256599484997767),(1510,9298239962829606625341),(1511,36574286124867380446691360),(1512,133606166544550),(1513,85772310036623),(1514,12550873258),(1516,14832787602),(1517,138548934877277),(1518,1080966174814773306),(1519,102265051127866),(1520,1135007168165814326),(1522,1090003060883603553),(1523,846779544618786955),(1524,106115422945440),(1525,12550873263),(1527,1080949679992332315),(1528,124258371461295),(1530,106115422871712),(1531,102816619372694),(1532,96768768532615),(1535,100616522227742),(1536,131957033582809),(1537,1121530463741853880),(1540,1139516821147680944),(1541,139104597409979),(1542,139104932954299),(1543,9150404799260976144438),(1544,139104597450940),(1546,37783211921949165929889821),(1547,16644243545),(1550,1089954680358510679),(1551,1896078670947868694),(1552,86742825904327641916506138),(1554,15503081502),(1559,1139545409590984898),(1560,75263159416379038799962248),(1561,14564303000),(1562,139101174423728),(1563,106115490046128),(1566,1117024664487215270),(1570,133603012305062),(1571,1540294300922478614),(1572,1540364119910842390),(1573,1134973634403524694),(1574,1135040155125456982),(1575,1085488469361262656),(1579,1139543211641413819),(1582,1089956880120168541),(1583,7121289990348647784615),(1584,914334090999971996),(1585,12618090908758831259673),(1586,873801694353686703),(1588,1040456322049695886),(1589,133056746537130),(1593,1085463728873414798),(1596,1094478076094898346),(1599,1094477526137757831),(1600,102816686727318),(1601,842274297670328455),(1603,101167351849095),(1605,846779546565165203),(1606,102816686727334),(1607,1040432681274720431),(1609,15435964446),(1610,11437499272096421175318),(1611,139100771729562),(1613,9187564043226314096814),(1615,101167352037523),(1616,139104932995265),(1618,1139516821147631786),(1620,1139544861982597307),(1622,100065758928919),(1623,136354877866031),(1625,10469466139),(1626,837755296490446875),(1627,102264782405655),(1632,11437373169657520111647),(1634,139104530219195),(1637,138554573168781),(1638,134703195054263),(1642,1099011913835569335),(1643,1819515829424324652),(1646,138554573078571),(1649,828762947891437703),(1650,1040432681274515591),(1662,15435964502),(1664,1121530463808970936),(1666,1085494519024451751),(1667,124258371362955),(1669,16174915754),(1672,96768768655375),(1674,11437274089915626496022),(1676,12953452577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2075881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc29981f510c1 0x18142f385e50a52 0x41c0f7858b0b92 0xcc40c28557041e) (w 0x17142fb8823066a 0x2f3c33386610c2a 0xacc3ef87a50902 0x4c461882d50832)) (q (w 0x113c1dc80a70266 0x1f5c3db817902ea 0x1dec05080b50e96 0x1f540d7815d05ba) (w 0x20c01383170e5e 0x852053c0a9039a 0x2a60e68027012e 0x3ac04b8be710f9))) (q (q (w 0xc5c0e680a9014e 0xa3446f40a7804e 0x3ae05386f08153 0x159a064c2d70191) (w 0x36c1f041079346 0xbd4292899d0267 0x5d6243827900e6 0x3aa0e3ccfd004e)) (q (w 0x1f72075c711056e 0x80443541cd838e 0x13a457d802708de 0xadc37888bb0f6e) (w 0x9c10087a50ef6 0x29c13041e588de 0xbec1858bc90e22 0x235c46184dd0ae6)))) (q (q (q (w 0x2bec2b383990cbe 0x13dc05a87b70832 0x1dec15b86f11176 0x11bc01382010f4a) (w 0x1f843ea8b7b08aa 0x9c237820103ca 0x24920f2c8bb0566 0x7d62ef82a10402)) (q (w 0x1edc128c60b10d9 0x11bc3d281e5016a 0xc640fa42e1804e 0x9c237877b05c2) (w 0x76c56141f583ca 0x11745308c1485c3 0x4ec17082150e22 0x13bc13187d916ca))) (q (q (w 0x182c2ef864d0542 0x2d43db820110da 0x7340f281f50fc2 0x9c237877b0f4a) (w 0x7960c1872e839b 0x318404d8c691195 0x2394170821510fa 0x80427b89df0a5a)) (q (w 0xc4410089df0912 0x9c27b846f038e 0x31a442141f5839a 0x318426d8ca9099a) (w 0x14b40b488e517a6 0xcbe10082f3085e 0x5a4197848905d9 0x10bc14581f50b1e))))) (q (q (q (q (w 0x71c188852d05e6 0x9c23781cd0402 0x1ac561887c838f 0x210c462852d11ca) (w 0x9c23782dd0402 0x9820e6c1c70392 0x73427b81f58132 0x72410082331086)) (q (w 0x71e013846f038e 0x7920e6c3bf09b5 0x15ea0f2c0b50276 0x253a176c3191396) (w 0x7bc2e3432f8402 0x1f6c197802683df 0x272c68043b9838e 0x1f6c3ef820117aa))) (q (q (w 0x252216c027038e 0x1c4204ac3171236 0xb84217c0951042 0x2d412a87a51176) (w 0x153401381c70fb6 0x154c412864085c3 0xc4425987a51176 0x1edc1708bc90a1a)) (q (w 0x71c3ed8027016a 0x10ba170c7e10a9a 0x154c25984ad06ea 0x22ec19a860f1046) (w 0x8ec12a822b0f4a 0x71c3ed80b5004e 0x209c4df442f8a9a 0x153405a87a51176)))) (q (q (q (w 0xacc32381e48863 0x10c418888d905ea 0x9c0e387db0106 0x17430341e58fc2) (w 0xc4446c82b305aa 0x72439781430862 0x25438881e5046e 0x12cc3f0877b016a)) (q (w 0x1f6c2f4887d04ee 0x2f3a04ac027038e 0x7fc04a41e588aa 0x9c0e387db0a1a) (w 0x10b462682e1085e 0x14e204ac3b90fc2 0x1f6c013820104aa 0x80401341ff838e))) (q (q (w 0xa0c3ea42e18a72 0x183426e82839186 0x8ec19a820109ae 0x7fc3d288bb05c2) (w 0x1f8401380b50a9a 0x15820ffc0950772 0x135c5ea89cb0a0a 0x1f7c3ed842d8402)) (q (w 0x10bc1008538885f 0x7fc04a81c7004e 0x1f7c21682e083ff 0x1f8404a81ff0a52) (w 0x71c3ed80270772 0x1a3402240958fba 0x9543d288bb066a 0x1f6c3bd80b50476)))))) (q (q (q (q (q (w 0x7fe0138483038e 0x22ec388845d123d 0xbec18883170f4a 0x1f8462681ff1792) (w 0x1f7c3ee80b50f6e 0x12245ea89cb1a02 0x25410081c70fb6 0x13941764095804e)) (q (w 0x1f6c0138201012a 0x12cc4144095838e 0x1f7c45d81ff8476 0x141a170c50b0a0e) (w 0xb820ffc50b03fe 0x149c3d280b50a8a 0x71c3ed84e50af6 0x6da170c0270632))) (q (q (w 0x96464b8169000a 0x16dc19f8c090516 0xb8418a8a4f1952 0x1f6c04a802709ca) (w 0xafc5e742ed838e 0x1f5400286f1182e 0x1f5422a87df016a 0x28dc3ef8c4d0773)) (q (w 0x71c3ed80950ef6 0x10b617687e10912 0x145434a85c50291 0x98c12c87df189a) (w 0x272c19e8d010276 0x133c5ea82f705e6 0x1f740e387db016a 0x122424180950ec6)))) (q (q (q (w 0xc44216802705da 0x31342b74149804e 0x10b63f080b50572 0x96c24481c70cf5) (w 0x183a217c149012a 0x31344a6850d0d4a 0x96c21787df1176 0x1d8c3bd80b50d9e)) (q (w 0xbb40e387db012a 0x1a8212dc1490f4a 0x12cc141c5530506 0x208c5db8554885f) (w 0x143411d83350c1e 0xc2c38880a7085e 0x31340ff84dd085a 0x1dec05a87df1176))) (q (q (w 0xbb43f081c70fb6 0x29e12d81490f4a 0x3aa216c4e10c15 0x2d419983350616) (w 0x2f5468040eb8ef6 0x133c075842d0a4e 0x9c24187dd146e 0x5243d282ed0fc2)) (q (w 0x29c25f80a904b6 0x25a40e387db0912 0x1f6c24480a7097e 0x25457640a7838e) (w 0x1d8c27987d9014e 0x302c62640eb812a 0x52605a81ff0a4e 0x96e3f08c4d0505))))) (q (q (q (q (w 0x22ec0a484dd09ca 0x1f7c25980270f4a 0x71c3ed80eb097e 0x1f7c259825a8507) (w 0xacc28584dd097e 0x1f6c0758311067a 0x142c2728027038e 0x32a212dc1c70fb6)) (q (w 0x12fc1dc42ed8a92 0x1f7c62682ed0fc2 0x96c28282ed097e 0x1f6c04a80eb0506) (w 0xa0e013877b038e 0x29c12d85050d45 0x71c3ed80eb0982 0x24ec0a440a78506))) (q (q (w 0xa0c05387a51176 0x1edc01384bf0fbe 0xaec07581c70fb6 0x32a204ac0950ec6) (w 0x71c3ed853f09ca 0x29e1708027012a 0x1482075c3fb0265 0x13cc3ec8487050e)) (q (w 0xc440134133812a 0x10645dd87d48293 0x1f8405a88bb0ac6 0xf4422640a7814e) (w 0x4ec1c980950a46 0x182c326802716ca 0x1414143833311ae 0x1f6c05a85390476)))) (q (q (q (w 0x5243d282fb038e 0x9c09982810402 0x4cc24380728267 0x2502099c291012a) (w 0x5d43ec414984f2 0x96e013809509e6 0x4cc12d81490501 0x112099c027012a)) (q (w 0x4cc3bd80730152 0x2204053809504f2 0x8ec17d83330c26 0x1c4414880b50f4a) (w 0x9541468027062e 0x9e44a081c70fb6 0x2bb2013c027012a 0x4cc04a87d9090e))) (q (q (w 0x9c3b184f3004e 0x4cc0e38108804f 0xb5446c4027804e 0x32542a78540808b) (w 0x19542fb810f176a 0xf5c32886911152 0x2ddc54582e6812b 0x1a7c4e440a7860a)) (q (w 0x2a3c3c441098c16 0x13c056817c8267 0x6c1078930815b 0x48c19a80bb03da) (w 0x23c420840bb830a 0xf1c1e588c68293 0x71e138899882fb 0x71c0eb87c70ae1))))))) (q (q (q (q (q (q (w 0x5540ab868084b7 0x1a041008c8a82af 0x96c0e3827111a2 0x96e2e881c783ae) (w 0x1a040e3809d1085 0x71c158825b04fa 0x2ee05d8330838f 0x1a0212dc8130661)) (q (w 0x71c11c867f00d6 0x1eb40c788168507 0x1f1c535823b0622 0x1c6409d873705f6) (w 0xbe414181d702ae 0x9c40e3876901ee 0x8e4035867c82af 0x55c17982f70552))) (q (q (w 0x1ae10081c70f8e 0x55e3ce82b90f15 0x1e9a0e3c1510f31 0x2d1c2f0406580ca) (w 0xaa644884708507 0x3252170c2c90975 0x2d7c2ad43b9914a 0x10b61cd8d068797)) (q (w 0x1224277894f1001 0xa3c19f442f8ff6 0x11be4e5857c8863 0x2f4a256c1130ce1) (w 0x5a407c44b581b2 0x12ee26883c281f3 0x1386087869d1699 0x192286c85f11e9)))) (q (q (q (w 0x1bcc3988065832a 0x222412445098a12 0xd6c3d242498666 0x1fb2290c7af0a2b) (w 0xb0c3f3452580f2 0x1eb45e683328587 0x154e5d987308a9f 0xa022b7c0050229)) (q (w 0x296c3ea405780ae 0x1fa43f5890f120a 0x171e10084d68ae3 0xbc444c81531205) (w 0x9c451c82ad11a6 0xb8616482e10622 0xaac647822b18d5 0x14fc2db8c350516))) (q (q (w 0x2a6a2e4c31f0af6 0x321c0db84d106e6 0x30d412981130cfe 0x163c2e48377055e) (w 0x26222e8c2c90556 0x327c2e880170136 0x240428645d18592 0x15d449945d18ba2)) (q (w 0x6dc06980cd052a 0x5c1398299055a 0x17a6244842c8bcb 0x6da302c57d0a7e) (w 0x15d414a8171024e 0x17a2093c2ad0c0a 0x17940ec812704ea 0x17440eb822b05c6))))) (q (q (q (q (w 0xddc1648c3504a6 0x1cea093c5c9063e 0x120433385c50d5a 0xdde0c0873a82e3) (w 0x1bf43ef8c1702e1 0x115424781890362 0x49c40582e10f3a 0xf1c1e9862c82e3)) (q (w 0x26d42e7832906fe 0xab402a87df01ee 0x6dc13182cf049e 0x11543e787f5053e) (w 0x49c40581710e3a 0x1b6c0c482e10f3a 0x144452141b18e76 0xcec43c80cb07d6))) (q (q (w 0x305c127c30508aa 0x6240d881b504ca 0x202c0b8871d052e 0x6c6170879d024e) (w 0x57c167811f0df9 0x195407b85b9055a 0x47e0a385870b9e 0xcfc1cb86370fbd)) (q (w 0x47c60b83d1059e 0x115439d826504c6 0x1e7438e880b060a 0x93c315411f85c2) (w 0xc1414b811f1776 0x1e7438e81471016 0x64439d411f85c2 0x5c438e81b1023e)))) (q (q (q (w 0x94c014411f824e 0x6340c482cf0686 0x51e1408189091e 0xdfc1cf83e70c59) (w 0x3dc4da85cf0652 0x1541868263055a 0x1f5c3da874b0e22 0x156164887d0e5e)) (q (w 0x98c13a86ab0e35 0x1ce418289c682e3 0xab407b81810e02 0xf5c2e2859902e2) (w 0x12044ea86670cbe 0x32cc16480550846 0x5c613a8b3680ab 0xca41eb80f71012))) (q (q (w 0x1cf438f87e113aa 0xa646598055084e 0x49c08f8631108e 0x1ab439e40558592) (w 0x1f8424086670b8a 0x145a0d8c6ff03e2 0xba424481f713ba 0x270c139827503ae)) (q (w 0xab41578b9b04c6 0xb240a8881b01ee 0x120433385990b8a 0x47c5db872f049f) (w 0xe5c39c429f80aa 0x27540708a6307a2 0x199c2cc8cb30e02 0x197c461865d0c9a)))))) (q (q (q (q (q (w 0x236412640e18902 0x108c12780e1063a 0xb2402a81b1053e 0xa04093811f028e) (w 0xcf406188ec80ab 0x243c247831d0366 0x49c164805508aa 0x23645ee40558502)) (q (w 0xb24247831d0366 0x30e170828100aa 0x9d415680f70d71 0x1e42070c2c905c2) (w 0x2a34070879b07ae 0x199c2e280c30e12 0x1154240865d0c9a 0x49c0a380550f3e))) (q (q (w 0x15439382e10502 0xb8402a84ab05c2 0x7dc1c985e280ab 0x1fb424484d709aa) (w 0xaf457f40c38e26 0x30c1cb80d7154e 0x19e46478a39055a 0x1e4c18f831d050e)) (q (w 0x2062061c2e10592 0x18c40a882e903ee 0x16f444784710e26 0x15ec39887ed1036) (w 0x327c131828b01ee 0xfa40ec8c8f1736 0x30c46c833f0312 0x30e17087930592)))) (q (q (q (w 0x1fb417d831d0055 0xae1648c35067a 0xde4070c1d91311 0x211c14c88990136) (w 0x5ea08fc7e70592 0x34c2768ccb076e 0x6dc08a85e501da 0x7dc42a40ed8dba)) (q (w 0x51e0eb8ac31472 0xac19c811f01d9 0x51c46180c309ba 0x206c2de888f02a2) (w 0xb240c4873101ee 0xae17087930f76 0x1fb438988411519 0x236461a831d0522))) (q (q (w 0x1f5401582551386 0x206c2de88e10592 0x1e4c0c4873101ee 0x7dc5c2402b85c2) (w 0x27342de888f05ce 0xcf438982fb0282 0x1cc401582530366 0xb2417087930312)) (q (w 0xcdc1bc402b81ee 0x103c1a1833f0fce 0xfa2061c2c90436 0xac1568b9b1386) (w 0x277a015c2c90186 0x30dc24481270456 0x2e6c4e1828704ea 0x30e16482af055a))))) (q (q (q (q (w 0x156015821b00a9 0x3b61eb84550b9d 0x23b439b88010fb6 0x2c8a08fcbdd09de) (w 0xb8408f853d0aba 0x95407b802b0436 0x1540c480c304a6 0x15140948008823f)) (q (w 0x47c3fc405180a2 0x954129805500a2 0x30c164802b0672 0xda404080b08057) (w 0xe3c21f81b70dba 0x300c51d84c50252 0x192c06180550152 0xac19e8291063a))) (q (q (w 0x26c070402b8592 0x240464f8847002e 0x146164802b03b2 0x45440c803b0e1d) (w 0x13ec0618051193e 0xb2401581d91202 0xcdc60180548057 0x103c1a1833f0522)) (q (w 0xae10d82c90056 0x1cc41c588910c71 0x1e4c37987d50e26 0x156015805680a3) (w 0x15e01581530501 0x122415584a30c31 0x304429f828b0a92 0xb2418f8ca1034a)))) (q (q (q (w 0x30da058c2e10056 0x122435886250a0a 0xb240f08d010ac2 0x305c31787d48187) (w 0x9640c486d10112 0xb241408c37067e 0x47e01580050de6 0x1fa408f831d0ae1)) (q (w 0x30c39880050de6 0xb84015805706fa 0x29bc50440b18162 0x15c1be80b104ea) (w 0x1762015c2c90056 0x105202bc1890bde 0x30e21280b1820a 0x2b4c2c7816918c1))) (q (q (w 0x273208fc315194a 0x4ec0bb41278552 0xae01580548253 0xf601e803b08f1) (w 0x26ba01ac0350439 0x15600b848b06a6 0x1d6c305414185e2 0x54e1148648828f)) (q (w 0xa62032c11d00c9 0x1c40a041778596 0x50624681ee80e3 0x22412088150305) (w 0x69653a841282f7 0xbd44b780eb0a45 0x108c5e741b1862a 0x7be4ad872483c3)))))))) (q (q (q (q (q (q (q (w 0x6ee39481bb0e61 0x25ba10ec23b1a21 0xc7c3b742298a4e 0x93664987368483) (w 0x1bca11fc23f0b95 0x1cea127c18d086e 0x216a14cc73113e6 0x62a14fc3010bf6)) (q (w 0x1e220bcc18902f2 0x1fb440586ff126a 0x5444dc88588553 0xeec1da84d4857b) (w 0xb3e32d87b08593 0x1dca170c1ef0e75 0xae4401415782ae 0x14e2186c7830f5a))) (q (q (w 0x1e7a19bc50b099e 0xc2e47d87090616 0xce637f81091009 0x9121a1c7650471) (w 0x34121bcc5d90c62 0xc0441a438b845e 0x2e3c1018342871f 0x2e6c64781d90222)) (q (w 0x17340008626876b 0xd6c20b84290c5a 0x116c47088a9089a 0x173c2de85bf08b2) (w 0x1eca000c1511036 0xede227845512aa 0xb2c0bb8847002d 0xf1e62e88088777)))) (q (q (q (w 0xf9e3c0810f0e69 0x11e023802b004d 0x162a1f5c53b177d 0xcc40f585730426) (w 0xb1439d440f8666 0x9d437d44178dc2 0xdfe1bf8b2c886f 0x1644073821102c5)) (q (w 0x39e1ae86230b56 0x6320b1c0770cd1 0x84639885090626 0x1cdc51481db1925) (w 0x2b7412b81550cd2 0x8443968c650a5a 0x11644ba818a88b3 0xd020c5c1890422))) (q (q (w 0x62404282530622 0x19a42ed89de8423 0x2b74472825705e6 0x1cb410d885318ca) (w 0xd06108831705ba 0x2f5433481a30261 0xb7410d885311ca 0xc5c48d872d015a)) (q (w 0x13c2cf40ad81de 0x58a027c72d1536 0x3bc056804f0cb2 0x8441a083171236) (w 0x1562027c1890316 0xae40ff40ad87ae 0xbdc25a82f282c7 0x68e1eb84b68317))))) (q (q (q (q (w 0x6020ffc1511969 0x63c24e421194be 0x258a0c3c293030e 0x16f44478c95145a) (w 0x1502149c5bf0b26 0x1a3c447896312a6 0x4b60968ad68683 0x116639b818f0e31)) (q (w 0x11c639d842b0dc1 0x3a41b7861b0b51 0x48409183ed0086 0x29c42df80cb0b5e) (w 0x48a021c42b030a 0x10c2df801f0b5e 0x10ac07f876b030a 0xb4c672401f857e))) (q (q (w 0xcc41bf84808087 0x16d4305865d0666 0x32e17f85bd101e 0x21b4171c20105c5) (w 0x11e616b8be887db 0x22bc2ef8b4b0825 0x12762438594891f 0x9ae3be826b0e61)) (q (w 0x1e2a25ac5390009 0x206c152808315b6 0x12de2e285f710ce 0x12dc35484fd0aad) (w 0x1bac3d88775042e 0x1eca26ac4f10502 0x159c2ab84d50872 0x10d425b86670d52)))) (q (q (q (w 0x3fc03282170f62 0x1eb221cc6eb0eea 0x12cc3d9887109fa 0x1aa449a85570a52) (w 0xe0c1fa44b7886a 0xa94011808b09ab 0x219c0c081230242 0x12dc2e285b30bee)) (q (w 0x1e843d48481074e 0x3fc03284350e8a 0x219c11382a480cb 0x19433385c50bee) (w 0x1bac07f84390502 0x19610b87750f62 0x338a21cc3110c65 0x2542e044b785a6))) (q (q (w 0xe241b544ed87ae 0xdd436943899526 0x2b0c11b82570a26 0xac020828103ae) (w 0x13ee0158897012e 0x145e15580690b1d 0x11322a4c02b0a11 0xac020444d82a2)) (q (w 0xac0a887288abb 0x1bac1318bca8ae3 0x17142cc8a7f05d2 0x313a2bac1f70056) (w 0x1eba2c3c44f08aa 0xf5c3d884191646 0x161c2e08bab0902 0xac13087a7152a)))))) (q (q (q (q (q (w 0x1e2c36485750cce 0x75c561809d046e 0x15d432a802b112e 0x2b0c3c586c90e52) (w 0x15c4015889703ae 0xa022b8c02b0f16 0x15c62b885758aba 0x15d42c3c09d0e45)) (q (w 0x1e9427d8571112e 0x9c415844fb8056 0x15c621184108563 0x1cda2bac02b1529) (w 0x77a2c5c6d70112 0x18bc39b41df8056 0x162c37c87db1002 0x305c14081df09e2))) (q (q (w 0xcc1e184cd000a 0x2f442c385750562 0x77e22381dd06ea 0x77c158c2cd1919) (w 0xb3464141df83ba 0x1b2c5ea42b18562 0x31fc13f803d0766 0x1bda01ac00d006a)) (q (w 0x1f643fd87350342 0xd460b84f30daa 0xa0400281df0562 0xdca01ac5750b0e) (w 0x77e2648bd509a6 0x5640b3816d04b9 0x13344c88c790a0e 0x2c01583c309a6)))) (q (q (q (w 0x77c01e8097001a 0x3463f827f0766 0x1cea01ec035012e 0x1f7c40386fd18c6) (w 0x1bf40ca873a82cf 0xf5c43f808e82db 0x23c4578108811f 0x152460b82bb0aee)) (q (w 0x2c00684fb053a 0xf4140880d195e 0x2f54155403d800a 0x111c1e184d304e2) (w 0x25c01e81dd06ea 0x75c514403d806a 0xd61588035007a 0x243c18588d500a1))) (q (q (w 0xb345d382aa807b 0x111c600408f83ae 0x2b0c1e184d30d82 0x75c166869b013a) (w 0x17fc03481bc812f 0xa2c33c802b012e 0x75c07e82ab0512 0x25e01a82cd013a)) (q (w 0x109416881270dc1 0xf4028807905be 0x13ec04780970616 0x152411b823b008e) (w 0x98c15780f7001a 0x75c01a82cd0556 0xa2c28b809d0016 0x12dc0eb82cd0556))))) (q (q (q (q (w 0x146002803d83ae 0x1cdc0e381fd0df1 0x25e25f851a811f 0x13c427987990f2e) (w 0xdd40ee8bd081fb 0x49e01e84608213 0x23c1eb81011349 0xb0c40087370df2)) (q (w 0x3427d8051024e 0xd402381090016 0x204440d408f812e 0x97c4d540979616) (w 0x2ffa084c6ff0e7a 0x163c07e866511fa 0x13ec047828b00d2 0xa0401a800b001a))) (q (q (w 0x28e40288549007a 0x1fec00086f6824f 0x1f043f7873511f2 0x145c07e866509e6) (w 0xd4023808f0516 0x1442a4803d0502 0x311415780f71472 0x23f439a4001824e)) (q (w 0x1462798665007b 0x266a000c2cd0001 0x26bc1d980db01ae 0xe6c57f408f84fe) (w 0x2c04d85a681fb 0x6f60898b80824f 0x2c2a0ebc20113bd 0xa1c2af41dd9106)))) (q (q (q (w 0x30606087e483bf 0xeca0fec4250b01 0x10e4244425f84ea 0x8044a8825513be) (w 0xac61888044855f 0x1bea15dc43507e5 0x34041de42df800a 0x164c15381d10ff6)) (q (w 0xac3c2876d0b7e 0x6cc2f0871a83a3 0x17d404485970db2 0x1e1407f82a30ed6) (w 0x1b621f9c1890056 0x7440c2808902de 0xcf40c480ff0516 0xcfc1f982bf100e))) (q (q (w 0x1e143b682630e72 0xb7c0158285050e 0xc54218896e82df 0x4aa0e8c44f078e) (w 0xaec3f4412b8626 0x12fc4048807057e 0x121427987fb09ca 0x142c25987390256)) (q (w 0xac3c28abb04b2 0x1c140db82df8df6 0x1f721e3c76d000a 0x20242b383f3983a) (w 0x1974517816918ae 0x1fa40448867101e 0x1e140c483c70e72 0xb7c36c86fb0056))))))) (q (q (q (q (q (q (w 0x1db40b780050e0a 0x1ce409d80be878f 0x12043338a2f0b8a 0xcfc16b8807086a) (w 0xb7c36c86fb0626 0x1db40b780050e0a 0xca205fc7e9078e 0xac3c280ff07e6)) (q (w 0x1c6c39c87e90df6 0x299a05fc005017e 0x74440483130862 0x1fa405f844f08aa) (w 0xb7c3f48059078e 0x16638280050eda 0x1c6c12c81b31319 0x307427881e91002))) (q (q (w 0x1e143b680050fba 0x2fe39c87e90056 0x27c0f4801f0d11 0x1bec3ee8c1d0d16) (w 0x5440158785000a 0x224278880109e6 0x1fa405f86d90336 0x1db439c80590f36)) (q (w 0x49405c80e880b3 0x5041c3852f0246 0xaec2aa85ab137e 0x2024403823f058a) (w 0x8ec11e8b671382 0x13dc3b687f30ea6 0x199c2d986150926 0x6ac24086611046)))) (q (q (q (w 0x202205fc0590f5e 0x21c426e85270ada 0x201c25f8a371a02 0x2fc19a82b3058a) (w 0x199c32f86151186 0x1643d781ab0902 0x1154547880880b3 0x1db42bb8059089e)) (q (w 0x1bec1f9876d077a 0x14ca02cc0050fd2 0x47c5fa40bf886a 0x1eba092c20117e2) (w 0xcc42141418666 0x34c5b2416f8072 0x5bc3e5866d171e 0xafc15241d180b2))) (q (q (w 0xb7e27787fa847f 0x15821dec2d909fd 0xf1e1008bd51396 0x5021f9ca0f0fb9) (w 0x198a0a0c23b04aa 0x10c617385f90d5e 0xa52058c42b0161 0x8044e5444785b2)) (q (w 0x24d421a8a5c88c3 0xb5440386fb0fd2 0xac46c878505ae 0xb9c17d83010f5e) (w 0x203c44788230cba 0x121602c85bd0b7e 0x1641e684330db1 0x10c417d83050e36))))) (q (q (q (q (w 0xc163f484550fd2 0x1e1424283f30e71 0xc1618288010056 0xc221f9c5011001) (w 0x11542b9839f0426 0x13dc19881eb13a2 0x194c30586af07e6 0xc0417386010bf2)) (q (w 0x1fa418287af1706 0x50402c43058ea6 0xb9c2fc860b16ce 0x1e120a0c3051012) (w 0x149c14582ab02c6 0x201c1158c110b6e 0x2a6c4b28145085e 0x9543d787cb151e))) (q (q (w 0x1ebc47f84e500b2 0x50417d8b6704aa 0xc1440482dd00b2 0x51664787848283) (w 0x1bec2a280ef088d 0x58e15c82b7100e 0xfc115c2cb0769 0x40408786fb0f0a)) (q (w 0x51201fc0590f96 0xcd413182b302c6 0x203c447860b05d2 0x1fec01f81810b7a) (w 0x23fc39c87dd09de 0xb7402c886905f6 0x50440083051012 0x504130803f8f5e)))) (q (q (q (w 0x1c0c40041458476 0xc1621187dc82c7 0xc9c5e2814112cd 0x5163f48059028a) (w 0xb7e0a082df1001 0xb7a1f9c2d30559 0x20c3c2823703b2 0x51402c8183141e)) (q (w 0x1ebc5e289f8828b 0x65c0ce819b0df6 0x2e6a0cdc0590312 0x43c37d87850596) (w 0xb7e02c80f70202 0x54438d83950f35 0x10c609d80590286 0x72440382b902c9))) (q (q (w 0x19d442183c70f0a 0x171c0e883bf0a0a 0x1fa4216820117e2 0x9543d7823b0fba) (w 0x1643fd84ef1002 0x11541c741658912 0x135c21784dd1012 0x5943cd814103ee)) (q (w 0x16411d82550f5e 0x13bc40084890862 0x5963fd87e90336 0x1e6a0e8c1cd0469) (w 0x7440fb82010282 0x20043f4819b02ca 0x1643fd848909de 0xcf401f41658862)))))) (q (q (q (q (q (w 0xf3415985010db2 0x7240ec87850c0e 0x504400816505be 0x16f444782e705f6) (w 0x1fa40cd87dd028a 0x10c402c82010f36 0x1b0c11b403f83ee 0x1e6c0a08801007e)) (q (w 0x10c402c81f70402 0x2f9201fc7e90336 0x8cc0e880990716 0x59402c803f046a) (w 0x294403403f8fd2 0x29620c8c1d0846 0xdec0be88a910dd 0x2940c088ad0b7e))) (q (q (w 0x13d431487dd05be 0x1fcc3e487e90bae 0x59424984310436 0x9543d7819909ee) (w 0xfc02c82570db2 0x1e6a0a0c163014b 0x20242b18b0d08c2 0x10641828715100e)) (q (w 0x5045e283350566 0x604407860b00b2 0x10c43ee816505be 0xfc11d87e90336) (w 0x113c3b38806828b 0xf141e98809064a 0x159c240837b09fa 0xbec0a288ad0826)))) (q (q (q (w 0x19740a08bc50666 0x203c41188a90c16 0x1f2416f81810b7e 0x8ec0b2843100b2) (w 0x1fa40cd87dd007e 0x22f201fc0a51002 0xfc39c4059850a 0x2960ed8a28807f)) (q (w 0x25fa0a0c5050a71 0x323a0a2c36509d6 0x9f41a1416397aa 0xac10081d90f46) (w 0x225a0b1c20102c6 0x59601588f70136 0x10ac290815102a5 0xb3414787b10a46))) (q (q (w 0x44439487a50dd6 0x23dc041816501ae 0x323c01581630f16 0x206a0a9c8bd01ee) (w 0x296c2e2844f02f2 0x1ca429081510c92 0xfc3d286eb0856 0xa3c33c87b1136e)) (q (w 0x34c08880cd059a 0x54c101889701ae 0xac0b1878b03b2 0x33664788bd01ee) (w 0x334005800d09f5 0x1b7427d40cd84e6 0x4740ec80cd15e2 0x6f43d1822a819b))))) (q (q (q (q (w 0xac3ae80cd0dd6 0x44621188ac819b 0x54e20383fb0a45 0x2c2a0b1c4f10dc9) (w 0xbc20b2c3010b42 0x2f4401f4179862e 0x114422988c682fb 0x66e03686f28333)) (q (w 0x2abc4ba81630df1 0x76e1c2803e82c7 0x31a2115c2010871 0xb8c1008343045e) (w 0x239409284cd0912 0x8ac18a8ca90402 0x2fac19e412588c2 0x1a2092c315024a))) (q (q (w 0x3d2115c545050a 0xa52067c409019e 0x7e40b480cf05ae 0xc542a2822b05ea) (w 0x49440640cf9626 0xac092892081eb 0xcfc29a880c82d3 0x6c20fcc125062a)) (q (w 0x24420d8c53f04f2 0x14d419e422b824a 0x9f618a822f84b2 0x3d413e822b0da9) (w 0x22400f812e81eb 0x57427987350ffa 0x62407a80a1036e 0x33c60b81f90502)))) (q (q (q (w 0x7e092802b004e 0xa72050c44f0451 0x5a40928281003e 0x1e0c2278c56803f) (w 0x203c32e83cd0902 0x6a439289a1030a 0x9c60781250d8a 0x3d6067802b0dce)) (q (w 0x3d413e8aa50f05 0xac3be802b024a 0xa6207ac02b00ba 0x181c2fa86e11102) (w 0x72461e412f854a 0x133c227812f02d3 0x2f542db813b12de 0x6241598929051e))) (q (q (w 0x47e268811e825f 0x2fba0d4c46b1159 0xac01381a909e2 0x4940678281182e) (w 0xbb41d884748353 0x6a208fc11f149e 0x47c0978c090156 0x7c07a818900ba)) (q (w 0x2ae0d9802b019e 0x2ac398851f0e01 0x1740d8803f0366 0x9c0678189182e) (w 0x2ae18a822f0056 0x1cc405680a10c89 0x32a2050c6e1109a 0x18bc2938089155a))))))))) (q (q (q (q (q (q (q (q (w 0x68436d411f815a 0x2244f5411f823e 0x47c044c6bb06b6 0x49401382810142) (w 0x2ac0c480f50056 0xfc0678c1709ee 0x286015805d0362 0x4be37981051891)) (q (w 0x28605080ab1541 0xfc04484f1023d 0x305c0c480270362 0xa040158cad019e) (w 0x2ac050812501ea 0x58c0cb8b388113 0x5a419f82b30c0e 0x3d400f805d1772))) (q (q (w 0x4ec29a898f0502 0x2f544948125099e 0xcfc067802b0b6e 0x49400283150112) (w 0x2261498180803f 0x2861a0844f0b9d 0xfa055c44f0681 0x244c1a140cf90e6)) (q (w 0xc4417988e504c6 0x164c01587870f9e 0x239207ac2010b7e 0x200c12a87b11326) (w 0x60c407860b09de 0x8e411980830476 0x1c740c887ea823f 0x47c33a81e2824b)))) (q (q (q (w 0x39a08fc00d0926 0xccc19883a503d6 0x182c3d881610896 0x203c07a85b511c2) (w 0x1094210841b0b7a 0x1e1c0f4810f141e 0x1f3408f87fd117a 0x2dc09d87550fea)) (q (w 0x1cec09280d901a6 0x115c47282fb0fbe 0x2de0aa871d0fd6 0xbec18883330f61) (w 0x182c153826305e6 0x3662df880f0b26 0x1cea073c13b06ed 0x2d9207ac083030a))) (q (q (w 0x39e305880f01ce 0x8d411d8333050e 0x47e18887b105f6 0x724153826305f1) (w 0x21dc2c9823b0466 0x1a1c39d85bf016e 0x20c04d809d01ea 0x1ec417d8787023e)) (q (w 0x2dc29840f58622 0x47e04d809d0d0e 0x8ec13880e70665 0x1ec407a811f046a) (w 0x2424073c2fb0622 0x39e073852c81eb 0x1e1c0e480d906ed 0x29ac11d813b01ea))))) (q (q (q (q (w 0x3663e780e7016e 0x36456183f10471 0x1f7a06cc0e7016e 0x3d63c380e7821e) (w 0x2b5a073c0e701b1 0x19d407a40b7816e 0xc5c09280d901ee 0x1ec412986da81b3)) (q (w 0x4c437e816d0326 0x246c3438039005e 0x1e1c0738189024a 0x29ac13882850512) (w 0x2b5c06c82f30686 0x2de39d80b70f9e 0x43206cc1e90e15 0x10943d886eb0832))) (q (q (w 0x1e943ba80d90846 0x2c8c3d840d98f4e 0x39e3d284190846 0x3dc08081710dd5) (w 0x1c2c06c80e70652 0x36639487a70f4a 0x632073c19b0dd5 0x2c0207ac1890bba)) (q (w 0x264002411f84a6 0x21fc41d8984824b 0x9fc10586490d52 0x121c1f54131807e) (w 0x5a613a803e82ab 0xfa0b6c279007d 0x14ec01f419384f6 0x6a629f803e8343)))) (q (q (q (w 0xfa0d8c523007d 0x143c2a541b3890e 0x82e29b803e83f3 0xf7a114c3dd007d) (w 0x143c1f1422b8a1e 0x8d613f803e845f 0xfa13ac50f0911 0x20b401f42798a7a)) (q (w 0x9f64ce803e84f7 0xfa13fca41007d 0x2e4401f42879646 0xa4e63f803e8513) (w 0xfa14ccc79007d 0x282c01f429d957e 0xbb666a803e85bf 0xfa178cb2b007d))) (q (q (w 0x166c01f42f3998a 0xc1650e803e85f3 0xfa18ac3b3007d 0x28c01f433188c6) (w 0x19e033803e8147 0xfa0a6c14d007d 0x1cc01f433f9442 0x42e085803e80e7)) (q (w 0xfa196c50f0659 0xea401f43418c7a 0xe16301803e86ef 0xfa064c0c9007d) (w 0x1efc01f438f872e 0x15602a803e872f 0xfa1d2c99b007d 0x90401f407180e2)))))) (q (q (q (q (q (w 0xea6232803e8483 0xfa14fc29f007d 0x97c01f43b18872 0xece24e803e84bf) (w 0x59a1c4c389007d 0x288c01f41678a1e 0x23e047803e878b 0x4ba0a9c153007d)) (q (w 0x24f401f412f8a1e 0xf362f6803e878f 0xfa086c10d007d 0x36401f417182e2) (w 0x5d60ba803e81b3 0xfa1eeca0d007d 0x824199403f82aa 0x7c60f887ec82ab))) (q (q (w 0x199a104c6b50d55 0x2354240823b087a 0x15f42758c2e87bf 0x230423f43e38afe) (w 0xfae22b84231756 0xfc64d583d7142d 0x11e416b84a5036d 0x101e00f878887f7)) (q (w 0x1b9c3be81970e49 0x1c940c8877c8813 0x18c43ba442b8e0e 0xe5a215c42b0cd6) (w 0x10ac204442f8366 0x10c627787828813 0x6cc3c044398f02 0x13c4277875903ae)))) (q (q (q (w 0x6cc0eb443d8f06 0x1e4c0ab81e0888f 0x7a439341e18f3a 0x9c384879307de) (w 0xc8c3b343ef852e 0xde61bc8a9488c7 0x3c00985510f75 0x1409285fe8027)) (q (w 0x6360c68730824b 0x1dc059807b002d 0xfe4115407784ae 0x151418f800880f7) (w 0x8ae29485588167 0x1df43c981051929 0x2eb4491808688cb 0x121e5448540890b))) (q (q (w 0x692066c0410199 0x1192244c645089e 0x10245c144658bee 0x4ba24ec7750f12) (w 0x12964f088810902 0x12de2618ba11305 0xadc1eb8a690f4d 0x135e46d87ea8993)) (q (w 0x1064212837d0ac5 0x13fe1718c6486fb 0x1eca287c4c31305 0x59228bc30b12fa) (w 0x14ca0b2c6150d5e 0x45228dc2b90846 0x11c2290c00f002a 0x11c633480f10002))))) (q (q (q (q (w 0x69439e85530ba9 0xd439d84170e4e 0x1b8403684710002 0xf4407b86dd022a) (w 0x1cc4397802b0e52 0x212036c0d717b2 0x159c0c48a9500ee 0x1dc4aa873c80ef)) (q (w 0x104c457865d00ce 0x1cbc015873b0846 0x3c404d89ff0e62 0x8bc1fe806d000a) (w 0x3dc5598bd907c2 0x1b606b83d106a6 0x1de20988b10aad 0x2fe39d8417017d))) (q (q (w 0x3c640d81510c9d 0x1e5c01e89550cc9 0xf614084f3101a 0xacc19a8c17028d) (w 0x8dc11d81690556 0xd40198047007a 0xf4407b81150002 0xff45ec84fb154e)) (q (w 0xf606b822f07c2 0x44c2458b8f0629 0x35c1a9822f007a 0xf4117817c807b) (w 0x142201ecaa701ae 0x13ec01e819d1376 0xf6036802b01ae 0x1b74002809b0785)))) (q (q (q (w 0xf601e839b007a 0x1eb2036c0f10f25 0xf040704113833a 0xf841b385f3000a) (w 0xf406b803b022a 0xf401d8353002e 0x109c405403d81ae 0x145c185878a81c3)) (q (w 0x1b421189a4828f 0x77c55082650d72 0x9f42bc837904c6 0x134c268815b00fe) (w 0x144c38ac302de 0x3dc1e1839302fa 0x2c08b802707a2 0x46c019803b0072))) (q (q (w 0x8bc5ec8ab3007a 0xf841fe836906ce 0xf144bf400b81ae 0xcc1e184d309a2) (w 0x1b601d803902fa 0x2b0a03fc81d0f61 0x45c002803900da 0xff40058ab306ce)) (q (w 0x35c08d822f07c2 0xe4092400b807a 0x51c09e826480db 0x6240d7890f01b2) (w 0xcfc131858f0272 0x8ec365810d04fa 0x5bc1f4800504a6 0x2b0c08684cb095e))))))) (q (q (q (q (q (q (w 0x2c036800517f2 0x8bc1b383ff07fa 0xcc5598bd907c2 0x45c01c803b005a) (w 0xf406b811b004e 0xb607887728017 0x18d2019c105047d 0x48a01cc18f021e)) (q (w 0xee1d3812109aa 0xed201ec0930501 0x1ca40f78417037a 0x1b6159854d0e5a) (w 0x24e188843307f5 0x1cc416b88d91071 0x20da049c0930622 0x1c9c04982db0622))) (q (q (w 0x13c0d640938e62 0x113c5898552809f 0x1ed408783ce81af 0xa0415b84768237) (w 0x113c62b87a08273 0x159c24081390fa2 0xe5400286ed084a 0x283c3c6870d0276)) (q (w 0xd1c270884f0e92 0x19242e286150696 0x43c20e88af0cba 0x18c4376413d8f6a) (w 0x6440cb87a10e1a 0x4f63dc813d033a 0x56e15c85a30669 0x63e0d98a350711)))) (q (q (q (w 0x11320c8c31109fd 0x1caa0d2c34b0692 0xd2438b413d827a 0x69439541ad8696) (w 0x8be262830e83bf 0x8de1a583470ae1 0x8fe3e284f10ebd 0x13bc3e04265827a)) (q (w 0x111a185c13d0f8a 0x1caa179c1b305e6 0x23840ef430f8236 0xc56395811b0c86) (w 0x1ed408d88e31089 0x2d9409d83490e56 0xc2c179851904c6 0x4f41a5834d0d26))) (q (q (w 0x46e13283150f1a 0x46e08d89e1061d 0x8da09ec0f707e5 0x1ee4132c1ad11c6) (w 0x1ed417c87d10617 0x46c3bb83cd0f9a 0xbe41a2818e85f3 0x10944ff86ec831f)) (q (w 0xbe608d87770832 0x11d213fc28904fd 0x15ec0b4832302a6 0x1ddc27281a90af2) (w 0x69c19d42898236 0x514386878d05f2 0x2bbc2bd8a9b0632 0xac3d0834b068a))))) (q (q (q (q (w 0x1ddc3dc87b5031e 0xa2427583650236 0x69c1058144834f 0x1f320a2c18f0512) (w 0x63e3dc82650342 0x1f3445482f90291 0x1ee40d682650ca2 0xd1c0a287d1031e)) (q (w 0xc3a387bd06b2 0xe3da8357000e 0xbe42c0844f1621 0x1ed41a583490416) (w 0xac3d0872b033a 0x1e3dc811b0eee 0x7f434c813d0dd9 0x67400387d108aa))) (q (q (w 0xd1c3da87b90e56 0xac3d0834b0692 0x1e08d8777046a 0x1ed4003830b0f99) (w 0xc6c386413d8fa2 0xd421180710652 0x1ddc3dc872b0f6a 0x4f400387cd0236)) (q (w 0x108c30f413d81ee 0xe9409d87b90f6a 0xd1c00387cd027a 0x46c3bb834b0692) (w 0x187c0a8872a800f 0xd2c1a483470846 0x1e3dc80070f1a 0x13bc3e081b30609)))) (q (q (q (w 0xc3e2811b0eee 0xe3da80070f9a 0xb4c5cd847b047d 0x106421287cd0dda) (w 0xf3c208823701ee 0x1ddc1a583470f6a 0xbfc23340078236 0xbe414583f2827b)) (q (w 0x8dc08087cd0dda 0x1ee43da83cf065a 0x46c3bb80030e56 0x77c436878c828b) (w 0x6741a282ad0566 0x1ee401587a10e56 0x1464131811b0eee 0x190c30a88e10d1e))) (q (q (w 0xd2c1a681450c92 0x1f04279875f0006 0x1e3419787d0828b 0x1ed40788a0308aa) (w 0x1f143af814501ee 0xd241a384ef09e6 0x1e84395819d0696 0x1ee408d87770056)) (q (w 0x51600182750f82 0x52632888a9000d 0x5143dc872b034a 0x2bac3e2418f8f1a) (w 0xf6a0d2c14509e2 0xc6c09d81a795ba 0xfac211870d0c3e 0xd241a381a50f9a)))))) (q (q (q (q (q (w 0x1cac0ce834b068a 0xd43dc802b0f42 0x63c3da811b0eee 0x5240d6418f8006) (w 0x5143dc818f0fa2 0x1a4c4f080068293 0xd2c1a682630a32 0xe0a287b90006)) (q (w 0x171419a821d0309 0x1924003418f8c2a 0x323c07b82b3031e 0x1cac0ce8003117a) (w 0x7643dc802b0f42 0x5243af811b0eee 0x7c3d34003828a 0x13cc26f40078fda))) (q (q (w 0x13c430387ad042e 0x1bac080878b02a2 0x1043ba85090f4a 0x21c43d9411b8502) (w 0x12fc051864508aa 0x1940ba4145884a 0x13cc3d687ab028a 0x14243d387a509e2)) (q (w 0xa04020877501fe 0x22d440d40658dd6 0x1943c5811b04ce 0xa04020877501fe) (w 0x10628486eb0392 0x1ecc192820b0f61 0x125c1e98453076e 0x104c240856706f6)))) (q (q (q (w 0x1e9421288ad0a2a 0x203c41188a90cba 0x54440d85130b7e 0xa62032c0030f56) (w 0x1ac3cc411b862e 0x5160f1884280d7 0xaf455980d11a21 0x14e40fb8385071e)) (q (w 0xb5c19e82fb0056 0x5264dc818081a3 0x2acc0d2c22906d5 0x2a41c78563098a) (w 0x31a054c1a1051a 0x283c5a682a700b6 0x6b600185c50bee 0x77e39685eb0ddd))) (q (q (w 0x522009c0150025 0x159c3c4414982a2 0xc04280824883c7 0x41e22a810683fb) (w 0xc22984511425 0x155c10ec3810417 0x1fb40f882a90902 0x7c62a6811d0fee)) (q (w 0x1ffa0cfc19f0d65 0x28e10d84f30146 0x182c2ef8cc1004d 0x8de1138221066a) (w 0x8fe293800b05d9 0x305a060c0c10fb1 0x47a124c419050e 0x4ec597411f836a))))) (q (q (q (q (w 0x2e2c14041b5941e 0x221a132c33510da 0x201439b8459179a 0xa661d783088513) (w 0x1d4414482a982c2 0x7ac2de85b5179a 0x153c38c8805137e 0x1cdc0c1880f0c16)) (q (w 0x153c1448213064e 0xc9c0c1880f0c16 0x163466b41838e6e 0x841d1805f0432) (w 0x112c0b08573018a 0x16d44618181151a 0x182c306880f0c9a 0x2a0a010c00308ba))) (q (q (w 0x1174546844b018a 0x19542dc82a880bf 0xeaa02fc45d00be 0x5840af844b0172) (w 0x1adc35785b90c9a 0x17e22e805f0ae6 0x230c0b082990ae5 0x17c0c085bd0b6a)) (q (w 0xa0411e808d0116 0x153c0f5823b12a2 0x60c0418021137e 0x1d444028bcd08ba) (w 0x8638c8737064e 0x155202fc8311755 0x7d429c408b9066 0x224409e408d96ba)))) (q (q (q (w 0x203c12840b98486 0x1cdc5f78020818b 0x12042b3820a8043 0xdec411865d0aaa) (w 0x283c4f785bf101e 0x1eb4186819d027b 0x57e40187830fe2 0x155c24085670439)) (q (w 0x203c411865d0aaa 0x18720b0c1810b7e 0xc1ae41838006 0x7d6001862083d7) (w 0x188a109c003118d 0xc2c142198006 0x8f60018b5a843b 0x2cc2121c003170d))) (q (q (w 0xc19242518006 0xa6600183068513 0xfd2063c003018d 0xc05d42a98006) (w 0xaf6001837e8177 0x662065c0030195 0xc01d41998006 0xee16e80468007)) (q (w 0x33210ac215008d 0x93c0c640cd8056 0x61e0ff8186831b 0x283a097c12f0fa9) (w 0x1cea127c10f0d3a 0x1eca0ddc2e10376 0x6740e986ff0c62 0x74e3f6873d032e)))))))) (q (q (q (q (q (q (w 0x14ac134821d0425 0x37455942698546 0x3761438279059a 0x16fc454852506b5) (w 0x34c0ca85650212 0x1bfc39e827501ee 0x9cc0bb8c8f055a 0xac3d9800d0022)) (q (w 0x23dc13a400d8fc2 0x46101842d0136 0x400b427381ba 0x1f4c06e800d04e6) (w 0x1c4156400d859a 0x29f2038c2350526 0x6ac19a42358572 0x192430a82d70f66))) (q (q (w 0x1bfc680847f0566 0x106457d83890806 0xdb44e0823b0fda 0x6ae3e9837106d6) (w 0xdac0d58547143d 0x27b20d5c7d306e2 0x1cf40e9807901ee 0xef40418ad905de)) (q (w 0x9ec26683d70786 0x1fb40d584a9095e 0x20144748a371382 0x21720d5c4930fa6) (w 0x2bec16c85630a1e 0xc0c106857283a7 0x6c22982a8841b 0x48c09084810706)))) (q (q (q (w 0x16c2fa85b11102 0x65c3b582a313ca 0x53c001405b81fe 0x60443384810036) (w 0x16c42cb88810246 0x2752139c0ff032e 0x9bc0a784530a22 0x16ac2f3821d03d6)) (q (w 0x2f41fb80e90b52 0x48c0908387003a 0x9a406340bd832e 0x53c01184530702) (w 0x199c0c088670902 0x2f42d685b3101e 0x17d449a8557054a 0x3fc02d82730d4e))) (q (q (w 0xa02011c435032e 0x61419a806b0442 0x16c440786131036 0xac3d681970b5a) (w 0x18bc00d8002817b 0x1d443f887db0c8a 0x10d40cb80bd0246 0x23a001c737029e)) (q (w 0x71c0358003029a 0x6fa001c73702a2 0x83c0f6845308a2 0x182c32e83350902) (w 0x60412d8383101e 0x65c05e81230006 0xac3d684350e6e 0x6e129898c8007))))) (q (q (q (q (w 0x4740c485090bb2 0x142402b873680d7 0x1ac14084f1023a 0x18c42ec4057832e) (w 0x1cda035ca950052 0x67439340bd8226 0x6743d940c78f16 0xb7c00b40ff8e7a)) (q (w 0x4761a784b08227 0x17c4447815105d1 0x724334810f054e 0x5c24581f7023a) (w 0x226c45c811304ce 0x23aa08ec047052e 0x2e7a0a6c2e7111a 0x122c08e8779107e))) (q (q (w 0x47600b8351069e 0x225429488930cd1 0x122c42b88750f9e 0x21f41eb822306a2) (w 0xac44b80550d06 0xd3c41f811d0502 0xa520cbc0170916 0x1eea0dfc0ef0596)) (q (w 0x77c4c585030576 0x1f3c0fc8895037e 0xd441b1885710ea 0x92c259848b0056) (w 0xb340b58294837f 0x2b845138b130a8a 0x65c18b82f5037e 0xd7c245805504e2)))) (q (q (q (w 0x5c1b08351069e 0xd3c1e14055823a 0x2e74258823106a2 0x15400b834f0916) (w 0x68a0b5c59d00ab 0x1ac43e815108aa 0x22641e180830132 0x143444a82011136)) (q (w 0x19a402a8351069e 0x156089816b002e 0xa8202cc0591735 0xcf411982b30392) (w 0x258c17482fb03ee 0x44e13385f50c02 0x113c22a8a8f0f3d 0xc8c54d83e282d7))) (q (q (w 0x68e0a8878a832f 0x346412986310051 0xa140d84029800a 0x115433941bf851e) (w 0x1ba437f815104ce 0x77e17d83130642 0xa020f6c31309fd 0x150c3f241f9844e)) (q (w 0x31e0638792841f 0x2ba07fc0ff0fd9 0x12642e9405380a6 0xe0c00e81f30332) (w 0x48c0198bab0aae 0x16cc2fb865d0d3e 0x4140588649115e 0xb342c4401d857e)))))) (q (q (q (q (w 0x9c02387b70067 0x13c458182c2815f 0x3020f9cc170832 0x7ce14081f309e6) (w 0x1bcc03c8545182d 0x185442582c28443 0x1b842e086550ab6 0x158c15986f300f2)) (q (w 0x39c20c8c170442 0x17410842238dd6 0x88c0a8802b01ea 0x88e37086f3182e) (w 0xb0c2788beb0501 0x1e4111855b05a2 0x305c11085630de6 0x113c37883d70832))) (q (q (w 0x305c37980791092 0xe1407342318832 0x24a407582f08467 0x305c1108b1481d7) (w 0x98c067424b8832 0x88c0a883d113ca 0x113c15986e100ba 0x158c42480eb0dd2)) (q (w 0x1e411082310466 0x1b9c20c8c170de6 0x3dc2d240798496 0x170418085cf0ca6) (w 0xcc16840cf82a2 0xac07386eb019e 0x11543778c170832 0x1bc41eb80790de6)))) (q (q (w 0x24a42b140338dc2 0x4ec5558c170832 0x50c36f85cf05a2 0x115437883d70422) (w 0xcc02e80790de6 0x3d407340338dc2 0x1bcc60b803301d7 0x75649481d48067)) (q (w 0x305c0198419050d 0x83427c82988443 0xe7c44788c3047a 0x54442789b50b7a) (w 0x106c37a86e100ba 0x1b9c22a86f10842 0x1e43798bb70442 0x20d8066)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711606407),(1,594266531677846423562371670038),(2,1425561),(3,102812659482688),(4,9335174031757284933784),(5,1728663),(6,1135044007577378940),(8,100617059131507),(9,13087801377),(13,106114617442449),(14,20106601917394184944156522723177398297),(15,16980123835),(16,76171181915135918333239328),(17,20106601917385116856743714894085586969),(19,1491030),(20,106113140531233),(21,1581239),(22,460568703764553252039676911638),(24,69521204522110359302250644),(25,83570601959448),(26,12550856839),(27,14564114486),(28,26296534919090934823247901),(29,704571),(30,11677876254),(31,16711999602),(32,7084333442459052277791),(33,1121523313090437255),(34,1085473625686270105),(35,1523798),(36,7969822190145430036630),(38,1121531011953918104),(39,842269341948059678),(40,9298194876801996939296),(41,60452194623461913275760774),(42,94018043199622),(43,6509830169),(44,127005875363990),(45,2028481147331222720751622450044953),(46,12215058455),(47,10588976087196683132960),(49,34760233245086644238139423),(50,4665429607133782358159593650200598),(51,16107061278),(52,1121530462466408600),(53,9664471073),(54,8523260549397656051742),(55,124256626532491),(56,846779546632380530),(57,15168151666),(58,1666466560019718194),(59,36573843362474465589395478),(60,83571205939224),(61,14564352115),(63,86447346552299937019469846),(66,12886179873),(67,13651108582384124518455),(68,3914940843157395123115444261830678),(69,1400686012351053880),(70,72544035543942852634820742),(71,124257364795506),(72,842259452384034912),(73,1121502421831860254),(74,104878779481596708480540703),(75,37781330205429910439452694),(79,37782510927656667318575121),(80,567633027192184585793323448632406668689430),(81,76171514199737919440044079),(82,1040434330005020807),(83,940929337986776363627123548186),(84,9187564028380759695474),(85,1032518461565267794112427778074),(86,4464634546622243987481),(87,16711876694),(88,12618117929805699014681),(89,1139547607875911832),(90,704545),(91,1116995523670524024),(92,29318849468124207614500886),(93,29233222134314316329594321042099601097795785900042),(94,1080969471202172961),(95,614064202836095017817093685273),(96,126454038577241),(97,12618009843414642122777),(98,86747585736319584539443232),(99,105565598990369),(100,136904768495730),(101,47688082829932397421023843468236267546),(102,15503646784),(103,453123836704882378244878499871),(104,5050889502064502049001733521408031),(106,98416492470406),(107,136901747777566),(108,105563586183232),(110,16711606386),(112,138555109113945),(113,139104932995102),(114,9150404801458388541468),(115,105563317084184),(117,1121479876608794648),(118,309519770017719185218528862230),(120,3025599326898532638742),(122,1121502420288675873),(124,8154168030943002083464),(126,15839125643),(127,138551351017505),(131,4612208495364301062176),(132,86447494099212237502341152),(133,1139544858761191538),(134,136903694426226),(136,299610809168236419676719235094),(137,1059735010793124028277760385050),(139,12215058583),(140,4464548965583463874585),(141,842273747042017394),(142,8523233525602546958470),(143,1121502421832638609),(146,132502292471953),(147,1035930730847658123),(148,8117288054694178029595),(149,1085473625619013777),(150,102815746982023),(151,12618257556789055389751),(152,3793263718511453111298992850067481),(153,1085488468690174006),(156,96720485328872199396990991),(158,164715609117155298699828612638125523722266),(159,1139516820946133137),(160,72846525437937515333279914),(162,8486344547104015368326),(163,1135012671697158205),(164,2213875024315052974102),(166,34760011906676308220133402),(169,121510330515570),(170,11806208974138261200928),(171,9150449853955188408377),(173,96723400707105666021908512),(175,337599988720117791765793691189048628207642),(176,20106885878558996423179297656978751510),(177,7121289977152964534296),(178,8783303496237146274366720655712288),(179,12618689922695858905176),(180,12282388594),(181,1085469771287994426),(182,12550824050),(183,102816082485383),(184,100615582826610),(185,37783175050991663111733270),(186,15503679602),(187,12282175635),(188,102814874525843),(189,19647258389713345988214801),(190,127006881923186),(191,13758939278),(193,1787984033285242952),(195,708157924237167049704187617294),(197,846779545692635279),(198,10470228001),(199,1072108970650359255324858507286),(200,106115422879919),(201,12013690994),(203,1139543210299244701),(204,1747451637511462984),(205,83567246057496),(207,11806208973589243469849),(208,16712114290),(209,864793387331739675),(210,7785444843393597464690),(211,58639839069354975934234758),(212,16980549746),(213,76171514154714017794228311),(214,71946777681972486200700469567958466566),(216,134154512908402),(217,15504007282),(218,86445095972907320600690719),(221,614076294639919340379128987678),(222,100617059246215),(223,14094377074),(224,1135033556780458077),(226,23757373539),(227,1080966172666748955),(229,113643491624268673533354039),(230,15167996047),(231,623994319481371975225107021855),(232,124256626532522),(233,1121523314500059289),(234,1121515067021697178),(235,1135039062660833455),(237,126035128894307206712221727),(238,13023964301730452537376),(239,32071459162485301580899266711584497688),(240,5030513006902465600555706632060960),(241,106394770104808981389557792),(242,37783396497493888416022560),(243,1544767109928837142),(244,3579064714899308666909),(245,1805998431794724936),(246,869297544232296605),(247,864791192133902366),(248,62480855834048321914429813953038385177),(249,11678187609),(250,1824012830304206920),(252,11677261839),(253,1042415336882693115867868577814),(254,37783212016542350894915616),(255,102265050619931),(258,34759864332723166975877142),(260,4612100394677042561053),(261,37481017459632092062916680),(262,684596075587436568),(263,126456722931745),(264,3394570222326268510230),(265,1747451636638908488),(266,86322065752150),(267,1116998272919207993),(268,1837523629186318408),(270,1751918947952836614),(274,7084391983756851855393),(276,117112149532786),(277,37783396492984790827851801),(279,75264524651111668254261432),(282,7626953570371634206016490975977494),(283,450629821410730217863016341519),(287,842273745766621298),(288,139102986444914),(289,1823976542863319046),(290,10470162465),(291,1116992773347090489),(292,100615515422809),(294,16108011550),(295,26297162157928485549760538),(296,284757040223120366120475050016),(302,72542633510316360774828172),(303,124257096056946),(306,8194885820140219278639407927935008),(309,55009666959171736945557530),(310,1378164161762451474),(313,8701401337294121692771898978721817),(314,15436898419),(317,127558852591730),(318,124259109585010),(319,134155586969714),(320,1425454),(321,4612055343835482660889),(323,136903694671986),(324,7626493056676983223126425174900808),(333,11437499272096353927190),(334,139103388975218),(335,37783138157490869429854222),(343,9298194947179332100238),(344,1085473625619161241),(346,132504104411281),(350,386577386038335460941741772061737450971162),(353,131951596798041),(356,15168282765),(359,136352327729185),(360,837753100084912186),(367,1597554),(368,1116998272918429726),(369,13087760559),(373,9187528014428691398808),(374,1098993770350174322),(376,136903292051570),(377,1080990916712718450),(404,436897544447172630),(405,4612122915974116999197),(407,1139543212044017839),(408,139104932913266),(411,8892366596249084100783),(412,8356976724428044529208138765180960),(413,3579064712150798041117),(416,58639839069354975934070898),(417,873794546387173522),(429,1540294300385599510),(439,1468229558448218118),(441,111064164450439),(443,16376160370),(444,1179681),(446,9187307306702277894169),(450,136903694753906),(453,8892371099848241635471),(459,134155587002482),(466,842273745968218226),(468,139102986150002),(470,16106971232),(472,106115422830706),(473,127003996086386),(474,69822624248208382640726150),(476,12654984380961251581974),(477,873798944769122442),(478,1121523864255873177),(483,139104060145778),(485,1139547611097301186),(490,136354877866097),(494,15503868018),(495,29079742750146929419105613692732178458),(498,455617245211614288446318968863),(499,1035927976699158551),(500,16108011616),(502,11806758476516061282336),(503,837755300718526519),(504,36574249186310247579598873),(515,869297544634531894),(516,12214255649),(517,1117025212095135911),(518,132504104591520),(519,64475265903537215234865257122017591328),(533,100065826226209),(534,15168037003),(535,134155922546802),(536,131953609990198),(539,824257148300967960),(540,131956831862838),(542,9298239979876734877750),(559,131956831895610),(560,16443203759),(561,139104932823197),(562,1072112295786884207889086873625),(564,15237920410080050339862),(565,13557153863),(567,1139531664621789354),(569,623985859804967667872587481233),(572,136902151200928),(573,1121528813870317752),(575,1540294300385599558),(578,34760233267604642777718822),(579,916150892673274579493197406263),(580,344385862230143263264654369651575134355478),(581,124804368777350),(583,1022573837773095336522956595222),(584,206716307021912),(586,12550873115),(590,623979814954053745647871672346),(592,139104932790425),(594,1062198497131167148275352920096),(595,136355548889177),(597,136351924822074),(598,824242854582894678),(602,1035927981665894553),(603,136904701452454),(605,130305416847502),(606,13282160193960348811304),(612,103370241644736888634269721),(619,138555109081181),(620,15532703502249109282872),(625,10588976090494949449784),(628,16980222122),(630,36574249208858484165500959),(634,213862528630830),(637,100615112966208),(639,103366643810479),(644,12886147105),(649,131956831944768),(650,12618437700773613142038),(653,36574175444400187866800160),(654,4612231007312976248857),(655,34760196378635486537949206),(656,13087473815),(662,103366643802266),(665,4464621020978478514208),(673,1035933474257379361),(676,12282167329),(681,16912195614),(686,12281446447),(690,68311208714765065155330182),(691,1585335794821431328),(693,4888360322568326008179209514721302),(695,95667646251142),(704,3579082729849386254368),(706,1121528813870129327),(711,16980345011),(712,1842027226129039394),(713,3449143),(716,3547451),(727,3449113),(729,3547417),(730,3416349),(731,16980476089),(733,309521584070535900715876286496),(736,1558296054108479519),(737,1116998272918749241),(738,3547423),(739,129757540212911),(743,3394570237169742635030),(748,10201727009),(750,136902150979741),(751,3383607),(755,3186995),(763,3547447),(771,16926990787607296603275286),(772,14832705692),(778,3547457),(779,3187043),(781,3187015),(788,3318087),(790,3689727158897085054986),(791,34759864332708323501744142),(792,12953297049),(797,96723215973969593341706272),(799,1022419930287661190),(802,34760196396650438494257174),(806,3383643),(809,3514715),(820,80273610948638),(828,12685074598),(834,1558296053571608607),(837,3579060201952221806617),(839,3416435),(860,10552375365456609140758),(862,1017916882429534364),(863,123616354697175889837572121),(864,136903694672038),(870,9187564043225710215321),(878,10201784459),(927,139104932790456),(944,4243192538101029683222),(947,139104932823228),(952,842274297670353043),(1030,16108011694),(1031,3383583),(1032,2629919),(1037,1288061931168718870),(1039,37783396492984789082775574),(1041,3449209),(1045,102261024088091),(1047,13557612559),(1052,131951059804190),(1054,1933507),(1056,1098976172056436819),(1057,102816082608270),(1058,1558308698827866138),(1059,828762948495417479),(1062,139104395132958),(1063,10551929455768729026591),(1064,86441775162645191313514527),(1065,94012136865822),(1067,136905372786883),(1072,11437526296992653131814),(1073,2398324453952576544793),(1074,1121530462130888874),(1078,96721223748140275230769184),(1080,16980517096),(1082,139104396001482),(1083,19647258394216945615552526),(1084,37783211944482009621430304),(1085,1139513522008596634),(1086,80273610948694),(1088,3514721),(1095,3416379),(1098,1134987379708313724),(1108,3449175),(1110,26599578080260235488083990),(1111,3383639),(1119,136351656386614),(1121,3416445),(1132,1085473625686343855),(1133,1135043453593067613),(1136,3416411),(1152,15503745190),(1159,16912711773),(1164,3383667),(1172,12550873242),(1173,96768768688267),(1179,1135043453391888414),(1183,4464580488031405129753),(1184,103366643826863),(1204,16175136817),(1206,1693481561116835896),(1211,1396207697464320022),(1213,132506655146185),(1215,1117025214578606280),(1217,16712007896),(1218,13872496542762007986201),(1222,12953452704),(1232,6715398548333900587023),(1237,10551929440923711389721),(1242,3394534208372723671062),(1248,136905372786864),(1250,136904701657289),(1252,931027632500050764523907579929),(1253,16443203754),(1257,1562802403186245664),(1258,3579082729849385910298),(1263,138554573078698),(1264,3514711),(1270,26599578134303431016497166),(1271,26599578080272879938953242),(1281,4243165515952637394966),(1287,10551929453568162258970),(1298,127008761045127),(1306,16175087821),(1307,136905372827879),(1314,1441249191900184608),(1317,14564352155),(1321,7545972555182002948031948809470034),(1331,1139544860908806301),(1332,12618009843415447429145),(1341,916178996508921049908308009042),(1344,86749319432977109074837529),(1351,16980517084),(1352,4280162592940008030282),(1354,12886081569),(1357,1139532215182966941),(1371,6973711533054597242934),(1376,819734304602726454),(1386,9335169524304802750481),(1387,12550750362),(1388,100067437764751),(1395,76473449966252761090031648),(1396,1135039062661112010),(1399,1139544862318362829),(1404,37782510927659966658904096),(1405,1121515617918664857),(1409,136905372786904),(1410,136905372664009),(1413,11806479192865622130720),(1415,139104932921527),(1416,139104597278907),(1419,136903694917815),(1431,12550791322),(1433,127004733939783),(1436,139104127139936),(1438,1085491769238945986),(1440,16443203738),(1441,103375185313602399407587400),(1442,16980345037),(1446,10551929453568162258958),(1455,1139543211440177346),(1456,571996609764109550677930729494),(1458,102816284008602),(1459,16980517040),(1470,131953610326070),(1478,8523305598591694094478),(1481,1085497264313819279),(1484,102816082509963),(1490,1139544860371943580),(1493,12987052816778924843040),(1497,138544975421470),(1498,12617969311018801094687),(1507,34760196396650438494257178),(1511,36574286124867380446691360),(1514,12550873258),(1517,138548934877277),(1519,102265051127866),(1520,1135007168165814326),(1525,12550873263),(1528,124258371461295),(1531,102816619372694),(1542,139104932954299),(1544,139104597450940),(1547,16644243545),(1551,1896078670947868694),(1552,86742825904327641916506138),(1554,15503081502),(1561,14564303000),(1566,1117024664487215270),(1571,1540294300922478614),(1573,1134973634403524694),(1583,7121289990348647784615),(1584,914334090999971996),(1593,1085463728873414798),(1600,102816686727318),(1607,1040432681274720431),(1610,11437499272096421175318),(1611,139100771729562),(1613,9187564043226314096814),(1622,100065758928919),(1625,10469466139),(1627,102264782405655),(1638,134703195054263),(1646,138554573078571),(1664,1121530463808970936),(1669,16174915754),(1674,11437274089915626496022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2075881 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf442b184950421 0x1b8402e82f10342 0x92460b84550832 0x1e4019820d05a2) (w 0x1bcc60b80eb0de6 0x1e607586f28067 0x263412982d706f9 0xa1c01340eb8bb2)) (q (w 0xcc2128419182e 0x106421280ae841b 0x2cf2057c033182e 0x9d427782c3160a) (w 0x1b041be81d90182 0x305c20c82cd162e 0x3063ea87bb0066 0xb04585819f08d9))) (q (q (w 0x8640c185910cae 0x173c40783a10c16 0x3c608080f11036 0xbf430581550291) (w 0x142440d80f1101e 0x4043f1874d0f4e 0x1a3c24340f18e62 0x206c13585bd0566)) (q (w 0x99c39881510faa 0x62407541498efa 0x1064078802b0292 0xf5c20f8429182e) (w 0x1f5401987310202 0x2bc06040eb815e 0x1cfc5f58b388183 0x14142e34149981a)))) (q (q (q (w 0x9d414082c309fe 0xdbc24984f309de 0x116c109861b1306 0x244108824f0032) (w 0x1c4c0ea83170276 0x10640a487ed0506 0x107c21487e3182e 0xcc398810107ae)) (q (w 0x1df407587930faa 0x6d200cc0af0182 0x1422048c281018a 0x1e4c00c818908f2) (w 0x6660b80af01d6 0x3c42b182851081 0x1e4c3ea83850342 0x107c2148c170832))) (q (q (w 0xcc00c820d0faa 0x158c5f581f28067 0x106460b80330342 0x2d042b140198032) (w 0x126c03140339252 0x118443240af849e 0xc6c0d340c18402 0x31602382150f6e)) (q (w 0x3ae3f08c4b03c9 0x2f3c17d85271821 0x31438884570232 0x1f6c02380eb006a) (w 0xac3d282c50a66 0x1d2062c7df0faa 0x1c7443d8a6704c6 0x1fc09d844f09ae))))) (q (q (q (q (w 0x26ac34786450a3e 0x192432181010b8a 0xac3f581670e76 0x122203ac019018a) (w 0x16cc05d40eb87ae 0x3aa078c6150b8a 0x5560668149858a 0x1ca4032c0650f15)) (q (w 0xac0aa81490307 0x207c457833882ab 0x67e162801906b6 0x67a0eac3010b75) (w 0x67e00c82c50a66 0x67c39480cd00c9 0x196015801902aa 0x5560158ae70e51))) (q (q (w 0x1cdc0aa81d50e79 0x32dc39480bf058a 0x1d403281010056 0x522032c019018a) (w 0xcbc28941498032 0x1574066828104ea 0x64062802b0292 0x1eca032c06500ea)) (q (w 0xac032819f02e6 0x19603a8019018a 0x2b9c49b8553179d 0x1ca405f8737058a) (w 0x31401580650202 0x1922032c0750032 0xb14209814f01e2 0x1e9c1eb810107e2)))) (q (q (q (w 0x1943a687e30e62 0x64062802b00ea 0x98c10b805a80cb 0x4ec3ce887b003e) (w 0x1c7426b8a0f1036 0x19240f486450b8a 0x1e1c0b3873b020a 0x9c00c87f50eaa)) (q (w 0x3ac013405b80ca 0x9c00c8247033e 0x101c3b9407580ba 0xfc4322815108aa) (w 0x9c15f82170e4a 0x1d0c01140bf80ba 0x110c0a8848d005a 0x191428f83f100ee))) (q (q (w 0xee41ad402d87ae 0xb601687250e4e 0x1dd43d4851f0045 0x8a03bc7290e8a) (w 0x207c3c487570fee 0x24dc05640c58a3e 0x1dc00f80c50e4a 0x1d405f802d05ba)) (q (w 0x194013801900ba 0x2ec003402d80b6 0x1e4c30585ad0b8a 0x5440a7848f0c92) (w 0x17415f812f0456 0x1df41eb83f1015a 0x1d343f187310fd6 0x1940138019005a)))))) (q (q (q (q (q (w 0x19240038464805b 0x102415f8c47103e 0x14240ca81010056 0x2d402b87310fd6) (w 0xd02003c019005a 0x7742b3402d8636 0xbf435f812080b7 0x9b42d582e501d2)) (q (w 0xe9c2f381eb0432 0x12040cc83d307b2 0x22a432e837b0826 0x203c345888f0b5e) (w 0x1fc0a885bd0b7e 0x1d543fa82970f3a 0x404194802b0f62 0x8fc43c40658e76))) (q (q (w 0x202c46d83a505f6 0xd4016863f0682 0xca438e8065011e 0x1f3c3ef873b0202) (w 0x1ca4080818280cb 0x1d6023802b019a 0xe39b81010005 0xc03bc2c515cd)) (q (w 0x641628533008e 0x185441189c880ff 0x2b62b386670cc2 0x640568a810211) (w 0x14cc0238003008e 0x19403a807f058a 0xbb2001c019000e 0x2f3c4ea852707a2)))) (q (q (q (w 0x147203fc4570286 0xb41a087e105f6 0x1cbc162807f0e22 0x23c1aa802b0f4a) (w 0x2fe162813080ff 0x31605f807700cd 0xcac17d83410e01 0x3142a9873d0232)) (q (w 0x23c1aa82c5017e 0x46a03fc03500fe 0x157406c82810402 0x194015800300fe) (w 0x9ea001c019000e 0x16fc1b6882312da 0x4040a8881b115a 0x1f5403fc73100cb))) (q (q (w 0xac3d387eb058a 0x206c27188ac818b 0x1f94398810102a2 0x1e4c06280e98faa) (w 0x1fac16280070032 0x316001802b0f4e 0x1c06280bf0e61 0xc3d387eb0faa)) (q (w 0x2d82001c5490056 0x5f43fe40bf8366 0x181c1b681c9093e 0x1cec062c15113de) (w 0x643c3879d020a 0xc1238027000e 0x4260ae802281e3 0x1d0c3ca83ef0e4e))))) (q (q (q (q (w 0x71c0af41198ee6 0x15ac39e411b8e6e 0x46402d811b00ee 0x1c02e8327004e) (w 0x91c00c80f10a66 0x2b542bf40f18006 0x135c09f83210db6 0xacc32e8481089e)) (q (w 0xca4062880f0e3a 0x1e74082873b1036 0x31601387870f62 0x19dc27e84970979) (w 0xf4c22981f50512 0xdec20984810ace 0x1a2c41188a90cba 0x206c0a885bf101e))) (q (q (w 0xb1c3bf87730e4a 0x13643c04121857e 0x54403285bf0d16 0x4843b987251036) (w 0x584411849080cb 0x4be40d81510b7e 0x7424b849f127d 0x309401e87350436)) (q (w 0x48408c812f0e66 0x6402e802700ca 0x26141c1820a803b 0x48c24085670922) (w 0x22bc2d9865d0d3e 0x19608280c30c92 0x1c00c801d0189 0xa0200ec0f10006)))) (q (q (q (w 0x18ec43682a5043e 0x1cec13986130bea 0x1f3c3fa87550f0e 0x2b43c440c5848e) (w 0x2b6299878300ee 0x208c440856703e1 0x8a078c60f0c26 0x13cc19487ef0e9e)) (q (w 0x19a011c281007a 0x3c44078077036a 0x8c171886d0c16 0x9c032836d017e) (w 0x17406280ad05ba 0x91c00e80070032 0x101c3ba403d8006 0x9411381ac80ef))) (q (q (w 0x6d45a680c30502 0x199c32e85c5115e 0x7c405873b0ace 0x9c3c387b1020a) (w 0x14b44d040ad85ba 0x614189812b0276 0xca42e287071356 0x10f402e87250cce)) (q (w 0x1dd403b801f0ace 0xc01380070032 0x1ca203bc03d003a 0x1d143d480d90212) (w 0x8c10083b1057e 0x9c08282dd0032 0x1941b680bf057e 0x2b403b8105057e))))))) (q (q (q (q (q (q (w 0xc01380070032 0x6da00ec03d003a 0x8e12a809903da 0x9c3c9807f01d1) (w 0x24201ec77d057e 0x1cc40ba87e509e6 0x1963be87bb004e 0x1f9c15780230819)) (q (w 0x1f9427984ef0502 0x1943d3801f02ea 0x1fac3be82bf007a 0xc0038019003a) (w 0x1f9a011c057003b 0x13cc2778281081a 0xa8c131827c807b 0x192403e85f706d6))) (q (q (w 0xdc41e080b100a6 0x6cc05f836d06ea 0x6342ec803d0fca 0x4143dd81890a12) (w 0x102401187eb057e 0x1c0018027003a 0xd40d340038032 0x206c09d86e90636)) (q (w 0x91c32485c50302 0x1bf437780eb06b6 0x6419486df0de2 0x21c437c40078006) (w 0x114c14484b309fa 0xdec209848107a6 0x22b441188a90cba 0x206c0a885bf101e)))) (q (q (q (w 0xd4016401d8ad2 0xa8c293808a8047 0x21ec17b82630216 0x1b9c10b81610276) (w 0x74374831b0046 0x1bf437786f5000e 0xca436f86eb0de2 0x91a003c0030032)) (q (w 0x99417d82b300e2 0x1ba410e8243081e 0x10540a7814b004a 0x230c0c081851036) (w 0x197c30a85c5115e 0x159c32286670cba 0x6400386ff08aa 0x1bc437786e30dea))) (q (q (w 0x163a003c0030dd6 0x1ba40a889d5089e 0xc37883d70032 0x3dc15982ad1902) (w 0x8e02e80030dc2 0xb62998ae70df1 0x1bac37e80190046 0x10dc15640238006)) (q (w 0xc02e80f70566 0x64011802d007b 0x8e00186eb0dfa 0xf5c2948a7b04a1) (w 0x197448c88af08aa 0xd431f402d8ace 0x1ba436f83a5011e 0xb401e805b0656))))) (q (q (q (q (w 0x3dc02e80230dfe 0x64379819b000e 0x1bac37e86f10dc6 0x104a003c0030dc2) (w 0x208c2c988a9046a 0x2ac2de40238b7e 0x213c0a8801d09da 0x1bc400c86e100ba)) (q (w 0x1bcc01586e70dfa 0xc003801f0dd2 0x17641908162803b 0x1c00e8189031a) (w 0x58c2ec401d8006 0x1b8c01681df0312 0x1b7c00e86ff0dfa 0x1b8400c86f303d2))) (q (q (w 0x1c01586e70de2 0x2cbc0fc40358006 0x9409d86e9035a 0x6140c0881b082a) (w 0x199c32e85c5115e 0xc740b140258ace 0xd401281890bb2 0x1b8402e81e90dbe)) (q (w 0x1b9c00e86ff0de6 0x1bc400c80070056 0x1e06e80038006 0x30841df825d0d8d) (w 0x81c26d817b0102 0x1ae40ff86dd0502 0xab40ec84a30372 0xbec33c8323098e)))) (q (q (q (w 0x241c68a8f0b1e 0x15145878c3300d2 0x1e7a004c0030e7e 0x354647401d82e6) (w 0x20bc43b403580b2 0x27141b88301099a 0x30cc21f81ab0a0e 0x340423d823b0806)) (q (w 0xa0427884bf1382 0xa0427881cf0006 0xc1668001006a 0xc076800c807b) (w 0x640238101003a 0x1d400182cd0012 0xa02006c0470202 0x7401e800d00a2))) (q (q (w 0x11c08080190012 0x2600182cd00ea 0x2462381e70f25 0x1c02381010032) (w 0x26ac0a780ba8013 0x18542e285b3056e 0x1dcc3c587430f2a 0x4041ad82050c92)) (q (w 0x11c004803f001b 0x63a01ec0030032 0x199c2fa805192ee 0x5ac15b848104e6) (w 0x1e2c22f87430f2a 0x11c08087730f26 0x15e0c187a680a7 0x158c1318d15006d)))))) (q (q (q (q (q (w 0x104c1e881bf0362 0x68400c85931152 0x206c02940598006 0x1dca029c0470202) (w 0x61440d80530272 0x15c02c860f0b7e 0x240068101007a 0x82004c019008e)) (q (w 0x5e46668c971a02 0x15bc29080d309e2 0x9c401a8c810502 0x3340018001059a) (w 0x10b43b8887c801b 0x1f6427982810402 0x1592010c001059a 0xab436e811501a6))) (q (q (w 0xc00082cd04e2 0x704322403d84ea 0x1f0c3f283cb00a7 0xa0440684f3146a) (w 0x84080803d00af 0x3413a80030032 0x13241f6400d8012 0x203c454860b0a2a)) (q (w 0x30401b81b50b7e 0x9c00480030032 0x11ea010c00d195a 0x37a01ecd01009a) (w 0x1ec21f840504ee 0x2b5c0198b9900aa 0x133c51b404d8006 0xc25b803d17aa)))) (q (q (q (w 0x1044b48862807b 0x260c01b803d0392 0x2400184bf1936 0xadc11b403d801a) (w 0x9c3c187ad0c5e 0x34140803d09e2 0x15a01ec0210032 0x6401e82750042)) (q (w 0x3465680270006 0xfe41758560801b 0x26ac09d80331252 0xf4420986490b8a) (w 0xc00c81a105e2 0x240038cad004e 0x292c0604021801a 0x240b682f116ca))) (q (q (w 0x27b201ec003001a 0x1e041e8860f0272 0x6400382f100b2 0x13cc3ec81010006) (w 0xa0427987ab0502 0x340048021007a 0x1cdc07185528013 0x1c8414084f104a2)) (q (w 0xb3401a400d8e62 0x325439340018002 0x191432485f701ae 0x1c9402e82b714d2) (w 0x1cc4249800d0002 0x64394872f07ae 0x103a000c0090006 0x2fc410e87270602))))) (q (q (q (q (w 0xe4c03086151186 0x199c32f80fb0206 0x159c322858113aa 0x1cdc071873d0aa6) (w 0xf5c27984ef0502 0x1ccc39087290e6a 0x413a87310e5e 0x600480030032)) (q (w 0x6841bb8aef0151 0xa34034400d8ece 0xc0d0800d1822 0x159c02c8660801b) (w 0x38c003873d00ba 0x1cbc00187310032 0x24000872900ce 0x8143b940018a12))) (q (q (w 0xb5c05940098e4a 0xcc3b940218006 0x743c94033806e 0xa041ba804c803b) (w 0x72411384c30962 0x1d8415385610906 0xc4417a82630516 0x45c00182d70066)) (q (w 0x641ad86490bee 0x74015802700ba 0x18bc10289ab0276 0xd6c32485c50042) (w 0xac013805d0032 0x2ecc32240338002 0x9c00c80330e62 0x4010802b00ba)))) (q (q (q (w 0xd619880028067 0xce019803f0005 0x44a01ec0530fc9 0x158c6598037094a) (w 0xc44148890f003a 0x6446c8255063a 0x8400182d7004e 0x1e6200ec02b00ba)) (q (w 0x1f9c39b880501da 0xa0400e84ef03ae 0x6402e803d09e6 0x8413a802b004e) (w 0x1e5a00ec0330002 0x1cd43f286d5013e 0x96414084f30146 0xfe419e88d905e2))) (q (q (w 0xe34263843f0152 0xb5c0108c3306ee 0x641c281a10192 0x4010c0030056) (w 0x63200ec01d0066 0x62400080030bba 0x118c36f4001803a 0x113c22a84570dfe)) (q (w 0x124c371800304a2 0x1bcc00c80010de2 0x1ba200ec00101ce 0x27541c9815117e2) (w 0x2a3c37f40338b02 0x13bc22784550df2 0x6427982810066 0x1bc41eb86e10de6)))))))) (q (q (q (q (q (q (q (w 0x7437b82750002 0xfc00ec00101ce 0x3437c40338006 0x17401286ff09de) (w 0x1bcc00c80070dce 0xcc37b801d01ce 0x1e00086e10de2 0x1154374801f0dfd)) (q (w 0x1743788645040a 0x1b8400180f50056 0x400c86f3000e 0xd401286fe801b) (w 0x1bcc00c86e100ba 0x1bc4003802b0dce 0x1c0108001001a 0x40018079001a))) (q (q (w 0xe01181b48003 0xeea003c2d90091 0x46000800d8022 0x56a00cc81107d9) (w 0x1b34581401d8c16 0x11c2568bf68043 0x240400640238002 0x96000800503b2)) (q (w 0xb408780eb0f3d 0x1e2c3a181570ee6 0xce01384ab0f3a 0x944016844f0265) (w 0xa01ac4230e82 0x22a428a4003821e 0x43c0da80030b7e 0x2adc23787888007)))) (q (q (q (w 0x1d04128802d089e 0x80405b84230006 0x124c00080050066 0x84201ec025004e) (w 0xf5c0a887f50332 0x22fc2118421021e 0xd43c340418076 0x1260878204806b)) (q (w 0x10401a804d8076 0x4002821b09ea 0xf4012803b0926 0x7ec2df403589ee) (w 0x43c13383d7109e 0x18a020c03b117e 0x10413383d70906 0x4002821b117e))) (q (q (w 0x6bc56040418076 0xacc00080ef026a 0xcec29980f70e0e 0xdc3c183d70012) (w 0xec16e87870eea 0x9401d80410092 0x32004c035007a 0x3600080050f76)) (q (w 0x81200cc0190369 0x1400c87930082 0x1f543be810f0002 0x243d3800d0b86) (w 0x10c48083b48013 0x3600082d303b2 0x6600088570041 0x185c31681c51521))))) (q (q (q (q (w 0xe741088213029e 0x1e7c0e9852708aa 0x416c84a10ac6 0x43c3ca878f0926) (w 0x108420d877307ae 0x10640608419004e 0x185c34b8a528043 0xf24347819903d6)) (q (w 0x114c22884550c86 0x1e641eb8251176a 0x963ca87430ee6 0x16fa01ac0370181) (w 0xd408781b5183e 0x15342498021004a 0x8600c800d004e 0x22a45da84190181))) (q (q (w 0x1df41eb81b50b7e 0x3401380210f26 0x8600080050012 0x1e24012c52703f9) (w 0x416c84a10ac6 0x6400687750f06 0x16fc24181fa806b 0x43c1eb884f00c6)) (q (w 0xdc01a403b84ce 0x2a6c2314035801a 0x86c01d8034807b 0x1df201ac00d004e) (w 0x86c01080350076 0x14004800d004e 0x2a3c39b40098002 0x113c2a9806d0a66)))) (q (q (q (w 0x124c000800504a2 0x1cbc21187290e42 0x2439d80090e62 0x860608726801b) (w 0x2bec12884e90aa5 0x86c42980210832 0x1cb42498001000a 0x8639787310e42)) (q (w 0x416980430769 0x158c012873c806b 0x1cc400082d90942 0x8400c87370e52) (w 0x154a010c009001a 0x2bec128844f168a 0x124c00080210832 0x1cbc39887210e5a))) (q (q (w 0x2cba004c00d0012 0x400280a5044a 0x360048a95010a 0x7ec0fb85fd05d1) (w 0x18c1c9848309b6 0x43c04a8267108a 0x4421583d702a2 0x1410d800d018e)) (q (w 0xb3c00980b50002 0x337417440218012 0x27140fd85fd007a 0x43c13380630906) (w 0xd421583d702a2 0x86c00680c70032 0x21405a8001000a 0x3601080090026)))))) (q (q (q (q (q (w 0x142c639840b0975 0x1404c8257024a 0x2ccc0e540218002 0x7244f0869f08fe) (w 0x21c24286931232 0x12e40e540258846 0x177c4f0869f1686 0x72431488610bea)) (q (w 0x120c0e28c3d0cde 0x99c0108737004a 0x4421181ef0856 0x1cc40098493059e) (w 0x14394804f018e 0x341eb8a950002 0x74a008c009016a 0x1124030862d073a))) (q (q (w 0x11f420d8421088a 0x9605a83d70002 0xdb4003817f15f5 0x943b0847f01ee) (w 0x21c34989e10ca6 0x99c04c80b50312 0x1e00080350856 0x7dc57481290299)) (q (w 0x277c18083990592 0x3bc07f855303a6 0x1c24189c5007a 0x2d40c480110032) (w 0x1ccc0098a95010a 0x1ca402780c70e62 0x240008005001a 0x260118026800f)))) (q (q (q (w 0x136a006c3bb0001 0x4600a835100aa 0xef200ac10f0535 0x8e57d82d9045e) (w 0x2012c0010f1e 0x3c00840358046 0x139441e800c801f 0x1e3c1dd4011885a)) (q (w 0x5dc44a40438002 0x13e00081bd0002 0x5dc33480cf09f5 0x10c00081bd08aa) (w 0xeea021c00907ae 0x4402780430f76 0x140038275085a 0x126c39a40118002))) (q (q (w 0xf5c5488a03136a 0x4dc29380f703c2 0x16dc19180ef1822 0x2a3c1c8844f0c12) (w 0x2d7c1e5887112fe 0x139443a883d0726 0x9d42168009146a 0x440008005000e)) (q (w 0xce01987268087 0x38439d810f01d9 0x2752027c8bf0846 0x1360a8804d17c2) (w 0x1c8439d802d0e79 0xcc1eb804f009a 0x1c13a842d0012 0x10c0088001000a))))) (q (q (q (q (w 0x10e13380ae8023 0x5441eb87ff0f12 0x19340b28774809b 0x3b42e0810f0caa) (w 0x1410d804d08aa 0x1361eb80070002 0x9d4216800f0775 0x13e0008005000e)) (q (w 0x10b400780230021 0x140038275146a 0xf5c02140118002 0x20ac3f287930efa) (w 0x2410d80110e62 0x140038275085a 0x2f1a008c04f0002 0xdc00187310aa6))) (q (q (w 0x2dc07781370832 0x4ec096816f005e 0x2b5c0a28843077a 0xcbc5ea83bf0282) (w 0x441008bf10b8e 0x3c51a8009009e 0x9d40008005085a 0x3c0064003800e)) (q (w 0xf54253400d885a 0x14cc39b40118846 0x8e394873b05c2 0x8141f3810f0861) (w 0x2401980110046 0x9d4001800d085a 0x8e0008005000e 0x213c08780a10b79)))) (q (q (q (w 0x340a8804d0872 0x10b4001800907ae 0x4002800704ea 0xbe0038003049a) (w 0x106401b80490499 0x10b4004845f005e 0x1c13a8003001a 0xfa40118001000a)) (q (w 0x3e2004c0070006 0x51458886bd0096 0x2b5c4e5831904c2 0x2fc40eb81d1077e) (w 0xc00680090402 0x1c13a8001000a 0x28d401a80208007 0x4c27780bd0013))) (q (q (w 0x1c13a806b0a86 0x243f3400d8006 0x1eec3f28a9509de 0x1c13a8003001a) (w 0x1e24427879e8007 0x2d9c5ed89d4800f 0x9c1eb877d117e 0x842004c0030056)) (q (w 0x43c044800d97be 0xac01383d70012 0x644004c1ff0006 0x4318858504aa) (w 0x47c5be40238006 0xf5c000833b0082 0xc015877d004e 0xbc3188706805f))))))) (q (q (q (q (q (q (w 0xc01580010ee6 0x18c40ff800c805f 0x4017810f0076 0xac01383d70436) (w 0x2e341e1400d8006 0x18c4188818b18c2 0x3400180010402 0x6c1bc400d8046)) (q (w 0xc006801b8312 0x22006c001000a 0x3c51a80350c62 0x9d4001825500de) (w 0x260008005001a 0x22007c2b50001 0xc318800f048a 0x73411c40098002))) (q (q (w 0xba400a81f70392 0x16f42df888f0b26 0x117c21c8a0f04ce 0xc015802703fe) (w 0x4002800d04ea 0x400186310012 0x400d80048013 0x141588002801f)) (q (w 0x7c0eb40158002 0x54000800504ea 0xc006800f0012 0x108c250873a8013) (w 0x82419d873d0832 0x1c041eb826708ae 0x9c39887250e4e 0xc31880090056)))) (q (q (q (w 0xa4398400d8002 0x5600080090006 0x108c016400d801a 0x1c84049873d0e76) (w 0x2401580270e62 0x7c16e8001000a 0xe00a8003001a 0x76416581690555)) (q (w 0x432004c0030002 0x1c243ce81e90832 0x43c9877307de 0x61a006c0470006) (w 0x115c1ef80cb0106 0x1d0438388bf05fe 0x11c00080050efe 0x108c097401583fe))) (q (q (w 0x6e08780e50e3a 0xccc0e187f50579 0x115c0f480b90572 0x182c00d803905fe) (w 0x283c2de880f0b6a 0x11c0018015021e 0xe4389401583fe 0x11c00a877d0b86)) (q (w 0x24006803f002b 0xc06c8001000a 0x24ac3058a448013 0x6a4101880f028e) (w 0x2c0d8848b0302 0x5a412f884701ee 0x4165817702e2 0x400281ff0006))))) (q (q (q (q (w 0xe645c983c28037 0x131c1b68d0b09ce 0x10ec57d856113de 0x4340d08419006e) (w 0x14006801505b2 0xb7c0ff80470002 0xc06c80090036 0x12ac083879e8013)) (q (w 0xc0407040158f26 0x6e0a883e5115a 0x1e9c0d181110f61 0x5423580470036) (w 0x137411d85270352 0xe6c101892b0362 0x3dc00580fd0136 0x5a412f88470916))) (q (q (w 0xc165817702e2 0xc06e8001000a 0x25ec0d28016802b 0xf742168a35144a) (w 0x14200dc0030366 0x6c08d401f8bee 0x1e2c3ce84ab0a36 0x400287930ee6)) (q (w 0xc00a804705be 0xe4c1c583c28047 0xdc42608685095e 0x6a40cb844f072e) (w 0x76a013c0030752 0x9c07080298602 0x22fc42885bd11c2 0xb600080050006)))) (q (q (q (w 0xea4013844f13a5 0x20c1ef40278006 0x202c26b829f0602 0x54400080050006) (w 0x17140148006805f 0x11c00186670cbe 0x43c15c8160800f 0xa62b387890fee)) (q (w 0xb4013802f000e 0xc16f8001000a 0x1eca016c151008e 0x203c013865d0ace) (w 0x1dd43d8884f0846 0x11c0008005005a 0x236a013c00305be 0x23842e08193053a))) (q (q (w 0x16f451283d1002e 0x21440d983dd085a 0x1400188bf0846 0x6a421740178002) (w 0xce00183a9005b 0xbc003851b03c5 0xb7c023801702be 0x213a00bc1510006)) (q (w 0x1dd43d8845500be 0xcc00b80358f66 0x1fb200bc047004e 0x170c08780970066) (w 0x11c00b87a70efa 0xc040ed85bc802f 0xc45f80e110a2 0x9c014802e804f)))))) (q (q (q (q (q (w 0x5440238003000e 0x8a003c047006a 0x5e0048015002e 0x8e19181a91821) (w 0x11045d540278006 0x7c3248667176a 0x55c255810f027a 0x1dcc3c587950f3a)) (q (w 0x400280030f26 0x2741b9401f808e 0x133426784e5011a 0x6a454d8397078e) (w 0x1400183a90646 0xb7c00480070002 0x5400f80170006 0x1fb400e87e6800f))) (q (q (w 0x213c04b84ef101e 0x170c3f287eb021e 0x7c00387a70efa 0x1e00b8015008e) (w 0x11a200bc003007d 0x342c1cc865d045a 0x9fc3cf8567066e 0x68401380250832)) (q (w 0x11c0018001021a 0x117c0238773021e 0x40028793002e 0x7e00b8006803b) (w 0xdb40a889ef0939 0x142c11d822d0786 0x342c1cc84e703ee 0x2bec2b0803d098e)))) (q (q (q (w 0x68416c84190876 0x11c0008005021a 0x7c00e800305be 0x1e0048015000e) (w 0x4741d9822908e5 0x289403989df085a 0x1400181b307ba 0x6c019800101de)) (q (w 0x4c0428189000a 0x260038001152a 0x83c1d6819d0a25 0x1c54a80090042) (w 0x131c12b83368027 0xb6421d827f0ac2 0x406e810d0342 0x4c00480158006))) (q (q (w 0x40028007152a 0xbfc22b81ba800f 0x1cf2004c7310e52 0x137429381a9020e) (w 0xeec00580fd0362 0xc000817102d2 0x1cec02384230e5a 0x1c04011873c8027)) (q (w 0x4c170800900b6 0xc000800500ce 0x1cec21187270e52 0x260038731008e) (w 0x2454a802100cd 0x19a004c0070006 0xc00480070032 0xcdc11d8af88027))))) (q (q (q (q (w 0x1584263884d0e7a 0xb6420c843b04fe 0x406e810d0342 0x1400980030a9a) (w 0x1c9c39887290002 0x52003c009000e 0x240038a950026 0x6a003c001000a)) (q (w 0x902004c00305be 0x30f2009c003005a 0x6cc03989df18be 0x4c00082d50006) (w 0x1c00080050012 0x142c26780728027 0xc12a8045096a 0x560158001000a))) (q (q (w 0xc41a18ad90785 0x3cc0a984010326 0xf1c5d284cd099e 0x6a43048397067a) (w 0x140018241063e 0x416a86310056 0xfa400884808033 0x10e4507880f0cba)) (q (w 0x7fc00a8019121e 0xc16f80010c62 0x3c009802b008e 0x29c39e4011800e) (w 0x954225839316ce 0x19c2cc864d1186 0x1204333865d0cbe 0x1c04659842308ae)))) (q (q (q (w 0x1cc439386310e76 0x11c00080050022 0x46003800f0006 0x18c40004013802e) (w 0x954068800c802b 0xc00a802b0026 0x1c0078001000a 0x10ec263400d8022)) (q (w 0x4c006810d0192 0x400380030022 0x236419b8072801b 0x1cc441c82550b0a) (w 0x4416d811f001a 0x1400180070056 0x2400240078002 0xbcc00340098002))) (q (q (w 0xc0048001000a 0x5645fb81268013 0x2d940d880db0016 0xc000816d08c2) (w 0x240038001000a 0x5b418b89408013 0x400280090006 0xe)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h45 h55 h59 h61 h90 h95 h103 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2075881 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4162,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 Z1064 117),(R u98 Z2154 98),Z3595⟩,⟨(R (R Z298 u66 66) u86 86),Z1277,(R (R Z2458 u47 47) u64 64),Z3818⟩,⟨Z519,Z1504,(R u55 (R u40 Z2869 40) 55),(R Z3940 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R u40 (R u34 Z1811 34) 40),(R Z3229 u128 128),Z4044⟩⟩,⟨⟨(R u1 Z99 1),(R u55 Z1139 55),Z2228,Z3639⟩,⟨Z353,(R (R Z1363 u31 31) u59 59),Z2623,Z3859⟩,⟨Z588,Z1542,(R (R Z2960 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z790,(R u34 Z1910 34),Z3375,Z4065⟩⟩,⟨⟨Z158,Z1190,(R u45 Z2283 45),Z3716⟩,⟨(R u1 Z417 1),Z1411,Z2679,Z3898⟩,⟨Z621,(R (R Z1656 u95 95) u128 128),(R u90 Z3001 90),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 (R u103 Z2002 103) 111),Z3464,Z4091⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1234 u84 84) u86 86),Z2342,Z3760⟩,⟨Z459,Z1455,Z2768,(R Z3919 u79 79)⟩,⟨Z695,(R u98 Z1731 98),(R (R Z3119 u123 123) u128 128),Z4021⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2112 u107 107) u109 109),Z3542,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4166,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R u98 Z2161 98),Z3613⟩,⟨Z308,(R u90 (R u82 Z1322 82) 90),(R (R Z2538 u81 81) u114 114),Z3824⟩,⟨Z525,Z1515,(R (R Z2907 u119 119) u128 128),Z3945⟩,⟨Z777,(R u98 Z1827 98),Z3321,Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R Z1150 u31 31),Z2232,Z3649⟩,⟨Z382,Z1381,(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨Z598,Z1617,Z2966,(R Z3966 u79 79)⟩,⟨Z795,(R u40 (R u34 Z1917 34) 40),Z3412,Z4071⟩⟩,⟨⟨(R Z165 u2 2),Z1197,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3724⟩,⟨(R u1 Z424 1),(R u90 Z1421 90),(R (R Z2697 u84 84) u114 114),Z3903⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),(R u90 Z3010 90),Z3990⟩,⟨Z917,(R u40 Z2028 40),Z3489,Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1251,Z2348,Z3765⟩,⟨(R (R Z484 u2 2) u26 26),(R (R Z1473 u31 31) u61 61),(R u117 Z2787 117),Z3924⟩,⟨Z701,(R u98 Z1739 98),Z3177,Z4028⟩,⟨(R u18 Z974 18),(R u34 Z2122 34),Z3559,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z329,(R u90 (R u82 Z1332 82) 90),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z541,(R u90 Z1527 90),Z2922,(R Z3950 u107 107)⟩,⟨Z781,(R u98 Z1841 98),Z3328,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1167,Z2240,Z3665⟩,⟨(R Z402 u104 104),(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨Z612,(R (R Z1629 u31 31) u64 64),(R Z2989 u26 26),(R (R Z3972 u79 79) u112 112)⟩,⟨Z815,(R u98 Z1936 98),Z3437,Z4077⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1205,(R u45 Z2330 45),Z3737⟩,⟨(R u65 Z441 65),Z1427,(R u117 Z2736 117),(R Z3909 u112 112)⟩,⟨(R u45 Z634 45),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),Z4009⟩,⟨Z935,Z2064,Z3496,Z4101⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1262 90),Z2375,Z3774⟩,⟨Z498,Z1490,(R u63 (R u55 Z2815 55) 63),(R Z3929 u107 107)⟩,⟨Z710,(R u103 Z1778 103),(R (R Z3200 u61 61) u64 64),Z4033⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3574,Z4145⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1095 18),Z2223,Z3632⟩,⟨(R u103 Z336 103),Z1343,(R u55 Z2601 55),Z3848⟩,⟨(R (R Z563 u79 79) u107 107),(R u90 Z1533 90),(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z785,(R u117 (R u103 Z1881 103) 117),Z3339,Z4061⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),Z2265,Z3691⟩,⟨(R u1 Z408 1),Z1401,Z2664,Z3881⟩,⟨Z617,Z1646,Z2994,(R Z3978 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1949 98),Z3458,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1228,(R u45 Z2335 45),Z3746⟩,⟨(R u65 Z449 65),(R u90 Z1436 90),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3915⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1715 34),Z3111,Z4017⟩,⟨Z961,(R u45 Z2077 45),Z3521,(R Z4118 u107 107)⟩⟩,⟨⟨(R Z270 u2 2),(R u90 Z1268 90),(R (R Z2379 u109 109) u112 112),Z3800⟩,⟨Z513,(R (R Z1499 u95 95) u125 125),(R u55 (R u40 Z2862 40) 55),Z3936⟩,⟨Z720,Z1799,(R (R Z3224 u125 125) u128 128),Z4037⟩,⟨Z1025,(R u98 Z2145 98),Z3589,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4163,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u117 Z1065 117),(R u98 Z2157 98),Z3596⟩,⟨Z300,Z1280,Z2488,Z3820⟩,⟨Z521,Z1509,(R u40 Z2878 40),Z3941⟩,⟨(R (R Z748 u31 31) u47 47),(R u40 (R u34 Z1812 34) 40),Z3317,Z4046⟩⟩,⟨⟨(R u1 Z100 1),(R u55 Z1142 55),Z2229,Z3641⟩,⟨(R u40 Z357 40),(R (R Z1364 u31 31) u59 59),Z2624,Z3860⟩,⟨Z590,(R u90 Z1545 90),(R (R Z2961 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z791,(R u34 Z1911 34),Z3384,Z4066⟩⟩,⟨⟨Z159,Z1191,(R u45 Z2285 45),Z3718⟩,⟨(R u1 Z420 1),Z1412,Z2681,Z3900⟩,⟨(R u45 Z622 45),(R (R Z1657 u95 95) u128 128),Z3003,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3465,Z4092⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2343,Z3762⟩,⟨Z460,(R (R Z1469 u31 31) u61 61),(R Z2776 u53 53),Z3920⟩,⟨Z697,(R u98 Z1732 98),(R (R Z3120 u123 123) u128 128),(R Z4023 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2116 u107 107) u109 109),Z3543,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u98 Z2163 98),Z3614⟩,⟨Z314,(R u90 (R u82 Z1323 82) 90),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z529,Z1516,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3946⟩,⟨Z778,(R u98 Z1828 98),Z3323,Z4050⟩⟩,⟨⟨(R u1 Z104 1),Z1156,Z2233,Z3651⟩,⟨Z387,(R (R Z1389 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z600,Z1620,Z2968,(R Z3967 u79 79)⟩,⟨Z796,(R u40 (R u34 Z1918 34) 40),Z3417,Z4073⟩⟩,⟨⟨Z172,Z1199,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3730⟩,⟨(R u1 Z426 1),(R u90 Z1423 90),(R (R Z2699 u84 84) u114 114),Z3904⟩,⟨(R u45 Z631 45),(R u34 (R u1 Z1668 1) 34),(R Z3012 u114 114),(R Z3995 u107 107)⟩,⟨Z922,(R u40 Z2029 40),Z3491,Z4098⟩⟩,⟨⟨(R u65 Z231 65),(R Z1256 u26 26),Z2349,Z3767⟩,⟨Z486,Z1478,Z2793,Z3925⟩,⟨Z704,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3196,Z4030⟩,⟨(R u18 Z981 18),(R u34 Z2125 34),Z3560,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨(R u103 Z330 103),(R u90 (R u82 Z1334 82) 90),Z2594,Z3840⟩,⟨Z546,Z1529,(R (R Z2933 u59 59) u61 61),(R Z3952 u112 112)⟩,⟨Z782,Z1852,Z3333,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1177 u95 95) u119 119),Z2241,Z3666⟩,⟨(R Z403 u104 104),Z1394,Z2647,Z3875⟩,⟨Z613,(R (R Z1630 u31 31) u64 64),(R Z2990 u26 26),(R Z3973 u79 79)⟩,⟨Z817,(R u98 Z1937 98),Z3439,Z4078⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1216,(R u45 Z2331 45),Z3739⟩,⟨(R u65 Z443 65),Z1430,(R u117 Z2745 117),Z3910⟩,⟨(R u45 Z638 45),(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),Z4011⟩,⟨Z940,(R u45 Z2065 45),Z3498,Z4102⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1264 90),(R (R Z2376 u109 109) u112 112),Z3793⟩,⟨(R u90 Z501 90),(R (R Z1495 u95 95) u125 125),(R u63 (R u55 Z2824 55) 63),(R Z3931 u112 112)⟩,⟨Z713,(R u103 Z1779 103),(R (R Z3201 u61 61) u64 64),Z4034⟩,⟨(R u18 Z986 18),(R u34 Z2132 34),Z3575,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1129,Z2224,Z3633⟩,⟨(R u103 Z342 103),Z1344,(R u55 Z2606 55),Z3849⟩,⟨(R (R Z564 u79 79) u107 107),Z1536,Z2946,Z3958⟩,⟨Z786,(R u117 (R u103 Z1894 103) 117),Z3341,Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2269,Z3694⟩,⟨(R u1 Z411 1),Z1402,Z2665,Z3895⟩,⟨Z618,(R Z1653 u95 95),(R u90 Z2995 90),(R Z3979 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1950 98),Z3460,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1229 u84 84) u86 86),(R u45 Z2337 45),Z3756⟩,⟨(R u65 Z450 65),Z1439,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3916⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1719 34),Z3112,Z4018⟩,⟨Z962,Z2088,Z3525,(R Z4120 u107 107)⟩⟩,⟨⟨Z275,(R u90 Z1271 90),(R u40 Z2446 40),Z3813⟩,⟨Z516,Z1500,(R u55 Z2863 55),Z3937⟩,⟨Z722,(R u40 (R u34 Z1800 34) 40),(R (R Z3225 u125 125) u128 128),(R Z4039 u107 107)⟩,⟨Z1037,(R u98 Z2148 98),Z3591,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4164,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u117 Z1069 117),(R u98 Z2158 98),Z3602⟩,⟨Z302,(R u90 (R u82 Z1316 82) 90),(R Z2511 u53 53),Z3821⟩,⟨Z522,Z1510,Z2898,Z3943⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),Z3318,Z4047⟩⟩,⟨⟨(R u1 Z101 1),(R u55 Z1145 55),Z2230,Z3642⟩,⟨Z374,(R (R Z1366 u31 31) u59 59),Z2630,Z3861⟩,⟨Z591,(R Z1550 u86 86),(R (R Z2964 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨Z792,(R u34 Z1912 34),Z3385,(R Z4068 u107 107)⟩⟩,⟨⟨Z160,Z1192,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3719⟩,⟨(R u1 Z421 1),Z1413,Z2690,Z3901⟩,⟨(R u45 Z625 45),Z1659,(R u90 Z3004 90),Z3987⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2025 40),Z3467,Z4095⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2344,Z3763⟩,⟨Z472,(R (R Z1470 u31 31) u61 61),(R u117 Z2781 117),Z3922⟩,⟨Z698,(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),(R Z4025 u112 112)⟩,⟨(R u18 Z971 18),Z2117,Z3547,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1083 18),Z2166,Z3615⟩,⟨Z317,(R u90 (R u82 Z1325 82) 90),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z530,Z1520,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3947⟩,⟨Z779,(R u98 Z1839 98),Z3325,Z4051⟩⟩,⟨⟨(R u65 Z116 65),Z1158,Z2235,Z3661⟩,⟨Z391,(R (R Z1390 u95 95) u123 123),(R Z2643 u119 119),Z3868⟩,⟨Z610,Z1623,Z2971,(R Z3968 u79 79)⟩,⟨Z797,(R u34 Z1922 34),Z3432,Z4075⟩⟩,⟨⟨Z176,Z1200,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3733⟩,⟨(R u65 Z434 65),(R u90 Z1424 90),(R u117 Z2732 117),Z3905⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z3071,(R Z3999 u112 112)⟩,⟨Z926,(R u40 Z2031 40),Z3493,Z4099⟩⟩,⟨⟨(R u65 Z232 65),(R Z1259 u26 26),Z2355,Z3769⟩,⟨(R u90 Z491 90),Z1479,(R (R Z2805 u86 86) u114 114),Z3926⟩,⟨Z705,Z1746,(R (R Z3198 u61 61) u64 64),Z4031⟩,⟨(R u18 Z982 18),(R u34 Z2126 34),Z3561,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1093 18),(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z332,(R u90 Z1337 90),(R u55 Z2595 55),Z3841⟩,⟨(R (R Z560 u79 79) u107 107),Z1530,(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z783,(R u45 Z1861 45),Z3335,Z4057⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),Z2242,Z3670⟩,⟨(R Z404 u104 104),Z1399,Z2655,Z3878⟩,⟨Z614,(R (R Z1631 u31 31) u64 64),(R Z2991 u26 26),(R Z3975 u79 79)⟩,⟨Z820,(R u98 Z1938 98),Z3452,(R Z4081 u107 107)⟩⟩,⟨⟨Z194,Z1217,(R u45 Z2332 45),Z3741⟩,⟨(R u65 Z446 65),(R u90 Z1432 90),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3912⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4013⟩,⟨Z941,(R u45 Z2070 45),Z3505,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1265 90),(R (R Z2377 u109 109) u112 112),Z3794⟩,⟨(R Z507 u66 66),(R (R Z1496 u95 95) u125 125),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3932⟩,⟨Z718,(R u103 Z1791 103),Z3220,Z4035⟩,⟨Z995,(R u34 Z2135 34),Z3578,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u55 Z1133 55),Z2226,Z3635⟩,⟨(R u103 Z345 103),Z1349,(R u55 Z2607 55),Z3854⟩,⟨Z565,(R u90 Z1538 90),Z2947,Z3959⟩,⟨Z787,Z1905,Z3351,Z4063⟩⟩,⟨⟨(R u65 Z130 65),Z1184,(R (R Z2270 u107 107) u112 112),Z3697⟩,⟨(R u1 Z414 1),Z1403,Z2670,Z3896⟩,⟨Z619,(R (R Z1654 u95 95) u128 128),Z2997,(R Z3980 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u111 (R u103 Z1995 103) 111),Z3462,Z4087⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1230 u84 84) u86 86),(R u45 Z2339 45),Z3758⟩,⟨(R u65 Z452 65),Z1447,Z2753,Z3917⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z3117,Z4019⟩,⟨Z963,Z2100,Z3539,(R Z4121 u107 107)⟩⟩,⟨⟨Z288,Z1273,Z2448,Z3816⟩,⟨Z517,Z1502,(R u55 (R u40 Z2865 40) 55),Z3938⟩,⟨Z723,(R u34 Z1801 34),(R (R Z3226 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨(R Z1046 u53 53),(R u98 Z2151 98),Z3593,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4165,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1070 u81 81) u86 86),(R u98 Z2160 98),Z3603⟩,⟨Z305,(R u90 (R u82 Z1319 82) 90),(R u117 Z2525 117),Z3823⟩,⟨Z524,Z1514,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3944⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1815 34),Z3319,Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R u55 Z1148 55),Z2231,Z3644⟩,⟨Z380,(R (R Z1367 u31 31) u59 59),Z2636,Z3863⟩,⟨Z592,Z1606,Z2965,(R Z3965 u79 79)⟩,⟨Z793,(R u40 (R u34 Z1916 34) 40),Z3395,(R Z4070 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),Z1196,(R (R u45 Z2298 45) u47 47),Z3722⟩,⟨(R u1 Z423 1),Z1414,(R (R Z2696 u84 84) u114 114),Z3902⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1663 1) 34),(R u90 Z3007 90),Z3989⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u40 Z2026 40),Z3488,Z4096⟩⟩,⟨⟨(R u65 Z226 65),Z1248,Z2345,Z3764⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1471 u31 31) u61 61),(R u117 Z2782 117),Z3923⟩,⟨Z700,(R u98 Z1736 98),(R Z3123 u128 128),Z4026⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3553,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1087 18),Z2174,Z3616⟩,⟨(R Z323 u39 39),(R u90 (R u82 Z1329 82) 90),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z531,(R Z1525 u26 26),Z2912,Z3948⟩,⟨Z780,(R u98 Z1840 98),Z3327,Z4052⟩⟩,⟨⟨(R u65 Z117 65),Z1161,Z2236,Z3663⟩,⟨(R Z401 u104 104),(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z611,(R (R Z1628 u31 31) u64 64),Z2977,(R (R Z3970 u79 79) u107 107)⟩,⟨Z814,(R u34 Z1924 34),Z3434,Z4076⟩⟩,⟨⟨Z185,Z1202,Z2329,Z3735⟩,⟨(R u65 Z437 65),Z1426,(R u117 Z2733 117),(R Z3907 u107 107)⟩,⟨(R u45 Z633 45),(R u98 (R u65 Z1689 65) 98),Z3087,Z4005⟩,⟨Z934,(R u40 (R Z2034 u39 39) 40),Z3495,Z4100⟩⟩,⟨⟨(R u65 Z233 65),(R Z1260 u26 26),Z2374,Z3773⟩,⟨(R u90 Z497 90),Z1481,(R u63 (R u55 Z2811 55) 63),Z3927⟩,⟨Z706,(R Z1769 u39 39),(R (R Z3199 u61 61) u64 64),Z4032⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3572,Z4141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨(R u103 Z333 103),Z1341,(R u55 Z2600 55),Z3847⟩,⟨(R (R Z561 u79 79) u107 107),(R u90 Z1532 90),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z784,(R (R Z1875 u39 39) u53 53),Z3337,Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),Z2247,Z3690⟩,⟨Z406,Z1400,Z2656,Z3879⟩,⟨Z615,Z1643,Z2992,(R Z3977 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1948 98),Z3456,(R Z4082 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),Z1218,(R u45 Z2333 45),Z3745⟩,⟨(R u65 Z447 65),(R u90 Z1433 90),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3914⟩,⟨Z652,(R u34 Z1714 34),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨Z960,(R u45 Z2076 45),Z3512,(R Z4116 u107 107)⟩⟩,⟨⟨Z262,(R u90 Z1267 90),(R (R Z2378 u109 109) u112 112),Z3799⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),Z2859,Z3934⟩,⟨Z719,(R Z1796 u107 107),Z3221,Z4036⟩,⟨Z1023,(R u34 Z2137 34),Z3579,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u55 Z1136 55),Z2227,Z3637⟩,⟨(R Z347 u79 79),(R Z1362 u31 31),(R u55 Z2613 55),Z3858⟩,⟨Z569,(R u90 Z1539 90),(R (R Z2959 u123 123) u125 125),Z3960⟩,⟨Z789,(R u40 (R u34 Z1906 34) 40),Z3355,Z4064⟩⟩,⟨⟨Z139,Z1187,(R (R Z2271 u107 107) u112 112),Z3706⟩,⟨(R u1 Z415 1),Z1404,Z2678,(R Z3897 u79 79)⟩,⟨Z620,(R (R Z1655 u95 95) u128 128),(R u90 Z2998 90),Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 (R u103 Z1999 103) 111),Z3463,Z4089⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1231 u84 84) u86 86),Z2341,Z3759⟩,⟨Z455,Z1452,Z2767,Z3918⟩,⟨Z694,(R u98 Z1730 98),(R (R Z3118 u123 123) u128 128),Z4020⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2111 u107 107) u109 109),Z3540,(R Z4122 u107 107)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1274,(R u40 Z2450 40),Z3817⟩,⟨Z518,Z1503,(R u55 Z2866 55),Z3939⟩,⟨Z735,(R u40 (R u34 Z1810 34) 40),(R (R Z3227 u125 125) u128 128),Z4042⟩,⟨Z1063,(R u98 Z2152 98),Z3594,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
