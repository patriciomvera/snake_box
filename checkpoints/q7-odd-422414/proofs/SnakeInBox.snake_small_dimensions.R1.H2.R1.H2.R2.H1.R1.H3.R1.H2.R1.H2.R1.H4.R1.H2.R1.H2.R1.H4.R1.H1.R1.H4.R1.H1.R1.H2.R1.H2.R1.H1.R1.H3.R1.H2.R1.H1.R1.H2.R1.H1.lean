import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288670225) (lf 136905372803273) (lf 141838208024582)) (node (lf 113811198713999) (lf 833265998702641304) (lf 3187075) (lf 113811198713999)) (node (lf 253979) (lf 647243) (lf 3490139) (lf 253979)) (node (lf 100616656707719) (lf 14832803989) (lf 126454307012636) (lf 100616656707719))) (node (node (lf 13356032135) (lf 434227) (lf 15906480301) (lf 13356032135)) (node (lf 7674566190327676371080) (lf 12684992669) (lf 3522847) (lf 7674566190327676371080)) (node (lf 1302559) (lf 15906513101) (lf 3506539) (lf 1302559)) (node (lf 12416524455) (lf 136903762043093) (lf 131953610063926) (lf 12416524455))) (node (node (lf 13624270987) (lf 12416622741) (lf 203417436438578) (lf 13624270987)) (node (lf 99516339658901) (lf 1630279) (lf 3424567) (lf 99516339658901)) (node (lf 2214846493) (lf 113813011087502) (lf 3375481) (lf 2214846493)) (node (lf 11678343306) (lf 1810525) (lf 11678343306) (lf 11678343306))) (node (node (lf 43432789811215) (lf 3825655861) (lf 136905574121688) (lf 43432789811215)) (node (lf 119307280490633) (lf 1035941177416278150) (lf 3293509) (lf 119307280490633)) (node (lf 1417385) (lf 712787) (lf 1179664) (lf 1417385)) (node (lf 1360113478899417102) (lf 1612345298024710182) (lf 1360113478899417102) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 1117024664621220008) (lf 9799024774)) (node (lf 96217938911367) (lf 4094058523) (lf 3350935) (lf 96217938911367)) (node (lf 87421711769739) (lf 13691871370) (lf 3514795) (lf 87421711769739)) (node (lf 127005338427527) (lf 48934106587159) (lf 113260301500446) (lf 127005338427527))) (node (node (lf 92919001391241) (lf 417811) (lf 13577380161131920359472) (lf 92919001391241)) (node (lf 7674638256168252833928) (lf 4094042145) (lf 3309861) (lf 7674638256168252833928)) (node (lf 10551960966121102983190) (lf 8707854109071898132620) (lf 3342701) (lf 10551960966121102983190)) (node (lf 15637815465) (lf 136903762043033) (lf 126457662455886) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 16712114389) (lf 7453250302387237781643)) (node (lf 954862087519248530) (lf 56630151012359) (lf 3359035) (lf 954862087519248530)) (node (lf 2214830105) (lf 132505178595533) (lf 3219847) (lf 2214830105)) (node (lf 12684992683) (lf 778327) (lf 12684992683) (lf 12684992683))) (node (node (lf 25840603750407) (lf 3825639449) (lf 1121530463204868280) (lf 25840603750407)) (node (lf 972865490711117960) (lf 14027399367) (lf 3440975) (lf 972865490711117960)) (node (lf 1368103) (lf 14228807826) (lf 85772107743256) (lf 1368103)) (node (lf 792729753094504590) (lf 127558852591782) (lf 792729753094504590) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 199018852991018) (lf 4764852231)) (node (lf 7600842263877932630150) (lf 172627352502298) (lf 3547567) (lf 7600842263877932630150)) (node (lf 86871821664394) (lf 7315497035) (lf 3457383) (lf 86871821664394)) (node (lf 1035927981128999046) (lf 119311441748167) (lf 136350046027806) (lf 1035927981128999046))) (node (node (lf 1138699) (lf 4094074931) (lf 132506789224625) (lf 1138699)) (node (lf 10403094675) (lf 1441222253529727008) (lf 3359023) (lf 10403094675)) (node (lf 88521357615247) (lf 12322848423588720590862) (lf 3482023) (lf 88521357615247)) (node (lf 3154485291) (lf 977398781112287384) (lf 1884262) (lf 3154485291))) (node (node (lf 112710479126669) (lf 1396146674501828630) (lf 66528305946681) (lf 112710479126669)) (node (lf 47832447000599) (lf 113812943986823) (lf 3350935) (lf 47832447000599)) (node (lf 88521357631633) (lf 132505178595473) (lf 3408255) (lf 88521357631633)) (node (lf 11879686285) (lf 6376054815) (lf 11879686285) (lf 11879686285))) (node (node (lf 87420906365067) (lf 8120639513) (lf 1941693) (lf 87420906365067)) (node (lf 1269787) (lf 14564335817) (lf 3424599) (lf 1269787)) (node (lf 56628540203047) (lf 7852499029) (lf 1245208) (lf 56628540203047)) (node (lf 96218677297294) (lf 62129454243881) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 11208302727) (lf 1080961229026328744) (lf 1639371844329504812) (lf 11208302727)) (node (lf 114908697059465) (lf 499765) (lf 3408159) (lf 114908697059465)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 3342697) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 1777753) (lf 136351119769646) (lf 3825606697))) (node (node (lf 9597722763) (lf 12416622771) (lf 132506722107568) (lf 9597722763)) (node (lf 14161240211) (lf 1679561) (lf 3506479) (lf 14161240211)) (node (lf 10738720910) (lf 114363102478534) (lf 3277173) (lf 10738720910)) (node (lf 352267) (lf 1558297154291384394) (lf 136354877866086) (lf 352267))) (node (node (lf 918828891648401546) (lf 12349530290) (lf 136905641238745) (lf 918828891648401546)) (node (lf 47830836371463) (lf 118211393151111) (lf 3522881) (lf 47830836371463)) (node (lf 88521290514576) (lf 1728595) (lf 3539327) (lf 88521290514576)) (node (lf 1433647) (lf 57731273252903) (lf 1433647) (lf 1433647))) (node (node (lf 96216999387271) (lf 136901614297257) (lf 8658034801) (lf 96216999387271)) (node (lf 2080595987) (lf 15638012041) (lf 3342681) (lf 2080595987)) (node (lf 10847144907794660253702) (lf 14295916693) (lf 86871887822876) (lf 10847144907794660253702)) (node (lf 3288719377) (lf 132506789404873) (lf 3288719377) (lf 3288719377))))) (node (node (node (node (lf 1138823) (lf 7583703081) (lf 136905372803241) (lf 1138823)) (node (lf 96217938911371) (lf 1116994424628740264) (lf 3227907) (lf 96217938911371)) (node (lf 221203) (lf 5302214667) (lf 3539291) (lf 221203)) (node (lf 127005875314855) (lf 16443416725) (lf 131951865233436) (lf 127005875314855))) (node (node (lf 891803995215036551) (lf 3557187603) (lf 1974385) (lf 891803995215036551)) (node (lf 7674638247921714299016) (lf 4094107697) (lf 3178789) (lf 7674638247921714299016)) (node (lf 18144022454287) (lf 14027432077) (lf 3539307) (lf 18144022454287)) (node (lf 15637749927) (lf 119311441764505) (lf 136351656640566) (lf 15637749927))) (node (node (lf 11476885643) (lf 16443187381) (lf 203416228479026) (lf 11476885643)) (node (lf 117108525703317) (lf 56630151028807) (lf 3473719) (lf 117108525703317)) (node (lf 18144022437905) (lf 1712209) (lf 3424633) (lf 18144022437905)) (node (lf 1417261) (lf 1567303803253391388) (lf 1417261) (lf 1417261))) (node (node (lf 43433863553039) (lf 3825655849) (lf 136905574121656) (lf 43433863553039)) (node (lf 119309428072601) (lf 1035945575462789254) (lf 3342661) (lf 119309428072601)) (node (lf 1482921) (lf 679955) (lf 126453501706256) (lf 1482921)) (node (lf 1360113478899384334) (lf 128108608413863) (lf 1360113478899384334) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 6644391979) (lf 1105927)) (node (lf 113810124955783) (lf 4093992987) (lf 3449251) (lf 113810124955783)) (node (lf 86871888846994) (lf 13826089098) (lf 3359079) (lf 86871888846994)) (node (lf 127005875298439) (lf 12617996333166656897094) (lf 1294366) (lf 127005875298439))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 132507057856721) (lf 110511187435657)) (node (lf 1204243) (lf 3825606689) (lf 3326245) (lf 1204243)) (node (lf 10551960966121102983182) (lf 1695823) (lf 3285391) (lf 10551960966121102983182)) (node (lf 15637881001) (lf 136903762026649) (lf 136353267253326) (lf 15637881001))) (node (node (lf 86321394720907) (lf 31339772796967) (lf 16712114357) (lf 86321394720907)) (node (lf 47830433718291) (lf 12027736546106405347334) (lf 3391803) (lf 47830433718291)) (node (lf 2214830097) (lf 114912858316945) (lf 3416479) (lf 2214830097)) (node (lf 11611234445) (lf 778319) (lf 11611234445) (lf 11611234445))) (node (node (lf 43432789794823) (lf 8120639541) (lf 2007277) (lf 43432789794823)) (node (lf 972878685320454292) (lf 14564270279) (lf 3457359) (lf 972878685320454292)) (node (lf 30239724216359) (lf 1744981) (lf 86871619387416) (lf 30239724216359)) (node (lf 96768768688294) (lf 15503769766) (lf 96768768688294) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 199018181902378) (lf 2617434119)) (node (lf 7600842271574514024582) (lf 172627352436762) (lf 3383707) (lf 7600842271574514024582)) (node (lf 1286173) (lf 6241787981) (lf 3506535) (lf 1286173)) (node (lf 1035927981531652230) (lf 14497276114) (lf 100067235512366) (lf 1035927981531652230))) (node (node (lf 1812062219) (lf 7852171315) (lf 132506990739664) (lf 1812062219)) (node (lf 12013707411) (lf 1441222253529661472) (lf 3408175) (lf 12013707411)) (node (lf 87971601793166) (lf 12322848423038629232654) (lf 3391859) (lf 87971601793166)) (node (lf 368683) (lf 1117012018828214424) (lf 1966192) (lf 368683))) (node (node (lf 112711552868493) (lf 1396146124410372118) (lf 13872528070710125199416) (lf 112711552868493)) (node (lf 30238650327059) (lf 127008023060679) (lf 3375425) (lf 30238650327059)) (node (lf 88521357598865) (lf 132505178579089) (lf 3441023) (lf 88521357598865)) (node (lf 15906250925) (lf 6375989279) (lf 15906250925) (lf 15906250925))) (node (node (lf 96216999387275) (lf 101717107974297) (lf 134156258083004) (lf 96216999387275)) (node (lf 2080612379) (lf 15638077641) (lf 3473751) (lf 2080612379)) (node (lf 56628003266567) (lf 14564368595) (lf 126454038577176) (lf 56628003266567)) (node (lf 1450033) (lf 66527500755017) (lf 1450033) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 1080961228892078224) (lf 16175177933) (lf 13355786375)) (node (lf 114910844559501) (lf 499757) (lf 3440927) (lf 114910844559501)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 3391851) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 66526426882133) (lf 113261912113206) (lf 7046832169))) (node (node (lf 13624254603) (lf 12685058227) (lf 1085497268139327664) (lf 13624254603)) (node (lf 14161436819) (lf 1745097) (lf 3522863) (lf 14161436819)) (node (lf 10671571086) (lf 936862535504150670) (lf 3309941) (lf 10671571086)) (node (lf 96218878664843) (lf 1558297154291384346) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 1171471) (lf 12349530278) (lf 136905641238713) (lf 1171471)) (node (lf 47832447049751) (lf 127007486173319) (lf 3547567) (lf 47832447049751)) (node (lf 88521290481808) (lf 5839167571) (lf 86871082516496) (lf 88521290481808)) (node (lf 26941189349415) (lf 1612345848116297798) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 1056889) (lf 113809185431687)) (node (lf 2080595987) (lf 8560262142083443769480) (lf 3391835) (lf 2080595987)) (node (lf 10847144912192706764806) (lf 14832836821) (lf 100066027552796) (lf 10847144912192706764806)) (node (lf 7583703087) (lf 132506789404841) (lf 7583703087) (lf 7583703087))))) (node (node (node (node (lf 1204359) (lf 7583703057) (lf 1080992019110232232) (lf 1204359)) (node (lf 113810124955787) (lf 1116994424494424216) (lf 3293443) (lf 113810124955787)) (node (lf 221195) (lf 614411) (lf 3178845) (lf 221195)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 136349911810076) (lf 100617059360903))) (node (node (lf 84122371432583) (lf 3691405331) (lf 62129722695729) (lf 84122371432583)) (node (lf 7674638256168252850316) (lf 4094107681) (lf 3195173) (lf 7674638256168252850316)) (node (lf 18144022421519) (lf 15906611405) (lf 3178861) (lf 18144022421519)) (node (lf 12416589993) (lf 136903762043081) (lf 117661569302606) (lf 12416589993))) (node (node (lf 13624369291) (lf 16443220149) (lf 2007157) (lf 13624369291)) (node (lf 117110136316053) (lf 56630687899719) (lf 3506487) (lf 117110136316053)) (node (lf 2214846489) (lf 44535523123217) (lf 3449251) (lf 2214846489)) (node (lf 7315267629) (lf 14832803997) (lf 7315267629) (lf 7315267629))) (node (node (lf 25840603750411) (lf 3825655833) (lf 136905573990584) (lf 25840603750411)) (node (lf 119309428007049) (lf 5973286983) (lf 3162439) (lf 119309428007049)) (node (lf 1482925) (lf 118211795902611) (lf 131951059927056) (lf 1482925)) (node (lf 1360112928808026126) (lf 15571148998) (lf 1360112928808026126) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 97318524493969) (lf 199018853187658) (lf 1543626759)) (node (lf 113811198697607) (lf 3422904347) (lf 3482023) (lf 113811198697607)) (node (lf 86871888846986) (lf 1679437) (lf 3408231) (lf 86871888846986)) (node (lf 819750800968704134) (lf 12617996333166656897046) (lf 126454441230366) (lf 819750800968704134))) (node (node (lf 900812294115631238) (lf 12081062034) (lf 132507057856689) (lf 900812294115631238)) (node (lf 3422740499) (lf 1441184869865881632) (lf 3162407) (lf 3422740499)) (node (lf 10551960966121102950414) (lf 12322848423588720623686) (lf 3375473) (lf 10551960966121102950414)) (node (lf 15637749897) (lf 136903761928345) (lf 1753174) (lf 15637749897))) (node (node (lf 112709673787531) (lf 31339772796951) (lf 136355885252788) (lf 112709673787531)) (node (lf 30238650343447) (lf 118211393167559) (lf 3506491) (lf 30238650343447)) (node (lf 2214797329) (lf 132505178595529) (lf 3359103) (lf 2214797329)) (node (lf 15906218155) (lf 778271) (lf 15906218155) (lf 15906218155))) (node (node (lf 43433863667727) (lf 3825541145) (lf 2007261) (lf 43433863667727)) (node (lf 972878684850651272) (lf 15638012103) (lf 3490127) (lf 972878684850651272)) (node (lf 56628003282983) (lf 6241820755) (lf 100065759117336) (lf 56628003282983)) (node (lf 96768768688270) (lf 1908841) (lf 96768768688270) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 1941613) (lf 4764917767)) (node (lf 97316511015053) (lf 172626681348122) (lf 3244303) (lf 97316511015053)) (node (lf 121506572230805) (lf 7315628109) (lf 3539303) (lf 121506572230805)) (node (lf 3288670247) (lf 14497276102) (lf 1425454) (lf 3288670247))) (node (node (lf 2885804043) (lf 4094107701) (lf 132506990739632) (lf 2885804043)) (node (lf 14161191059) (lf 1441222253261226016) (lf 3440943) (lf 14161191059)) (node (lf 10738720922) (lf 114912858300615) (lf 3424627) (lf 10738720922)) (node (lf 3154468875) (lf 6241804315) (lf 2031736) (lf 3154468875))) (node (node (lf 112711552966797) (lf 101717107957927) (lf 13872528070710125068344) (lf 112711552966797)) (node (lf 47832446984211) (lf 118210990497927) (lf 3440961) (lf 47832446984211)) (node (lf 88521223381137) (lf 132505178546321) (lf 3473791) (lf 88521223381137)) (node (lf 15906349229) (lf 843875) (lf 15906349229) (lf 15906349229))) (node (node (lf 113809185431691) (lf 136901614297269) (lf 1056863) (lf 113809185431691)) (node (lf 2080612379) (lf 14027399305) (lf 3490135) (lf 2080612379)) (node (lf 56628540137479) (lf 14832804051) (lf 131951596797976) (lf 56628540137479)) (node (lf 3288719405) (lf 13282196226605859799080) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 16175177901) (lf 11208351879)) (node (lf 114910844690577) (lf 499741) (lf 3473695) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 3441003) (lf 8117414155484147122316)) (node (lf 7046897705) (lf 66526426882073) (lf 1490998) (lf 7046897705))) (node (node (lf 10403045515) (lf 16443154611) (lf 203417436569682) (lf 10403045515)) (node (lf 945853788618653843) (lf 1745101) (lf 3211569) (lf 945853788618653843)) (node (lf 1318945) (lf 114363102478478) (lf 3342709) (lf 1318945)) (node (lf 11678351531) (lf 1558297154291318810) (lf 11678351531) (lf 11678351531))) (node (node (lf 25839664226315) (lf 12282380454) (lf 136905641107641) (lf 25839664226315)) (node (lf 47832446984199) (lf 127008023044231) (lf 3178821) (lf 47832446984199)) (node (lf 88521156264080) (lf 696403) (lf 100065222246416) (lf 88521156264080)) (node (lf 25841409253391) (lf 1612345848116297766) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 96217938927759) (lf 136901614280857) (lf 1056881) (lf 96217938927759)) (node (lf 2080595979) (lf 1663051) (lf 3440987) (lf 2080595979)) (node (lf 100617059377319) (lf 16443449557) (lf 113260167282716) (lf 100617059377319)) (node (lf 62125695688721) (lf 136904835915977) (lf 62125695688721) (lf 62125695688721))))) (node (node (node (node (lf 1204363) (lf 91882494582086001678942224) (lf 1117020816129196200) (lf 1204363)) (node (lf 113811198697611) (lf 4094058539) (lf 3326211) (lf 113811198697611)) (node (lf 87421711769747) (lf 113813212455051) (lf 3318163) (lf 87421711769747)) (node (lf 127005875364007) (lf 1761367) (lf 100066161770526) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 450611) (lf 13577380161132188991536) (lf 92919001325703)) (node (lf 7674638256168252850312) (lf 8657543225) (lf 3260709) (lf 7674638256168252850312)) (node (lf 17044242358287) (lf 15906480269) (lf 3244397) (lf 17044242358287)) (node (lf 11879653513) (lf 119311441666201) (lf 1687630) (lf 11879653513))) (node (node (lf 13624500363) (lf 16443154581) (lf 1675405039931916340) (lf 13624500363)) (node (lf 954862087250813074) (lf 56630687948871) (lf 3522871) (lf 954862087250813074)) (node (lf 2214846481) (lf 62127843434513) (lf 3187075) (lf 2214846481)) (node (lf 11879686315) (lf 14832738461) (lf 11879686315) (lf 11879686315))) (node (node (lf 43432789794827) (lf 8120639543) (lf 136904768684216) (lf 43432789794827)) (node (lf 828750302635262088) (lf 7047028807) (lf 3408207) (lf 828750302635262088)) (node (lf 12081004712) (lf 14363033811) (lf 136349106503696) (lf 12081004712)) (node (lf 97318524477583) (lf 15571148966) (lf 97318524477583) (lf 97318524477583)))) (node (node (node (lf 2617368583) (lf 132503030849705) (lf 199018853187626) (lf 2617368583)) (node (lf 113811198828687) (lf 172627352502314) (lf 3514795) (lf 113811198828687)) (node (lf 85772310036618) (lf 6241755211) (lf 3424615) (lf 85772310036618)) (node (lf 1035923583082487942) (lf 12617996332616565440534) (lf 131951999451166) (lf 1035923583082487942))) (node (node (lf 900812294652502150) (lf 1482805) (lf 132507057660081) (lf 900812294652502150)) (node (lf 5570224147) (lf 1441222253529727024) (lf 3309863) (lf 5570224147)) (node (lf 10551960965571011592206) (lf 12322848423588720623630) (lf 3457393) (lf 10551960965571011592206)) (node (lf 1400875) (lf 1117012018962530504) (lf 131955757547606) (lf 1400875))) (node (node (lf 95118293082253) (lf 1396146674501828646) (lf 2039929) (lf 95118293082253)) (node (lf 47830836387863) (lf 127007486189767) (lf 3522875) (lf 47830836387863)) (node (lf 88521357631641) (lf 114912858284177) (lf 3383707) (lf 88521357631641)) (node (lf 12685025453) (lf 6376054863) (lf 12685025453) (lf 12685025453))) (node (node (lf 81605370723237347941498886) (lf 8120639529) (lf 1941725) (lf 81605370723237347941498886)) (node (lf 972878685320454280) (lf 13490512009) (lf 3408215) (lf 972878685320454280)) (node (lf 30239724199943) (lf 7852433491) (lf 113259898847256) (lf 30239724199943)) (node (lf 96768768655502) (lf 66528037642343) (lf 96768768655502) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 797232803100295312) (lf 7584194605) (lf 4765048839)) (node (lf 97316511015049) (lf 1548349) (lf 3359007) (lf 97316511015049)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 3309929) (lf 6936696433977169445004)) (node (lf 3825541159) (lf 14430126278) (lf 131953073193006) (lf 3825541159))) (node (node (lf 5033287691) (lf 7852236853) (lf 132506990543024) (lf 5033287691)) (node (lf 12013756563) (lf 178126521466952) (lf 3457327) (lf 12013756563)) (node (lf 87971601793166) (lf 114912858267791) (lf 3228021) (lf 87971601793166)) (node (lf 385067) (lf 5570650139) (lf 131956831289446) (lf 385067))) (node (node (lf 918820095555379338) (lf 101167352135846) (lf 13872528070709319761976) (lf 918820095555379338)) (node (lf 30238650327047) (lf 127008023109831) (lf 3473729) (lf 30238650327047)) (node (lf 88521290514584) (lf 941365585509941392) (lf 3506559) (lf 88521290514584)) (node (lf 8707709976289488486540) (lf 1892455) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 87420906365063) (lf 101717107875993) (lf 25636634718) (lf 87420906365063)) (node (lf 237595) (lf 15638143177) (lf 3539287) (lf 237595)) (node (lf 10846928735012546469894) (lf 16443416787) (lf 136349643374616) (lf 10846928735012546469894)) (node (lf 3288719401) (lf 136905372803303) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 13355835527) (lf 3691421747) (lf 132507057627309) (lf 13355835527)) (node (lf 6493974569610265067656) (lf 12685058205) (lf 3490079) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 3457387) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 12691760790363645214744) (lf 126456051843126) (lf 11879653543))) (node (node (lf 11476787339) (lf 12685090997) (lf 203417436569650) (lf 11476787339)) (node (lf 86321931657363) (lf 14228750536) (lf 3408183) (lf 86321931657363)) (node (lf 18144022470681) (lf 114363102445710) (lf 3252619) (lf 18144022470681)) (node (lf 11544125578) (lf 1558297153620230170) (lf 11544125578) (lf 11544125578))) (node (node (lf 25840603766799) (lf 1515577) (lf 136904835801273) (lf 25840603766799)) (node (lf 1253401) (lf 963883583378350214) (lf 3227973) (lf 1253401)) (node (lf 160532187676712) (lf 5704933395) (lf 113259361976336) (lf 160532187676712)) (node (lf 1360113478899417126) (lf 1612345848116068390) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 113810124972175) (lf 136901614182553) (lf 3162371) (lf 113810124972175)) (node (lf 2080595979) (lf 630859) (lf 3473755) (lf 2080595979)) (node (lf 127005338443943) (lf 14564368533) (lf 1277980) (lf 127005338443943)) (node (lf 7583703085) (lf 136904835915945) (lf 7583703085) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ee2b081fd0b29 0xcf22dec2f1057d 0x142a2dfc34105d2 0x153c24b45c18a9e) (w 0x12d22e1c4d3092f 0x171628784b58a8a 0x171e2d883ef0b69 0x4a22e4c54f09a5)) (q (w 0xd2c19e45cb8202 0x124426c45cd8102 0x13542a2854289b3 0x150e1d382be89ab) (w 0x11da258c54f0961 0x1532249c4930a9a 0x153c26445cf8a9e 0x144624685108993))) (q (q (w 0x17c2b145d187c2 0x173e2e785408ba7 0x16f22eac25f04b1 0x176619f85d7862e) (w 0x15342a7c54f0a59 0xd2c1a782be8bb7 0x177624884a0869f 0xad22efc17103bd)) (q (w 0x155c23b45e183f6 0x11dc24885588bc7 0x14c424e44a18942 0xa742c145e5896e) (w 0x179e1e485ac8b07 0xd022f4c1010255 0xf342c545d98bb2 0x17b60db81e08bd7)))) (q (q (q (w 0x93a0a3c1470ac1 0xc8421a45ef84ce 0xbc41ca45f18872 0x153c28545f385d2) (w 0xb841a482be8a17 0x1794095454f85d2 0x132626484d28beb 0x175a2fbc3f70869)) (q (w 0x61c1f345f986e6 0x17f604781368bf7 0x164e2c9808f0b35 0x13aa2ffc27701cd) (w 0x142427644eb8a62 0x130225cc4b909db 0x123c266448b8916 0x18062a584ca899b))) (q (q (w 0x133428046038932 0x181616b8338899b 0x150a2a9c55308ed 0x123425b45438746) (w 0x135e26b81e30c0f 0x182600480850b4d 0x169c305c08f0b29 0x434003810a8c1b)) (q (w 0x4362a284f08217 0x1552278c48b0935 0x78c23b84b70a62 0x12ee24884ba896f) (w 0x972307c10d09d1 0x123c24f4611830e 0x127e1d48464891f 0x1674309c2670b69))))) (q (q (q (q (w 0x185e04281368c2b 0xada30cc08f03d9 0x1224255461b89ba 0x20c09d448982be) (w 0x1876047813a8957 0x13bc30fc54b09f5 0x1886275849c89df 0x1302311c47b0b69)) (q (w 0x151427444b5896a 0x18960c381f08983 0xcfc19e82e3008e 0x17242a64627810e) (w 0x16022a6c4770566 0xfbc1ef45c9853a 0x18ae07a857e8c53 0x18b61e382a10239))) (q (q (w 0xe8c317c3650725 0x10d417984068c63 0x8f41164633886e 0x155e28485568c6b) (w 0x10e231bc4a10259 0x14ba31cc2f105ee 0x7e415a448d891a 0x7e426b82b48a5f)) (q (w 0x151429a44d788ea 0x18f60a781348c77 0xbea31fc1a5042d 0x150422b42fb8356) (w 0x190e26982b08c83 0x191615884c90521 0x11fa323c3cb0b4d 0x425186498a8e)))) (q (q (q (w 0x152c299464b82be 0x193e0db81e48c9b 0x95e0b4821d04ad 0x11fe240847f0001) (w 0x1432240c2e905c5 0x120419e46518c02 0x71c0df44818682 0x12ce2a584b28ca7)) (q (w 0x99c2bb44cb8996 0x1324149457784ca 0x16660db85988cab 0xa5232bc34d057d) (w 0x5c40f24659844e 0x124624884ce8cb7 0xd5a267c08b0271 0x197621a843705e6))) (q (q (w 0x113232fc3ef08ad 0x12cc299466186fa 0x14ce298851e8967 0x198e0e481cf03d9) (w 0x1962332c19f03d9 0xa42328c3e10ca2 0x6dc2084659844e 0x146e2a5851a8ccf)) (q (w 0xd440ae4669897e 0x19b61a6833e8cd7 0x14d629a85450a39 0xa3a337c43d081a) (w 0xfe421946718922 0xcac04586088ce7 0x7e42b246758c8e 0x7640fd85658b2e)))))) (q (q (q (q (q (w 0x15962dd85648b2f 0x143a32fc4750cbd 0x17141f045458a8a 0x19de16b83408b8b) (w 0xafa33cc021072d 0x23c19e467b86f6 0x12ce25984428cfb 0x101a2fcc5f90729)) (q (w 0x19fe21984370352 0x972340c2d9072d 0xdd415f4683843a 0x11940d584048d0b) (w 0x142c1ef468788c2 0xd021efc4750852 0x6840c7450b811e 0x2dc344c25d04b2))) (q (q (w 0x192426e468b826a 0x192a26ec2b70002 0x4da10fc21f044a 0x150c1ca422580e2) (w 0x11840d584648c93 0xf4406781288d1b 0x1a4611582588d1f 0x11522a5c54b0931)) (q (w 0x154222ac4770b9e 0x11dc1dc85cf8c3e 0xbcc17483e88d27 0x1a3c301829287d3) (w 0xa34221460381e6 0xbbc01746958826 0xfdc21c401b8036 0x13ee2a584fa85df)))) (q (q (q (w 0xee428f853109fd 0xafa27fc3010826 0x147e31c8435083e 0x7c2298c2d7072d) (w 0xf419e454b8cca 0x54c09c4665808a 0x1a6627882508d2f 0x1a6e0c183fb07cd)) (q (w 0x155e23b855709e9 0xada2a8c55108ed 0x10ac23044e389c6 0x1a7e09e81348d3b) (w 0x156227ac50909e9 0x11dc14a86a18922 0x131e26d84c68d47 0x136e23b82510ab2))) (q (q (w 0x1a9619e801f0671 0xb8a353c4c704a5 0x4a2354c3390d4a 0x176c23b46ab81b6) (w 0x1ab61f783da8bb7 0xffc1f381a108cd 0x1ac60c183e68d5f 0x137c15b46b387fe)) (q (w 0xf9c01082de89bf 0xb6c1f546b587ca 0x1ade1fb846085b7 0xa5235cc01d067d) (w 0x68c20246bb8202 0x1afe08083bc8d7b 0x140215bc4e1056d 0x1a8423b44e18a12))))) (q (q (q (q (w 0x14261f683da8a03 0xa42350c0db04a1 0x130428745018a02 0x11dc2e783ba8983) (w 0x173e163832c8a1f 0x4aa360c3f70865 0x19d42f546c380c2 0x18b602a862c8ceb)) (q (w 0x22e5c3cd0b95 0x121c0004485890a 0x62418000890f 0x57a241c4a302bd) (w 0x129c0af44a3894a 0x57e254815e894b 0x11da253c55908ed 0x151c27244778aaa))) (q (q (w 0x12b62a384ac8953 0x14da251c5490945 0x14fc00044e58a7e 0x137e29f84de8003) (w 0x1212252c52b0949 0x141c15b44858a0e 0x121e2688486856f 0x189a268c3d10d55)) (q (w 0x4fc30145078006 0x14de18085ce8a57 0x10da29fc29d0561 0x143444547864a) (w 0x155624984d28a93 0x19fa2acc0f509a1 0x188409545cf8836 0x10418446038666)))) (q (q (q (w 0x1aae19f83390c4f 0x115a362c5550569 0xfb426ac2b509aa 0x1b1e21b843303e6) (w 0x1752364c0f50d1d 0x146c20645d5843a 0x178c24781288d97 0x1b3e27085128d9b)) (q (w 0xc0416383db0772 0xc171833e8da3 0x1aa418486d38082 0x1b5e00e80088dab) (w 0x13ca15bc2b70a2d 0xf541c5840d0a66 0x145e1b08301058e 0x152236cc0770271))) (q (q (w 0x1b6e1b485498176 0x31a36ec63b09f9 0x1b7e08f811b0162 0x10ca370c01f072d) (w 0xc0434946e387da 0xf141e382be8d27 0x1b962448528878b 0x10ca1fcc3f907c9)) (q (w 0x10d2373c2ed05d2 0xafa374c43705e6 0xc7405046eb8836 0x1bbe16083948ddb) (w 0x1bc618a830f0819 0x1bce1f582ed07cd 0x962371c6e307b5 0xb1c1c546f5816e))))))) (q (q (q (q (q (q (w 0x1be616983948def 0xf9c1f280210319 0x96c11c822c8df7 0x1bfe0c586fd84ba) (w 0x1c0616983a50729 0x1c0e12f839908c9 0xafa382c401057d 0xf92383c3a50742)) (q (w 0xbac35a470987fa 0xeac15f470b87ca 0xc7c2de470d875a 0x9d423145bd86f6) (w 0x18ec21e470f8896 0x112423047118aa6 0x1c5613c84668e27 0x1bda38bc02901dd))) (q (q (w 0x3c409a46f786c2 0x155e2ab86f68e33 0xf9238dc04f013d 0x1fc09c471d85ae) (w 0xce417586a88e3f 0x81c25184bc8e43 0x128e16c8394840f 0x12f615d84490d0d)) (q (w 0x63a343c377057d 0x111a391c40307ee 0x1c9621e84430466 0xe52393c2d70729) (w 0xfc19e4729859a 0x7fc10184888e57 0x1cbe06d812c8e5b 0x632398c2fd0679)))) (q (q (q (w 0xc6433d4733803a 0x1cd602d833c8cf7 0xfdc302831b0865 0xd2432b47378692) (w 0x1814313833e8caf 0x36c2e5462785ae 0x1cee16686aa8e73 0x104a342c3190d09)) (q (w 0xdcc1b4473d8372 0x1d0605c85308e7f 0x119a3a1c3170611 0x1c223a2c3ff04fe) (w 0x67c0c642cf859e 0x1d1e1b0838c8e13 0xa4a3a4c3610715 0xbac35544cd899a))) (q (q (w 0x1164239474b8572 0x1d3e22584648e9b 0xa4a3a8c4ed0a41 0xc9421947538922) (w 0xfdc1f24755857e 0x1d66242853a8eaf 0xeea02cc31d00b1 0x41c004475b81ee)) (q (w 0x1d7e13885a28ebb 0x120a3aec1090eb9 0xac23b0c1f503ee 0x57a134c29904d2) (w 0x1c223b1c1f503ee 0x7ba384c01d03ce 0xa5c239407980f2 0x1d9e10581ec8ecb))))) (q (q (q (q (w 0x1da62a5819103e1 0x194e0f7865303e1 0x7ba0e6c1cd037d 0x5fc1f3476b8422) (w 0x1dbe047833e8edb 0x13be1df84ef0715 0x13560fd83ef09a9 0x1dc608d80b1023d)) (q (w 0x10da3b9c1a30321 0xea42b84775839e 0x7c23bbc2650c2a 0x1ec19d477982d2) (w 0x1444371477b85b2 0x14742a283dc8dc7 0x1dfe113843e8efb 0x1e060b0820b0c65))) (q (q (w 0x191a3bec1690ef9 0xe523c1c5eb011e 0x5840df47858e7e 0x10c32987690322) (w 0x1d0c19f47878ed2 0x5723c4c50b0e87 0x16ca2e6c0e30b9a 0x17042a0865f0cd6)) (q (w 0x1c1c2da83d507c2 0xb040b483350b9a 0x179c32382d70b62 0xcd61cc80e304be) (w 0x5740b382090145 0xaf418e83b304ea 0x6c19a833d0612 0x5f412c839301c6)))) (q (q (q (w 0x1e1c08380b70172 0xb6416b82cd0012 0x4ec2f386470f12 0x6e3c185eb0272) (w 0x118a166c27b02b9 0x171c16682590c6a 0x7cc2d9840507be 0x31413980ec859b)) (q (w 0x5740b383a3018b 0xb4166854f0416 0xb5c04e81910b62 0x142c0f6854b0582) (w 0x11402183430be6 0xc00381090cca 0x179c32381690036 0x1e0c2f581390276))) (q (q (w 0x7c402186528037 0x17ac09d801b059b 0x17e419f401b8f06 0xb64340850b063b) (w 0xf7e17582e0866b 0x96a285c3970726 0x23c19a454f830e 0xb5c0238768866b)) (q (w 0x11822e0c33f067a 0x1d0433a45cd8862 0x191c2f58139026a 0x68c0c645f98bce) (w 0x4e20c6c3e507d6 0x167231ac5eb0cea 0x78c0b4817104ba 0xa7415984d30962)))))) (q (q (q (q (q (w 0x15842bf81f90296 0x16c03f8107016e 0x16c431a8139026a 0x191c2f584750bf2) (w 0x1672258c01b0b2a 0xdcc1ca45f98eee 0x158231ac2d90d02 0x7e42d9865f86a2)) (q (w 0xb5c1f5466b83f6 0x6dc1ea86508eef 0x8b412c465182e2 0x1bf40c781630342) (w 0x1e0c328859c8f07 0x1e2e00d859501e2 0x1e360b9816d0c95 0x16c41a082c10f15))) (q (q (w 0x1e2e00480450cee 0x6c2ca86510b61 0x6c34480f10b3a 0x2dc05c83970582) (w 0xda2328c78b0e82 0x1a063408635000a 0x89c22046518ca2 0x110632684408f17)) (q (w 0x93a3c7c4bb03bd 0x6c2ca4791844e 0x19dc18e85308f27 0xe442ec431d85ae) (w 0x194409d467786e6 0x18c0f146518bd6 0x194632886468f2b 0xe5c1c9801f07bd)))) (q (q (q (w 0x1e0c00e86fc87bf 0x1e661cc86ee8f2f 0xe6423a827109a9 0xd9431883930ae2) (w 0x19d43c984b1027a 0x2ec1c944758ca2 0x19d633a865089ab 0x17160b885c50cb5)) (q (w 0x1cee15c85f30e75 0x16cc0d281ab0871 0xafc2da8475050a 0x8ac19b873b0e0e) (w 0x1a2405d839301c6 0x19d400d86470116 0xb042e2859d04b6 0x194402d87930b62))) (q (q (w 0x59a23ac4b10bd6 0xecc0ae82790c5a 0xe4c0718475057a 0x96c11580b30176) (w 0xb042e2859d0d12 0x1fc098805b0036 0x16c43c986750116 0x17ac32886470e76)) (q (w 0x89c25940b38962 0x2ec344859d0cb6 0x6c059839706b2 0x1944323808b00b6) (w 0x6dc2d886750bd6 0x1ddc2d883d50f26 0x9240c640b38c8e 0x191c04582d70036))))) (q (q (q (q (w 0x135a098c6510bd6 0x4c42ce825904be 0x16c09e85310176 0x214059800902d2) (w 0x15843c984b10116 0x17ac328864700fe 0x5a41ea83e08263 0x2ec1cb82c10b62)) (q (w 0x6c09881930d12 0x22c04280b30012 0x63632886470bd6 0x78c0fe84390b65) (w 0xcdc0c685150976 0x68c0cf80bb072e 0x4c40c9818f0d12 0x16c00d87930ac2))) (q (q (w 0x2cc004816900fe 0x1944323808b010a 0x95c147401b8bd6 0x2ce25d849103be) (w 0x16c200dc01b0bcd 0xb44336413182e2 0x64e1fb83e6831b 0xc220fec1690d05)) (q (w 0xbb417142578632 0xece17582e285db 0x156a23ac4010865 0x157a258c06300da) (w 0x12c6258858900be 0x1672259c3470851 0x36c1c641318262 0x14c633884a689af)))) (q (q (q (w 0x1b5a2afc0890271 0x17160f681eb007a 0xb7a2f3c18504b9 0x6840f542df8de6) (w 0xb7c1f545eb834a 0x191e05b825c85bf 0x242328c41d0f01 0x8b21efc3df030e)) (q (w 0x1437f465b8176 0x19c60c286fc8cdb 0x4d233ac3010659 0x1dc0044683820e) (w 0x24409d407780e2 0x1bfe1ea859e8daf 0x83c3c9c20b02cd 0x119417b86bc8f37))) (q (q (w 0x112423246bd88c6 0x1e7e15e83568f3b 0x1e860f7803f037d 0x6940d081610bd6) (w 0x7ec1f784268bd7 0x1e8e01580e8884f 0xcb61c5860f0659 0xe2e20181a50871)) (q (w 0x118a3d2c46f0865 0x1e9e2258473047e 0xafa3d4c3010779 0x13041ed47ab86aa) (w 0xe5400282e08f5b 0xbdc20447af86d2 0x103a3d8c45f0356 0xffc1f347b3836e)))))))) (q (q (q (q (q (q (q (w 0x1412c87728f6b 0x1ee602281108f6f 0x1aa417183190d55 0xf1415084728f77) (w 0xf542e884768f7b 0x16d41ce85708ba3 0x191e3238134873b 0x7b232dc23d0cb5)) (q (w 0x1efe17984050862 0x7aa3e0c39d0b59 0x21c2e0403f807e 0xfe01f81ee8b83) (w 0x1efe17687bf067d 0x16fe15c83090b7d 0x1620a3c1470b15 0xf3435f40598076))) (q (q (w 0x1f0e1a684748d7f 0x1d1a26bc3d109ad 0xf2c29b47478792 0x1b0e1e986c28a6f) (w 0x1bda2f4c3cd0bd1 0x4fc36446f78796 0x1b26178874a827f 0x109a1e8c3d10e5d)) (q (w 0xf2c2ab442788f2 0x170600185c08aaf 0x13ba27fc3cb09fd 0xf3c19644ef8792) (w 0xf7e00e83de865b 0x1b1a368c3cf0da1 0xf243a446c788f6 0x1ca61d287288793)))) (q (q (q (w 0x1e22349c3cb0d25 0xf3c28b472f811e 0x152e2a587be8a2f 0x6000849500dd) (w 0x1dca037c3d507b9 0x7321f1c02107c6 0xfc0e64495808e 0x5a40f741cd83d6)) (q (w 0x2dc116474980b6 0x1e261ac850a8e97 0x1efe1168005031d 0xe523e2c4710869) (w 0x5f431947c785c2 0x1e840f547c9830e 0x96411e874a8f43 0x16fc171474b8276))) (q (q (w 0x12022dfc72f05c7 0x10c2e2472f808e 0xf9c37984088087 0x171637a81348813) (w 0x220c6c08b0319 0x118a3e5c25b030a 0xd1c2d34245848a 0x1bd430e43478ac2)) (q (w 0x1d1c2d647cd8f96 0x1f4618084128f9f 0xe4a3e9c15d0271 0xbe401747d586ee) (w 0x1f5e04080a285f3 0x7b202bc05703ad 0x7412d41d78422 0xbcc17884668fb3))))) (q (q (q (q (w 0x1f6e113825085e7 0xf543d98535087d 0xfdc37d4535844e 0x1f7e18085a68fbb) (w 0x5c43d98669049d 0xada334c22707aa 0x66c1fa831106de 0x104c221843f05ce)) (q (w 0x19a40ef83dd07c2 0x144430383d5036e 0x12fc32684c30a66 0xade0b88227049e) (w 0x15e202bc1c100ad 0x15820e0c0f70202 0x17942f441438286 0x1e42261c1e1097f))) (q (q (w 0x6dc0b881df096a 0xcba25ac59d0b62 0x130a25cc1e10972 0x1e3c25344c380be) (w 0x19a61a884388bcb 0xaca1e9c3d30c05 0x112c311460383f6 0x1f8603685a68f1f)) (q (w 0xb23c5c3610f15 0x2c407482f50132 0x86204cc139026a 0x2c605280a1034e) (w 0x75a0d3c2670d89 0xb1c198421980fa 0xef626683bc8d8b 0x124a261c1b70985)))) (q (q (q (w 0x1f9626987e38036 0x5ea3f3c18b04b5 0x5ee0ef81e1001e 0x5ea009c01302f1) (w 0x1cc20bdc483095a 0x1f409b473180b6 0x1fae299840e8fd3 0x93a112c1090449)) (q (w 0x3f423f47ed898e 0x1fc61fb84628fdf 0x129a0bfc17f0f69 0x3c430e47538ea6) (w 0x12ce10284b28f6b 0x1dca3f9c0d708fd 0x5a40f547f5803a 0xdbe1b784468fef))) (q (q (w 0x15423fcc4ad0905 0x6c25347fb8036 0x1ff63f282b0894f 0x14023ffc7e50569) (w 0xb9c1fa48018036 0xafa1fac3dd07c2 0xc9621b8639064a 0x120c3f7c0f90fdd)) (q (w 0x1fce06987f29007 0x195a298c1b70a61 0xdbc22148058892 0xfa4339436f887e) (w 0x1a4032848487d3 0xc961bd832480d3 0x10dc21c841f0e09 0x10fe1a987aa883f)))))) (q (q (q (q (q (w 0x6dc1474673883e 0x1eae1ea84428e0b 0x11923b2c3c10ec9 0x1c3c225840505ee) (w 0x6ae0d586b0900f 0x1062358c6e50831 0xe0c22646e58622 0xbf419d4809823e)) (q (w 0x203629e836e9017 0x16c09c480f8452 0x119a408c4bb0bda 0xeb613d83fd075a) (w 0xf542a8851b0825 0x199e18086668aa3 0x96a409c17d04b5 0x132c149481582d2))) (q (q (w 0x1652265c1b70bda 0x80415a481783de 0x36c34c84d08403 0x206613084828d33) (w 0x206e0ea81cf0bed 0xd4420182150871 0x15dc3af856c903b 0x207e0fd854c8ebf)) (q (w 0x2086225827d08c9 0x12da2edc5db0851 0x67c37d44b782e2 0x159c133855c9047) (w 0x209615982b103f2 0x1492413c31f06ad 0x404366482988fe 0x20b60c1825a9057)))) (q (q (q (w 0xad40b4825f04b5 0xfdc233482f83c6 0x20ce02881189063 0x1ee619487710f71) (w 0x130a41ac0c101cd 0xc170483783f2 0x9de13b87169073 0x69a41dc0c101d5)) (q (w 0x28241ec47b03f6 0x11f440f483f8096 0x1ee63dc811a903f 0x16aa280c2270a01) (w 0x110a420c59b04ce 0x1212421c22706c2 0x1aea422c103020a 0x106c36046bb836e))) (q (q (w 0x3fc18283be908f 0x21260e3816681ff 0x1d3a425c17100dd 0xc6c21b474f84ea) (w 0x1e0a302c6270c0a 0x189e2a486fd0042 0xfbc249c4930c81 0x128625085e88c83)) (q (w 0x1f5633087d50899 0x176a426c021031d 0x1efc12d45db87de 0x17d40f047bf84b2) (w 0x185e08486168beb 0x4e23f3c7e70011 0x1d04004407780ee 0xba427c03d0122))))) (q (q (q (q (w 0xbd604f80a505ea 0x213e09a884f0271 0xbe2428c0850275 0xf3c36241ad835a) (w 0xf3e1e5867485f3 0x3fa259c47d0965 0x54411240ff879a 0xf3623e85e0844b)) (q (w 0x1ea204cc0050131 0x2ec3db43cb8796 0x69e23d81a68bc3 0x1e7a339c2130ce5) (w 0x7c3c246758576 0x202423946c58dc2 0x17143ec80088f3f 0x1ea609a8139007a))) (q (q (w 0x223dbc5c50fcd 0x3dc2c047d9844a 0x10260c384088fcf 0xf82404c21d0d75) (w 0xd64160844303fa 0x17a20fec393072a 0xbd2429c58b00da 0x12c0ab41cb8396)) (q (w 0x77a051c0a70146 0x54409a415783f6 0x1a5e03e869685eb 0x215612e80bb0df9) (w 0x1e0a42bc07d02b9 0x5a437e4859800e 0x217601580a090b7 0x1f1a297c5550a5d)))) (q (q (q (w 0xdce1b482bb06e6 0x1eaa2aac0470e55 0xdcc285472b86c2 0x806137820086e7) (w 0x19fa2e7c5cf057d 0x1aac19c82b90636 0xaf41a485ce8f57 0x8f411d84728f8f)) (q (w 0x9cc12c422d845a 0x2ec12c422b8456 0x8f632b83388177 0xce6022803d0901) (w 0xa4242fc3d50fa1 0x23432948618baa 0x14362408d830a 0x31e063811c8d8b))) (q (q (w 0x213a0d5c1ab1059 0xc184482d80ee 0x218e1fb870a909f 0x4ea432c3090681) (w 0x73421b48678116 0x21ae00f839490d3 0xeee00d81010775 0x4ec1ca886b05c1)) (q (w 0x15c40a1858a85c3 0x15a60a285688287 0x5362b8814d0ac1 0x151a436c4fb0795) (w 0x100c38a4547863e 0x21be13d82588e2b 0x1da2b4c1410ad1 0xb5432440778d06))))))) (q (q (q (q (q (q (w 0x43c41c839490e3 0xa741de42e185c2 0x15fc3ef81b701ee 0xa7432143bd8036) (w 0x15fc0a0858a8c87 0x21ce05f80e89073 0x15a42b581490af1 0x1e60c480788ad3)) (q (w 0x62600d886d0255 0x15ae1ba837b0725 0x4ea287c01b0a1d 0x1eba2bcc13510ae) (w 0x19122b5c3930ad6 0x153c12e825f043a 0x6c0944645830e 0x4b600d812c8253))) (q (q (w 0x4ba095c01b0255 0x6c1dc412f8036 0xe3e00d838e8773 0xefa1c6c01b0719) (w 0x6c19743bf8036 0xcc600d8330865f 0x18da199c01b0665 0x6c26d46378036)) (q (w 0x115600d845489b7 0x178a2a9c01b0aa5 0x6c23b45e38036 0x1a8e00d86a288ef) (w 0x1d6a366c01b0d99 0x6c2e8475b8036 0x1c4600d87108ba3 0x69a25cc01b0971)))) (q (q (q (w 0x6c29841a78036 0x153600d854c8a63 0x17922a8c01b0aa1 0x6c25b45e58036) (w 0x1d4e00d8752896f 0x207a41ec01b1079 0x6c280481f8036 0x17d600d85f48a03)) (q (w 0x1282320c01b0c81 0x6c24944a18036 0x14be00d852e8927 0x20aa2edc01b0bb5) (w 0x13842f1401b8036 0xb1c3d683329057 0x1aa400182568f5b 0x740c842578f76))) (q (q (w 0x7ac3fa81ec8f77 0x215e22486b68feb 0x12e618081b70971 0x1b6a436c41b0bed) (w 0xe4c34283750cfa 0x1a162a785948cfb 0x119c23284010d0d 0x1b6e2de874c8d0f)) (q (w 0x77a3a6c1a51025 0x10743ba41df832e 0x21de200843890eb 0x21e636081d305dd) (w 0x152600285490a15 0x20ba0bdc1df02f5 0xaba417c4d90976 0x12140af82610532))))) (q (q (q (q (w 0x5ac0b781b1036a 0x136425d81e303c2 0x26e04d811e8363 0x21ee09785dd094d) (w 0x10a41fc075107d 0x6dc3514043800e 0xafc1be846290fb 0xffc1f382cf0342)) (q (w 0x1d0e3a1834090ff 0x1b7622186dd077d 0xbe617c860f0ded 0x143a307c18707d5) (w 0x89c34c450f86c2 0x220627a83c88d33 0xefa441c361077d 0x20a420c44fb89f6))) (q (q (w 0x193434a83be9053 0xf54273861f0a36 0x2d406448858602 0x3260ae839301da) (w 0x59c31680b50725 0xda41c940b5820e 0x3b205ac0c9016a 0xca41838009017e)) (q (w 0x2d40ac815b00aa 0x1e3c0b384a308da 0x1584261858a816b 0x16540f980c9828e) (w 0xc1c02441598416 0x99425a44c38cca 0x130a316c5c50b3a 0x15c431680090c12)))) (q (q (q (w 0x2d40e880ef02b2 0x59c10581c70b2a 0x1e3c25182bf005a 0x195c2008403085a) (w 0xcac233883108ca 0x1e3c0b340b583e6 0x10040acc41d08c2 0xa742bf44c38f86)) (q (w 0x125c26982ad855a 0x23c41c858b0bd2 0x11cc32983c700b6 0x9d411f81910b82) (w 0x7cc251863f02ce 0x10cc22d873704be 0x69426182bf0836 0x125e31180b50cae))) (q (q (w 0x1654064867d0969 0x125c43a820b08e6 0x116c39b825f03e6 0x130c15f841b0866) (w 0x188c05a8657034a 0x10dc20086ea816b 0x188c32b80b50872 0x125e23e85b2816b)) (q (w 0x19ac25a40b5816a 0xcdc0f685950c4e 0x73c0e48393072a 0x1a3411f816710ea) (w 0x215c224846504be 0x12d605a84970c46 0xade2d882b70b39 0x64401f86278b2a)))))) (q (q (q (q (q (w 0x59c25182750012 0xdd4239841d085a 0x1184227842306ca 0x1124232825f0d1a) (w 0x18b624b862310ae 0x2d605a84b50726 0xe5c1b485e104b5 0x59a25ac6570866)) (q (w 0x125c23988750d22 0xc6439a85e88bc3 0x178411682588cfb 0xf6c28a85dd0cfa) (w 0x16c41ea84b50582 0x11641f687070e6e 0x195c219840308be 0x1f6a25ac3a1092e))) (q (q (w 0x167406685cb09e2 0x15c42c584b50bf2 0x12d605a81470752 0x8b228ac875042d) (w 0x9640ae83c70bc2 0x116422f84030f52 0xe8438386570866 0x4ea116c4970752)) (q (w 0xcd619a808f0f0e 0x10dc0f982a70995 0x4d407884970836 0xadc18c833d00b6) (w 0x1ef443a815d08e6 0x8b419a8595042e 0x10cc25a84590806 0x195c20d8737086e)))) (q (q (q (w 0xea41d0844f0e0e 0x2d424b8423074a 0x1c4c32b40b58c46 0x15540df422d8862) (w 0x8b424b41c7838e 0x1d6a116c623038e 0xd8414e80f7099a 0xf040d782a78afe)) (q (w 0xc043872e8633 0xc620dec1bd037e 0x2d42d6834d078a 0x7242394319892e) (w 0xc640de8335883a 0x125c32b844910ae 0x1aa218cc623016a 0x155420d84010612))) (q (q (w 0x125c17784370872 0x188c05a822d0632 0xc6613e8166845b 0xf7225ac6990b39) (w 0x6dc2a285950fee 0xf5409f852b0936 0x9ec09fc57f0ae2 0x51c0e0858b096a)) (q (w 0x7ac2ca449b84be 0xa4c26482ac896b 0x18642ca81b70cd6 0x15842bf814b01ee) (w 0x8fc0b387bd0936 0xfb4201846504be 0x2d42d6822d086a 0x11242e688570b62))))) (q (q (q (q (w 0x188c1a68349057e 0xafc224869d052e 0xab6311834d0692 0xf041e281b7054d) (w 0xafc224869d08e6 0x22153c34d0692 0x954043810b017a 0x7b430c87f5003a)) (q (w 0xa9c2ca408783d6 0xf141ba8381010e 0x119434e846108e6 0x16b411685cd055a) (w 0xafc42b8449016a 0x21e311834d0692 0x10e420d84010da9 0x59a05ec43705de))) (q (q (w 0x11ca085c875047e 0xfdc216845b04ae 0x1182116c0bd0802 0x56421942558f1e) (w 0xe2c05a810b045a 0x103a0acc623010e 0x95e0db85b107aa 0x14d2153c42d08cd)) (q (w 0x167413182610d62 0x82c2ca87bf056e 0x111422581670386 0xc2418685b108ca) (w 0x10cc35484030da6 0x56415387c30d82 0x2d42118087017a 0x1562043c623089e)))) (q (q (q (w 0x125a07ac0f509f6 0x17ac3134087810e 0x9f4234415984be 0xe2c08541c38f1e) (w 0x1b2404342a78c46 0x18fc0f383e6855b 0x106c15f837d0fe2 0x2f41fb86c110f2)) (q (w 0xab431186a9067a 0x16720f3c0b5010e 0xe0612f82750f22 0x59c20e881b08e5) (w 0x5a427b84c70702 0xb0443f83e70792 0xe641fb87f10eae 0xd242de80b50b5a))) (q (q (w 0xe06043865706fa 0xe2e15b82650b39 0x162c30c85950f7e 0xfb422f8571027e) (w 0x1ef414b81cf086a 0x58420e833508e6 0x113c21182ad02ca 0x21c1be80b50b5a)) (q (w 0x543ac44698b62 0x165412c838a8937 0x15c409f858b0c32 0xa5c11d829f037a) (w 0x10ac218816708e6 0x108c23183ed0806 0x4fe2d885ad089e 0x8fc0b381a50f89))))))))) (q (q (q (q (q (q (q (q (w 0x7413a81908717 0x17ac0e681ed02ce 0x9e413a81668997 0x6f42658595056e) (w 0x117c1c58473085e 0x108c234813f04be 0xd2438685bd089e 0x79c1c0865706fa)) (q (w 0x125c31180b5010e 0x100c28a8472837b 0x106c05e843308b2 0x79e04380b50692) (w 0x1dbc16087b509dd 0x32c24d442f8732 0x18ec3a383c90e4a 0xe2a065c361021a))) (q (q (w 0x1054239813f08be 0xf54065851d081a 0xc242b8803108d2 0xd241b5837d0756) (w 0x11ec17e83990bae 0x2d42d684970c46 0x21c0de867b0b62 0x179c0044031855a)) (q (w 0x162c07a859d0d22 0x8ec217857f028e 0x59c1b08473053e 0x82c107845908be) (w 0xc2418d81e70866 0x19ec01886d3017a 0x2d431184970b5a 0x6f417e82ad010e)))) (q (q (q (w 0x4dc0e084ee8063 0xa9c08e815d06c2 0xdf41bf82c10fe2 0x1c343558041008a) (w 0x106c02c8309057e 0xe0436088790cf6 0x2d431184970b5a 0xbf415680870732)) (q (w 0x125a018c031037a 0xada022c03106a2 0x1b04232827504be 0x16543118167089e) (w 0x10cc0d482130422 0xc4237846d086e 0x16624b8423008a 0x1e3c23282a708e5))) (q (q (w 0x207421b821302ce 0xc402280590c46 0x18b41c24087892e 0x1184232822d0482) (w 0x11c42358167057e 0x130c043841d0836 0xc402c8623103a 0x95a02cc497008a)) (q (w 0x165438786fb0a66 0xf24108842d09e6 0x1c1c16085ad017a 0x107420d81670d56) (w 0x1641cc8045082a 0x125c0188623103a 0xecc4278720810f 0x176205ac6ab0e0e))))) (q (q (q (q (w 0x17b41ed805b0582 0x148c28e84bb0a8a 0xca404a833c8197 0xaf4065841305fa) (w 0x16541ea81b7016a 0x7cc10883ed0b62 0x21c21b84330d82 0x125c02280310c46)) (q (w 0x15a42fa408780b2 0x162c0e081b70752 0x1654176805b00fe 0x1a9419e862307ee) (w 0x10cc0f98211047a 0xdec192867b078a 0x164364808708de 0xc60188045092e))) (q (q (w 0x1b8c27940458b4e 0xb1c28b86f7082a 0xd142b0405987aa 0xf2c1df836d09be) (w 0x59c117836f051a 0x149c108820b09ca 0x6cc0db84190b2a 0x146c32683cf0fa2)) (q (w 0x144c28684ed09c2 0x108c311844f07b6 0xf540228301092e 0xd8c11486dc810f) (w 0x6e40d98828812b 0xa4c3b283ca816b 0x148424884e10197 0x25405a87d10a46)))) (q (q (q (w 0xdc421e40f58602 0xd7428e84ff0c76 0x11fc05a861b0fa2 0xb2407a81050206) (w 0x125c21180870586 0x19ba07ac3d5008a 0x18ec1da872506e2 0x32a08ec40d0a3a)) (q (w 0x252065c1050372 0x4741dc40958206 0x14f4271835d077e 0xb0c0658095090e) (w 0x13841ee83db002e 0x147429084910a8a 0x100c07a840d0a46 0x10dc21983ed08b2))) (q (q (w 0x16b4383830d0836 0x125c1cc83d500b2 0x1141808623089e 0x1c1c38540598b62) (w 0x1641fb86c10836 0x16624b86230062 0x25602280630ac1 0x7cc1a184b90089)) (q (w 0xbe42d840cb80b2 0x11424b86230bee 0x146c33340f58686 0x114180832f09ce) (w 0x16b407a84150686 0x32c311843f0742 0x3d602c84970732 0x40e23984590be1)))))) (q (q (q (q (q (w 0x6dc19787510825 0x16c402283d50602 0x3d41ab83210bee 0x125c31180310196) (w 0x32e02c82f10686 0xb0416387570b61 0xd0c1cc8361065a 0xc0431183a10b5a)) (q (w 0x11424b8059087e 0x32e065809501eb 0x17dc0bf87a70f25 0x41624b862307ee) (w 0x82c10787a702cd 0x47624b86230862 0x5a419784c107b9 0x198c09fc1eb00b6))) (q (q (w 0x4fc0f641bd866a 0x1f443be803e827f 0x6f409f81af037e 0xfb422c83d50602) (w 0x16c408e8103086a 0x3d41ab8321020a 0x16f417880cb0b2a 0x125c02280590686)) (q (w 0xcba02cc0310c46 0x151427683dd0e92 0xf543e8851d0a42 0x6bc09f40cb8602) (w 0x32e18083d50196 0x16b207ac22704a5 0x1641b081038726 0x11b4230410586b2)))) (q (q (q (w 0x25209fc62300b2 0x118422484b9087e 0xd0c0f9811d0b2a 0x16409f8433086a) (w 0xd9a09fc623092e 0xd9417041c18f5e 0x59c29b82a10b5a 0x11cc085823f0686)) (q (w 0x70415e84490d0e 0x41402c8031110a 0xfdc2d884030802 0x42e3118497027e) (w 0x7020f3c4490381 0x10041fb810b06ea 0x125c02c8031027e 0xb24422410b8c46))) (q (q (w 0x138429d83db077e 0x147429084470a8a 0x8bc1ea840d0cde 0xafc0b385b106d6) (w 0xfb4200840307ee 0xc04311844f092e 0x19bc2228460827f 0x188c02c830107aa)) (q (w 0xafc1698366845f 0x8bc2d8885707ca 0x105420e841b027e 0x41424b80590216) (w 0x11ac35b410b8c46 0x7cc1a184b88477 0x59c1058595012a 0x112c1fb8467034a))))) (q (q (q (q (w 0x1b0421f85f70d6e 0x16431188570476 0x1b2c2864095892e 0x1b4418983db010e) (w 0x22142d68537058e 0x10cc21b83ed0726 0xf54180810500b2 0x125c08580950b62)) (q (w 0x221429b85ac810f 0xd0c2d880590726 0x42c04a8105010e 0x1640ac8466810f) (w 0x100c38a8623089e 0x2542118059010e 0x40a043c4970c46 0x14742a283db058e))) (q (q (w 0xf54117840d07da 0x16c404384150602 0x41402c810b012a 0xf6c36783be810f) (w 0xefc093838e812b 0x139c274861f021a 0x40e18082c70a6e 0x4041b083d50129)) (q (w 0x16c41f682c70602 0x188c24b82ef0872 0x40a04ac0870b16 0x10fc42b85b106c2) (w 0x158410880950686 0x162c03680610b2a 0x188c043849700b2 0x16c41f680ca812b)))) (q (q (q (w 0x10fc224885708c2 0x84431180590686 0xd6409f40cb892e 0xe4c20a841d0836) (w 0x125c02c8439086e 0x16542b082110196 0x162c2d6806d00c2 0x25604a8087092e)) (q (w 0x32e2c581450ae1 0x1672081c27f0e2d 0x16438a809507a2 0x188c24b80870b16) (w 0x13ac1808332820b 0x2541638105093a 0x188c35785ad0b62 0x1884199410580b2))) (q (q (w 0x16740668301025a 0x9fc1ca85710582 0x1c5404a810508ce 0x125c20180870b16) (w 0x32a082c62300b2 0x21c02c81470206 0x416082813d0c46 0x59c20e82130869)) (q (w 0x125c02c81c30217 0x32c0a381050c46 0x1124339412d810e 0x56620e87bd027f) (w 0x10040ac882102cd 0x51c41c80cb025a 0x188c043849700b2 0xf54365412d820a))))))) (q (q (q (q (q (q (w 0xc042f484150932 0x59c3c7829f08e6 0xfdc0ac85b10387 0x25431184970802) (w 0x21c2c5812d020a 0x8ee02c8254845f 0x188c24b822f0216 0x3242ca410b820a)) (q (w 0x10cc21a81f3023a 0x125c11d8167083a 0x42c0828623010e 0xe4c3d685ac8193) (w 0x1ef40f3830107aa 0x25402c8031083a 0xfdc2d8840107da 0x70c31184970192))) (q (q (w 0x125c06483f70b62 0x4b408280950c46 0x16b2018c0870b16 0xefc1b080c9872a) (w 0x187c02c83d30582 0xc4315812b0932 0x21c2c5812d012a 0x16423040318602)) (q (w 0x18ac0c440598c46 0x125c02c8401078a 0x162c09680950c46 0x11b401883c1010e) (w 0x1a7423940318062 0xc6018804480b3 0x1b0420d82cf057d 0x11642b85a70cae)))) (q (q (q (w 0x21e219846b08c1 0x21c201841d02cd 0x21c2018166812b 0x42e1ba8392820b) (w 0x4761ea82270b3d 0x1632096c3d507b5 0x16c20c4c12d0ba6 0x16c19f82c1025a)) (q (w 0x11dc2a286070bda 0xfb401885950aa6 0x10dc10581f3010e 0x128204ac095020a) (w 0xc402d80750286 0x50c0c484a0820b 0x21442c581050146 0x242a986650a8a))) (q (q (w 0xe142ca82c106ca 0x11bc43480bd0d56 0x10b412083ed0062 0x644200841b057e) (w 0x112c23282750806 0x21c04a8821035a 0x2f601887fe8147 0x23c32941058ad2)) (q (w 0x151409641438b82 0xcfc2a985b10582 0x4140a1821700fe 0x10dc23981f3078a) (w 0x8b425181910146 0x59420183ed0062 0x8fc13a825f1042 0x100404a844b08ca))))) (q (q (q (q (w 0x1ff2043c045010e 0xd440a380958062 0x1f8a051c297010e 0x1e7432b41058062) (w 0x28e04380a304be 0x4b6018853f0afd 0x112423287e504be 0xd440a380310cae)) (q (w 0xf1422480588287 0x50c02cc34d0cae 0x252051c0870146 0xc41584143852e) (w 0x26409e80948313 0x21409c4099852e 0x4f426780090323 0x8fc14080990286))) (q (q (w 0x64402b409984be 0x59c13e814c80af 0x164096813d00ae 0x1a34218825f0132) (w 0x134c34e846108ca 0xc40ec87e3100a 0x1d0a02bc34906a2 0x1dcc1f180598006)) (q (w 0x2014230843103de 0x15e02b8595011e 0x23c0b387bd0fa5 0x8400188648133) (w 0x1437e41438e46 0x120431780088323 0x50c0c888590612 0x1ef40ae414388c2)))) (q (q (q (w 0x22c3cb81670d16 0xd4432b80990286 0x1a7438a8349069a 0x15c232827b04ea) (w 0x11404380a3100a 0x21e1c985a480af 0x15f40a487e30c85 0x97c13d87bd0ade)) (q (w 0x107423084650802 0x26638a874f02ce 0x18ec1b081fd0b49 0xf542a987110a8a) (w 0x16a40188099088a 0x21a04cc04500ae 0x18ec221884306b2 0x16a411383d50aa6))) (q (q (w 0x11402b80990b36 0xba41f240458062 0x123423b40878d6a 0x50e0a2868e8133) (w 0xcba0a2c4f5071d 0x11043fd41ad8602 0x79e036812e8387 0x17fa0fec351086d)) (q (w 0xfec21c4027804e 0x8b605f8118842f 0x11da117c23f0489 0x1eec0f5423b8a66) (w 0x92c1fa41eb83da 0x91627685e2847b 0x129a125c709067d 0xc041df42558fda)))))) (q (q (q (q (q (w 0x1f6c228878a84af 0x140c26380db09ae 0xd8427e863b021a 0x340d9864a84ff) (w 0x1b340958293006a 0x1fec30085e3091e 0xa06018854c806b 0x4d2146c14b053a)) (q (w 0xbac33d42a78eba 0x14fa156c33d067e 0xc43fd42b18282 0x8ee11d8412856f) (w 0x18ca164c6a7094d 0x1952167c161083a 0x1a8a169c12d053a 0x200c09542e1844e))) (q (q (w 0x35c13082630536 0x18dc3ff854d0bba 0x120a174c031094e 0x49c3f982910532) (w 0x136c3f78818824f 0x124410f81270d9a 0x1ac093c031094e 0xa6c131821f80ce)) (q (w 0x134c15982b505d2 0x1bb2148c0310fc6 0x33400d42e9862e 0xbe60aa87a285db) (w 0xc9204dc09d0135 0x1cac2d243138b7a 0xf542d8431b8b52 0xc9601885e28643)))) (q (q (q (w 0x16ca196c37706d1 0x143c2d6432f868e 0xdf431c83b08667 0x4e21a2c7f11062) (w 0xc19c4363811e 0x10c04e86648673 0xd0418b833e8087 0x26604c8428862f)) (q (w 0x63e0c7884d0d71 0x15e195870700ad 0xbd21b2c181031d 0x11f430142f5820e) (w 0xdb615c887086cf 0x1a2a100c47b0401 0x23c2df4375800a 0xdfe23c85da86fb))) (q (q (w 0xaca081c1550205 0x11e432042b38062 0xe1613a88068703 0x161a1c5c2c1071d) (w 0x3dc2bf438f84ce 0x5f60be85948757 0xec62b085bb0f29 0x28a1dac1f90ac1)) (q (w 0xd840e143b98656 0xf8e42985a687a7 0x95a1fac1010b11 0xbb42b842578202) (w 0x4421fdc58b0b3a 0x1041854403807a 0x4f408d8838885f 0xe3e1c785908867))))) (q (q (q (q (w 0x15cc2b6817104a9 0x10f6247812a84ab 0x156a220c1b70fa1 0x21ca223c58f040a) (w 0x1f842c544518a86 0x11ae0a886d888d3 0x11be2cf80db0b19 0x11c61bd85bd0ea9)) (q (w 0x52e2bf814b0ac1 0x3a21e5c82b0795 0x1d4a23cc0ef0482 0x1cac2db447b836e) (w 0xa743a9447d8b5e 0x5442b340f781ee 0x65c1ee44878b0a 0x195c43b419d833a))) (q (q (w 0x5242bf43dd857e 0x8402c44978ae2 0x16604781f10ed2 0x1f7224cc1b70bbd) (w 0x126e0c985f7033e 0x32a24ec27b04b5 0xefa251c13d099e 0x12e617e83610202)) (q (w 0x51a16dc18b05b5 0x1632260c13d099e 0x15943ff44c38e56 0x7ec2e380988997) (w 0x23204cc5b30062 0xe0c15f408d8006 0x1c3407682f308ca 0x23413d818f062e)))) (q (q (q (w 0x840c0818b003a 0x50a00cc49d0032 0x11ac3b0858f0fde 0x7ec2ba858304d2) (w 0x1ff43ff848f09b2 0xc419284a70996 0x1a3a00ec5950016 0x1d2c35e40ed8fde)) (q (w 0x3b42c5808b0322 0x9b440f829b0906 0xc42b885b304d2 0x642d6801d0016) (w 0x2342ca8325091e 0x2e01884a709b2 0x16b4005825f0039 0x19c2005c08d0032))) (q (q (w 0x63c37e401d800a 0x23400282db04f2 0x22c1b2825a8117 0x1582045c08d05b6) (w 0xd44076c0310a5e 0x128c04685950116 0x10ac23141438032 0xa5c1e2880508e6)) (q (w 0x19ac146854d0afe 0x97c1a683510ac2 0x642ca84a30286 0x22e018808b011a) (w 0xb6c04586810015 0x2c00c84a28017 0xd3c174877a8017 0x9403d82d90c92)))))))) (q (q (q (q (q (q (q (w 0x20d200cc635027a 0xdec04d408b84e6 0x2841a780c301d2 0x26e38d804f039e) (w 0x8c06182d1075d 0x59c0c0802704ee 0x133c41c808b0136 0x130403d80250032)) (q (w 0x1eaa00cc00b027a 0x6425140238cae 0x1342aa80488033 0x9e03a8665060e) (w 0x92a024c1fb0ffd 0xb5c38e87770862 0x1f40a88138809b 0x61c0c882de80f7))) (q (q (w 0x72440d87f48117 0x50e1e585a68137 0x3ec36680af077d 0x1e8207dc5e309c2) (w 0xc920c5c1610346 0xc43a9418f891e 0x21e41fb80868323 0x8e611c86108347)) (q (w 0x92e1a080470e85 0x110a136c5970bd9 0x11fc26f822306be 0x106435885250a4e) (w 0x440e2819b084a 0x7942f282e7006e 0x144425384bb00de 0xc443fd864d08ee)))) (q (q (q (w 0xf3a0f2c3d50476 0xaac2144223848a 0x7ec24c424588a6 0x1e440ed828e84ef) (w 0x3443e7428d844e 0xd842d642d18ae2 0xb66160880a85af 0xf9a16dc65b0725)) (q (w 0x10f42f142e79046 0xbce22380bc85d3 0xba6018806d05d1 0xb8411381dd0591) (w 0xc415a42c98062 0xabe01882ae856b 0x10a218bc03108ad 0xc431b434d8062))) (q (q (w 0xd9601884da86bf 0x129a1bdc03108a9 0xc42a943838062 0xf2e0188476875f) (w 0x1b321e7c0310d25 0xc42ab44198062 0x9a60188268884b 0x1c42214c0310ba1)) (q (w 0xc4400442b8062 0x111e0188530887b 0x1792229c0310aa1 0xc425b44558062) (w 0x11de018850088af 0x14ba241c0310925 0xc400d44938062 0x127601886448037))))) (q (q (q (q (w 0x20ba251c0310a1d 0xc40d844a78062 0xac601882b08363 0xd2170c03105c1) (w 0xc417640358062 0x12de018853e85db 0x8ea260c0311049 0xc443d423b8062)) (q (w 0xcce01883328997 0x3da0e1c0310385 0xc412a40f78062 0x1336018887c84ab) (w 0xfea250c0310941 0xc423d43fb8062 0x50e018814288f7 0xf4a024c0310091))) (q (q (w 0xc407d43d38062 0x79601881e481f7 0x912111c0310445 0xea416d40318062) (w 0x91613d849f10de 0x116c2a381bd08e5 0xc841a1835707da 0x10dc37484350b62)) (q (w 0x1f7c105841d0bee 0xb6e2e384b2837b 0xf7c2d682c70851 0x96c05d85b102d2) (w 0x764306808f0a9e 0xd5e04480830012 0x97c09c813d0179 0x15fa1efc13b0dea)))) (q (q (q (w 0x41c0d7825f05a6 0x7b409e80f10dea 0xf7c0f981390276 0x8140de85b283db) (w 0x59c12f8561017a 0x9ec13c8275029a 0x1f4047860d06ae 0x52a047c1d903da)) (q (w 0x4e409a807f020e 0x42425541bd827a 0xb4e113836483db 0xd5e1e583d50fd5) (w 0xf9a1efc1c10725 0x1602216c1cd085a 0xde41c9449f8852 0x1c1411b81c286f3))) (q (q (w 0x8de1c184910442 0x4463b881110235 0x16521f7c3ef00dd 0x6a40c544db8f42) (w 0x9a4396880c8317 0x58c1c241a9856a 0x9a630383ca82c7 0xf2426fc4f50649)) (q (w 0x16b41cc83eb0582 0xbdc0c5840489c7 0x10ac08e83d28317 0x4761b0844504b6) (w 0x105c202c3050f19 0x88403787b308a6 0x16842cf81b70452 0xd8419088430886)))))) (q (q (q (q (q (w 0x18ec1e585330a8a 0x165412d85ad075e 0x47423183ed0316 0x133208ec5ad09c6) (w 0x130c12a80e30e32 0x97c11384d701a2 0x13d41c683af0c76 0x3462ca8399064a)) (q (w 0x114c20b82290809 0x8dc03787b30e56 0x16842cf86ff036e 0x14cc2a2836101a2) (w 0x16b41d7863b0796 0xf640f242558b2a 0x167c37f81b70f66 0x16541e5853301a2))) (q (q (w 0xc9427a83c904aa 0x3462d6839906c2 0x18ec0f2c3211085 0x16212ac5ad075e) (w 0x166c0ec85930496 0x1bc41b884dc87b3 0xf642c383bb01fe 0x1cac162842b0452)) (q (w 0x13842cf86ff084a 0xf2c29983af0c76 0xe341e480150582 0x95419284f506c2) (w 0x562d6839901a2 0x4f42b182050569 0x33c261864700fa 0x194c12e821d0ae6)))) (q (q (q (w 0x110c1ea86fd000e 0xd841c6825d043a 0x4f41ba80ca819f 0x11f406785950092) (w 0x9ec12e86fd043a 0x13d431d84d9002a 0xe6419283af0706 0x1ec41f3825f0b5a)) (q (w 0x125c0964015823a 0x1ef2067c38309b2 0x9dc2ce40d18842 0x4762f582790b2a) (w 0x89c08f813d0351 0x9043d3859d064e 0x4740b38385047e 0xafc06783c501a2))) (q (q (w 0x113c2d983210ae2 0x13641d7863b04be 0xe942d883830976 0x11743d883a10752) (w 0x1b643ec40d1802a 0x4f4341811d829a 0x16720d4c0cb092e 0xebc31d83210efe)) (q (w 0x906068825b088a 0xebc12ac5451095 0x62c2ca85b10b3a 0x96c120846307da) (w 0x1ec2ca40d181a2 0x12406783470b16 0x16742d3822305da 0x6a42d985f90ae2))))) (q (q (q (q (w 0x1ddc3d882c104b6 0xea406883e707d6 0x89c2664015802a 0x33e26f874680f7) (w 0x11d2068c0e10141 0x18c22b40e1883a 0x62e0f9820b0b2a 0x6a61aa82130875)) (q (w 0x1664133828d055d 0xa3c26384d90b2a 0xcca120c2270922 0x11cc08b83c101e2) (w 0x84c0e781d10296 0x45e09e841d0dd2 0x52c1a98213086d 0x59422682bf0f7a))) (q (q (w 0x89c0e1425d883a 0x16d41bd82d30712 0x9041c142778b5a 0x11cc19a82970432) (w 0x1f40e54241883a 0x1e0434b821900f2 0x9041e083bd0b2a 0x52c41c821303fa)) (q (w 0x4f420e81610f7a 0x16a203cc277088a 0xfa41b08023079e 0x4dc02d873308ae) (w 0x165423983c1022a 0x82c0e7814b028e 0x1b9c08b81f30426 0x111403c82bb0dd2)))) (q (q (q (w 0x16b420e816104ee 0x11ca011c13d0492 0xa8417b82f10f4a 0x594330841d0f7a) (w 0x150c1bc80ea80f3 0xd4c24b843f027a 0xa8420e814b0eea 0x9240b081650506)) (q (w 0x45e3738394822b 0x52c03c879f078a 0x4f40b2821303a2 0x1f5423941cb883a) (w 0xc4c085424182ca 0x72c374825d0482 0x8e0118115083a 0x8a085c1090269))) (q (q (w 0x89c22340238c26 0xa5c0a582190b2a 0xa8441c81c90542 0x7261e083bc822b) (w 0x16540e4813f08e5 0x7f424b88390d2e 0x8c08a814b0426 0x10040d4413f883a)) (q (w 0x16520acc41d02b2 0x133400481a98abe 0x1dc408d80f10212 0x1541ee865c8237) (w 0x11cc224811b03a2 0x5640a3813d083a 0xf4c2f985ac8237 0x72622284010876))))))) (q (q (q (q (q (q (w 0x16c40e186f905ad 0x118422281c90316 0xf143868401008a 0x534113811b078e) (w 0x45409f81590ac2 0x16c2011c023083a 0x1bec1c184bb0932 0x147c0f9820b0b2a)) (q (w 0x11240b0824908b2 0xf7a08ac41d08e6 0x89c1e9411b8be6 0x46e195811b0b5a) (w 0x5842fb820b0fb9 0xf7c3c585ac827f 0x46c1d784750c76 0x454022832b027e))) (q (q (w 0x92423984450892 0xf1208ac2a1083a 0x322070c11501c2 0x16c411185370582) (w 0x32602283cb09d6 0xd0c064846d0d6d 0xb42064c11501c2 0x1c342d683af021a)) (q (w 0xf1c06483990e0e 0x1e603c80c9822a 0x10741e286e707f1 0xe4c1e985ac81c3) (w 0x11142268377044e 0x10740b280e108e6 0x1e603c80c90542 0x69c070c4990b71)))) (q (q (q (w 0x16540f983830976 0x8c03c8651059e 0x136409640798192 0x185403c80230706) (w 0x217c3f340238492 0x3261e582e10a66 0x6bc06486db0089 0x1e40b081eb0136)) (q (w 0x10dc1248023027e 0x1f9a04dc41d086a 0x165403d83af04aa 0x1e421a83ed0136) (w 0x92420e8023027e 0x1f9c0b884548137 0x82c2ca807b036e 0x4fc03c809b03e6))) (q (q (w 0x8e124841d0046 0x14e428c823d06dd 0x98413184a50912 0x944009824e80f3) (w 0x26e16484ca8027 0x3261ad83710855 0x20e04180890011 0x59a086c78b0b39)) (q (w 0x82c41886b70486 0x99c0c44115841e 0x51c03a80088237 0x1d41a7833a827f) (w 0x5160a2832482b3 0xafa0b0c24b03e1 0x564183803b10ba 0xda201dc34f00ea))))) (q (q (q (q (w 0xe441d94075857a 0x19e4010878482b3 0x33c22287028043 0x10620b2c1c306ca) (w 0x3362b8858b019a 0x62609585c30569 0x1ac203bc15100ed 0x62e0e281fb03ee)) (q (w 0x1c00282f50dad 0x52425b41c3820e 0x72613c88128293 0x4a612884f10251) (w 0x1a220e5c449057d 0x9a42f641d183b2 0xd0c0f980a883d7 0x54c03f813283fb))) (q (q (w 0x83e09e868282a7 0x1332109c5d50879 0xa2c0f042198452 0x12ec09582b3047b) (w 0xc941c1848f09b2 0x86e3a6821a8483 0x90e1c087990c51 0x92e0fc806303c1)) (q (w 0x1be03785110795 0x93e0c380810ed5 0x1062128c3030e79 0x1e2126c43d049a) (w 0xf5414d85110c76 0xa041e583af017a 0xa941474255834e 0xe0c24584910fb6)))) (q (q (q (w 0x153a12ec227075e 0x16c0c442398472 0x96c424825f0c4a 0x9de0c3874d03e6) (w 0x9e632c84c90235 0x215a10ac215042d 0x65410342178742 0x69c2f782990536)) (q (w 0x8240a342078236 0xa2e01284788507 0xe5a146c1710485 0xc8c04f42af8e7e) (w 0x1b1409c409f814e 0x194c2ca40a7827a 0x59c16a82fa8567 0x13e028804f057e))) (q (q (w 0x4f4012886b0141 0x29c06580a7028e 0xb1605380ca8577 0x3bc07480c3009d) (w 0xb140a380250516 0x20e4053813d0576 0x1d4370404f814e 0x4f401280a1000a)) (q (w 0x51c41c854300a2 0x29c06580a7009e 0xa2e0538146809f 0x29c14580250195) (w 0x7c40d28848804b 0x1d415f428b83de 0x30c002836d0726 0x32c012813d01d2)))))) (q (q (q (q (q (w 0x165203ac0a71072 0x3040b3820d0132 0x20e4065813d01ce 0x6940b340e7828e) (w 0x27c0e780e7047e 0xd0c09e801f05ba 0x10fc2a183a9004a 0x51c06580750746)) (q (w 0x1415780a7009e 0x150c191811100ea 0x32c41c80750b7a 0x4f400180a7009e) (w 0x1654078807a800b 0xcc40fe81e2803f 0xc941c184ed0976 0x394160816700a6))) (q (q (w 0xdd41cb81690306 0x167411586470b8a 0x1a5c2ca813d003e 0xe4c2a185a700b6) (w 0x52c08780b900fe 0x4d409e8139092e 0x106c058401f827a 0x7c0388138804b)) (q (w 0x2200fc13d0296 0x4f40858005041e 0xa94169401f803e 0x8b41b4404f88ee) (w 0x1c615e831f0646 0xa8403ac29f02cd 0x169c1a18222813f 0x2e41b440a78582)))) (q (q (q (w 0x20e409e839700e2 0x29c06585430746 0x1c60538395003e 0x18a2053c7270979) (w 0x13e40b4839f05ca 0x8cc0d7872d03d2 0xaac21e81910906 0xc404081f30552)) (q (w 0x2642e38595069a 0x15042a280a70b6a 0x40408283af0a5a 0x1c9c2d8858b0b66) (w 0xd441a7854306d6 0x32c0a380df0696 0x1c41a1801f070e 0x1c61e288388063))) (q (q (w 0x75a04cc0810b29 0x29e040867f092a 0x2040f781c703e1 0x5a4018801f028e) (w 0xb0405385b30c52 0x1514040833d067e 0x16d40188147075e 0x1a22053c01f0b62)) (q (w 0xa342ce40b189aa 0x101c21c85b30162 0x3ac014809704be 0x4f409f80bf10e6) (w 0xebc2a28839000a 0x16542d885b5028e 0x97c0b88790812f 0x2fc05880eb0b3a))))) (q (q (q (w 0x2c62ca8005027a 0x167434488090b15 0x12c05281f30932 0x165404b80b10012) (w 0x180425d84c7014e 0x1409e82b70706 0x16c441c8031028e 0x11440044097803e)) (q (w 0x25c15c802b107e 0x51c002813d1072 0x1ac204bc01f0062 0x8c40b6829b0d5a) (w 0x10a423d83d506ae 0xadc30081b70d76 0xb0408083af0a8a 0xafc18683970b16))) (q (q (w 0x16d42ca83a70746 0x29e00f80970b62 0xa414180750221 0x20405080a5055a) (w 0x14409e8027014e 0x51c1d383a3057e 0x7c04b88390062 0x2e41e28118804f)) (q (w 0x56401d8009017e 0x20e415f8051004e 0x4f404b83a3074e 0x32c00f8147000a) (w 0x7c0654027803e 0x77 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(2,14429511713),(5,136903090692231),(9,767611684168065468537604784168),(10,136905305563302),(12,113811735502881),(13,2147737622),(14,12282355847),(15,14429708321),(16,118208708362375),(17,16174653495),(18,4807446121085657105564359288012940),(19,1117019165855178785),(24,14430117921),(26,18135805935764682775412754),(29,14429650977),(31,96768768655499),(33,7637740264971633303691),(34,136905372663886),(36,62126165450784),(38,8892371093253319475377),(39,30238784569366),(43,1121528812796502220),(44,8486434619096563007647),(52,1823983689688825871),(55,6980165670),(56,121509457936417),(59,10671595665),(60,7505377954691153512173338444095532),(61,3691372570),(65,96217938935951),(67,1044962121505972430),(69,1040449175492681903),(70,113811735830663),(71,1121496924274548883),(74,4026990624),(76,113809185431598),(77,247723820109217814),(79,12684951709),(81,9187564034978701623374),(89,130873009199294453656182826),(90,4132561606654650630150),(93,116010826260627),(94,3758489632),(98,7969952807180618113160),(99,4462655056206179551408873255616652),(100,53882311598165),(101,10604445729),(102,711652307699499034),(103,5906292758),(104,537328847096122236276697055372),(112,91283050001858951312179247),(118,79168595681312),(122,170427993604118),(123,344093),(125,40684077965331),(127,190221014786059),(129,9187451419146138624145),(130,413),(134,203421865902167),(138,9187564043225642967215),(139,1085497267065643209),(141,1441218405239021600),(142,5903674262249672949793),(147,136186703981291249288102363142),(148,16926990841650492131721238),(149,1288047087694594062),(150,175932329885728),(151,1288046537603203086),(152,126456051392551),(159,7637663695530825400353),(161,13825179674),(162,47834259308566),(163,10604380193),(164,175925618778137),(165,10470162465),(166,10201727009),(169,932332544376119441),(171,1360149213027319846),(175,222104838832168),(176,932353986262253710),(177,1121528264047124661),(178,9186870406958606073878),(189,6125540257300004097690147737665578),(190,100616656707630),(191,136904701239465),(196,2066251526631850197006),(197,490934144315301935),(198,1085481323139948679),(199,287),(201,136905372786854),(206,1612345298024603689),(209,9187564043225508987053),(211,66524144861216),(212,87971601637422),(213,15503646889),(214,183623811194894),(216,15975128092203410407438),(222,113810124988449),(224,8486475167988299972808),(225,927837191421534355),(228,136901480013993),(229,136905641001160),(230,130303940485286),(232,1035928531555631151),(235,1085463728873414798),(239,11142090152090762821673),(242,203425086890039),(243,10551893420373029634070),(245,3221610510),(246,96217939026059),(256,1441218403963764753),(259,6491138632567029833174071726309392),(265,100609340940314),(266,1085494517749325969),(267,1121528813870309589),(268,3154329619),(269,8855261411430918094992),(271,23878314277417410235719695),(274,87421711687819),(277,100617461899411),(279,136904768463029),(283,5503361071),(284,127005875413167),(285,6577274922),(286,11142108166489272180750),(288,216198622784774158),(289,108206793500458690474868774),(290,136903627563161),(293,1360130521329647633),(294,2213866024262623813658),(295,8892371088853662294161),(296,199018181943307),(298,504459786805706784),(299,190221015179295),(302,30239388606486),(308,303),(310,1360219038525284366),(315,571983613147718156167036526618),(316,544968543951912986),(319,1562815596989964319),(320,4026925088),(325,833264898855452814),(328,355814610353520671),(339,87971601817734),(344,175925618794525),(345,91268995694638),(346,175925618933792),(347,416),(358,96218408771726),(364,936862531476611143),(365,13577920657409239015441),(367,1040449175492542598),(368,3691331610),(369,69521130766659259036942470),(371,1044962119358226606),(372,355810211233259546),(375,1121528813870252208),(377,8855148803290304872478),(378,87421711704209),(380,7969898749689559416977),(395,1693419987324829752),(396,1121498023584923801),(397,13651626560120932646962),(398,127008023109774),(400,1884259),(402,428),(406,16443400338),(407,131955220938833),(412,1035945575932190859),(418,75264524642103368145567896),(423,116562259992721),(427,7248601130),(431,17594266599438),(433,113811198836895),(434,30790016974870),(435,1441214007192444960),(439,13726043988679308247090),(441,1035946125620822150),(442,8486326528306452881555),(446,69521130766646066038259846),(447,544997684231667760),(449,432),(453,1540340479806816278),(455,1116992773749678110),(462,136349643120727),(469,1277979),(470,1121523314298642585),(471,420),(472,91280319496422627664584742),(474,9664077871),(476,1121528812863611038),(479,190221015138330),(482,14832697501),(485,424),(486,1441214006924009504),(488,10551929453568162258958),(497,1288142753729208352),(503,1612355194636263462),(506,113260301500443),(509,100066162573344),(513,86871821664399),(516,9150666051476381884584),(524,17594266632214),(527,9187564032779745624237),(531,13577348635934797389871),(532,6912786470),(534,1085497817827762342),(535,13826089103),(537,8117414156033902870561),(542,4026941466),(543,132505379938449),(544,199018181943343),(547,4026941487),(552,64987289796530653948436616),(553,6912819242),(554,26391433527334),(564,113260301246479),(565,87421711687815),(567,8486322015906839584791),(568,1085495068377948360),(571,4026982426),(573,4026916890),(575,213856219643910),(576,8486466158039661658246),(577,66527433523256),(578,222652312666118),(579,9150310227519171952656),(580,224853617901608),(581,3449143),(582,3481969),(583,3514655),(584,3547451),(585,30789479956497),(587,10470228001),(588,1360143716006101039),(589,9187564045975428710574),(590,8523220016996915871770),(591,1035913680900112412),(592,2147737614),(593,6174728218),(595,15975704552955713945614),(596,3187015),(597,96217939001483),(598,3186983),(600,927828394320977935),(601,1657386792259280913),(602,96768433111086),(603,175925618802717),(604,190229135417375),(605,3547439),(606,1121528264047395029),(607,166578159345678),(608,96723215973965194959642656),(611,3547447),(614,3355828250),(615,113810192195719),(616,10551929453568162258970),(620,3547457),(621,96768567328814),(624,3514715),(630,3514703),(634,3514711),(643,64685206127272410331078795),(644,1612416766616289350),(645,1035946125889749126),(648,3481959),(653,3416427),(665,3481963),(673,119311441690777),(674,3449191),(676,8486470661088258408595),(677,576949579437753854169768378502),(679,127005942538415),(682,114363102224523),(693,8486497688185728516296),(699,136349642858551),(700,788217356434489496),(705,131951865233469),(738,828762947488833683),(739,136354877808745),(740,126454307012669),(743,9150670554528199868616),(750,3547423),(756,157232310509582),(758,166029477404686),(759,1396182408629731366),(762,14508844018487257410519054),(764,119311441510457),(765,127558852468911),(766,932341340871843994),(768,3416379),(770,8892371093253386789040),(771,3481903),(772,716152614698401870),(773,113810124955694),(775,127006882062511),(776,127005875388591),(778,16644489273),(779,932333094467510411),(781,213310893555784),(782,113811198828698),(783,3416411),(786,1040432130981970062),(792,118211795427475),(797,3449203),(798,87421711761561),(799,833263249520951440),(803,824250002012627091),(805,1918659564040838266886),(806,3416435),(807,166029410222094),(808,1117025214175502509),(811,132505379938511),(812,172627352543258),(815,132505178595344),(817,103915594293390),(819,199018853031983),(820,1085495067438088337),(821,114912857038895),(822,15503646855),(826,117112015798416),(827,977399330801049742),(831,9150670557827942711496),(833,87971601817747),(834,127005942538286),(840,101167352160403),(842,13652220971491749609499),(843,96217938993297),(845,132506654793897),(847,10671570977),(848,11437373169657520209951),(850,114363102478471),(852,8486466158589753508040),(854,13208413754460270772294),(855,136904701575337),(857,136904701305001),(859,1121530463808970968),(861,172626681389087),(863,190221686226975),(865,10551893412126692425745),(867,72846488431799447536992288),(868,14564319433),(876,87971601719431),(879,544757697290793403921059741836),(882,1639371844329496620),(887,14497275975),(888,199018182058061),(889,15503794342),(892,127008090284233),(894,12282282130),(895,126456051818550),(896,136904701567177),(899,136903762043084),(902,136903761952921),(903,136904768413877),(911,113810192195729),(915,127008090284239),(916,136903627759817),(917,203416564064306),(920,114363101437967),(924,1288077325875019807),(925,14430101705),(928,1040449725315375251),(929,113812742193290),(930,1121523315305160857),(935,136903694672053),(942,87421711769734),(943,136351656902713),(945,222104838873135),(947,1085463729074946190),(950,127558852403369),(955,127008023109798),(956,96218677100583),(961,1035928531287294086),(964,1035946125620723795),(965,203417436479543),(966,31131758528153741401669642),(968,170428060852262),(971,1035928531287294095),(973,132503232192687),(979,1121526065158389941),(987,8523224525001301680266),(988,4787193422950786419168146399404172),(990,1099008064873668765),(991,8486331036855224877224),(992,136353804386393),(993,1121528814205788361),(995,9150670554527864299720),(996,74962293209700666021634215),(997,828762948495360138),(998,7637780809464249835658),(1000,199018181943338),(1003,62871780364736984255660168),(1004,716158662213771398),(1005,170428060852246),(1006,9187564043223361241256),(1007,1687627),(1011,126454307012635),(1012,788217906391629969),(1016,1121530463808970936),(1020,162181455118376),(1026,1121531013564604623),(1031,15054209561986395963411),(1032,1950146610252349487),(1034,12349530151),(1035,96768164479022),(1037,1121528813870096557),(1038,1121528812259319953),(1039,62126433886240),(1043,995410430440046736),(1046,69823398966410836710670470),(1048,1121528813870317752),(1049,66498483964537087903039633),(1051,25840670990353),(1052,10604478497),(1053,7969822201690503487641),(1054,544997681010171936),(1056,1117005969499996217),(1057,203416228519991),(1058,27179311110),(1059,1121528813870252237),(1066,14161469606),(1067,1121528813870317781),(1069,12282118183),(1071,199018517487658),(1072,1414230892335276058),(1073,9187564043225710379214),(1075,113810125045895),(1076,1085481871218172070),(1078,1121528813870227632),(1079,136901480038553),(1084,1121528813870252205),(1088,235851150450758),(1089,190221350682650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1de203ac1170cfd 0x16cc19483ef085e 0x150c2e783c500a2 0x1ab204bc3a3074e) (w 0x25c03a85b30dde 0x6bc0db84150b2a 0xf54180885f081a 0x146c2da81471072)) (q (w 0x16c41d78545056e 0x9c018801f0b4e 0xa404f40278076 0x47c201803b8142) (w 0x1ca41e240758232 0x11441b940979072 0x25c2b582b90056 0xea40a38839000a))) (q (q (w 0xdca04bc13d0196 0xbe40e040a7800a 0x29c05f86310a16 0xea40a38839000a) (w 0x2e441940a78196 0x2fc3188393057e 0xb0428484608163 0x15141c98395065a)) (q (w 0x1ca405883d5075e 0x16c40a38839014e 0x4f404b80cb0752 0xbe2013c01f004e) (w 0x24c0124097874e 0x75423b859d0c22 0x9614b8005027a 0x1d04012830b0651)))) (q (q (q (w 0x46408f80f1016e 0x25c15f83c500a2 0x1c018801f027a 0x51c05f80270c62) (w 0x9600f8839003e 0x9c41c86f90789 0x4f403a4027803e 0x94004804b0062)) (q (w 0x7c0a38839000a 0x6940774075804e 0x4f404f80290152 0x94004804b0062) (w 0x7c41c8147000a 0xafc0e987b88127 0x294014802b02ce 0x24c21984030142))) (q (q (w 0x9c03a80c10186 0x20e40a380090096 0xc400f8005027a 0x100c0684027804a) (w 0x20e409e8433023e 0xe9c01883c5028e 0x1401280090096 0x7c01381471072)) (q (w 0xca420a86668053 0x12c15b851b00e2 0x169c2ca81471072 0xc409f804100e6) (w 0x241d183a7057e 0x9c0a38005004a 0x12c014803b003e 0x9441c81470012))))) (q (q (q (q (w 0xc400f8005027a 0x119a002c01f0196 0x90200fc25f0bf2 0x19dc1cb402583f6) (w 0x12a41654027872a 0x4421440298c36 0x6640ef402b801e 0xee10585948063)) (q (w 0x1652020c29b02f5 0x1214257404b8ece 0x9f441d407182f2 0x1d60d5840880e7) (w 0x1672049c0db01e9 0x16b4192848f0e72 0x15fc14e849c812f 0x286145854e813f))) (q (q (w 0x282009c7f90025 0x522050c1870472 0x16c05040a584e2 0x29e192848f0256) (w 0x89c10340a98202 0x40436185b50b3a 0x1364192848f0846 0x2a40ec8383098e)) (q (w 0x16b41b082568163 0x187c05880bf800a 0x1b425040b1856e 0x187c05f80b10b2a) (w 0x16c18e406d856e 0x1d8c13780bc8163 0x88414d806902be 0x124435d847b0452)))) (q (q (q (w 0x29c1c184a10b2a 0x1b409083f50b56 0xbf432f833c80d3 0x17c18e85ad1106) (w 0xadc250861f00b6 0x1a405485950202 0x6540dc812680bf 0xb843c880d70536)) (q (w 0x6c2508279034e 0xfd42d5859b1082 0x1a61c184c70242 0xd2408085430199) (w 0x1c9c026859d0c0a 0x17c0348121012e 0x2c4250404d80da 0xefc39885ec80bf))) (q (q (w 0x11ec27084bb0552 0xd4408083250706 0x1b42d3824f0b2a 0x16b41b08121028e) (w 0x13a034c04d000a 0x1a42ce80db0202 0x13602680050b5a 0x169c17480a70b29)) (q (w 0x80c093404f8202 0x35c25081a700ce 0x89c13c81290536 0x167430a85b50b66) (w 0x13c02681010b4e 0x1b60db817a80d3 0xd9c0fd826b0536 0x136425d8595079a)))))) (q (q (q (q (q (w 0x9241eb8383014e 0x1d42ca40a78202 0x16d405385b28153 0x17c04b40a7809a) (w 0x95a02fc0a700d2 0x169c1b0832509c2 0x1a602f80050b5a 0xb94008839b0051)) (q (w 0x79c0a280cf025e 0xefc18783830bba 0x128c1b0832509c2 0x4409285ec8023) (w 0x12ec03a859503f6 0x142d683d70706 0xd02008c5b30b6a 0xbf427a80810716))) (q (q (w 0x26c1df84c50b2a 0x185406d827f0fb6 0x4041b080110b3a 0x13409085b5028e) (w 0x1a402f80050b5a 0xa605085948023 0x4a026c0810141 0x17e14d82990406)) (q (w 0xd7c0ff8203043d 0x183c2ca40698522 0x96234802480eb 0xa3a02fc05f0235) (w 0x93415840818366 0x41426980f3053a 0x26e3ef8882812f 0x2d2050c01d0b29)))) (q (q (q (w 0x1f4407d840d00d6 0x169c0a186f10942 0x108c19081010fbe 0x1ae00882b70a36) (w 0x8ec20680fb0169 0xc5400d84a1001a 0x186a053c40d0d7e 0x8041f98177095a)) (q (w 0xdac21483db106e 0xd4432b82c10ac2 0xbf417f833d0682 0x342a2851b014e) (w 0xadc27084d900b6 0xe0c250801b075e 0xc842da85b1064a 0x29e03580110846))) (q (q (w 0x134c09382010001 0xac06981b30372 0x6c170807b020a 0x4042da85b10942) (w 0x1ac1958011014e 0x5a412f82428003 0x142c1b988550176 0x484012406b803a)) (q (w 0x11fc1ae861a804b 0x95c16186f101f6 0x169c0a187df04a2 0x1e32053c32509c2) (w 0x105c14c80b58452 0x109c40f86bb00ca 0x2fe0b085948177 0x16c0b480a70176))))) (q (q (q (q (w 0x12841f782c1002e 0x16d42d885b30d5a 0x41429683210202 0xe0c24883af0a8a) (w 0x4400082b70a36 0x99c41e805e8003 0x16dc2cf8227034e 0xebc245810509a6)) (q (w 0x103c372823a802f 0x14a429e836f050e 0x18ec14c829b0912 0x714207405f875e) (w 0x65403740a78366 0x25405e805f0336 0xdc242406f87aa 0x1064095823b001a))) (q (q (w 0xdbc1148289050e 0xa6c244815f0a7a 0x18ec192848f0532 0x88401a4037875e) (w 0xd620c843d015a 0x19c10181ff024d 0x2342ca40678522 0x2b61098094811b)) (q (w 0x11fc01580d9025d 0x32411483c30a0a 0xc3c190872b01fe 0x123c270863b1106) (w 0x50419283af0946 0x16b41b080110b62 0x60808001000a 0xae3838857057d)))) (q (q (q (w 0x165425884bf03c5 0x67c3d381670416 0x211c20d831f03e6 0x484380802b10da) (w 0x40c9816907ee 0x20c408a863e8057 0x21c0d1886305de 0x401580bb87ee)) (q (w 0x84438787dc8057 0x21e4177821502ce 0x85c04340c187ee 0x21e1fb80c1087e) (w 0xa2a015c0010056 0x332060c74f030e 0x1ef2061c59d0202 0x9dc12d81cd08b6))) (q (q (w 0x59c1fe8187013e 0x6dc2fa409f87fe 0x165423480c983f6 0x404090874f013e) (w 0x34033409f8b66 0x362ce80690942 0x42d385b3013e 0x61c00a40698056)) (q (w 0x40406485b2813f 0x48404f859508d2 0x30c03480010056 0x1a400081210752) (w 0x165401285b2813f 0x33c06d859d0a9e 0xe6422f809f0b5a 0x96015800100d2))))))) (q (q (q (q (q (q (w 0x165423481fb0311 0x48408085b30bf6 0x94233825f0056 0x342d940698002) (w 0x3601580690b4e 0x341d4804f0185 0x1652006c0010242 0x123c09085fb07c6)) (q (w 0x1114086402b864a 0x16b41d7863b08c2 0x36c067404f8056 0xac02783990b3a) (w 0x4012800d0b5a 0x98c10182b4801b 0x743c485ac804b 0xae13a8690803b))) (q (q (w 0x165404d801d04ad 0x169c19282e909c2 0x59a00ec00d0202 0x55408180730046) (w 0x19c2b083a90b66 0x35c030857f0b5a 0x6c250809701b6 0x742d3859d07f6)) (q (w 0x2ea00dc0010242 0xfc401b401d810e 0x29c03c404f87b6 0x18612a83d500de) (w 0x3e4129819700e1 0x8f2033c2270fb6 0x6d417040698246 0x8dc1db829480e3)))) (q (q (q (w 0x1ce1c184910442 0x57c3c688450431 0x104c20b830500e6 0xadc28d86ff06ae) (w 0x25e2cf817302da 0x1f041cc87270b61 0x27e0c285948137 0x242044c0890b29)) (q (w 0x61c2ca409183b2 0x1f603e8594814f 0x1652061c2090b29 0x141c2ca40c98376) (w 0x33e3318594819b 0x1e5a068c1d90f05 0x19442ca40d383b2 0x3663cd859481af))) (q (q (w 0x165201fc03f0b29 0x1f2c2ca40df8c3a 0x39e3e6859481cb 0x1652074c7c90b29) (w 0x1f5c2ca40eb83ae 0x3ce312859481df 0x165207ac37d0b29 0x17ec2ca40fb8a96)) (q (w 0x40e0ec87dc81ff 0xdd2085c1d90f7d 0x764416410d83b2 0x4462558594821f) (w 0x165208ac5790b29 0x5fc2ca411790d2 0x4863f485948233 0x1652091c1d90a91))))) (q (q (q (q (w 0x1a5c2ca41258bfa 0x4a63b68594824f 0xec2021c0430b29 0x76424d412b83b2) (w 0x16602c8594825f 0xb9a045c08b0b29 0x10b42ca413f83b2 0x23e04785948283)) (q (w 0x16520a1c1ed0b29 0xb342ca40838106 0x5260ec81c2828b 0x16520aac21b0b29) (w 0xd8c2ca41598472 0x5ce0e4859482c3 0x1652060c0c10b29 0x1342ca406b80d6))) (q (q (w 0x5de00285ac809b 0x11920b2c36102c9 0x1c20bcc3fd0396 0x35409a848501e2) (w 0x5ee341814a80e3 0x1ca438384bd057d 0x54e078815282ff 0x6162b082050179)) (q (w 0xa6c14c81950025 0x131c04a80bd0f22 0xa9a009c2270706 0x6260a781878352) (w 0x6460a58127092d 0xb8415481dd0361 0x1e4434f80f1087a 0xe0c1b284c701aa)))) (q (q (q (w 0x94a0cac22702ee 0x119a06ec0dd02de 0x10f20bcc70d02f2 0x1d1418c419781e2) (w 0x162a0ccc70d1062 0x40401a419b8002 0x9422783d5006e 0x11da01ac10509a6)) (q (w 0x954080806f0546 0x67e15b851b0b6e 0x113c0cf80350b61 0x162a01ac19b0b16) (w 0x7940bb419f8036 0xd61d7863b006a 0x6bc17080f101bd 0x16e202cc24900b2))) (q (q (w 0xa643254017802e 0x2540ba80af03fe 0x131c3c887db017a 0x41426980250706) (w 0x16cc2d38251015f 0x5c1ea84430c2a 0x146c1d7863b0492 0x16da00bc227056e)) (q (w 0xadc28d854500c2 0xe4a030c3af0c76 0x16b41ac80af0bf2 0xc84395844304a2) (w 0x113c03085b10b4e 0x18ec1248059002e 0xd415b851b075e 0x4f409c4017844e)))))) (q (q (q (q (q (w 0x1f419781ac80b3 0x13b418d805900b6 0x141d7863b064a 0x5c09e8161044e) (w 0xf542db4017806a 0x134c08d85b4806b 0xa8c3c84061820a 0x89c22381710932)) (q (w 0x57c0b78844815f 0x16dc012c02502ae 0x111c14c829b015e 0x134c11381b700f6) (w 0xe0c26384bb020a 0x1a7c237411b802e 0x1ec057825d01e2 0x92408d8177036e))) (q (q (w 0x5c1c184c70976 0x3f40078066802f 0x24c06d83d109a2 0xa740c4858480cf) (w 0x440308577071e 0xf5c00982670492 0x2be2fc87268127 0x924057800d0b15)) (q (w 0x3600b83d70026 0x342d680670b15 0xf5c1c184c70bba 0x102c441400d802e) (w 0x210c06f80f105c2 0x138412480af0b5a 0x4c1d7863b064a 0x49c2b040af87ae)))) (q (q (q (w 0x169c07ec4b30ae2 0x4c13281050a5a 0x92400f85b307da 0x7e05783d70026) (w 0xfb42d380fd0b65 0x16b43c5844508c6 0x14b400680af003e 0x97c1d7863b020a)) (q (w 0x24c1eb801304ca 0x442c5400d802e 0x36c2c54011802e 0x89c0bb801102ca) (w 0x5ec0414011801a 0x16400bc07d027a 0x360068011003f 0x12ec08284d30049))) (q (q (w 0xa6403d81b70706 0x16cc11384470536 0x5ac3254011801a 0x55c14c829b01aa) (w 0x1ec223803304ba 0x37425d85ed036e 0x5dc1c184c7044e 0x1a7c2c7402583f6)) (q (w 0x111c07882a900d2 0x12ec113802500f6 0x36008800d0706 0x46305814501bd) (w 0x960b481f309b5 0x1ba019c5ef034e 0xcc2dc83d500f2 0x8c21180610536))))) (q (q (q (q (w 0x146c2a28383098e 0x89c1d7863b056e 0x66c00f8093001a 0x16642282e08067) (w 0x1e440b781db02be 0x7d41c184c70532 0x25401981a703ee 0x1dc2b3406984ce)) (q (w 0x3dc2c2408383f2 0x6dc0cd80e10106 0x1a41c184bb0066 0x17b405888408107) (w 0x159c0fc84930496 0x24e1c184bb00ee 0x1f6c24380710ec5 0x16b406e8493017a))) (q (q (w 0x1c61138383098e 0x1c4131884502bd 0xa6404985ad01ba 0x184113807b0536) (w 0xcc0db819b0492 0x20c0348383098e 0xa7403040718226 0x18603480710b0a)) (q (w 0x65411382a5088d 0xce0cd803300c2 0x6840bc87070689 0x40c09f841b0d5e) (w 0x1861fb83e7025e 0xadc28d806f0025 0x1a604080788027 0xe0c24883d5006e)))) (q (q (q (w 0xebc31d82270a8a 0xea41dc407184c6 0x15cc03385ad0036 0x9941c184c70bba) (w 0xcc227858b0026 0x4c038800d0846 0x3422784230b16 0x9405e40138066)) (q (w 0xe0c26380230f22 0x17c034401b801a 0x15141c1849107aa 0x18ec11382b70a36) (w 0x1962012c263075e 0x15cc0c485c90fce 0x12442278423004a 0x99400680330706))) (q (q (w 0x1fc2009c0130036 0x5a4225879104be 0x8c08c83e702ce 0x131c009801b87ee) (w 0x4e019800d0706 0xa640ed80590ec5 0x1e4404a80bd02de 0x1660098383098e)) (q (w 0x17b422a800f1089 0x111c14d82a302be 0x98413181b7099a 0xe0c25d822700b2) (w 0x2204262400f8026 0x106c38385ad0036 0xe6417584710f4e 0xb040b3844b0d6e)))))))) (q (q (q (q (q (q (q (w 0x92403083e50252 0x3401983f70046 0x162c0ca801e8027 0x5dc1c184c70d42) (w 0x16c2007c227001e 0x34211800f004a 0x360098033089e 0xaca007c03b083d)) (q (w 0x182c0838009013e 0x342ce401381be 0x5a416080be8037 0xc842e383ef07b6) (w 0x182c2d985b10b6a 0x7e1d785450336 0x1672009c1430025 0x7e00f800d0152))) (q (q (w 0x56c1a780c301dd 0xaf41e280550dbe 0xf5402785828047 0xbc16080230b92) (w 0x1ca40bf8245004e 0xebc2a2800b089e 0x128402d8167019e 0x404056817302c6)) (q (w 0x1202011c01f0036 0x16c01185ad0972 0x138400d800b0942 0x220a011c01f064a) (w 0x18ec19284e10d2a 0xd8415b851b075e 0x8e011858a804b 0x30c1a7805301dd)))) (q (q (q (w 0x4c15e802f02ba 0x5fc12287290272 0x182c0b181670016 0xce406f401382e6) (w 0x8c005801301ea 0xbca009c01f0036 0x30402d80990942 0x7c00a825b04be)) (q (w 0x56009801b014e 0x4942aa809d02a9 0x51440b82b30192 0x182c00d80a701e6) (w 0x92009c013002a 0x2641ea848105fa 0x6400281470b62 0x4f40b0401582ee))) (q (q (w 0x562ce80150033 0x51a00fc00d0026 0x8e006859d009a 0x8c00b81450249) (w 0x4f42ce801f014e 0x1d0a009c00d0026 0x1c3c0b3401785c6 0x5c023804b01f6)) (q (w 0x5e009808d0902 0x59c183802b0011 0xe841a4800f067a 0x234009801700ae) (w 0x63c2f4858a801f 0x4c051800f00b6 0x6c0cd81730656 0x5742a180c4802f))))) (q (q (q (q (w 0x4ec0218109005a 0x7e15f860b0272 0x9cc08380eb02b9 0x7c0738009037e) (w 0x4e4008817d02ce 0x182c009813b0e76 0xc840124011811a 0x2342d6848105fa)) (q (w 0x1cec3e38010803f 0x4c06b860b003e 0x112008c0170036 0x182c0088173001e) (w 0x6c009832b002e 0x1b1c11587c0801f 0x4c08b814101b2 0x42c880a70eee))) (q (q (w 0x3c00d8075066e 0xacc342800904be 0x3c00d80a7011a 0xfc21880cc8003) (w 0xacc30580008023 0x3fc3bb86f30022 0x6c00780a70026 0x3c05380130326)) (q (w 0x640cd40018036 0x54000400f8002 0x29c0c94001801a 0x1674009800f0002) (w 0x2dc0684001801a 0xb62007c13b03a2 0x1ab40db84530686 0x16c419081fb06fe)))) (q (q (q (w 0xebc2a285b30b6a 0x1fc13640118002 0x12ec0cd801100b6 0x15fa008c0010706) (w 0x4e0a68009044a 0xbf420884150cfd 0x1d7c24940158d4a 0x4cc0a8814f0aba)) (q (w 0x15b200bc00d0eba 0x29423d84c102a6 0x168c00b857b053a 0x408284d3001a) (w 0x6d43c640178336 0xa6c05581e103c6 0x130400481f90532 0x16c03f80850aba))) (q (q (w 0xe0c26984bb002e 0x342cf819b020a 0x4c422a40178002 0x541a8855d03f2) (w 0x5c28d818d036e 0x44000800d056e 0x40cd800f0336 0x5e1da81ea802b)) (q (w 0x5400cc05b00fe 0x115200ac0010336 0x174135829b016a 0x3b414081b7099a) (w 0x19ac2d88561002e 0x66c43380f106a2 0x7e00080150022 0x1f1c00f83090d49)))))) (q (q (q (q (q (w 0xc008819b031a 0x22008c5b5002a 0x5609e84cf037a 0x540428339026d) (w 0x4409e80050336 0x12ec14c80408023 0x7ec1c1881f0092 0x4e43418608802b)) (q (w 0xfb4334401f829e 0x2f4241856103e6 0x26c2b882710926 0x16cc07b857f003e) (w 0x342da81b7002a 0x19b41eb80010656 0x4600d819b0022 0x342d981b70029))) (q (q (w 0x4f438f814a802b 0x1a0c30b8008803f 0x7e09e84cf003e 0x1152008c19b0022) (w 0x8e032878d036e 0x411480f90999 0xa6c011806c804b 0x207c0248241046a)) (q (w 0x12ec000800d03f6 0xdc14940238706 0xd4080806f0062 0x9401185b7036e) (w 0xe0c300851b0976 0x4008844f056e 0x1224407878c8047 0xa6c0b6864d060a)))) (q (q (q (w 0x115415b823b046a 0x7ec0db80bd0502 0x8c2c7858d07aa 0x8e0008011089e) (w 0x400ac3d70029 0xda011c023004b 0x12ec0db83d50062 0x20540ab40278706)) (q (w 0x6dc00d80cb04f6 0x41c184bb0057 0x8e01180110b66 0x404037802708f5) (w 0x113c15b851b0b62 0x4401180010846 0x206c4028472804f 0x1acc0b3841d10f2))) (q (q (w 0x28c38786c908e2 0x4401383f70656 0x9e2c580230036 0x105417e87c30d51) (w 0x16c40db835708a6 0xb60a38351000a 0x91c028822f023d 0x1fc4238819902ce)) (q (w 0xfdc43c83ad1062 0x9ec1a8881d005a 0x6c0658839028e 0x4f400880230002) (w 0x25c22a4023804e 0x342d081b703f6 0x16c00740278002 0x97c12d81690c9e))))) (q (q (q (q (w 0x9c00580230092 0x4400083830976 0x17c0c580b2805b 0x674188807304be) (w 0xd41ab823b00de 0x146c01685b7036e 0xe0c1d782b70a8a 0x440138001089e)) (q (w 0x7e42534025804a 0x8c00c800e804f 0x4008801b0016 0x7cc33582ee8017) (w 0x64c0b48454801f 0x940db800b001e 0x8c00f80110002 0x2e40a84288003))) (q (q (w 0xaca007c001033d 0xe001809f0112 0x28437e80a706e5 0x216c21440118002) (w 0x403585b08033 0x61200fc00d0b3a 0x1a14014825f00fa 0x16d41d78545003e)) (q (w 0x342ce8011011e 0x15c41388316803f 0x171c2b08127073a 0x167405485b505b6) (w 0x150429685a7001a 0x16cc00f85ad020a 0x62011c001001e 0x42d385b1058e)))) (q (q (q (w 0x23c045800d0b3a 0x16cc00f85ad0046 0x3c000800d0b3a 0x34401086fc8033) (w 0x204200fc0010246 0x7ec1388571029e 0xa742bf80490706 0x8940954021903e)) (q (w 0x96c0c0800902d2 0x169c2d981630216 0x342ce80010292 0x15fc01085b5002a) (w 0x207c25d825f053a 0x642d983830092 0x2942b84015801e 0x158403b81270afe))) (q (q (w 0xe0c24684d905b6 0x42d385b50796 0xe0c0fd88108033 0x540cd813d0032) (w 0x4843ae84968033 0x8609e86d9024e 0x193a011c2f50fb1 0x24323816904d2)) (q (w 0x4d409c805b007a 0x66c09e86d90042 0x8600680150b3a 0x424012c66d0011) (w 0x52c0a686830c7a 0x3400a859d027a 0x16cc01080190336 0x32c13d800a8033))))))) (q (q (q (q (q (w 0x5dc2d885a7058e 0x542ce80190002 0x27c12d4021801a 0x1400080a705be) (w 0x1674065827b0042 0xac00c800d002a 0x542d983cb0c0e 0xf400440058032)) (q (w 0x9ec09a81390b8a 0x44c17a80128043 0x4f436c8021092e 0x3943db80d28027) (w 0x18f4084827b0272 0x4c0a5814d0d06 0x4e006859d027a 0x1600a8019000a))) (q (q (w 0xfdc00680ff0b39 0x2c2ce4015800a 0x9ec2d882c7001a 0x66c006859d0196) (w 0x3c00085a702ee 0x66c00080868017 0x3c0a380050016 0xeac14e88608017)) (q (w 0x6c0c4857f025a 0xe0c248810509a6 0x12d420a80e8801f 0x2f40d7840d03e6) (w 0x15c4138885f0602 0x169c2da85b10642 0x2c00d8005001e 0x3e00083cb0a66)))) (q (q (q (w 0x14cc2d383210881 0x3e00780010796 0x56432380e30509 0x4434288550726) (w 0x6c053869b0116 0x14007800b0002 0x15fc0db80f68033 0x6c33680190046)) (q (w 0x5a007c00b001e 0x3c2d3856100c6 0x2a007c0010032 0x2a00bc13d030e) (w 0x5e00780170322 0x52409e80d30271 0x66006859d0002 0x1672011c13d0239))) (q (q (w 0x64012c00d004a 0x524011863d0212 0x3c00b800b0002 0x1b6408680088033) (w 0x4d409c803d0296 0x8e006859d027a 0x9432381690c9d 0x4d409c803d00b6)) (q (w 0x342ce813d0016 0x3c00b83830976 0x5c007800b0046 0x53c010400d8032) (w 0xc0478008801f 0x50c006800b0036 0x209c06340178016 0x59c43c881b0cea))))) (q (q (q (q (w 0x60c09d870f0072 0x1bf408483f70e02 0x1403b800901a2 0x34200cc0010292) (w 0x2ea010c0010292 0x640108009044a 0x5240068005001e 0x5c00580010036)) (q (w 0x15840318026801f 0x3c23583830b4e 0x400980170036 0x442007c00d0016) (w 0x15fc004829d032e 0xc437821d011e 0x2c006800f0036 0x142c05c81148013))) (q (q (w 0xe00180010022 0x96c0b4832107c1 0xf2c04a851104be 0x16c42d6829d058e) (w 0x4c00185a70afe 0x34007801b0002 0x3400a80090016 0x2600085a68007)) (q (w 0x134c25b806f0b01 0x461e58533020a 0x562c082c7093d 0x14211825f0021) (w 0x8742234011889e 0x5a400a829d04b2 0x16b4004801104b6 0x34001800f003e)))) (q (q (w 0x3400580130036 0x4e400380908013 0x21c000815d021e 0x143368001048a) (w 0x3c00180090036 0x72001c00b001a 0x2400180050002 0x1a)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h29 h31 h32 h48 h55 h59 h75 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u57 := (R (R (R Z4138 u48 48) u112 112) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1199 32),Z2690,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z336,(R Z1441 u96 96),Z3318,Z336⟩,⟨(R u45 (R u29 Z634 29) 45),(R u53 (R u45 Z1866 45) 53),Z3739,(R u45 (R u29 Z634 29) 45)⟩,⟨Z951,(R u98 Z2161 98),Z3955,Z951⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u29 Z1242 29) 57),(R u126 Z2799 126),(R u65 Z130 65)⟩,⟨Z401,(R u126 Z1546 126),Z3467,Z401⟩,⟨Z724,(R u98 Z1943 98),Z3808,Z724⟩,⟨(R u82 Z998 82),Z2252,Z4046,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z497,Z1746,Z3575,Z497⟩,⟨(R u32 Z780 32),(R (R Z2010 u111 111) u119 119),Z3858,(R u32 Z780 32)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2329,(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z309,(R u32 Z1395 32),(R (R Z3118 u123 123) u128 128),Z309⟩,⟨Z606,(R Z1795 u97 97),Z3639,Z606⟩,⟨(R u82 Z906 82),(R u57 (R u45 Z2076 45) 57),(R (R Z3909 u48 48) u112 112),(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,(R Z2699 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z343,(R u29 Z1453 29),Z3328,Z343⟩,⟨Z646,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3763,Z646⟩,⟨Z962,Z2174,Z3969,Z962⟩⟩,⟨⟨Z184,(R u57 (R u29 Z1254 29) 57),(R Z2884 u55 55),Z184⟩,⟨Z405,(R u32 Z1620 32),Z3495,Z405⟩,⟨(R Z747 u31 31),Z1955,Z3817,(R Z747 u31 31)⟩,⟨(R u82 Z1009 82),Z2259,Z4108,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,Z1341,(R u126 Z3003 126),Z244⟩,⟨(R Z510 u66 66),Z1765,Z3589,(R Z510 u66 66)⟩,⟨(R u32 Z789 32),Z2040,Z3868,(R u32 Z789 32)⟩,⟨(R u82 Z1107 82),(R u63 (R u45 Z2394 45) 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z317,(R u32 Z1406 32),(R Z3123 u128 128),Z317⟩,⟨(R Z613 u75 75),(R u98 Z1826 98),Z3683,(R Z613 u75 75)⟩,⟨Z917,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3918,Z917⟩,⟨(R Z1176 u95 95),(R (R Z2645 u119 119) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u1 Z101 1)⟩,⟨Z349,(R (R (R u29 Z1470 29) u31 31) u61 61),Z3339,Z349⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 Z1911 34),Z3789,(R (R Z670 u93 93) u109 109)⟩,⟨(R Z967 u81 81),Z2198,Z3979,(R Z967 u81 81)⟩⟩,⟨⟨Z194,(R u18 Z1293 18),Z2904,Z194⟩,⟨(R u65 Z437 65),(R u32 (R Z1629 u31 31) 32),Z3536,(R u65 Z437 65)⟩,⟨Z752,(R Z1983 u55 55),Z3830,Z752⟩,⟨(R u29 Z1025 29),(R Z2271 u112 112),(R (R Z4135 u48 48) u112 112),(R u29 Z1025 29)⟩⟩,⟨⟨Z288,(R (R Z1364 u31 31) u59 59),Z3087,Z288⟩,⟨Z522,Z1779,Z3613,Z522⟩,⟨Z805,Z2047,Z3882,Z805⟩,⟨(R u82 Z1114 82),(R u63 Z2401 63),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z328,(R u32 Z1413 32),(R u126 (R u125 Z3212 125) 126),Z328⟩,⟨Z618,(R u98 Z1836 98),Z3719,Z618⟩,⟨Z935,(R u34 Z2134 34),(R (R Z3931 u48 48) u112 112),Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2654,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1230 u96 96),(R (R Z2779 u50 50) u62 62),(R u65 Z117 65)⟩,⟨Z386,(R u32 (R u29 Z1501 29) 32),Z3462,Z386⟩,⟨Z719,(R u98 Z1936 98),Z3800,Z719⟩,⟨(R u18 Z981 18),Z2223,Z4032,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R u65 Z221 65)⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),Z3542,(R u65 Z450 65)⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R (R Z2005 u111 111) u119 119),Z3847,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R u45 Z2297 45) u61 61),Z4156,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1390 u75 75) u95 95) u123 123),Z3111,(R Z296 u66 66)⟩,⟨Z530,Z1790,Z3619,Z530⟩,⟨(R (R Z827 u96 96) u112 112),Z2064,Z3886,(R (R Z827 u96 96) u112 112)⟩,⟨Z1129,Z2604,Z1129,Z1129⟩⟩,⟨⟨Z332,Z1429,(R u63 Z3269 63),Z332⟩,⟨(R u29 Z630 29),(R u98 Z1841 98),Z3732,(R u29 Z630 29)⟩,⟨(R Z940 u17 17),(R u98 Z2152 98),Z3940,(R Z940 u17 17)⟩,⟨(R u32 Z1190 32),Z2679,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1200 32),Z2691,(R u65 Z24 65)⟩,⟨Z340,(R Z1442 u96 96),Z3321,Z340⟩,⟨(R u45 (R u29 Z637 29) 45),(R u53 Z1868 53),Z3741,(R u45 (R u29 Z637 29) 45)⟩,⟨Z952,(R u98 Z2163 98),Z3957,Z952⟩⟩,⟨⟨(R Z139 u75 75),(R u57 Z1245 57),Z2859,(R Z139 u75 75)⟩,⟨Z402,(R u32 Z1617 32),Z3488,Z402⟩,⟨Z726,(R u98 Z1944 98),Z3809,Z726⟩,⟨(R u82 Z1000 82),Z2253,Z4048,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z237 65)⟩,⟨Z498,Z1752,Z3577,Z498⟩,⟨Z782,Z2011,Z3860,Z782⟩,⟨Z1076,(R (R Z2355 u48 48) u62 62),Z1076,Z1076⟩⟩,⟨⟨Z310,(R u32 Z1399 32),(R (R Z3119 u123 123) u128 128),Z310⟩,⟨Z610,(R Z1796 u97 97),Z3641,Z610⟩,⟨(R u82 Z907 82),(R u57 (R u45 Z2083 45) 57),Z3912,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2630,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1212,(R u53 Z2719 53),Z88⟩,⟨Z344,(R u29 Z1455 29),Z3333,Z344⟩,⟨(R (R Z667 u93 93) u109 109),(R (R (R Z1904 u97 97) u109 109) u117 117),Z3784,(R (R Z667 u93 93) u109 109)⟩,⟨Z963,(R Z2191 u59 59),(R (R Z3972 u48 48) u112 112),Z963⟩⟩,⟨⟨Z185,Z1264,Z2897,Z185⟩,⟨Z406,(R u32 Z1623 32),Z3496,Z406⟩,⟨(R Z748 u31 31),Z1958,Z3823,(R Z748 u31 31)⟩,⟨(R u82 Z1011 82),Z2265,Z4112,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,Z1343,(R u126 Z3004 126),Z275⟩,⟨Z516,(R Z1769 u33 33),Z3591,Z516⟩,⟨(R u32 Z791 32),Z2041,Z3875,(R u32 Z791 32)⟩,⟨(R u82 Z1108 82),(R u63 (R u45 Z2396 45) 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z318,(R u32 Z1407 32),(R u126 (R u125 Z3208 125) 126),Z318⟩,⟨(R Z614 u75 75),(R u98 Z1827 98),Z3684,(R Z614 u75 75)⟩,⟨Z922,Z2117,Z3919,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u1 Z102 1)⟩,⟨Z352,(R (R (R u29 Z1471 29) u31 31) u61 61),Z3341,Z352⟩,⟨Z671,(R u34 Z1916 34),Z3791,Z671⟩,⟨(R Z969 u81 81),(R (R (R Z2219 u75 75) u111 111) u123 123),Z4017,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),(R (R Z2906 u119 119) u128 128),(R u1 Z205 1)⟩,⟨(R u65 Z440 65),(R u32 (R Z1630 u31 31) 32),Z3538,(R u65 Z440 65)⟩,⟨(R (R Z772 u75 75) u111 111),(R Z1984 u55 55),Z3835,(R (R Z772 u75 75) u111 111)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z2275 u112 112),(R (R Z4137 u48 48) u112 112),(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨Z289,(R (R Z1367 u31 31) u59 59),(R Z3093 u59 59),Z289⟩,⟨Z524,Z1780,Z3614,Z524⟩,⟨Z808,Z2053,Z3883,Z808⟩,⟨(R u82 Z1115 82),(R u63 Z2402 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1423,(R (R u126 Z3229 126) u128 128),Z329⟩,⟨(R u29 Z621 29),(R u98 Z1837 98),Z3721,(R u29 Z621 29)⟩,⟨Z936,(R u98 Z2145 98),Z3934,Z936⟩,⟨Z1182,Z2655,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1234 u96 96),(R u126 Z2793 126),(R u65 Z118 65)⟩,⟨Z395,(R u32 (R u29 Z1502 29) 32),Z3463,Z395⟩,⟨Z721,(R u98 Z1937 98),Z3803,Z721⟩,⟨(R u18 Z983 18),Z2226,Z4038,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R Z2911 u128 128),(R u65 Z227 65)⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),Z3543,(R u65 Z452 65)⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R Z2006 u111 111),Z3848,(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨Z1052,(R (R u45 Z2299 45) u61 61),Z1052,Z1052⟩⟩,⟨⟨Z300,(R (R (R Z1392 u75 75) u95 95) u123 123),Z3112,Z300⟩,⟨Z531,Z1791,Z3620,Z531⟩,⟨(R (R Z828 u96 96) u112 112),(R u57 Z2067 57),Z3897,(R (R Z828 u96 96) u112 112)⟩,⟨Z1130,(R (R Z2615 u55 55) u59 59),Z1130,Z1130⟩⟩,⟨⟨Z333,Z1430,(R u63 (R u32 Z3271 32) 63),Z333⟩,⟨(R u45 Z631 45),Z1850,Z3735,(R u45 Z631 45)⟩,⟨(R Z941 u17 17),(R u98 Z2154 98),Z3944,(R Z941 u17 17)⟩,⟨(R u32 Z1191 32),Z2680,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1202 32),(R Z2696 u114 114),(R u65 Z25 65)⟩,⟨Z341,(R Z1446 u96 96),Z3325,Z341⟩,⟨(R u45 (R u29 Z638 29) 45),(R u53 (R u45 Z1872 45) 53),Z3742,(R u45 (R u29 Z638 29) 45)⟩,⟨Z960,Z2166,Z3959,Z960⟩⟩,⟨⟨Z172,(R u29 Z1247 29),Z2872,Z172⟩,⟨Z403,(R u32 Z1618 32),Z3489,Z403⟩,⟨Z729,(R u98 Z1948 98),Z3810,Z729⟩,⟨(R u82 Z1007 82),Z2257,Z4103,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2965,(R u65 Z238 65)⟩,⟨Z501,Z1754,Z3578,Z501⟩,⟨(R u32 Z783 32),Z2018,Z3861,(R u32 Z783 32)⟩,⟨(R u18 Z1089 18),(R u126 Z2374 126),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨Z314,(R u32 Z1400 32),(R (R Z3120 u123 123) u128 128),Z314⟩,⟨Z611,(R u34 Z1801 34),Z3642,Z611⟩,⟨(R u82 Z910 82),Z2094,Z3914,(R u82 Z910 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1214,(R (R (R u53 Z2721 53) u55 55) u61 61),(R u1 Z99 1)⟩,⟨Z345,(R u29 Z1464 29),Z3335,Z345⟩,⟨(R (R Z668 u93 93) u109 109),Z1905,Z3786,(R (R Z668 u93 93) u109 109)⟩,⟨(R Z964 u81 81),(R Z2193 u59 59),Z3975,(R Z964 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2898,(R Z190 u66 66)⟩,⟨(R u1 Z420 1),(R u32 (R Z1627 u31 31) 32),Z3498,(R u1 Z420 1)⟩,⟨(R Z749 u31 31),(R Z1979 u55 55),Z3826,(R Z749 u31 31)⟩,⟨(R u82 Z1012 82),Z2269,(R (R Z4115 u48 48) u112 112),(R u82 Z1012 82)⟩⟩,⟨⟨Z277,Z1344,(R (R Z3015 u114 114) u121 121),Z277⟩,⟨Z518,Z1777,Z3595,Z518⟩,⟨(R u32 Z794 32),Z2043,Z3880,(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),(R u63 (R u45 Z2398 45) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z320,(R u32 Z1411 32),(R u126 (R u125 Z3209 125) 126),Z320⟩,⟨(R Z615 u75 75),(R u98 Z1828 98),Z3686,(R Z615 u75 75)⟩,⟨Z924,(R u34 Z2122 34),Z3923,Z924⟩,⟨(R (R Z1179 u95 95) u119 119),Z2647,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2753,(R u1 Z103 1)⟩,⟨Z382,(R (R (R u29 Z1473 29) u31 31) u61 61),Z3385,Z382⟩,⟨Z704,(R u34 Z1922 34),Z3792,Z704⟩,⟨(R u18 Z971 18),(R (R (R Z2221 u75 75) u111 111) u123 123),(R (R Z4025 u48 48) u112 112),(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R (R Z2907 u119 119) u128 128),(R u1 Z206 1)⟩,⟨(R u65 Z441 65),(R u32 (R Z1631 u31 31) 32),Z3539,(R u65 Z441 65)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1985,Z3837,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨(R u29 Z1037 29),(R u45 Z2283 45),(R (R Z4139 u48 48) u112 112),(R u29 Z1037 29)⟩⟩,⟨⟨Z293,Z1369,(R Z3094 u59 59),Z293⟩,⟨Z528,Z1781,Z3616,Z528⟩,⟨Z814,Z2056,Z3884,Z814⟩,⟨(R u82 Z1120 82),(R u57 (R u53 Z2499 53) 57),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1424,(R u63 Z3235 63),Z330⟩,⟨(R u45 Z622 45),(R u98 Z1838 98),Z3722,(R u45 Z622 45)⟩,⟨Z937,(R u98 Z2148 98),Z3936,Z937⟩,⟨(R u32 Z1184 32),(R Z2673 u50 50),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,(R u126 Z2794 126),(R u65 Z126 65)⟩,⟨Z399,(R u32 (R u29 Z1503 29) 32),Z3464,Z399⟩,⟨Z722,(R u98 Z1938 98),Z3805,Z722⟩,⟨(R u18 Z985 18),Z2233,(R (R Z4041 u48 48) u112 112),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z231 65)⟩,⟨(R Z455 u75 75),(R u98 Z1739 98),Z3546,(R Z455 u75 75)⟩,⟨Z777,(R (R Z2008 u111 111) u119 119),Z3849,Z777⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R (R u45 Z2300 45) u61 61),(R (R (R Z1071 u81 81) u93 93) u117 117),(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z303,(R (R (R Z1393 u75 75) u95 95) u123 123),Z3113,Z303⟩,⟨Z532,Z1792,Z3632,Z532⟩,⟨(R (R Z829 u96 96) u112 112),(R u57 (R u45 Z2070 45) 57),Z3901,(R (R Z829 u96 96) u112 112)⟩,⟨Z1141,(R (R Z2616 u55 55) u59 59),Z1141,Z1141⟩⟩,⟨⟨Z334,Z1436,(R u63 (R u32 Z3273 32) 63),Z334⟩,⟨(R u29 Z632 29),Z1852,Z3737,(R u29 Z632 29)⟩,⟨Z948,(R u98 Z2157 98),Z3949,Z948⟩,⟨Z1192,Z2681,Z1192,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1205,(R Z2697 u114 114),(R u65 Z28 65)⟩,⟨Z342,(R u29 Z1452 29),Z3327,Z342⟩,⟨Z645,Z1882,Z3756,Z645⟩,⟨Z961,Z2170,Z3964,Z961⟩⟩,⟨⟨Z175,(R u57 (R u29 Z1248 29) 57),(R Z2881 u55 55),Z175⟩,⟨Z404,(R u32 Z1619 32),Z3493,Z404⟩,⟨Z735,(R u98 Z1950 98),Z3813,Z735⟩,⟨(R u82 Z1008 82),Z2258,(R (R Z4105 u48 48) u112 112),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R (R Z2991 u50 50) u62 62),(R u65 Z239 65)⟩,⟨(R Z509 u66 66),Z1763,Z3579,(R Z509 u66 66)⟩,⟨(R u32 Z785 32),Z2021,Z3866,(R u32 Z785 32)⟩,⟨(R u82 Z1103 82),(R u126 Z2375 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R u32 Z1401 32),(R (R Z3122 u123 123) u128 128),Z315⟩,⟨(R Z612 u75 75),(R u34 Z1802 34),Z3682,(R Z612 u75 75)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3916,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1161,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1161,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1215,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u1 Z100 1)⟩,⟨Z346,(R (R (R u29 Z1469 29) u31 31) u61 61),Z3337,Z346⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 Z1910 34),Z3787,(R (R Z669 u93 93) u109 109)⟩,⟨(R Z966 u81 81),(R Z2196 u59 59),Z3977,(R Z966 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2901,(R Z191 u66 66)⟩,⟨(R u1 Z421 1),(R u32 (R Z1628 u31 31) 32),Z3505,(R u1 Z421 1)⟩,⟨(R Z750 u31 31),(R Z1982 u55 55),Z3829,(R Z750 u31 31)⟩,⟨Z1023,(R Z2270 u112 112),Z4120,Z1023⟩⟩,⟨⟨Z287,(R (R Z1363 u31 31) u59 59),Z3071,Z287⟩,⟨Z519,Z1778,Z3596,Z519⟩,⟨Z804,Z2044,Z3881,Z804⟩,⟨(R u82 Z1113 82),(R u63 Z2399 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z323,(R u32 Z1412 32),(R u126 (R u125 Z3211 125) 126),Z323⟩,⟨(R Z616 u75 75),(R u98 Z1829 98),Z3718,(R Z616 u75 75)⟩,⟨Z934,(R u34 Z2125 34),Z3928,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),Z2652,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1229 u96 96),(R u53 Z2757 53),(R u1 Z104 1)⟩,⟨Z385,Z1500,Z3460,Z385⟩,⟨Z718,(R u98 Z1932 98),Z3799,Z718⟩,⟨(R u18 Z972 18),(R (R (R Z2222 u75 75) u111 111) u123 123),Z4030,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),(R (R Z2909 u119 119) u128 128),(R u1 Z207 1)⟩,⟨(R u65 Z449 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3540,(R u65 Z449 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z1991,Z3845,(R (R Z774 u95 95) u111 111)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u45 Z2294 45),Z4154,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1388 u75 75) u95 95),(R Z3096 u59 59),(R Z295 u66 66)⟩,⟨Z529,Z1789,Z3617,Z529⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2059 u112 112),Z3885,(R (R Z826 u96 96) u112 112)⟩,⟨Z1126,Z2594,Z1126,Z1126⟩⟩,⟨⟨Z331,Z1428,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z331⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z1839 98),Z3724,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z938 u17 17),(R u98 Z2151 98),Z3938,(R Z938 u17 17)⟩,⟨(R u32 Z1187 32),Z2678,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1236 29),Z2795,(R u65 Z127 65)⟩,⟨Z400,(R u126 Z1545 126),Z3465,Z400⟩,⟨Z723,(R u98 Z1942 98),Z3806,Z723⟩,⟨(R u82 Z997 82),(R Z2245 u48 48),Z4044,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z232 65)⟩,⟨Z486,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3574,Z486⟩,⟨Z778,(R (R Z2009 u111 111) u119 119),Z3854,Z778⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R u45 Z2302 45) u61 61),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z308,Z1394,Z3117,Z308⟩,⟨Z565,(R Z1794 u97 97),Z3635,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u57 Z2074 57),Z3906,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z335,Z1440,Z3317,Z335⟩,⟨(R u45 Z633 45),(R u53 (R u45 Z1860 45) 53),Z3738,(R u45 Z633 45)⟩,⟨Z950,(R u98 Z2158 98),(R (R Z3952 u48 48) u112 112),Z950⟩,⟨(R u32 Z1197 32),Z2682,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
