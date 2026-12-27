import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1871485 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101716906541208) (lf 3375481) (lf 9518817198302440800262)) (node (lf 7674638256168252850312) (lf 14027432139) (lf 12482723875) (lf 7674638256168252850312)) (node (lf 87971601793166) (lf 860261) (lf 128656685744206) (lf 87971601793166)) (node (lf 129204361715851) (lf 3244303) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 7305658333200028598407) (lf 532527) (lf 9664225296) (lf 7305658333200028598407)) (node (lf 1237015) (lf 1712209) (lf 11677466670) (lf 1237015)) (node (lf 53328528744465) (lf 1925227) (lf 128657491050586) (lf 53328528744465)) (node (lf 97318524510375) (lf 3547567) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 13624369291) (lf 1630279) (lf 10201382936) (lf 13624369291)) (node (lf 101715631349909) (lf 16443482325) (lf 119859250413626) (lf 101715631349909)) (node (lf 1417379) (lf 8855504637150434525356) (lf 16107044966) (lf 1417379)) (node (lf 97318524493969) (lf 3539287) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 58829174300683) (lf 10469965852) (lf 113811198713999)) (node (lf 120407194820747) (lf 120960977617050) (lf 835648) (lf 120407194820747)) (node (lf 12416524455) (lf 134705476960436) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 3506535) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 102816351084699) (lf 3506553) (lf 1204363)) (node (lf 10403094675) (lf 15906611405) (lf 13825761358) (lf 10403094675)) (node (lf 53328528793629) (lf 2007269) (lf 14630469718) (lf 53328528793629)) (node (lf 8633859947400709554314) (lf 3440927) (lf 8633859947400709554314) (lf 8633859947400709554314))) (node (node (lf 110512261177481) (lf 385055) (lf 9664610320) (lf 110512261177481)) (node (lf 10256524826167014998022) (lf 62128917192721) (lf 119858445107246) (lf 10256524826167014998022)) (node (lf 88521357631633) (lf 1630361895557480490) (lf 1876064) (lf 88521357631633)) (node (lf 792729753094504590) (lf 3440973) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 1171471) (lf 113812943986823) (lf 10201530392) (lf 1171471)) (node (lf 50031738724379) (lf 1540278906820018198) (lf 12483084346) (lf 50031738724379)) (node (lf 1482925) (lf 132507057660081) (lf 15704408170) (lf 1482925)) (node (lf 1080961228892078224) (lf 3473755) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 96217938911367) (lf 129207314800843) (lf 10603724830) (lf 96217938911367)) (node (lf 8043492070650799079562) (lf 53332555817045) (lf 983104) (lf 8043492070650799079562)) (node (lf 11879653513) (lf 15906611389) (lf 11879653513) (lf 11879653513)) (node (lf 12416508055) (lf 3506539) (lf 12416508055) (lf 12416508055)))) (node (node (node (lf 1105927) (lf 103366643761306) (lf 3383707) (lf 1105927)) (node (lf 12013756563) (lf 1504246261309030414) (lf 1335392) (lf 12013756563)) (node (lf 53328528793617) (lf 1612345298024710182) (lf 15704342614) (lf 53328528793617)) (node (lf 12684992683) (lf 3309861) (lf 12684992683) (lf 12684992683))) (node (node (lf 2885804043) (lf 680003) (lf 10939990040) (lf 2885804043)) (node (lf 10671562903) (lf 941365585509941392) (lf 128654538260526) (lf 10671562903)) (node (lf 319523) (lf 129207784521898) (lf 933984) (lf 319523)) (node (lf 96218677297294) (lf 3457359) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 15638012103) (lf 102265050841116) (lf 43433863553039)) (node (lf 102815008792731) (lf 66526963769369) (lf 12483231802) (lf 102815008792731)) (node (lf 1368103) (lf 132506722107568) (lf 1368103) (lf 1368103)) (node (lf 12148170899) (lf 3440993) (lf 12148170899) (lf 12148170899))) (node (node (lf 7600770206283894702214) (lf 1053955576194228362) (lf 10603986974) (lf 7600770206283894702214)) (node (lf 1302559) (lf 14832853197) (lf 15704342595) (lf 1302559)) (node (lf 1400875) (lf 15839494332) (lf 1400875) (lf 1400875)) (node (lf 1466535) (lf 3457393) (lf 1466535) (lf 1466535)))) (node (node (node (lf 10134610055) (lf 12685107381) (lf 10939924496) (lf 10134610055)) (node (lf 1220629) (lf 114363102478534) (lf 16107462768) (lf 1220629)) (node (lf 35736342732817) (lf 66527500754985) (lf 14630518874) (lf 35736342732817)) (node (lf 15906250925) (lf 3277107) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403045515) (lf 1745097) (lf 113259898847256) (lf 10403045515)) (node (lf 711652314142883974) (lf 120410819158163) (lf 12482773050) (lf 711652314142883974)) (node (lf 1400995) (lf 132507057873101) (lf 16108003440) (lf 1400995)) (node (lf 35737416605713) (lf 3408215) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 87420906365063) (lf 50033081294923) (lf 119857237147676) (lf 87420906365063)) (node (lf 120409073885339) (lf 1558296054712582170) (lf 14630469696) (lf 120409073885339)) (node (lf 11745419399) (lf 2007157) (lf 11745419399) (lf 11745419399)) (node (lf 7852171315) (lf 3359079) (lf 7852171315) (lf 7852171315))) (node (node (lf 114909770817679) (lf 7315497035) (lf 131951999451166) (lf 114909770817679)) (node (lf 10551681742394114621454) (lf 1585320401054597152) (lf 119860592590926) (lf 10551681742394114621454)) (node (lf 102815948431499) (lf 3260675) (lf 102815948431499) (lf 102815948431499)) (node (lf 1515577) (lf 3391859) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 1531963) (lf 3424633) (lf 1138823)) (node (lf 3422724115) (lf 14832738507) (lf 12483584058) (lf 3422724115)) (node (lf 87971601760398) (lf 1876195) (lf 131955220676686) (lf 87971601760398)) (node (lf 129205167022219) (lf 3277079) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 1122313) (lf 532511) (lf 119856431841296) (lf 1122313)) (node (lf 47830433718291) (lf 62128917192783) (lf 11677491246) (lf 47830433718291)) (node (lf 53330676293657) (lf 1630362445917470794) (lf 131956025983066) (lf 53330676293657)) (node (lf 97318524510351) (lf 3178821) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 13624500363) (lf 47834058006599) (lf 128653061865496) (lf 13624500363)) (node (lf 1269787) (lf 1540279456911474758) (lf 12483035194) (lf 1269787)) (node (lf 1417385) (lf 1974385) (lf 933990) (lf 1417385)) (node (lf 132503030849705) (lf 3359067) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96217938911371) (lf 58829979607051) (lf 10940039198) (lf 96217938911371)) (node (lf 120409073901723) (lf 120960977551514) (lf 15704342592) (lf 120409073901723)) (node (lf 11342766217) (lf 66528306077753) (lf 11342766217) (lf 11342766217)) (node (lf 9002857885867424759956) (lf 3359083) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1335435) (lf 846779546229620890) (lf 3187075) (lf 1335435)) (node (lf 10403111059) (lf 1695823) (lf 1335382) (lf 10403111059)) (node (lf 18144022437905) (lf 1612345848116297798) (lf 786518) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 3522847) (lf 8633913990596238000266) (lf 8633913990596238000266))) (node (node (lf 900812294652502150) (lf 11806208974138999439392) (lf 9664659472) (lf 900812294652502150)) (node (lf 87421443301523) (lf 132505178595533) (lf 11677728814) (lf 87421443301523)) (node (lf 88521357598865) (lf 130307900137643) (lf 835680) (lf 88521357598865)) (node (lf 96768768688294) (lf 3359055) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 17043571204107) (lf 13423403142) (lf 86871887822876) (lf 17043571204107)) (node (lf 50029859659787) (lf 66526963769431) (lf 128655343566906) (lf 50029859659787)) (node (lf 1876141) (lf 132506990739664) (lf 16107061360) (lf 1876141)) (node (lf 1466419) (lf 3490139) (lf 1466419) (lf 1466419))) (node (node (lf 113810124955783) (lf 120410416439435) (lf 113260301500446) (lf 113810124955783)) (node (lf 8043618171440365453450) (lf 53332555817037) (lf 13825065027) (lf 8043618171440365453450)) (node (lf 15637815465) (lf 16376496348) (lf 15637815465) (lf 15637815465)) (node (lf 1515687) (lf 3285391) (lf 1515687) (lf 1515687)))) (node (node (node (lf 1543626759) (lf 102816283967642) (lf 83572547584016) (lf 1543626759)) (node (lf 14161240211) (lf 1504245711217672206) (lf 1876131) (lf 14161240211)) (node (lf 53330676293663) (lf 1908841) (lf 16107044950) (lf 53330676293663)) (node (lf 11611234445) (lf 3211559) (lf 11611234445) (lf 11611234445))) (node (node (lf 5033287691) (lf 811075) (lf 95667712540696) (lf 5033287691)) (node (lf 10268893319) (lf 1728595) (lf 131953073193006) (lf 10268893319)) (node (lf 352291) (lf 1941613) (lf 983136) (lf 352291)) (node (lf 1450033) (lf 3490127) (lf 1450033) (lf 1450033))) (node (node (lf 81604190059559036492267526) (lf 15638077641) (lf 10469507100) (lf 81604190059559036492267526)) (node (lf 120407194837147) (lf 1794139) (lf 548928) (lf 120407194837147)) (node (lf 10846892702916925472774) (lf 1666395641519816786) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12550824083) (lf 3490145) (lf 12550824083) (lf 12550824083))) (node (node (lf 7600842263877932630150) (lf 1053962173263995018) (lf 15369224222) (lf 7600842263877932630150)) (node (lf 2080595991) (lf 14832853149) (lf 16107044931) (lf 2080595991)) (node (lf 90067113590792198824411146) (lf 3162371) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1466519) (lf 3482023) (lf 1466519) (lf 1466519)))) (node (node (node (lf 11208351879) (lf 12685107373) (lf 95667175669776) (lf 11208351879)) (node (lf 15944596496403) (lf 114363102478478) (lf 1335410) (lf 15944596496403)) (node (lf 53328528777233) (lf 132506789159081) (lf 14630559834) (lf 53328528777233)) (node (lf 15906349229) (lf 3309875) (lf 15906349229) (lf 15906349229))) (node (node (lf 11476787339) (lf 1745101) (lf 10201251864) (lf 11476787339)) (node (lf 1253401) (lf 14228807826) (lf 12482797626) (lf 1253401)) (node (lf 1466531) (lf 15906726061) (lf 1876082) (lf 1466531)) (node (lf 62126769446929) (lf 3424599) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 58829979623499) (lf 15369207836) (lf 96216999387271)) (node (lf 102815008776339) (lf 1558295504352788506) (lf 786496) (lf 102815008776339)) (node (lf 7046766631) (lf 66528306159701) (lf 7046766631) (lf 7046766631)) (node (lf 12416622771) (lf 3408231) (lf 12416622771) (lf 12416622771))) (node (node (lf 114910844690577) (lf 6241787981) (lf 10604134430) (lf 114910844690577)) (node (lf 88521357582479) (lf 12986944727638820388896) (lf 13825212494) (lf 88521357582479)) (node (lf 129205167038635) (lf 3293443) (lf 129205167038635) (lf 129205167038635)) (node (lf 66524816023577) (lf 3424627) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 103916399648939) (lf 3449251) (lf 1204359)) (node (lf 1812127763) (lf 15906480331) (lf 524323) (lf 1812127763)) (node (lf 87421510402190) (lf 1908965) (lf 13825359950) (lf 87421510402190)) (node (lf 6862972516324592599178) (lf 3375385) (lf 6862972516324592599178) (lf 6862972516324592599178))) (node (node (lf 13745036271623) (lf 483375) (lf 9664462864) (lf 13745036271623)) (node (lf 47830836387863) (lf 53331750412305) (lf 113261375242286) (lf 47830836387863)) (node (lf 53330676293649) (lf 1630362445917470762) (lf 14630666330) (lf 53330676293649)) (node (lf 97318524477583) (lf 3195205) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 24740957888523) (lf 56630687948871) (lf 131951596797976) (lf 24740957888523)) (node (lf 50029859676187) (lf 1540279456911474710) (lf 12483076154) (lf 50029859676187)) (node (lf 1482921) (lf 1657386792527724592) (lf 983142) (lf 1482921)) (node (lf 132503030849681) (lf 3391835) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113810124955787) (lf 129207314784459) (lf 95668115193886) (lf 113810124955787)) (node (lf 120409073868947) (lf 120410617757850) (lf 16107044928) (lf 120409073868947)) (node (lf 15637749927) (lf 1693419988130136120) (lf 15637749927) (lf 15637749927)) (node (lf 12416606375) (lf 3391851) (lf 12416606375) (lf 12416606375)))) (node (node (node (lf 1335443) (lf 103366643826858) (lf 3219847) (lf 1335443)) (node (lf 12013723795) (lf 1504246261309063238) (lf 14630469667) (lf 12013723795)) (node (lf 53328528793625) (lf 1612345848116297766) (lf 1876054) (lf 53328528793625)) (node (lf 4094009387) (lf 3178789) (lf 4094009387) (lf 4094009387))) (node (node (lf 900812294652559497) (lf 581699) (lf 85772107743256) (lf 900812294652559497)) (node (lf 10268893331) (lf 132505178595529) (lf 15369355310) (lf 10268893331)) (node (lf 88521156264080) (lf 129758144512202) (lf 15704342624) (lf 88521156264080)) (node (lf 96768768688270) (lf 3408207) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 43431850270731) (lf 7047028745) (lf 10940022812) (lf 43431850270731)) (node (lf 87421711769747) (lf 53332287348761) (lf 131953878499386) (lf 87421711769747)) (node (lf 1876149) (lf 132506990739632) (lf 16107110512) (lf 1876149)) (node (lf 11289668610479358230546) (lf 3318163) (lf 11289668610479358230546) (lf 11289668610479358230546))) (node (node (lf 113811198697607) (lf 129207314768011) (lf 10603905054) (lf 113811198697607)) (node (lf 103914654638235) (lf 53332555816989) (lf 704579) (lf 103914654638235)) (node (lf 15637881001) (lf 16376496316) (lf 15637881001) (lf 15637881001)) (node (lf 1515671) (lf 3375473) (lf 1515671) (lf 1515671)))) (node (node (node (lf 9597689991) (lf 1548349) (lf 85771570872336) (lf 9597689991)) (node (lf 14161436819) (lf 114912858300615) (lf 1335398) (lf 14161436819)) (node (lf 35736342732825) (lf 66528037642343) (lf 933974) (lf 35736342732825)) (node (lf 15906218155) (lf 3309863) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476770955) (lf 11953940565911115726914) (lf 102264782405656) (lf 11476770955)) (node (lf 10671546515) (lf 63228026216531) (lf 11677876270) (lf 10671546515)) (node (lf 417827) (lf 59930564993069) (lf 1876070) (lf 417827)) (node (lf 62126769446959) (lf 3539279) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 87420906365067) (lf 15638012041) (lf 10469531676) (lf 87420906365067)) (node (lf 102814874558611) (lf 1558296054712647754) (lf 13825065024) (lf 102814874558611)) (node (lf 11745435815) (lf 1666395641519685682) (lf 11745435815) (lf 11745435815)) (node (lf 837768498751226002) (lf 3514795) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 1187857) (lf 5436448843) (lf 10604036126) (lf 1187857)) (node (lf 2080595983) (lf 1585320401323098144) (lf 983107) (lf 2080595983)) (node (lf 102816082665643) (lf 3195139) (lf 102816082665643) (lf 102816082665643)) (node (lf 1368215) (lf 3506545) (lf 1368215) (lf 1368215)))) (node (node (node (lf 11208417415) (lf 12685107357) (lf 102264245534736) (lf 11208417415)) (node (lf 29139004497941) (lf 114363102445710) (lf 1335416) (lf 29139004497941)) (node (lf 53330676293661) (lf 131957033566376) (lf 15369715802) (lf 53330676293661)) (node (lf 1433647) (lf 3375425) (lf 1433647) (lf 1433647))) (node (node (lf 13624270987) (lf 1876181) (lf 119856968712216) (lf 13624270987)) (node (lf 84628054252200188107210772) (lf 14832804051) (lf 113262180548666) (lf 84628054252200188107210772)) (node (lf 1859747) (lf 16175177933) (lf 1876088) (lf 1859747)) (node (lf 97318524526737) (lf 3473751) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 96217938927759) (lf 58829979639883) (lf 10469818396) (lf 96217938927759)) (node (lf 120407194820755) (lf 121510733439179) (lf 827456) (lf 120407194820755)) (node (lf 7046766601) (lf 66528306159669) (lf 7046766601) (lf 7046766601)) (node (lf 12685090997) (lf 3424615) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638247921714299016) (lf 7315529805) (lf 10604183582) (lf 7674638247921714299016)) (node (lf 720663361889681550) (lf 63229100089443) (lf 15369617486) (lf 720663361889681550)) (node (lf 102816082649227) (lf 3482023) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416622745) (lf 3506547) (lf 12416622745) (lf 12416622745))))) (node (node (node (node (lf 1335431) (lf 103916399583387) (lf 3473785) (lf 1335431)) (node (lf 3422740499) (lf 14832771277) (lf 1335360) (lf 3422740499)) (node (lf 1318945) (lf 1941733) (lf 13825409102) (lf 1318945)) (node (lf 8633913991695816810658) (lf 3522841) (lf 8633913991695816810658) (lf 8633913991695816810658))) (node (node (lf 40133852274697) (lf 483359) (lf 15369109520) (lf 40133852274697)) (node (lf 47830433718279) (lf 62127843434513) (lf 11677646894) (lf 47830433718279)) (node (lf 88521357631641) (lf 1630362445917274154) (lf 14630715482) (lf 88521357631641)) (node (lf 96218744414351) (lf 3293509) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 918828892453707914) (lf 47834057990151) (lf 10201481240) (lf 918828892453707914)) (node (lf 50029725442067) (lf 1540279456911376406) (lf 15369453626) (lf 50029725442067)) (node (lf 1876137) (lf 1657386792259289136) (lf 131957099724906) (lf 1876137)) (node (lf 132503030800529) (lf 3440987) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113811198697611) (lf 120410282221707) (lf 102265185058846) (lf 113811198697611)) (node (lf 120409073868939) (lf 1810525) (lf 933952) (lf 120409073868939)) (node (lf 12416589993) (lf 1693419987324829752) (lf 12416589993) (lf 12416589993)) (node (lf 1515699) (lf 3457387) (lf 1515699) (lf 1515699)))) (node (node (node (lf 89070240874630) (lf 103366643826842) (lf 3416479) (lf 89070240874630)) (node (lf 14161207443) (lf 1504246261309063182) (lf 14631067738) (lf 14161207443)) (node (lf 35736342749201) (lf 1612345848116068390) (lf 835670) (lf 35736342749201)) (node (lf 11879686315) (lf 3195173) (lf 11879686315) (lf 11879686315))) (node (node (lf 1138699) (lf 614467) (lf 86871619387416) (lf 1138699)) (node (lf 87421443301511) (lf 132505178595473) (lf 11677777966) (lf 87421443301511)) (node (lf 1335331) (lf 129758144512170) (lf 16107044960) (lf 1335331)) (node (lf 96768768655502) (lf 3440975) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43432789811215) (lf 14027399367) (lf 95667980976156) (lf 43432789811215)) (node (lf 87421711769739) (lf 66526426882073) (lf 12483182650) (lf 87421711769739)) (node (lf 1026919682631073954) (lf 132506990543024) (lf 983154) (lf 1026919682631073954)) (node (lf 12550840499) (lf 3375457) (lf 12550840499) (lf 12550840499))) (node (node (lf 113811198828687) (lf 981897982156300426) (lf 119857371365406) (lf 113811198828687)) (node (lf 121506840682651) (lf 14832853205) (lf 786499) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 16376365244) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12013854871) (lf 3441009) (lf 12013854871) (lf 12013854871)))) (node (node (node (lf 11208302727) (lf 103916399665309) (lf 86871082516496) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 114912858300559) (lf 15704809578) (lf 7748434236364146507923)) (node (lf 53328528777241) (lf 66527500755017) (lf 983126) (lf 53328528777241)) (node (lf 12685025453) (lf 3162411) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624254603) (lf 1679561) (lf 10201071640) (lf 13624254603)) (node (lf 10671546503) (lf 63227757748243) (lf 11677925422) (lf 10671546503)) (node (lf 1368227) (lf 16175177963) (lf 15705350250) (lf 1368227)) (node (lf 62125695688721) (lf 3359063) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 1663051) (lf 10469687324) (lf 96216999387275)) (node (lf 102814874558603) (lf 1558296054712647706) (lf 704576) (lf 102814874558603)) (node (lf 96218610196615) (lf 1666395090623021106) (lf 96218610196615) (lf 96218610196615)) (node (lf 3825639475) (lf 3539297) (lf 3825639475) (lf 3825639475))) (node (node (lf 97317584773263) (lf 6241755211) (lf 128653464518686) (lf 97317584773263)) (node (lf 2080563215) (lf 1585320401323032608) (lf 13825130574) (lf 2080563215)) (node (lf 129204361732267) (lf 3227907) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167016493206) (lf 3359091) (lf 101167016493206) (lf 101167016493206)))) (node (node (node (lf 13355901063) (lf 532539) (lf 9664200720) (lf 13355901063)) (node (lf 46731190542357) (lf 113813011087502) (lf 102266258800686) (lf 46731190542357)) (node (lf 35736342700049) (lf 128108407095464) (lf 14630568026) (lf 35736342700049)) (node (lf 3154436111) (lf 3522881) (lf 3154436111) (lf 3154436111))) (node (node (lf 11476885643) (lf 125358554317000) (lf 10201333784) (lf 11476885643)) (node (lf 84628054252200188107210760) (lf 16443416787) (lf 12482953274) (lf 84628054252200188107210760)) (node (lf 10773348927599370633250) (lf 16175177901) (lf 15704342630) (lf 10773348927599370633250)) (node (lf 132503030849709) (lf 3490135) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113810124972175) (lf 50033081278475) (lf 128653330300956) (lf 113810124972175)) (node (lf 102815008776331) (lf 121510733373595) (lf 1876032) (lf 102815008776331)) (node (lf 11879653543) (lf 16443416757) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 3457383) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674638256168252850316) (lf 100344827939109294114947084) (lf 11678277678) (lf 7674638256168252850316)) (node (lf 87971601793174) (lf 15302680738) (lf 13825261646) (lf 87971601793174)) (node (lf 129205167055019) (lf 3547567) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416524441) (lf 3252619) (lf 12416524441) (lf 12416524441))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15460db81bb0941 0x154420d81b5083d 0x1546150829a836b 0x154e14f824f0535) (w 0x14ca2aac41107b1 0x11122abc52b062a 0x11162a6852f05a2 0xe7a2acc22308f9)) (q (w 0x1014201439f86fe 0x100c20283ee8ab7 0x157620283d087df 0x157e17c84038806) (w 0xf3a2b0c1bb068d 0x155420045638822 0xe9c1e683908acb 0xf7a1c8c235027e))) (q (q (w 0xf7e18883a786fa 0xe2a2b3c41107d9 0x5fc0d8437f86fe 0x15a611284a08717) (w 0x43e089810f0849 0x15ae110821f093d 0x10ec176812708ad 0xbdc16582d10a12)) (q (w 0xc7a22bc10705f2 0x5c015425184a2 0x6440ca836c802f 0x15b610e84b88057) (w 0x4022b7c0b101fd 0x122c007457180de 0x15d61ea83d28ae7 0xeca1d8c3f30761)))) (q (q (q (w 0x10441e143b387aa 0x3a2bbc3cf0787 0x121c007448f891e 0x1246248800e890f) (w 0x12aa241c483001d 0x3a27dc4fb00de 0xc241b544938926 0x10141dd4579860e)) (q (w 0xe2616383890af7 0x10041dbc411076d 0x87c11384688afb 0x15fe2bd83ae844f) (w 0x8fa2c0c291058e 0xedc1e742f185e2 0x161603781ac8b07 0x53a1c4c38901f1))) (q (q (w 0x6c2245c50d0916 0xe40d8450d83ea 0x83404881e5001e 0xb822c3c1750422) (w 0x18c0804589811e 0x2ae05580fe8b17 0x38c082458d81b6 0x164603284868b1f)) (q (w 0x164e03280630949 0x38c06f80db091d 0x165e0bf81aa8b2b 0x37c2ccc0630209) (w 0x16462c884d48b37 0xeaa2cec06f0209 0x16861e7859f8822 0x103c1e245a38522))))) (q (q (q (q (w 0xb5c2d2c3b9078b 0xc3c1d383bc8b4f 0xeba2d5c2c70b53 0x5f40d845ad880a) (w 0x11a411084648b5f 0x88c11484a088cb 0x3a232c4650453 0x160426a447f88fe)) (q (w 0x1224007458189ae 0x11ec17e84768913 0x16ce0be81ac8b63 0xd3c1a68253063d) (w 0xdf61be83f08b6b 0xfc625382cb096d 0xd9a2dbc41107c5 0x10141fd43ef87de))) (q (q (w 0xf8e2b383e287f7 0x9c21fbc41107ed 0x101617082e50506 0xd9a208c1d3041d) (w 0x77410745b98802 0x102c1b945bb83b6 0x16f61ad836486e7 0xf6a2dfc40f07f1)) (q (w 0x92a1fcc3f9081e 0x170614f829b049e 0xa722e1c00304d6 0x162408245c5803e) (w 0x63c0c5458981ba 0x6c20c7c1b1035e 0x63e0c781370272 0x4122e3c2ad047d)))) (q (q (q (w 0xc0c17f45c98142 0x1ac08145cb827a 0xfc02083308b9b 0xd3c12982b08b9f) (w 0xf419842b1869a 0x100c1b345d18076 0xcdc19742fb85f6 0xeae2b383aa8ba7)) (q (w 0xd1a2b3c35906d5 0xcdc1b543ef87de 0xbc617782f08bab 0x159e1a983330acd) (w 0x6b22ebc3f307cd 0x6b22ecc191032e 0xfc0d8415f82be 0x103c1f245db831e))) (q (q (w 0x103e156829c87cb 0xdc22eec05f0259 0xc5417d45df8582 0xc4c18542fb8552) (w 0x1ac037847e8bc3 0x179606e84828bc7 0xa6a2f3c03f0201 0x1ac2c845e980de)) (q (w 0x5ac18f459189aa 0xd922f5c34b069e 0xc4c0b745ed859e 0x159e2b383228bdf) (w 0xa7a2f8c1810361 0x10c400745f380de 0x41b983a28863 0x1540804373846a)))))) (q (q (q (q (q (w 0x51c014823e8747 0x17d615482f88053 0xb822fbc3d507e9 0xdca2fcc2e50506) (w 0xbe212cc25904be 0xf222fdc2c70b06 0xd9a1f3c3e707e6 0xfce18a82d10abe)) (q (w 0xa6a0afc15f0361 0xbd22afc0410072 0x40a2fec2d70aee 0x17dc1e945ff8256) (w 0xbe42d0828c87a7 0xeec2ae82f48b43 0x157616882f48777 0x54c1bd83cd0729))) (q (q (w 0xc44185800102b6 0xbb410e844e82b7 0xc2c2b28366872b 0xf541df45f7862a) (w 0x18061f884aa877f 0xc2a301c57705ed 0x15ec1624605862a 0x2ec054460787a2)) (q (w 0x168e2d182f88c13 0xb921e5c3d50795 0x10c13743d581ce 0x15aa305c32f065a) (w 0xf72306c46501c6 0x158c1ec43dd8b5a 0x158e122828c87b3 0x75200bc163002d)))) (q (q (q (w 0xc241b041638276 0x61609c818483ab 0x62a0c3c139030d 0x4e40c4418b8272) (w 0x94618282508313 0xc72184c3070681 0xc1418f431d860a 0xd0603285e2863f)) (q (w 0x73217fc13d05fd 0x4c40a94135826a 0x5ce099817282a7 0x170a0e6c0630be1) (w 0x8bc12c436180ca 0x161e0a0858684b3 0x21bdc37b0001 0xddc000437586ea))) (q (q (w 0x61bc800086ef 0x4fa1bcc38d027d 0xe9411a413f871e 0x9fe1d4827e846b) (w 0xe5a1c3c3a1070d 0x10341ba438d8816 0x4fe206813e86eb 0xdda11ac40d0469)) (q (w 0xfac000437787fe 0xdee1e6837a8003 0x3a09bc137001d 0x4bc007413d827a) (w 0x4e609c800e825f 0x3a09dc13b001d 0x118c00741418282 0xe5e24a800e871f))))) (q (q (q (q (w 0x3a1d0c49b001d 0x113400743a58932 0xf3624e800e8753 0x3a1f5c497001d) (w 0x1c0a7400f8832 0x2e005814e800f 0x942006c00d029d 0x9742b1414f82ca)) (q (w 0xffe1e283ac84a3 0x102e00580070275 0xc5e18b83190721 0x84c10781910311) (w 0x10362bf82928723 0x83a20cc5a505b5 0xffc16d444d81a2 0x34003847e88c7))) (q (q (w 0x1407544958016 0x126615982e0892f 0x11fa24dc3ff05a9 0xdba24ec0b7016a) (w 0x6c09b4563857e 0x170e2bf82c28b5b 0xe222f1c0590205 0xc2a1c4c245009e)) (q (w 0x7841b845f1848a 0x7860f081d48c1f 0xdc2308c3fb078d 0x12520f0c36b03c2) (w 0x94c1a6436b895a 0x9dc1464253869e 0x994196427784f6 0x181c17a42658672)))) (q (q (q (w 0xce606b821084f7 0x91416144958306 0x184e13882e28c0f 0xb8c15982570acd) (w 0x86c1b8456785c2 0xe340b946158676 0x73c107417386f2 0x15dc16c4379842e)) (q (w 0xad4303438d85ea 0x18661e982f68c2f 0xfa230dc33306d9 0xa1c11f461d8aea) (w 0x187e0718210850f 0xb0a310c33f06d9 0x100c17a4623876e 0xaae15585c68807))) (q (q (w 0xff21ccc3990269 0xcf40f043bf877e 0x8ec18441e18476 0x17d41e9834687fb) (w 0xad416243d38552 0x17d615a82c28b8f 0x3fa312c315068d 0x16941644627816a)) (q (w 0x126c128462985aa 0xecc1f4425184ba 0x25604a82ba8c57 0x842316c2cd094d) (w 0x60c109462f82fa 0x18ce17685fc8c63 0xa7a31ac5cb0661 0xad42d3463780ce))))))) (q (q (q (q (q (q (w 0x7140d745a78bea 0x18ee037829c8c73 0x9ca2dcc3b70b71 0xa942d042818502) (w 0xbd42bb82d48c7b 0x185a31fc2ed0aef 0x185a206c245081a 0xb0a20cc2b50832)) (q (w 0x9ba2d2c2db0b4a 0xa16198832f050a 0xc3a320c061035d 0x7ec18a83670aca) (w 0x844048820c8acb 0xafe15f81d48c87 0xd4a322c2f105c1 0xd1a323c31107f2))) (q (q (w 0xf8e18a832907c6 0x192604680190275 0x192e0a181bf0b69 0x6c4326c1ef0425) (w 0x236046813a8c9f 0xb9417182bd050d 0xa0414e424f849e 0x4e409b81b08503)) (q (w 0x19461208310850f 0x93e14f824f0535 0x15ca329c3e507b5 0xb8a32ac0b7016a) (w 0xf561ea82bb057a 0x1912124c249081d 0x8e611c82ef0ac6 0xc92156c2ad0495)))) (q (q (q (w 0x914148440f85fa 0x195e15383468ac7 0x136c2348111083d 0xa440cf830e8223) (w 0x67e122859f0aaa 0x180e176860305b1 0x131c00580070905 0x2ae06e80aa8cb3)) (q (w 0x1c09c81370355 0xb2c2fe465b8016 0xe4321838e8cbb 0x8440d681ab0036) (w 0xe42d6401b82ea 0x17f22d6c1ad0356 0x3432d465f856a 0x1c005838e8cb7))) (q (q (w 0x1986239800d08e6 0xb061b682c103a9 0x19960cc866386e2 0x19a63308667832e) (w 0x6ac0ac821b0b0d 0x119c33081750cd2 0x7fc0fe8465044e 0x19a600684868b0f)) (q (w 0x137c0ba817d000e 0x19b60f3820c8cd7 0x11940fe81ff0cd6 0x89c2c382230972) (w 0x1c00586688cdf 0x86c337466989be 0x88c33482270972 0x161e0fe81ff0b0e))))) (q (q (q (q (w 0x180a337c069090d 0x19ba338c25d054a 0x19ce082866f80c6 0x191e12282b50c8d) (w 0x107c26d80c90ce1 0x41c093812b08a6 0x19de16584d68ceb 0x19e606d80df090d)) (q (w 0x135a2b4c5690971 0x19a233dc4e1048a 0xa1233ec17703fa 0x774106467f85fe) (w 0xcec17f832e8d03 0x7f40ff86690cfa 0x5840d542ff89be 0xb0430a467d82ce))) (q (q (w 0x12e4334821b0676 0x128411281fd03fe 0x4ac2f142c185fe 0x19a410d866285ff) (w 0x186219dc1fd03fe 0x654336461585da 0x7fc334821b0676 0x1554186433b83fa)) (q (w 0x19bc2ed86728d07 0xa4c06184628ce7 0x19d412e82b50c4e 0xa9416585a288c7) (w 0x1364055810709b6 0x139c270824508c6 0x17426a841f09ae 0x240c7804900de)))) (q (q (q (w 0x2c416084e30ce6 0x89425084e90b0e 0x2ae0f5833b0972 0xf22160c2b50cb9) (w 0x177c0ea433b87be 0x6c40bb818e87bf 0x118e2e1829082ef 0x12f41658245054a)) (q (w 0x12fc264841d0986 0xbec29c45c389a2 0xb2c2bc834d05ce 0x14f421385290a6a) (w 0x342458305060e 0x170c10981750346 0x12407f810700de 0x64410942fb820a))) (q (q (w 0xbec2b5836b0822 0x4ac06080970566 0x161c0fc81e701fe 0x7f40558221043e) (w 0x914311409783fe 0xbee19f864a8183 0x842213c0690209 0xe5a2e1c1750bb2)) (q (w 0xf3c2cf8291048a 0x124415282cb05f2 0x3c07f81070ae6 0x1741a08489079a) (w 0x414024806900c6 0x25c05582210b0e 0xfc412285a28bb3 0xa9402484af094e)))))) (q (q (q (q (q (w 0x41c095841b0956 0x161c1a084a501fe 0x17640558221012e 0x161c0588587020a) (w 0x76e0ed8680812f 0x5860b381610351 0x13022ecc1590361 0x12f420e84510ce2)) (q (w 0x37c07085df8996 0x3742ef46238186 0x16522efc0c301b6 0x12241d484830ce2) (w 0x188c2ef800f07d6 0x36c24845df8186 0xd1a311c4c301be 0xaa409282ed0c32))) (q (q (w 0x107422884c1062a 0x37426884cd0992 0x186610f80db019a 0xd1c22886150981) (w 0xaa409280cf01c2 0x132420e8483062a 0x186410f84d1099a 0x185406f82868c2b)) (q (w 0x6fc0de86230c32 0x87c2ec81ad0366 0x18562c380970156 0x1074092867f0bbd) (w 0x50406d80cd01ba 0x18c034814b043e 0x1a4311806f00ba 0x25c055821f0c2a)))) (q (q (q (w 0xad425a41418b0e 0x25c30684a9094e 0x17f230ac0ab0442 0xbb408e861507e2) (w 0x12a4068844f0956 0x8840a0860d0ad6 0x161c04b80c30156 0x36c263800c8283)) (q (w 0xbb408e82c087e3 0x116c294851d0a76 0xb6a22dc0070a7a 0x8ac12e839d0786) (w 0x1224142811907d6 0x17403781b3001e 0x6c432d82b5042a 0x16541d483a1041a))) (q (q (w 0x124c09d813d026e 0x38c068848b08b6 0xdac1f8865901be 0x88410f81f90282) (w 0x7f404b80c30156 0x116a09ec58703fe 0x4e432c80e301a2 0x30c10f83f10916)) (q (w 0xf7c0154141807e 0x7fc0a081950322 0x161c055809703fa 0x18cc26d402b827a) (w 0x2ae2b58568812f 0xfca09ec2a50b45 0x12cc0a0c1210552 0x10cc20d84af0956))))) (q (q (q (q (w 0xbb422841fd896e 0xcdc1a643f18986 0x124e12e828c88b7 0x3a2b4c5db0201) (w 0x161e034805d00c6 0xdaa2fec61d0651 0xa4a1b5c6690442 0xec108449b8936)) (q (w 0x83a30ac0df0202 0x171a30cc1010c92 0x185430c43bb8776 0x186614483088c2b) (w 0xa1230ec2450279 0xbb426d428582fe 0xdb430c836e8c93 0x6ba32cc1df0c33))) (q (q (w 0x198200ec019003a 0x6a32ec1c3037e 0xa3200dc19b0332 0x4d20ccc2c30afe) (w 0x175209ac1d7010e 0x119a0cdc3370c1e 0x16c423a41d7844e 0xbd41e785b7064a)) (q (w 0x11dc17382cf0246 0x73c106817108e2 0xdb4199833708d2 0x11b40eb821906de) (w 0xb620ebc42f08fa 0x364170428d84ba 0x183e134829a8aff 0x129a023c035008d)))) (q (q (q (w 0x19c621984b7059e 0x10ec28b82d10a15 0xb3416785328877 0xb2c21f45338876) (w 0x10ee21d85330892 0x112621882cf0799 0x14ce16582cf087d 0x4da339c5f309a9)) (q (w 0x110a33ac0dd01c2 0x6aa340c52d059a 0x19dc27446858076 0x1a1e10f84db0cef) (w 0xd5a342c685035d 0xefe15a85c7077e 0x5960b58165035d 0x5ae11b82730aa5))) (q (q (w 0x9ce08281a70425 0x16ca2a9c0b503a6 0x9142fd45b380c6 0x1a2e06f81048d13) (w 0x1a2c08280db026d 0xbf419d82da826f 0x5f4046433b84ba 0x11c2345c20f0422)) (q (w 0x43e0878417024a 0x442346c35903c5 0x342054111821e 0x2be05782fe8817) (w 0x8e217dc14b05f5 0xc0418b4239847a 0xbfe0a5864a847b 0x91415280510521)))))))) (q (q (q (q (q (q (q (w 0xc5e15a86328603 0x4f42fd80490b91 0x1a1c064865e8b93 0x125e00184968193) (w 0x10c325c1950315 0x1bc2f481ad0656 0x6ac342864a8d1f 0x95409580168c97)) (q (w 0x62c01a807d00fe 0xa9420f805d035a 0x192c19f84d509b6 0x87c1a783510d1e) (w 0x80c05582270542 0x1354152841e802f 0x64c0948046806b 0x954040807d046e))) (q (q (w 0x107c02e81ad063e 0x53c31d84d5054a 0xd2023c2a102aa 0x11c0d7806f00ba) (w 0x80c055822709b6 0x116c00b4035843e 0xcdc1a74017806a 0x55419b85b4806b)) (q (w 0x87c10180ab09be 0xb9419582b0808f 0x185c26c826501ba 0x91414883af0af6) (w 0x124037805d09aa 0x1a1c02381af0356 0x80c0558227002e 0x135c27384e10b96)))) (q (q (q (w 0x9142314047843e 0x414024806f09aa 0x11c03fc2b30126 0x87c34384e109ae) (w 0x2d410180ab002e 0x1a1c03f4047844e 0x89c05a82030156 0x1fe10f84d709c2)) (q (w 0x1364040c25d0819 0x12403784d5080a 0x1352049c4e3020a 0x53e024806f0102) (w 0x5540c581950b69 0x13640a781af035a 0x135c03f809301ba 0x5c34384e109ce))) (q (q (w 0x2410180ab09be 0x11c2718227016a 0x4141134017843e 0x1fe2fd84da808f) (w 0x24e2f482ad0be5 0x121c01f81f5008d 0x19bc0d781ad02b2 0x80c11380ab002e)) (q (w 0xc1c1a64017843e 0x4f420f414f860a 0x65606686268327 0x17ec24381070bcd) (w 0x89c34380a1016a 0x170211bc21f09ae 0xbb406442558086 0x56401f813a8193))))) (q (q (q (q (w 0x24433781af035a 0xab622b84da84cb 0x139c15a8107012d 0x185a04bc21f0d0e) (w 0x40a158c2450b52 0x135c11381a7012e 0x87c26c82030156 0xfc24380cd08a6)) (q (w 0xac426a806f035a 0x5440ac867509b2 0x2ac26b80c30d0e 0xc5427382270406) (w 0x13a400b84e509c2 0x15f430b4097843e 0x37426a836709b2 0x7dc337806f03f2))) (q (q (w 0x139c18a8097035e 0x994274868709c2 0x2ac00b84e509ae 0x25e10f82270406) (w 0x121c132c03f0b59 0x89c04b80b7016a 0x25e10f82030156 0x16ac12082450ce5)) (q (w 0x54402184e1062a 0x19bc24381af035a 0x28405b80b509ae 0x80c05582270d0e) (w 0x5c10f84e509d2 0xbe41ec830e8563 0x13841518315048a 0x135c083815109b6)))) (q (q (q (w 0x13a434380fd035e 0x167426a801709ca 0x80c05580970562 0x136a07ec21f044e) (w 0x138426b82450b92 0x167426a82a70d0e 0x41c10f82030156 0x17420f822701fe)) (q (w 0x2ac04b82b101fa 0x87c101822709ca 0x18742154017802e 0xc542dc82c6812f) (w 0xa8c34440fd848a 0xc1606781008563 0xcbc19680430309 0x7460e881f6830b))) (q (q (w 0x896112821f0941 0xa1a187c2ed0719 0x9a42c485db02b2 0x114c06484d905be) (w 0x40c2ce81070252 0x89c112805d0406 0x32610f84d709ce 0xc7e05a80b7050d)) (q (w 0x89c112805d0192 0x10c286859c8193 0x1742f480c90abe 0x87c113841f09aa) (w 0xa8415482a3044a 0xaa6134818e8193 0x136a195c2b50b49 0xe3a064c0c9043e)))))) (q (q (q (q (q (w 0x17121c6c06d00ce 0x91423a43d980da 0x40c0fa856888c7 0x2dc2e784868ad3) (w 0x40c0808569016a 0xbe426d45698b96 0xd1c1fa85750afb 0x1a1c27084e9062a)) (q (w 0x32400b81b3043e 0x2440fb4347820e 0x19bc0d280b50c4e 0x87c10183470ad2) (w 0x6961138225002e 0xd1e0ac80b703ed 0x5c0d9868707dd 0x13840fc83150192))) (q (q (w 0x87c274821f034a 0x2c00683cc8193 0x136a0d2c53d000e 0x97416d4237846e) (w 0xfd612e832887df 0x604143831f03a1 0x6fc33483310342 0x139411280170386)) (q (w 0x6062e5821f0192 0xd2c1508237008d 0x6c40b883250666 0xc4418581510626) (w 0xb1c1de83a70bae 0x89406484e50d0e 0x138417e84d7048a 0xa9426d41d1843e)))) (q (q (q (w 0x7440508046846f 0x1354273818109c6 0x32427282250126 0x7b40234181843e) (w 0x10c28640478302 0x11c0828181863e 0x41c3014047844a 0x33408184d908a6)) (q (w 0xa1c18f84db01ba 0x18ec12b80410542 0x30c10f82250be6 0xa5404941d1808e) (w 0x87c11280c909ca 0xc3c26d41d183a2 0x40c26c8453020e 0xc7c12b80dd019a))) (q (q (w 0x7442af85e9050e 0x87c112868709aa 0x138a0e8c0470186 0x169c12e82e70336) (w 0x6fc33486870656 0x89406484e50386 0x139c14ac21f002e 0xcae26b84d9048a)) (q (w 0x894270828701ba 0x74402380c3043e 0xa5612282948a1b 0x138428680e10655) (w 0x74402380c3043e 0x37414a84d8808f 0x136a0e8c21f0186 0x7443138107027a))))) (q (q (q (q (w 0x135426b824509ce 0x11c024866f00de 0x71420f84e10d0e 0x5c11280c909ca) (w 0xb7c1964047843e 0x19a4075819b066e 0x32427281c3037e 0x63c002821f002e)) (q (w 0x56408285cb0406 0x2dc11280690006 0x3bc0cd41d1808e 0x63c2b4810503a2) (w 0xc0348159016e 0x6fc0e18669008e 0x5c10f820309ca 0x5e11380c9044a))) (q (q (w 0x1c2023c40306cd 0xa5c19640718072 0xad41a940c9869e 0xcfc1ef862083a3) (w 0x8961d58290843f 0x1412113c1cf0815 0x5ca14ac429054e 0x2240744173831a)) (q (w 0x83410781e302fa 0x11d42d885f08113 0x7140d640e988da 0x85c0e7820a831b) (w 0x6bc0e0822683c7 0x2cc0ac805b03ee 0x85e2e5832e80b7 0x5c233817f0036)))) (q (q (q (w 0xb7e32e84648037 0x640458039071d 0xa240ea836e8657 0x50c0a283090476) (w 0xa3c12b86348287 0x50c0bf838b0092 0xa9c1a283ed0b3e 0x5c23381550366)) (q (w 0xccc23281c308f2 0xe2c321838c8513 0x50c00b846702fe 0x70c0aa828908d6) (w 0xd3423c414388ca 0xc941b38333062a 0xef41db85d70802 0x75c23c428988fa))) (q (q (w 0xac0fc8367062a 0xc920ebc1df08fa 0x75c20085b70c36 0xb3c23a85b108ee) (w 0x11b4015842f08fa 0x5c433081dd03be 0x5c233817f02ea 0xa842b041d788ca)) (q (w 0xdf43208299082e 0x3a4120840708d6 0x11e418a85f706ce 0xc9412b8333069a) (w 0x11dc2aa85b70652 0x5c23385970b62 0x43c17c429988ea 0x118c235864108e2))))))) (q (q (q (q (q (q (w 0x43e1a882a108da 0x11ac17280e50719 0x17d414882b308de 0x5c233810f0586) (w 0x6bc024846d08f6 0x9c2087c3510542 0xfa41d9810f052e 0xd4419e8333064a)) (q (w 0xd9c18a8479069a 0xa2414c83cf0802 0x1a140d784770b62 0x59c23484650b2e) (w 0x7e400b846702da 0x11b4167847503d6 0x75c23e802b085e 0x52432c410f82e2))) (q (q (w 0x80433e846483af 0x5c233810f03b6 0xb3c2e3410f8056 0xa5e10d86608513) (w 0x186433183fd03a9 0xa6632e81aa83ab 0xa5a0f1c0d703c5 0x7dc14bc1550432)) (q (w 0x43c32182130116 0x119400b846703a6 0x119c14b84648613 0x640384297802e) (w 0x6c433081c1071a 0x119410c821b0b5a 0x7dc184801708ce 0x119c109810f052e)))) (q (q (q (w 0x17441c54071802e 0x9141538224852f 0xc5423584170cae 0x1241c681b30382) (w 0x6c40d5847508da 0x89c0aa829908f2 0xc2423e84730436 0x5c2338071039e)) (q (w 0x19940ea407188ca 0x7040a18416844b 0x6c113832f0b5a 0x119c108830908e6) (w 0x6e2328071002e 0x172c00d82250b59 0x844184834308ca 0x119c038820d039e))) (q (q (w 0x16b4232401b802e 0x73c00d847905be 0xc24038820d0422 0x11ba00dc01708ce) (w 0x752038c25705ca 0x5c233817f02ea 0x540b741438036 0xe3c0a182df035e)) (q (w 0x73c0e9822703e2 0x5f40ba810f08e6 0x5600b84670036 0x6bc0b7c32b03ed) (w 0x43c33082df02aa 0x5c233801b02ea 0x43c0d3816e83ab 0xa7c235416f8036))))) (q (q (q (q (w 0xb1c194824504ae 0x6c0b883b70b6e 0xd9404c868c834f 0x69c1c28401017a) (w 0x105c0fd82cf023e 0x7c05981c5085e 0x5640fb81af0142 0x5fc23b8469021e)) (q (w 0x6c00b846708ca 0xd7c155846a8133 0x6841ac83510c8e 0x7dc237808902a2) (w 0xe3c04580d501ca 0x43c23981d50132 0x83c0b7801b02fa 0x756232801708ce))) (q (q (w 0x3942df81d108dd 0x564186838f07b6 0x119c00d817d02a2 0x69c20041d1802e) (w 0x10bc0fd82cf06ca 0x7241c7805b003e 0x7dc0d780a10116 0x51430c835903a2)) (q (w 0x75423c8143062a 0x11cc00a820f02de 0x5f40ba8469021e 0x11b423e847b08ee) (w 0x11940bf84750b62 0x5600d801708ce 0x7dc044835903a1 0xe3c04580d501ca)))) (q (q (q (w 0x59418e86610132 0x5d4087820f02de 0x119c00d846502fa 0xc4c23e8475002e) (w 0xa8419985ea80b7 0xecc1f28291064a 0x3a412283e107b6 0xc6c036804908d6)) (q (w 0x89c0a1838f02ca 0xc4c02d81cf03a6 0x11d423685b1002a 0x5f40ba817108e6) (w 0x119c232817f08ee 0x5623d801b002e 0x8ac08a821d0895 0x7ec16781a7073a))) (q (q (w 0x11f40d9842f0b62 0x6400f80b308ea 0x7dc23680a1003a 0x11dc234810f02b2) (w 0x81410a846502fe 0x5c233801b002a 0xe7412081a680b7 0x45423c822b0bee)) (q (w 0x87410c844b05be 0x119c232817f08ee 0x6cc10a801b002e 0x11f4167846903f6) (w 0x7d405681af085e 0x16c1c780150142 0x11940bf85b102fa 0x22600d801708ce)))))) (q (q (q (q (q (w 0x5d40aa82190cc1 0x26600d801708ce 0x16dc14480710651 0x1c600d8171076e) (w 0x2fc1b380230bdd 0x45403883850802 0x87410c844b0cc2 0x10bc0d181fb059e)) (q (w 0x28404780ad0112 0x43c23e809903ee 0x11ec23b817508d2 0xe3c00a8207040a) (w 0x5fc2d8817d00b6 0x6c00b846708ca 0x83a00ac46d08ea 0x1c09c401b8432))) (q (q (w 0x20425f405b801a 0x132c26784c90982 0x1244176848e80e3 0x1c24840818752) (w 0x226294800b001a 0x2c0068007072d 0x88c00a40998a6a 0x43e02e818c81d3)) (q (w 0x3fa0a1c157035d 0x59606881578c2a 0xe8a0b7c0d5041d 0x76c10041a7819e) (w 0x30c08241d18cfa 0x76e12982f083ab 0x8960ef81dd06d9 0x12fa14cc2fd06ad)))) (q (q (q (w 0x5f419c42df802e 0xc26033815e85e3 0x10da186c06d0361 0x884219431d859a) (w 0x5540d7432b886e 0x2c02d43398382 0x86c10c808880b7 0xcfe34183ce867b)) (q (w 0x107a18dc31b06a1 0x12aa028c4d500a2 0x121a1a6c4db0442 0xd7e23f834f8442) (w 0xb2c300822109d1 0x185c257437d869a 0xe1625484a5096a 0xe3600582270035))) (q (q (w 0x10520b7c1d302dd 0xe3a1cec11d024a 0x341d243ab815a 0x19a21d9c00b000e) (w 0x8541b643db8436 0x424229436d86b2 0xf86176845287bf 0x32e065826305b5)) (q (w 0x10da131c0d7090d 0x10ba086c113021a 0x123a1f2c1130246 0x1e006800b000e) (w 0x141a1d9c5390765 0x1a1fec43905a2 0xb4426840078a3a 0xa8c22242d1886a))))) (q (q (q (q (w 0xbde17a82f707fa 0x6121fec2cd0881 0x8e404a4185866e 0x364179857f041e) (w 0x13340a0841c812b 0x130211cc4d10992 0x67c1e742f387e2 0xf4a1f8c2a305f2)) (q (w 0x1a0428841b7836e 0x101e05b85e28807 0x123a11cc2390869 0x2841d086550776) (w 0x7740eb4415816a 0x69e09481a683af 0x87a0a7c14f0b69 0x4cc0b9421f8292))) (q (q (w 0x5ce06d85528267 0x177a04ac21d0129 0xf41ea4417802e 0x2dc05a8138885f) (w 0xaf411d86128873 0x84a11dc4050576 0x10bc21c82bb8276 0x40407f86270032)) (q (w 0x197c1d042bd81c6 0x30c2ca80810ae6 0xc541e9444581be 0x6de18a81b688c7) (w 0x10ba17bc3cf05ed 0x72c10544678012 0x171c122851e88d7 0xa9c2b1446d858e)))) (q (q (q (w 0x11c60aa859688df 0x132420e84630985 0x130a231c017099a 0xe62239c4bf0596) (w 0x11c26143998002 0xb2c044404789a2 0x1342044c48b034a 0x22c34541a588e6)) (q (w 0x5d402d44738172 0x11de0aa868488eb 0x11ee24381fb0861 0x43608683e508d1) (w 0x138427281b7083d 0x7ec0fe41b78442 0x7f619581b70942 0x189a1f2c121083d))) (q (q (w 0x344222447f81b6 0x2d40b981f6888b 0x4942c3417383a6 0x48c21844bf8cde) (w 0x40406f86790a1b 0x11fc0868107097e 0x10d2086c107021a 0xe9223fc4b90246)) (q (w 0x5405881730b36 0x14d601584e50446 0x41c05884bf0205 0x19dc1108600897f) (w 0x139411084b28aa7 0x15a6095858c8ac3 0x15fe083858d097d 0x118a2c4c05d0bfd))))))))) (q (q (q (q (q (q (q (q (w 0xf82231c41d0376 0x135c1a783bb034e 0xd7a1f0c0a1016a 0xbda2c6c41f00aa) (w 0x135417682a3033e 0x414094805f08a6 0x138418a83e101fe 0xd3c1b084d4833f)) (q (w 0x138405080b50562 0xfc426a42f789ae 0x136417b810500be 0x128423281fd033e) (w 0x67e26b84e1062a 0x48408086270b19 0x139c195819f020e 0x6da090c4650cf2))) (q (q (w 0x4842b781070256 0x154c23286790942 0x37c24c84a88243 0x28424e8289058a) (w 0x183406d8444833f 0xb9c253819f020a 0x15d4252855d00be 0x100420482a3076e)) (q (w 0x7ec0fe836707e6 0x12d4232832b0246 0x48411084af062a 0x6d41e9841a80bf) (w 0xd7c06f856e833f 0x6d623285690256 0x6d420d8125033d 0x884257831500be)))) (q (q (q (w 0x19a202fc5530242 0x86c0be84d50612 0x1a2c24382b10432 0x28433c80b509ae) (w 0x84410d838c8243 0x6d617683ba833f 0xb9c12b85fd0ab9 0x6d426c82e105ca)) (q (w 0x5c40bf84e305fa 0x23c10e821308a6 0x48405c84730116 0x43421b80a103e6) (w 0x1040cf40b989ae 0x135403383090b82 0x5405282b10243 0x138426f817d0b36))) (q (q (w 0x18426a41b789ae 0xfcc0d7841f0546 0x7dc0fc81670282 0x6c33541fd82aa) (w 0xc5c22942898426 0x30c07280d509b2 0x74c0fe82f78512 0x135c05c81b7090e)) (q (w 0x2e62708437021a 0x121c158817d0241 0x137c05080ad09ae 0xbf419f412189c2) (w 0xcc417684e305ea 0x39c020845309b2 0x5440aa819f01ae 0x107a0dbc17d09be))))) (q (q (q (q (w 0x6c40d9805707a6 0x6de0be81b70d0a 0x7dc26b815505ed 0x4840db848703a6) (w 0x121a090c02b09c2 0x5be10e82f102de 0x138418a81210171 0x15fc08480148243)) (q (w 0x114c33b80b90242 0x2e62e584e702de 0x37c090c0630c9d 0xa1a0dbc17d0b36) (w 0x11ec1cb81410b0e 0x17409641fd8862 0x41407f821d05ef 0x2d419fc0db041e))) (q (q (w 0x7f60db81fd03a6 0x3c18a81bb07a5 0x5cc2cd8589072e 0x540fe802b0162) (w 0x166c2b9400f8446 0x10ec01580b102e6 0x15fc08641fd8596 0x88c00a81fd001e)) (q (w 0xbca007c05f0172 0x62c2ce860f019a 0x6f402181390872 0x15940a881af0362) (w 0x12f431d85e90482 0xfcc02e82a10546 0x10d40fd8239008e 0x5400b84c9062a)))) (q (q (q (w 0x162423140478446 0x5405580470162 0x5c00784b90446 0x17e00b81a4808f) (w 0x15bc25f80cd08a1 0x11c083847f023a 0x12e4111801500be 0x3e00b800f0156)) (q (w 0x7bc09681c10351 0x84c080819f043a 0x5f406f80630d16 0x11e29c80b5074a) (w 0x166c1d281d3067d 0x12cc00a8535008e 0x139426682210446 0x412007c017001e))) (q (q (w 0xe32023c67900aa 0x98a02ac19f02f2 0x11a4084845301aa 0x8740b240b98cf2) (w 0x83c0e981388213 0x2c41d5410d8422 0x36c06883a882cb 0x67e16582de82f3)) (q (w 0x15bc1d183e5086d 0x59407f41a9820e 0x10da0b2c431071e 0x40c22980b1022e) (w 0x45e01c8107019e 0x10b211cc3df08d1 0x84a131c0cf0162 0x84a18ac17f03a6)))))) (q (q (q (q (q (w 0x112a19fc13b0272 0x8e611c811d0226 0x4320b2c12302c9 0xfbc26a434f843a) (w 0xe3a1b0c4e309b2 0x8e405c80d50226 0x121c25f850c871b 0x13a411084b6871f)) (q (w 0x11f21d5c00f0753 0x3c2748223036e 0x55402a41b78756 0x12402e809687a7) (w 0x1674082843b0a0e 0x5cc05a85170056 0xf3404bc22308fa 0x3c2a284e9036e))) (q (q (w 0x5c26841b78756 0x6de00781b70757 0x15621efc0b50b39 0x6dc00784e901be) (w 0x15621f0c00f0756 0xf841e684e901b6 0x3c1d581b7001e 0x36c06f83cc836f)) (q (w 0x6540d383cc87c3 0x44c230842b08fa 0x6dc083811d024a 0xe12007c00f09d2) (w 0x107c03285910602 0x4142cd859f076e 0xbd405083cf008e 0x138400482ed036a)))) (q (q (q (w 0x82a023c4d909ce 0x2841df81cb0ada 0x1942e081050086 0x9740cc41138406) (w 0x44c26a867b054a 0x135c15a84e105fa 0x1252089c1a7083e 0x138a0cac2030ada)) (q (w 0x11c22981950226 0x139c26c84d70596 0xb1c11084a6808f 0xf3c14e83b70482) (w 0x10ec09682f5055e 0x40408280a10162 0x160c1c2411380ca 0x88430084a705ea))) (q (q (w 0x2c409641138226 0x5f42cd858b021e 0xbb4110844e832b 0x80e11084a8836f) (w 0x44e0ca8113036e 0x11aa0cac1830ba5 0xbf41dd83bf072a 0x12bc25a84b1094e)) (q (w 0x49c050843b0442 0x170418281050086 0x97431e41b780ca 0x129c252841b048a) (w 0x88425786010962 0xa76093856e8417 0xc0608280430c9d 0x44c03285c1036e))))) (q (q (q (q (w 0x166a0dbc00f008e 0x6dc105817d0242 0x3c0238113034e 0x48600785cb032a) (w 0x57c0f181bf000d 0x80c0be80630b66 0x3c02381130242 0x31418b4047802a)) (q (w 0x139c26b84530596 0x87417840c58446 0x44e02380c50452 0x44c023822309b1) (w 0x15e02b818c808f 0x135c22982b50c7d 0xad42bb411389ce 0x88425a84a7072a))) (q (q (w 0xcdc19682570226 0x84c0c88189069e 0xd7c0e98553021a 0xa62090c5cb001e) (w 0x11c090418d856a 0x5404984d48243 0x44c062825704ba 0x1222089c4e302de)) (q (w 0xe5c1d085730c2e 0x174096802b02e6 0x4142ce80ff076e 0x5be17a8415079e) (w 0x189c082802b05ed 0x5bc04080b502e6 0x44c1118015069e 0x2060078121008e)))) (q (q (q (w 0x20433b81fd01d1 0x5fc15d40818242 0x4840408113862a 0x4f42114081808e) (w 0x414122804900ba 0xf7c05a850909f2 0x88400a84a903fa 0x11c247851f0446)) (q (w 0x103a023c08109b2 0x8ac26583330266 0xa840dc85d50696 0xd741898319047a) (w 0xd9c22b841d06b2 0xf3c20081a706ca 0xbac0fd839f0bae 0xedc17382e905e6))) (q (q (w 0x9ec21a83c1077a 0xad405080b1058a 0x162c16f81a5020a 0x674111801500c6) (w 0x12ec24084c9099e 0x5c05584b9098a 0xbe0078047005e 0x2aa040c1c308ed)) (q (w 0x64410f4121808e 0x1c2099c1850ba6 0x2d408284bd0092 0x120c111801507be) (w 0xb7c16580170972 0x1c6023802f0242 0x41425e80490819 0x5412b83df016a))))))) (q (q (q (q (q (q (w 0x133c19b8223065a 0x5c25c84c90906 0x6ba0b7c2cb0b96 0x3260e181550192) (w 0x15e40f0800d04de 0x3619b832d0336 0x11c16f816f00e1 0xbe0078121005e)) (q (w 0x6aa038c0170981 0x1c2090c1c302aa 0xf52017c047005e 0x187c08680430012) (w 0x1c6317810c808f 0xc54089826d07a9 0xf5401e8300821b 0x3ec18f41138012))) (q (q (w 0x16fc177856682df 0xef41dc80290bae 0xb1c15081c700fa 0x2c433d8689025a) (w 0xdc08284d50142 0xf54217826b04ce 0x139c27082fd0012 0xa615e809509ae)) (q (w 0x6161c881d3090d 0x138c0c2802900a9 0xd2014c4df08ca 0x163c039807900ee) (w 0x60c21c82bd04d2 0xd619b85d3065a 0xf040118387017d 0xa840fd81c700fa)))) (q (q (q (w 0x1a24195812d058e 0x129405080b1048a 0x10bc1358037020a 0x884253800907aa) (w 0xd7a011c465057a 0x8a01bc39103a6 0x8842568055012a 0xa411084af006e)) (q (w 0x3c2e58465006a 0x76a011c553005e 0xaac18d402986d2 0x78415c8271047e) (w 0x121c01482e105c6 0x137c33481c30102 0xac0b9833e8053 0x5bc082805d025a))) (q (q (w 0x88c00a8113057a 0x87410c810d0052 0x3c01182fb00e2 0xa60558023805e) (w 0x7ec2f6836d0455 0xf442ad83d7073e 0x16642ce8270806b 0xd421a80b1006f)) (q (w 0xc8c19982530366 0x16dc12b84cb05fa 0x68c0824035879e 0x174c13682530872) (w 0xb9c17a8035066e 0xb842fc82e50c8a 0x6c201ac4c70596 0x7d4241803d0086))))) (q (q (q (q (w 0xb8c0f08037011e 0xf3c06084bc806f 0xb9c16e82f50126 0xafa01ec2b30992) (w 0xf401b85d50336 0x132426780e9006a 0xb2c2e580170972 0xbc007802905be)) (q (w 0x19ec26a40238046 0x5406284d88053 0x3a425c402f81d2 0x5c2f28035802e) (w 0x37c06b802e806f 0x121c22280e8807b 0xba039c023007a 0x1cc017c0db01aa))) (q (q (w 0xf42b940738046 0xbc03982cb0046 0x3a4243402f8046 0xbc07180e501ce) (w 0x1554328402f8046 0x105c0a883cf0c6e 0x15c0d882fd05ea 0x132426784cb05e6)) (q (w 0xe402080170156 0x3c01180eb007e 0x5c241403d805e 0xbc011803d019e) (w 0xbc0cf802f006a 0x130418b8450807b 0x33416f8017099e 0x8c01e819f0186)))) (q (q (q (w 0xf60178035005e 0x684003822503ed 0x3241e1814f05b2 0xa0c17a860b079e) (w 0x22c00682cb05ce 0x95c09c82df0122 0x4cc2e7832d05fe 0x30c01e83370ba6)) (q (w 0xbc00785cb0046 0xd40708036800f 0x1e01780070046 0x3602080390b81) (w 0x3fc05881230655 0x8e08384650352 0xbe09281230825 0x41c0d480b10746))) (q (q (w 0x8c313835e806f 0x121a011c10708ca 0x189c07f803702ca 0x1a01bc10701e2) (w 0x4740bc40238046 0x98a01ec0b901be 0x45c081811d0246 0x2aa01fc1070072)) (q (w 0x8e0118007007a 0xf611c80d70719 0xd2011c02308c9 0x15e088805702fa) (w 0xd2039c34f0471 0xdc02b8073006e 0x15e00780070046 0xe74229811b083d)))))) (q (q (q (q (q (w 0x22c066810300ba 0xfe083803f071e 0x15c01f803d0069 0xea4003c023000e) (w 0x14f402a83aa806b 0x3c1e680350102 0x25c274403d800e 0xd400385450756)) (q (w 0x13a40748037007a 0x59c23a4035800e 0x84a01bc1af0362 0x39c1ea403d82fa) (w 0x7cc109403f8012 0x1ce135803e80af 0x1de06d80df0749 0x1e621e811508b1))) (q (q (w 0xbc21f811f0849 0x13e41518522805f 0x2060be813880fb 0x412049c25b06e5) (w 0x6c204ac0ff05ee 0x74c0f7813b0032 0x2ae00c85d8812f 0x3fa05cc1bb0851)) (q (w 0x18c2060c0d10252 0x2413240c581be 0x32615185a28013 0x35608285dd01fd) (w 0x166c062c1f30189 0x114a06bc5cb050a 0x306060810d8c92 0x3dc1b083ff0525)))) (q (q (q (w 0xd8207bc28b01e6 0xec41e2829301ea 0x3dc16483bd0772 0x4a408640f58516) (w 0x18a407a84690202 0xef41d882930092 0xf141b080c304ba 0xb4c12282c90772)) (q (w 0x107a07bc3210516 0x124c07b810d846e 0x91416483bd0762 0x66416584e881ef) (w 0x91412e84db054a 0x444060841e8223 0x3d423480170972 0x914169832104ba))) (q (q (w 0x136a060c0f70142 0x40c0958111863a 0xb4c19080f508d2 0x126c02480f70142) (w 0xb541e3857b0586 0x434122825d0182 0x442060c0c104a2 0x31424340f78162)) (q (w 0x64a062c0b5016e 0x1ac02c85910052 0x19dc2748007000a 0x41407f8049020e) (w 0x1734014410d818a 0x139c16085a7020e 0xbb426b867709d2 0x114c33c80c3018a))))) (q (q (q (q (w 0x44607184d901a2 0x75a05dc0bb0259 0x137c0d78037038a 0x5c25c84650716) (w 0x44e23281af0392 0x9c01280830125 0x2f419480cb0b7a 0x175c1e28401017e)) (q (w 0xef41dc83b7070e 0xad42e383bf0782 0xdca012c10b014a 0x12c013809b04f2) (w 0x2f419483250b7a 0x175c20080f9017e 0xef41db837f070e 0x82013c10b0782))) (q (q (w 0x9c163824103da 0x13540088249005a 0x3941c48453090e 0x13642dd80c301b2) (w 0x71420f810b004a 0x6c40d7817102fa 0x13a427382fd0226 0x121426e81450292)) (q (w 0x13840fc84e309a6 0x5c25c84650716 0x11a40158437014a 0x5c25c84df006e) (w 0xb3c274402788ca 0x9e0158437004e 0xb60e9808b0425 0x70427282a7083d)))) (q (q (q (w 0x138c0bf84710242 0x12e4149829104ba 0xa12025c465002e 0x3cc1b085cb052e) (w 0xebc1e2857b0592 0xb4c234804b075a 0x11940aa84e7056a 0x12e14580170972)) (q (w 0xe2c271825d01e9 0x11a433d804b0092 0x139c26b82b505a6 0x5c25c846502aa) (w 0x20e140829e8097 0x121c0e9802d03ed 0x11940aa830d0612 0x136a049c0170972))) (q (q (w 0x36627480cb800e 0x5f4169808300da 0x12e402584d50126 0x3ce1208465002e) (w 0x16fc185836306a5 0xee41678025074e 0x13a41648437077a 0x7dc17e80a1015a)) (q (w 0x107c24381d309c2 0x121426e806100da 0x139c15a846909a6 0x5fc271817d02e2) (w 0x9600b84b908ca 0x13a41ab83f90c09 0x7c17e81f70396 0x70c12584e109ca)))))))) (q (q (q (q (q (q (q (w 0x940d7816b0106 0x5f40bf84e301e6 0xad402584d50126 0x11940aa84e705a6) (w 0x9626b80170972 0x139419486530c09 0x50c12781c304ae 0x82409d84e900da)) (q (w 0x137c0fb84e103a6 0x12e40be817102aa 0x362025c465002e 0xbf42704061803e) (w 0x139c12080610096 0x1392025c02509b2 0x70c150825707c6 0x741ec829f0366))) (q (q (w 0x5c4065846500da 0x82030c4e909c2 0x4ec036814302d2 0xbf403081f703a6) (w 0x138c273804b09c2 0x5c25c817d02aa 0x82411d402188ca 0xa9c2c0404b83a6)) (q (w 0x107c27282cf009e 0x2cc19c81c3086e 0x11942348019003a 0x18605084d509ae) (w 0x20e072808f0809 0x13a40418061090d 0x135433d804b03ee 0x11940aa817d0042)))) (q (q (q (w 0x9426c80170972 0x107c1ee846e8043 0xbf40e080490c0a 0x13840d581b109d2) (w 0x24c27284d50cf6 0x139c27180210242 0x8626b846502aa 0xfb41a28333042d)) (q (w 0x107c15382910b3e 0x70427284d50cf6 0x48404980490366 0x840bf838b08e2) (w 0x11940aa80170972 0x83410c83da8043 0x135a012c0170972 0x184416d404b856a))) (q (q (w 0x974025806186ae 0x136419884e305fa 0x138406180e70082 0x139c01281cb0b96) (w 0x119400b84b902fa 0x8426f80550042 0x302020c0170972 0x135c271804b856a)) (q (w 0x12e427085cb050a 0x1041458465002e 0x6aa02ac4e705a6 0x73c113866b0cce) (w 0x12e401084df03ee 0xa22047c465002e 0x56424381d301ca 0x13640208021011e))))) (q (q (q (q (w 0x119400b84b900aa 0x39418a8082811f 0xa8402785628107 0xccc0e2834b083e) (w 0xc2c19284e50626 0xec41d385d70c0a 0xbf416782c7077a 0x138401484e902e2)) (q (w 0x10dc27180ab003a 0x56400c80b30716 0x139c26b8083090e 0x15426c808f0142) (w 0x5c25c828b0082 0x15f200cc46508d2 0x106150841f0216 0x104157862509c9))) (q (q (w 0x16dc167857507da 0xbf419484e907d2 0x10dc0d9825709c2 0x740b8829f0542) (w 0x1b400f83d90166 0x13542348159061a 0x138c26b84e70032 0x22c144401d88ca)) (q (w 0x8400e8487011a 0x7600b84b908ca 0x5fc01680ab090d 0x119400b84b9003a) (w 0x7e00384e8803b 0x19c0d881ef0049 0x5c25c801d02fa 0x6426a802108ca)))) (q (q (q (w 0x840f88024803b 0x5f426a80670362 0x6423280170972 0x4ec0f8830c805b) (w 0x1354010802503a6 0x12e4232802d0032 0x5640654019802e 0x640ba822703ee)) (q (w 0x137c010801d09d2 0x6623280170972 0xa841d385e106a1 0xb1c2c084e5077a) (w 0x7626a802901fa 0x8627480050195 0x84243806d0039 0x5fc0d184e305fa))) (q (q (w 0x9c167804903a2 0x135c27484e7014a 0x5c25c81eb09c2 0x10dc0fc846508d2) (w 0x138a00ec0190056 0xb4c15a80c1050a 0x8626a80170972 0xe4013c1e70425)) (q (w 0x64232801d02fa 0x92016c0170972 0xb40b081b103ca 0x12e400e817d0032) (w 0x2d400cc465002e 0x57c2e1800a803b 0x3dc00c400b82fa 0x12c01f84d8804b)))))) (q (q (q (q (q (w 0x138c00e80b7090e 0x6400b84b9018a 0xb626a84e109ce 0xa6c12082a100fd) (w 0x284012802d053e 0x9600c80fb020e 0x5c25c867900ad 0x2dc24380250086)) (q (w 0x15a012c01d0032 0x19e401281010076 0x2dc24380170972 0x136a00ec019003a) (w 0x414035823b021a 0x12e40718003003a 0x3640028019002e 0xab407f402589b2))) (q (q (w 0xf141e782db0186 0x6414783ad0b3e 0x9415a82d3003a 0x44407f402d846e) (w 0xe600c80170972 0x96414e80a3086d 0x137417682e908a6 0x9742718111090a)) (q (w 0x6400b84b9004a 0xe6c09a8354807f 0x9641bd85bd06b6 0xb5a020c25f002e) (w 0x171c0208085007e 0x90c12383b70ab6 0x115c09e83cf07a2 0x136c1658039020e)))) (q (q (q (w 0x64269848509ba 0x138c15a82d3003a 0xb411b802504ba 0xa42016c5bf078a) (w 0x8dc01683ad0052 0x101c33c40298516 0x6400b84b901fe 0x90c020402d803a)) (q (w 0xedc1fb855b0bea 0x15dc17a83cf07a2 0xc5c17680c7014e 0x10dc2998453036a) (w 0x41c095812909b6 0x64269848509ba 0xb60168025056a 0xc27181370399))) (q (q (w 0x13842e5804b0042 0x7400c80170972 0x144250828b004a 0xb420f80290092) (w 0xb2c31940218516 0x41c06180d108a6 0x12e403585cd020a 0x64012801d002e)) (q (w 0x8426a84db003e 0x662748025056a 0x139a00ec159026d 0xb6a00cc4d70032) (w 0x19c12a401f856a 0x860c3818b0006 0x961f483cb0519 0x103420c804903a9))))) (q (q (q (q (w 0xc941f382d68053 0xe615a82c8805b 0xbe201fc0e90031 0x160c2e340418546) (w 0xaa2025c2cd05f2 0xfa027c06f01c6 0x1460ac807100ee 0x14410c821b0765)) (q (w 0x166c01f405182aa 0x19f40cb83b280ab 0x19e02881dd0356 0x14ba014c25d0051) (w 0x81c0828069000e 0x19e01f854d00ce 0xe940d88069007d 0x19c0fb81d3040a))) (q (q (w 0x182033c05500a2 0x30c2a3825d05fa 0x4141c585030a82 0x74c1d28069061a) (w 0x148c15a80550396 0x152c28980670c3e 0x19b40fb406180a2 0x186033805100c2)) (q (w 0x74c10484270749 0x75c01b405580aa 0x83c03b806900db 0x1840bf805503ee) (w 0x19c0288539007e 0xe9403b803c80a3 0xfc02880b5016e 0x13941118478807b)))) (q (q (q (w 0x7bc0d8809700c6 0xfa01ec051007a 0x14401e817d0872 0x14610e844c807b) (w 0x15615082410bf5 0xe2030c1bf0815 0x88400c4039848a 0xcac1a6862d00cf)) (q (w 0x19603285ae80ef 0x1dc09183950775 0x1fe21984a70956 0x113a041c17f065d) (w 0x127c06180d1062e 0x474253837d002e 0x38c06884a9089e 0x21600c8017093e))) (q (q (w 0x10c25485510095 0x127425380470866 0x41405080b70162 0x83c08381d30682) (w 0x127c04281570422 0x11e25284b5002e 0x12e03f80a101a9 0x2c4082806b0069)) (q (w 0x87400c84b50096 0x352025c017093e 0x5c24f8073093a 0x1ac01184b680e7) (w 0x12a403980b1020a 0x5c24f821d0096 0x12d42528047010a 0x8e03380150956))))))) (q (q (q (w 0x192023c01d0715 0xc7c06f817d0c9a 0x12e011801500de 0x17a2032c06f0301) (w 0xb4403285f300aa 0xbc02584c305be 0x5400b80a10162 0x32017c0190046)) (q (w 0xd240e4404b8006 0x13c0b1832d028a 0x6bc0c781770c1e 0x140ac8497068e) (w 0x12c2e584d1000e 0x167400b802b024e 0x1332025c06f0206 0x7ec1b88141066e))) (q (w 0x5640c784c909a2 0x33407780ed050e 0x12c0968435019e 0x1bc081859d0032) (w 0x12e00b841d0986 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8993579105),(4,96768768565387),(5,68915671611061580860604555),(6,113809856487558),(7,16107225185),(10,1294366),(11,59),(12,64),(13,102816485359770),(14,6899870505322054598798),(15,12765664862997775466522),(16,1053956124741828779),(17,11677581342),(18,13392818133256905547802),(19,102816753729690),(20,3225274543752966592563240613109839),(21,1515673),(22,267427390867293050354706759706),(23,932328145657905182),(26,10335862881),(27,68915671633582329186009230),(28,103367400792108542871592982),(30,131953946124400),(31,158),(32,12987016787981637378080),(35,8670811983991746510990),(37,7637789812264384250000),(39,542280306608327932596611932298),(40,102816283877533),(43,102815746965655),(45,1026919682631098536),(47,1523801),(48,72846193157825370428661928),(51,47),(54,594281949429987560216744738958),(56,846779546028163206),(59,11678187609),(60,8043483061248158343201),(62,8855419053355559501905),(64,842269349062525062),(65,1062978719843836079),(68,98967590600793),(74,6457076583911337951382),(76,98967590600806),(87,87421443252359),(92,648581026087968817),(93,88521156198425),(100,34155733468823776454246414),(107,8670951612624504479903),(126,299615645461891783585207615510),(132,102815075917981),(135,1085463728873529489),(151,80273610948643),(155,6899834472126385078406),(158,29319698108434585984573454),(159,14499591230488700059682),(169,1324083581899038726),(173,59485042142221567771454224410639155206),(185,842274297133392019),(196,1053937981860438154),(198,111829881547431942942285874),(204,26599578134329822517215302),(274,15839207605),(282,14499591248083033849922),(285,8634062628074497917066),(313,56523849896095909200216214),(315,1504253408134668358),(319,126941195970631135958482956),(322,71032730812578761746538634),(323,788210208669253766),(330,927820695726858321),(344,279805582297415733729370046486),(360,837753100084912186),(367,1523798),(377,981886983817895994),(390,932341341542989959),(391,29319808829433623911571482),(395,284755528844466903997535723546),(399,788217356098846858),(405,11678187544),(412,96218610016398),(413,2332742054721546701969483549163546),(414,103916399558752),(419,828760199716397191),(422,1425504),(423,842259452316958854),(431,95667310641286),(437,98967724851368),(442,14499438098204019736582),(443,14647012050793696149510),(444,102816485187738),(450,103371201285304118458114094),(451,3547417),(459,80273610948710),(460,163425616528745694349412614150),(463,3547457),(464,80273610948722),(467,3481959),(472,3481935),(475,3383639),(482,3416411),(486,80273610948728),(489,8412557566960349692043),(496,842260551895662712),(501,1053922586415644778),(506,13355924648408021327914),(509,3449203),(510,684603224963620951),(513,128653061865561),(520,103366643630227),(524,284757342233196325944452268058),(536,684627416971264024),(540,94018915721354),(541,1245273),(548,5608467799828595417175),(557,132506923630768),(563,986391133067272331),(566,103371200875429273300230166),(577,837749804301860922),(580,927821796849270862),(581,98967590600790),(584,80273610948704),(590,783713756471443502),(637,716150962276384814),(682,3383655),(683,7584161888),(687,114363102093451),(688,16107552880),(689,12322888959833724805134),(693,12483674177),(696,932341340871843994),(697,80273610948694),(701,3449175),(705,2892119),(706,932341891634380959),(708,788217356233130129),(711,986391133402873998),(713,716150965162065966),(714,842260551895662682),(717,842269348257251467),(718,932341340804694166),(720,29319698112943136233275424),(723,34760011924706101771681818),(725,31435871735624143372337174),(727,842269348726947979),(733,102816753819802),(736,113813010628742),(741,227),(747,3481963),(748,96218677100679),(756,936862535503962271),(762,12618090910408166268998),(768,11677671470),(771,12618036865563303231567),(772,10257078772219716452358),(779,103367400792108542938767439),(780,1099010266178748588),(785,716157561896435770),(789,2974031),(796,1085463728604979342),(797,936862535235526815),(810,87421308977238),(813,8412526042313250930856),(824,95667712892974),(826,986380138286637190),(831,8670996655219122978954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871485,get4 s1871485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc340158209068d 0x344143812d02b2 0x40c025859b01b6 0x54037802f0b3a) (w 0x155c2d5402f8046 0xd4285852b0a5e 0x54431d82410876 0x16140d8810f00f6)) (q (w 0x342b885c10086 0x28405b80b1063e 0x1ec2af400d80de 0xb4418740098012) (w 0x19d431184510982 0x30c00b8159026e 0x5c0078622806b 0x7740238618801f))) (q (q (w 0x13c10080eb03be 0x41c12b8035068e 0x14037859d0206 0x8413480ea8087) (w 0x8410480428043 0xd400780050362 0x1674081810704ae 0x1ec0e285e900de)) (q (w 0x4a42c48339037a 0x167403781030012 0x95c2e04009801a 0x240d78159006a) (w 0x162408181070252 0x1bc017800d0b3a 0xb2004c023002a 0xdbc11282e70666)))) (q (q (q (w 0xdc27f81df05fa 0x81c2828347056a 0x5640d881710412 0x38c06d84f9050e) (w 0x140427b84fd0186 0x8c00b84bd008e 0x540828009002a 0x141c00384fa801b)) (q (w 0x240ce800d00d2 0x542cd8023002a 0x5c00484bd0046 0x5c2d784bc801b) (w 0x2dc05a84890b26 0x54011819d001a 0x122406f83d30012 0x12f400680b7016a))) (q (q (w 0x54011800909fa 0x3c401f4009802e 0xb2c17a40098012 0x3e05b8104801b) (w 0x86071801580d2 0x22011c13d0011 0xac4004402d81fa 0xd619d8008805f)) (q (w 0x119a005c0df0015 0x18c005404381ce 0xfd431582928017 0x13e0e180608097) (w 0x181a02ac1290839 0x14c2020c0410b06 0x9f41914061800e 0xa2c004406584ea))))) (q (q (q (q (w 0x764043839880d7 0x1ee1fe852a80e7 0xe7c115821500e1 0x158c22383b5023e) (w 0x150c28a81f90056 0x10a414a80db02e6 0x18c02e85050742 0x139c024806f00d2)) (q (w 0x3e007807080df 0xb60fd82cf0059 0xdc02e80b900dd 0x5f40aa843903ee) (w 0x139c01f8067096a 0x84c0c8801b00b6 0x5c267853b041e 0x1a403183a080b7))) (q (q (w 0x153c016844680df 0x1bc08280a10162 0x12d40e985150a86 0x133c273803f00ce) (w 0x1762016c05b002e 0x37c25a83a100de 0x244104803f00ce 0xb402dc017099e)) (q (w 0xd1c023806c80e3 0xe8403780b702b2 0x19c06f80db096a 0x5c267853b007e) (w 0xb6038802d0686 0x41403480610a9d 0x6c109800b0872 0x5c267803f0a76)))) (q (q (q (w 0x92005c067096a 0xccc193802585ce 0x77c112825d06de 0xdc2a48171040e) (w 0x5641a380470362 0x149403783a1063e 0x30c07180df01b6 0x14ec03384b50016)) (q (w 0xfc00b84cf0012 0x6b202dc05b0017 0x1bc027800f040a 0x133c29d81d3039e) (w 0x16c005803f002e 0x12d2005c02d0a96 0x1a005c00b00ce 0x5401f400f82b2))) (q (q (w 0xb602e8104802b 0x252027c06907c1 0x5cc05a802b069e 0x1a4031804f079a) (w 0x10c11d404f807e 0xcf40ff80948087 0x74c06d8051041e 0x1a40318491016a)) (q (w 0x1464165852680a3 0x342c185f480b7 0x1682006c2ed0596 0xd641b240618546) (w 0x1b60ec839880c7 0x1222037c1270211 0x165400f83eb04ba 0x120a038c0c301b6)))))) (q (q (q (q (q (w 0xa203fc0dd01c2 0x2dc010851d0112 0x14f42458537000e 0xfc00580830132) (w 0x5c00484c706d6 0x51c181814d0a52 0x19fc010c3070296 0x216010865a8107)) (q (w 0x13d2010c021006d 0xde404240378596 0x71402e833902ea 0xa942798421021e) (w 0x34401b81990546 0x5c11084bb0946 0x8b4276806b09d6 0x13bc2698231045e))) (q (q (w 0x5fc19484f080d7 0x10842eb810f02e2 0x18415283bd09e6 0x13b401b81990586) (w 0x2411084bb0946 0x8cc117822d002e 0x134c08e84d30462 0xfc277806b08aa)) (q (w 0xf601e84cc806f 0x158202cc0590209 0x130a01ec017007a 0x40c05b806b800e) (w 0x21601f801709a2 0x15ac042806900d5 0x5c268803f0032 0xa9402a82f280d7)))) (q (q (q (w 0xf3c26182f905ea 0x241698617076e 0x13240358107007e 0x3c2684055802e) (w 0xa9420e805d0c72 0x241db83cf05f2 0x642b5803f002e 0xb40ac807e801f)) (q (w 0x5c01f805d0c72 0x4b2016c0190ad6 0x406983830c12 0x1340248013020a) (w 0x284016841d0046 0x3c16182c7056e 0x41c24080f10986 0x2400b84c9048a))) (q (q (w 0x5c2608037007e 0x2a403a80ba801f 0xe041c180d300a6 0xcc1bb8001020a) (w 0xadc02480a10026 0x104064802f00c2 0x1304007803d0986 0x19c004824500aa)) (q (w 0x41c240803f01e2 0xdc00b84c900d6 0x600582df00be 0x3e000858f007d) (w 0xef425485d707e9 0xbe00384aa805b 0xe03384b70006 0x41c02480230955))))) (q (q (q (q (w 0x16407f81050836 0x2425784a7048a 0xc1af803f093a 0xdba019c0670ce2) (w 0xedc173840100c6 0x20c1c285a7040e 0xcc06180e30952 0xa2c195867103f6)) (q (w 0x9140008019007e 0x12dc00484af094e 0xce00180670016 0x113c08c800d0955) (w 0x1bc03384a90032 0xd32006c001007e 0x12408386010046 0x34071858f01fe))) (q (q (w 0x401980af0836 0x2425784a7048a 0xfc24e800b096e 0x36001835f00ce) (w 0xa2c07180430b1d 0x8e000803f0012 0x8c25486010051 0xc24e800d0962)) (q (w 0x129c01f80090016 0x12da001c067095e 0x19c0018005005e 0x13c00384908007) (w 0x1a400081730b36 0x7da002c003007e 0xc00081b10412 0x7401f8005020a)))) (q (q (q (w 0xc000803f000a 0x5cc0408056800b 0xfc05b80010006 0x9741f5400d800a) (w 0xe5c22480d70832 0x37c07185950caa 0x2c4005800d0186 0xc0b98005016e)) (q (w 0x401f80090516 0xc4051806c800b 0xb240c683530026 0x15ec1fd829307ea) (w 0xf241e383b10bae 0x1c415a825d05fa 0x1654097843107d6 0x36c06f828b002e))) (q (q (w 0x24122803f0002 0xc4039400d806e 0xfd40c6829306a6 0x91400b825d05fa) (w 0x4e01b82b50012 0x5e002802b0805 0xec42eb83fb0025 0x7c09883c9078e)) (q (w 0x24122825d006a 0xc5c2964013856a 0x110c22f8017022a 0x34406180190026) (w 0x172c142800d0022 0x401f80e301be 0x1401580090516 0x117c176852c8027))))))) (q (q (q (q (q (w 0xf1416d82d704ba 0xad400980390772 0x172c14280d10186 0x401f80e301be) (w 0x9fa009c0090516 0x98413b8065066a 0xdd411a813f008a 0x26c12681530726)) (q (w 0xc2c0ae809d013e 0x175c05f80bd0622 0x15ec1c383b1074e 0x19c23683c1077a) (w 0xdc17e8009048a 0xfc071805a802f 0x15540ad401d8002 0xbe42d083cf04c2))) (q (q (w 0x4403380090a32 0xdc29082fd091a 0x1f431c8422803f 0x1464004828b054a) (w 0xfc0ac8069003e 0x148400e80170146 0x146c22c843d00f2 0x340088013091a)) (q (w 0x6414585cb050a 0x37c002802b03f2 0xfc00080d101c6 0x360058009048a) (w 0x45403383170955 0x14015832b0023 0xac03b40138032 0x2c0098017800a)))) (q (q (q (w 0x19c00684a9089e 0x406880e30186 0x5c008400d807e 0x19c19584a9089e) (w 0x30c002802b0032 0xfc00080d101c6 0x454187852a8023 0x110428f845d04ba)) (q (w 0x2dc03480470a7e 0x1401580190012 0x406880e30186 0x37c1cb4013807e) (w 0x5e01f800101b6 0x4400b807b0025 0x2c00680050056 0xdbc01283f4801b))) (q (q (w 0x6c410c81df02e2 0xbf400080090042 0x11c00585110a1e 0x1954284806902b2) (w 0x36c00684a70ae6 0x19c06180df01c6 0x36002803f0002 0x1c2854011802a)) (q (w 0x19c25380110a2e 0x2412e804a8027 0x4028803e802b 0x440278007000a) (w 0x73c00d40078002 0x1c010800d0002 0xb2003c0050002 0x2c007838505fa))))) (q (q (q (w 0x12bc00980090516 0x4c16781ed00ce 0x14015832b02e2 0x19c00081830962) (w 0x1c03384b7000e 0x3c24e8104801f 0x1c006803f00ce 0x2406484aa801f)) (q (w 0xf2008c10700ce 0x5b407f801108b6 0xfc0bd836b02ce 0x9140068001000a) (w 0x240098067095e 0x104402184a88023 0x62417e8191002a 0x1240b8828b0962))) (q (q (w 0x19c007803b0016 0x9140068001000e 0x12da004c0090026 0x12bc0048011059e) (w 0x14015832b0026 0x3c01d849d0092 0x16ec0038067007e 0x9c00680050002)) (q (w 0x1e0028001001a 0x7a40f28273007d 0x340008005000e 0x6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h59 h61 h91 h95 h96 h97 h112 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1871485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1446 u96 96) u124 124),Z3858,(R (R u1 Z18 1) u2 2)⟩,⟨Z404,(R u98 Z1932 98),Z3985,Z404⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u18 Z2557 18) 34),Z4109,(R (R Z774 u95 95) u111 111)⟩,⟨Z1065,Z3385,Z1065,Z1065⟩⟩,⟨⟨Z139,(R u63 (R u31 Z1562 31) 63),Z3904,Z139⟩,⟨Z512,Z2011,(R Z4019 u96 96),Z512⟩,⟨Z795,Z2700,Z4128,Z795⟩,⟨Z1156,Z3620,Z1156,Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1746,(R Z3934 u115 115),(R u65 Z238 65)⟩,⟨Z603,(R u98 Z2160 98),Z4055,Z603⟩,⟨(R u82 Z902 82),Z2802,(R Z4154 u115 115),(R u82 Z902 82)⟩,⟨Z1214,Z3724,Z1214,Z1214⟩⟩,⟨⟨Z336,Z1868,(R Z3959 u124 124),Z336⟩,⟨Z659,(R (R Z2325 u111 111) u125 125),(R (R Z4073 u96 96) u115 115),Z659⟩,⟨(R u82 Z998 82),(R (R Z3015 u121 121) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z3791,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1490,Z3863,(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R u98 Z1948 98),Z3994,(R u65 Z437 65)⟩,⟨Z781,(R u98 (R u82 Z2587 82) 98),(R Z4114 u107 107),Z781⟩,⟨Z1072,Z3463,Z1072,Z1072⟩⟩,⟨⟨Z186,(R u63 (R u31 Z1573 31) 63),(R Z3915 u121 121),Z186⟩,⟨(R Z533 u27 27),Z2031,Z4024,(R Z533 u27 27)⟩,⟨Z805,(R (R Z2726 u55 55) u61 61),(R Z4134 u112 112),Z805⟩,⟨(R Z1176 u95 95),Z3674,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1779,(R Z3938 u124 124),Z300⟩,⟨Z628,(R (R Z2196 u47 47) u59 59),(R Z4059 u115 115),Z628⟩,⟨(R u82 Z910 82),Z2901,(R Z4159 u121 121),(R u82 Z910 82)⟩,⟨(R Z1234 u96 96),Z3738,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z343,Z1892,(R Z3966 u96 96),Z343⟩,⟨Z666,Z2330,(R (R Z4077 u96 96) u124 124),Z666⟩,⟨(R u82 Z1008 82),(R u126 Z3223 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u91 Z1375 91),Z3808,(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1497 u95 95) u125 125),Z3881,Z88⟩,⟨(R u65 Z449 65),(R (R Z1983 u47 47) u55 55),(R Z4000 u112 112),(R u65 Z449 65)⟩,⟨Z786,(R (R Z2620 u55 55) u59 59),(R Z4119 u107 107),Z786⟩,⟨(R u82 Z1107 82),Z3495,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1668 1) 34),Z3921,(R u1 Z206 1)⟩,⟨(R u91 Z544 91),(R Z2059 u112 112),Z4029,(R u91 Z544 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2752 u119 119) u125 125),(R (R Z4138 u112 112) u121 121),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3684,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z3945,Z310⟩,⟨Z647,Z2242,(R Z4063 u124 124),Z647⟩,⟨Z917,(R (R Z2910 u119 119) u128 128),Z917,Z917⟩,⟨(R u91 Z1264 91),Z3760,(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨Z348,(R Z1901 u97 97),(R Z3972 u112 112),Z348⟩,⟨Z724,(R u126 Z2363 126),Z4093,Z724⟩,⟨Z1023,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1023,Z1023⟩,⟨(R u123 (R u91 Z1382 91) 123),Z3829,(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z1533 126),Z3899,(R u65 Z125 65)⟩,⟨Z459,(R (R Z2005 u111 111) u119 119),Z4010,Z459⟩,⟨Z791,Z2656,(R Z4124 u112 112),Z791⟩,⟨(R u82 Z1115 82),Z3559,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1736 98),Z3928,(R u65 Z231 65)⟩,⟨(R Z560 u107 107),Z2097,(R Z4050 u96 96),(R Z560 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2782,Z4146,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1196,Z3718,Z1196,Z1196⟩⟩,⟨⟨Z331,Z1854,Z3951,Z331⟩,⟨Z654,(R (R Z2300 u47 47) u61 61),(R Z4069 u96 96),Z654⟩,⟨(R u91 Z960 91),Z2965,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u18 Z1297 18),Z3784,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z388,(R u34 Z1911 34),Z3977,Z388⟩,⟨(R Z746 u47 47),(R (R Z2460 u47 47) u64 64),Z4104,(R Z746 u47 47)⟩,⟨Z1057,Z3323,Z1057,Z1057⟩,⟨Z1394,Z3835,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1447,Z3860,(R u65 Z24 65)⟩,⟨(R u1 Z414 1),(R u98 Z1936 98),Z3986,(R u1 Z414 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u82 Z2577 82) 98),Z4110,(R (R Z775 u95 95) u111 111)⟩,⟨Z1069,Z3427,Z1069,Z1069⟩⟩,⟨⟨Z141,(R u63 (R u31 Z1563 31) 63),Z3908,Z141⟩,⟨Z516,Z2019,Z4020,Z516⟩,⟨Z796,(R (R Z2721 u55 55) u61 61),Z4129,Z796⟩,⟨Z1158,Z3632,Z1158,Z1158⟩⟩,⟨⟨(R u65 Z239 65),Z1751,Z3935,(R u65 Z239 65)⟩,⟨Z618,(R (R Z2191 u47 47) u59 59),(R Z4056 u112 112),Z618⟩,⟨(R u82 Z906 82),Z2859,(R (R Z4155 u115 115) u121 121),(R u82 Z906 82)⟩,⟨Z1215,Z3733,Z1215,Z1215⟩⟩,⟨⟨Z340,Z1872,Z3962,Z340⟩,⟨Z660,(R (R Z2326 u111 111) u125 125),(R Z4074 u96 96),Z660⟩,⟨(R u82 Z999 82),Z3086,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1337,Z3801,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1494 u95 95),Z3866,(R u65 Z29 65)⟩,⟨(R u65 Z443 65),Z1958,(R Z3996 u107 107),(R u65 Z443 65)⟩,⟨Z782,(R (R Z2615 u55 55) u59 59),(R (R Z4115 u107 107) u112 112),Z782⟩,⟨Z1074,Z3467,Z1074,Z1074⟩⟩,⟨⟨(R Z191 u66 66),(R Z1632 u64 64),(R Z3916 u124 124),(R Z191 u66 66)⟩,⟨Z539,Z2040,(R Z4025 u112 112),Z539⟩,⟨Z808,Z2736,(R (R Z4135 u112 112) u115 115),Z808⟩,⟨(R (R Z1177 u95 95) u119 119),Z3680,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z302,(R (R (R Z1796 u97 97) u107 107) u115 115),Z3940,Z302⟩,⟨Z633,Z2229,Z4060,Z633⟩,⟨(R u82 Z912 82),(R (R Z2906 u119 119) u128 128),(R Z4162 u121 121),(R u82 Z912 82)⟩,⟨Z1235,Z3739,Z1235,Z1235⟩⟩,⟨⟨Z344,Z1893,Z3969,Z344⟩,⟨Z669,Z2331,Z4079,Z669⟩,⟨(R u82 Z1009 82),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),Z3823,(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1499 u95 95) u125 125),Z3895,(R u1 Z99 1)⟩,⟨(R u65 Z450 65),(R (R Z1984 u47 47) u55 55),Z4004,(R u65 Z450 65)⟩,⟨Z787,Z2647,(R Z4120 u107 107),Z787⟩,⟨(R u82 Z1108 82),Z3500,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1669 1) 34),Z3922,(R u1 Z207 1)⟩,⟨(R u91 Z546 91),Z2064,Z4030,(R u91 Z546 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2753,(R (R Z4139 u112 112) u124 124),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z3686,Z1182,Z1182⟩⟩,⟨⟨Z321,(R u98 Z1837 98),(R Z3946 u96 96),Z321⟩,⟨Z648,Z2276,(R Z4065 u96 96),Z648⟩,⟨(R Z938 u27 27),(R (R Z2933 u59 59) u61 61),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1273 91),Z3762,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z349,(R Z1903 u97 97),Z3974,Z349⟩,⟨(R u31 Z736 31),(R u126 Z2365 126),Z4095,(R u31 Z736 31)⟩,⟨Z1044,Z3317,Z1044,Z1044⟩,⟨(R u123 (R u91 Z1383 91) 123),Z3830,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z1535 126),Z3900,(R u65 Z126 65)⟩,⟨Z460,(R (R Z2008 u111 111) u119 119),(R Z4012 u121 121),Z460⟩,⟨Z792,Z2692,Z4125,Z792⟩,⟨(R u82 Z1120 82),Z3560,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),(R Z3929 u107 107),(R u65 Z232 65)⟩,⟨Z565,(R (R (R Z2114 u97 97) u107 107) u121 121),Z4051,Z565⟩,⟨(R u82 (R u65 Z864 65) 82),(R u126 Z2788 126),(R Z4148 u121 121),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,Z3719,Z1202,Z1202⟩⟩,⟨⟨Z332,Z1860,Z3954,Z332⟩,⟨Z656,(R (R Z2302 u47 47) u61 61),(R (R Z4070 u96 96) u112 112),Z656⟩,⟨(R u18 Z974 18),Z2968,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u82 Z1316 82),Z3786,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z399,(R u34 Z1916 34),(R Z3978 u121 121),Z399⟩,⟨Z755,(R Z2461 u64 64),(R Z4105 u112 112),Z755⟩,⟨Z1058,Z3325,Z1058,Z1058⟩,⟨Z1413,Z3837,Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1478,Z3861,(R u65 Z25 65)⟩,⟨(R u1 Z417 1),(R u98 Z1937 98),(R Z3987 u96 96),(R u1 Z417 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u82 Z2583 82) 98),(R Z4111 u121 121),(R (R Z776 u95 95) u111 111)⟩,⟨Z1070,Z3432,Z1070,Z1070⟩⟩,⟨⟨Z146,(R u63 (R u31 Z1568 31) 63),(R Z3909 u112 112),Z146⟩,⟨Z519,Z2020,Z4022,Z519⟩,⟨Z797,(R (R Z2722 u55 55) u61 61),(R Z4130 u121 121),Z797⟩,⟨Z1161,Z3633,Z1161,Z1161⟩⟩,⟨⟨Z255,Z1763,Z3936,Z255⟩,⟨Z622,(R (R Z2193 u47 47) u59 59),Z4057,Z622⟩,⟨(R u82 Z907 82),(R (R Z2883 u55 55) u64 64),(R (R Z4156 u115 115) u124 124),(R u82 Z907 82)⟩,⟨Z1218,Z3735,Z1218,Z1218⟩⟩,⟨⟨Z341,Z1886,Z3963,Z341⟩,⟨Z663,(R (R Z2328 u111 111) u125 125),(R Z4075 u96 96),Z663⟩,⟨(R u82 Z1000 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u91 Z1369 91),Z3803,(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1495 u95 95) u125 125),Z3868,(R u65 Z31 65)⟩,⟨(R u65 Z446 65),(R (R Z1979 u47 47) u55 55),Z3997,(R u65 Z446 65)⟩,⟨Z784,(R (R Z2616 u55 55) u59 59),(R Z4117 u107 107),Z784⟩,⟨(R u18 Z1081 18),Z3488,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u34 (R u1 Z1663 1) 34),Z3918,(R Z193 u66 66)⟩,⟨(R u91 Z541 91),Z2043,Z4027,(R u91 Z541 91)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2747 u119 119) u125 125),(R Z4136 u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3682,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z304,(R u34 Z1815 34),Z3942,Z304⟩,⟨Z645,Z2230,Z4061,Z645⟩,⟨(R u82 Z914 82),(R (R Z2907 u119 119) u128 128),(R Z4163 u124 124),(R u82 Z914 82)⟩,⟨(R Z1256 u27 27),Z3756,(R Z1256 u27 27),(R Z1256 u27 27)⟩⟩,⟨⟨Z345,Z1898,(R Z3970 u107 107),Z345⟩,⟨Z700,Z2333,(R Z4081 u107 107),Z700⟩,⟨(R u82 Z1011 82),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z3826,(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1500,Z3896,(R u65 Z115 65)⟩,⟨(R u65 Z452 65),Z1985,(R Z4006 u115 115),(R u65 Z452 65)⟩,⟨Z789,Z2652,(R (R Z4121 u107 107) u121 121),Z789⟩,⟨(R u82 Z1109 82),Z3505,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R Z1729 u2 2) 34),Z3924,(R u65 Z226 65)⟩,⟨(R u91 Z550 91),Z2076,(R Z4031 u121 121),(R u91 Z550 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2763,(R Z4142 u115 115),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,Z3688,Z1191,Z1191⟩⟩,⟨⟨Z328,(R u98 Z1841 98),Z3947,Z328⟩,⟨Z650,(R (R Z2297 u47 47) u61 61),(R Z4067 u96 96),Z650⟩,⟨(R u91 Z948 91),(R (R Z2935 u59 59) u61 61),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1286 u121 121),Z3763,(R Z1286 u121 121),(R Z1286 u121 121)⟩⟩,⟨⟨Z353,(R u34 Z1906 34),(R Z3975 u115 115),Z353⟩,⟨(R u31 Z738 31),(R (R Z2458 u47 47) u64 64),(R Z4099 u124 124),(R u31 Z738 31)⟩,⟨Z1051,Z3319,Z1051,Z1051⟩,⟨(R u123 (R u91 Z1387 91) 123),Z3831,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z1536 126),Z3902,(R u65 Z128 65)⟩,⟨Z471,(R (R Z2009 u111 111) u119 119),(R Z4014 u124 124),Z471⟩,⟨Z793,(R (R Z2695 u115 115) u124 124),Z4126,Z793⟩,⟨Z1129,Z3614,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1742 98),Z3930,(R u65 Z233 65)⟩,⟨Z588,(R u98 Z2148 98),Z4053,Z588⟩,⟨(R u82 (R u65 Z866 65) 82),(R u126 Z2793 126),(R Z4150 u124 124),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1211,Z3721,Z1211,Z1211⟩⟩,⟨⟨Z334,Z1866,(R Z3955 u115 115),Z334⟩,⟨Z657,Z2307,(R Z4071 u96 96),Z657⟩,⟨(R u18 Z986 18),Z2969,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u82 Z1325 82),Z3787,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z402,(R u34 Z1917 34),(R Z3979 u124 124),Z402⟩,⟨(R Z771 u95 95),Z2499,Z4107,(R Z771 u95 95)⟩,⟨Z1063,Z3335,Z1063,Z1063⟩,⟨(R u91 Z1423 91),Z3840,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1481,Z3862,(R u65 Z26 65)⟩,⟨(R u1 Z420 1),(R u98 Z1942 98),(R Z3988 u96 96),(R u1 Z420 1)⟩,⟨Z777,(R u98 (R u82 Z2586 82) 98),(R Z4112 u124 124),Z777⟩,⟨Z1071,Z3439,Z1071,Z1071⟩⟩,⟨⟨Z159,(R u63 (R u31 Z1569 31) 63),Z3911,Z159⟩,⟨Z521,Z2021,(R Z4023 u107 107),Z521⟩,⟨Z804,(R (R Z2724 u55 55) u61 61),(R Z4131 u124 124),Z804⟩,⟨Z1167,Z3639,Z1167,Z1167⟩⟩,⟨⟨(R Z298 u66 66),Z1764,(R Z3937 u121 121),(R Z298 u66 66)⟩,⟨Z625,(R (R Z2195 u47 47) u59 59),Z4058,Z625⟩,⟨(R u82 Z909 82),(R (R Z2884 u55 55) u64 64),Z4158,(R u82 Z909 82)⟩,⟨Z1227,Z3737,Z1227,Z1227⟩⟩,⟨⟨Z342,Z1887,Z3965,Z342⟩,⟨Z664,Z2329,(R (R Z4076 u96 96) u121 121),Z664⟩,⟨(R u82 Z1007 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u123 (R u91 Z1371 91) 123),Z3806,(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1496 u95 95) u125 125),Z3875,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z447 65),(R (R Z1982 u47 47) u55 55),Z3998,(R u65 Z447 65)⟩,⟨Z785,(R (R Z2619 u55 55) u59 59),(R (R Z4118 u107 107) u115 115),Z785⟩,⟨(R u82 Z1103 82),Z3489,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1666 1) 34),Z3919,Z194⟩,⟨Z543,Z2047,(R Z4028 u115 115),Z543⟩,⟨Z830,(R (R Z2748 u119 119) u125 125),(R Z4137 u112 112),Z830⟩,⟨(R (R Z1180 u95 95) u119 119),Z3683,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R u98 Z1826 98),Z3943,Z309⟩,⟨Z646,Z2233,(R Z4062 u121 121),Z646⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2909 u119 119) u128 128),(R (R Z4165 u121 121) u124 124),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u91 Z1262 91),Z3758,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z346,(R Z1900 u97 97),Z3971,Z346⟩,⟨Z701,(R u126 Z2361 126),(R Z4085 u112 112),Z701⟩,⟨Z1021,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z1021,Z1021⟩,⟨(R u91 Z1381 91),Z3828,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1532,Z3897,(R u65 Z117 65)⟩,⟨Z455,Z1988,Z4008,Z455⟩,⟨Z790,Z2655,(R (R Z4122 u107 107) u124 124),Z790⟩,⟨(R u82 Z1113 82),Z3517,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1735 98),(R Z3925 u96 96),(R u65 Z227 65)⟩,⟨(R u91 Z555 91),Z2080,(R Z4032 u124 124),(R u91 Z555 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u126 Z2781 126),Z4144,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1192,Z3716,Z1192,Z1192⟩⟩,⟨⟨Z329,Z1852,(R Z3950 u107 107),Z329⟩,⟨Z652,(R (R Z2299 u47 47) u61 61),(R (R Z4068 u96 96) u107 107),Z652⟩,⟨Z949,(R (R Z2938 u59 59) u61 61),Z949,Z949⟩,⟨(R u18 Z1290 18),Z3764,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z387,(R u34 Z1910 34),Z3976,Z387⟩,⟨(R u31 Z741 31),(R (R Z2459 u47 47) u64 64),(R Z4103 u107 107),(R u31 Z741 31)⟩,⟨Z1053,Z3321,Z1053,Z1053⟩,⟨(R (R u91 Z1388 91) u95 95),Z3833,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 (R u31 Z1557 31) 63),(R Z3903 u96 96),(R u65 Z129 65)⟩,⟨Z472,(R (R Z2010 u111 111) u119 119),Z4018,Z472⟩,⟨Z794,(R (R Z2697 u115 115) u124 124),(R Z4127 u115 115),Z794⟩,⟨(R u31 Z1146 31),Z3619,(R u31 Z1146 31),(R u31 Z1146 31)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3931 u112 112),(R u65 Z237 65)⟩,⟨Z590,(R u98 Z2151 98),(R Z4054 u107 107),Z590⟩,⟨(R u18 (R Z900 u2 2) 18),(R u126 Z2794 126),(R Z4153 u115 115),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1212,Z3722,Z1212,Z1212⟩⟩,⟨⟨Z335,Z1867,Z3956,Z335⟩,⟨Z658,Z2311,(R Z4072 u96 96),Z658⟩,⟨(R u82 Z997 82),(R u126 Z3010 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z3789,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z403,Z1929,Z3982,Z403⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z4108 u115 115),(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,Z3339,Z1064,Z1064⟩,⟨(R u91 Z1428 91),Z3854,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
